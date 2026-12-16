"""Cohort B: Dynamic Multi-Hop KG Retraction Benchmarks + Read-Only Live `dred-tms` Replay.

Benchmarks on strictly 0 B GPU:
  1. Modular multi-hop KG dynamic edge retraction (`N = 256` and `N = 512` nodes):
     - DatalogGuard C++20/AVX-512 incremental DRed (`NativeKgEngine`)
     - SQLite3 in-memory `WITH RECURSIVE` CTE re-evaluation
     - Naive Pure-Python BFS re-evaluation
     Verifying 100% exact reachability-pair count parity across all three engines.
  2. Read-only live replay of `dred-tms` JSONL (`--live-jsonl` or `DATALOG_GUARD_LIVE_JSONL`,
     with synthetic deterministic fallback when absent in isolated CI), verifying 0 host writes
     (unchanged file size, mtime_ns, and SHA-256) and 100% native <-> Python parity.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import random
import sqlite3
import statistics
import sys
import time
from collections import deque
from pathlib import Path
from typing import Any

from datalog_guard import DatalogSession, NativeKgEngine, TaintLevel, native_has_avx512


def _generate_modular_kg(
    num_nodes: int,
    cluster_size: int = 16,
    seed: int = 20261216,
) -> tuple[list[tuple[int, int, TaintLevel]], list[tuple[int, int]]]:
    """Generate a realistic modular knowledge graph with intra-cluster cycles & bridges."""
    rng = random.Random(seed + num_nodes)
    edge_set: set[tuple[int, int]] = set()
    edges: list[tuple[int, int, TaintLevel]] = []

    def add_edge(u: int, v: int) -> None:
        if u != v and (u, v) not in edge_set:
            edge_set.add((u, v))
            t = TaintLevel.UNTRUSTED_DATA if rng.random() < 0.15 else TaintLevel.TRUSTED_CONTROL
            edges.append((u, v, t))

    n_clusters = num_nodes // cluster_size
    for c in range(n_clusters):
        base = c * cluster_size
        # Local directed ring + chords inside each cluster (creates cycles & diamonds)
        for i in range(cluster_size):
            add_edge(base + i, base + ((i + 1) % cluster_size))
            if i % 3 == 0:
                add_edge(base + i, base + ((i + 4) % cluster_size))
            if i % 5 == 0:
                add_edge(base + i, base + ((i + 7) % cluster_size))
        # Sparse DAG-like bridges to next cluster so multi-hop depth grows without collapsing to K_n
        if c + 1 < n_clusters:
            nxt = (c + 1) * cluster_size
            add_edge(base + (cluster_size - 1), nxt)
            if c % 2 == 0 and c + 2 < n_clusters:
                add_edge(base + (cluster_size // 2), (c + 2) * cluster_size + 1)

    # Sample dynamic retraction workload (mix of intra-cluster & bridge edges)
    retract_candidates = [(u, v) for (u, v, _) in edges]
    rng.shuffle(retract_candidates)
    retractions = retract_candidates[:40]
    return edges, retractions


def _python_full_reach_count(num_nodes: int, adj: list[set[int]]) -> int:
    total = 0
    for s in range(num_nodes):
        visited = bytearray(num_nodes)
        q: deque[int] = deque()
        for nb in adj[s]:
            if not visited[nb]:
                visited[nb] = 1
                q.append(nb)
        while q:
            x = q.popleft()
            for nb in adj[x]:
                if not visited[nb]:
                    visited[nb] = 1
                    q.append(nb)
        total += sum(visited)
    return total


def _sqlite_full_reach_count(conn: sqlite3.Connection) -> int:
    cur = conn.execute(
        """
        WITH RECURSIVE reach(src, dst) AS (
            SELECT src, dst FROM edges
            UNION
            SELECT r.src, e.dst FROM reach r JOIN edges e ON r.dst = e.src
        )
        SELECT COUNT(*) FROM reach
        """
    )
    row = cur.fetchone()
    return int(row[0]) if row is not None else 0


def _benchmark_scale(num_nodes: int, repeats: int = 3) -> dict[str, Any]:
    edges, retractions = _generate_modular_kg(num_nodes)

    dred_times_ms: list[float] = []
    sqlite_times_ms: list[float] = []
    py_times_ms: list[float] = []
    dred_counts: list[int] = []
    sqlite_counts: list[int] = []
    py_counts: list[int] = []

    for rep in range(repeats):
        # 1. DatalogGuard C++20/AVX-512 incremental DRed
        with NativeKgEngine(num_nodes) as kg:
            for u, v, t in edges:
                kg.insert_edge(u, v, t)
            t0 = time.perf_counter()
            run_counts: list[int] = []
            for u, v in retractions:
                kg.retract_edge(u, v)
                run_counts.append(kg.total_reach_pairs())
            dt_ms = (time.perf_counter() - t0) * 1000.0
            if rep == 0:
                if not kg.full_rebuild_verify():
                    raise AssertionError(f"NativeKgEngine verify failed at N={num_nodes}")
                dred_counts = run_counts
            dred_times_ms.append(dt_ms)

        # 2. SQLite3 Recursive CTE re-evaluation
        conn = sqlite3.connect(":memory:")
        try:
            conn.execute("CREATE TABLE edges (src INTEGER NOT NULL, dst INTEGER NOT NULL)")
            conn.execute("CREATE INDEX idx_edges_src ON edges(src)")
            conn.execute("CREATE INDEX idx_edges_dst ON edges(dst)")
            conn.executemany("INSERT INTO edges (src, dst) VALUES (?, ?)", [(u, v) for u, v, _ in edges])
            conn.commit()
            t0 = time.perf_counter()
            run_counts = []
            for u, v in retractions:
                conn.execute("DELETE FROM edges WHERE src = ? AND dst = ?", (u, v))
                run_counts.append(_sqlite_full_reach_count(conn))
            dt_ms = (time.perf_counter() - t0) * 1000.0
            if rep == 0:
                sqlite_counts = run_counts
            sqlite_times_ms.append(dt_ms)
        finally:
            conn.close()

        # 3. Naive Pure-Python BFS re-evaluation
        adj: list[set[int]] = [set() for _ in range(num_nodes)]
        for u, v, _ in edges:
            adj[u].add(v)
        t0 = time.perf_counter()
        run_counts = []
        for u, v in retractions:
            adj[u].discard(v)
            run_counts.append(_python_full_reach_count(num_nodes, adj))
        dt_ms = (time.perf_counter() - t0) * 1000.0
        if rep == 0:
            py_counts = run_counts
        py_times_ms.append(dt_ms)

    if not (dred_counts == sqlite_counts == py_counts):
        raise AssertionError(
            f"Reachability count mismatch at N={num_nodes}: "
            f"dred={dred_counts[:5]}, sqlite={sqlite_counts[:5]}, py={py_counts[:5]}"
        )

    med_dred = statistics.median(dred_times_ms)
    med_sqlite = statistics.median(sqlite_times_ms)
    med_py = statistics.median(py_times_ms)

    return {
        "num_nodes": num_nodes,
        "initial_edges": len(edges),
        "retractions": len(retractions),
        "repeats": repeats,
        "exact_parity_all_steps": True,
        "initial_reach_pairs_after_first_retract": dred_counts[0],
        "final_reach_pairs": dred_counts[-1],
        "dred_avx512_median_ms": round(med_dred, 4),
        "dred_per_retract_us": round((med_dred * 1000.0) / len(retractions), 2),
        "sqlite_cte_median_ms": round(med_sqlite, 4),
        "python_naive_median_ms": round(med_py, 4),
        "speedup_vs_sqlite_cte": round(med_sqlite / max(med_dred, 1e-9), 2),
        "speedup_vs_python_naive": round(med_py / max(med_dred, 1e-9), 2),
    }


def _replay_dred_tms_jsonl(live_path: Path | None) -> dict[str, Any]:
    """Replay live `technique_graph_dred_facts.jsonl` strictly read-only (0 host writes)."""
    used_live = False
    pre_stat: tuple[int, int, str] | None = None
    records: list[dict[str, Any]] = []

    if live_path is not None and live_path.is_file():
        used_live = True
        st_before = live_path.stat()
        raw_bytes = live_path.read_bytes()
        pre_stat = (st_before.st_size, st_before.st_mtime_ns, hashlib.sha256(raw_bytes).hexdigest())
        for line in raw_bytes.decode("utf-8").splitlines():
            s = line.strip()
            if s:
                records.append(json.loads(s))
    else:
        # Deterministic synthetic fallback for self-contained isolated CI
        records = [
            {"rel": "technique", "args": ["dred_core", "datalog-guard", "incremental_engine"]},
            {"rel": "technique", "args": ["taint_semiring", "datalog-guard", "security_monitor"]},
            {"rel": "technique", "args": ["bt2_permits", "datalog-guard", "risk_monitor"]},
            {"rel": "technique_transfer", "args": ["dred_core", "synergizes_with", "taint_semiring"]},
            {"rel": "technique_transfer", "args": ["taint_semiring", "instantiated_in", "bt2_permits"]},
            {"rel": "technique_transfer", "args": ["bt2_permits", "synergizes_with", "dred_core"]},
        ]

    # Load identically into BOTH Native C++20 DLL and Pure-Python sessions
    with (
        DatalogSession(backend="native") as s_nat,
        DatalogSession(backend="python") as s_py,
    ):
        t0 = time.perf_counter()
        for rec in records:
            s_nat.assert_fact(str(rec["rel"]), [str(x) for x in rec["args"]])
        load_native_ms = (time.perf_counter() - t0) * 1000.0

        for rec in records:
            s_py.assert_fact(str(rec["rel"]), [str(x) for x in rec["args"]])

        if s_nat.state_sha256() != s_py.state_sha256():
            raise AssertionError("Native vs Python SHA-256 mismatch on dred-tms JSONL replay")
        if s_nat.to_dred_tms_jsonl() != s_py.to_dred_tms_jsonl():
            raise AssertionError("Native vs Python JSONL export mismatch")

        # Extract technique_transfer directed graph and verify DRed retractions in NativeKgEngine
        nodes: dict[str, int] = {}
        transfer_edges: list[tuple[int, int]] = []
        for rec in records:
            if rec.get("rel") == "technique_transfer" and len(rec.get("args", [])) >= 3:
                src_name = str(rec["args"][0])
                dst_name = str(rec["args"][2])
                if src_name not in nodes:
                    nodes[src_name] = len(nodes)
                if dst_name not in nodes:
                    nodes[dst_name] = len(nodes)
                transfer_edges.append((nodes[src_name], nodes[dst_name]))

        kg_verified = True
        initial_transfer_pairs = 0
        final_transfer_pairs = 0
        if nodes:
            with NativeKgEngine(len(nodes)) as kg:
                for u, v in transfer_edges:
                    kg.insert_edge(u, v, TaintLevel.TRUSTED_CONTROL)
                initial_transfer_pairs = kg.total_reach_pairs()
                kg_verified = kg.full_rebuild_verify()
                # Dynamically retract half the transfer edges and verify zero ghost drift
                for u, v in transfer_edges[: max(1, len(transfer_edges) // 2)]:
                    kg.retract_edge(u, v)
                    kg_verified = kg_verified and kg.full_rebuild_verify()
                final_transfer_pairs = kg.total_reach_pairs()
        if not kg_verified:
            raise AssertionError("NativeKgEngine verify failed on live technique_transfer replay")

        sha_loaded = s_nat.state_sha256()
        fact_count = len(s_nat.active_facts())

    zero_host_writes = True
    if used_live and live_path is not None and pre_stat is not None:
        st_after = live_path.stat()
        after_sha = hashlib.sha256(live_path.read_bytes()).hexdigest()
        post_stat = (st_after.st_size, st_after.st_mtime_ns, after_sha)
        zero_host_writes = post_stat == pre_stat
        if not zero_host_writes:
            raise AssertionError("Read-only source JSONL was modified!")

    return {
        "ok": True,
        "used_live_file": used_live,
        "source_basename": live_path.name if (used_live and live_path is not None) else "synthetic_fixture",
        "zero_host_writes_verified": zero_host_writes,
        "facts_loaded": len(records),
        "unique_active_facts": fact_count,
        "native_python_sha256_parity": True,
        "state_sha256": sha_loaded,
        "native_load_ms": round(load_native_ms, 3),
        "transfer_nodes": len(nodes),
        "transfer_edges": len(transfer_edges),
        "transfer_reach_pairs_before_retract": initial_transfer_pairs,
        "transfer_reach_pairs_after_retract": final_transfer_pairs,
        "transfer_dred_exact": kg_verified,
    }


def _benchmark_sqlite_shim_roundtrip() -> dict[str, Any]:
    conn = sqlite3.connect(":memory:")
    try:
        conn.execute("CREATE TABLE policy_role (user_id TEXT, role TEXT)")
        conn.execute("CREATE TABLE blocked_user (user_id TEXT)")
        conn.executemany(
            "INSERT INTO policy_role VALUES (?, ?)",
            [("alice", "admin"), ("bob", "analyst"), ("carol", "guest")],
        )
        conn.execute("INSERT INTO blocked_user VALUES (?)", ("carol",))
        conn.commit()
        with DatalogSession.from_sqlite(conn, backend="native") as sess:
            sess.assert_rule(
                "allow_admin_alice",
                head=("allow_exec", ("alice",)),
                pos_body=[("policy_role", ("alice", "admin"))],
                neg_body=[("blocked_user", ("alice",))],
            )
            rcpt = sess.query("allow_exec", ("alice",))
            verdict = sess.authorize(rcpt, sink="shell", risk_cost=1)
            jsonl_lines = sess.to_dred_tms_jsonl()
            return {
                "ok": verdict.allowed and len(jsonl_lines) == 5,
                "imported_rows": 4,
                "active_facts": len(jsonl_lines),
                "authorized_badge": verdict.badge,
            }
    finally:
        conn.close()


def run_cohort_b(live_jsonl: Path | None = None, repeats: int = 3) -> dict[str, Any]:
    env_live = os.environ.get("DATALOG_GUARD_LIVE_JSONL")
    resolved_live = live_jsonl or (Path(env_live) if env_live else None)
    scales = [_benchmark_scale(256, repeats=repeats), _benchmark_scale(512, repeats=repeats)]
    live_replay = _replay_dred_tms_jsonl(resolved_live)
    sqlite_shim = _benchmark_sqlite_shim_roundtrip()
    return {
        "cohort": "B_kg_retraction_and_live_replay",
        "ok": bool(
            all(sc["exact_parity_all_steps"] for sc in scales)
            and live_replay["ok"]
            and sqlite_shim["ok"]
        ),
        "has_avx512": native_has_avx512(),
        "kg_retraction_benchmarks": scales,
        "dred_tms_jsonl_replay": live_replay,
        "sqlite_shim_roundtrip": sqlite_shim,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Cohort B: KG DRed retraction benchmarks")
    parser.add_argument("--live-jsonl", type=Path, default=None, help="Optional read-only dred-tms JSONL")
    parser.add_argument("--repeats", type=int, default=3, help="Benchmark sweep count for median")
    args = parser.parse_args()
    report = run_cohort_b(live_jsonl=args.live_jsonl, repeats=args.repeats)
    print(json.dumps(report, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
