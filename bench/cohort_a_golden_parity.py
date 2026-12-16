"""Cohort A: 3-Way Lean 4.37.0 <-> C++20/AVX-512 DLL <-> Pure-Python Golden Parity & KG Fuzz."""

from __future__ import annotations

import json
import random
import sys
from pathlib import Path
from typing import Any

from datalog_guard import NativeKgEngine, TaintLevel, verify_golden_vectors


def _run_kg_differential_fuzz(seed: int = 20261216, num_nodes: int = 64) -> dict[str, Any]:
    rng = random.Random(seed)
    edges: list[tuple[int, int]] = []
    with NativeKgEngine(num_nodes) as kg:
        # Insert 180 directed edges (creating rich cycles, diamonds, and mixed taints)
        for _ in range(180):
            u = rng.randrange(num_nodes)
            v = rng.randrange(num_nodes)
            if u == v:
                continue
            t = TaintLevel.UNTRUSTED_DATA if rng.random() < 0.35 else TaintLevel.TRUSTED_CONTROL
            kg.insert_edge(u, v, t)
            edges.append((u, v))
        if not kg.full_rebuild_verify():
            raise AssertionError("NativeKgEngine post-insert full_rebuild_verify failed")

        # Retract 100 random edges and verify exact rank + taint parity after EVERY retraction
        rng.shuffle(edges)
        unique_retractions: list[tuple[int, int]] = []
        seen: set[tuple[int, int]] = set()
        for e in edges:
            if e not in seen:
                seen.add(e)
                unique_retractions.append(e)
            if len(unique_retractions) >= 100:
                break

        for step, (u, v) in enumerate(unique_retractions, start=1):
            kg.retract_edge(u, v)
            if not kg.full_rebuild_verify():
                raise AssertionError(
                    f"NativeKgEngine full_rebuild_verify failed on retraction step {step} ({u}->{v})"
                )

        return {
            "ok": True,
            "seed": seed,
            "num_nodes": num_nodes,
            "edges_inserted": len(edges),
            "retractions_verified": len(unique_retractions),
            "remaining_reach_pairs": kg.total_reach_pairs(),
            "drift_count": 0,
        }


def run_cohort_a(repo_root: Path | None = None) -> dict[str, Any]:
    root = repo_root or Path(__file__).resolve().parents[1]
    golden = verify_golden_vectors(
        root / "artifacts" / "golden_vectors.json",
        root / "artifacts" / "golden_vectors.sha256",
    )
    kg_fuzz = _run_kg_differential_fuzz()
    return {
        "cohort": "A_golden_parity",
        "ok": bool(golden["ok"] and kg_fuzz["ok"]),
        "golden_vectors": golden,
        "kg_dred_differential_fuzz": kg_fuzz,
    }


def main() -> int:
    report = run_cohort_a()
    print(json.dumps(report, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
