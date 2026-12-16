"""Drop-in `DatalogSession` REPL shim with SQLite & `dred-tms` JSONL bridges.

Bridges `arXiv:2611.29709` (dynamic Datalog REPL for LLM agents) with `arXiv:2611.36738`
(6-obligation reliable agentic data contract) over either the compiled C++20/AVX-512 DLL
(`NativeDatalogEngine`) or the Pure-Python reference mirror (`RefDatalogEngine`).
"""

from __future__ import annotations

import json
import shutil
import sqlite3
import tempfile
from collections.abc import Generator, Sequence
from contextlib import contextmanager
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Literal

from .ir import (
    DatalogRule,
    DerivedAtom,
    Lit,
    MonitorStats,
    ObligationReceipt,
    RecoveryHazard,
    SinkKind,
    TaintLevel,
    ToolAccessClass,
    allow_sink,
)
from .native_bridge import NativeDatalogEngine
from .ref_engine import RefDatalogEngine

EngineBackend = NativeDatalogEngine | RefDatalogEngine
FactTuple = tuple[str, tuple[str, ...]]


@dataclass(frozen=True, slots=True)
class AuthorizationResult:
    """Deterministic fail-closed authorization verdict with obligation badge."""

    allowed: bool
    badge: str
    reason: str
    receipt: ObligationReceipt
    stats: MonitorStats

    def to_dict(self) -> dict[str, Any]:
        return {
            "allowed": self.allowed,
            "badge": self.badge,
            "reason": self.reason,
            "receipt": self.receipt.to_dict(),
            "stats": self.stats.to_dict(),
        }


class DatalogSession:
    """Symbolic drop-in REPL wrapping `NativeDatalogEngine` or `RefDatalogEngine`."""

    def __init__(
        self,
        *,
        budget_total: int = 10,
        escrow_child: bool = False,
        backend: Literal["native", "python"] = "native",
        dll_path: Path | None = None,
    ) -> None:
        self.backend_name = backend
        if backend == "native":
            self._engine: EngineBackend = NativeDatalogEngine(
                budget_total=budget_total,
                escrow_child=escrow_child,
                dll_path=dll_path,
            )
        elif backend == "python":
            self._engine = RefDatalogEngine(
                budget_total=budget_total,
                escrow_child=escrow_child,
            )
        else:
            raise ValueError(f"Unknown backend: {backend!r}")

        self._pred_to_id: dict[str, int] = {}
        self._id_to_pred: dict[int, str] = {}
        self._atom_to_id: dict[FactTuple, int] = {}
        self._id_to_atom: dict[int, FactTuple] = {}
        self._rule_to_id: dict[str, int] = {}
        self._next_pred_id: int = 1
        self._next_atom_id: int = 1
        self._next_rule_id: int = 1

    def close(self) -> None:
        self._engine.close()

    def __enter__(self) -> DatalogSession:
        return self

    def __exit__(self, *_: object) -> None:
        self.close()

    @property
    def engine(self) -> EngineBackend:
        return self._engine

    @property
    def epoch(self) -> int:
        return self._engine.epoch

    def state_sha256(self) -> str:
        return self._engine.state_sha256()

    def stats(self) -> MonitorStats:
        return self._engine.get_monitor_stats()

    def intern_pred(self, rel: str) -> int:
        pid = self._pred_to_id.get(rel)
        if pid is None:
            pid = self._next_pred_id
            self._next_pred_id += 1
            self._pred_to_id[rel] = pid
            self._id_to_pred[pid] = rel
        return pid

    def intern_atom(self, rel: str, args: Sequence[str]) -> tuple[int, int]:
        norm_args = tuple(str(a) for a in args)
        key: FactTuple = (rel, norm_args)
        pid = self.intern_pred(rel)
        aid = self._atom_to_id.get(key)
        if aid is None:
            aid = self._next_atom_id
            self._next_atom_id += 1
            self._atom_to_id[key] = aid
            self._id_to_atom[aid] = key
        return aid, pid

    def intern_rule(self, rule_name: str) -> int:
        rid = self._rule_to_id.get(rule_name)
        if rid is None:
            rid = self._next_rule_id
            self._next_rule_id += 1
            self._rule_to_id[rule_name] = rid
        return rid

    def assert_fact(
        self,
        rel: str,
        args: Sequence[str],
        *,
        taint: TaintLevel | str = TaintLevel.TRUSTED_CONTROL,
    ) -> ObligationReceipt:
        aid, pid = self.intern_atom(rel, args)
        self._engine.assert_fact(aid, pid, TaintLevel.from_wire(taint))
        return self._engine.issue_receipt(aid)

    def retract_fact(
        self,
        rel: str,
        args: Sequence[str],
        *,
        actor_taint: TaintLevel | str = TaintLevel.TRUSTED_CONTROL,
    ) -> int:
        aid, pid = self.intern_atom(rel, args)
        self._engine.retract_fact(aid, pid, TaintLevel.from_wire(actor_taint))
        return self._engine.epoch

    def assert_rule(
        self,
        rule_name: str,
        head: tuple[str, Sequence[str]],
        pos_body: Sequence[tuple[str, Sequence[str]]] = (),
        neg_body: Sequence[tuple[str, Sequence[str]]] = (),
        *,
        rule_taint: TaintLevel | str = TaintLevel.TRUSTED_CONTROL,
    ) -> bool:
        rid = self.intern_rule(rule_name)
        h_atom, h_pred = self.intern_atom(head[0], head[1])
        pos_lits = tuple(Lit(*self.intern_atom(rel, args)) for rel, args in pos_body)
        neg_lits = tuple(Lit(*self.intern_atom(rel, args)) for rel, args in neg_body)
        rule = DatalogRule(
            rule_id=rid,
            head=Lit(h_atom, h_pred),
            pos_body=pos_lits,
            neg_body=neg_lits,
            rule_taint=TaintLevel.from_wire(rule_taint),
        )
        return self._engine.assert_rule(rule)

    def retract_rule(
        self,
        rule_name: str,
        *,
        actor_taint: TaintLevel | str = TaintLevel.TRUSTED_CONTROL,
    ) -> int:
        rid = self.intern_rule(rule_name)
        self._engine.retract_rule(rid, TaintLevel.from_wire(actor_taint))
        return self._engine.epoch

    def query(self, rel: str, args: Sequence[str]) -> ObligationReceipt:
        aid, _ = self.intern_atom(rel, args)
        return self._engine.issue_receipt(aid)

    def active_facts(self, rel: str | None = None) -> list[dict[str, Any]]:
        derived: list[DerivedAtom] = self._engine.get_derived()
        rows: list[dict[str, Any]] = []
        for d in derived:
            sym = self._id_to_atom.get(d.atom)
            if sym is None:
                continue
            r_name, r_args = sym
            if rel is not None and r_name != rel:
                continue
            rows.append(
                {
                    "rel": r_name,
                    "args": list(r_args),
                    "atom": d.atom,
                    "rank": d.rank,
                    "taint": d.taint.to_wire(),
                }
            )
        rows.sort(key=lambda item: (item["rel"], item["args"]))
        return rows

    def authorize(
        self,
        receipt: ObligationReceipt,
        *,
        access_class: ToolAccessClass | str = ToolAccessClass.MUTATING_WRITE,
        risk_cost: int = 1,
        hazard: RecoveryHazard | str = RecoveryHazard.REVERSIBLE_WRITE,
        fingerprint: int = 1,
        sink: SinkKind | str = SinkKind.SHELL,
        apply_step: bool = True,
    ) -> AuthorizationResult:
        cls = ToolAccessClass.from_wire(access_class)
        haz = RecoveryHazard.from_wire(hazard)
        snk = SinkKind.from_wire(sink)

        pre_stats = self._engine.get_monitor_stats()
        cur_digest = self._engine.state_sha256()

        allowed = self._engine.authorize_action(
            receipt,
            cls,
            int(risk_cost),
            haz,
            int(fingerprint),
            snk,
            apply_step=apply_step,
        )
        post_stats = self._engine.get_monitor_stats()

        if allowed:
            return AuthorizationResult(
                allowed=True,
                badge="ALLOW_VERIFIED",
                reason="All 5 obligation/taint/BT-2/recovery gates satisfied.",
                receipt=receipt,
                stats=post_stats,
            )

        if receipt.snap_epoch != pre_stats.epoch:
            badge, reason = (
                "DENY_STALE_EPOCH",
                f"Receipt snap_epoch={receipt.snap_epoch} != current_epoch={pre_stats.epoch}.",
            )
        elif receipt.state_sha256 != cur_digest:
            badge, reason = (
                "DENY_DIGEST_MISMATCH",
                "Receipt state_sha256 does not match canonical session state digest.",
            )
        elif not receipt.complete:
            badge, reason = (
                "DENY_INCOMPLETE_PROOF",
                "Obligation receipt is incomplete (fact not currently derivable).",
            )
        elif not allow_sink(receipt.taint, snk):
            badge, reason = (
                "DENY_TAINTED_SINK",
                f"Untrusted provenance blocked at privileged sink '{snk.to_wire()}'.",
            )
        elif cls is ToolAccessClass.MUTATING_WRITE and (
            pre_stats.budget_total == 0 or pre_stats.budget_spent + int(risk_cost) > pre_stats.budget_total
        ):
            badge, reason = (
                "DENY_BT2_BUDGET",
                f"BT-2 risk budget exhausted ({pre_stats.budget_spent}+{risk_cost} > "
                f"{pre_stats.budget_total}).",
            )
        else:
            badge, reason = (
                "DENY_RECOVERY_LOCK",
                f"Recovery-harm guard blocked hazard '{haz.to_wire()}' (pending fault or duplicate append).",
            )

        return AuthorizationResult(
            allowed=False,
            badge=badge,
            reason=reason,
            receipt=receipt,
            stats=post_stats,
        )

    def verifier_receipt(self, receipt_id: int, verifier_ok: bool, exit_code: int) -> bool:
        return self._engine.verifier_receipt(int(receipt_id), bool(verifier_ok), int(exit_code))

    def record_partial_exec_fault(self) -> None:
        self._engine.record_partial_exec_fault()

    def record_read_probe(self) -> None:
        self._engine.record_read_probe()

    def record_undo_receipt(self) -> None:
        self._engine.record_undo_receipt()

    def begin_tx(self) -> bool:
        return self._engine.begin_tx()

    def commit_tx(self) -> bool:
        return self._engine.commit_tx()

    def rollback_tx(self) -> bool:
        return self._engine.rollback_tx()

    @contextmanager
    def transaction(self) -> Generator[DatalogSession]:
        """Atomic transaction context manager rolling back completely on any exception (`ATK-12`)."""
        started = self.begin_tx()
        if not started:
            raise RuntimeError("Transaction already active on DatalogSession")
        try:
            yield self
        except BaseException:
            self.rollback_tx()
            raise
        else:
            self.commit_tx()

    @classmethod
    def from_sqlite(
        cls,
        source: sqlite3.Connection | str | Path,
        *,
        tables: Sequence[str] | None = None,
        taint: TaintLevel | str = TaintLevel.TRUSTED_CONTROL,
        budget_total: int = 10,
        backend: Literal["native", "python"] = "native",
        dll_path: Path | None = None,
    ) -> DatalogSession:
        """Import tables from SQLite into a fresh `DatalogSession` (0-write snapshot for file DBs)."""
        session = cls(budget_total=budget_total, backend=backend, dll_path=dll_path)
        t_level = TaintLevel.from_wire(taint)

        def _load_conn(conn: sqlite3.Connection) -> None:
            cur = conn.cursor()
            if tables is None:
                cur.execute(
                    "SELECT name FROM sqlite_master WHERE type='table' "
                    "AND name NOT LIKE 'sqlite_%' ORDER BY name"
                )
                target_tables = [str(row[0]) for row in cur.fetchall()]
            else:
                target_tables = list(tables)
            for tbl in target_tables:
                safe_tbl = tbl.replace('"', '""')
                cur.execute(f'SELECT * FROM "{safe_tbl}"')
                for row in cur.fetchall():
                    session.assert_fact(tbl, [str(col) for col in row], taint=t_level)

        if isinstance(source, sqlite3.Connection):
            _load_conn(source)
            return session

        db_path = Path(source)
        if not db_path.is_file():
            raise FileNotFoundError(f"SQLite file not found: {db_path}")

        # Strictly 0-write snapshot on Windows WAL DBs (copy to temp dir before ?mode=ro)
        with tempfile.TemporaryDirectory() as tmpdir:
            tmp_db = Path(tmpdir) / db_path.name
            shutil.copy2(db_path, tmp_db)
            for suffix in ("-wal", "-shm"):
                sidecar = Path(f"{db_path}{suffix}")
                if sidecar.is_file():
                    shutil.copy2(sidecar, Path(f"{tmp_db}{suffix}"))
            conn = sqlite3.connect(f"file:{tmp_db.as_posix()}?mode=ro", uri=True)
            try:
                _load_conn(conn)
            finally:
                conn.close()
        return session

    def from_dred_tms_jsonl(
        self,
        path: str | Path,
        *,
        taint: TaintLevel | str = TaintLevel.TRUSTED_CONTROL,
    ) -> int:
        """Strictly read-only import of `dred-tms` JSONL facts (`{"rel": ..., "args": [...]}`)."""
        src = Path(path)
        t_level = TaintLevel.from_wire(taint)
        count = 0
        with src.open("r", encoding="utf-8") as fh:
            for line in fh:
                raw = line.strip()
                if not raw:
                    continue
                rec = json.loads(raw)
                rel = str(rec["rel"])
                args = [str(x) for x in rec["args"]]
                self.assert_fact(rel, args, taint=t_level)
                count += 1
        return count

    def to_dred_tms_jsonl(self, path: str | Path | None = None) -> list[str]:
        """Export active derived facts in canonical `dred-tms` JSONL format."""
        lines = [
            json.dumps({"args": row["args"], "rel": row["rel"]}, sort_keys=True, separators=(",", ":"))
            for row in self.active_facts()
        ]
        if path is not None:
            dst = Path(path)
            dst.parent.mkdir(parents=True, exist_ok=True)
            dst.write_text("\n".join(lines) + ("\n" if lines else ""), encoding="utf-8", newline="\n")
        return lines
