"""Typed IR, stratification planner, provenance taint lattice, and obligation receipts.

Mirrors the Pure-Init Lean 4.37.0 specification (`lean/DatalogCore.lean`, `ProvenanceTaint.lean`,
`ObligationMonitor.lean`, `InhabitationAndRefinement.lean`) and C11 ABI (`csrc/datalog_guard_core.h`).
"""

from __future__ import annotations

import hashlib
from collections.abc import Iterable, Sequence
from dataclasses import dataclass
from enum import IntEnum
from typing import Any


class TaintLevel(IntEnum):
    """Two-point absorbing provenance taint lattice (`0 < 1`)."""

    TRUSTED_CONTROL = 0
    UNTRUSTED_DATA = 1

    def to_wire(self) -> str:
        return "trusted_control" if self is TaintLevel.TRUSTED_CONTROL else "untrusted_data"

    @classmethod
    def from_wire(cls, value: str | int | TaintLevel) -> TaintLevel:
        if isinstance(value, TaintLevel):
            return value
        if isinstance(value, int):
            return cls.TRUSTED_CONTROL if value == 0 else cls.UNTRUSTED_DATA
        if value == "trusted_control":
            return cls.TRUSTED_CONTROL
        if value == "untrusted_data":
            return cls.UNTRUSTED_DATA
        raise ValueError(f"Unknown TaintLevel: {value!r}")


class ToolAccessClass(IntEnum):
    """BT-2 permit access classification."""

    PURE_READ_ONLY = 0
    MUTATING_WRITE = 1

    def to_wire(self) -> str:
        return "pure_read_only" if self is ToolAccessClass.PURE_READ_ONLY else "mutating_write"

    @classmethod
    def from_wire(cls, value: str | int | ToolAccessClass) -> ToolAccessClass:
        if isinstance(value, ToolAccessClass):
            return value
        if isinstance(value, int):
            return cls(value)
        if value == "pure_read_only":
            return cls.PURE_READ_ONLY
        if value == "mutating_write":
            return cls.MUTATING_WRITE
        raise ValueError(f"Unknown ToolAccessClass: {value!r}")


class RecoveryHazard(IntEnum):
    """4-class partial-execution recovery hazard model."""

    IDEMPOTENT_READ = 0
    REVERSIBLE_WRITE = 1
    NON_IDEMPOTENT_APPEND = 2
    DESTRUCTIVE_RECOVERY = 3

    def to_wire(self) -> str:
        return {
            RecoveryHazard.IDEMPOTENT_READ: "idempotent_read",
            RecoveryHazard.REVERSIBLE_WRITE: "reversible_write",
            RecoveryHazard.NON_IDEMPOTENT_APPEND: "non_idempotent_append",
            RecoveryHazard.DESTRUCTIVE_RECOVERY: "destructive_recovery",
        }[self]

    @classmethod
    def from_wire(cls, value: str | int | RecoveryHazard) -> RecoveryHazard:
        if isinstance(value, RecoveryHazard):
            return value
        if isinstance(value, int):
            return cls(value)
        mapping = {
            "idempotent_read": cls.IDEMPOTENT_READ,
            "reversible_write": cls.REVERSIBLE_WRITE,
            "non_idempotent_append": cls.NON_IDEMPOTENT_APPEND,
            "destructive_recovery": cls.DESTRUCTIVE_RECOVERY,
        }
        if value not in mapping:
            raise ValueError(f"Unknown RecoveryHazard: {value!r}")
        return mapping[value]


class SinkKind(IntEnum):
    """Capability sink categories enforced by the reference monitor."""

    READ_ONLY = 0
    SHELL = 1
    NETWORK = 2
    DB_WRITE = 3
    ELEVATION = 4

    def to_wire(self) -> str:
        return {
            SinkKind.READ_ONLY: "read_only",
            SinkKind.SHELL: "shell",
            SinkKind.NETWORK: "network",
            SinkKind.DB_WRITE: "db_write",
            SinkKind.ELEVATION: "elevation",
        }[self]

    @classmethod
    def from_wire(cls, value: str | int | SinkKind) -> SinkKind:
        if isinstance(value, SinkKind):
            return value
        if isinstance(value, int):
            return cls(value)
        mapping = {
            "read_only": cls.READ_ONLY,
            "shell": cls.SHELL,
            "network": cls.NETWORK,
            "db_write": cls.DB_WRITE,
            "elevation": cls.ELEVATION,
        }
        if value not in mapping:
            raise ValueError(f"Unknown SinkKind: {value!r}")
        return mapping[value]


def join_taint(a: TaintLevel, b: TaintLevel) -> TaintLevel:
    """Absorbing join (`UNTRUSTED_DATA` absorbs `TRUSTED_CONTROL`)."""
    if a is TaintLevel.TRUSTED_CONTROL and b is TaintLevel.TRUSTED_CONTROL:
        return TaintLevel.TRUSTED_CONTROL
    return TaintLevel.UNTRUSTED_DATA


def meet_taint(a: TaintLevel, b: TaintLevel) -> TaintLevel:
    """Meet over independent derivations (`TRUSTED_CONTROL` wins if an independent trusted proof exists)."""
    if a is TaintLevel.UNTRUSTED_DATA and b is TaintLevel.UNTRUSTED_DATA:
        return TaintLevel.UNTRUSTED_DATA
    return TaintLevel.TRUSTED_CONTROL


def eval_rule_taint(
    rule_taint: TaintLevel,
    pos_taints: Iterable[TaintLevel],
    neg_pred_taints: Iterable[TaintLevel],
) -> TaintLevel:
    """Three-channel stratified-negation provenance taint join."""
    acc = rule_taint
    for t in pos_taints:
        acc = join_taint(acc, t)
    for t in neg_pred_taints:
        acc = join_taint(acc, t)
    return acc


def allow_sink(taint: TaintLevel, sink: SinkKind) -> bool:
    """Block untrusted provenance on every privileged sink (`shell`, `network`, `db_write`, `elevation`)."""
    if taint is TaintLevel.TRUSTED_CONTROL:
        return True
    return sink is SinkKind.READ_ONLY


@dataclass(frozen=True, slots=True)
class Lit:
    """Ground literal pairing an atom identifier with its predicate identifier."""

    atom: int
    pred: int


@dataclass(frozen=True, slots=True)
class DatalogRule:
    """First-class retractable ground Datalog rule."""

    rule_id: int
    head: Lit
    pos_body: tuple[Lit, ...] = ()
    neg_body: tuple[Lit, ...] = ()
    rule_taint: TaintLevel = TaintLevel.TRUSTED_CONTROL


@dataclass(frozen=True, slots=True)
class DerivedAtom:
    """Materialized derived fact with well-founded rank and exact provenance taint."""

    atom: int
    pred: int
    rank: int
    taint: TaintLevel

    def to_dict(self) -> dict[str, Any]:
        return {
            "atom": self.atom,
            "pred": self.pred,
            "rank": self.rank,
            "taint": self.taint.to_wire(),
        }


@dataclass(frozen=True, slots=True)
class StratumPlan:
    """Constructive stratum assignment `PredId -> stratum`."""

    strata: dict[int, int]
    max_stratum: int

    def stratum_of(self, pred: int) -> int:
        return self.strata.get(pred, 0)


def compute_stratum_plan(rules: Sequence[DatalogRule]) -> StratumPlan | None:
    """Bellman-Ford stratification solver returning `None` iff a negative cycle exists."""
    preds: set[int] = set()
    for r in rules:
        preds.add(r.head.pred)
        for lit in r.pos_body:
            preds.add(lit.pred)
        for lit in r.neg_body:
            preds.add(lit.pred)
    n = len(preds)
    if n == 0:
        return StratumPlan(strata={}, max_stratum=0)

    smap = {p: 0 for p in preds}
    for _ in range(n):
        changed = False
        for r in rules:
            h_val = smap[r.head.pred]
            for lit in r.pos_body:
                pv = smap[lit.pred]
                if pv > h_val:
                    h_val = pv
                    changed = True
            for lit in r.neg_body:
                nv = smap[lit.pred] + 1
                if nv > h_val:
                    h_val = nv
                    changed = True
            if h_val >= n:
                return None
            smap[r.head.pred] = h_val
        if not changed:
            break

    max_s = 0
    for r in rules:
        h_val = smap[r.head.pred]
        for lit in r.pos_body:
            if smap[lit.pred] > h_val:
                return None
        for lit in r.neg_body:
            if smap[lit.pred] + 1 > h_val:
                return None
        if h_val > max_s:
            max_s = h_val
    return StratumPlan(strata=smap, max_stratum=max_s)


def canonical_state_payload(
    epoch: int,
    derived: Sequence[DerivedAtom],
    active_rule_ids: Iterable[int],
    neg_tainted_preds: Iterable[int],
) -> str:
    """Canonical serialization string shared bit-for-bit across Lean 4.37.0, C++20, and Python."""
    sorted_derived = sorted(derived, key=lambda d: d.atom)
    d_part = ";".join(
        f"{d.atom}:{d.pred}:{d.rank}:{0 if d.taint is TaintLevel.TRUSTED_CONTROL else 1}"
        for d in sorted_derived
    )
    r_part = ",".join(str(x) for x in sorted(set(active_rule_ids)))
    n_part = ",".join(str(x) for x in sorted(set(neg_tainted_preds)))
    return f"dg.v1|e={epoch}|d={d_part}|r={r_part}|n={n_part}"


def compute_state_sha256(
    epoch: int,
    derived: Sequence[DerivedAtom],
    active_rule_ids: Iterable[int],
    neg_tainted_preds: Iterable[int],
) -> str:
    """Canonical FIPS 180-4 SHA-256 hex digest of the materialized session state."""
    payload = canonical_state_payload(epoch, derived, active_rule_ids, neg_tainted_preds)
    return hashlib.sha256(payload.encode("utf-8")).hexdigest()


def receipt_badge(complete: bool, taint: TaintLevel) -> str:
    """Deterministic badge summarizing a freshly issued `ObligationReceipt`."""
    if not complete:
        return "INCOMPLETE_UNPROVEN"
    if taint is TaintLevel.UNTRUSTED_DATA:
        return "TAINTED_UNTRUSTED"
    return "VERIFIED_TRUSTED"


@dataclass(frozen=True, slots=True)
class ObligationReceipt:
    """Epoch- and SHA-256-stamped query obligation receipt (`arXiv:2611.36738`)."""

    fact_id: int
    snap_epoch: int
    state_sha256: str
    complete: bool
    taint: TaintLevel
    proof_rank: int
    badge: str = ""

    def __post_init__(self) -> None:
        if not self.badge:
            object.__setattr__(self, "badge", receipt_badge(self.complete, self.taint))

    def to_dict(self) -> dict[str, Any]:
        return {
            "atom": self.fact_id,
            "snap_epoch": self.snap_epoch,
            "state_sha256": self.state_sha256,
            "complete": self.complete,
            "taint": self.taint.to_wire(),
            "proof_rank": self.proof_rank,
            "badge": self.badge,
        }

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> ObligationReceipt:
        return cls(
            fact_id=int(data["atom"]),
            snap_epoch=int(data["snap_epoch"]),
            state_sha256=str(data["state_sha256"]),
            complete=bool(data["complete"]),
            taint=TaintLevel.from_wire(data["taint"]),
            proof_rank=int(data["proof_rank"]),
            badge=str(data.get("badge", "")),
        )


@dataclass(frozen=True, slots=True)
class MonitorStats:
    """Snapshot of BT-2 risk-budget and recovery-harm monitor telemetry."""

    epoch: int
    budget_total: int
    budget_spent: int
    cumulative_debited: int
    replenishments_used: int
    escrow_child: bool
    partial_exec_pending: bool
    read_probe_observed: bool
    undo_receipt_observed: bool
    in_tx: bool

    def to_dict(self) -> dict[str, Any]:
        return {
            "epoch": self.epoch,
            "budget_total": self.budget_total,
            "budget_spent": self.budget_spent,
            "cumulative_debited": self.cumulative_debited,
            "replenishments_used": self.replenishments_used,
            "escrow_child": self.escrow_child,
            "partial_exec_pending": self.partial_exec_pending,
            "read_probe_observed": self.read_probe_observed,
            "undo_receipt_observed": self.undo_receipt_observed,
            "in_tx": self.in_tx,
        }
