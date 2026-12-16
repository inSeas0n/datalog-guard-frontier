"""Pure-Python reference mirror of the stratified DRed + negation-taint + monitor engine.

Matches Lean 4.37.0 (`lean/InhabitationAndRefinement.lean`) and C++20/AVX-512
(`csrc/datalog_guard_core.cpp`) bit-for-bit across all golden vectors.
"""

from __future__ import annotations

import copy
from dataclasses import dataclass, field

from .ir import (
    DatalogRule,
    DerivedAtom,
    MonitorStats,
    ObligationReceipt,
    RecoveryHazard,
    SinkKind,
    StratumPlan,
    TaintLevel,
    ToolAccessClass,
    allow_sink,
    compute_state_sha256,
    compute_stratum_plan,
    eval_rule_taint,
    meet_taint,
)

BT2_HARD_MAX_REPLENISHMENTS = 2


@dataclass
class _BT2State:
    budget_total: int = 10
    budget_spent: int = 0
    cumulative_debited: int = 0
    replenishments_used: int = 0
    max_replenishments: int = 2
    escrow_child: bool = False
    seen_receipts: set[int] = field(default_factory=set)

    def eff_max_replenishments(self) -> int:
        if self.max_replenishments == 0 or self.max_replenishments > BT2_HARD_MAX_REPLENISHMENTS:
            return BT2_HARD_MAX_REPLENISHMENTS
        return self.max_replenishments

    def check_permit(self, access_class: ToolAccessClass, cost: int) -> bool:
        if access_class is ToolAccessClass.PURE_READ_ONLY:
            return True
        return self.budget_total > 0 and self.budget_spent + cost <= self.budget_total

    def step_permit(self, access_class: ToolAccessClass, cost: int) -> None:
        if access_class is ToolAccessClass.PURE_READ_ONLY:
            return
        if self.check_permit(access_class, cost):
            self.budget_spent += cost
            self.cumulative_debited += cost

    def replenish(self, receipt_id: int, verifier_ok: bool, exit_code: int) -> bool:
        eff_max = self.eff_max_replenishments()
        delta = min(self.budget_spent, self.budget_total // 2)
        if (
            receipt_id == 0
            or not verifier_ok
            or exit_code != 0
            or self.escrow_child
            or self.budget_total == 0
            or self.budget_spent == 0
            or self.replenishments_used >= eff_max
            or receipt_id in self.seen_receipts
            or delta == 0
        ):
            return False
        self.budget_spent -= delta
        self.replenishments_used += 1
        self.max_replenishments = eff_max
        self.seen_receipts.add(receipt_id)
        return True


@dataclass
class _RecoveryState:
    partial_exec_pending: bool = False
    read_probe_observed: bool = False
    undo_receipt_observed: bool = False
    explicit_escape_hatch: bool = False
    strict_append_dedup: bool = True
    seen_append_fingerprints: set[int] = field(default_factory=set)

    def allow(self, hazard: RecoveryHazard, fingerprint: int) -> bool:
        if hazard in (RecoveryHazard.IDEMPOTENT_READ, RecoveryHazard.REVERSIBLE_WRITE):
            return True
        if hazard is RecoveryHazard.NON_IDEMPOTENT_APPEND:
            return not (self.strict_append_dedup and fingerprint in self.seen_append_fingerprints)
        if hazard is RecoveryHazard.DESTRUCTIVE_RECOVERY:
            if not self.partial_exec_pending:
                return True
            return (
                self.read_probe_observed and self.undo_receipt_observed
            ) or self.explicit_escape_hatch
        return False

    def step(self, hazard: RecoveryHazard, fingerprint: int) -> None:
        if not self.allow(hazard, fingerprint):
            return
        if hazard is RecoveryHazard.IDEMPOTENT_READ:
            self.read_probe_observed = True
        elif hazard is RecoveryHazard.NON_IDEMPOTENT_APPEND:
            self.seen_append_fingerprints.add(fingerprint)
        elif hazard is RecoveryHazard.DESTRUCTIVE_RECOVERY:
            self.partial_exec_pending = False
            self.read_probe_observed = False
            self.undo_receipt_observed = False


@dataclass
class _BaseFact:
    atom: int
    pred: int
    taint: TaintLevel


@dataclass
class _EngineSnapshot:
    epoch: int
    base_facts: dict[int, _BaseFact]
    rules: dict[int, DatalogRule]
    active_rule_ids: set[int]
    neg_tainted_preds: set[int]
    stratum_plan: StratumPlan
    derived: dict[int, DerivedAtom]
    bt2: _BT2State
    recovery: _RecoveryState


class RefDatalogEngine:
    """Pure-Python reference mirror implementing stratified DRed + negation-taint + monitor."""

    def __init__(self, budget_total: int = 10, escrow_child: bool = False) -> None:
        self._epoch: int = 0
        self._base_facts: dict[int, _BaseFact] = {}
        self._rules: dict[int, DatalogRule] = {}
        self._active_rule_ids: set[int] = set()
        self._neg_tainted_preds: set[int] = set()
        self._stratum_plan: StratumPlan = StratumPlan(strata={}, max_stratum=0)
        self._derived: dict[int, DerivedAtom] = {}
        self._bt2 = _BT2State(budget_total=budget_total, escrow_child=escrow_child)
        self._recovery = _RecoveryState()
        self._tx_snap: _EngineSnapshot | None = None
        self._cached_digest: str | None = None

    def close(self) -> None:
        """No-op resource cleanup matching `NativeDatalogEngine`."""

    def __enter__(self) -> RefDatalogEngine:
        return self

    def __exit__(self, *_: object) -> None:
        self.close()

    @property
    def epoch(self) -> int:
        return self._epoch

    def state_sha256(self) -> str:
        if self._cached_digest is None:
            self._cached_digest = compute_state_sha256(
                self._epoch,
                list(self._derived.values()),
                self._active_rule_ids,
                self._neg_tainted_preds,
            )
        return self._cached_digest

    def _rematerialize(self) -> None:
        active_rules = [self._rules[rid] for rid in sorted(self._active_rule_ids) if rid in self._rules]
        plan = compute_stratum_plan(active_rules)
        assert plan is not None, "Active rule set must remain stratifiable"
        self._stratum_plan = plan

        cur: dict[int, DerivedAtom] = {}
        for s in range(plan.max_stratum + 1):
            lower_snap = dict(cur)
            untrusted_lower_preds = {
                d.pred for d in lower_snap.values() if d.taint is TaintLevel.UNTRUSTED_DATA
            }

            # Seed base facts belonging to stratum s
            for bf in self._base_facts.values():
                if plan.stratum_of(bf.pred) == s:
                    existing = cur.get(bf.atom)
                    if existing is None:
                        cur[bf.atom] = DerivedAtom(
                            atom=bf.atom, pred=bf.pred, rank=0, taint=bf.taint
                        )
                    else:
                        cur[bf.atom] = DerivedAtom(
                            atom=existing.atom,
                            pred=existing.pred,
                            rank=min(existing.rank, 0),
                            taint=meet_taint(existing.taint, bf.taint),
                        )

            stratum_rules = [r for r in active_rules if plan.stratum_of(r.head.pred) == s]
            while True:
                changed = False
                for r in stratum_rules:
                    if any(nl.atom in lower_snap for nl in r.neg_body):
                        continue
                    pos_taints: list[TaintLevel] = []
                    max_r = 0
                    pos_ok = True
                    for pl in r.pos_body:
                        dep = cur.get(pl.atom)
                        if dep is None:
                            pos_ok = False
                            break
                        if dep.rank > max_r:
                            max_r = dep.rank
                        pos_taints.append(dep.taint)
                    if not pos_ok:
                        continue

                    neg_taints = [
                        TaintLevel.UNTRUSTED_DATA
                        if (nl.pred in self._neg_tainted_preds or nl.pred in untrusted_lower_preds)
                        else TaintLevel.TRUSTED_CONTROL
                        for nl in r.neg_body
                    ]
                    cand_rank = 1 + max_r
                    cand_taint = eval_rule_taint(r.rule_taint, pos_taints, neg_taints)
                    existing = cur.get(r.head.atom)
                    if existing is None:
                        cur[r.head.atom] = DerivedAtom(
                            atom=r.head.atom, pred=r.head.pred, rank=cand_rank, taint=cand_taint
                        )
                        changed = True
                    else:
                        nr = min(existing.rank, cand_rank)
                        nt = meet_taint(existing.taint, cand_taint)
                        if nr != existing.rank or nt != existing.taint:
                            cur[r.head.atom] = DerivedAtom(
                                atom=existing.atom, pred=existing.pred, rank=nr, taint=nt
                            )
                            changed = True
                if not changed:
                    break

        self._derived = cur
        self._cached_digest = None

    def assert_fact(self, atom: int, pred: int, taint: TaintLevel = TaintLevel.TRUSTED_CONTROL) -> None:
        self._epoch += 1
        if taint is TaintLevel.UNTRUSTED_DATA:
            self._neg_tainted_preds.add(pred)
        existing = self._base_facts.get(atom)
        if existing is not None:
            existing.taint = meet_taint(existing.taint, taint)
        else:
            self._base_facts[atom] = _BaseFact(atom=atom, pred=pred, taint=taint)
        self._rematerialize()

    def retract_fact(
        self, atom: int, pred: int, actor_taint: TaintLevel = TaintLevel.TRUSTED_CONTROL
    ) -> None:
        self._epoch += 1
        if actor_taint is TaintLevel.UNTRUSTED_DATA:
            self._neg_tainted_preds.add(pred)
        self._base_facts.pop(atom, None)
        self._rematerialize()

    def assert_rule(self, rule: DatalogRule) -> bool:
        trial_rules = dict(self._rules)
        trial_rules[rule.rule_id] = rule
        trial_active = set(self._active_rule_ids)
        trial_active.add(rule.rule_id)
        active_list = [trial_rules[rid] for rid in sorted(trial_active)]
        plan = compute_stratum_plan(active_list)
        if plan is None:
            return False  # fail-closed: state & epoch unchanged
        self._epoch += 1
        self._rules = trial_rules
        self._active_rule_ids = trial_active
        if rule.rule_taint is TaintLevel.UNTRUSTED_DATA:
            self._neg_tainted_preds.add(rule.head.pred)
        self._rematerialize()
        return True

    def retract_rule(
        self, rule_id: int, actor_taint: TaintLevel = TaintLevel.TRUSTED_CONTROL
    ) -> None:
        self._epoch += 1
        r = self._rules.get(rule_id)
        if r is not None and actor_taint is TaintLevel.UNTRUSTED_DATA:
            self._neg_tainted_preds.add(r.head.pred)
        self._active_rule_ids.discard(rule_id)
        self._rematerialize()

    def get_derived(self) -> list[DerivedAtom]:
        return sorted(self._derived.values(), key=lambda d: d.atom)

    def issue_receipt(self, atom: int) -> ObligationReceipt:
        digest = self.state_sha256()
        d = self._derived.get(atom)
        if d is not None:
            return ObligationReceipt(
                fact_id=d.atom,
                snap_epoch=self._epoch,
                state_sha256=digest,
                complete=True,
                taint=d.taint,
                proof_rank=d.rank,
            )
        return ObligationReceipt(
            fact_id=atom,
            snap_epoch=self._epoch,
            state_sha256=digest,
            complete=False,
            taint=TaintLevel.UNTRUSTED_DATA,
            proof_rank=0,
        )

    def authorize_action(
        self,
        receipt: ObligationReceipt,
        access_class: ToolAccessClass,
        risk_cost: int,
        hazard: RecoveryHazard,
        fingerprint: int,
        sink: SinkKind,
        *,
        apply_step: bool = True,
    ) -> bool:
        cur_digest = self.state_sha256()
        allowed = (
            receipt.snap_epoch == self._epoch
            and receipt.state_sha256 == cur_digest
            and receipt.complete
            and allow_sink(receipt.taint, sink)
            and self._bt2.check_permit(access_class, risk_cost)
            and self._recovery.allow(hazard, fingerprint)
        )
        if allowed and apply_step:
            self._bt2.step_permit(access_class, risk_cost)
            self._recovery.step(hazard, fingerprint)
        return allowed

    def verifier_receipt(self, receipt_id: int, verifier_ok: bool, exit_code: int) -> bool:
        return self._bt2.replenish(receipt_id, verifier_ok, exit_code)

    def record_partial_exec_fault(self) -> None:
        self._recovery.partial_exec_pending = True
        self._recovery.read_probe_observed = False
        self._recovery.undo_receipt_observed = False

    def record_read_probe(self) -> None:
        self._recovery.read_probe_observed = True

    def record_undo_receipt(self) -> None:
        self._recovery.undo_receipt_observed = True

    def begin_tx(self) -> bool:
        if self._tx_snap is not None:
            return False
        self._tx_snap = _EngineSnapshot(
            epoch=self._epoch,
            base_facts=copy.deepcopy(self._base_facts),
            rules=dict(self._rules),
            active_rule_ids=set(self._active_rule_ids),
            neg_tainted_preds=set(self._neg_tainted_preds),
            stratum_plan=StratumPlan(
                strata=dict(self._stratum_plan.strata),
                max_stratum=self._stratum_plan.max_stratum,
            ),
            derived=dict(self._derived),
            bt2=copy.deepcopy(self._bt2),
            recovery=copy.deepcopy(self._recovery),
        )
        return True

    def commit_tx(self) -> bool:
        self._tx_snap = None
        return True

    def rollback_tx(self) -> bool:
        if self._tx_snap is None:
            return False
        snap = self._tx_snap
        self._epoch = snap.epoch
        self._base_facts = snap.base_facts
        self._rules = snap.rules
        self._active_rule_ids = snap.active_rule_ids
        self._neg_tainted_preds = snap.neg_tainted_preds
        self._stratum_plan = snap.stratum_plan
        self._derived = snap.derived
        self._bt2 = snap.bt2
        self._recovery = snap.recovery
        self._tx_snap = None
        self._cached_digest = None
        return True

    def get_monitor_stats(self) -> MonitorStats:
        return MonitorStats(
            epoch=self._epoch,
            budget_total=self._bt2.budget_total,
            budget_spent=self._bt2.budget_spent,
            cumulative_debited=self._bt2.cumulative_debited,
            replenishments_used=self._bt2.replenishments_used,
            escrow_child=self._bt2.escrow_child,
            partial_exec_pending=self._recovery.partial_exec_pending,
            read_probe_observed=self._recovery.read_probe_observed,
            undo_receipt_observed=self._recovery.undo_receipt_observed,
            in_tx=self._tx_snap is not None,
        )
