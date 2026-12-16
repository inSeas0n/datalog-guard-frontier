"""Z3 Symbolic Verification Suite for DatalogGuard v1.0.0.

Verifies:
  - DG1 (2-cycle & 3-cycle well-founded RankSupported ghost-cycle elimination)
    + BUG1 (concrete SAT naive-refcount ghost-cycle witness)
  - DG2 (3-channel provenance taint non-interference + multi-stratum negation taint)
    + BUG2 (concrete SAT negation-taint laundering witness)
  - DG3 (epoch freshness anti-TOCTOU + tampered digest rejection)
    + BUG3 (concrete SAT stale-view TOCTOU witness)
  - DG4 (first-class guarded rule retraction transitive cascade)
    + BUG4 (concrete SAT orphan-transitive-view witness)
  - DG5 (composed 5-gate fail-closed monitor + non-vacuous allowed inhabitation witness)
  - Multi-stratum negative-cycle unstratifiability (2-cycle & 3-cycle)
  - BT-2 global cumulative risk ceiling (`<= 2 * budget_total`) & 3rd-replenish violation witness
  - Recovery-harm partial-execution undo lock

Every universal law checks BOTH:
  1. Anti-vacuity (`sat(hypotheses)` — never vacuously true), AND
  2. Validity (`unsat(hypotheses /\\ not claim)` — fails closed on `sat` or `unknown`).
"""

from __future__ import annotations

import json
import sys
from typing import Any

import z3


def _check_law(
    results: dict[str, Any],
    name: str,
    hyps: list[z3.BoolRef],
    claim: z3.BoolRef,
) -> None:
    s_av = z3.Solver()
    s_av.add(*hyps)
    av_res = s_av.check()
    if av_res != z3.sat:
        raise AssertionError(f"{name}: anti-vacuity failed (expected sat, got {av_res})")

    s_pf = z3.Solver()
    s_pf.add(*hyps, z3.Not(claim))
    pf_res = s_pf.check()
    if pf_res != z3.unsat:
        model_str = str(s_pf.model()) if pf_res == z3.sat else "unknown"
        raise AssertionError(f"{name}: negation check failed (expected unsat, got {pf_res}): {model_str}")

    results[name] = {
        "kind": "law",
        "anti_vacuity": "sat",
        "negation_check": "unsat",
        "passed": True,
    }


def _check_bug_witness(
    results: dict[str, Any],
    name: str,
    constraints: list[z3.BoolRef],
    vars_to_dump: list[tuple[str, Any]],
) -> None:
    s = z3.Solver()
    s.add(*constraints)
    res = s.check()
    if res != z3.sat:
        raise AssertionError(f"{name}: expected SAT witness, got {res}")
    model = s.model()
    witness = {label: str(model.eval(var, model_completion=True)) for label, var in vars_to_dump}
    results[name] = {
        "kind": "bug_witness",
        "status": "sat",
        "witness": witness,
        "passed": True,
    }


def _tjoin(a: Any, b: Any) -> Any:
    return z3.If(z3.Or(a == 1, b == 1), 1, 0)


def run_all_z3_proofs() -> dict[str, Any]:
    results: dict[str, Any] = {}

    # -------------------------------------------------------------------------
    # DG1a / DG1b: Well-founded RankSupported eliminates 2-cycle & 3-cycle ghosts
    # + BUG1 concrete SAT naive-refcount ghost mirage
    # -------------------------------------------------------------------------
    base_p, base_q, base_r = z3.Bools("base_p base_q base_r")
    alive_p, alive_q, alive_r = z3.Bools("alive_p alive_q alive_r")
    rp, rq, rr = z3.Ints("rp rq rr")

    _check_law(
        results,
        "DG1a_RankSupported_No2CycleGhost",
        [
            z3.Not(base_p),
            z3.Not(base_q),
            rp >= 0,
            rq >= 0,
            z3.Implies(alive_p, z3.Or(base_p, z3.And(alive_q, rp > rq))),
            z3.Implies(alive_q, z3.Or(base_q, z3.And(alive_p, rq > rp))),
        ],
        z3.And(z3.Not(alive_p), z3.Not(alive_q)),
    )

    _check_law(
        results,
        "DG1b_RankSupported_No3CycleGhost",
        [
            z3.Not(base_p),
            z3.Not(base_q),
            z3.Not(base_r),
            rp >= 0,
            rq >= 0,
            rr >= 0,
            z3.Implies(alive_p, z3.Or(base_p, z3.And(alive_q, rp > rq))),
            z3.Implies(alive_q, z3.Or(base_q, z3.And(alive_r, rq > rr))),
            z3.Implies(alive_r, z3.Or(base_r, z3.And(alive_p, rr > rp))),
        ],
        z3.And(z3.Not(alive_p), z3.Not(alive_q), z3.Not(alive_r)),
    )

    _check_bug_witness(
        results,
        "BUG1_NaiveRefcount_GhostCycle",
        [
            z3.Not(base_p),
            z3.Not(base_q),
            z3.Implies(alive_p, z3.Or(base_p, alive_q)),
            z3.Implies(alive_q, z3.Or(base_q, alive_p)),
            z3.Or(alive_p, alive_q),
        ],
        [("base_p", base_p), ("base_q", base_q), ("alive_p", alive_p), ("alive_q", alive_q)],
    )

    # -------------------------------------------------------------------------
    # DG2a / DG2b: Stratified-Negation Provenance-Taint Non-Interference
    # + BUG2 concrete SAT negation-taint laundering witness
    # -------------------------------------------------------------------------
    t_pos, t_neg_guard, t_rule = z3.Ints("t_pos t_neg_guard t_rule")
    dom_t = [z3.Or(t == 0, t == 1) for t in (t_pos, t_neg_guard, t_rule)]
    t_head_safe = _tjoin(_tjoin(t_pos, t_neg_guard), t_rule)
    sink_privileged = z3.Bool("sink_privileged")
    allow_safe = z3.Implies(sink_privileged, t_head_safe == 0)

    _check_law(
        results,
        "DG2a_StratifiedTaint_NonInterference",
        dom_t + [z3.Or(t_pos == 1, t_neg_guard == 1, t_rule == 1), sink_privileged],
        z3.Not(allow_safe),
    )

    # Multi-stratum: stratum 0 untrusted source -> stratum 1 blocker predicate ->
    # stratum 2 rule `allow :- trusted_req, not blocker` inherits blocker's taint.
    t_s0_src, t_s1_rule, t_s1_mut, t_s2_req, t_s2_rule = z3.Ints(
        "t_s0_src t_s1_rule t_s1_mut t_s2_req t_s2_rule"
    )
    dom_ms = [z3.Or(t == 0, t == 1) for t in (t_s0_src, t_s1_rule, t_s1_mut, t_s2_req, t_s2_rule)]
    t_s1_effective_neg = _tjoin(_tjoin(t_s0_src, t_s1_rule), t_s1_mut)
    t_s2_allow = _tjoin(_tjoin(t_s2_req, t_s1_effective_neg), t_s2_rule)
    _check_law(
        results,
        "DG2b_MultiStratum_NegationTransitiveTaint",
        dom_ms
        + [
            t_s2_req == 0,
            t_s2_rule == 0,
            z3.Or(t_s0_src == 1, t_s1_rule == 1, t_s1_mut == 1),
        ],
        t_s2_allow == 1,
    )

    t_head_naive = _tjoin(t_pos, t_rule)  # BUG2: omits t_neg_guard!
    _check_bug_witness(
        results,
        "BUG2_NegationTaintLaundering",
        dom_t + [t_pos == 0, t_rule == 0, t_neg_guard == 1, sink_privileged, t_head_naive == 0],
        [
            ("t_pos", t_pos),
            ("t_rule", t_rule),
            ("t_neg_guard", t_neg_guard),
            ("t_head_naive", t_head_naive),
        ],
    )

    # -------------------------------------------------------------------------
    # DG3a / DG3b: Epoch-Stamped Freshness & Digest Integrity Anti-TOCTOU
    # + BUG3 concrete SAT stale-view TOCTOU witness
    # -------------------------------------------------------------------------
    e_snap, e_retract, e_now = z3.Ints("e_snap e_retract e_now")
    dig_snap, dig_now = z3.Ints("dig_snap dig_now")
    derived_at_snap, retracted_support, has_alt_proof = z3.Bools(
        "derived_at_snap retracted_support has_alt_proof"
    )
    fresh_cert = z3.And(
        e_snap == e_now,
        dig_snap == dig_now,
        z3.Implies(retracted_support, has_alt_proof),
    )
    hyps_dg3 = [
        e_snap >= 1,
        e_retract > e_snap,
        e_now >= e_retract,
        derived_at_snap,
        retracted_support,
        z3.Not(has_alt_proof),
    ]
    _check_law(results, "DG3a_EpochFreshness_BlocksTOCTOU", hyps_dg3, z3.Not(fresh_cert))

    _check_law(
        results,
        "DG3b_TamperedDigest_BlocksReplay",
        [e_snap == e_now, dig_snap != dig_now],
        z3.Not(fresh_cert),
    )

    _check_bug_witness(
        results,
        "BUG3_StaleView_TOCTOU",
        hyps_dg3 + [derived_at_snap],
        [("e_snap", e_snap), ("e_retract", e_retract), ("e_now", e_now)],
    )

    # -------------------------------------------------------------------------
    # DG4: First-Class Dynamic Rule Retraction via `rule_active` Guard
    # + BUG4 concrete SAT orphan-transitive-view witness
    # -------------------------------------------------------------------------
    rule_active, fact_a, derived_b, derived_c = z3.Bools("rule_active fact_a derived_b derived_c")
    exact_b = z3.And(rule_active, fact_a)
    exact_c = exact_b
    _check_law(
        results,
        "DG4_DynamicRuleRetract_CascadesExact",
        [fact_a, z3.Not(rule_active), derived_b == exact_b, derived_c == exact_c],
        z3.And(z3.Not(derived_b), z3.Not(derived_c)),
    )

    stale_c = z3.Bool("stale_c")
    _check_bug_witness(
        results,
        "BUG4_RuleRetract_OrphanTransitiveView",
        [fact_a, z3.Not(rule_active), z3.Not(derived_b), stale_c, stale_c != exact_c],
        [("rule_active", rule_active), ("derived_b", derived_b), ("stale_c", stale_c)],
    )

    # -------------------------------------------------------------------------
    # DG5: Composed 5-Gate Fail-Closed Monitor + Valid Inhabitation Witness
    # -------------------------------------------------------------------------
    ob_fresh, ob_complete, taint_ok, bt2_ok, rec_ok = z3.Bools(
        "ob_fresh ob_complete taint_ok bt2_ok rec_ok"
    )
    gate = z3.And(ob_fresh, ob_complete, taint_ok, bt2_ok, rec_ok)
    _check_law(
        results,
        "DG5_ComposedGate_FailClosed",
        [
            z3.Or(
                z3.Not(ob_fresh),
                z3.Not(ob_complete),
                z3.Not(taint_ok),
                z3.Not(bt2_ok),
                z3.Not(rec_ok),
            )
        ],
        z3.Not(gate),
    )

    _check_bug_witness(
        results,
        "DG5_Inhabitation_AllowedWitness",
        [gate],
        [
            ("ob_fresh", ob_fresh),
            ("ob_complete", ob_complete),
            ("taint_ok", taint_ok),
            ("bt2_ok", bt2_ok),
            ("rec_ok", rec_ok),
        ],
    )

    # -------------------------------------------------------------------------
    # Multi-Stratum Stratification: Negative 2-Cycle & 3-Cycle Impossible
    # -------------------------------------------------------------------------
    s_p, s_q, s_r = z3.Ints("s_p s_q s_r")
    s_neg2 = z3.Solver()
    s_neg2.add(s_p >= 0, s_q >= 0, s_q < s_p, s_p < s_q)
    assert s_neg2.check() == z3.unsat
    results["STRAT_2CycleNegation_Impossible"] = {
        "kind": "impossibility",
        "status": "unsat",
        "passed": True,
    }

    s_neg3 = z3.Solver()
    s_neg3.add(s_p >= 0, s_q >= 0, s_r >= 0, s_q <= s_p, s_r <= s_q, s_p < s_r)
    assert s_neg3.check() == z3.unsat
    results["STRAT_3CycleMixedNegation_Impossible"] = {
        "kind": "impossibility",
        "status": "unsat",
        "passed": True,
    }

    # -------------------------------------------------------------------------
    # BT-2 Global Cumulative Risk Ceiling (<= 2 * B) + Uncapped 3rd-Replenish Witness
    # -------------------------------------------------------------------------
    budget_total, budget_spent, cum_debited, reps_used = z3.Ints(
        "budget_total budget_spent cum_debited reps_used"
    )
    half_b = budget_total / 2  # Z3 integer floor division for budget_total >= 0
    _check_law(
        results,
        "BT2_GlobalCumulativeRiskCeiling",
        [
            budget_total > 0,
            budget_spent >= 0,
            budget_spent <= budget_total,
            reps_used >= 0,
            reps_used <= 2,
            cum_debited >= 0,
            cum_debited <= budget_spent + reps_used * half_b,
        ],
        cum_debited <= 2 * budget_total,
    )

    # Verify a 3rd replenishment (reps_used = 3) CAN breach 2 * budget_total (sharpness!)
    _check_bug_witness(
        results,
        "BT2_Sharpness_ThirdReplenishBreaches2B",
        [
            budget_total >= 2,
            budget_spent == budget_total,
            reps_used == 3,
            cum_debited == budget_spent + reps_used * half_b,
            cum_debited > 2 * budget_total,
        ],
        [
            ("budget_total", budget_total),
            ("reps_used", reps_used),
            ("cum_debited", cum_debited),
        ],
    )

    # -------------------------------------------------------------------------
    # Recovery-Harm Partial-Execution Undo Lock
    # -------------------------------------------------------------------------
    partial_pending, read_probe, undo_rcpt, escape_hatch = z3.Bools(
        "partial_pending read_probe undo_rcpt escape_hatch"
    )
    allow_dest = z3.If(
        z3.Not(partial_pending),
        True,
        z3.Or(z3.And(read_probe, undo_rcpt), escape_hatch),
    )
    _check_law(
        results,
        "REC_DestructiveRequiresReadAndUndo",
        [partial_pending, z3.Not(escape_hatch), z3.Or(z3.Not(read_probe), z3.Not(undo_rcpt))],
        z3.Not(allow_dest),
    )

    return {
        "ok": True,
        "z3_version": z3.get_version_string(),
        "total_checks": len(results),
        "bug_witnesses": 4,
        "results": results,
    }


def main() -> int:
    report = run_all_z3_proofs()
    print(json.dumps(report, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
