import DatalogCore
import DRedRetraction
import ProvenanceTaint
import ObligationMonitor
import InhabitationAndRefinement

/-!
# VerifyAxioms: Kernel Axiom Audit for All Public Theorems in `DatalogGuard v1.0.0`

Audited strictly sequentially after `lake build` (`concurrency: 1`).
Requirement (`W2`): zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`,
zero custom axioms, and zero `Classical.choice` across the entire constructive tower.
-/

-- Module 1: DatalogCore
#print axioms DatalogGuard.Core.ruleStratifiedBool_iff
#print axioms DatalogGuard.Core.programStratifiedBool_iff
#print axioms DatalogGuard.Core.no_self_neg_cycle
#print axioms DatalogGuard.Core.no_mutual_neg_cycle
#print axioms DatalogGuard.Core.immediateConsequence_mono
#print axioms DatalogGuard.Core.derivable_mono

-- Module 2: DRedRetraction
#print axioms DatalogGuard.DRed.well_founded_no_ghosts
#print axioms DatalogGuard.DRed.rank_no_two_cycle_ghost
#print axioms DatalogGuard.DRed.derivable_is_fixpoint
#print axioms DatalogGuard.DRed.derivable_le_any_closed
#print axioms DatalogGuard.DRed.dred_overdelete_rederive_exact
#print axioms DatalogGuard.DRed.dred_stratum_exact
#print axioms DatalogGuard.DRed.retract_rule_fires_iff
#print axioms DatalogGuard.DRed.retract_rule_eq_retract_guard
#print axioms DatalogGuard.DRed.retract_rule_cascades_transitive
#print axioms DatalogGuard.DRed.stratum_rule_fires_antimono_lower
#print axioms DatalogGuard.DRed.stratified_negation_retraction_unlock

-- Module 3: ProvenanceTaint
#print axioms DatalogGuard.Taint.taint_join_comm
#print axioms DatalogGuard.Taint.taint_join_assoc
#print axioms DatalogGuard.Taint.taint_join_idem
#print axioms DatalogGuard.Taint.taint_join_trusted_left
#print axioms DatalogGuard.Taint.taint_join_trusted_right
#print axioms DatalogGuard.Taint.taint_untrusted_absorbing_left
#print axioms DatalogGuard.Taint.taint_untrusted_absorbing_right
#print axioms DatalogGuard.Taint.taint_meet_comm
#print axioms DatalogGuard.Taint.taint_meet_assoc
#print axioms DatalogGuard.Taint.taint_meet_trusted_absorbing_left
#print axioms DatalogGuard.Taint.taint_meet_trusted_absorbing_right
#print axioms DatalogGuard.Taint.taint_distributive_join_meet
#print axioms DatalogGuard.Taint.joinList_mem_untrusted
#print axioms DatalogGuard.Taint.no_positive_taint_laundering
#print axioms DatalogGuard.Taint.no_negation_taint_laundering
#print axioms DatalogGuard.Taint.no_rule_injection_laundering
#print axioms DatalogGuard.Taint.meetDerivations_all_untrusted
#print axioms DatalogGuard.Taint.meetDerivations_has_trusted
#print axioms DatalogGuard.Taint.no_handoff_chain_laundering

-- Module 4: ObligationMonitor
#print axioms DatalogGuard.Monitor.stale_epoch_rejected
#print axioms DatalogGuard.Monitor.tampered_digest_rejected
#print axioms DatalogGuard.Monitor.incomplete_obligation_rejected
#print axioms DatalogGuard.Monitor.tainted_privileged_sink_rejected
#print axioms DatalogGuard.Monitor.mutate_invalidates_prior_receipt
#print axioms DatalogGuard.Monitor.bt2_eff_max_hard_ceiling
#print axioms DatalogGuard.Monitor.bt2_mutating_denied_when_exhausted
#print axioms DatalogGuard.Monitor.bt2_replay_receipt_cannot_replenish
#print axioms DatalogGuard.Monitor.bt2_replenish_hard_cap
#print axioms DatalogGuard.Monitor.bt2_escrow_child_cannot_replenish
#print axioms DatalogGuard.Monitor.bt2_step_preserves_invariant
#print axioms DatalogGuard.Monitor.bt2_replenish_preserves_invariant
#print axioms DatalogGuard.Monitor.bt2_global_cumulative_risk_ceiling
#print axioms DatalogGuard.Monitor.recovery_destructive_requires_undo
#print axioms DatalogGuard.Monitor.recovery_new_fault_blocks_destructive
#print axioms DatalogGuard.Monitor.denied_action_leaves_state_unchanged
#print axioms DatalogGuard.Monitor.rollback_restores_exact_snapshot
#print axioms DatalogGuard.Monitor.begin_mutate_rollback_exact
#print axioms DatalogGuard.Monitor.stepSession_preserves_invariant
#print axioms DatalogGuard.Monitor.runSessionTrace_preserves_all_invariants

-- Module 5: InhabitationAndRefinement
#print axioms DatalogGuard.Refinement.inhab_stratified_program
#print axioms DatalogGuard.Refinement.inhab_rank_supported
#print axioms DatalogGuard.Refinement.inhab_rule_retract_cascade
#print axioms DatalogGuard.Refinement.inhab_negation_unlock
#print axioms DatalogGuard.Refinement.inhab_negation_taint_block
#print axioms DatalogGuard.Refinement.inhab_authorized_action
