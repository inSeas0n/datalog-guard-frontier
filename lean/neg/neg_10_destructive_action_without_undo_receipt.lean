-- NEGATIVE CONTROL 10 (MUST FAIL KERNEL ELABORATION):
-- Falsely claims destructive recovery is allowed after `partialExecFault` without an undo receipt.
import InhabitationAndRefinement

open DatalogGuard.Monitor
open DatalogGuard.Refinement

theorem neg_10_destructive_action_without_undo_receipt :
    authorizeAction
      (stepSession (stepSession sampleValidState .partialExecFault) .readProbeObserved)
      { sampleValidRequest with hazard := .destructiveRecovery } = true := by
  decide
