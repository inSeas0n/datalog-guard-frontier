-- NEGATIVE CONTROL 05 (MUST FAIL KERNEL ELABORATION):
-- Falsely claims a stale epoch receipt (`snapEpoch = 1` vs `currentEpoch = 2`) passes `authorizeAction`.
import InhabitationAndRefinement

open DatalogGuard.Monitor
open DatalogGuard.Refinement

theorem neg_05_stale_epoch_toctou_accepted :
    authorizeAction (stepSession sampleValidState (.mutateState sampleDigestV2)) sampleValidRequest = true := by
  decide
