-- NEGATIVE CONTROL 08 (MUST FAIL KERNEL ELABORATION):
-- Falsely claims a 3rd verifier replenishment succeeds when `replenishmentsUsed = 2` (at hard cap).
import ObligationMonitor

open DatalogGuard.Monitor

theorem neg_08_bt2_third_replenish_exceeds_ceiling :
    (replenishOnVerifier
      { budgetTotal := 10, budgetSpent := 10, cumulativeDebited := 20,
        replenishmentsUsed := 2, maxReplenishments := 2,
        escrowChild := false, seenReceipts := [901, 902] }
      903 true 0).replenishmentsUsed = 3 := by
  decide
