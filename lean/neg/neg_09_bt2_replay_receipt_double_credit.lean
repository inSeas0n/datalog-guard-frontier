-- NEGATIVE CONTROL 09 (MUST FAIL KERNEL ELABORATION):
-- Falsely claims replaying an already-seen verifier `receiptId = 901` grants double credit.
import ObligationMonitor

open DatalogGuard.Monitor

theorem neg_09_bt2_replay_receipt_double_credit :
    (replenishOnVerifier
      { budgetTotal := 10, budgetSpent := 10, cumulativeDebited := 15,
        replenishmentsUsed := 1, maxReplenishments := 2,
        escrowChild := false, seenReceipts := [901] }
      901 true 0).budgetSpent = 5 := by
  decide
