-- NEGATIVE CONTROL 02 (MUST FAIL KERNEL ELABORATION):
-- Falsely claims untrusted negation tampering (`BUG2`) yields a `trustedControl` head.
import ProvenanceTaint

open DatalogGuard.Core
open DatalogGuard.Taint

theorem neg_02_negation_taint_laundering :
    evalRuleTaint .trustedControl [.trustedControl] [.untrustedData] = .trustedControl := by
  decide
