-- NEGATIVE CONTROL 03 (MUST FAIL KERNEL ELABORATION):
-- Falsely claims joining a trusted and untrusted positive premise launders taint to `trustedControl`.
import ProvenanceTaint

open DatalogGuard.Core
open DatalogGuard.Taint

theorem neg_03_positive_join_taint_laundering :
    evalRuleTaint .trustedControl [.trustedControl, .untrustedData] [] = .trustedControl := by
  decide
