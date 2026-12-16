-- NEGATIVE CONTROL 04 (MUST FAIL KERNEL ELABORATION):
-- Falsely claims an untrusted dynamic rule over trusted base facts produces `trustedControl`.
import ProvenanceTaint

open DatalogGuard.Core
open DatalogGuard.Taint

theorem neg_04_untrusted_rule_injection_laundering :
    evalRuleTaint .untrustedData [.trustedControl] [] = .trustedControl := by
  decide
