-- NEGATIVE CONTROL 06 (MUST FAIL KERNEL ELABORATION WITH GENUINE `decide` REFUTATION):
-- Falsely claims transitive derived view `atom 12` survives after deactivating upstream rule `1`.
import InhabitationAndRefinement

open DatalogGuard.Core
open DatalogGuard.Refinement

def neg06Rules : List DatalogRule := [
  { ruleId := 1, head := { atom := 11, pred := 1 },
    posBody := [{ atom := 10, pred := 0 }], negBody := [], ruleTaint := .trustedControl },
  { ruleId := 2, head := { atom := 12, pred := 2 },
    posBody := [{ atom := 11, pred := 1 }], negBody := [], ruleTaint := .trustedControl }
]

def neg06Base : List BaseFact := [
  { atom := 10, pred := 0, taint := .trustedControl }
]

theorem neg_06_orphan_transitive_view_after_rule_retract :
    (materializeStratified neg06Base neg06Rules [2] [] []).any (fun d => d.atom == 12) = true := by
  decide
