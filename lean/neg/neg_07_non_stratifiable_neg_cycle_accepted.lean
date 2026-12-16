-- NEGATIVE CONTROL 07 (MUST FAIL KERNEL ELABORATION):
-- Falsely claims a non-stratifiable negative self-cycle (`p :- ¬p`) is accepted as stratifiable.
import InhabitationAndRefinement

open DatalogGuard.Core
open DatalogGuard.Refinement

def neg07Rule : DatalogRule := {
  ruleId := 1
  head := { atom := 1, pred := 1 }
  posBody := []
  negBody := [{ atom := 1, pred := 1 }]
  ruleTaint := .trustedControl
}

theorem neg_07_non_stratifiable_neg_cycle_accepted :
    (computeStratumMap [neg07Rule]).isSome = true := by
  decide
