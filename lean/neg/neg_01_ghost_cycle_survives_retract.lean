-- NEGATIVE CONTROL 01 (MUST FAIL KERNEL ELABORATION WITH GENUINE `decide` REFUTATION):
-- Falsely claims atom `2` survives in a 2-node cycle (`2 :- 1`, `1 :- 2`) after base fact `1` is retracted.
import InhabitationAndRefinement

open DatalogGuard.Core
open DatalogGuard.Refinement

def neg01Rules : List DatalogRule := [
  { ruleId := 1, head := { atom := 2, pred := 0 },
    posBody := [{ atom := 1, pred := 0 }], negBody := [], ruleTaint := .trustedControl },
  { ruleId := 2, head := { atom := 1, pred := 0 },
    posBody := [{ atom := 2, pred := 0 }], negBody := [], ruleTaint := .trustedControl }
]

theorem neg_01_ghost_cycle_survives_retract :
    (materializeStratified [] neg01Rules [1, 2] [] []).any (fun d => d.atom == 2) = true := by
  decide
