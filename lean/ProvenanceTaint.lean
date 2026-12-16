import DatalogCore

/-!
# ProvenanceTaint: Negation-Aware Absorbing-Taint Provenance Semiring (`DG2` / `BUG2` Closure)

Pure-`Init` Lean 4.37.0 formalization of `DatalogGuard`'s provenance-taint semiring over
stratified dynamic Datalog:
  - Absorbing join `joinTaint` (sequential premise combination: untrusted dominates trusted).
  - Independent-proof meet `meetTaint` (alternative derivations: an independent purely-trusted
    proof keeps the atom trusted, while if every active proof is untrusted, the atom is untrusted).
  - Three-channel rule firing taint `evalRuleTaint`:
        tau_fire(r) = tau(r) ⊔ (⊔_{b ∈ pos} tau(b)) ⊔ (⊔_{n ∈ neg} tau_neg(n))
  - Proves `no_positive_taint_laundering`, **`no_negation_taint_laundering`** (closing `BUG2`!),
    `no_rule_injection_laundering`, `meetDerivations_all_untrusted`, and
    `no_handoff_chain_laundering`.
-/

namespace DatalogGuard.Taint

open DatalogGuard.Core

/-- Absorbing join across premises within a single derivation (`untrustedData` absorbs). -/
def joinTaint (a b : TaintLevel) : TaintLevel :=
  match a, b with
  | .trustedControl, .trustedControl => .trustedControl
  | .trustedControl, .untrustedData => .untrustedData
  | .untrustedData, .trustedControl => .untrustedData
  | .untrustedData, .untrustedData => .untrustedData

/-- Meet across independent alternative derivations (`trustedControl` wins if an independent
    purely-trusted derivation exists). -/
def meetTaint (a b : TaintLevel) : TaintLevel :=
  match a, b with
  | .untrustedData, .untrustedData => .untrustedData
  | .untrustedData, .trustedControl => .trustedControl
  | .trustedControl, .untrustedData => .trustedControl
  | .trustedControl, .trustedControl => .trustedControl

/-- Fold `joinTaint` over a list of taint labels starting from `.trustedControl`. -/
def joinList (ts : List TaintLevel) : TaintLevel :=
  ts.foldl joinTaint .trustedControl

/-- Fold `meetTaint` over a list of alternative derivation taints starting from `.untrustedData`. -/
def meetDerivations (ds : List TaintLevel) : TaintLevel :=
  ds.foldl meetTaint .untrustedData

/-- Three-channel stratified-negation provenance taint for a rule firing:
    joins rule-origin taint, all positive-body premise taints, and all negated-predicate taints. -/
def evalRuleTaint
    (ruleTaint : TaintLevel)
    (posTaints : List TaintLevel)
    (negPredTaints : List TaintLevel) : TaintLevel :=
  joinTaint ruleTaint (joinTaint (joinList posTaints) (joinList negPredTaints))

/-- Multi-hop derivation / cross-agent handoff taint propagation. -/
def propagateHandoffChain (initial : TaintLevel) (hops : List TaintLevel) : TaintLevel :=
  hops.foldl joinTaint initial

-- =============================================================================
-- Semiring & Lattice Laws
-- =============================================================================

theorem taint_join_comm (a b : TaintLevel) :
    joinTaint a b = joinTaint b a := by
  cases a <;> cases b <;> rfl

theorem taint_join_assoc (a b c : TaintLevel) :
    joinTaint (joinTaint a b) c = joinTaint a (joinTaint b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem taint_join_idem (a : TaintLevel) :
    joinTaint a a = a := by
  cases a <;> rfl

theorem taint_join_trusted_left (a : TaintLevel) :
    joinTaint .trustedControl a = a := by
  cases a <;> rfl

theorem taint_join_trusted_right (a : TaintLevel) :
    joinTaint a .trustedControl = a := by
  cases a <;> rfl

theorem taint_untrusted_absorbing_left (b : TaintLevel) :
    joinTaint .untrustedData b = .untrustedData := by
  cases b <;> rfl

theorem taint_untrusted_absorbing_right (a : TaintLevel) :
    joinTaint a .untrustedData = .untrustedData := by
  cases a <;> rfl

theorem taint_meet_comm (a b : TaintLevel) :
    meetTaint a b = meetTaint b a := by
  cases a <;> cases b <;> rfl

theorem taint_meet_assoc (a b c : TaintLevel) :
    meetTaint (meetTaint a b) c = meetTaint a (meetTaint b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem taint_meet_trusted_absorbing_left (b : TaintLevel) :
    meetTaint .trustedControl b = .trustedControl := by
  cases b <;> rfl

theorem taint_meet_trusted_absorbing_right (a : TaintLevel) :
    meetTaint a .trustedControl = .trustedControl := by
  cases a <;> rfl

theorem taint_distributive_join_meet (a b c : TaintLevel) :
    joinTaint a (meetTaint b c) = meetTaint (joinTaint a b) (joinTaint a c) := by
  cases a <;> cases b <;> cases c <;> rfl

-- =============================================================================
-- Non-Interference & Anti-Laundering Theorems
-- =============================================================================

private theorem foldl_join_from_untrusted (ts : List TaintLevel) :
    ts.foldl joinTaint .untrustedData = .untrustedData := by
  induction ts with
  | nil => rfl
  | cons h t ih =>
      simp only [List.foldl_cons, taint_untrusted_absorbing_left]
      exact ih

private theorem foldl_join_mem_untrusted (ts : List TaintLevel) (acc : TaintLevel)
    (h : TaintLevel.untrustedData ∈ ts) :
    ts.foldl joinTaint acc = .untrustedData := by
  induction ts generalizing acc with
  | nil => cases h
  | cons x xs ih =>
      simp only [List.foldl_cons]
      cases h with
      | head =>
          rw [taint_untrusted_absorbing_right]
          exact foldl_join_from_untrusted xs
      | tail _ htail =>
          exact ih (joinTaint acc x) htail

theorem joinList_mem_untrusted (ts : List TaintLevel) (h : TaintLevel.untrustedData ∈ ts) :
    joinList ts = .untrustedData :=
  foldl_join_mem_untrusted ts .trustedControl h

/-- No positive-body taint laundering: any untrusted positive premise taints the derived head. -/
theorem no_positive_taint_laundering
    (ruleTaint : TaintLevel)
    (posTaints negPredTaints : List TaintLevel)
    (hpos : TaintLevel.untrustedData ∈ posTaints) :
    evalRuleTaint ruleTaint posTaints negPredTaints = .untrustedData := by
  unfold evalRuleTaint
  rw [joinList_mem_untrusted posTaints hpos, taint_untrusted_absorbing_left,
      taint_untrusted_absorbing_right]

/-- **`no_negation_taint_laundering` (`BUG2` closure):**
    Any untrusted assertion or untrusted retraction touching a negated predicate in a lower
    stratum strictly taints the derived head even when the rule origin and all positive body
    facts are `trustedControl`. -/
theorem no_negation_taint_laundering
    (ruleTaint : TaintLevel)
    (posTaints negPredTaints : List TaintLevel)
    (hneg : TaintLevel.untrustedData ∈ negPredTaints) :
    evalRuleTaint ruleTaint posTaints negPredTaints = .untrustedData := by
  unfold evalRuleTaint
  rw [joinList_mem_untrusted negPredTaints hneg, taint_untrusted_absorbing_right,
      taint_untrusted_absorbing_right]

/-- No untrusted rule-origin injection laundering (`ATK-04` closure):
    an untrusted dynamic rule cannot produce a trusted derived fact even over trusted EDB facts. -/
theorem no_rule_injection_laundering
    (posTaints negPredTaints : List TaintLevel) :
    evalRuleTaint .untrustedData posTaints negPredTaints = .untrustedData := by
  unfold evalRuleTaint
  exact taint_untrusted_absorbing_left _

private theorem foldl_meet_from_trusted (ds : List TaintLevel) :
    ds.foldl meetTaint .trustedControl = .trustedControl := by
  induction ds with
  | nil => rfl
  | cons h t ih =>
      simp only [List.foldl_cons, taint_meet_trusted_absorbing_left]
      exact ih

/-- If every active derivation in `ds` is untrusted, the meet over all derivations is untrusted. -/
theorem meetDerivations_all_untrusted
    (ds : List TaintLevel)
    (hall : ∀ d, d ∈ ds → d = .untrustedData) :
    meetDerivations ds = .untrustedData := by
  unfold meetDerivations
  induction ds with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.foldl_cons]
      have hx : x = .untrustedData := hall x (List.Mem.head xs)
      rw [hx]
      exact ih (fun d hd => hall d (List.Mem.tail x hd))

private theorem foldl_meet_has_trusted (ds : List TaintLevel) (acc : TaintLevel)
    (ht : TaintLevel.trustedControl ∈ ds) :
    ds.foldl meetTaint acc = .trustedControl := by
  induction ds generalizing acc with
  | nil => cases ht
  | cons x xs ih =>
      simp only [List.foldl_cons]
      cases ht with
      | head =>
          rw [taint_meet_trusted_absorbing_right]
          exact foldl_meet_from_trusted xs
      | tail _ htail =>
          exact ih (meetTaint acc x) htail

/-- If an independent purely-trusted derivation exists in `ds`, the atom remains `trustedControl`. -/
theorem meetDerivations_has_trusted
    (ds : List TaintLevel)
    (ht : TaintLevel.trustedControl ∈ ds) :
    meetDerivations ds = .trustedControl :=
  foldl_meet_has_trusted ds .untrustedData ht

/-- Multi-hop / cross-agent handoff anti-laundering theorem (`ATK-03` closure). -/
theorem no_handoff_chain_laundering
    (initial : TaintLevel) (hops : List TaintLevel)
    (htainted : initial = .untrustedData ∨ TaintLevel.untrustedData ∈ hops) :
    propagateHandoffChain initial hops = .untrustedData := by
  unfold propagateHandoffChain
  rcases htainted with hinit | hmem
  · rw [hinit]
    exact foldl_join_from_untrusted hops
  · induction hops generalizing initial with
    | nil => cases hmem
    | cons x xs ih =>
        simp only [List.foldl_cons]
        cases hmem with
        | head =>
            rw [taint_untrusted_absorbing_right]
            exact foldl_join_from_untrusted xs
        | tail _ htail =>
            exact ih (joinTaint initial x) htail

end DatalogGuard.Taint
