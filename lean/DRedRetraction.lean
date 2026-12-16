import DatalogCore

/-!
# DRedRetraction: Well-Founded DRed Exactness, First-Class Rule Retraction & Stratified Negation Unlock

Pure-`Init` Lean 4.37.0 theorems establishing:
  1. `well_founded_no_ghosts`: Over an arbitrary universe `α`, any Phase-1 surviving set `S1`
     satisfying `RankSupported Base RuleRel S1 rank` is contained in the from-scratch least
     fixpoint `Derivable Base RuleRel` (zero cyclic ghost support).
  2. `rank_no_two_cycle_ghost`: Direct elimination of 2-cycle ghost mirages (`BUG1`).
  3. `dred_overdelete_rederive_exact` and `dred_stratum_exact`: DRed Phase-1 Over-Delete plus
     Phase-2/3 minimal closure equals exact from-scratch least fixpoint per stratum.
  4. `retract_rule_eq_retract_guard` and `retract_rule_cascades_transitive`: Retracting a
     first-class rule via `rule_active` guard is semantically identical to removing the rule
     from the program and cascades exact invalidation across transitive derived views (`BUG4`).
  5. `stratified_negation_retraction_unlock`: Retracting a lower-stratum negated blocker
     monotonically preserves prior upper-stratum derivations and unlocks newly unblocked rules.
-/

namespace DatalogGuard.DRed

open DatalogGuard.Core

/-- Theorem 1 (`well_founded_no_ghosts`):
    Every element of a `RankSupported` Phase-1 surviving set is inductively derivable from
    surviving `Base` facts alone. Zero cyclic ghost support can survive retraction. -/
theorem well_founded_no_ghosts {α : Type u}
    (Base : α → Prop) (RuleRel : List α → α → Prop)
    (S1 : α → Prop) (rank : α → Nat)
    (hInv : RankSupported Base RuleRel S1 rank) :
    ∀ x, S1 x → Derivable Base RuleRel x := by
  intro x hx
  suffices h : ∀ bound : Nat, ∀ y : α, rank y < bound → S1 y → Derivable Base RuleRel y from
    h (rank x + 1) x (Nat.lt_succ_self (rank x)) hx
  intro bound
  induction bound with
  | zero =>
      intro y hlt _
      cases hlt
  | succ k ih =>
      intro y hlt hyS1
      cases hInv y hyS1 with
      | inl hBase =>
          exact Derivable.base hBase
      | inr hWit =>
          rcases hWit with ⟨ws, hRule, hPrems⟩
          refine Derivable.step hRule (fun w hw => ?_)
          have hPair := hPrems w hw
          exact ih w (Nat.lt_of_lt_of_le hPair.2 (Nat.le_of_lt_succ hlt)) hPair.1

/-- Concrete 2-cycle ghost-mirage impossibility (`BUG1` closure):
    When `p` and `q` only mutually support each other (`p ← q`, `q ← p`) and both base facts
    are retracted, `RankSupported` forces `¬ S1 p ∧ ¬ S1 q`. -/
theorem rank_no_two_cycle_ghost
    (p q : AtomId)
    (S1 : AtomId → Prop)
    (rank : AtomId → Nat)
    (hp : S1 p → S1 q ∧ rank q < rank p)
    (hq : S1 q → S1 p ∧ rank p < rank q) :
    ¬ S1 p ∧ ¬ S1 q := by
  constructor
  · intro hSp
    have h1 := hp hSp
    have h2 := hq h1.1
    exact Nat.lt_irrefl (rank p) (Nat.lt_trans h2.2 h1.2)
  · intro hSq
    have h2 := hq hSq
    have h1 := hp h2.1
    exact Nat.lt_irrefl (rank q) (Nat.lt_trans h1.2 h2.2)

/-- `Derivable Base RuleRel` is a fixpoint of `ImmediateConsequence Base RuleRel`. -/
theorem derivable_is_fixpoint {α : Type u}
    (Base : α → Prop) (RuleRel : List α → α → Prop) :
    ∀ x, ImmediateConsequence Base RuleRel (Derivable Base RuleRel) x ↔ Derivable Base RuleRel x := by
  intro x
  constructor
  · intro h
    cases h with
    | inl hb => exact Derivable.base hb
    | inr hw =>
        rcases hw with ⟨ws, hr, hp⟩
        exact Derivable.step hr hp
  · intro hd
    cases hd with
    | base hb => exact Or.inl hb
    | step hr hp => exact Or.inr ⟨_, hr, hp⟩

/-- `Derivable Base RuleRel` is contained in every `ImmediateConsequence`-closed set `Y`. -/
theorem derivable_le_any_closed {α : Type u}
    (Base : α → Prop) (RuleRel : List α → α → Prop)
    (Y : α → Prop)
    (hClosed : ∀ x, ImmediateConsequence Base RuleRel Y x → Y x) :
    ∀ x, Derivable Base RuleRel x → Y x := by
  intro x hd
  induction hd with
  | base hb => exact hClosed _ (Or.inl hb)
  | step hr _ ih => exact hClosed _ (Or.inr ⟨_, hr, ih⟩)

/-- Theorem 2 (`dred_overdelete_rederive_exact`):
    If Phase 1 Over-Delete yields `S1` satisfying `RankSupported Base RuleRel S1 rank`,
    and Phase 2/3 Re-Derive produces `S2` closed under `ImmediateConsequence Base RuleRel`
    and minimal among closed sets containing `S1`, then `S2` agrees point-for-point with
    the from-scratch least fixpoint `Derivable Base RuleRel`. -/
theorem dred_overdelete_rederive_exact {α : Type u}
    (Base : α → Prop) (RuleRel : List α → α → Prop)
    (S1 S2 : α → Prop) (rank : α → Nat)
    (hPhase1 : RankSupported Base RuleRel S1 rank)
    (hS2_closed : ∀ x, ImmediateConsequence Base RuleRel S2 x → S2 x)
    (hS2_minimal_above : ∀ Y : α → Prop,
        (∀ x, ImmediateConsequence Base RuleRel Y x → Y x) →
        (∀ x, S1 x → Y x) →
        (∀ x, S2 x → Y x)) :
    ∀ x, S2 x ↔ Derivable Base RuleRel x := by
  have hS1_sub : ∀ x, S1 x → Derivable Base RuleRel x :=
    well_founded_no_ghosts Base RuleRel S1 rank hPhase1
  have hDer_closed : ∀ x, ImmediateConsequence Base RuleRel (Derivable Base RuleRel) x →
      Derivable Base RuleRel x :=
    fun x h => (derivable_is_fixpoint Base RuleRel x).mp h
  intro x
  constructor
  · intro hxS2
    exact hS2_minimal_above (Derivable Base RuleRel) hDer_closed hS1_sub x hxS2
  · intro hxDer
    exact derivable_le_any_closed Base RuleRel S2 hS2_closed x hxDer

/-- Stratum-instantiated DRed exactness corollary over guarded stratified rules. -/
theorem dred_stratum_exact
    (Base Lower S1 S2 : AtomId → Prop)
    (RuleActive : RuleId → Prop)
    (rules : List DatalogRule)
    (s : Nat)
    (stratum : PredId → Nat)
    (rank : AtomId → Nat)
    (hPhase1 : RankSupported Base (StratumRuleFires RuleActive Lower rules s stratum) S1 rank)
    (hS2_closed : ∀ x, ImmediateConsequence Base (StratumRuleFires RuleActive Lower rules s stratum) S2 x → S2 x)
    (hS2_minimal_above : ∀ Y : AtomId → Prop,
        (∀ x, ImmediateConsequence Base (StratumRuleFires RuleActive Lower rules s stratum) Y x → Y x) →
        (∀ x, S1 x → Y x) →
        (∀ x, S2 x → Y x)) :
    ∀ x, S2 x ↔ Derivable Base (StratumRuleFires RuleActive Lower rules s stratum) x :=
  dred_overdelete_rederive_exact Base (StratumRuleFires RuleActive Lower rules s stratum)
    S1 S2 rank hPhase1 hS2_closed hS2_minimal_above

/-- Guard deactivation predicate corresponding to retracting first-class rule `rid`. -/
def retractRuleGuard (RuleActive : RuleId → Prop) (rid : RuleId) : RuleId → Prop :=
  fun r => RuleActive r ∧ r ≠ rid

/-- Removing rule `rid` from the rule list yields the exact same firing relation as deactivating
    its first-class `rule_active` guard. -/
theorem retract_rule_fires_iff
    (RuleActive : RuleId → Prop)
    (Lower : AtomId → Prop)
    (rules : List DatalogRule)
    (rid : RuleId)
    (s : Nat)
    (stratum : PredId → Nat)
    (ws : List AtomId) (x : AtomId) :
    StratumRuleFires RuleActive Lower (rules.filter (fun r => decide (r.ruleId ≠ rid))) s stratum ws x ↔
    StratumRuleFires (retractRuleGuard RuleActive rid) Lower rules s stratum ws x := by
  unfold StratumRuleFires retractRuleGuard
  constructor
  · intro h
    rcases h with ⟨r, hmem, hs, hhead, hact, hws, hneg⟩
    rw [List.mem_filter] at hmem
    have hne : r.ruleId ≠ rid := of_decide_eq_true hmem.2
    exact ⟨r, hmem.1, hs, hhead, ⟨hact, hne⟩, hws, hneg⟩
  · intro h
    rcases h with ⟨r, hmem, hs, hhead, ⟨hact, hne⟩, hws, hneg⟩
    refine ⟨r, ?_, hs, hhead, hact, hws, hneg⟩
    exact List.mem_filter.mpr ⟨hmem, decide_eq_true hne⟩

/-- Theorem 3 (`retract_rule_eq_retract_guard`):
    First-class dynamic rule retraction (`retractRuleGuard`) induces the exact same least fixpoint
    as structurally deleting the rule from the Datalog program (`BUG4` closure). -/
theorem retract_rule_eq_retract_guard
    (Base Lower : AtomId → Prop)
    (RuleActive : RuleId → Prop)
    (rules : List DatalogRule)
    (rid : RuleId)
    (s : Nat)
    (stratum : PredId → Nat) :
    ∀ x,
      Derivable Base (StratumRuleFires RuleActive Lower (rules.filter (fun r => decide (r.ruleId ≠ rid))) s stratum) x ↔
      Derivable Base (StratumRuleFires (retractRuleGuard RuleActive rid) Lower rules s stratum) x := by
  intro x
  constructor
  · exact derivable_mono Base Base _ _ (fun _ h => h)
      (fun ws y hf => (retract_rule_fires_iff RuleActive Lower rules rid s stratum ws y).mp hf) x
  · exact derivable_mono Base Base _ _ (fun _ h => h)
      (fun ws y hf => (retract_rule_fires_iff RuleActive Lower rules rid s stratum ws y).mpr hf) x

/-- Corollary (`retract_rule_cascades_transitive`):
    In a transitive chain `b ← a` (guarded by `r1`) and `c ← b` (guarded by `r2`) with neither
    `b` nor `c` in `Base`, retracting `r1` leaves neither `b` nor `c` derivable (`BUG4`). -/
theorem retract_rule_cascades_transitive
    (Base : AtomId → Prop)
    (b c : AtomId)
    (RuleRel : List AtomId → AtomId → Prop)
    (hNoBaseB : ¬ Base b)
    (hNoBaseC : ¬ Base c)
    (hNoRuleB : ∀ ws, ¬ RuleRel ws b)
    (hOnlyBForC : ∀ ws, RuleRel ws c → b ∈ ws) :
    ¬ Derivable Base RuleRel b ∧ ¬ Derivable Base RuleRel c := by
  have hNotB : ¬ Derivable Base RuleRel b := by
    intro hd
    cases hd with
    | base hb => exact hNoBaseB hb
    | step hr _ => exact hNoRuleB _ hr
  have hNotC : ¬ Derivable Base RuleRel c := by
    intro hd
    cases hd with
    | base hc => exact hNoBaseC hc
    | step hr hprems =>
        exact hNotB (hprems b (hOnlyBForC _ hr))
  exact ⟨hNotB, hNotC⟩

/-- Anti-monotonicity of lower-stratum negation: retracting lower-stratum facts (`Lower' ⊆ Lower`)
    monotonically preserves all upper-stratum rule firings. -/
theorem stratum_rule_fires_antimono_lower
    (RuleActive : RuleId → Prop)
    (Lower Lower' : AtomId → Prop)
    (hSub : ∀ a, Lower' a → Lower a)
    (rules : List DatalogRule)
    (s : Nat)
    (stratum : PredId → Nat) :
    ∀ ws x,
      StratumRuleFires RuleActive Lower rules s stratum ws x →
      StratumRuleFires RuleActive Lower' rules s stratum ws x := by
  intro ws x h
  rcases h with ⟨r, hmem, hs, hhead, hact, hws, hneg⟩
  exact ⟨r, hmem, hs, hhead, hact, hws, fun l hl hLow' => hneg l hl (hSub l.atom hLow')⟩

/-- Theorem 4 (`stratified_negation_retraction_unlock`):
    Retracting lower-stratum blockers (`Lower' ⊆ Lower`) both preserves all previously derivable
    upper-stratum facts AND unlocks any active rule `r` whose positive premises are derivable
    and whose negated blockers are absent in `Lower'`. -/
theorem stratified_negation_retraction_unlock
    (Base Lower Lower' : AtomId → Prop)
    (hSub : ∀ a, Lower' a → Lower a)
    (RuleActive : RuleId → Prop)
    (rules : List DatalogRule)
    (s : Nat)
    (stratum : PredId → Nat)
    (r : DatalogRule)
    (hr : r ∈ rules)
    (hs : stratum r.head.pred = s)
    (hact : RuleActive r.ruleId)
    (hPos : ∀ l, l ∈ r.posBody → Derivable Base (StratumRuleFires RuleActive Lower rules s stratum) l.atom)
    (hUnblocked : ∀ l, l ∈ r.negBody → ¬ Lower' l.atom) :
    (∀ x, Derivable Base (StratumRuleFires RuleActive Lower rules s stratum) x →
          Derivable Base (StratumRuleFires RuleActive Lower' rules s stratum) x) ∧
    Derivable Base (StratumRuleFires RuleActive Lower' rules s stratum) r.head.atom := by
  have hPreserve : ∀ x,
      Derivable Base (StratumRuleFires RuleActive Lower rules s stratum) x →
      Derivable Base (StratumRuleFires RuleActive Lower' rules s stratum) x :=
    derivable_mono Base Base _ _ (fun _ h => h)
      (stratum_rule_fires_antimono_lower RuleActive Lower Lower' hSub rules s stratum)
  refine ⟨hPreserve, ?_⟩
  refine Derivable.step
    ⟨r, hr, hs, rfl, hact, rfl, hUnblocked⟩
    (fun w hw => ?_)
  rw [List.mem_map] at hw
  rcases hw with ⟨l, hl, rfl⟩
  exact hPreserve l.atom (hPos l hl)

end DatalogGuard.DRed
