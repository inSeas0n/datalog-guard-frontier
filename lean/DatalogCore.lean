/-!
# DatalogCore: Stratified Dynamic Datalog, Retractable Rule Guards & RankSupported Core

Pure-`Init` Lean 4.37.0 foundation for `DatalogGuard v1.0.0` (zero Mathlib, zero `Classical.choice`,
zero `sorryAx`, zero `native_decide`, zero `bv_decide`, zero `grind`).

Formalizes:
  1. Ground atoms, predicates, retractable rule identifiers, and two-point taint lattice
     `TaintLevel` (`trustedControl < untrustedData`).
  2. Stratified Datalog programs (`ProgramStratified` and constructive decidable checker
     `programStratifiedBool`) proving impossibility of non-stratifiable negative self-cycles
     and mutual negative cycles.
  3. First-class retractable rule guards (`RuleActive : RuleId → Prop`) reducing dynamic rule
     assertion/retraction to exact guarded EDB mutation.
  4. Stratified immediate-consequence operator `ImmediateConsequence`, inductive least fixpoint
     `Derivable`, and well-founded derivation-rank invariant `RankSupported`.
-/

namespace DatalogGuard.Core

abbrev AtomId := Nat
abbrev PredId := Nat
abbrev RuleId := Nat

/-- Two-point capability provenance/taint lattice (`trustedControl < untrustedData`). -/
inductive TaintLevel where
  | trustedControl
  | untrustedData
  deriving DecidableEq, Repr

/-- Ground literal pairing an atom identifier with its predicate identifier. -/
structure Lit where
  atom : AtomId
  pred : PredId
  deriving DecidableEq, Repr

/-- First-class retractable Datalog rule carrying explicit rule-origin taint. -/
structure DatalogRule where
  ruleId : RuleId
  head : Lit
  posBody : List Lit
  negBody : List Lit
  ruleTaint : TaintLevel
  deriving DecidableEq, Repr

/-- Propositional stratification predicate for a single rule under stratum map `stratum`. -/
def RuleStratified (stratum : PredId → Nat) (r : DatalogRule) : Prop :=
  (∀ l, l ∈ r.posBody → stratum l.pred ≤ stratum r.head.pred) ∧
  (∀ l, l ∈ r.negBody → stratum l.pred < stratum r.head.pred)

/-- Propositional stratification predicate for a program under stratum map `stratum`. -/
def ProgramStratified (stratum : PredId → Nat) (rules : List DatalogRule) : Prop :=
  ∀ r, r ∈ rules → RuleStratified stratum r

/-- Constructive boolean stratification checker for a single rule. -/
def ruleStratifiedBool (stratum : PredId → Nat) (r : DatalogRule) : Bool :=
  r.posBody.all (fun l => decide (stratum l.pred ≤ stratum r.head.pred)) &&
  r.negBody.all (fun l => decide (stratum l.pred < stratum r.head.pred))

/-- Constructive boolean stratification checker for an entire program. -/
def programStratifiedBool (stratum : PredId → Nat) (rules : List DatalogRule) : Bool :=
  rules.all (ruleStratifiedBool stratum)

/-- Soundness and completeness of `ruleStratifiedBool`. -/
theorem ruleStratifiedBool_iff (stratum : PredId → Nat) (r : DatalogRule) :
    ruleStratifiedBool stratum r = true ↔ RuleStratified stratum r := by
  unfold ruleStratifiedBool RuleStratified
  constructor
  · intro h
    rw [Bool.and_eq_true] at h
    rcases h with ⟨hpos, hneg⟩
    constructor
    · intro l hl
      have hd := List.all_eq_true.mp hpos l hl
      exact of_decide_eq_true hd
    · intro l hl
      have hd := List.all_eq_true.mp hneg l hl
      exact of_decide_eq_true hd
  · intro h
    rcases h with ⟨hpos, hneg⟩
    rw [Bool.and_eq_true]
    constructor
    · exact List.all_eq_true.mpr (fun l hl => decide_eq_true (hpos l hl))
    · exact List.all_eq_true.mpr (fun l hl => decide_eq_true (hneg l hl))

/-- Soundness and completeness of `programStratifiedBool`. -/
theorem programStratifiedBool_iff (stratum : PredId → Nat) (rules : List DatalogRule) :
    programStratifiedBool stratum rules = true ↔ ProgramStratified stratum rules := by
  unfold programStratifiedBool ProgramStratified
  constructor
  · intro h r hr
    exact (ruleStratifiedBool_iff stratum r).mp (List.all_eq_true.mp h r hr)
  · intro h
    exact List.all_eq_true.mpr (fun r hr => (ruleStratifiedBool_iff stratum r).mpr (h r hr))

/-- No stratum assignment exists if any rule negatively depends on its own head predicate. -/
theorem no_self_neg_cycle
    (stratum : PredId → Nat) (rules : List DatalogRule)
    (r : DatalogRule) (l : Lit)
    (hr : r ∈ rules) (hl : l ∈ r.negBody) (heq : l.pred = r.head.pred) :
    ¬ ProgramStratified stratum rules := by
  intro hstrat
  have hlt : stratum l.pred < stratum r.head.pred := (hstrat r hr).2 l hl
  rw [heq] at hlt
  exact Nat.lt_irrefl (stratum r.head.pred) hlt

/-- No stratum assignment exists for a mutual 2-cycle of negated dependencies (`p :- ¬q`, `q :- ¬p`). -/
theorem no_mutual_neg_cycle
    (stratum : PredId → Nat) (rules : List DatalogRule)
    (r1 r2 : DatalogRule) (l1 l2 : Lit)
    (hr1 : r1 ∈ rules) (hr2 : r2 ∈ rules)
    (hl1 : l1 ∈ r1.negBody) (hl2 : l2 ∈ r2.negBody)
    (h12 : l1.pred = r2.head.pred) (h21 : l2.pred = r1.head.pred) :
    ¬ ProgramStratified stratum rules := by
  intro hstrat
  have hlt1 : stratum l1.pred < stratum r1.head.pred := (hstrat r1 hr1).2 l1 hl1
  have hlt2 : stratum l2.pred < stratum r2.head.pred := (hstrat r2 hr2).2 l2 hl2
  rw [h12] at hlt1
  rw [h21] at hlt2
  exact Nat.lt_irrefl (stratum r1.head.pred) (Nat.lt_trans hlt2 hlt1)

/-- Stratum-local rule firing relation guarded by first-class `RuleActive` and fixed lower strata `Lower`. -/
def StratumRuleFires
    (RuleActive : RuleId → Prop)
    (Lower : AtomId → Prop)
    (rules : List DatalogRule)
    (s : Nat)
    (stratum : PredId → Nat)
    (ws : List AtomId)
    (x : AtomId) : Prop :=
  ∃ r, r ∈ rules ∧
    stratum r.head.pred = s ∧
    r.head.atom = x ∧
    RuleActive r.ruleId ∧
    ws = r.posBody.map (·.atom) ∧
    (∀ l, l ∈ r.negBody → ¬ Lower l.atom)

/-- Inductive least fixpoint (exact from-scratch derivability from `Base` via `RuleRel`). -/
inductive Derivable {α : Type u} (Base : α → Prop) (RuleRel : List α → α → Prop) : α → Prop where
  | base {x : α} : Base x → Derivable Base RuleRel x
  | step {ws : List α} {x : α} :
      RuleRel ws x →
      (∀ w, w ∈ ws → Derivable Base RuleRel w) →
      Derivable Base RuleRel x

/-- Well-founded rank-stratified support invariant guaranteeing zero cyclic ghost derivations. -/
def RankSupported {α : Type u} (Base : α → Prop) (RuleRel : List α → α → Prop)
    (S1 : α → Prop) (rank : α → Nat) : Prop :=
  ∀ x, S1 x →
    Base x ∨
    ∃ ws : List α, RuleRel ws x ∧ ∀ w, w ∈ ws → S1 w ∧ rank w < rank x

/-- Single-step immediate-consequence operator `T_P`. -/
def ImmediateConsequence {α : Type u} (Base : α → Prop) (RuleRel : List α → α → Prop)
    (S : α → Prop) : α → Prop :=
  fun x => Base x ∨ ∃ ws : List α, RuleRel ws x ∧ ∀ w, w ∈ ws → S w

/-- Monotonicity of `ImmediateConsequence` with respect to pointwise set inclusion. -/
theorem immediateConsequence_mono {α : Type u}
    (Base : α → Prop) (RuleRel : List α → α → Prop)
    (S1 S2 : α → Prop) (hSub : ∀ x, S1 x → S2 x) :
    ∀ x, ImmediateConsequence Base RuleRel S1 x → ImmediateConsequence Base RuleRel S2 x := by
  intro x hx
  cases hx with
  | inl hb => exact Or.inl hb
  | inr hw =>
      rcases hw with ⟨ws, hr, hp⟩
      exact Or.inr ⟨ws, hr, fun w hw => hSub w (hp w hw)⟩

/-- Monotonicity of `Derivable` with respect to both `Base` and `RuleRel`. -/
theorem derivable_mono {α : Type u}
    (Base1 Base2 : α → Prop) (Rule1 Rule2 : List α → α → Prop)
    (hBase : ∀ x, Base1 x → Base2 x)
    (hRule : ∀ ws x, Rule1 ws x → Rule2 ws x) :
    ∀ x, Derivable Base1 Rule1 x → Derivable Base2 Rule2 x := by
  intro x hd
  induction hd with
  | base hb => exact Derivable.base (hBase _ hb)
  | step hr _ ih => exact Derivable.step (hRule _ _ hr) ih

end DatalogGuard.Core
