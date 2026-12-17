import InhabitationAndRefinement

/-!
# The Theorems of DatalogGuard, Restated, and Their Axioms (`Challenge.lean`)

`lake build` builds this file. Structured after the Palomar / minimal-import `Challenge.lean`
convention (Pure `Init`-only Lean 4.37.0, `0` Mathlib):
- Each definitional `example` shows by `rfl` how every core predicate and operator used by the main
  theorems unfolds into primitive Lean `Init` types (`Nat`, `Bool`, `List`, `Option`, `UInt32`).
- Each theorem `example` restates all 28 audited headline theorems across the five Pure-`Init`
  modules (`DG1`–`DG5` + non-vacuity inhabitation witnesses) with their full un-abbreviated types.
- Every `#guard_msgs` block fails the build unless every audited theorem matches its exact live
  axiom footprint strictly within `{propext, Quot.sound}` (`19` zero-axiom, `6` `[propext]`-only,
  `3` `[propext, Quot.sound]`; `0` `Classical.choice`, `0` `sorryAx`, `0` `Lean.ofReduceBool`,
  `0` `Lean.trustCompiler`, `0` custom axioms).
-/

open DatalogGuard.Core
open DatalogGuard.DRed
open DatalogGuard.Taint
open DatalogGuard.Monitor
open DatalogGuard.Refinement

namespace DatalogGuard.Challenge

universe u

/-! ## Definitions (Definitional Unfolding Checks) -/

example : AtomId = Nat ∧ PredId = Nat ∧ RuleId = Nat :=
  ⟨rfl, rfl, rfl⟩

example (stratum : PredId → Nat) (r : DatalogRule) :
    RuleStratified stratum r =
      ((∀ l, l ∈ r.posBody → stratum l.pred ≤ stratum r.head.pred) ∧
       (∀ l, l ∈ r.negBody → stratum l.pred < stratum r.head.pred)) :=
  rfl

example (stratum : PredId → Nat) (rules : List DatalogRule) :
    ProgramStratified stratum rules = (∀ r, r ∈ rules → RuleStratified stratum r) :=
  rfl

example (stratum : PredId → Nat) (r : DatalogRule) :
    ruleStratifiedBool stratum r =
      (r.posBody.all (fun l => decide (stratum l.pred ≤ stratum r.head.pred)) &&
       r.negBody.all (fun l => decide (stratum l.pred < stratum r.head.pred))) :=
  rfl

example (stratum : PredId → Nat) (rules : List DatalogRule) :
    programStratifiedBool stratum rules = rules.all (ruleStratifiedBool stratum) :=
  rfl

example (RuleActive : RuleId → Prop) (Lower : AtomId → Prop) (rules : List DatalogRule)
    (s : Nat) (stratum : PredId → Nat) (ws : List AtomId) (x : AtomId) :
    StratumRuleFires RuleActive Lower rules s stratum ws x =
      (∃ r, r ∈ rules ∧
        stratum r.head.pred = s ∧
        r.head.atom = x ∧
        RuleActive r.ruleId ∧
        ws = r.posBody.map (·.atom) ∧
        (∀ l, l ∈ r.negBody → ¬ Lower l.atom)) :=
  rfl

example {α : Type u} (Base : α → Prop) (RuleRel : List α → α → Prop)
    (S1 : α → Prop) (rank : α → Nat) :
    RankSupported Base RuleRel S1 rank =
      (∀ x, S1 x →
        Base x ∨
        ∃ ws : List α, RuleRel ws x ∧ ∀ w, w ∈ ws → S1 w ∧ rank w < rank x) :=
  rfl

example {α : Type u} (Base : α → Prop) (RuleRel : List α → α → Prop)
    (S : α → Prop) (x : α) :
    ImmediateConsequence Base RuleRel S x =
      (Base x ∨ ∃ ws : List α, RuleRel ws x ∧ ∀ w, w ∈ ws → S w) :=
  rfl

example (RuleActive : RuleId → Prop) (rid r : RuleId) :
    retractRuleGuard RuleActive rid r = (RuleActive r ∧ r ≠ rid) :=
  rfl

example :
    joinTaint .trustedControl .trustedControl = .trustedControl ∧
    joinTaint .trustedControl .untrustedData = .untrustedData ∧
    joinTaint .untrustedData .trustedControl = .untrustedData ∧
    joinTaint .untrustedData .untrustedData = .untrustedData :=
  ⟨rfl, rfl, rfl, rfl⟩

example :
    meetTaint .untrustedData .untrustedData = .untrustedData ∧
    meetTaint .untrustedData .trustedControl = .trustedControl ∧
    meetTaint .trustedControl .untrustedData = .trustedControl ∧
    meetTaint .trustedControl .trustedControl = .trustedControl :=
  ⟨rfl, rfl, rfl, rfl⟩

example (ts : List TaintLevel) :
    joinList ts = ts.foldl joinTaint .trustedControl :=
  rfl

example (ds : List TaintLevel) :
    meetDerivations ds = ds.foldl meetTaint .untrustedData :=
  rfl

example (ruleTaint : TaintLevel) (posTaints negPredTaints : List TaintLevel) :
    evalRuleTaint ruleTaint posTaints negPredTaints =
      joinTaint ruleTaint (joinTaint (joinList posTaints) (joinList negPredTaints)) :=
  rfl

example (initial : TaintLevel) (hops : List TaintLevel) :
    propagateHandoffChain initial hops = hops.foldl joinTaint initial :=
  rfl

example :
    allowSink .trustedControl .shellSink = true ∧
    allowSink .untrustedData .readOnlySink = true ∧
    allowSink .untrustedData .shellSink = false ∧
    allowSink .untrustedData .networkSink = false ∧
    allowSink .untrustedData .dbWriteSink = false ∧
    allowSink .untrustedData .elevationSink = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

example : bt2HardMaxReplenishments = 2 := rfl

example (st : BT2State) :
    effMaxReplenishments st =
      (if st.maxReplenishments == 0 || st.maxReplenishments > bt2HardMaxReplenishments then
        bt2HardMaxReplenishments
      else
        st.maxReplenishments) :=
  rfl

example (st : BT2State) (cost : Nat) :
    checkPermit st .pureReadOnly cost = true ∧
    checkPermit st .mutatingWrite cost =
      decide (st.budgetTotal > 0 ∧ st.budgetSpent + cost ≤ st.budgetTotal) :=
  ⟨rfl, rfl⟩

example (st : BT2State) :
    BT2Invariant st =
      (st.budgetSpent ≤ st.budgetTotal ∧
       st.replenishmentsUsed ≤ bt2HardMaxReplenishments ∧
       st.cumulativeDebited ≤ st.budgetSpent + st.replenishmentsUsed * (st.budgetTotal / 2)) :=
  rfl

example (st : RecoveryState) (fingerprint : Nat) :
    allowRecoveryAction st .destructiveRecovery fingerprint =
      (if !st.partialExecPending then
        true
      else
        (st.readProbeObserved && st.undoReceiptObserved) || st.explicitEscapeHatch) :=
  rfl

example (currentEpoch : Nat) (currentDigest : Digest256) (ob : ObligationReceipt) :
    isReceiptFresh currentEpoch currentDigest ob =
      ((ob.snapEpoch == currentEpoch) && (ob.stateDigest == currentDigest)) :=
  rfl

example (st : SessionMonitorState) (req : ActionRequest) :
    authorizeAction st req =
      (isReceiptFresh st.currentEpoch st.currentDigest req.receipt &&
       req.receipt.complete &&
       allowSink req.receipt.taint req.sink &&
       checkPermit st.bt2 req.accessClass req.riskCost &&
       allowRecoveryAction st.recovery req.hazard req.fingerprint) :=
  rfl

example (st : SessionMonitorState) (events : List SessionEvent) :
    runSessionTrace st events = events.foldl stepSession st :=
  rfl

example (st : SessionMonitorState) :
    SessionInvariant st =
      (BT2Invariant st.bt2 ∧
       (∀ snap, st.activeTx = some snap → BT2Invariant snap.bt2)) :=
  rfl

example (p : PredId) :
    sampleStratum p = (if p == 2 then 1 else 0) :=
  rfl

/-! ## Theorem Family DG1: Stratified Datalog & Negative-Cycle Impossibility (`DatalogCore`) -/

example (stratum : PredId → Nat) (rules : List DatalogRule) :
    programStratifiedBool stratum rules = true ↔ ProgramStratified stratum rules :=
  programStratifiedBool_iff stratum rules

example (stratum : PredId → Nat) (rules : List DatalogRule)
    (r : DatalogRule) (l : Lit)
    (hr : r ∈ rules) (hl : l ∈ r.negBody) (heq : l.pred = r.head.pred) :
    ¬ ProgramStratified stratum rules :=
  no_self_neg_cycle stratum rules r l hr hl heq

example (stratum : PredId → Nat) (rules : List DatalogRule)
    (r1 r2 : DatalogRule) (l1 l2 : Lit)
    (hr1 : r1 ∈ rules) (hr2 : r2 ∈ rules)
    (hl1 : l1 ∈ r1.negBody) (hl2 : l2 ∈ r2.negBody)
    (h12 : l1.pred = r2.head.pred) (h21 : l2.pred = r1.head.pred) :
    ¬ ProgramStratified stratum rules :=
  no_mutual_neg_cycle stratum rules r1 r2 l1 l2 hr1 hr2 hl1 hl2 h12 h21

example {α : Type u}
    (Base1 Base2 : α → Prop) (Rule1 Rule2 : List α → α → Prop)
    (hBase : ∀ x, Base1 x → Base2 x)
    (hRule : ∀ ws x, Rule1 ws x → Rule2 ws x) :
    ∀ x, Derivable Base1 Rule1 x → Derivable Base2 Rule2 x :=
  derivable_mono Base1 Base2 Rule1 Rule2 hBase hRule

/-! ## Theorem Family DG1 / DG4: Well-Founded DRed Exactness & Retractable Rule Guards (`DRedRetraction`) -/

example {α : Type u}
    (Base : α → Prop) (RuleRel : List α → α → Prop)
    (S1 : α → Prop) (rank : α → Nat)
    (hInv : RankSupported Base RuleRel S1 rank) :
    ∀ x, S1 x → Derivable Base RuleRel x :=
  well_founded_no_ghosts Base RuleRel S1 rank hInv

example {α : Type u}
    (Base : α → Prop) (RuleRel : List α → α → Prop)
    (S1 S2 : α → Prop) (rank : α → Nat)
    (hPhase1 : RankSupported Base RuleRel S1 rank)
    (hS2_closed : ∀ x, ImmediateConsequence Base RuleRel S2 x → S2 x)
    (hS2_minimal_above : ∀ Y : α → Prop,
        (∀ x, ImmediateConsequence Base RuleRel Y x → Y x) →
        (∀ x, S1 x → Y x) →
        (∀ x, S2 x → Y x)) :
    ∀ x, S2 x ↔ Derivable Base RuleRel x :=
  dred_overdelete_rederive_exact Base RuleRel S1 S2 rank hPhase1 hS2_closed hS2_minimal_above

example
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
  dred_stratum_exact Base Lower S1 S2 RuleActive rules s stratum rank hPhase1 hS2_closed hS2_minimal_above

example
    (Base Lower : AtomId → Prop)
    (RuleActive : RuleId → Prop)
    (rules : List DatalogRule)
    (rid : RuleId)
    (s : Nat)
    (stratum : PredId → Nat) :
    ∀ x,
      Derivable Base (StratumRuleFires RuleActive Lower (rules.filter (fun r => decide (r.ruleId ≠ rid))) s stratum) x ↔
      Derivable Base (StratumRuleFires (retractRuleGuard RuleActive rid) Lower rules s stratum) x :=
  retract_rule_eq_retract_guard Base Lower RuleActive rules rid s stratum

example
    (Base : AtomId → Prop)
    (b c : AtomId)
    (RuleRel : List AtomId → AtomId → Prop)
    (hNoBaseB : ¬ Base b)
    (hNoBaseC : ¬ Base c)
    (hNoRuleB : ∀ ws, ¬ RuleRel ws b)
    (hOnlyBForC : ∀ ws, RuleRel ws c → b ∈ ws) :
    ¬ Derivable Base RuleRel b ∧ ¬ Derivable Base RuleRel c :=
  retract_rule_cascades_transitive Base b c RuleRel hNoBaseB hNoBaseC hNoRuleB hOnlyBForC

example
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
    Derivable Base (StratumRuleFires RuleActive Lower' rules s stratum) r.head.atom :=
  stratified_negation_retraction_unlock Base Lower Lower' hSub RuleActive rules s stratum r hr hs hact hPos hUnblocked

/-! ## Theorem Family DG2: Negation-Aware Absorbing-Taint Provenance Semiring (`ProvenanceTaint`) -/

example (a b c : TaintLevel) :
    joinTaint a (meetTaint b c) = meetTaint (joinTaint a b) (joinTaint a c) :=
  taint_distributive_join_meet a b c

example (ruleTaint : TaintLevel) (posTaints negPredTaints : List TaintLevel)
    (hpos : TaintLevel.untrustedData ∈ posTaints) :
    evalRuleTaint ruleTaint posTaints negPredTaints = .untrustedData :=
  no_positive_taint_laundering ruleTaint posTaints negPredTaints hpos

example (ruleTaint : TaintLevel) (posTaints negPredTaints : List TaintLevel)
    (hneg : TaintLevel.untrustedData ∈ negPredTaints) :
    evalRuleTaint ruleTaint posTaints negPredTaints = .untrustedData :=
  no_negation_taint_laundering ruleTaint posTaints negPredTaints hneg

example (posTaints negPredTaints : List TaintLevel) :
    evalRuleTaint .untrustedData posTaints negPredTaints = .untrustedData :=
  no_rule_injection_laundering posTaints negPredTaints

example (ds : List TaintLevel) (ht : TaintLevel.trustedControl ∈ ds) :
    meetDerivations ds = .trustedControl :=
  meetDerivations_has_trusted ds ht

example (initial : TaintLevel) (hops : List TaintLevel)
    (htainted : initial = .untrustedData ∨ TaintLevel.untrustedData ∈ hops) :
    propagateHandoffChain initial hops = .untrustedData :=
  no_handoff_chain_laundering initial hops htainted

/-! ## Theorem Family DG3 / DG5: Obligation Receipts, BT-2 Ceiling, Recovery Lock & Rollback (`ObligationMonitor`) -/

example (st : SessionMonitorState) (req : ActionRequest)
    (hstale : req.receipt.snapEpoch ≠ st.currentEpoch) :
    authorizeAction st req = false :=
  stale_epoch_rejected st req hstale

example (st : SessionMonitorState) (req : ActionRequest)
    (htamp : req.receipt.stateDigest ≠ st.currentDigest) :
    authorizeAction st req = false :=
  tampered_digest_rejected st req htamp

example (st : SessionMonitorState) (req : ActionRequest)
    (htaint : req.receipt.taint = .untrustedData)
    (hpriv : req.sink ≠ .readOnlySink) :
    authorizeAction st req = false :=
  tainted_privileged_sink_rejected st req htaint hpriv

example (st : BT2State) (r : Nat) (ok : Bool) (ec : Nat)
    (hseen : st.seenReceipts.contains r = true) :
    replenishOnVerifier st r ok ec = st :=
  bt2_replay_receipt_cannot_replenish st r ok ec hseen

example (st : BT2State) (hinv : BT2Invariant st) :
    st.cumulativeDebited ≤ 2 * st.budgetTotal :=
  bt2_global_cumulative_risk_ceiling st hinv

example (st : SessionMonitorState) (req : ActionRequest)
    (hpend : st.recovery.partialExecPending = true)
    (hnoundo : st.recovery.undoReceiptObserved = false)
    (hnoesc : st.recovery.explicitEscapeHatch = false)
    (hhaz : req.hazard = .destructiveRecovery) :
    authorizeAction st req = false :=
  recovery_destructive_requires_undo st req hpend hnoundo hnoesc hhaz

example (st : SessionMonitorState) (d : Digest256)
    (hclean : st.activeTx = none) :
    stepSession (stepSession (stepSession st .beginTx) (.mutateState d)) .rollbackTx = st :=
  begin_mutate_rollback_exact st d hclean

example (st : SessionMonitorState) (events : List SessionEvent)
    (hinv : SessionInvariant st) :
    SessionInvariant (runSessionTrace st events) ∧
    (runSessionTrace st events).bt2.cumulativeDebited ≤
      2 * (runSessionTrace st events).bt2.budgetTotal :=
  runSessionTrace_preserves_all_invariants st events hinv

/-! ## Non-Vacuity Inhabitation Witnesses (`InhabitationAndRefinement`) -/

example :
    programStratifiedBool sampleStratum [sampleStratRule] = true ∧
    ProgramStratified sampleStratum [sampleStratRule] :=
  inhab_stratified_program

example :
    let Base : AtomId → Prop := fun a => a = 0
    let RuleRel : List AtomId → AtomId → Prop := fun ws x => ws = [0] ∧ x = 1
    let S1 : AtomId → Prop := fun a => a = 0 ∨ a = 1
    let rank : AtomId → Nat := fun a => if a == 0 then 0 else 1
    RankSupported Base RuleRel S1 rank ∧ Derivable Base RuleRel 1 :=
  inhab_rank_supported

example :
    let Base : AtomId → Prop := fun a => a = 0
    let RuleRel : List AtomId → AtomId → Prop := fun ws x => ws = [1] ∧ x = 2
    ¬ Derivable Base RuleRel 1 ∧ ¬ Derivable Base RuleRel 2 :=
  inhab_rule_retract_cascade

example :
    SessionInvariant sampleValidState ∧
    authorizeAction sampleValidState sampleValidRequest = true :=
  inhab_authorized_action

/-! ## Strict Exact Axiom Pinning (`⊆ {propext, Quot.sound}`, `0 Classical.choice`, `0 sorryAx`) -/

/-- info: 'DatalogGuard.Core.programStratifiedBool_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DatalogGuard.Core.programStratifiedBool_iff

/-- info: 'DatalogGuard.Core.no_self_neg_cycle' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DatalogGuard.Core.no_self_neg_cycle

/-- info: 'DatalogGuard.Core.no_mutual_neg_cycle' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DatalogGuard.Core.no_mutual_neg_cycle

/-- info: 'DatalogGuard.Core.derivable_mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DatalogGuard.Core.derivable_mono

/-- info: 'DatalogGuard.DRed.well_founded_no_ghosts' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DatalogGuard.DRed.well_founded_no_ghosts

/-- info: 'DatalogGuard.DRed.dred_overdelete_rederive_exact' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DatalogGuard.DRed.dred_overdelete_rederive_exact

/-- info: 'DatalogGuard.DRed.dred_stratum_exact' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DatalogGuard.DRed.dred_stratum_exact

/-- info: 'DatalogGuard.DRed.retract_rule_eq_retract_guard' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms DatalogGuard.DRed.retract_rule_eq_retract_guard

/-- info: 'DatalogGuard.DRed.retract_rule_cascades_transitive' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DatalogGuard.DRed.retract_rule_cascades_transitive

/-- info: 'DatalogGuard.DRed.stratified_negation_retraction_unlock' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DatalogGuard.DRed.stratified_negation_retraction_unlock

/-- info: 'DatalogGuard.Taint.taint_distributive_join_meet' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DatalogGuard.Taint.taint_distributive_join_meet

/-- info: 'DatalogGuard.Taint.no_positive_taint_laundering' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DatalogGuard.Taint.no_positive_taint_laundering

/-- info: 'DatalogGuard.Taint.no_negation_taint_laundering' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DatalogGuard.Taint.no_negation_taint_laundering

/-- info: 'DatalogGuard.Taint.no_rule_injection_laundering' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DatalogGuard.Taint.no_rule_injection_laundering

/-- info: 'DatalogGuard.Taint.meetDerivations_has_trusted' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DatalogGuard.Taint.meetDerivations_has_trusted

/-- info: 'DatalogGuard.Taint.no_handoff_chain_laundering' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DatalogGuard.Taint.no_handoff_chain_laundering

/-- info: 'DatalogGuard.Monitor.stale_epoch_rejected' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DatalogGuard.Monitor.stale_epoch_rejected

/-- info: 'DatalogGuard.Monitor.tampered_digest_rejected' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DatalogGuard.Monitor.tampered_digest_rejected

/-- info: 'DatalogGuard.Monitor.tainted_privileged_sink_rejected' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DatalogGuard.Monitor.tainted_privileged_sink_rejected

/-- info: 'DatalogGuard.Monitor.bt2_replay_receipt_cannot_replenish' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms DatalogGuard.Monitor.bt2_replay_receipt_cannot_replenish

/-- info: 'DatalogGuard.Monitor.bt2_global_cumulative_risk_ceiling' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms DatalogGuard.Monitor.bt2_global_cumulative_risk_ceiling

/-- info: 'DatalogGuard.Monitor.recovery_destructive_requires_undo' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms DatalogGuard.Monitor.recovery_destructive_requires_undo

/-- info: 'DatalogGuard.Monitor.begin_mutate_rollback_exact' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DatalogGuard.Monitor.begin_mutate_rollback_exact

/-- info: 'DatalogGuard.Monitor.runSessionTrace_preserves_all_invariants' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms DatalogGuard.Monitor.runSessionTrace_preserves_all_invariants

/-- info: 'DatalogGuard.Refinement.inhab_stratified_program' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DatalogGuard.Refinement.inhab_stratified_program

/-- info: 'DatalogGuard.Refinement.inhab_rank_supported' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DatalogGuard.Refinement.inhab_rank_supported

/-- info: 'DatalogGuard.Refinement.inhab_rule_retract_cascade' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms DatalogGuard.Refinement.inhab_rule_retract_cascade

/-- info: 'DatalogGuard.Refinement.inhab_authorized_action' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DatalogGuard.Refinement.inhab_authorized_action

end DatalogGuard.Challenge
