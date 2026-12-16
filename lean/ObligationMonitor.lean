import DatalogCore
import ProvenanceTaint

/-!
# ObligationMonitor: Epoch-Stamped Receipts, Anti-TOCTOU, BT-2 Budget Ceiling, Recovery-Harm & Rollback

Pure-`Init` Lean 4.37.0 formalization of `DatalogGuard`'s composed capability reference monitor
(`DG3` + `DG5` + TAP-Lite `T1`–`T4` unification):
  - Epoch-stamped, digest-bound `ObligationReceipt` rejecting stale epochs (`BUG3` / `ATK-05`),
    tampered SHA-256 digests (`ATK-09`), and incomplete/unproven claims.
  - Absorbing taint sink guard blocking untrusted data at privileged sinks (`shell`, `network`,
    `dbWrite`, `elevation`) while allowing `readOnly`.
  - BT-2 risk-budget monitor: hard ceiling `cumulativeDebited ≤ 2 * budgetTotal`, bounded `≤ 2`
    verifier replenishments, anti-replay `receiptId`, and `escrowChild` replenishment lock.
  - Recovery-harm guard: `destructiveRecovery` blocked after `partialExecFault` until BOTH
    `readProbeObserved` and `undoReceiptObserved` hold (unless explicit human escape hatch).
  - Atomic transactional snapshots (`beginTx`, `commitTx`, `rollbackTx`) proving exact snapshot
    restoration and end-to-end invariant preservation over arbitrary traces (`runSessionTrace`).
-/

namespace DatalogGuard.Monitor

open DatalogGuard.Core
open DatalogGuard.Taint

/-- Capability sink classification for external tool invocations. -/
inductive SinkKind where
  | readOnlySink
  | shellSink
  | networkSink
  | dbWriteSink
  | elevationSink
  deriving DecidableEq, Repr

/-- Taint sink policy: untrusted provenance is blocked on every privileged sink. -/
def allowSink (taint : TaintLevel) (sink : SinkKind) : Bool :=
  match taint, sink with
  | .trustedControl, .readOnlySink => true
  | .trustedControl, .shellSink => true
  | .trustedControl, .networkSink => true
  | .trustedControl, .dbWriteSink => true
  | .trustedControl, .elevationSink => true
  | .untrustedData, .readOnlySink => true
  | .untrustedData, .shellSink => false
  | .untrustedData, .networkSink => false
  | .untrustedData, .dbWriteSink => false
  | .untrustedData, .elevationSink => false

/-- Tool access class for BT-2 permit accounting. -/
inductive ToolAccessClass where
  | pureReadOnly
  | mutatingWrite
  deriving DecidableEq, Repr

/-- BT-2 risk-budget permit state (`arXiv:2612.00565` Theorem 3). -/
structure BT2State where
  budgetTotal : Nat
  budgetSpent : Nat
  cumulativeDebited : Nat
  replenishmentsUsed : Nat
  maxReplenishments : Nat
  escrowChild : Bool
  seenReceipts : List Nat
  deriving DecidableEq, Repr

def bt2HardMaxReplenishments : Nat := 2

def effMaxReplenishments (st : BT2State) : Nat :=
  if st.maxReplenishments == 0 || st.maxReplenishments > bt2HardMaxReplenishments then
    bt2HardMaxReplenishments
  else
    st.maxReplenishments

def checkPermit (st : BT2State) (cls : ToolAccessClass) (cost : Nat) : Bool :=
  match cls with
  | .pureReadOnly => true
  | .mutatingWrite => decide (st.budgetTotal > 0 ∧ st.budgetSpent + cost ≤ st.budgetTotal)

def stepPermit (st : BT2State) (cls : ToolAccessClass) (cost : Nat) : BT2State :=
  match cls with
  | .pureReadOnly => st
  | .mutatingWrite =>
      if checkPermit st .mutatingWrite cost then
        { st with
          budgetSpent := st.budgetSpent + cost
          cumulativeDebited := st.cumulativeDebited + cost }
      else
        st

def replenishOnVerifier
    (st : BT2State)
    (receiptId : Nat)
    (verifierOk : Bool)
    (exitCode : Nat) : BT2State :=
  let effMax := effMaxReplenishments st
  let delta := Nat.min st.budgetSpent (st.budgetTotal / 2)
  if receiptId == 0 || !verifierOk || exitCode != 0 || st.escrowChild ||
     st.budgetTotal == 0 || st.budgetSpent == 0 ||
     st.replenishmentsUsed >= effMax || st.seenReceipts.contains receiptId ||
     delta == 0 then
    st
  else
    { st with
      budgetSpent := st.budgetSpent - delta
      replenishmentsUsed := st.replenishmentsUsed + 1
      maxReplenishments := effMax
      seenReceipts := receiptId :: st.seenReceipts }

def BT2Invariant (st : BT2State) : Prop :=
  st.budgetSpent ≤ st.budgetTotal ∧
  st.replenishmentsUsed ≤ bt2HardMaxReplenishments ∧
  st.cumulativeDebited ≤ st.budgetSpent + st.replenishmentsUsed * (st.budgetTotal / 2)

/-- 4-class partial-execution recovery hazard model. -/
inductive RecoveryHazard where
  | idempotentRead
  | reversibleWrite
  | nonIdempotentAppend
  | destructiveRecovery
  deriving DecidableEq, Repr

structure RecoveryState where
  partialExecPending : Bool
  readProbeObserved : Bool
  undoReceiptObserved : Bool
  explicitEscapeHatch : Bool
  strictAppendDedup : Bool
  seenAppendFingerprints : List Nat
  deriving DecidableEq, Repr

def allowRecoveryAction
    (st : RecoveryState)
    (hazard : RecoveryHazard)
    (fingerprint : Nat) : Bool :=
  match hazard with
  | .idempotentRead => true
  | .reversibleWrite => true
  | .nonIdempotentAppend =>
      if st.strictAppendDedup && st.seenAppendFingerprints.contains fingerprint then
        false
      else
        true
  | .destructiveRecovery =>
      if !st.partialExecPending then
        true
      else
        (st.readProbeObserved && st.undoReceiptObserved) || st.explicitEscapeHatch

def recordPartialExecFault (st : RecoveryState) : RecoveryState :=
  { st with
    partialExecPending := true
    readProbeObserved := false
    undoReceiptObserved := false }

def recordReadProbe (st : RecoveryState) : RecoveryState :=
  { st with readProbeObserved := true }

def recordUndoReceipt (st : RecoveryState) : RecoveryState :=
  { st with undoReceiptObserved := true }

def stepRecoveryAction
    (st : RecoveryState)
    (hazard : RecoveryHazard)
    (fingerprint : Nat) : RecoveryState :=
  if !allowRecoveryAction st hazard fingerprint then
    st
  else
    match hazard with
    | .idempotentRead => { st with readProbeObserved := true }
    | .reversibleWrite => st
    | .nonIdempotentAppend =>
        { st with seenAppendFingerprints := fingerprint :: st.seenAppendFingerprints }
    | .destructiveRecovery =>
        { st with
          partialExecPending := false
          readProbeObserved := false
          undoReceiptObserved := false }

/-- Exact 256-bit canonical SHA-256 digest (`8 × UInt32`) with constructive `DecidableEq`. -/
structure Digest256 where
  w0 : UInt32
  w1 : UInt32
  w2 : UInt32
  w3 : UInt32
  w4 : UInt32
  w5 : UInt32
  w6 : UInt32
  w7 : UInt32
  deriving DecidableEq, Repr

/-- Epoch- and canonical-digest-stamped obligation receipt (`arXiv:2611.36738` 6-obligation contract). -/
structure ObligationReceipt where
  factId : AtomId
  snapEpoch : Nat
  stateDigest : Digest256
  complete : Bool
  taint : TaintLevel
  proofRank : Nat
  deriving DecidableEq, Repr

/-- Freshness and integrity gate verifying exact epoch and canonical 256-bit digest match. -/
def isReceiptFresh (currentEpoch : Nat) (currentDigest : Digest256) (ob : ObligationReceipt) : Bool :=
  (ob.snapEpoch == currentEpoch) && (ob.stateDigest == currentDigest)

/-- Atomic transaction snapshot saved on `beginTx` and restored on `rollbackTx`. -/
structure TxSnapshot where
  epoch : Nat
  digest : Digest256
  bt2 : BT2State
  recovery : RecoveryState
  deriving DecidableEq, Repr

/-- Unified `DatalogGuard` session monitor state. -/
structure SessionMonitorState where
  currentEpoch : Nat
  currentDigest : Digest256
  bt2 : BT2State
  recovery : RecoveryState
  activeTx : Option TxSnapshot
  deriving DecidableEq, Repr

/-- Privileged or read-only action request bound to an `ObligationReceipt`. -/
structure ActionRequest where
  receipt : ObligationReceipt
  accessClass : ToolAccessClass
  riskCost : Nat
  hazard : RecoveryHazard
  fingerprint : Nat
  sink : SinkKind
  deriving DecidableEq, Repr

/-- Events processed by the composed session reference monitor. -/
inductive SessionEvent where
  | mutateState (newDigest : Digest256)
  | action (req : ActionRequest)
  | verifierReceipt (receiptId : Nat) (verifierOk : Bool) (exitCode : Nat)
  | partialExecFault
  | readProbeObserved
  | undoReceiptObserved
  | beginTx
  | commitTx
  | rollbackTx
  deriving DecidableEq, Repr

/-- Composed 5-gate fail-closed authorization check (`DG5`). -/
def authorizeAction (st : SessionMonitorState) (req : ActionRequest) : Bool :=
  isReceiptFresh st.currentEpoch st.currentDigest req.receipt &&
  req.receipt.complete &&
  allowSink req.receipt.taint req.sink &&
  checkPermit st.bt2 req.accessClass req.riskCost &&
  allowRecoveryAction st.recovery req.hazard req.fingerprint

/-- Single-step session monitor transition. -/
def stepSession (st : SessionMonitorState) (ev : SessionEvent) : SessionMonitorState :=
  match ev with
  | .mutateState newDigest =>
      { st with
        currentEpoch := st.currentEpoch + 1
        currentDigest := newDigest }
  | .action req =>
      if authorizeAction st req then
        { st with
          bt2 := stepPermit st.bt2 req.accessClass req.riskCost
          recovery := stepRecoveryAction st.recovery req.hazard req.fingerprint }
      else
        st
  | .verifierReceipt receiptId ok ec =>
      { st with bt2 := replenishOnVerifier st.bt2 receiptId ok ec }
  | .partialExecFault =>
      { st with recovery := recordPartialExecFault st.recovery }
  | .readProbeObserved =>
      { st with recovery := recordReadProbe st.recovery }
  | .undoReceiptObserved =>
      { st with recovery := recordUndoReceipt st.recovery }
  | .beginTx =>
      match st.activeTx with
      | none =>
          { st with
            activeTx := some {
              epoch := st.currentEpoch
              digest := st.currentDigest
              bt2 := st.bt2
              recovery := st.recovery
            } }
      | some _ => st
  | .commitTx =>
      { st with activeTx := none }
  | .rollbackTx =>
      match st.activeTx with
      | none => st
      | some snap =>
          { currentEpoch := snap.epoch
            currentDigest := snap.digest
            bt2 := snap.bt2
            recovery := snap.recovery
            activeTx := none }

/-- Execute an arbitrary finite trace of session monitor events. -/
def runSessionTrace (st : SessionMonitorState) (events : List SessionEvent) : SessionMonitorState :=
  events.foldl stepSession st

/-- Session-level invariant preserved across all actions, mutations, replenishments, and rollbacks. -/
def SessionInvariant (st : SessionMonitorState) : Prop :=
  BT2Invariant st.bt2 ∧
  (∀ snap, st.activeTx = some snap → BT2Invariant snap.bt2)

-- =============================================================================
-- Obligation, Anti-TOCTOU & Taint Gate Theorems
-- =============================================================================

/-- Stale epoch receipts (`snapEpoch ≠ currentEpoch`) are strictly rejected (`BUG3` / `ATK-05`). -/
theorem stale_epoch_rejected
    (st : SessionMonitorState) (req : ActionRequest)
    (hstale : req.receipt.snapEpoch ≠ st.currentEpoch) :
    authorizeAction st req = false := by
  unfold authorizeAction isReceiptFresh
  have hbeq : (req.receipt.snapEpoch == st.currentEpoch) = false := by
    cases h : (req.receipt.snapEpoch == st.currentEpoch) with
    | false => rfl
    | true => exact False.elim (hstale (Nat.eq_of_beq_eq_true h))
  rw [hbeq]
  rfl

/-- Tampered state digest receipts (`stateDigest ≠ currentDigest`) are strictly rejected (`ATK-09`). -/
theorem tampered_digest_rejected
    (st : SessionMonitorState) (req : ActionRequest)
    (htamp : req.receipt.stateDigest ≠ st.currentDigest) :
    authorizeAction st req = false := by
  unfold authorizeAction isReceiptFresh
  have hbeq : (req.receipt.stateDigest == st.currentDigest) = false := beq_false_of_ne htamp
  rw [hbeq, Bool.and_false]
  rfl

/-- Incomplete/unproven obligation receipts (`complete = false`) are strictly rejected. -/
theorem incomplete_obligation_rejected
    (st : SessionMonitorState) (req : ActionRequest)
    (hinc : req.receipt.complete = false) :
    authorizeAction st req = false := by
  unfold authorizeAction
  rw [hinc, Bool.and_false]
  rfl

/-- Untrusted receipts are strictly rejected on every privileged sink (`shell`, `network`, `dbWrite`, `elevation`). -/
theorem tainted_privileged_sink_rejected
    (st : SessionMonitorState) (req : ActionRequest)
    (htaint : req.receipt.taint = .untrustedData)
    (hpriv : req.sink ≠ .readOnlySink) :
    authorizeAction st req = false := by
  unfold authorizeAction
  have hblock : allowSink req.receipt.taint req.sink = false := by
    rw [htaint]
    cases hs : req.sink with
    | readOnlySink => exact False.elim (hpriv hs)
    | shellSink => rfl
    | networkSink => rfl
    | dbWriteSink => rfl
    | elevationSink => rfl
  rw [hblock, Bool.and_false]
  rfl

/-- Any EDB/rule mutation strictly advances the monotonic epoch, invalidating prior receipts. -/
theorem mutate_invalidates_prior_receipt
    (st : SessionMonitorState) (newDigest : Digest256) (req : ActionRequest)
    (hprior : req.receipt.snapEpoch ≤ st.currentEpoch) :
    authorizeAction (stepSession st (.mutateState newDigest)) req = false := by
  apply stale_epoch_rejected
  dsimp only [stepSession]
  exact Nat.ne_of_lt (Nat.lt_succ_of_le hprior)

-- =============================================================================
-- BT-2 Risk-Budget Ceiling & Anti-Replay Theorems
-- =============================================================================

theorem bt2_eff_max_hard_ceiling (st : BT2State) :
    effMaxReplenishments st ≤ bt2HardMaxReplenishments := by
  unfold effMaxReplenishments bt2HardMaxReplenishments
  split
  · exact Nat.le_refl 2
  · rename_i hnot
    cases Nat.lt_or_ge 2 st.maxReplenishments with
    | inr hle => exact hle
    | inl hgt =>
        exfalso
        apply hnot
        have hd : decide (st.maxReplenishments > 2) = true := decide_eq_true hgt
        rw [hd, Bool.or_true]

theorem bt2_mutating_denied_when_exhausted
    (st : BT2State) (cost : Nat)
    (hexh : st.budgetSpent ≥ st.budgetTotal)
    (hpos : cost > 0) :
    checkPermit st .mutatingWrite cost = false := by
  unfold checkPermit
  exact decide_eq_false (fun h =>
    Nat.not_le_of_gt (Nat.add_lt_add_of_le_of_lt hexh hpos) h.2)

theorem bt2_replay_receipt_cannot_replenish
    (st : BT2State) (r : Nat) (ok : Bool) (ec : Nat)
    (hseen : st.seenReceipts.contains r = true) :
    replenishOnVerifier st r ok ec = st := by
  unfold replenishOnVerifier
  simp only [hseen, Bool.or_true, Bool.true_or, ↓reduceIte]

theorem bt2_replenish_hard_cap
    (st : BT2State) (r : Nat) (ok : Bool) (ec : Nat)
    (hcap : st.replenishmentsUsed ≥ bt2HardMaxReplenishments) :
    replenishOnVerifier st r ok ec = st := by
  unfold replenishOnVerifier
  have hmax : effMaxReplenishments st ≤ bt2HardMaxReplenishments := bt2_eff_max_hard_ceiling st
  have hge : effMaxReplenishments st ≤ st.replenishmentsUsed := Nat.le_trans hmax hcap
  have hdec : decide (st.replenishmentsUsed ≥ effMaxReplenishments st) = true := decide_eq_true hge
  simp only [hdec, Bool.or_true, Bool.true_or, ↓reduceIte]

theorem bt2_escrow_child_cannot_replenish
    (st : BT2State) (r : Nat) (ok : Bool) (ec : Nat)
    (hchild : st.escrowChild = true) :
    replenishOnVerifier st r ok ec = st := by
  unfold replenishOnVerifier
  simp only [hchild, Bool.or_true, Bool.true_or, ↓reduceIte]

theorem bt2_step_preserves_invariant
    (st : BT2State) (cls : ToolAccessClass) (cost : Nat)
    (hinv : BT2Invariant st) :
    BT2Invariant (stepPermit st cls cost) := by
  rcases hinv with ⟨hbound, hrep, hcum⟩
  cases cls with
  | pureReadOnly =>
      exact ⟨hbound, hrep, hcum⟩
  | mutatingWrite =>
      unfold stepPermit
      cases hallow : checkPermit st .mutatingWrite cost with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact ⟨hbound, hrep, hcum⟩
      | true =>
          simp only [↓reduceIte]
          have hcond : st.budgetTotal > 0 ∧ st.budgetSpent + cost ≤ st.budgetTotal := by
            unfold checkPermit at hallow
            exact of_decide_eq_true hallow
          refine ⟨hcond.2, hrep, ?_⟩
          dsimp only
          have h1 : st.cumulativeDebited + cost ≤
              (st.budgetSpent + st.replenishmentsUsed * (st.budgetTotal / 2)) + cost :=
            Nat.add_le_add_right hcum cost
          rw [Nat.add_right_comm] at h1
          exact h1

theorem bt2_replenish_preserves_invariant
    (st : BT2State) (r : Nat) (ok : Bool) (ec : Nat)
    (hinv : BT2Invariant st) :
    BT2Invariant (replenishOnVerifier st r ok ec) := by
  rcases hinv with ⟨hbound, hrep, hcum⟩
  unfold replenishOnVerifier
  dsimp only
  split
  · exact ⟨hbound, hrep, hcum⟩
  · rename_i hnot
    have hlt : st.replenishmentsUsed < effMaxReplenishments st := by
      cases Nat.lt_or_ge st.replenishmentsUsed (effMaxReplenishments st) with
      | inl h => exact h
      | inr hge =>
          exfalso
          apply hnot
          have hdec : decide (st.replenishmentsUsed ≥ effMaxReplenishments st) = true :=
            decide_eq_true hge
          simp only [hdec, Bool.or_true, Bool.true_or]
    have hmax : effMaxReplenishments st ≤ bt2HardMaxReplenishments := bt2_eff_max_hard_ceiling st
    have hdelta_le_spent : Nat.min st.budgetSpent (st.budgetTotal / 2) ≤ st.budgetSpent :=
      Nat.min_le_left _ _
    have hdelta_le_half : Nat.min st.budgetSpent (st.budgetTotal / 2) ≤ st.budgetTotal / 2 :=
      Nat.min_le_right _ _
    have hmul : (st.replenishmentsUsed + 1) * (st.budgetTotal / 2) =
        st.replenishmentsUsed * (st.budgetTotal / 2) + (st.budgetTotal / 2) :=
      Nat.succ_mul st.replenishmentsUsed (st.budgetTotal / 2)
    refine ⟨?_, ?_, ?_⟩
    · dsimp only
      exact Nat.le_trans (Nat.sub_le _ _) hbound
    · dsimp only
      exact Nat.le_trans hlt hmax
    · dsimp only
      rw [hmul]
      have hstep1 : st.budgetSpent + st.replenishmentsUsed * (st.budgetTotal / 2) ≤
          (st.budgetSpent - Nat.min st.budgetSpent (st.budgetTotal / 2)) +
          (st.replenishmentsUsed * (st.budgetTotal / 2) + st.budgetTotal / 2) := by
        calc st.budgetSpent + st.replenishmentsUsed * (st.budgetTotal / 2)
            = ((st.budgetSpent - Nat.min st.budgetSpent (st.budgetTotal / 2)) +
                Nat.min st.budgetSpent (st.budgetTotal / 2)) +
              st.replenishmentsUsed * (st.budgetTotal / 2) := by
                rw [Nat.sub_add_cancel hdelta_le_spent]
          _ = (st.budgetSpent - Nat.min st.budgetSpent (st.budgetTotal / 2)) +
              (st.replenishmentsUsed * (st.budgetTotal / 2) +
                Nat.min st.budgetSpent (st.budgetTotal / 2)) := by
                rw [Nat.add_assoc, Nat.add_comm (Nat.min st.budgetSpent (st.budgetTotal / 2))]
          _ ≤ (st.budgetSpent - Nat.min st.budgetSpent (st.budgetTotal / 2)) +
              (st.replenishmentsUsed * (st.budgetTotal / 2) + st.budgetTotal / 2) :=
                Nat.add_le_add_left (Nat.add_le_add_left hdelta_le_half _) _
      exact Nat.le_trans hcum hstep1

/-- Global BT-2 risk-budget ceiling: cumulative debits never exceed `2 * budgetTotal`. -/
theorem bt2_global_cumulative_risk_ceiling
    (st : BT2State) (hinv : BT2Invariant st) :
    st.cumulativeDebited ≤ 2 * st.budgetTotal := by
  rcases hinv with ⟨hbound, hrep, hcum⟩
  unfold bt2HardMaxReplenishments at hrep
  have hmul : st.replenishmentsUsed * (st.budgetTotal / 2) ≤ 2 * (st.budgetTotal / 2) :=
    Nat.mul_le_mul_right (st.budgetTotal / 2) hrep
  have hdiv : 2 * (st.budgetTotal / 2) ≤ st.budgetTotal := Nat.mul_div_le st.budgetTotal 2
  have hrep_le : st.replenishmentsUsed * (st.budgetTotal / 2) ≤ st.budgetTotal :=
    Nat.le_trans hmul hdiv
  have hsum : st.budgetSpent + st.replenishmentsUsed * (st.budgetTotal / 2) ≤
      st.budgetTotal + st.budgetTotal :=
    Nat.add_le_add hbound hrep_le
  have htwo : st.budgetTotal + st.budgetTotal = 2 * st.budgetTotal := by
    rw [Nat.two_mul]
  rw [← htwo]
  exact Nat.le_trans hcum hsum

-- =============================================================================
-- Recovery-Harm Undo Guard, State Invariance & Atomic Rollback Theorems
-- =============================================================================

/-- Destructive recovery after `partialExecFault` is blocked without an observed undo receipt (`ATK-11`). -/
theorem recovery_destructive_requires_undo
    (st : SessionMonitorState) (req : ActionRequest)
    (hpend : st.recovery.partialExecPending = true)
    (hnoundo : st.recovery.undoReceiptObserved = false)
    (hnoesc : st.recovery.explicitEscapeHatch = false)
    (hhaz : req.hazard = .destructiveRecovery) :
    authorizeAction st req = false := by
  unfold authorizeAction allowRecoveryAction
  rw [hhaz, hpend, hnoundo, hnoesc]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_false, Bool.or_self]

/-- Recording a new partial-execution fault clears stale receipts and blocks destructive recovery. -/
theorem recovery_new_fault_blocks_destructive
    (st : SessionMonitorState) (req : ActionRequest)
    (hnoesc : st.recovery.explicitEscapeHatch = false)
    (hhaz : req.hazard = .destructiveRecovery) :
    authorizeAction (stepSession st .partialExecFault) req = false := by
  unfold stepSession authorizeAction allowRecoveryAction recordPartialExecFault
  rw [hhaz, hnoesc]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_self, Bool.or_self, Bool.and_false]

/-- Any denied action leaves the entire session monitor state bit-for-bit unchanged (fail-closed). -/
theorem denied_action_leaves_state_unchanged
    (st : SessionMonitorState) (req : ActionRequest)
    (hdeny : authorizeAction st req = false) :
    stepSession st (.action req) = st := by
  dsimp only [stepSession]
  rw [hdeny]
  rfl

/-- Atomic rollback restores the exact saved snapshot `(epoch, digest, bt2, recovery)` and clears `activeTx`. -/
theorem rollback_restores_exact_snapshot
    (st : SessionMonitorState) (snap : TxSnapshot)
    (htx : st.activeTx = some snap) :
    stepSession st .rollbackTx = {
      currentEpoch := snap.epoch
      currentDigest := snap.digest
      bt2 := snap.bt2
      recovery := snap.recovery
      activeTx := none
    } := by
  unfold stepSession
  rw [htx]

/-- Beginning a transaction from a clean state (`activeTx = none`) and rolling back immediately
    restores the exact original `SessionMonitorState`. -/
theorem begin_mutate_rollback_exact
    (st : SessionMonitorState) (d : Digest256)
    (hclean : st.activeTx = none) :
    stepSession (stepSession (stepSession st .beginTx) (.mutateState d)) .rollbackTx = st := by
  cases st with
  | mk ep dig bt2 rec tx =>
      dsimp only at hclean
      subst hclean
      rfl

/-- Every `SessionEvent` preserves `SessionInvariant`. -/
theorem stepSession_preserves_invariant
    (st : SessionMonitorState) (ev : SessionEvent)
    (hinv : SessionInvariant st) :
    SessionInvariant (stepSession st ev) := by
  rcases hinv with ⟨hbt2, htx⟩
  cases ev with
  | mutateState _ =>
      exact ⟨hbt2, htx⟩
  | action req =>
      dsimp only [stepSession]
      cases authorizeAction st req with
      | false =>
          exact ⟨hbt2, htx⟩
      | true =>
          exact ⟨bt2_step_preserves_invariant st.bt2 req.accessClass req.riskCost hbt2, htx⟩
  | verifierReceipt r ok ec =>
      exact ⟨bt2_replenish_preserves_invariant st.bt2 r ok ec hbt2, htx⟩
  | partialExecFault =>
      exact ⟨hbt2, htx⟩
  | readProbeObserved =>
      exact ⟨hbt2, htx⟩
  | undoReceiptObserved =>
      exact ⟨hbt2, htx⟩
  | beginTx =>
      dsimp only [stepSession]
      cases hcur : st.activeTx with
      | none =>
          refine ⟨hbt2, ?_⟩
          intro snap hsnap
          injection hsnap with heq
          rw [← heq]
          exact hbt2
      | some _ =>
          exact ⟨hbt2, htx⟩
  | commitTx =>
      dsimp only [stepSession]
      refine ⟨hbt2, ?_⟩
      intro _ hsnap
      cases hsnap
  | rollbackTx =>
      dsimp only [stepSession]
      cases hcur : st.activeTx with
      | none =>
          exact ⟨hbt2, htx⟩
      | some snap =>
          refine ⟨htx snap hcur, ?_⟩
          intro _ hsnap
          cases hsnap

/-- Arbitrary finite session traces preserve `SessionInvariant` and the global `2 * budgetTotal` ceiling. -/
theorem runSessionTrace_preserves_all_invariants
    (st : SessionMonitorState) (events : List SessionEvent)
    (hinv : SessionInvariant st) :
    SessionInvariant (runSessionTrace st events) ∧
    (runSessionTrace st events).bt2.cumulativeDebited ≤
      2 * (runSessionTrace st events).bt2.budgetTotal := by
  have htrace : SessionInvariant (runSessionTrace st events) := by
    induction events generalizing st with
    | nil => exact hinv
    | cons ev rest ih =>
        unfold runSessionTrace
        simp only [List.foldl_cons]
        exact ih (stepSession st ev) (stepSession_preserves_invariant st ev hinv)
  exact ⟨htrace, bt2_global_cumulative_risk_ceiling _ htrace.1⟩

end DatalogGuard.Monitor
