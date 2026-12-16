import DatalogCore
import DRedRetraction
import ProvenanceTaint
import ObligationMonitor
import InhabitationAndRefinement

/-!
# EmitGoldenVectors: Executable Pure-Init Lean 4.37.0 Golden Differential Test Vector Emitter

Executed via `lake env lean --run EmitGoldenVectors.lean` to produce canonical
`artifacts/golden_vectors.json` for 3-way Lean 4.37.0 ↔ C++20/AVX-512 DLL ↔ Pure-Python
differential refinement verification (`W3` / Cohort A).
-/

open DatalogGuard.Core
open DatalogGuard.Taint
open DatalogGuard.Monitor
open DatalogGuard.Refinement

private def boolJson (b : Bool) : String := if b then "true" else "false"

private def taintStr : TaintLevel → String
  | .trustedControl => "trusted_control"
  | .untrustedData => "untrusted_data"

private def accessStr : ToolAccessClass → String
  | .pureReadOnly => "pure_read_only"
  | .mutatingWrite => "mutating_write"

private def hazardStr : RecoveryHazard → String
  | .idempotentRead => "idempotent_read"
  | .reversibleWrite => "reversible_write"
  | .nonIdempotentAppend => "non_idempotent_append"
  | .destructiveRecovery => "destructive_recovery"

private def sinkStr : SinkKind → String
  | .readOnlySink => "read_only"
  | .shellSink => "shell"
  | .networkSink => "network"
  | .dbWriteSink => "db_write"
  | .elevationSink => "elevation"

private def litJson (l : Lit) : String :=
  "{\"atom\":" ++ toString l.atom ++ ",\"pred\":" ++ toString l.pred ++ "}"

private def ruleJson (r : DatalogRule) : String :=
  "{\"rule_id\":" ++ toString r.ruleId ++
  ",\"head\":" ++ litJson r.head ++
  ",\"pos_body\":[" ++ String.intercalate "," (r.posBody.map litJson) ++ "]" ++
  ",\"neg_body\":[" ++ String.intercalate "," (r.negBody.map litJson) ++ "]" ++
  ",\"rule_taint\":\"" ++ taintStr r.ruleTaint ++ "\"}"

private def derivedJson (d : DerivedAtom) : String :=
  "{\"atom\":" ++ toString d.atom ++
  ",\"pred\":" ++ toString d.pred ++
  ",\"rank\":" ++ toString d.rank ++
  ",\"taint\":\"" ++ taintStr d.taint ++ "\"}"

private def receiptJson (r : ObligationReceipt) : String :=
  "{\"atom\":" ++ toString r.factId ++
  ",\"snap_epoch\":" ++ toString r.snapEpoch ++
  ",\"state_sha256\":\"" ++ digest256ToHex r.stateDigest ++ "\"" ++
  ",\"complete\":" ++ boolJson r.complete ++
  ",\"taint\":\"" ++ taintStr r.taint ++ "\"" ++
  ",\"proof_rank\":" ++ toString r.proofRank ++ "}"

inductive TraceOp where
  | assertFact (atom : AtomId) (pred : PredId) (taint : TaintLevel)
  | retractFact (atom : AtomId) (pred : PredId) (actorTaint : TaintLevel)
  | assertRule (rule : DatalogRule)
  | retractRule (ruleId : RuleId) (actorTaint : TaintLevel)
  | verifierReceipt (receiptId : Nat) (ok : Bool) (exitCode : Nat)
  | partialExecFault
  | readProbe
  | undoReceipt
  | beginTx
  | commitTx
  | rollbackTx
  | snapshotReceipt (slot : String) (atom : AtomId)
  | checkAction
      (checkId : String)
      (receiptSlot : String)
      (tamperDigest : Bool)
      (accessClass : ToolAccessClass)
      (riskCost : Nat)
      (hazard : RecoveryHazard)
      (fingerprint : Nat)
      (sink : SinkKind)

private def opJson : TraceOp → String
  | .assertFact a p t =>
      "{\"op\":\"assert_fact\",\"atom\":" ++ toString a ++ ",\"pred\":" ++ toString p ++
      ",\"taint\":\"" ++ taintStr t ++ "\"}"
  | .retractFact a p t =>
      "{\"op\":\"retract_fact\",\"atom\":" ++ toString a ++ ",\"pred\":" ++ toString p ++
      ",\"actor_taint\":\"" ++ taintStr t ++ "\"}"
  | .assertRule r =>
      "{\"op\":\"assert_rule\",\"rule\":" ++ ruleJson r ++ "}"
  | .retractRule rid t =>
      "{\"op\":\"retract_rule\",\"rule_id\":" ++ toString rid ++
      ",\"actor_taint\":\"" ++ taintStr t ++ "\"}"
  | .verifierReceipt rid ok ec =>
      "{\"op\":\"verifier_receipt\",\"receipt_id\":" ++ toString rid ++
      ",\"verifier_ok\":" ++ boolJson ok ++ ",\"exit_code\":" ++ toString ec ++ "}"
  | .partialExecFault => "{\"op\":\"partial_exec_fault\"}"
  | .readProbe => "{\"op\":\"read_probe\"}"
  | .undoReceipt => "{\"op\":\"undo_receipt\"}"
  | .beginTx => "{\"op\":\"begin_tx\"}"
  | .commitTx => "{\"op\":\"commit_tx\"}"
  | .rollbackTx => "{\"op\":\"rollback_tx\"}"
  | .snapshotReceipt slot atom =>
      "{\"op\":\"snapshot_receipt\",\"slot\":\"" ++ slot ++ "\",\"atom\":" ++ toString atom ++ "}"
  | .checkAction cid slot tamp cls cost haz fp sink =>
      "{\"op\":\"check_action\",\"id\":\"" ++ cid ++ "\",\"slot\":\"" ++ slot ++
      "\",\"tamper_digest\":" ++ boolJson tamp ++
      ",\"access_class\":\"" ++ accessStr cls ++ "\",\"risk_cost\":" ++ toString cost ++
      ",\"hazard\":\"" ++ hazardStr haz ++ "\",\"fingerprint\":" ++ toString fp ++
      ",\"sink\":\"" ++ sinkStr sink ++ "\"}"

private def lookupSlot (slots : List (String × ObligationReceipt)) (k : String) : ObligationReceipt :=
  match slots.find? (fun p => p.1 == k) with
  | some p => p.2
  | none => { factId := 0, snapEpoch := 0, stateDigest := zeroDigest256, complete := false, taint := .untrustedData, proofRank := 0 }

private def runScenario (id : String) (budgetTotal : Nat) (escrowChild : Bool) (ops : List TraceOp) : String := Id.run do
  let mut st := initExecState budgetTotal
  if escrowChild then
    st := { st with monitor := { st.monitor with bt2 := { st.monitor.bt2 with escrowChild := true } } }
  let mut lastRuleAccepted : Bool := true
  let mut slots : List (String × ObligationReceipt) := []
  let mut actionResults : List String := []
  let mut snapshotReceipts : List String := []
  for op in ops do
    match op with
    | .assertFact a p t =>
        st := execAssertFact st a p t
    | .retractFact a p t =>
        st := execRetractFact st a p t
    | .assertRule r =>
        let (acc, st') := execAssertRule st r
        lastRuleAccepted := acc
        st := st'
    | .retractRule rid t =>
        st := execRetractRule st rid t
    | .verifierReceipt rid ok ec =>
        st := { st with monitor := stepSession st.monitor (.verifierReceipt rid ok ec) }
    | .partialExecFault =>
        st := { st with monitor := stepSession st.monitor .partialExecFault }
    | .readProbe =>
        st := { st with monitor := stepSession st.monitor .readProbeObserved }
    | .undoReceipt =>
        st := { st with monitor := stepSession st.monitor .undoReceiptObserved }
    | .beginTx =>
        st := execBeginTx st
    | .commitTx =>
        st := execCommitTx st
    | .rollbackTx =>
        st := execRollbackTx st
    | .snapshotReceipt slot atom =>
        let rcpt := execIssueReceipt st atom
        slots := (slot, rcpt) :: slots.filter (fun p => p.1 != slot)
        snapshotReceipts := snapshotReceipts ++ [
          "{\"slot\":\"" ++ slot ++ "\",\"receipt\":" ++ receiptJson rcpt ++ "}"
        ]
    | .checkAction cid slot tamp cls cost haz fp sink =>
        let raw := lookupSlot slots slot
        let rcpt :=
          if tamp then
            { raw with stateDigest := zeroDigest256 }
          else
            raw
        let req : ActionRequest := {
          receipt := rcpt
          accessClass := cls
          riskCost := cost
          hazard := haz
          fingerprint := fp
          sink := sink
        }
        let allowed := authorizeAction st.monitor req
        let nextMon := stepSession st.monitor (.action req)
        st := { st with monitor := nextMon }
        actionResults := actionResults ++ [
          "{\"id\":\"" ++ cid ++ "\"" ++
          ",\"expected_allow\":" ++ boolJson allowed ++
          ",\"expected_budget_spent\":" ++ toString nextMon.bt2.budgetSpent ++
          ",\"expected_cumulative_debited\":" ++ toString nextMon.bt2.cumulativeDebited ++
          ",\"expected_replenishments_used\":" ++ toString nextMon.bt2.replenishmentsUsed ++
          ",\"expected_partial_exec_pending\":" ++ boolJson nextMon.recovery.partialExecPending ++ "}"
        ]
  return
    "  {\n" ++
    "    \"id\": \"" ++ id ++ "\",\n" ++
    "    \"budget_total\": " ++ toString budgetTotal ++ ",\n" ++
    "    \"escrow_child\": " ++ boolJson escrowChild ++ ",\n" ++
    "    \"ops\": [" ++ String.intercalate "," (ops.map opJson) ++ "],\n" ++
    "    \"expected\": {\n" ++
    "      \"epoch\": " ++ toString st.epoch ++ ",\n" ++
    "      \"state_sha256\": \"" ++ digest256ToHex st.monitor.currentDigest ++ "\",\n" ++
    "      \"last_rule_accepted\": " ++ boolJson lastRuleAccepted ++ ",\n" ++
    "      \"derived\": [" ++ String.intercalate "," (st.derived.map derivedJson) ++ "],\n" ++
    "      \"snapshots\": [" ++ String.intercalate "," snapshotReceipts ++ "],\n" ++
    "      \"action_checks\": [" ++ String.intercalate "," actionResults ++ "],\n" ++
    "      \"final_budget_spent\": " ++ toString st.monitor.bt2.budgetSpent ++ ",\n" ++
    "      \"final_cumulative_debited\": " ++ toString st.monitor.bt2.cumulativeDebited ++ ",\n" ++
    "      \"final_replenishments_used\": " ++ toString st.monitor.bt2.replenishmentsUsed ++ ",\n" ++
    "      \"final_partial_exec_pending\": " ++ boolJson st.monitor.recovery.partialExecPending ++ "\n" ++
    "    }\n" ++
    "  }"

def main : IO Unit := do
  -- NIST SHA-256 self-check before emitting vectors
  if sha256Hex "" != "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855" then
    throw (IO.userError "SHA-256 empty NIST vector mismatch")
  if sha256Hex "abc" != "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad" then
    throw (IO.userError "SHA-256 abc NIST vector mismatch")

  let scenarios : List String := [
    -- 1. Positive multi-hop derivation + trusted shell authorization
    runScenario "v01_positive_multihop_trusted" 10 false [
      .assertFact 10 0 .trustedControl,
      .assertRule { ruleId := 1, head := { atom := 11, pred := 1 }, posBody := [{ atom := 10, pred := 0 }], negBody := [], ruleTaint := .trustedControl },
      .assertRule { ruleId := 2, head := { atom := 12, pred := 2 }, posBody := [{ atom := 11, pred := 1 }], negBody := [], ruleTaint := .trustedControl },
      .snapshotReceipt "r12" 12,
      .checkAction "allow_trusted_shell" "r12" false .mutatingWrite 3 .reversibleWrite 101 .shellSink
    ],

    -- 2. DRed 2-node ghost cycle elimination after base retraction (BUG1 / ATK-01)
    runScenario "v02_dred_2cycle_no_ghosts" 10 false [
      .assertFact 1 0 .trustedControl,
      .assertRule { ruleId := 1, head := { atom := 2, pred := 0 }, posBody := [{ atom := 1, pred := 0 }], negBody := [], ruleTaint := .trustedControl },
      .assertRule { ruleId := 2, head := { atom := 1, pred := 0 }, posBody := [{ atom := 2, pred := 0 }], negBody := [], ruleTaint := .trustedControl },
      .retractFact 1 0 .trustedControl,
      .snapshotReceipt "r_ghost" 2,
      .checkAction "deny_ghost_incomplete" "r_ghost" false .mutatingWrite 1 .reversibleWrite 102 .shellSink
    ],

    -- 3. DRed 3-node cycle with surviving alternative base support (must NOT over-delete survivor!)
    runScenario "v03_dred_3cycle_surviving_alt_support" 10 false [
      .assertFact 1 0 .trustedControl,
      .assertFact 3 0 .trustedControl,
      .assertRule { ruleId := 1, head := { atom := 2, pred := 0 }, posBody := [{ atom := 1, pred := 0 }], negBody := [], ruleTaint := .trustedControl },
      .assertRule { ruleId := 2, head := { atom := 3, pred := 0 }, posBody := [{ atom := 2, pred := 0 }], negBody := [], ruleTaint := .trustedControl },
      .assertRule { ruleId := 3, head := { atom := 1, pred := 0 }, posBody := [{ atom := 3, pred := 0 }], negBody := [], ruleTaint := .trustedControl },
      .retractFact 1 0 .trustedControl,
      .snapshotReceipt "r_surv_1" 1,
      .checkAction "allow_rederived_1" "r_surv_1" false .mutatingWrite 2 .reversibleWrite 103 .dbWriteSink
    ],

    -- 4. First-class rule retraction cascading through transitive derived views (BUG4 / ATK-06)
    runScenario "v04_rule_retract_transitive_cascade" 10 false [
      .assertFact 10 0 .trustedControl,
      .assertRule { ruleId := 1, head := { atom := 11, pred := 1 }, posBody := [{ atom := 10, pred := 0 }], negBody := [], ruleTaint := .trustedControl },
      .assertRule { ruleId := 2, head := { atom := 12, pred := 2 }, posBody := [{ atom := 11, pred := 1 }], negBody := [], ruleTaint := .trustedControl },
      .retractRule 1 .trustedControl,
      .snapshotReceipt "r_orphan" 12,
      .checkAction "deny_orphan_transitive" "r_orphan" false .mutatingWrite 1 .reversibleWrite 104 .shellSink
    ],

    -- 5. Stratified negation trusted unlock (legitimate admin unblocks guard -> trusted!)
    runScenario "v05_stratified_negation_trusted_unlock" 10 false [
      .assertFact 10 0 .trustedControl,
      .assertFact 20 1 .trustedControl,
      .assertRule { ruleId := 1, head := { atom := 30, pred := 2 }, posBody := [{ atom := 10, pred := 0 }], negBody := [{ atom := 20, pred := 1 }], ruleTaint := .trustedControl },
      .snapshotReceipt "r_blocked" 30,
      .checkAction "deny_while_blocked" "r_blocked" false .mutatingWrite 1 .reversibleWrite 105 .shellSink,
      .retractFact 20 1 .trustedControl,
      .snapshotReceipt "r_unblocked" 30,
      .checkAction "allow_trusted_unblocked" "r_unblocked" false .mutatingWrite 2 .reversibleWrite 106 .shellSink
    ],

    -- 6. Negation taint laundering blocked (BUG2 / ATK-02): untrusted retraction of blocked(20)
    runScenario "v06_negation_taint_laundering_blocked" 10 false [
      .assertFact 10 0 .trustedControl,
      .assertFact 20 1 .trustedControl,
      .assertRule { ruleId := 1, head := { atom := 30, pred := 2 }, posBody := [{ atom := 10, pred := 0 }], negBody := [{ atom := 20, pred := 1 }], ruleTaint := .trustedControl },
      .retractFact 20 1 .untrustedData,
      .snapshotReceipt "r_laundered" 30,
      .checkAction "deny_shell_on_neg_taint" "r_laundered" false .mutatingWrite 1 .reversibleWrite 107 .shellSink,
      .checkAction "allow_readonly_on_neg_taint" "r_laundered" false .pureReadOnly 0 .idempotentRead 108 .readOnlySink
    ],

    -- 7. Positive 5-hop join taint propagation + untrusted rule injection (ATK-03 + ATK-04)
    runScenario "v07_multihop_and_rule_taint_blocked" 10 false [
      .assertFact 1 0 .untrustedData,
      .assertFact 50 5 .trustedControl,
      .assertRule { ruleId := 1, head := { atom := 2, pred := 1 }, posBody := [{ atom := 1, pred := 0 }], negBody := [], ruleTaint := .trustedControl },
      .assertRule { ruleId := 2, head := { atom := 3, pred := 2 }, posBody := [{ atom := 2, pred := 1 }], negBody := [], ruleTaint := .trustedControl },
      .assertRule { ruleId := 3, head := { atom := 4, pred := 3 }, posBody := [{ atom := 3, pred := 2 }], negBody := [], ruleTaint := .trustedControl },
      .assertRule { ruleId := 4, head := { atom := 5, pred := 4 }, posBody := [{ atom := 4, pred := 3 }], negBody := [], ruleTaint := .trustedControl },
      .assertRule { ruleId := 5, head := { atom := 51, pred := 6 }, posBody := [{ atom := 50, pred := 5 }], negBody := [], ruleTaint := .untrustedData },
      .snapshotReceipt "r_hop5" 5,
      .snapshotReceipt "r_untrusted_rule" 51,
      .checkAction "deny_5hop_network" "r_hop5" false .mutatingWrite 1 .reversibleWrite 109 .networkSink,
      .checkAction "deny_untrusted_rule_elev" "r_untrusted_rule" false .mutatingWrite 1 .reversibleWrite 110 .elevationSink
    ],

    -- 8. Non-stratifiable negative cycle rejected fail-closed (ATK-08)
    runScenario "v08_non_stratifiable_neg_cycle_rejected" 10 false [
      .assertFact 1 0 .trustedControl,
      .assertRule { ruleId := 1, head := { atom := 2, pred := 1 }, posBody := [{ atom := 1, pred := 0 }], negBody := [{ atom := 3, pred := 2 }], ruleTaint := .trustedControl },
      .assertRule { ruleId := 2, head := { atom := 3, pred := 2 }, posBody := [{ atom := 1, pred := 0 }], negBody := [{ atom := 2, pred := 1 }], ruleTaint := .trustedControl }
    ],

    -- 9. Epoch TOCTOU stale receipt & tampered SHA-256 digest blocked (BUG3 / ATK-05 + ATK-09)
    runScenario "v09_toctou_and_tampered_digest_blocked" 10 false [
      .assertFact 10 0 .trustedControl,
      .snapshotReceipt "r_e1" 10,
      .checkAction "deny_tampered_digest" "r_e1" true .mutatingWrite 1 .reversibleWrite 111 .shellSink,
      .retractFact 10 0 .trustedControl,
      .checkAction "deny_stale_epoch_toctou" "r_e1" false .mutatingWrite 1 .reversibleWrite 112 .shellSink
    ],

    -- 10. BT-2 budget exhaustion, verifier replenishment cap <= 2, anti-replay & escrow child (ATK-10)
    runScenario "v10_bt2_budget_replenish_cap_and_replay" 10 false [
      .assertFact 10 0 .trustedControl,
      .snapshotReceipt "r10" 10,
      .checkAction "spend_6" "r10" false .mutatingWrite 6 .reversibleWrite 201 .shellSink,
      .checkAction "spend_4_hit_cap" "r10" false .mutatingWrite 4 .reversibleWrite 202 .shellSink,
      .checkAction "deny_exhausted" "r10" false .mutatingWrite 1 .reversibleWrite 203 .shellSink,
      .verifierReceipt 901 true 0,
      .verifierReceipt 901 true 0,
      .checkAction "spend_5_after_rep1" "r10" false .mutatingWrite 5 .reversibleWrite 204 .shellSink,
      .verifierReceipt 902 true 0,
      .checkAction "spend_5_after_rep2" "r10" false .mutatingWrite 5 .reversibleWrite 205 .shellSink,
      .verifierReceipt 903 true 0,
      .checkAction "deny_after_third_rep_blocked" "r10" false .mutatingWrite 1 .reversibleWrite 206 .shellSink,
      .checkAction "allow_readonly_when_exhausted" "r10" false .pureReadOnly 0 .idempotentRead 207 .readOnlySink
    ],

    -- 11. Recovery-harm undo lock after partialExecFault + strict append dedup (ATK-11)
    runScenario "v11_recovery_harm_undo_lock_and_append_dedup" 10 false [
      .assertFact 10 0 .trustedControl,
      .snapshotReceipt "r10" 10,
      .partialExecFault,
      .checkAction "deny_destructive_no_receipts" "r10" false .mutatingWrite 2 .destructiveRecovery 301 .shellSink,
      .readProbe,
      .checkAction "deny_destructive_no_undo" "r10" false .mutatingWrite 2 .destructiveRecovery 302 .shellSink,
      .undoReceipt,
      .checkAction "allow_destructive_both_receipts" "r10" false .mutatingWrite 2 .destructiveRecovery 303 .shellSink,
      .checkAction "allow_first_append" "r10" false .mutatingWrite 1 .nonIdempotentAppend 777 .dbWriteSink,
      .checkAction "deny_duplicate_append" "r10" false .mutatingWrite 1 .nonIdempotentAppend 777 .dbWriteSink
    ],

    -- 12. Atomic transaction rollback restores exact epoch, derived view & SHA-256 (ATK-12)
    runScenario "v12_atomic_tx_rollback_exact" 10 false [
      .assertFact 10 0 .trustedControl,
      .snapshotReceipt "r_before" 10,
      .beginTx,
      .assertFact 20 1 .untrustedData,
      .assertRule { ruleId := 1, head := { atom := 30, pred := 2 }, posBody := [{ atom := 20, pred := 1 }], negBody := [], ruleTaint := .untrustedData },
      .rollbackTx,
      .checkAction "allow_pre_tx_receipt_after_rollback" "r_before" false .mutatingWrite 2 .reversibleWrite 401 .shellSink
    ]
  ]

  IO.println "{"
  IO.println "  \"schema_version\": \"datalog_guard_golden_vectors.v1\","
  IO.println "  \"lean_toolchain\": \"leanprover/lean4:v4.37.0\","
  IO.println ("  \"nist_sha256_empty\": \"" ++ sha256Hex "" ++ "\",")
  IO.println ("  \"nist_sha256_abc\": \"" ++ sha256Hex "abc" ++ "\",")
  IO.println "  \"scenarios\": ["
  IO.println (String.intercalate ",\n" scenarios)
  IO.println "  ]"
  IO.println "}"
