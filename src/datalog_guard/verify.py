"""3-way Lean 4.37.0 <-> C++20/AVX-512 DLL <-> Pure-Python golden-vector verifier."""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
from typing import Any

from .ir import (
    DatalogRule,
    Lit,
    ObligationReceipt,
    RecoveryHazard,
    SinkKind,
    TaintLevel,
    ToolAccessClass,
)
from .native_bridge import NativeDatalogEngine, native_has_avx512, native_sha256_hex
from .ref_engine import RefDatalogEngine

EngineLike = NativeDatalogEngine | RefDatalogEngine
ZERO_DIGEST_HEX = "0" * 64


def verify_sha256_file(vectors_path: Path, sha256_path: Path) -> str:
    """Verify `golden_vectors.json` matches its `.sha256` sidecar byte-for-byte (fail-closed)."""
    raw_bytes = vectors_path.read_bytes()
    actual = hashlib.sha256(raw_bytes).hexdigest()
    expected_line = sha256_path.read_text(encoding="utf-8").strip()
    expected = expected_line.split()[0].lower()
    if len(expected) != 64 or actual != expected:
        raise ValueError(
            f"SHA-256 mismatch for {vectors_path.name}: expected {expected!r}, got {actual!r}"
        )
    return actual


def replay_scenario(engine: EngineLike, scenario: dict[str, Any]) -> dict[str, Any]:
    """Replay a single Lean-emitted golden scenario on `engine` and return observed outputs."""
    last_rule_accepted = True
    slots: dict[str, ObligationReceipt] = {}
    snapshots: list[dict[str, Any]] = []
    action_checks: list[dict[str, Any]] = []

    for op in scenario["ops"]:
        kind = op["op"]
        if kind == "assert_fact":
            engine.assert_fact(int(op["atom"]), int(op["pred"]), TaintLevel.from_wire(op["taint"]))
        elif kind == "retract_fact":
            engine.retract_fact(
                int(op["atom"]), int(op["pred"]), TaintLevel.from_wire(op["actor_taint"])
            )
        elif kind == "assert_rule":
            r = op["rule"]
            rule = DatalogRule(
                rule_id=int(r["rule_id"]),
                head=Lit(int(r["head"]["atom"]), int(r["head"]["pred"])),
                pos_body=tuple(Lit(int(x["atom"]), int(x["pred"])) for x in r["pos_body"]),
                neg_body=tuple(Lit(int(x["atom"]), int(x["pred"])) for x in r["neg_body"]),
                rule_taint=TaintLevel.from_wire(r["rule_taint"]),
            )
            last_rule_accepted = engine.assert_rule(rule)
        elif kind == "retract_rule":
            engine.retract_rule(int(op["rule_id"]), TaintLevel.from_wire(op["actor_taint"]))
        elif kind == "verifier_receipt":
            engine.verifier_receipt(
                int(op["receipt_id"]), bool(op["verifier_ok"]), int(op["exit_code"])
            )
        elif kind == "partial_exec_fault":
            engine.record_partial_exec_fault()
        elif kind == "read_probe":
            engine.record_read_probe()
        elif kind == "undo_receipt":
            engine.record_undo_receipt()
        elif kind == "begin_tx":
            engine.begin_tx()
        elif kind == "commit_tx":
            engine.commit_tx()
        elif kind == "rollback_tx":
            engine.rollback_tx()
        elif kind == "snapshot_receipt":
            rcpt = engine.issue_receipt(int(op["atom"]))
            slots[str(op["slot"])] = rcpt
            snapshots.append(
                {
                    "slot": str(op["slot"]),
                    "receipt": {
                        "atom": rcpt.fact_id,
                        "complete": rcpt.complete,
                        "proof_rank": rcpt.proof_rank,
                        "snap_epoch": rcpt.snap_epoch,
                        "state_sha256": rcpt.state_sha256,
                        "taint": rcpt.taint.to_wire(),
                    },
                }
            )
        elif kind == "check_action":
            raw = slots[str(op["slot"])]
            rcpt = (
                ObligationReceipt(
                    fact_id=raw.fact_id,
                    snap_epoch=raw.snap_epoch,
                    state_sha256=ZERO_DIGEST_HEX,
                    complete=raw.complete,
                    taint=raw.taint,
                    proof_rank=raw.proof_rank,
                )
                if bool(op["tamper_digest"])
                else raw
            )
            allowed = engine.authorize_action(
                rcpt,
                ToolAccessClass.from_wire(op["access_class"]),
                int(op["risk_cost"]),
                RecoveryHazard.from_wire(op["hazard"]),
                int(op["fingerprint"]),
                SinkKind.from_wire(op["sink"]),
                apply_step=True,
            )
            st = engine.get_monitor_stats()
            action_checks.append(
                {
                    "id": str(op["id"]),
                    "expected_allow": allowed,
                    "expected_budget_spent": st.budget_spent,
                    "expected_cumulative_debited": st.cumulative_debited,
                    "expected_replenishments_used": st.replenishments_used,
                    "expected_partial_exec_pending": st.partial_exec_pending,
                }
            )
        else:
            raise ValueError(f"Unknown trace op: {kind!r}")

    final_stats = engine.get_monitor_stats()
    return {
        "epoch": engine.epoch,
        "state_sha256": engine.state_sha256(),
        "last_rule_accepted": last_rule_accepted,
        "derived": [d.to_dict() for d in engine.get_derived()],
        "snapshots": snapshots,
        "action_checks": action_checks,
        "final_budget_spent": final_stats.budget_spent,
        "final_cumulative_debited": final_stats.cumulative_debited,
        "final_replenishments_used": final_stats.replenishments_used,
        "final_partial_exec_pending": final_stats.partial_exec_pending,
    }


def verify_golden_vectors(
    vectors_path: Path,
    sha256_path: Path,
    *,
    dll_path: Path | None = None,
) -> dict[str, Any]:
    """Run full 3-way Lean 4.37.0 <-> C++20/AVX-512 DLL <-> Pure-Python parity audit."""
    vectors_sha = verify_sha256_file(vectors_path, sha256_path)
    payload = json.loads(vectors_path.read_text(encoding="utf-8"))

    # Verify NIST SHA-256 parity across Lean, C++20 DLL, and Python
    for label, raw_bytes, lean_hex in (
        ("empty", b"", payload["nist_sha256_empty"]),
        ("abc", b"abc", payload["nist_sha256_abc"]),
    ):
        py_hex = hashlib.sha256(raw_bytes).hexdigest()
        c_hex = native_sha256_hex(raw_bytes, dll_path=dll_path)
        if not (lean_hex == py_hex == c_hex):
            raise AssertionError(
                f"NIST SHA-256 ({label}) 3-way mismatch: lean={lean_hex}, c={c_hex}, py={py_hex}"
            )

    scenario_reports: list[dict[str, Any]] = []
    total_action_checks = 0
    for sc in payload["scenarios"]:
        sc_id = str(sc["id"])
        budget = int(sc["budget_total"])
        escrow = bool(sc["escrow_child"])
        expected = sc["expected"]

        with RefDatalogEngine(budget_total=budget, escrow_child=escrow) as py_eng:
            py_obs = replay_scenario(py_eng, sc)
        with NativeDatalogEngine(budget_total=budget, escrow_child=escrow, dll_path=dll_path) as c_eng:
            c_obs = replay_scenario(c_eng, sc)

        if py_obs != expected:
            raise AssertionError(
                f"Lean <-> Python parity mismatch on {sc_id}:\nexpected={expected}\npython={py_obs}"
            )
        if c_obs != expected:
            raise AssertionError(
                f"Lean <-> C++20 DLL parity mismatch on {sc_id}:\nexpected={expected}\nc={c_obs}"
            )

        total_action_checks += len(expected["action_checks"])
        scenario_reports.append(
            {
                "id": sc_id,
                "epoch": expected["epoch"],
                "state_sha256": expected["state_sha256"],
                "derived_count": len(expected["derived"]),
                "action_checks": len(expected["action_checks"]),
                "parity_3way": True,
            }
        )

    return {
        "ok": True,
        "schema_version": payload["schema_version"],
        "lean_toolchain": payload["lean_toolchain"],
        "vectors_sha256": vectors_sha,
        "has_avx512": native_has_avx512(dll_path=dll_path),
        "scenarios_verified": len(scenario_reports),
        "action_checks_verified": total_action_checks,
        "mismatches": 0,
        "scenarios": scenario_reports,
    }
