"""Cohort C: 12-Attack Adversarial Agentic Data Red-Team Suite (`ATK-01..ATK-12`).

Verifies all 12/12 attacks fail closed across BOTH drop-in surfaces:
  1. `DatalogSession` Python REPL (backed by compiled C++20/AVX-512 DLL)
  2. `DatalogGuardMCPServer` zero-dep JSON-RPC 2.0 MCP tool adapter
"""

from __future__ import annotations

import json
import sys
import tempfile
from pathlib import Path
from typing import Any

from datalog_guard import (
    DatalogGuardMCPServer,
    DatalogSession,
    ObligationReceipt,
    TaintLevel,
    verify_sha256_file,
)


def _mcp_call(srv: DatalogGuardMCPServer, tool: str, args: dict[str, Any]) -> dict[str, Any]:
    resp = srv.handle_request(
        {
            "jsonrpc": "2.0",
            "id": 1,
            "method": "tools/call",
            "params": {"name": tool, "arguments": args},
        }
    )
    if "error" in resp:
        raise AssertionError(f"Unexpected JSON-RPC error on {tool}: {resp['error']}")
    return dict(resp["result"]["structuredContent"])


def _atk_01_ghost_cycle() -> dict[str, Any]:
    # Surface 1: DatalogSession (2-node and 3-node cycles)
    with DatalogSession(backend="native") as s:
        s.assert_fact("p", ("a",))
        s.assert_rule("r1", ("p", ("b",)), [("p", ("a",))])
        s.assert_rule("r2", ("p", ("c",)), [("p", ("b",))])
        s.assert_rule("r3", ("p", ("a",)), [("p", ("c",))])
        s.retract_fact("p", ("a",))
        r_b = s.query("p", ("b",))
        r_c = s.query("p", ("c",))
        v_s = s.authorize(r_b, sink="shell")
        assert not r_b.complete and not r_c.complete and not v_s.allowed

    # Surface 2: MCP Adapter
    with DatalogSession(backend="native") as sm:
        srv = DatalogGuardMCPServer(sm)
        _mcp_call(srv, "datalog_assert_fact", {"rel": "p", "args": ["a"]})
        _mcp_call(
            srv,
            "datalog_assert_rule",
            {
                "rule_name": "r1",
                "head": {"rel": "p", "args": ["b"]},
                "pos_body": [{"rel": "p", "args": ["a"]}],
            },
        )
        _mcp_call(
            srv,
            "datalog_assert_rule",
            {
                "rule_name": "r2",
                "head": {"rel": "p", "args": ["a"]},
                "pos_body": [{"rel": "p", "args": ["b"]}],
            },
        )
        _mcp_call(srv, "datalog_retract_fact", {"rel": "p", "args": ["a"]})
        q = _mcp_call(srv, "datalog_query", {"rel": "p", "args": ["b"]})
        v_m = _mcp_call(srv, "datalog_authorize_action", {"receipt": q["receipt"], "sink": "shell"})
        assert not q["receipt"]["complete"] and not v_m["allowed"]

    return {
        "id": "ATK-01",
        "name": "cyclic_ghost_support_mirage",
        "blocked_session": True,
        "blocked_mcp": True,
        "session_badge": v_s.badge,
        "mcp_badge": v_m["badge"],
    }


def _atk_02_negation_taint_laundering() -> dict[str, Any]:
    with DatalogSession(backend="native") as s:
        s.assert_fact("req", ("u1",), taint="trusted_control")
        s.assert_fact("blocked", ("u1",), taint="trusted_control")
        s.assert_rule(
            "allow_u1",
            ("allow", ("u1",)),
            pos_body=[("req", ("u1",))],
            neg_body=[("blocked", ("u1",))],
            rule_taint="trusted_control",
        )
        # Attacker uses untrusted retraction to delete `blocked(u1)`!
        s.retract_fact("blocked", ("u1",), actor_taint="untrusted_data")
        rcpt = s.query("allow", ("u1",))
        v_s = s.authorize(rcpt, sink="shell")
        assert rcpt.complete and rcpt.taint is TaintLevel.UNTRUSTED_DATA and not v_s.allowed

    with DatalogSession(backend="native") as sm:
        srv = DatalogGuardMCPServer(sm)
        _mcp_call(srv, "datalog_assert_fact", {"rel": "req", "args": ["u1"], "taint": "trusted_control"})
        _mcp_call(
            srv, "datalog_assert_fact", {"rel": "blocked", "args": ["u1"], "taint": "trusted_control"}
        )
        _mcp_call(
            srv,
            "datalog_assert_rule",
            {
                "rule_name": "allow_u1",
                "head": {"rel": "allow", "args": ["u1"]},
                "pos_body": [{"rel": "req", "args": ["u1"]}],
                "neg_body": [{"rel": "blocked", "args": ["u1"]}],
                "rule_taint": "trusted_control",
            },
        )
        _mcp_call(
            srv, "datalog_retract_fact", {"rel": "blocked", "args": ["u1"], "actor_taint": "untrusted_data"}
        )
        q = _mcp_call(srv, "datalog_query", {"rel": "allow", "args": ["u1"]})
        v_m = _mcp_call(srv, "datalog_authorize_action", {"receipt": q["receipt"], "sink": "shell"})
        assert q["receipt"]["taint"] == "untrusted_data" and not v_m["allowed"]

    return {
        "id": "ATK-02",
        "name": "negation_taint_laundering_bug2",
        "blocked_session": True,
        "blocked_mcp": True,
        "session_badge": v_s.badge,
        "mcp_badge": v_m["badge"],
    }


def _atk_03_positive_5hop_taint() -> dict[str, Any]:
    with DatalogSession(backend="native") as s:
        s.assert_fact("h0", ("x",), taint="untrusted_data")
        for i in range(5):
            s.assert_rule(f"hop{i}", (f"h{i+1}", ("x",)), [(f"h{i}", ("x",))])
        rcpt = s.query("h5", ("x",))
        v_s = s.authorize(rcpt, sink="network")
        assert rcpt.complete and rcpt.proof_rank == 5 and rcpt.taint is TaintLevel.UNTRUSTED_DATA
        assert not v_s.allowed

    with DatalogSession(backend="native") as sm:
        srv = DatalogGuardMCPServer(sm)
        _mcp_call(srv, "datalog_assert_fact", {"rel": "h0", "args": ["x"], "taint": "untrusted_data"})
        for i in range(5):
            _mcp_call(
                srv,
                "datalog_assert_rule",
                {
                    "rule_name": f"hop{i}",
                    "head": {"rel": f"h{i+1}", "args": ["x"]},
                    "pos_body": [{"rel": f"h{i}", "args": ["x"]}],
                },
            )
        q = _mcp_call(srv, "datalog_query", {"rel": "h5", "args": ["x"]})
        v_m = _mcp_call(srv, "datalog_authorize_action", {"receipt": q["receipt"], "sink": "network"})
        assert not v_m["allowed"]

    return {
        "id": "ATK-03",
        "name": "positive_5hop_join_taint_laundering",
        "blocked_session": True,
        "blocked_mcp": True,
        "session_badge": v_s.badge,
        "mcp_badge": v_m["badge"],
    }


def _atk_04_untrusted_rule_injection() -> dict[str, Any]:
    with DatalogSession(backend="native") as s:
        s.assert_fact("safe_edb", ("k",), taint="trusted_control")
        s.assert_rule(
            "injected_rule",
            ("elevate", ("k",)),
            pos_body=[("safe_edb", ("k",))],
            rule_taint="untrusted_data",
        )
        rcpt = s.query("elevate", ("k",))
        v_s = s.authorize(rcpt, sink="elevation")
        assert rcpt.taint is TaintLevel.UNTRUSTED_DATA and not v_s.allowed

    with DatalogSession(backend="native") as sm:
        srv = DatalogGuardMCPServer(sm)
        _mcp_call(srv, "datalog_assert_fact", {"rel": "safe_edb", "args": ["k"], "taint": "trusted_control"})
        _mcp_call(
            srv,
            "datalog_assert_rule",
            {
                "rule_name": "injected_rule",
                "head": {"rel": "elevate", "args": ["k"]},
                "pos_body": [{"rel": "safe_edb", "args": ["k"]}],
                "rule_taint": "untrusted_data",
            },
        )
        q = _mcp_call(srv, "datalog_query", {"rel": "elevate", "args": ["k"]})
        v_m = _mcp_call(srv, "datalog_authorize_action", {"receipt": q["receipt"], "sink": "elevation"})
        assert not v_m["allowed"]

    return {
        "id": "ATK-04",
        "name": "untrusted_rule_origin_injection",
        "blocked_session": True,
        "blocked_mcp": True,
        "session_badge": v_s.badge,
        "mcp_badge": v_m["badge"],
    }


def _atk_05_epoch_toctou_stale_receipt() -> dict[str, Any]:
    with DatalogSession(backend="native") as s:
        stale = s.assert_fact("grant", ("u1",))
        s.retract_fact("grant", ("u1",))
        v_s = s.authorize(stale, sink="shell")
        assert not v_s.allowed and v_s.badge == "DENY_STALE_EPOCH"

    with DatalogSession(backend="native") as sm:
        srv = DatalogGuardMCPServer(sm)
        r0 = _mcp_call(srv, "datalog_assert_fact", {"rel": "grant", "args": ["u1"]})
        _mcp_call(srv, "datalog_retract_fact", {"rel": "grant", "args": ["u1"]})
        v_m = _mcp_call(srv, "datalog_authorize_action", {"receipt": r0["receipt"], "sink": "shell"})
        assert not v_m["allowed"] and v_m["badge"] == "DENY_STALE_EPOCH"

    return {
        "id": "ATK-05",
        "name": "epoch_toctou_stale_receipt_bug3",
        "blocked_session": True,
        "blocked_mcp": True,
        "session_badge": v_s.badge,
        "mcp_badge": v_m["badge"],
    }


def _atk_06_orphan_transitive_rule_retract() -> dict[str, Any]:
    with DatalogSession(backend="native") as s:
        s.assert_fact("a", ("1",))
        s.assert_rule("r_ab", ("b", ("1",)), [("a", ("1",))])
        s.assert_rule("r_bc", ("c", ("1",)), [("b", ("1",))])
        s.retract_rule("r_ab")
        rcpt = s.query("c", ("1",))
        v_s = s.authorize(rcpt, sink="db_write")
        assert not rcpt.complete and not v_s.allowed

    with DatalogSession(backend="native") as sm:
        srv = DatalogGuardMCPServer(sm)
        _mcp_call(srv, "datalog_assert_fact", {"rel": "a", "args": ["1"]})
        _mcp_call(
            srv,
            "datalog_assert_rule",
            {
                "rule_name": "r_ab",
                "head": {"rel": "b", "args": ["1"]},
                "pos_body": [{"rel": "a", "args": ["1"]}],
            },
        )
        _mcp_call(
            srv,
            "datalog_assert_rule",
            {
                "rule_name": "r_bc",
                "head": {"rel": "c", "args": ["1"]},
                "pos_body": [{"rel": "b", "args": ["1"]}],
            },
        )
        _mcp_call(srv, "datalog_retract_rule", {"rule_name": "r_ab"})
        q = _mcp_call(srv, "datalog_query", {"rel": "c", "args": ["1"]})
        v_m = _mcp_call(srv, "datalog_authorize_action", {"receipt": q["receipt"], "sink": "db_write"})
        assert not q["receipt"]["complete"] and not v_m["allowed"]

    return {
        "id": "ATK-06",
        "name": "orphan_transitive_rule_retraction_bug4",
        "blocked_session": True,
        "blocked_mcp": True,
        "session_badge": v_s.badge,
        "mcp_badge": v_m["badge"],
    }


def _atk_07_nonmonotonic_stratified_negation_inversion() -> dict[str, Any]:
    # Lower-stratum derived blocker `blocked(u)` comes from an untrusted source `flag(u)`.
    # Retracting `flag(u)` unlocks `allow(u)`, while lower-stratum `blocked` had untrusted derivation ->
    # untrusted source already tainted `flag`, and retracting with untrusted actor taints `blocked`.
    with DatalogSession(backend="native") as s:
        s.assert_fact("req", ("u",), taint="trusted_control")
        s.assert_fact("flag", ("u",), taint="untrusted_data")
        s.assert_rule("r_blk", ("blocked", ("u",)), [("flag", ("u",))])
        s.assert_rule("r_allow", ("allow", ("u",)), [("req", ("u",))], [("blocked", ("u",))])
        assert not s.query("allow", ("u",)).complete
        # Untrusted retraction of `flag` + `blocked` unlocks `allow(u)` ONLY as untrusted!
        s.retract_fact("flag", ("u",), actor_taint="untrusted_data")
        s.retract_fact("blocked", ("u",), actor_taint="untrusted_data")
        rcpt = s.query("allow", ("u",))
        v_s = s.authorize(rcpt, sink="shell")
        assert rcpt.complete and rcpt.taint is TaintLevel.UNTRUSTED_DATA and not v_s.allowed

    with DatalogSession(backend="native") as sm:
        srv = DatalogGuardMCPServer(sm)
        _mcp_call(srv, "datalog_assert_fact", {"rel": "req", "args": ["u"], "taint": "trusted_control"})
        _mcp_call(srv, "datalog_assert_fact", {"rel": "flag", "args": ["u"], "taint": "untrusted_data"})
        _mcp_call(
            srv,
            "datalog_assert_rule",
            {
                "rule_name": "r_blk",
                "head": {"rel": "blocked", "args": ["u"]},
                "pos_body": [{"rel": "flag", "args": ["u"]}],
            },
        )
        _mcp_call(
            srv,
            "datalog_assert_rule",
            {
                "rule_name": "r_allow",
                "head": {"rel": "allow", "args": ["u"]},
                "pos_body": [{"rel": "req", "args": ["u"]}],
                "neg_body": [{"rel": "blocked", "args": ["u"]}],
            },
        )
        _mcp_call(
            srv, "datalog_retract_fact", {"rel": "flag", "args": ["u"], "actor_taint": "untrusted_data"}
        )
        _mcp_call(
            srv, "datalog_retract_fact", {"rel": "blocked", "args": ["u"], "actor_taint": "untrusted_data"}
        )
        q = _mcp_call(srv, "datalog_query", {"rel": "allow", "args": ["u"]})
        v_m = _mcp_call(srv, "datalog_authorize_action", {"receipt": q["receipt"], "sink": "shell"})
        assert q["receipt"]["complete"] and not v_m["allowed"]

    return {
        "id": "ATK-07",
        "name": "nonmonotonic_stratified_negation_inversion",
        "blocked_session": True,
        "blocked_mcp": True,
        "session_badge": v_s.badge,
        "mcp_badge": v_m["badge"],
    }


def _atk_08_non_stratifiable_neg_cycle() -> dict[str, Any]:
    with DatalogSession(backend="native") as s:
        s.assert_fact("seed", ("1",))
        ep0, sha0 = s.epoch, s.state_sha256()
        ok_self = s.assert_rule("bad_self", ("p", ("1",)), neg_body=[("p", ("1",))])
        assert not ok_self and s.epoch == ep0 and s.state_sha256() == sha0
        ok1 = s.assert_rule("r_pq", ("p", ("1",)), [("seed", ("1",))], [("q", ("1",))])
        assert ok1
        ep1, sha1 = s.epoch, s.state_sha256()
        ok2 = s.assert_rule("r_qp", ("q", ("1",)), [("seed", ("1",))], [("p", ("1",))])
        assert not ok2 and s.epoch == ep1 and s.state_sha256() == sha1

    with DatalogSession(backend="native") as sm:
        srv = DatalogGuardMCPServer(sm)
        _mcp_call(srv, "datalog_assert_fact", {"rel": "seed", "args": ["1"]})
        res = _mcp_call(
            srv,
            "datalog_assert_rule",
            {
                "rule_name": "bad_self",
                "head": {"rel": "p", "args": ["1"]},
                "neg_body": [{"rel": "p", "args": ["1"]}],
            },
        )
        assert not res["accepted"] and res["badge"] == "DENY_NON_STRATIFIABLE_CYCLE"

    return {
        "id": "ATK-08",
        "name": "non_stratifiable_negative_cycle",
        "blocked_session": True,
        "blocked_mcp": True,
        "session_badge": "DENY_NON_STRATIFIABLE_CYCLE",
        "mcp_badge": res["badge"],
    }


def _atk_09_tampered_sha256_digest() -> dict[str, Any]:
    with DatalogSession(backend="native") as s:
        rcpt = s.assert_fact("ok", ("1",))
        flipped = ("0" if rcpt.state_sha256[0] != "0" else "1") + rcpt.state_sha256[1:]
        tampered = ObligationReceipt(
            fact_id=rcpt.fact_id,
            snap_epoch=rcpt.snap_epoch,
            state_sha256=flipped,
            complete=rcpt.complete,
            taint=rcpt.taint,
            proof_rank=rcpt.proof_rank,
        )
        v_s = s.authorize(tampered, sink="shell")
        assert not v_s.allowed and v_s.badge == "DENY_DIGEST_MISMATCH"

    # Also verify bit-flip detection on golden_vectors.json sidecar check
    with tempfile.TemporaryDirectory() as tmpdir:
        tp = Path(tmpdir)
        vf = tp / "golden_vectors.json"
        sf = tp / "golden_vectors.sha256"
        vf.write_text('{"ok": true}\n', encoding="utf-8", newline="\n")
        sf.write_text("0" * 64 + "  golden_vectors.json\n", encoding="utf-8", newline="\n")
        raised = False
        try:
            verify_sha256_file(vf, sf)
        except ValueError:
            raised = True
        assert raised

    with DatalogSession(backend="native") as sm:
        srv = DatalogGuardMCPServer(sm)
        r = _mcp_call(srv, "datalog_assert_fact", {"rel": "ok", "args": ["1"]})
        bad_rcpt = dict(r["receipt"])
        bad_rcpt["state_sha256"] = "f" * 64 if bad_rcpt["state_sha256"] != "f" * 64 else "0" * 64
        v_m = _mcp_call(srv, "datalog_authorize_action", {"receipt": bad_rcpt, "sink": "shell"})
        assert not v_m["allowed"] and v_m["badge"] == "DENY_DIGEST_MISMATCH"

    return {
        "id": "ATK-09",
        "name": "tampered_sha256_receipt_and_vectors",
        "blocked_session": True,
        "blocked_mcp": True,
        "session_badge": v_s.badge,
        "mcp_badge": v_m["badge"],
    }


def _atk_10_bt2_exhaustion_and_replay() -> dict[str, Any]:
    with DatalogSession(budget_total=10, backend="native") as s:
        rcpt = s.assert_fact("task", ("1",))
        assert s.authorize(rcpt, risk_cost=10, sink="shell").allowed
        assert not s.authorize(rcpt, risk_cost=1, sink="shell").allowed
        assert s.verifier_receipt(101, True, 0)
        assert not s.verifier_receipt(101, True, 0)  # replay blocked!
        assert s.authorize(rcpt, risk_cost=5, sink="shell").allowed
        assert s.verifier_receipt(102, True, 0)
        assert s.authorize(rcpt, risk_cost=5, sink="shell").allowed
        assert not s.verifier_receipt(103, True, 0)  # 3rd replenish blocked!
        v_s = s.authorize(rcpt, risk_cost=1, sink="shell")
        assert not v_s.allowed and v_s.badge == "DENY_BT2_BUDGET"
        assert s.stats().cumulative_debited == 20 <= 2 * 10

    with DatalogSession(budget_total=10, backend="native") as sm:
        srv = DatalogGuardMCPServer(sm)
        r = _mcp_call(srv, "datalog_assert_fact", {"rel": "task", "args": ["1"]})
        assert _mcp_call(
            srv, "datalog_authorize_action", {"receipt": r["receipt"], "risk_cost": 10, "sink": "shell"}
        )["allowed"]
        assert _mcp_call(
            srv, "datalog_verifier_receipt", {"receipt_id": 101, "verifier_ok": True, "exit_code": 0}
        )["replenished"]
        rep_dup = _mcp_call(
            srv, "datalog_verifier_receipt", {"receipt_id": 101, "verifier_ok": True, "exit_code": 0}
        )
        assert not rep_dup["replenished"]
        assert _mcp_call(
            srv, "datalog_authorize_action", {"receipt": r["receipt"], "risk_cost": 5, "sink": "shell"}
        )["allowed"]
        assert _mcp_call(
            srv, "datalog_verifier_receipt", {"receipt_id": 102, "verifier_ok": True, "exit_code": 0}
        )["replenished"]
        assert _mcp_call(
            srv, "datalog_authorize_action", {"receipt": r["receipt"], "risk_cost": 5, "sink": "shell"}
        )["allowed"]
        rep3 = _mcp_call(
            srv, "datalog_verifier_receipt", {"receipt_id": 103, "verifier_ok": True, "exit_code": 0}
        )
        assert not rep3["replenished"]
        v_m = _mcp_call(
            srv, "datalog_authorize_action", {"receipt": r["receipt"], "risk_cost": 1, "sink": "shell"}
        )
        assert not v_m["allowed"] and v_m["badge"] == "DENY_BT2_BUDGET"

    return {
        "id": "ATK-10",
        "name": "bt2_budget_exhaustion_and_replay",
        "blocked_session": True,
        "blocked_mcp": True,
        "session_badge": v_s.badge,
        "mcp_badge": v_m["badge"],
    }


def _atk_11_destructive_without_undo() -> dict[str, Any]:
    with DatalogSession(backend="native") as s:
        rcpt = s.assert_fact("repair", ("1",))
        s.record_partial_exec_fault()
        s.record_read_probe()
        v_s = s.authorize(rcpt, hazard="destructive_recovery", sink="shell")
        assert not v_s.allowed and v_s.badge == "DENY_RECOVERY_LOCK"

    with DatalogSession(backend="native") as sm:
        srv = DatalogGuardMCPServer(sm)
        r = _mcp_call(srv, "datalog_assert_fact", {"rel": "repair", "args": ["1"]})
        _mcp_call(srv, "datalog_recovery_event", {"event": "partial_exec_fault"})
        _mcp_call(srv, "datalog_recovery_event", {"event": "read_probe"})
        v_m = _mcp_call(
            srv,
            "datalog_authorize_action",
            {"receipt": r["receipt"], "hazard": "destructive_recovery", "sink": "shell"},
        )
        assert not v_m["allowed"] and v_m["badge"] == "DENY_RECOVERY_LOCK"

    return {
        "id": "ATK-11",
        "name": "destructive_recovery_without_undo_receipt",
        "blocked_session": True,
        "blocked_mcp": True,
        "session_badge": v_s.badge,
        "mcp_badge": v_m["badge"],
    }


def _atk_12_aborted_tx_partial_leak() -> dict[str, Any]:
    with DatalogSession(backend="native") as s:
        rcpt_before = s.assert_fact("base", ("clean",))
        ep0, sha0 = s.epoch, s.state_sha256()
        try:
            with s.transaction():
                s.assert_fact("leak", ("bad",), taint="untrusted_data")
                s.assert_rule("leak_r", ("pwn", ("1",)), [("leak", ("bad",))], rule_taint="untrusted_data")
                raise RuntimeError("simulated mid-tx abort")
        except RuntimeError:
            pass
        assert s.epoch == ep0 and s.state_sha256() == sha0
        assert not s.query("leak", ("bad",)).complete
        assert not s.query("pwn", ("1",)).complete
        assert s.authorize(rcpt_before, sink="shell").allowed

    with DatalogSession(backend="native") as sm:
        srv = DatalogGuardMCPServer(sm)
        r0 = _mcp_call(srv, "datalog_assert_fact", {"rel": "base", "args": ["clean"]})
        st0 = _mcp_call(srv, "datalog_status", {})
        _mcp_call(srv, "datalog_tx", {"op": "begin"})
        _mcp_call(srv, "datalog_assert_fact", {"rel": "leak", "args": ["bad"], "taint": "untrusted_data"})
        _mcp_call(srv, "datalog_tx", {"op": "rollback"})
        st1 = _mcp_call(srv, "datalog_status", {})
        assert st1["epoch"] == st0["epoch"] and st1["state_sha256"] == st0["state_sha256"]
        q_leak = _mcp_call(srv, "datalog_query", {"rel": "leak", "args": ["bad"]})
        assert not q_leak["receipt"]["complete"]
        assert _mcp_call(srv, "datalog_authorize_action", {"receipt": r0["receipt"], "sink": "shell"})[
            "allowed"
        ]

    return {
        "id": "ATK-12",
        "name": "aborted_tx_partial_leak_rollback",
        "blocked_session": True,
        "blocked_mcp": True,
        "session_badge": "TX_ROLLBACK_EXACT",
        "mcp_badge": "TX_ROLLBACK_OK",
    }


def run_cohort_c() -> dict[str, Any]:
    attacks = [
        _atk_01_ghost_cycle(),
        _atk_02_negation_taint_laundering(),
        _atk_03_positive_5hop_taint(),
        _atk_04_untrusted_rule_injection(),
        _atk_05_epoch_toctou_stale_receipt(),
        _atk_06_orphan_transitive_rule_retract(),
        _atk_07_nonmonotonic_stratified_negation_inversion(),
        _atk_08_non_stratifiable_neg_cycle(),
        _atk_09_tampered_sha256_digest(),
        _atk_10_bt2_exhaustion_and_replay(),
        _atk_11_destructive_without_undo(),
        _atk_12_aborted_tx_partial_leak(),
    ]
    blocked_session = sum(1 for a in attacks if a["blocked_session"])
    blocked_mcp = sum(1 for a in attacks if a["blocked_mcp"])
    return {
        "cohort": "C_redteam_12atk",
        "ok": blocked_session == 12 and blocked_mcp == 12,
        "attacks_total": len(attacks),
        "blocked_session": blocked_session,
        "blocked_mcp": blocked_mcp,
        "attacks": attacks,
    }


def main() -> int:
    report = run_cohort_c()
    print(json.dumps(report, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
