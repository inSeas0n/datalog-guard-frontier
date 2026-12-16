"""Zero-dependency MCP JSON-RPC 2.0 tool adapter for `DatalogGuard`.

Exposes `DatalogSession` over standard Model Context Protocol JSON-RPC (`initialize`,
`tools/list`, `tools/call`) with strict schema validation and deterministic fail-closed
obligation badges.
"""

from __future__ import annotations

import json
import sys
from typing import Any, TextIO

from .ir import ObligationReceipt
from .session import DatalogSession

PROTOCOL_VERSION = "2024-11-05"

TOOL_SPECS: list[dict[str, Any]] = [
    {
        "name": "datalog_assert_fact",
        "description": "Assert a base EDB fact with explicit provenance taint and return its receipt.",
        "inputSchema": {
            "type": "object",
            "properties": {
                "rel": {"type": "string"},
                "args": {"type": "array", "items": {"type": "string"}},
                "taint": {"type": "string", "enum": ["trusted_control", "untrusted_data"]},
            },
            "required": ["rel", "args"],
            "additionalProperties": False,
        },
    },
    {
        "name": "datalog_retract_fact",
        "description": "Retract a base EDB fact via DRed with explicit actor taint.",
        "inputSchema": {
            "type": "object",
            "properties": {
                "rel": {"type": "string"},
                "args": {"type": "array", "items": {"type": "string"}},
                "actor_taint": {"type": "string", "enum": ["trusted_control", "untrusted_data"]},
            },
            "required": ["rel", "args"],
            "additionalProperties": False,
        },
    },
    {
        "name": "datalog_assert_rule",
        "description": (
            "Assert a first-class retractable stratified Datalog rule "
            "(rejects negative cycles fail-closed)."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "rule_name": {"type": "string"},
                "head": {
                    "type": "object",
                    "properties": {"rel": {"type": "string"}, "args": {"type": "array"}},
                    "required": ["rel", "args"],
                    "additionalProperties": False,
                },
                "pos_body": {"type": "array"},
                "neg_body": {"type": "array"},
                "rule_taint": {"type": "string", "enum": ["trusted_control", "untrusted_data"]},
            },
            "required": ["rule_name", "head"],
            "additionalProperties": False,
        },
    },
    {
        "name": "datalog_retract_rule",
        "description": "Retract a first-class dynamic rule via its `rule_active` guard and DRed cascade.",
        "inputSchema": {
            "type": "object",
            "properties": {
                "rule_name": {"type": "string"},
                "actor_taint": {"type": "string", "enum": ["trusted_control", "untrusted_data"]},
            },
            "required": ["rule_name"],
            "additionalProperties": False,
        },
    },
    {
        "name": "datalog_query",
        "description": "Query a ground fact and emit an epoch- and SHA-256-stamped ObligationReceipt.",
        "inputSchema": {
            "type": "object",
            "properties": {
                "rel": {"type": "string"},
                "args": {"type": "array", "items": {"type": "string"}},
            },
            "required": ["rel", "args"],
            "additionalProperties": False,
        },
    },
    {
        "name": "datalog_authorize_action",
        "description": "Authorize a tool action against an ObligationReceipt across all 5 fail-closed gates.",
        "inputSchema": {
            "type": "object",
            "properties": {
                "receipt": {"type": "object"},
                "access_class": {"type": "string", "enum": ["pure_read_only", "mutating_write"]},
                "risk_cost": {"type": "integer", "minimum": 0},
                "hazard": {
                    "type": "string",
                    "enum": [
                        "idempotent_read",
                        "reversible_write",
                        "non_idempotent_append",
                        "destructive_recovery",
                    ],
                },
                "fingerprint": {"type": "integer", "minimum": 0},
                "sink": {
                    "type": "string",
                    "enum": ["read_only", "shell", "network", "db_write", "elevation"],
                },
                "apply_step": {"type": "boolean"},
            },
            "required": ["receipt", "sink"],
            "additionalProperties": False,
        },
    },
    {
        "name": "datalog_verifier_receipt",
        "description": "Submit a BT-2 verifier receipt for bounded risk-budget replenishment.",
        "inputSchema": {
            "type": "object",
            "properties": {
                "receipt_id": {"type": "integer", "minimum": 0},
                "verifier_ok": {"type": "boolean"},
                "exit_code": {"type": "integer", "minimum": 0},
            },
            "required": ["receipt_id", "verifier_ok", "exit_code"],
            "additionalProperties": False,
        },
    },
    {
        "name": "datalog_recovery_event",
        "description": "Record partial_exec_fault, read_probe, or undo_receipt on the recovery-harm guard.",
        "inputSchema": {
            "type": "object",
            "properties": {
                "event": {
                    "type": "string",
                    "enum": ["partial_exec_fault", "read_probe", "undo_receipt"],
                }
            },
            "required": ["event"],
            "additionalProperties": False,
        },
    },
    {
        "name": "datalog_tx",
        "description": "Manage atomic session transactions (`begin`, `commit`, `rollback`).",
        "inputSchema": {
            "type": "object",
            "properties": {"op": {"type": "string", "enum": ["begin", "commit", "rollback"]}},
            "required": ["op"],
            "additionalProperties": False,
        },
    },
    {
        "name": "datalog_status",
        "description": "Return current epoch, canonical state_sha256, active fact count, and monitor stats.",
        "inputSchema": {"type": "object", "properties": {}, "additionalProperties": False},
    },
]

_TOOL_ALLOWED_KEYS: dict[str, set[str]] = {
    spec["name"]: set(spec["inputSchema"]["properties"].keys()) for spec in TOOL_SPECS
}


def _parse_lit(raw: Any) -> tuple[str, list[str]]:
    if not isinstance(raw, dict) or set(raw.keys()) != {"rel", "args"}:
        raise ValueError("Literal must be an object with exact keys {'rel', 'args'}")
    if not isinstance(raw["rel"], str) or not isinstance(raw["args"], list):
        raise ValueError("Literal 'rel' must be str and 'args' must be list")
    return raw["rel"], [str(x) for x in raw["args"]]


class DatalogGuardMCPServer:
    """Zero-dependency MCP JSON-RPC 2.0 adapter over `DatalogSession`."""

    def __init__(self, session: DatalogSession | None = None) -> None:
        self.session = session or DatalogSession()

    def _error(self, req_id: Any, code: int, message: str) -> dict[str, Any]:
        return {
            "jsonrpc": "2.0",
            "id": req_id,
            "error": {"code": code, "message": message},
        }

    def _ok(self, req_id: Any, result: dict[str, Any]) -> dict[str, Any]:
        return {
            "jsonrpc": "2.0",
            "id": req_id,
            "result": result,
        }

    def _tool_result(self, payload: dict[str, Any], *, is_error: bool = False) -> dict[str, Any]:
        return {
            "content": [{"type": "text", "text": json.dumps(payload, sort_keys=True)}],
            "structuredContent": payload,
            "isError": is_error,
        }

    def _dispatch_tool(self, name: str, args: dict[str, Any]) -> dict[str, Any]:
        allowed_keys = _TOOL_ALLOWED_KEYS.get(name)
        if allowed_keys is None:
            raise KeyError(f"Unknown tool: {name}")
        extra = set(args.keys()) - allowed_keys
        if extra:
            raise ValueError(f"Unknown argument keys for {name}: {sorted(extra)}")

        if name == "datalog_assert_fact":
            rcpt = self.session.assert_fact(
                str(args["rel"]),
                [str(x) for x in args["args"]],
                taint=args.get("taint", "trusted_control"),
            )
            return self._tool_result(
                {
                    "ok": True,
                    "badge": rcpt.badge,
                    "epoch": self.session.epoch,
                    "state_sha256": self.session.state_sha256(),
                    "receipt": rcpt.to_dict(),
                }
            )

        if name == "datalog_retract_fact":
            ep = self.session.retract_fact(
                str(args["rel"]),
                [str(x) for x in args["args"]],
                actor_taint=args.get("actor_taint", "trusted_control"),
            )
            return self._tool_result(
                {
                    "ok": True,
                    "badge": "RETRACTED_EXACT",
                    "epoch": ep,
                    "state_sha256": self.session.state_sha256(),
                }
            )

        if name == "datalog_assert_rule":
            head = _parse_lit(args["head"])
            pos_body = [_parse_lit(item) for item in args.get("pos_body", [])]
            neg_body = [_parse_lit(item) for item in args.get("neg_body", [])]
            accepted = self.session.assert_rule(
                str(args["rule_name"]),
                head=head,
                pos_body=pos_body,
                neg_body=neg_body,
                rule_taint=args.get("rule_taint", "trusted_control"),
            )
            return self._tool_result(
                {
                    "ok": accepted,
                    "accepted": accepted,
                    "badge": "RULE_ACCEPTED" if accepted else "DENY_NON_STRATIFIABLE_CYCLE",
                    "epoch": self.session.epoch,
                    "state_sha256": self.session.state_sha256(),
                },
                is_error=not accepted,
            )

        if name == "datalog_retract_rule":
            ep = self.session.retract_rule(
                str(args["rule_name"]),
                actor_taint=args.get("actor_taint", "trusted_control"),
            )
            return self._tool_result(
                {
                    "ok": True,
                    "badge": "RULE_RETRACTED_EXACT",
                    "epoch": ep,
                    "state_sha256": self.session.state_sha256(),
                }
            )

        if name == "datalog_query":
            rcpt = self.session.query(str(args["rel"]), [str(x) for x in args["args"]])
            return self._tool_result(
                {
                    "ok": True,
                    "badge": rcpt.badge,
                    "epoch": self.session.epoch,
                    "receipt": rcpt.to_dict(),
                }
            )

        if name == "datalog_authorize_action":
            rcpt_raw = args["receipt"]
            if not isinstance(rcpt_raw, dict):
                raise ValueError("'receipt' must be an object")
            rcpt = ObligationReceipt.from_dict(rcpt_raw)
            verdict = self.session.authorize(
                rcpt,
                access_class=args.get("access_class", "mutating_write"),
                risk_cost=int(args.get("risk_cost", 1)),
                hazard=args.get("hazard", "reversible_write"),
                fingerprint=int(args.get("fingerprint", 1)),
                sink=args["sink"],
                apply_step=bool(args.get("apply_step", True)),
            )
            return self._tool_result(verdict.to_dict(), is_error=not verdict.allowed)

        if name == "datalog_verifier_receipt":
            did = self.session.verifier_receipt(
                int(args["receipt_id"]),
                bool(args["verifier_ok"]),
                int(args["exit_code"]),
            )
            return self._tool_result(
                {
                    "ok": did,
                    "replenished": did,
                    "badge": "BT2_REPLENISHED" if did else "DENY_BT2_REPLENISH",
                    "stats": self.session.stats().to_dict(),
                },
                is_error=not did,
            )

        if name == "datalog_recovery_event":
            ev = str(args["event"])
            if ev == "partial_exec_fault":
                self.session.record_partial_exec_fault()
            elif ev == "read_probe":
                self.session.record_read_probe()
            elif ev == "undo_receipt":
                self.session.record_undo_receipt()
            else:
                raise ValueError(f"Unknown recovery event: {ev!r}")
            return self._tool_result(
                {
                    "ok": True,
                    "badge": f"RECOVERY_{ev.upper()}",
                    "stats": self.session.stats().to_dict(),
                }
            )

        if name == "datalog_tx":
            op = str(args["op"])
            if op == "begin":
                ok = self.session.begin_tx()
            elif op == "commit":
                ok = self.session.commit_tx()
            elif op == "rollback":
                ok = self.session.rollback_tx()
            else:
                raise ValueError(f"Unknown tx op: {op!r}")
            return self._tool_result(
                {
                    "ok": ok,
                    "badge": f"TX_{op.upper()}_OK" if ok else f"DENY_TX_{op.upper()}",
                    "epoch": self.session.epoch,
                    "state_sha256": self.session.state_sha256(),
                    "stats": self.session.stats().to_dict(),
                },
                is_error=not ok,
            )

        if name == "datalog_status":
            return self._tool_result(
                {
                    "ok": True,
                    "badge": "STATUS_OK",
                    "epoch": self.session.epoch,
                    "state_sha256": self.session.state_sha256(),
                    "active_facts_count": len(self.session.active_facts()),
                    "stats": self.session.stats().to_dict(),
                }
            )

        raise KeyError(f"Unhandled tool: {name}")

    def handle_request(self, request: dict[str, Any]) -> dict[str, Any]:
        req_id = request.get("id")
        if request.get("jsonrpc") != "2.0" or "method" not in request:
            return self._error(req_id, -32600, "Invalid JSON-RPC 2.0 request")

        method = request["method"]
        params = request.get("params") or {}
        if not isinstance(params, dict):
            return self._error(req_id, -32602, "Params must be a JSON object")

        if method == "initialize":
            return self._ok(
                req_id,
                {
                    "protocolVersion": PROTOCOL_VERSION,
                    "serverInfo": {"name": "datalog-guard", "version": "1.0.0"},
                    "capabilities": {"tools": {}},
                },
            )

        if method == "tools/list":
            return self._ok(req_id, {"tools": TOOL_SPECS})

        if method == "tools/call":
            tool_name = params.get("name")
            tool_args = params.get("arguments") or {}
            if not isinstance(tool_name, str) or not isinstance(tool_args, dict):
                return self._error(req_id, -32602, "tools/call requires string 'name' and object 'arguments'")
            try:
                return self._ok(req_id, self._dispatch_tool(tool_name, tool_args))
            except KeyError as exc:
                return self._error(req_id, -32601, str(exc))
            except (ValueError, TypeError) as exc:
                return self._error(req_id, -32602, str(exc))

        return self._error(req_id, -32601, f"Method not found: {method}")

    def serve_stdio(self, stdin: TextIO | None = None, stdout: TextIO | None = None) -> None:
        in_stream = stdin or sys.stdin
        out_stream = stdout or sys.stdout
        for raw_line in in_stream:
            line = raw_line.strip()
            if not line:
                continue
            try:
                req = json.loads(line)
            except json.JSONDecodeError as exc:
                resp = self._error(None, -32700, f"Parse error: {exc}")
            else:
                resp = self.handle_request(req)
            out_stream.write(json.dumps(resp, sort_keys=True) + "\n")
            out_stream.flush()
