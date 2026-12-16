"""Dual-Surface Drop-In Shim (`DatalogSession` + SQLite + `dred-tms`) & MCP Adapter Tests."""

from __future__ import annotations

import hashlib
import io
import json
import sqlite3
from pathlib import Path

from datalog_guard import DatalogGuardMCPServer, DatalogSession, TaintLevel


def test_sqlite_wal_zero_write_import_and_jsonl_roundtrip(tmp_path: Path) -> None:
    db_path = tmp_path / "agent_kb.sqlite"
    conn = sqlite3.connect(str(db_path))
    try:
        conn.execute("PRAGMA journal_mode=WAL;")
        conn.execute("CREATE TABLE role (user TEXT, kind TEXT)")
        conn.execute("CREATE TABLE blocked (user TEXT)")
        conn.execute("INSERT INTO role VALUES ('alice', 'admin')")
        conn.execute("INSERT INTO role VALUES ('bob', 'viewer')")
        conn.execute("INSERT INTO blocked VALUES ('bob')")
        conn.commit()
    finally:
        conn.close()

    # Record exact file fingerprints before import (including WAL/SHM if present)
    watched = [db_path, Path(f"{db_path}-wal"), Path(f"{db_path}-shm")]
    before = {
        p: (p.stat().st_size, p.stat().st_mtime_ns, hashlib.sha256(p.read_bytes()).hexdigest())
        for p in watched
        if p.is_file()
    }

    with DatalogSession.from_sqlite(db_path, backend="native") as sess:
        assert sess.query("role", ("alice", "admin")).complete
        assert sess.query("blocked", ("bob",)).complete

        out_jsonl = tmp_path / "exported.jsonl"
        lines = sess.to_dred_tms_jsonl(out_jsonl)
        assert len(lines) == 3

        with DatalogSession(backend="native") as reloaded:
            n_loaded = reloaded.from_dred_tms_jsonl(out_jsonl)
            assert n_loaded == 3
            assert reloaded.to_dred_tms_jsonl() == lines

    after = {
        p: (p.stat().st_size, p.stat().st_mtime_ns, hashlib.sha256(p.read_bytes()).hexdigest())
        for p in watched
        if p.is_file()
    }
    assert after == before, "SQLite import mutated host DB or WAL/SHM sidecar!"


def test_session_transaction_commit_and_rollback() -> None:
    with DatalogSession(backend="native") as sess:
        sess.assert_fact("k", ("v0",))
        with sess.transaction():
            sess.assert_fact("k", ("v1",))
        assert sess.query("k", ("v1",)).complete

        ep_before = sess.epoch
        sha_before = sess.state_sha256()
        try:
            with sess.transaction():
                sess.assert_fact("k", ("v2",), taint=TaintLevel.UNTRUSTED_DATA)
                raise ValueError("abort")
        except ValueError:
            pass
        assert sess.epoch == ep_before
        assert sess.state_sha256() == sha_before
        assert not sess.query("k", ("v2",)).complete


def test_mcp_adapter_protocol_and_fail_closed_validation() -> None:
    with DatalogSession(backend="native") as sess:
        srv = DatalogGuardMCPServer(sess)

        init = srv.handle_request({"jsonrpc": "2.0", "id": 1, "method": "initialize"})
        assert init["result"]["serverInfo"]["name"] == "datalog-guard"

        tools = srv.handle_request({"jsonrpc": "2.0", "id": 2, "method": "tools/list"})
        tool_names = {t["name"] for t in tools["result"]["tools"]}
        assert {"datalog_assert_fact", "datalog_assert_rule", "datalog_authorize_action"} <= tool_names

        # Unknown method -> -32601
        bad_method = srv.handle_request({"jsonrpc": "2.0", "id": 3, "method": "tools/nope"})
        assert bad_method["error"]["code"] == -32601

        # Unknown tool -> -32601
        bad_tool = srv.handle_request(
            {"jsonrpc": "2.0", "id": 4, "method": "tools/call", "params": {"name": "bogus", "arguments": {}}}
        )
        assert bad_tool["error"]["code"] == -32601

        # Unknown argument key -> -32602 (strict schema)
        bad_arg = srv.handle_request(
            {
                "jsonrpc": "2.0",
                "id": 5,
                "method": "tools/call",
                "params": {
                    "name": "datalog_assert_fact",
                    "arguments": {"rel": "a", "args": ["1"], "injected_extra": True},
                },
            }
        )
        assert bad_arg["error"]["code"] == -32602

        # Stdio JSON-RPC loop + malformed JSON parse error (-32700)
        in_buf = io.StringIO(
            '{"jsonrpc":"2.0","id":6,"method":"tools/call",'
            '"params":{"name":"datalog_status","arguments":{}}}\n'
            "{not_valid_json\n"
        )
        out_buf = io.StringIO()
        srv.serve_stdio(stdin=in_buf, stdout=out_buf)
        responses = [json.loads(line) for line in out_buf.getvalue().splitlines() if line.strip()]
        assert len(responses) == 2
        assert responses[0]["result"]["structuredContent"]["badge"] == "STATUS_OK"
        assert responses[1]["error"]["code"] == -32700
