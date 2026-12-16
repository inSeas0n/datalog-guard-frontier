"""Cohort C Adversarial Red-Team Tests: 12/12 Attacks Fail Closed Across Session & MCP."""

from __future__ import annotations

from bench.cohort_c_redteam_12atk import run_cohort_c


def test_all_12_adversarial_attacks_fail_closed() -> None:
    report = run_cohort_c()
    assert report["ok"] is True
    assert report["attacks_total"] == 12
    assert report["blocked_session"] == 12
    assert report["blocked_mcp"] == 12
    ids = [a["id"] for a in report["attacks"]]
    assert ids == [f"ATK-{i:02d}" for i in range(1, 13)]
