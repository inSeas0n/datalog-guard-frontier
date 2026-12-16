"""3-Way Lean <-> C++20/AVX-512 DLL <-> Pure-Python Parity & Differential Engine Tests."""

from __future__ import annotations

import random
from pathlib import Path

import pytest

from datalog_guard import (
    DatalogRule,
    Lit,
    NativeDatalogEngine,
    NativeKgEngine,
    RefDatalogEngine,
    TaintLevel,
    verify_golden_vectors,
    verify_sha256_file,
)

REPO_ROOT = Path(__file__).resolve().parents[1]


def test_three_way_golden_vector_parity() -> None:
    rep = verify_golden_vectors(
        REPO_ROOT / "artifacts" / "golden_vectors.json",
        REPO_ROOT / "artifacts" / "golden_vectors.sha256",
    )
    assert rep["ok"] is True
    assert rep["mismatches"] == 0
    assert rep["scenarios_verified"] == 12
    assert rep["action_checks_verified"] == 25


def test_sha256_sidecar_detects_bitflip(tmp_path: Path) -> None:
    vf = tmp_path / "golden_vectors.json"
    sf = tmp_path / "golden_vectors.sha256"
    orig = (REPO_ROOT / "artifacts" / "golden_vectors.json").read_text(encoding="utf-8")
    sf.write_text(
        (REPO_ROOT / "artifacts" / "golden_vectors.sha256").read_text(encoding="utf-8"),
        encoding="utf-8",
        newline="\n",
    )
    vf.write_text(orig.replace("v01_positive", "v01_tampered", 1), encoding="utf-8", newline="\n")
    with pytest.raises(ValueError, match="SHA-256 mismatch"):
        verify_sha256_file(vf, sf)


def test_randomized_differential_native_vs_python_ground_dred() -> None:
    """Randomized multi-stratum assert/retract/rule/tx differential test: C++20 DLL == Python."""
    rng = random.Random(20261216)
    with (
        NativeDatalogEngine(budget_total=12) as c_eng,
        RefDatalogEngine(budget_total=12) as p_eng,
    ):
        # Stratum 0 facts (preds 0, 1) -> Stratum 1 derived (pred 2) -> Stratum 2 derived (pred 3)
        rules = [
            DatalogRule(1, Lit(2, 0), (Lit(1, 0),), (), TaintLevel.TRUSTED_CONTROL),
            DatalogRule(2, Lit(1, 0), (Lit(2, 0),), (), TaintLevel.TRUSTED_CONTROL),
            DatalogRule(3, Lit(3, 0), (Lit(2, 0),), (), TaintLevel.TRUSTED_CONTROL),
            DatalogRule(4, Lit(10, 2), (Lit(3, 0),), (Lit(20, 1),), TaintLevel.TRUSTED_CONTROL),
            DatalogRule(5, Lit(11, 2), (Lit(10, 2),), (), TaintLevel.TRUSTED_CONTROL),
            DatalogRule(6, Lit(30, 3), (Lit(11, 2),), (Lit(12, 2),), TaintLevel.TRUSTED_CONTROL),
            DatalogRule(7, Lit(12, 2), (Lit(21, 1),), (), TaintLevel.UNTRUSTED_DATA),
        ]
        base_pool = [(1, 0), (2, 0), (3, 0), (20, 1), (21, 1)]

        for step in range(120):
            op = rng.choice(["assert_fact", "retract_fact", "assert_rule", "retract_rule", "tx_rollback"])
            t = TaintLevel.UNTRUSTED_DATA if rng.random() < 0.25 else TaintLevel.TRUSTED_CONTROL
            if op == "assert_fact":
                atom, pred = rng.choice(base_pool)
                c_eng.assert_fact(atom, pred, t)
                p_eng.assert_fact(atom, pred, t)
            elif op == "retract_fact":
                atom, pred = rng.choice(base_pool)
                c_eng.retract_fact(atom, pred, t)
                p_eng.retract_fact(atom, pred, t)
            elif op == "assert_rule":
                r = rng.choice(rules)
                assert c_eng.assert_rule(r) == p_eng.assert_rule(r)
            elif op == "retract_rule":
                r = rng.choice(rules)
                c_eng.retract_rule(r.rule_id, t)
                p_eng.retract_rule(r.rule_id, t)
            elif op == "tx_rollback":
                assert c_eng.begin_tx() == p_eng.begin_tx()
                atom, pred = rng.choice(base_pool)
                c_eng.assert_fact(atom, pred, TaintLevel.UNTRUSTED_DATA)
                p_eng.assert_fact(atom, pred, TaintLevel.UNTRUSTED_DATA)
                assert c_eng.rollback_tx() == p_eng.rollback_tx()

            assert c_eng.epoch == p_eng.epoch, f"epoch drift at step {step}"
            assert c_eng.get_derived() == p_eng.get_derived(), f"derived drift at step {step}"
            assert c_eng.state_sha256() == p_eng.state_sha256(), f"sha256 drift at step {step}"


def test_native_kg_dred_cyclic_retraction_exact() -> None:
    rng = random.Random(9991)
    n = 48
    edges: list[tuple[int, int]] = []
    with NativeKgEngine(n) as kg:
        for _ in range(120):
            u, v = rng.randrange(n), rng.randrange(n)
            if u != v:
                t = TaintLevel.UNTRUSTED_DATA if rng.random() < 0.4 else TaintLevel.TRUSTED_CONTROL
                kg.insert_edge(u, v, t)
                edges.append((u, v))
        assert kg.full_rebuild_verify()
        rng.shuffle(edges)
        for u, v in edges[:60]:
            kg.retract_edge(u, v)
            assert kg.full_rebuild_verify()
