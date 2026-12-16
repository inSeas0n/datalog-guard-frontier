"""Phase-0 Formal Proof Tests: Pure-Init Lean 4.37.0 Tower, 10 Negative Controls & Z3 Suite."""

from __future__ import annotations

import json
import os
import re
import shutil
import subprocess
from pathlib import Path

import pytest

from proofs.symbolic.verify_datalog_guard_z3 import run_all_z3_proofs

REPO_ROOT = Path(__file__).resolve().parents[1]
LEAN_DIR = REPO_ROOT / "lean"

POSITIVE_MODULES = (
    "DatalogCore.lean",
    "DRedRetraction.lean",
    "ProvenanceTaint.lean",
    "ObligationMonitor.lean",
    "InhabitationAndRefinement.lean",
    "VerifyAxioms.lean",
    "EmitGoldenVectors.lean",
)

FORBIDDEN_TOKENS = (
    "sorry",
    "admit",
    "native_decide",
    "bv_decide",
    "Lean.ofReduceBool",
    "Lean.trustCompiler",
    "implemented_by",
    "unsafe ",
    "axiom ",
    " grind",
    "import Mathlib",
)

ALLOWED_AXIOMS = {"propext", "Quot.sound"}  # Strictly 0 Classical.choice across the tower!


def _strip_lean_comments(src: str) -> str:
    no_block = re.sub(r"/-.*?-/", "", src, flags=re.DOTALL)
    return re.sub(r"--[^\n]*", "", no_block)


def _lean_env() -> dict[str, str]:
    env = dict(os.environ)
    env["CUDA_VISIBLE_DEVICES"] = "-1"
    env["HIPPO_TELEMETRY"] = "0"
    env["CONNECTOME_DISABLE_LEDGER"] = "1"
    env["PYTHONUTF8"] = "1"
    return env


def _resolve_bin(name: str) -> str:
    found = shutil.which(name)
    if found:
        return found
    elan_bin = Path.home() / ".elan" / "bin" / (f"{name}.exe" if os.name == "nt" else name)
    if elan_bin.is_file():
        return str(elan_bin)
    pytest.fail(f"Required Lean binary not found on PATH or ~/.elan/bin: {name}")
    raise AssertionError("unreachable")


def test_lean_lexical_hygiene() -> None:
    for mod in POSITIVE_MODULES:
        src = (LEAN_DIR / mod).read_text(encoding="utf-8")
        stripped = _strip_lean_comments(src)
        for tok in FORBIDDEN_TOKENS:
            assert tok not in stripped, f"Forbidden token {tok!r} in {mod}"


def test_lean_build_axioms_neg_controls_and_golden_emit_sequential() -> None:
    """Runs `lake build`, `VerifyAxioms.lean`, 10/10 neg controls, and `EmitGoldenVectors.lean`
    strictly sequentially so `VerifyAxioms.lean` never reads stale `.olean` files.
    """
    lake = _resolve_bin("lake")
    lean = _resolve_bin("lean")
    env = _lean_env()
    timeout_s = int(os.environ.get("DATALOG_GUARD_LEAN_MAX_SECONDS", "120"))

    # 1. Sequential lake build (enforces warningAsError, warn.sorry, unusedSimpArgs, unusedVariables)
    build = subprocess.run(
        [lake, "build"],
        cwd=str(LEAN_DIR),
        env=env,
        capture_output=True,
        text=True,
        encoding="utf-8",
        timeout=timeout_s,
        check=False,
    )
    assert build.returncode == 0, f"lake build failed:\n{build.stdout}\n{build.stderr}"

    # 2. VerifyAxioms.lean strict kernel audit (0 sorryAx, 0 Classical.choice, 0 custom axioms)
    ax = subprocess.run(
        [
            lake,
            "env",
            lean,
            "-D",
            "warningAsError=true",
            "-D",
            "warn.sorry=true",
            "-D",
            "linter.unusedSimpArgs=true",
            "-D",
            "linter.unusedVariables=true",
            "VerifyAxioms.lean",
        ],
        cwd=str(LEAN_DIR),
        env=env,
        capture_output=True,
        text=True,
        encoding="utf-8",
        timeout=timeout_s,
        check=False,
    )
    assert ax.returncode == 0, f"VerifyAxioms failed:\n{ax.stdout}\n{ax.stderr}"

    normalized = re.sub(r"\n\s+", " ", ax.stdout)
    audited: dict[str, list[str]] = {}
    for line in normalized.splitlines():
        s = line.strip()
        m0 = re.match(r"^'([^']+)' does not depend on any axioms$", s)
        if m0:
            audited[m0.group(1)] = []
            continue
        m1 = re.match(r"^'([^']+)' depends on axioms: \[([^\]]+)\]$", s)
        if m1:
            deps = [d.strip() for d in m1.group(2).split(",") if d.strip()]
            bad = [d for d in deps if d not in ALLOWED_AXIOMS]
            assert not bad, f"Disallowed axiom(s) {bad} on {m1.group(1)}"
            audited[m1.group(1)] = deps

    assert len(audited) == 62, f"Expected 62 audited theorems, got {len(audited)}"

    # 3. All 10/10 negative controls fail strictly on kernel elaboration (rc == 1)
    neg_files = sorted((LEAN_DIR / "neg").glob("neg_*.lean"))
    assert len(neg_files) == 10
    for nf in neg_files:
        rn = subprocess.run(
            [lake, "env", lean, str(nf)],
            cwd=str(LEAN_DIR),
            env=env,
            capture_output=True,
            text=True,
            encoding="utf-8",
            timeout=timeout_s,
            check=False,
        )
        combined = rn.stdout + "\n" + rn.stderr
        assert rn.returncode == 1, f"Negative control {nf.name} exited rc={rn.returncode} (expected 1)"
        assert "unknown module prefix" not in combined
        assert "object file" not in combined
        assert "unexpected token" not in combined
        assert "failed to reduce" not in combined, (
            f"Negative control {nf.name} failed vacuously on stuck reduction:\n{combined}"
        )
        assert "proved that the proposition" in combined, (
            f"Negative control {nf.name} did not produce a genuine kernel refutation:\n{combined}"
        )

    # 4. EmitGoldenVectors.lean reproduces tracked artifacts/golden_vectors.json bit-for-bit (LF bytes)
    emit = subprocess.run(
        [lake, "env", lean, "--run", "EmitGoldenVectors.lean"],
        cwd=str(LEAN_DIR),
        env=env,
        capture_output=True,
        text=True,
        encoding="utf-8",
        timeout=timeout_s,
        check=False,
    )
    assert emit.returncode == 0, f"EmitGoldenVectors failed:\n{emit.stdout}\n{emit.stderr}"
    emitted_lf = emit.stdout.replace("\r\n", "\n")
    tracked_bytes = (REPO_ROOT / "artifacts" / "golden_vectors.json").read_bytes()
    assert emitted_lf.encode("utf-8") == tracked_bytes, (
        "EmitGoldenVectors.lean raw LF output does not match artifacts/golden_vectors.json bit-for-bit"
    )
    assert json.loads(emitted_lf) == json.loads(tracked_bytes.decode("utf-8"))


def test_z3_symbolic_proof_suite() -> None:
    report = run_all_z3_proofs()
    assert report["ok"] is True
    assert report["total_checks"] == 18
    assert report["bug_witnesses"] == 4
    for name, entry in report["results"].items():
        assert entry["passed"] is True, f"Z3 check {name} failed"
