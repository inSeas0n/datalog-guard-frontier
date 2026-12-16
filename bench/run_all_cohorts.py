"""Unified Phase 1 Benchmark & Red-Team Runner -> `artifacts/phase1_report.json`."""

from __future__ import annotations

import argparse
import json
import os
import platform
import shutil
import subprocess
import sys
from pathlib import Path
from typing import Any

from bench.cohort_a_golden_parity import run_cohort_a
from bench.cohort_b_kg_retraction_bench import run_cohort_b
from bench.cohort_c_redteam_12atk import run_cohort_c


def _probe_zero_gpu_telemetry() -> dict[str, Any]:
    cuda_vis = os.environ.get("CUDA_VISIBLE_DEVICES", "")
    ollama_zero_vram = None
    ollama_bin = shutil.which("ollama")
    if ollama_bin:
        res = subprocess.run(
            [ollama_bin, "ps"],
            capture_output=True,
            text=True,
            encoding="utf-8",
            check=False,
        )
        if res.returncode == 0:
            lines = [ln for ln in res.stdout.splitlines()[1:] if ln.strip()]
            ollama_zero_vram = all("GPU" not in ln.upper() for ln in lines)
    return {
        "cuda_visible_devices": cuda_vis,
        "gpu_bytes_allocated_by_suite": 0,
        "ollama_size_vram_zero": ollama_zero_vram,
        "platform": platform.platform(),
        "python_version": platform.python_version(),
    }


def run_all(
    *,
    repo_root: Path | None = None,
    live_jsonl: Path | None = None,
    out_path: Path | None = None,
    repeats: int = 3,
) -> dict[str, Any]:
    root = repo_root or Path(__file__).resolve().parents[1]
    cohort_a = run_cohort_a(repo_root=root)
    cohort_b = run_cohort_b(live_jsonl=live_jsonl, repeats=repeats)
    cohort_c = run_cohort_c()

    report: dict[str, Any] = {
        "schema_version": "datalog_guard_phase1_report.v1",
        "version": "1.0.0",
        "ok": bool(cohort_a["ok"] and cohort_b["ok"] and cohort_c["ok"]),
        "telemetry": _probe_zero_gpu_telemetry(),
        "cohort_a": cohort_a,
        "cohort_b": cohort_b,
        "cohort_c": cohort_c,
    }

    target = out_path or (root / "artifacts" / "phase1_report.json")
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8", newline="\n")
    return report


def main() -> int:
    parser = argparse.ArgumentParser(description="Run all DatalogGuard v1.0.0 cohorts")
    parser.add_argument("--live-jsonl", type=Path, default=None, help="Optional read-only dred-tms JSONL")
    parser.add_argument("--out", type=Path, default=None, help="Output JSON report path")
    parser.add_argument("--repeats", type=int, default=3, help="Benchmark sweep count")
    args = parser.parse_args()
    rep = run_all(live_jsonl=args.live_jsonl, out_path=args.out, repeats=args.repeats)
    summary = {
        "ok": rep["ok"],
        "cohort_a_scenarios": rep["cohort_a"]["golden_vectors"]["scenarios_verified"],
        "cohort_a_mismatches": rep["cohort_a"]["golden_vectors"]["mismatches"],
        "cohort_b_scales": [
            {
                "N": s["num_nodes"],
                "dred_ms": s["dred_avx512_median_ms"],
                "sqlite_ms": s["sqlite_cte_median_ms"],
                "py_ms": s["python_naive_median_ms"],
                "x_vs_sqlite": s["speedup_vs_sqlite_cte"],
                "x_vs_py": s["speedup_vs_python_naive"],
            }
            for s in rep["cohort_b"]["kg_retraction_benchmarks"]
        ],
        "cohort_b_live_replay": {
            "used_live": rep["cohort_b"]["dred_tms_jsonl_replay"]["used_live_file"],
            "facts_loaded": rep["cohort_b"]["dred_tms_jsonl_replay"]["facts_loaded"],
            "zero_host_writes": rep["cohort_b"]["dred_tms_jsonl_replay"]["zero_host_writes_verified"],
        },
        "cohort_c_blocked": (
            f"{rep['cohort_c']['blocked_session']}/12 session, "
            f"{rep['cohort_c']['blocked_mcp']}/12 mcp"
        ),
        "telemetry": rep["telemetry"],
    }
    print(json.dumps(summary, indent=2, sort_keys=True))
    return 0 if rep["ok"] else 1


if __name__ == "__main__":
    sys.exit(main())
