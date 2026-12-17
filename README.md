<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/hero-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/hero-light.svg">
    <img alt="datalog-guard-frontier — Verified Results Overview" src="assets/hero-light.svg" width="100%">
  </picture>
</p>

<!-- fleet:constellation:start -->
> **[@inSeas0n Research Constellation](https://github.com/inSeas0n)** · [Pillar III · Formal & Tools](https://jordanendres.com/systems#math-abstract) · `E-Graphs, Data, Prob & Tools` · Related: [`dred-egglog`](https://github.com/inSeas0n/dred-egglog) · [`sqlcert-frontier`](https://github.com/inSeas0n/sqlcert-frontier) · [`eqabscert-frontier`](https://github.com/inSeas0n/eqabscert-frontier) · [`Engram`](https://github.com/inSeas0n/Engram) · [Agent Index](llms.txt) · [Full Catalog](https://github.com/inSeas0n/inSeas0n/blob/main/docs/CATALOG.md)
<!-- fleet:constellation:end -->

> **Preprint (7 pp, CC-BY-4.0):** [Monograph & BibTeX](https://jordanendres.com/papers/datalog-guard-frontier) · [Preprint PDF](https://jordanendres.com/papers/datalog-guard-frontier.pdf) · TeX in [`paper/`](paper/main.tex)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25314309.svg)](https://doi.org/10.5281/zenodo.25314309)

# DatalogGuard (`v1.0.0`)

**Proof-Carrying Decremental Datalog & Capability Reference Monitor for Reliable Agentic Data Systems**

`DatalogGuard` unifies well-founded stratified decremental Datalog maintenance (**DRed**), first-class retractable rule guards (`rule_active`), a **negation-aware absorbing-taint provenance semiring**, epoch- and SHA-256-stamped **obligation receipts**, and a composed **BT-2 risk-budget + recovery-harm reference monitor** into a zero-GPU, zero-dependency engine with 3-way executable semantic refinement across **Pure-`Init` Lean `4.37.0`**, **C++20/AVX-512**, and **Python**.

## Core Architecture & Formal Guarantees

| Layer | Implementation | Verified Artifact / Result |
| :--- | :--- | :--- |
| **Formal Proofs (Tier-0)** | `lean/` (`5` modules, Pure-`Init` Lean `4.37.0`, `0` Mathlib) | **`62 / 62`** theorems audited (`44` zero-axiom, **`0` `Classical.choice`**, `0` `sorryAx` / `native_decide` / `bv_decide` / `grind`) + **`10 / 10`** failing `lean/neg/*.lean` elaboration controls (`rc = 1`) |
| **Symbolic SMT Laws** | `proofs/symbolic/verify_datalog_guard_z3.py` (`Z3 5.5.0`) | **`18 / 18`** checks (`SAT` anti-vacuity + `UNSAT` validity for `DG1`–`DG5`, multi-stratum negation, BT-2 ceiling `<= 2 * B`, recovery lock + **`4` concrete `SAT` bug witnesses** `BUG1`–`BUG4`) |
| **3-Way Semantic Parity** | `EmitGoldenVectors.lean` ↔ `datalog_guard_core.dll` ↔ `ref_engine.py` | **`12 / 12`** golden scenarios (`25 / 25` action checks, NIST FIPS 180-4 SHA-256, **`0` mismatches**) + **`100 / 100`** cyclic KG DRed differential fuzz retractions (`0` drift) |
| **Native Engine** | `csrc/datalog_guard_core.{h,cpp}` (`C++20 / AVX-512F`, zero deps) | **`409.18×` / `441.05×`** faster than SQLite recursive CTE (`48.85×` / `35.52×` faster than naive Python) on `N = 256 / 512` dynamic multi-hop KG retractions |
| **Dual-Surface Shim** | `DatalogSession` REPL (`from_sqlite`, `to_dred_tms_jsonl`) + `DatalogGuardMCPServer` | **`12 / 12`** adversarial red-team attacks (`ATK-01..ATK-12`) blocked fail-closed across both Python REPL and MCP JSON-RPC 2.0 surfaces |

## Mathematical Core

1. **Well-Founded Stratified DRed (`DatalogCore.lean`, `DRedRetraction.lean`):** Every surviving derived fact carries a well-founded derivation rank (`RankSupported`), eliminating 2-cycle and 3-cycle ghost support mirages (`BUG1`) while proving Phase-1 Over-Delete + Phase-2/3 Re-Derive equals the exact from-scratch least fixpoint per stratum.
2. **First-Class Retractable Rules (`retract_rule_eq_retract_guard`):** Dynamic rules are guarded by a first-class base flag `rule_active`, cascading exact DRed invalidation through transitive views (`BUG4`). Non-stratifiable negative cycles (`p :- ¬p`, `p :- ¬q, q :- ¬p`) reject fail-closed via constructive Bellman-Ford stratification (`no_self_neg_cycle`, `no_mutual_neg_cycle`).
3. **Negation-Aware Absorbing-Taint Provenance Semiring (`ProvenanceTaint.lean`):** Every rule firing joins rule-origin taint, positive premise taints, and lower-stratum negated-predicate mutation/derivation taint (`no_negation_taint_laundering`, closing `BUG2`). Multiple independent valid derivations combine via `meetTaint` so an independent purely-trusted proof remains trusted.
4. **Epoch-Stamped Obligation Receipts & Composed Monitor (`ObligationMonitor.lean`):** Every query emits an immutable `ObligationReceipt` bound to `(snap_epoch, state_sha256, complete, taint, proof_rank)`. Privileged sinks (`shell`, `network`, `db_write`, `elevation`) fail closed on stale epochs (`BUG3`), tampered digests, untrusted provenance, exhausted BT-2 budgets (`cumulativeDebited <= 2 * budgetTotal`, max `2` unique verifier replenishments), or destructive recovery after `partialExecFault` without both a read probe and an undo receipt. Atomic transactions (`begin_tx` / `commit_tx` / `rollback_tx`) preserve all invariants.

## Benchmarks (`0 B` GPU, Ryzen 7 9800X3D)

Measured via `uv run python -m bench.run_all_cohorts --repeats 5` (median of `5` sweeps, `40` dynamic edge retractions + reachability queries per sweep, exact reachability-pair parity across all engines; see `artifacts/phase1_report.json`):

| Scale (`N`, Edges) | DatalogGuard C++20/AVX-512 DRed | SQLite3 Recursive CTE | Naive Python BFS | Speedup vs. SQLite CTE | Speedup vs. Python |
| :--- | :---: | :---: | :---: | :---: | :---: |
| `N = 256` (`438` edges) | **`2.35 ms`** (`58.7 µs/retract`) | `961.38 ms` | `114.76 ms` | **`409.18×`** | **`48.85×`** |
| `N = 512` (`878` edges) | **`11.69 ms`** (`292.1 µs/retract`) | `5,153.77 ms` | `415.06 ms` | **`441.05×`** | **`35.52×`** |

Live read-only replay of `251` `dred-tms` JSONL facts verified `100%` Native ↔ Python SHA-256 parity (`5.80 ms` native load), exact `technique_transfer` DRed retraction verification, and `0` host file writes.

## Quickstart

```bash
# 1. Install Python dependencies (CPU-only, zero GPU dependencies)
uv sync

# 2. Build Pure-Init Lean 4.37.0 proof tower & audit axioms sequentially
lake -d lean build
lake -d lean env lean -D warningAsError=true -D warn.sorry=true -D linter.unusedSimpArgs=true -D linter.unusedVariables=true lean/VerifyAxioms.lean

# 3. Run Z3 symbolic proofs
uv run python proofs/symbolic/verify_datalog_guard_z3.py

# 4. Compile zero-dep C++20/AVX-512 native library (Windows VS 2022 BuildTools)
cmd /c '"C:\Program Files (x86)\Microsoft Visual Studio\2022\BuildTools\VC\Auxiliary\Build\vcvars64.bat" >nul && cl /nologo /O2 /arch:AVX512 /fp:precise /std:c++20 /LD /W3 /Fo:artifacts\build\datalog_guard_core.obj csrc\datalog_guard_core.cpp /Fe:artifacts\build\datalog_guard_core.dll'

# 5. Run all 3 cohorts and full test/lint/typecheck suite
uv run python -m bench.run_all_cohorts
uv run pytest -v
uv run ruff check .
uv run ty check .
```

## License, Attribution & Provenance

- **Author:** Jordan D. Endres (Independent Researcher · ORCID [`0009-0007-1081-324X`](https://orcid.org/0009-0007-1081-324X) · [`jordanendres.com`](https://jordanendres.com) · [`@inSeas0n`](https://github.com/inSeas0n))
- **Hybrid License:** Source code (`csrc/`, `src/`, `bench/`, `tests/`, `proofs/`) is licensed under **MIT** (`LICENSE`). Formal proofs (`lean/`) and golden test vectors (`artifacts/golden_vectors.json`, `artifacts/golden_vectors.sha256`) are dedicated to the public domain under **CC0-1.0** (`LICENSE-DATA-CC0`).
- **AI Assistance:** Developed with assistance from Gemini 4 Neon xHigh; every theorem, SMT check, C++20/AVX-512 build, 3-way golden parity check, benchmark, and red-team test was mechanically verified by Lean `4.37.0`, Z3 `5.5.0`, MSVC, and `pytest`.

> **Affiliation Disclaimer:** This work is independent research by Jordan D. Endres and is not affiliated with, endorsed by, sponsored by, or officially connected to Google LLC, Google DeepMind, or Alphabet Inc. Any references to Gemini or Google products denote third-party tools used or evaluated; all trademarks belong to their respective owners.
