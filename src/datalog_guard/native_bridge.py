"""ctypes C-ABI bridge and MSVC VS 2022 BuildTools builder for `datalog_guard_core.dll`."""

from __future__ import annotations

import ctypes
import os
import platform
import shutil
import subprocess
from pathlib import Path

from .ir import (
    DatalogRule,
    DerivedAtom,
    MonitorStats,
    ObligationReceipt,
    RecoveryHazard,
    SinkKind,
    TaintLevel,
    ToolAccessClass,
)


class _CDerivedAtom(ctypes.Structure):
    _fields_ = [
        ("atom", ctypes.c_uint64),
        ("pred", ctypes.c_uint64),
        ("rank", ctypes.c_uint64),
        ("taint", ctypes.c_uint8),
        ("_pad", ctypes.c_uint8 * 7),
    ]


class _CReceipt(ctypes.Structure):
    _fields_ = [
        ("fact_id", ctypes.c_uint64),
        ("snap_epoch", ctypes.c_uint64),
        ("proof_rank", ctypes.c_uint64),
        ("complete", ctypes.c_uint8),
        ("taint", ctypes.c_uint8),
        ("state_sha256", ctypes.c_char * 65),
        ("_pad", ctypes.c_uint8 * 5),
    ]


class _CMonitorStats(ctypes.Structure):
    _fields_ = [
        ("epoch", ctypes.c_uint64),
        ("budget_total", ctypes.c_uint64),
        ("budget_spent", ctypes.c_uint64),
        ("cumulative_debited", ctypes.c_uint64),
        ("replenishments_used", ctypes.c_uint64),
        ("escrow_child", ctypes.c_uint8),
        ("partial_exec_pending", ctypes.c_uint8),
        ("read_probe_observed", ctypes.c_uint8),
        ("undo_receipt_observed", ctypes.c_uint8),
        ("in_tx", ctypes.c_uint8),
        ("_pad", ctypes.c_uint8 * 3),
    ]


def _default_repo_root() -> Path:
    return Path(__file__).resolve().parents[2]


def default_dll_path(repo_root: Path | None = None) -> Path:
    env_override = os.environ.get("DATALOG_GUARD_DLL")
    if env_override:
        return Path(env_override)
    root = repo_root or _default_repo_root()
    ext = ".dll" if platform.system() == "Windows" else ".so"
    return root / "artifacts" / "build" / f"datalog_guard_core{ext}"


def build_native_dll(repo_root: Path | None = None) -> Path:
    """Compile `csrc/datalog_guard_core.cpp` into `artifacts/build/datalog_guard_core.{dll,so}`."""
    root = repo_root or _default_repo_root()
    out_dir = root / "artifacts" / "build"
    out_dir.mkdir(parents=True, exist_ok=True)
    src = root / "csrc" / "datalog_guard_core.cpp"
    if not src.is_file():
        raise FileNotFoundError(f"Native source missing: {src}")

    if platform.system() == "Windows":
        dll_path = out_dir / "datalog_guard_core.dll"
        obj_path = out_dir / "datalog_guard_core.obj"
        vcvars_candidates = [
            Path(
                r"C:\Program Files (x86)\Microsoft Visual Studio\2022"
                r"\BuildTools\VC\Auxiliary\Build\vcvars64.bat"
            ),
            Path(
                r"C:\Program Files\Microsoft Visual Studio\2022"
                r"\Community\VC\Auxiliary\Build\vcvars64.bat"
            ),
            Path(
                r"C:\Program Files\Microsoft Visual Studio\2022"
                r"\Enterprise\VC\Auxiliary\Build\vcvars64.bat"
            ),
        ]
        vcvars = next((p for p in vcvars_candidates if p.is_file()), None)
        if vcvars is None:
            raise RuntimeError("VS 2022 vcvars64.bat not found")
        bat_path = out_dir / "_build_datalog_guard.bat"
        bat_path.write_text(
            "@echo off\n"
            f'call "{vcvars}" >nul\n'
            f'cl /nologo /O2 /arch:AVX512 /fp:precise /std:c++20 /LD /W3 '
            f'/Fo:"{obj_path}" "{src}" /Fe:"{dll_path}"\n',
            encoding="utf-8",
        )
        try:
            res = subprocess.run(
                ["cmd", "/c", str(bat_path)],
                cwd=str(root),
                capture_output=True,
                text=True,
                encoding="utf-8",
                check=False,
            )
        finally:
            bat_path.unlink(missing_ok=True)
        if res.returncode != 0:
            raise RuntimeError(f"MSVC build failed (rc={res.returncode}):\n{res.stdout}\n{res.stderr}")
        return dll_path

    so_path = out_dir / "datalog_guard_core.so"
    compiler = shutil.which("g++") or shutil.which("clang++")
    if compiler is None:
        raise RuntimeError("No C++20 compiler found (g++/clang++)")
    res = subprocess.run(
        [
            compiler,
            "-O3",
            "-std=c++20",
            "-shared",
            "-fPIC",
            "-Wall",
            "-Wextra",
            str(src),
            "-o",
            str(so_path),
        ],
        cwd=str(root),
        capture_output=True,
        text=True,
        encoding="utf-8",
        check=False,
    )
    if res.returncode != 0:
        raise RuntimeError(f"C++ build failed (rc={res.returncode}):\n{res.stdout}\n{res.stderr}")
    return so_path


_LOADED_LIBS: dict[Path, ctypes.CDLL] = {}


def load_native_library(dll_path: Path | None = None, *, auto_build: bool = False) -> ctypes.CDLL:
    """Load and bind C-ABI prototypes for `datalog_guard_core`."""
    target = (dll_path or default_dll_path()).resolve()
    if not target.is_file():
        if auto_build:
            target = build_native_dll().resolve()
        else:
            raise FileNotFoundError(f"Native DLL not found at {target}; compile it first.")
    if target in _LOADED_LIBS:
        return _LOADED_LIBS[target]

    lib = ctypes.CDLL(str(target))
    u64_p = ctypes.POINTER(ctypes.c_uint64)
    u32_p = ctypes.POINTER(ctypes.c_uint32)
    u8_p = ctypes.POINTER(ctypes.c_uint8)

    lib.dg_abi_version.argtypes = []
    lib.dg_abi_version.restype = ctypes.c_uint32

    lib.dg_has_avx512.argtypes = []
    lib.dg_has_avx512.restype = ctypes.c_int32

    lib.dg_sha256_hex.argtypes = [ctypes.c_char_p, ctypes.c_size_t, ctypes.c_char_p]
    lib.dg_sha256_hex.restype = None

    lib.dg_session_create.argtypes = [ctypes.c_uint64, ctypes.c_int32]
    lib.dg_session_create.restype = ctypes.c_void_p

    lib.dg_session_destroy.argtypes = [ctypes.c_void_p]
    lib.dg_session_destroy.restype = None

    lib.dg_session_assert_fact.argtypes = [
        ctypes.c_void_p,
        ctypes.c_uint64,
        ctypes.c_uint64,
        ctypes.c_uint8,
    ]
    lib.dg_session_assert_fact.restype = ctypes.c_int32

    lib.dg_session_retract_fact.argtypes = [
        ctypes.c_void_p,
        ctypes.c_uint64,
        ctypes.c_uint64,
        ctypes.c_uint8,
    ]
    lib.dg_session_retract_fact.restype = ctypes.c_int32

    lib.dg_session_assert_rule.argtypes = [
        ctypes.c_void_p,
        ctypes.c_uint64,
        ctypes.c_uint64,
        ctypes.c_uint64,
        u64_p,
        u64_p,
        ctypes.c_size_t,
        u64_p,
        u64_p,
        ctypes.c_size_t,
        ctypes.c_uint8,
    ]
    lib.dg_session_assert_rule.restype = ctypes.c_int32

    lib.dg_session_retract_rule.argtypes = [ctypes.c_void_p, ctypes.c_uint64, ctypes.c_uint8]
    lib.dg_session_retract_rule.restype = ctypes.c_int32

    lib.dg_session_epoch.argtypes = [ctypes.c_void_p]
    lib.dg_session_epoch.restype = ctypes.c_uint64

    lib.dg_session_state_sha256.argtypes = [ctypes.c_void_p, ctypes.c_char_p]
    lib.dg_session_state_sha256.restype = None

    lib.dg_session_derived_count.argtypes = [ctypes.c_void_p]
    lib.dg_session_derived_count.restype = ctypes.c_size_t

    lib.dg_session_get_derived.argtypes = [
        ctypes.c_void_p,
        ctypes.POINTER(_CDerivedAtom),
        ctypes.c_size_t,
    ]
    lib.dg_session_get_derived.restype = ctypes.c_size_t

    lib.dg_session_issue_receipt.argtypes = [
        ctypes.c_void_p,
        ctypes.c_uint64,
        ctypes.POINTER(_CReceipt),
    ]
    lib.dg_session_issue_receipt.restype = ctypes.c_int32

    lib.dg_session_authorize_action.argtypes = [
        ctypes.c_void_p,
        ctypes.POINTER(_CReceipt),
        ctypes.c_uint8,
        ctypes.c_uint64,
        ctypes.c_uint8,
        ctypes.c_uint64,
        ctypes.c_uint8,
        ctypes.c_int32,
    ]
    lib.dg_session_authorize_action.restype = ctypes.c_int32

    lib.dg_session_verifier_receipt.argtypes = [
        ctypes.c_void_p,
        ctypes.c_uint64,
        ctypes.c_int32,
        ctypes.c_uint64,
    ]
    lib.dg_session_verifier_receipt.restype = ctypes.c_int32

    lib.dg_session_record_partial_exec_fault.argtypes = [ctypes.c_void_p]
    lib.dg_session_record_partial_exec_fault.restype = None

    lib.dg_session_record_read_probe.argtypes = [ctypes.c_void_p]
    lib.dg_session_record_read_probe.restype = None

    lib.dg_session_record_undo_receipt.argtypes = [ctypes.c_void_p]
    lib.dg_session_record_undo_receipt.restype = None

    lib.dg_session_begin_tx.argtypes = [ctypes.c_void_p]
    lib.dg_session_begin_tx.restype = ctypes.c_int32

    lib.dg_session_commit_tx.argtypes = [ctypes.c_void_p]
    lib.dg_session_commit_tx.restype = ctypes.c_int32

    lib.dg_session_rollback_tx.argtypes = [ctypes.c_void_p]
    lib.dg_session_rollback_tx.restype = ctypes.c_int32

    lib.dg_session_get_monitor_stats.argtypes = [
        ctypes.c_void_p,
        ctypes.POINTER(_CMonitorStats),
    ]
    lib.dg_session_get_monitor_stats.restype = None

    # AVX-512 Relational Multi-Hop KG DRed Engine
    lib.dg_kg_create.argtypes = [ctypes.c_uint32]
    lib.dg_kg_create.restype = ctypes.c_void_p

    lib.dg_kg_destroy.argtypes = [ctypes.c_void_p]
    lib.dg_kg_destroy.restype = None

    lib.dg_kg_insert_edge.argtypes = [
        ctypes.c_void_p,
        ctypes.c_uint32,
        ctypes.c_uint32,
        ctypes.c_uint8,
    ]
    lib.dg_kg_insert_edge.restype = ctypes.c_int32

    lib.dg_kg_retract_edge.argtypes = [ctypes.c_void_p, ctypes.c_uint32, ctypes.c_uint32]
    lib.dg_kg_retract_edge.restype = ctypes.c_int32

    lib.dg_kg_query_reach.argtypes = [
        ctypes.c_void_p,
        ctypes.c_uint32,
        ctypes.c_uint32,
        u32_p,
        u8_p,
    ]
    lib.dg_kg_query_reach.restype = ctypes.c_int32

    lib.dg_kg_total_reach_pairs.argtypes = [ctypes.c_void_p]
    lib.dg_kg_total_reach_pairs.restype = ctypes.c_uint64

    lib.dg_kg_epoch.argtypes = [ctypes.c_void_p]
    lib.dg_kg_epoch.restype = ctypes.c_uint64

    lib.dg_kg_full_rebuild_verify.argtypes = [ctypes.c_void_p]
    lib.dg_kg_full_rebuild_verify.restype = ctypes.c_int32

    if lib.dg_abi_version() != 1:
        raise RuntimeError(f"Unsupported native ABI version: {lib.dg_abi_version()}")

    _LOADED_LIBS[target] = lib
    return lib


def native_sha256_hex(data: bytes, dll_path: Path | None = None) -> str:
    lib = load_native_library(dll_path)
    out = ctypes.create_string_buffer(65)
    lib.dg_sha256_hex(data, len(data), out)
    return out.value.decode("ascii")


def native_has_avx512(dll_path: Path | None = None) -> bool:
    return bool(load_native_library(dll_path).dg_has_avx512())


class NativeDatalogEngine:
    """Native C++20/AVX-512 stratified DRed + negation-taint + monitor engine."""

    def __init__(
        self,
        budget_total: int = 10,
        escrow_child: bool = False,
        dll_path: Path | None = None,
    ) -> None:
        self._lib = load_native_library(dll_path)
        handle = self._lib.dg_session_create(int(budget_total), 1 if escrow_child else 0)
        if not handle:
            raise MemoryError("dg_session_create returned NULL")
        self._handle: int | None = int(handle)

    def close(self) -> None:
        if self._handle is not None:
            self._lib.dg_session_destroy(ctypes.c_void_p(self._handle))
            self._handle = None

    def __del__(self) -> None:
        self.close()

    def __enter__(self) -> NativeDatalogEngine:
        return self

    def __exit__(self, *_: object) -> None:
        self.close()

    def _ptr(self) -> ctypes.c_void_p:
        if self._handle is None:
            raise RuntimeError("NativeDatalogEngine session is closed")
        return ctypes.c_void_p(self._handle)

    @property
    def epoch(self) -> int:
        return int(self._lib.dg_session_epoch(self._ptr()))

    def state_sha256(self) -> str:
        buf = ctypes.create_string_buffer(65)
        self._lib.dg_session_state_sha256(self._ptr(), buf)
        return buf.value.decode("ascii")

    def assert_fact(self, atom: int, pred: int, taint: TaintLevel = TaintLevel.TRUSTED_CONTROL) -> None:
        rc = self._lib.dg_session_assert_fact(self._ptr(), int(atom), int(pred), int(taint))
        if rc != 1:
            raise RuntimeError("dg_session_assert_fact failed")

    def retract_fact(
        self, atom: int, pred: int, actor_taint: TaintLevel = TaintLevel.TRUSTED_CONTROL
    ) -> None:
        rc = self._lib.dg_session_retract_fact(self._ptr(), int(atom), int(pred), int(actor_taint))
        if rc != 1:
            raise RuntimeError("dg_session_retract_fact failed")

    def assert_rule(self, rule: DatalogRule) -> bool:
        n_pos = len(rule.pos_body)
        n_neg = len(rule.neg_body)
        pos_a = (ctypes.c_uint64 * n_pos)(*(lit.atom for lit in rule.pos_body)) if n_pos else None
        pos_p = (ctypes.c_uint64 * n_pos)(*(lit.pred for lit in rule.pos_body)) if n_pos else None
        neg_a = (ctypes.c_uint64 * n_neg)(*(lit.atom for lit in rule.neg_body)) if n_neg else None
        neg_p = (ctypes.c_uint64 * n_neg)(*(lit.pred for lit in rule.neg_body)) if n_neg else None
        rc = self._lib.dg_session_assert_rule(
            self._ptr(),
            int(rule.rule_id),
            int(rule.head.atom),
            int(rule.head.pred),
            pos_a,
            pos_p,
            n_pos,
            neg_a,
            neg_p,
            n_neg,
            int(rule.rule_taint),
        )
        return bool(rc)

    def retract_rule(
        self, rule_id: int, actor_taint: TaintLevel = TaintLevel.TRUSTED_CONTROL
    ) -> None:
        rc = self._lib.dg_session_retract_rule(self._ptr(), int(rule_id), int(actor_taint))
        if rc != 1:
            raise RuntimeError("dg_session_retract_rule failed")

    def get_derived(self) -> list[DerivedAtom]:
        count = int(self._lib.dg_session_derived_count(self._ptr()))
        if count == 0:
            return []
        arr = (_CDerivedAtom * count)()
        got = int(self._lib.dg_session_get_derived(self._ptr(), arr, count))
        return [
            DerivedAtom(
                atom=int(arr[i].atom),
                pred=int(arr[i].pred),
                rank=int(arr[i].rank),
                taint=TaintLevel(int(arr[i].taint)),
            )
            for i in range(got)
        ]

    def issue_receipt(self, atom: int) -> ObligationReceipt:
        c_rcpt = _CReceipt()
        rc = self._lib.dg_session_issue_receipt(self._ptr(), int(atom), ctypes.byref(c_rcpt))
        if rc != 1:
            raise RuntimeError("dg_session_issue_receipt failed")
        return ObligationReceipt(
            fact_id=int(c_rcpt.fact_id),
            snap_epoch=int(c_rcpt.snap_epoch),
            state_sha256=c_rcpt.state_sha256.decode("ascii"),
            complete=bool(c_rcpt.complete),
            taint=TaintLevel(int(c_rcpt.taint)),
            proof_rank=int(c_rcpt.proof_rank),
        )

    def authorize_action(
        self,
        receipt: ObligationReceipt,
        access_class: ToolAccessClass,
        risk_cost: int,
        hazard: RecoveryHazard,
        fingerprint: int,
        sink: SinkKind,
        *,
        apply_step: bool = True,
    ) -> bool:
        c_rcpt = _CReceipt()
        c_rcpt.fact_id = int(receipt.fact_id)
        c_rcpt.snap_epoch = int(receipt.snap_epoch)
        c_rcpt.proof_rank = int(receipt.proof_rank)
        c_rcpt.complete = 1 if receipt.complete else 0
        c_rcpt.taint = int(receipt.taint)
        digest_bytes = receipt.state_sha256.encode("ascii", errors="ignore")[:64]
        c_rcpt.state_sha256 = digest_bytes
        rc = self._lib.dg_session_authorize_action(
            self._ptr(),
            ctypes.byref(c_rcpt),
            int(access_class),
            int(risk_cost),
            int(hazard),
            int(fingerprint),
            int(sink),
            1 if apply_step else 0,
        )
        return bool(rc)

    def verifier_receipt(self, receipt_id: int, verifier_ok: bool, exit_code: int) -> bool:
        return bool(
            self._lib.dg_session_verifier_receipt(
                self._ptr(), int(receipt_id), 1 if verifier_ok else 0, int(exit_code)
            )
        )

    def record_partial_exec_fault(self) -> None:
        self._lib.dg_session_record_partial_exec_fault(self._ptr())

    def record_read_probe(self) -> None:
        self._lib.dg_session_record_read_probe(self._ptr())

    def record_undo_receipt(self) -> None:
        self._lib.dg_session_record_undo_receipt(self._ptr())

    def begin_tx(self) -> bool:
        return bool(self._lib.dg_session_begin_tx(self._ptr()))

    def commit_tx(self) -> bool:
        return bool(self._lib.dg_session_commit_tx(self._ptr()))

    def rollback_tx(self) -> bool:
        return bool(self._lib.dg_session_rollback_tx(self._ptr()))

    def get_monitor_stats(self) -> MonitorStats:
        st = _CMonitorStats()
        self._lib.dg_session_get_monitor_stats(self._ptr(), ctypes.byref(st))
        return MonitorStats(
            epoch=int(st.epoch),
            budget_total=int(st.budget_total),
            budget_spent=int(st.budget_spent),
            cumulative_debited=int(st.cumulative_debited),
            replenishments_used=int(st.replenishments_used),
            escrow_child=bool(st.escrow_child),
            partial_exec_pending=bool(st.partial_exec_pending),
            read_probe_observed=bool(st.read_probe_observed),
            undo_receipt_observed=bool(st.undo_receipt_observed),
            in_tx=bool(st.in_tx),
        )


class NativeKgEngine:
    """High-speed AVX-512 relational multi-hop KG DRed engine (`reach(X, Y)` with rank & taint)."""

    def __init__(self, num_nodes: int, dll_path: Path | None = None) -> None:
        self._lib = load_native_library(dll_path)
        handle = self._lib.dg_kg_create(int(num_nodes))
        if not handle:
            raise MemoryError(f"dg_kg_create({num_nodes}) returned NULL")
        self._handle: int | None = int(handle)
        self.num_nodes = int(num_nodes)

    def close(self) -> None:
        if self._handle is not None:
            self._lib.dg_kg_destroy(ctypes.c_void_p(self._handle))
            self._handle = None

    def __del__(self) -> None:
        self.close()

    def __enter__(self) -> NativeKgEngine:
        return self

    def __exit__(self, *_: object) -> None:
        self.close()

    def _ptr(self) -> ctypes.c_void_p:
        if self._handle is None:
            raise RuntimeError("NativeKgEngine is closed")
        return ctypes.c_void_p(self._handle)

    def insert_edge(
        self, u: int, v: int, taint: TaintLevel = TaintLevel.TRUSTED_CONTROL
    ) -> None:
        rc = self._lib.dg_kg_insert_edge(self._ptr(), int(u), int(v), int(taint))
        if rc != 1:
            raise ValueError(f"dg_kg_insert_edge({u}, {v}) out of bounds for num_nodes={self.num_nodes}")

    def retract_edge(self, u: int, v: int) -> None:
        rc = self._lib.dg_kg_retract_edge(self._ptr(), int(u), int(v))
        if rc != 1:
            raise ValueError(f"dg_kg_retract_edge({u}, {v}) out of bounds for num_nodes={self.num_nodes}")

    def query_reach(self, u: int, v: int) -> tuple[bool, int, TaintLevel]:
        out_r = ctypes.c_uint32(0)
        out_t = ctypes.c_uint8(1)
        ok = bool(
            self._lib.dg_kg_query_reach(
                self._ptr(), int(u), int(v), ctypes.byref(out_r), ctypes.byref(out_t)
            )
        )
        return ok, int(out_r.value), TaintLevel(int(out_t.value))

    def total_reach_pairs(self) -> int:
        return int(self._lib.dg_kg_total_reach_pairs(self._ptr()))

    @property
    def epoch(self) -> int:
        return int(self._lib.dg_kg_epoch(self._ptr()))

    def full_rebuild_verify(self) -> bool:
        return bool(self._lib.dg_kg_full_rebuild_verify(self._ptr()))
