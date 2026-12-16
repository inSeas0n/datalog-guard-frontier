"""DatalogGuard v1.0.0 — Proof-Carrying Decremental Datalog & Capability Reference Monitor."""

from .ir import (
    DatalogRule,
    DerivedAtom,
    Lit,
    MonitorStats,
    ObligationReceipt,
    RecoveryHazard,
    SinkKind,
    StratumPlan,
    TaintLevel,
    ToolAccessClass,
    allow_sink,
    compute_state_sha256,
    compute_stratum_plan,
    eval_rule_taint,
    join_taint,
    meet_taint,
)
from .mcp_adapter import DatalogGuardMCPServer
from .native_bridge import NativeDatalogEngine, NativeKgEngine, build_native_dll, native_has_avx512
from .ref_engine import RefDatalogEngine
from .session import AuthorizationResult, DatalogSession
from .verify import verify_golden_vectors, verify_sha256_file

__version__ = "1.0.0"

__all__ = [
    "AuthorizationResult",
    "DatalogGuardMCPServer",
    "DatalogRule",
    "DatalogSession",
    "DerivedAtom",
    "Lit",
    "MonitorStats",
    "NativeDatalogEngine",
    "NativeKgEngine",
    "ObligationReceipt",
    "RecoveryHazard",
    "RefDatalogEngine",
    "SinkKind",
    "StratumPlan",
    "TaintLevel",
    "ToolAccessClass",
    "__version__",
    "allow_sink",
    "build_native_dll",
    "compute_state_sha256",
    "compute_stratum_plan",
    "eval_rule_taint",
    "join_taint",
    "meet_taint",
    "native_has_avx512",
    "verify_golden_vectors",
    "verify_sha256_file",
]
