"""Benchmark input and the result of one Lean elaboration."""

from __future__ import annotations

from dataclasses import dataclass, field
from enum import Enum
from typing import Any


class Domain(Enum):
    """Mathematical classification used in the corpus and coverage report."""
    MARKOV_CHAINS = "markov_chains"
    ERGODIC_THEORY = "ergodic_theory"
    CLT = "central_limit_theorem"
    MARTINGALES = "martingales"
    STOPPING_TIMES = "stopping_times"
    BROWNIAN_MOTION = "brownian_motion"
    MEASURE_THEORY = "measure_theory"
    STOCHASTIC_CALCULUS = "stochastic_calculus"
    SDES = "stochastic_differential_equations"
    MATHEMATICAL_FINANCE = "mathematical_finance"
    POISSON_PROCESSES = "poisson_processes"


class VerificationStatus(Enum):
    """Outcome of checking a Lean snippet."""
    SUCCESS = "success"
    PARTIAL = "partial"       # Proof has sorry/admit
    FAILED = "failed"
    TIMEOUT = "timeout"
    UNAVAILABLE = "unavailable"
    NOT_ATTEMPTED = "not_attempted"


@dataclass(frozen=True)
class TheoremStatement:
    """One benchmark entry, with the Lean source extracted from its code map."""
    id: str
    name: str
    description: str
    domain: Domain
    lean: str
    metadata: dict[str, Any] = field(default_factory=dict)

    @classmethod
    def from_dict(cls, d: dict[str, Any]) -> TheoremStatement:
        """Reject other languages; absent code is reported as not attempted."""
        if not isinstance(d, dict):
            raise ValueError("Expected a theorem object")
        code = d.get("code", {})
        if not isinstance(code, dict) or (code and code.keys() != {"lean"}):
            raise ValueError("Expected a code map with only a 'lean' key")
        lean = code.get("lean", "")
        if not isinstance(lean, str):
            raise ValueError("Expected Lean code to be a string")
        return cls(
            id=d["id"],
            name=d["name"],
            description=d.get("description", ""),
            domain=Domain(d["domain"]),
            lean=lean,
            metadata=d.get("metadata", {}),
        )


@dataclass(frozen=True)
class VerificationResult:
    status: VerificationStatus
    error_message: str = ""
    sorry_count: int = 0
    elapsed_seconds: float = 0.0
    raw_output: str = ""

    @property
    def is_verified(self) -> bool:
        return self.status == VerificationStatus.SUCCESS

    @property
    def confidence(self) -> int:
        if self.is_verified:
            return 5
        if self.status == VerificationStatus.PARTIAL:
            return 4 if self.sorry_count <= 1 else 3
        return 0
