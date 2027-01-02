"""CLI entry point for the Lean verification runner.

Usage:
    python -m tools.verify.cli benchmarks/stochastic_calculus.json [-v] [--config mathfinlib.toml] [--timeout 120]
"""

from __future__ import annotations

import argparse
import json
import logging
import math
import sys
from pathlib import Path

from .config import load_config
from .lean_backend import LeanBackend
from .models import TheoremStatement, VerificationResult, VerificationStatus

_STATUS_ICON = {
    VerificationStatus.SUCCESS: "[OK]",
    VerificationStatus.PARTIAL: "[~~]",
    VerificationStatus.FAILED: "[FAIL]",
    VerificationStatus.TIMEOUT: "[TIME]",
    VerificationStatus.UNAVAILABLE: "[N/A]",
    VerificationStatus.NOT_ATTEMPTED: "[SKIP]",
}


def load_theorems(path: str | Path) -> list[TheoremStatement]:
    """Load theorems from a JSON file."""
    with open(path, encoding="utf-8") as f:
        data = json.load(f)

    rows = data.get("theorems") if isinstance(data, dict) else data
    if not isinstance(rows, list) or not rows:
        raise ValueError("Expected a nonempty list of theorems")
    return [TheoremStatement.from_dict(row) for row in rows]


def format_result(theorem: TheoremStatement, result: VerificationResult) -> str:
    confidence = result.confidence
    lines = [
        f"\n{'='*60}",
        f"Theorem: {theorem.name}",
        f"  ID: {theorem.id}",
        f"  Domain: {theorem.domain.value}",
        f"  Overall confidence: L{confidence} ({confidence}/5)",
        f"  Verified: {result.is_verified}",
        f"  {_STATUS_ICON[result.status]} lean: {result.status.value} "
        f"(confidence=L{confidence}, elapsed={result.elapsed_seconds:.2f}s)",
    ]
    if result.error_message:
        lines.append(f"       Error: {result.error_message}")
    if result.sorry_count:
        lines.append(f"       Sorries: {result.sorry_count}")
    return "\n".join(lines)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        prog="mathfinlib-verify",
        description="Lean 4 verification runner for the MathFinLib formal-finance library",
    )
    parser.add_argument(
        "theorems",
        type=str,
        help="Path to JSON file with theorem definitions",
    )
    parser.add_argument(
        "--config",
        type=str,
        default=None,
        help="Path to TOML config file",
    )
    parser.add_argument(
        "--timeout",
        type=float,
        default=None,
        help="Per-theorem elaboration timeout in seconds, excluding initial project setup "
             "(each REPL call also respects LEAN_ELAB_TIMEOUT)",
    )
    parser.add_argument(
        "-v", "--verbose",
        action="store_true",
        help="Enable verbose logging",
    )

    args = parser.parse_args(argv)

    # Setup logging
    log_level = logging.DEBUG if args.verbose else logging.WARNING
    logging.basicConfig(
        level=log_level,
        format="%(asctime)s %(name)s %(levelname)s %(message)s",
    )

    try:
        config = load_config(args.config)
    except (OSError, ValueError) as e:
        parser.error(f"Error loading configuration: {e}")
    timeout = config.default_timeout if args.timeout is None else args.timeout
    if type(timeout) not in (int, float) or not math.isfinite(timeout) or timeout <= 0:
        parser.error("timeout must be a finite positive number of seconds")

    # Load theorems
    theorem_path = Path(args.theorems)
    try:
        theorems = load_theorems(theorem_path)
    except (OSError, ValueError, KeyError) as e:
        print(f"Error loading {theorem_path}: {e}", file=sys.stderr)
        return 1
    print(f"Loaded {len(theorems)} theorems from {theorem_path}")

    lean = LeanBackend(local_project=config.local_project)
    successes = partials = 0
    try:
        for theorem in theorems:
            logging.info("Verifying %s", theorem.name)
            result = lean.verify(theorem.lean, timeout)
            print(format_result(theorem, result))
            if result.is_verified:
                successes += 1
            elif result.status == VerificationStatus.PARTIAL:
                partials += 1
    finally:
        lean.shutdown()

    failures = len(theorems) - successes - partials
    print(f"\n{'='*60}")
    print(f"Summary: {successes} verified, {partials} partial, {failures} failed")
    print(f"Total theorems: {len(theorems)}")

    return 0 if successes == len(theorems) else 1


if __name__ == "__main__":
    sys.exit(main())
