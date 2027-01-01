#!/usr/bin/env bash
# Reproduce a release's claims from a clean clone, with elan installed.
#
#   scripts/reproduce.sh            the proofs and their axioms (lake build), then the Python gates
#   scripts/reproduce.sh --corpus   also re-elaborate every benchmark snippet against the library
#
# `lake build` checks every proof in MathFinLib/ and, through MathFinLib/AxiomAudit.lean and
# MathFinLib/AxiomAuditGen.lean, pins the axioms of every headline theorem and of every library
# constant a benchmark entry cites: a `sorry` or a non-standard axiom fails the build. The corpus
# pass audits each snippet against the compiled library in turn (about a minute each, so
# hours in all; CI shards it across runners in ledger-sweep.yml) and exits non-zero if any fails.
set -euo pipefail
cd "$(dirname "$0")/.."

lake exe cache get
lake build
lake lint
lake build mathfinlib_index mathfinlib_proof_integrity

# Use a full checkout and the Python 3.12 environment in CONTRIBUTING, section 7.
python3 -m pytest -q tests -m 'not compiled' --strict-skips
python3 -m tools.verify.ledger status --strict
export MATHFINLIB_TEST_INDEX_COMMAND="$PWD/.lake/build/bin/mathfinlib_index"
export MATHFINLIB_TEST_PROOF_INTEGRITY_COMMAND="$PWD/.lake/build/bin/mathfinlib_proof_integrity"
lake env python3 -m pytest -q -m compiled --strict-skips tests/test_downstream_compiled.py \
  tests/test_proof_integrity.py tests/test_public_api.py tests/test_ledger*.py

if [[ "${1:-}" == "--corpus" ]]; then
  directory=$(mktemp -d)
  trap 'rm -rf "$directory"' EXIT
  LEDGER_EXEC_LOCAL=1 python3 -m tools.verify.ledger verify --all --exec --timeout 600 --fragment "$directory/rows.json"
  python3 -m tools.verify.ledger merge-fragments --scope all --output "$directory/checked.json" "$directory/rows.json"
fi
