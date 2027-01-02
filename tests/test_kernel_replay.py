"""The replay driver must visit later files and fail the job if one proof fails."""
import os
from pathlib import Path
import subprocess

import pytest


SCRIPT = Path(__file__).resolve().parents[1] / "scripts" / "kernel-replay.sh"


@pytest.mark.parametrize("jobs", ["1", "4"])
def test_replay_keeps_checking_after_a_failure(tmp_path, jobs):
    checker = tmp_path / "lean"
    checker.write_text(
        '#!/bin/sh\necho "$MATHFINLIB_REPLAY_MODULE" >> "$CALLS"\n'
        'test "$MATHFINLIB_REPLAY_MODULE" != MathFinLib.Stalled || exit 124\n'
        'echo "Kernel accepted $MATHFINLIB_REPLAY_MODULE"\n'
    )
    checker.chmod(0o755)
    calls = tmp_path / "calls"
    env = {**os.environ, "PATH": f"{tmp_path}:{os.environ['PATH']}", "CALLS": str(calls),
           "SHARDS": "2", "SHARD": "1", "REPLAY_JOBS": jobs}
    paths = ["MathFinLib/Stalled.lean", "MathFinLib/Blueprint.lean", "MathFinLib/Second.lean",
             "MathFinLib/AxiomAuditGen.lean", "MathFinLib/Last.lean"]
    result = subprocess.run(["bash", str(SCRIPT)], env=env, input="\0".join(paths) + "\0",
                            text=True, capture_output=True)
    assert sorted(calls.read_text().splitlines()) == ["MathFinLib.Last", "MathFinLib.Stalled"]
    assert result.returncode == 1
    assert "MathFinLib.Stalled failed kernel replay (exit 124" in result.stdout
    assert "MathFinLib.Last ok" in result.stdout


def test_parent_module_requires_its_own_acceptance(tmp_path):
    checker = tmp_path / "lean"
    checker.write_text('#!/bin/sh\necho "Kernel accepted MathFinLib.Parent.Child"\n')
    checker.chmod(0o755)
    result = subprocess.run(
        ["bash", str(SCRIPT)],
        env={**os.environ, "PATH": f"{tmp_path}:{os.environ['PATH']}", "SHARDS": "1", "SHARD": "0"},
        input="MathFinLib/Parent.lean\0MathFinLib/Parent/Child.lean\0", text=True, capture_output=True,
    )
    assert result.returncode == 1
    assert "MathFinLib.Parent failed kernel replay" in result.stdout
    assert "MathFinLib.Parent.Child ok" in result.stdout


def test_checkers_run_together_and_only_accepted_modules_get_a_receipt(tmp_path):
    """Each of two checkers waits for the other to start; the third one fails."""
    checker = tmp_path / "lean"
    checker.write_text(
        '#!/bin/sh\ntouch "$STARTED/$MATHFINLIB_REPLAY_MODULE"\n'
        'test "$MATHFINLIB_REPLAY_MODULE" != MathFinLib.Bad || { echo unsound; exit 1; }\n'
        'for _ in $(seq 100); do\n'
        '  if test -e "$STARTED/MathFinLib.A" && test -e "$STARTED/MathFinLib.B"; then\n'
        '    echo "Kernel accepted $MATHFINLIB_REPLAY_MODULE"; exit 0; fi\n  sleep 0.1\ndone\nexit 1\n'
    )
    checker.chmod(0o755)
    started, receipt = tmp_path / "started", tmp_path / "modules.txt"
    started.mkdir()
    result = subprocess.run(
        ["bash", str(SCRIPT)], input="MathFinLib/A.lean\0MathFinLib/B.lean\0MathFinLib/Bad.lean\0",
        env={**os.environ, "PATH": f"{tmp_path}:{os.environ['PATH']}", "STARTED": str(started),
             "REPLAY_JOBS": "2", "REPLAY_RECEIPT": str(receipt)}, text=True, capture_output=True)
    assert result.returncode == 1
    assert sorted(receipt.read_text().splitlines()) == ["MathFinLib.A", "MathFinLib.B"]
    assert result.stdout.endswith("Failed kernel replay: MathFinLib.Bad\n")
    assert "unsound\n::error::MathFinLib.Bad failed kernel replay (exit 1" in result.stdout
