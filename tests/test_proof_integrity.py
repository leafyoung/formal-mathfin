"""Scope checks and kernel regressions for the proof-integrity gate."""

import json
import os
import shlex
import subprocess
from pathlib import Path

import pytest

from tools.verify import proof_integrity as audit

CHECKER = os.environ.get("MATHFINLIB_TEST_PROOF_INTEGRITY_COMMAND")


def test_scope_follows_proved_lake_libraries(tmp_path):
    umbrella = {f"{name}.lean" for name in audit.PROVED_ROOTS}
    proved = umbrella | {
        "MathFinLib/AxiomAudit.lean",
        "MathFinLib/Probability/Orphan.lean",
        "MathFinLibTest/Local.lean",
        "MathFinLibExamples/Applications/Client.lean",
        "Catedra/MF_OP_100/Solution.lean",
        "Palomar/FTAP/Solution.lean",
    }
    deliberate_gaps = {
        "Catedra/MF_OP_100/Challenge.lean",
        "Palomar/FTAP/Challenge.lean",
        "MathFinLibFrontier.lean",
        "MathFinLibFrontier/Statement.lean",
        "MathFinLibTools/Blueprint.lean",
        "MathFinLib/.scratch.lean",
    }
    for name in proved | deliberate_gaps:
        path = tmp_path / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.touch()
    assert {path.as_posix() for path in audit.discover_sources(tmp_path)} == proved


def test_source_scope_includes_examples_and_changed_macro_callers():
    ordinary, visible, macro, comments = map(Path, ["A.lean", "B.lean", "C.lean", "D.lean"])
    files = {
        ordinary: b"theorem ok : True := trivial",
        visible: b"noncomputable example : True := trivial",
        macro: b"makeAnExample",
        comments: b"/- an example /- inside a nested example -/ -/\n-- another example",
    }
    assert audit.select_sources(files, "examples", {macro}) == [visible, macro]
    assert audit.select_sources(files, "all", set()) == list(files)
    assert audit.select_sources(files, "none", {macro}) == []


@pytest.mark.skipif(not CHECKER, reason="Run after building the Lean proof-integrity checker")
def test_compiled_private_and_discarded_proofs(tmp_path):
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(filter(None, [str(tmp_path), env.get("LEAN_PATH")]))

    def run(args, expected):
        result = subprocess.run(args, cwd=tmp_path, env=env, capture_output=True, text=True)
        assert result.returncode == expected, result.stdout + result.stderr

    def write(module, content):
        source = tmp_path / (module + ".lean")
        source.write_text(content, encoding="utf-8")
        return source

    def compile_lean(module, content):
        source = write(module, content)
        run(["lean", "-j1", "-o", source.with_suffix(".olean").name, source.name], 0)

    def check(arguments, expected):
        report = tmp_path / "proof.json"
        report.unlink(missing_ok=True)
        run([*shlex.split(CHECKER), *[str(report) if arg == "<report>" else arg
                                      for arg in arguments]], expected)
        return json.loads(report.read_text(encoding="utf-8"))

    compile_lean("Good", """module
public import Lean
@[expose] public section
namespace Good
noncomputable def choice (A : Type) (h : Nonempty A) : A := Classical.choice h
private theorem privateGood : True := trivial
end Good
""")
    result = check(["<report>", "Good"], 0)
    assert result["status"] == "passed"
    assert result["modules"] == ["Good"]
    assert result["module_counts"]["Good"] >= 2
    assert "Classical.choice" in result["axioms"]

    compile_lean("Outside", """module
public import Lean
@[expose] public section
axiom Outside.assumption : True
axiom Outside.unused : False
""")
    compile_lean("Bad", """module
public import Outside
@[expose] public section
namespace Bad
private axiom unusedPrivate : True
private theorem unfinishedPrivate : True := by sorry
theorem usesOutside : True := Outside.assumption
end Bad
""")
    result = check(["<report>", "Good", "Bad"], 1)
    violations = result["violations"]
    assert {v["module"] for v in violations} == {"Bad"}
    assert any(v["declaration"].endswith(".unusedPrivate")
               and v["axiom"].endswith(".unusedPrivate") for v in violations)
    assert any(v["declaration"].endswith(".unfinishedPrivate")
               and v["axiom"] == "sorryAx" for v in violations)
    assert any(v["declaration"] == "Bad.usesOutside" and v["axiom"] == "Outside.assumption"
               and v["axiom_module"] == "Outside" for v in violations)
    assert "Outside.unused" not in result["axioms"]

    write("Anonymous", """module
public import Lean
example : True := trivial
macro "makePartialExample" : command => `(example : True := by sorry)
makePartialExample
""")
    result = check(["--source", "<report>", "Anonymous.lean", "Anonymous"], 1)
    assert result["mode"] == "source"
    assert result["declarations_checked"] >= 2
    assert any(v["axiom"] == "sorryAx" for v in result["violations"])

    missing = tmp_path / "missing.json"
    run([*shlex.split(CHECKER), str(missing), "Good", "MissingProofModule"], 1)
    assert not missing.exists()
