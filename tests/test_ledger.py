"""Corpus structure, isolated receipt/fragment regressions and compiled snippet checks.

Freshness of the working corpus is a separate CLI gate, not a unit-test invariant:
an edit can legitimately stale receipts until a sweep supplies new evidence.
"""

import json
import os
import shlex
import subprocess
from collections import Counter
from pathlib import Path

import pytest

from tools.verify import ledger


def _benchmark_ids():
    for path in Path("benchmarks").glob("*.json"):
        data = json.loads(path.read_text())
        theorems = data.get("theorems", data) if isinstance(data, dict) else data
        for theorem in theorems:
            yield path.name, theorem["id"]


def test_benchmark_ids_are_globally_unique() -> None:
    counts = Counter(tid for _, tid in _benchmark_ids())
    dupes = {tid: n for tid, n in counts.items() if n > 1}
    assert not dupes, dupes


def test_every_benchmark_entry_has_a_ledger_row() -> None:
    ledger = json.loads(Path("verification_ledger.json").read_text())
    rows = set(ledger["entries"])
    missing = [(fname, tid) for fname, tid in _benchmark_ids() if tid not in rows]
    assert not missing, missing


def test_shard_spec_parses_one_based() -> None:
    from tools.verify.ledger import _parse_shard

    assert _parse_shard("1/12") == (0, 12)
    assert _parse_shard("12/12") == (11, 12)


def test_shards_balance_history_and_partition_exactly_once():
    history = {"big": {"elapsed_s": 12}, "small": {"elapsed_s": 2}, "medium": {"elapsed_s": 6}}
    ids = ["small", "medium", "big", "new"]
    shards = ledger._shards(ids, history, 2)
    assert sorted(t for shard in shards for t in shard) == sorted(ids)
    assert shards == ledger._shards(reversed(ids), history, 2)
    assert {"medium", "new"} in [set(s) for s in shards]
    assert sorted(sum(history.get(t, {"elapsed_s": 6})["elapsed_s"] for t in shard)
                  for shard in shards) == [12, 14]


_MODULE = '''module

/-! # A module

Prose. -/

/-- A docstring. -/
theorem foo (h : p) : p := by
  -- a step
  exact h

def s : String := "a -- b"
'''


def test_module_digest_ignores_prose() -> None:
    """A comment or docstring edit restales nothing: that is the digest's purpose."""
    from tools.verify.ledger import module_digest

    reworded = (_MODULE
                .replace("Prose. -/", "Prose,\nover two lines,\n\nwith a gap. -/")
                .replace("/-- A docstring. -/", "/-- A longer\ndocstring. -/\n-- and a note\n")
                .replace("-- a step", "-- the step that closes it")
                .replace("  exact h", "  exact h  -- done"))
    assert module_digest(reworded) == module_digest(_MODULE)


def test_module_digest_sees_code() -> None:
    """Any change Lean reads changes the digest: a token, an indentation, a string's
    contents (`--` inside a string is not a comment), a token's column."""
    from tools.verify.ledger import module_digest

    base = module_digest(_MODULE)
    for old, new in [("exact h", "exact (h)"),
                     ("  exact h", "   exact h"),
                     ('"a -- b"', '"a -- c"'),
                     ("  exact h", "  /- c -/ exact h")]:
        assert module_digest(_MODULE.replace(old, new)) != base, (old, new)


def test_module_digest_reads_guard_msgs_docstrings() -> None:
    """Under `#guard_msgs` a doc comment is the expected output, so it counts."""
    from tools.verify.ledger import module_digest

    pinned = "/-- info: 'foo' depends on axioms: [propext] -/\n#guard_msgs in\n#print axioms foo\n"
    assert module_digest(pinned) != module_digest(pinned.replace("[propext]", "[]"))


def test_strip_comments_respects_literals() -> None:
    from tools.verify.mathfinlib_index import strip_comments

    src = "def c := '\"' -- note\ndef s := \"x -- y /- z\" /- c /- d -/ e -/ h'\n"
    assert strip_comments(src) == "def c := '\"' \ndef s := \"x -- y /- z\"  h'\n"
    blanked = strip_comments(src, keep_columns=True)
    assert blanked == src.replace("-- note", " " * 7).replace("/- c /- d -/ e -/", " " * 17)


CODE = "import /- note -/ MathFinLib.A\nexample : True := trivial"


@pytest.fixture
def checkout(tmp_path, monkeypatch):
    monkeypatch.setattr(ledger, "REPO", tmp_path)
    monkeypatch.setattr(ledger, "BENCH_DIR", tmp_path / "benchmarks")
    monkeypatch.setattr(ledger, "LEDGER_PATH", tmp_path / "ledger.json")
    for file in ledger.VERIFIER_FILES + ledger.PIN_FILES:
        path = tmp_path / file
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(file)
    (tmp_path / "lean-toolchain").write_text("leanprover/lean4:v4.36.0")
    (tmp_path / "lake-manifest.json").write_text('{"packages":[{"name":"LeanArchitect","rev":"a"}]}')
    (tmp_path / "MathFinLib").mkdir()
    (tmp_path / "MathFinLib/A.lean").write_text("module public import\n MathFinLib.B")
    (tmp_path / "MathFinLib/B.lean").write_text("def b := 1")
    ledger.BENCH_DIR.mkdir()
    (ledger.BENCH_DIR / "one.json").write_text(json.dumps([
        {"id": tid, "code": {"lean": CODE}} for tid in ("a", "b")]))
    ledger.save_ledger({"entries": {}})
    return tmp_path


def _receipt(tid):
    inputs = ledger.InputHasher().inputs("one.json", tid, CODE)
    row = {**inputs, "status": "passed", "date": "2026-12-01", "verified_at_commit": "a" * 40,
           "elapsed_s": 1, "checker_hash": "1" * 64, "compiled_hash": "2" * 64,
           "build_hash": ledger._digest([inputs["input_hash"], "1" * 64, "2" * 64]),
           "audit": {"declarations_checked": 1, "anonymous": 1, "axioms": []}}
    return {**row, "receipt_hash": ledger._digest(row)}


def test_legacy_status_is_real_but_never_new_evidence(checkout, capsys):
    old = {"input_hash": ledger.InputHasher().legacy_hash(CODE)}
    ledger.save_ledger({"entries": {"a": old, "b": old}})
    original = ledger.LEDGER_PATH.read_bytes()
    assert ledger.main(["status"]) == 0
    status = capsys.readouterr().out
    assert status.startswith("fresh: 2  stale: 0  missing: 0") and "legacy: 2" in status
    assert ledger.main(["status", "--strict"]) == 1
    assert "missing: 2" in capsys.readouterr().out
    assert ledger.main(["plan", "--strict"]) == 0
    plan = json.loads(capsys.readouterr().out)
    assert plan["legacy"] == plan["missing"] == plan["selected"] == 2
    assert plan["expected"] == ["a", "b"]
    assert ledger.LEDGER_PATH.read_bytes() == original
    (checkout / "MathFinLib/B.lean").write_text("def b := 2")
    assert ledger.main(["status"]) == 1
    assert "stale: 2" in capsys.readouterr().out


@pytest.mark.parametrize("path", ["lean-toolchain", "lake-manifest.json", "lakefile.lean",
                                  "MathFinLib/B.lean", *ledger.VERIFIER_FILES])
def test_v2_invalidates_the_actual_environment(checkout, path):
    rows = {"a": _receipt("a"), "b": _receipt("b")}
    ledger.save_ledger({"entries": rows})
    assert ledger.main(["status", "--strict"]) == 0
    target = checkout / path
    if path == "lake-manifest.json":
        target.write_text('{"packages":[{"name":"LeanArchitect","rev":"b"}]}')
    else:
        target.write_text(target.read_text() + "\n")
    assert ledger.main(["status", "--strict"]) == 1
    part = checkout / "rows.json"
    part.write_text(json.dumps(rows))
    assert ledger.main(["merge-fragments", str(part)]) != 0


def test_adopt_takes_only_unmodified_current_v2_receipts(checkout):
    old = {"input_hash": ledger.InputHasher().legacy_hash(CODE)}
    a, b = _receipt("a"), _receipt("b")
    ledger.save_ledger({"entries": {"a": old}})
    sources = [{"a": old, "b": {**b, "verifier": "0" * 64}}, {"a": a}]
    rows, remaining = ledger._adopt(ledger.load_ledger(), sources)
    assert rows == {"a": a} and remaining == 1
    (checkout / "MathFinLib/B.lean").write_text("def b := 2")
    assert ledger._adopt(ledger.load_ledger(), [rows]) == ({}, 2)


def test_compiled_closure_and_actual_object_bytes_must_match(checkout):
    modules = ["MathFinLib.A", "MathFinLib.B"]
    artifacts = {}
    for module in modules:
        path = checkout / ".lake/build/lib/lean" / (module.replace(".", "/") + ".olean")
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(b"object")
        artifacts[module] = str(path)
    closure = ledger.InputHasher().closure(CODE)
    report = {"modules": modules, "artifacts": artifacts}
    first = ledger._compiled(report, CODE, closure, {})
    path.with_suffix(".olean.private").write_bytes(b"private change")
    assert ledger._compiled(report, CODE, closure, {}) != first
    for actual in (modules[:1], modules + ["MathFinLib.Other"]):
        with pytest.raises(ValueError, match="compiled imports"):
            ledger._compiled({**report, "modules": actual}, CODE, closure, {})
    path.unlink()
    with pytest.raises(FileNotFoundError):
        ledger._compiled(report, CODE, closure, {})


def test_successful_exec_alone_is_not_a_receipt(checkout):
    source = checkout / "check.lean"
    inputs = ledger.InputHasher().inputs("one.json", "a", CODE)
    with pytest.raises(ValueError, match="snippet audit"):
        ledger._check_report({"success": True, "sorry_count": 0}, source, inputs)


@pytest.mark.parametrize("change", [{"status": "failed"}, {"schema": 1}, {"id": "b"},
                                    {"verified_at_commit": "unknown"}, {"elapsed_s": -1},
                                    {"build_hash": ""}, {"compiled_hash": "3" * 64},
                                    {"checker_hash": "4" * 64}, {"benchmark_file": "other.json"},
                                    {"audit": {"declarations_checked": 1, "anonymous": 1, "axioms": ["sorryAx"]}},
                                    {"audit": {"declarations_checked": 0, "anonymous": 0, "axioms": []}}])
def test_invalid_receipt_is_not_fresh_even_with_consistent_digest(checkout, change):
    bad = {**_receipt("a"), **change}
    del bad["receipt_hash"]
    bad["receipt_hash"] = ledger._digest(bad)
    ledger.save_ledger({"entries": {"a": bad, "b": _receipt("b")}})
    plan, _ = ledger._plan(ledger.load_ledger(), "stale", 1)
    assert plan["expected"] == ["a"]


def test_exact_all_scope_on_fresh_requires_every_shard_in_order(checkout):
    a, b = _receipt("a"), _receipt("b")
    ledger.save_ledger({"entries": {"a": a, "b": b}})
    original = ledger.LEDGER_PATH.read_bytes()
    plan, _ = ledger._plan(ledger.load_ledger(), "all", 2)
    stale, _ = ledger._plan(ledger.load_ledger(), "stale", 2)
    assert stale["selected"] == 0 and plan["selected"] == 2
    expected = checkout / "plan.json"
    expected.write_text(json.dumps(plan))
    first, second, output = (checkout / name for name in ("first", "second", "result"))
    first.write_text(json.dumps({"a": a}))
    second.write_text(json.dumps({"b": b}))
    cmd = ["merge-fragments", "--scope", "all", "--expected", str(expected), "--output", str(output)]
    assert ledger.main(cmd + [str(first)]) != 0
    assert ledger.main(cmd + [str(second), str(first)]) != 0
    assert not output.exists()
    assert ledger.main(cmd + [str(first), str(second)]) == 0
    assert json.loads(output.read_text()) == {"a": a, "b": b}
    assert ledger.LEDGER_PATH.read_bytes() == original
    assert ledger.main(["merge-fragments", "--scope", "stale", str(output)]) != 0


def test_expected_inventory_cannot_authorize_a_different_input(checkout):
    plan, _ = ledger._plan(ledger.load_ledger(), "stale", 1)
    expected, part = checkout / "plan.json", checkout / "part.json"
    expected.write_text(json.dumps(plan))
    (checkout / "MathFinLib/B.lean").write_text("def b := 2")
    part.write_text(json.dumps({"a": _receipt("a"), "b": _receipt("b")}))
    assert ledger.main(["merge-fragments", "--expected", str(expected), str(part)]) != 0
    assert ledger.load_ledger()["entries"] == {}


def test_duplicate_ids_cannot_disappear_from_the_plan(checkout):
    (ledger.BENCH_DIR / "two.json").write_text(json.dumps([{"id": "a", "code": {"lean": CODE}}]))
    assert ledger.main(["plan", "--strict"]) != 0


def test_fragment_reconciliation_is_atomic_and_preserves_producer_revision(checkout):
    a, b = _receipt("a"), _receipt("b")
    first, second = checkout / "first", checkout / "second"
    first.write_text(json.dumps({"a": a}))
    original = ledger.LEDGER_PATH.read_bytes()
    cmd = ["merge-fragments", "--strict", str(first), str(second)]
    for bad in ["[]", "{", "{}", '{"b":{}, "b":' + json.dumps(b) + "}",
                json.dumps({"a": a, "b": b}), json.dumps({"b": b, "unknown": b}),
                json.dumps({"b": a}), json.dumps({"b": {**b, "elapsed_s": 7}})]:
        second.write_text(bad)
        assert ledger.main(cmd) != 0
        assert ledger.LEDGER_PATH.read_bytes() == original
    second.write_text(json.dumps({"b": b}))
    assert ledger.main(cmd) == 0
    assert ledger.load_ledger()["entries"] == {"a": a, "b": b}
    assert ledger.main(["status", "--strict"]) == 0


CHECKER = os.environ.get("MATHFINLIB_TEST_PROOF_INTEGRITY_COMMAND")


@pytest.mark.compiled
@pytest.mark.skipif(not CHECKER, reason="Run in lake env after building the proof-integrity checker")
def test_snippet_kernel_evidence_includes_discarded_and_private_proofs(tmp_path):
    source, report = tmp_path / "Snippet.lean", tmp_path / "result.json"

    def check(code, status):
        report.unlink(missing_ok=True)
        source.write_text("import Lean\n" + code)
        run = subprocess.run([*shlex.split(CHECKER), "--snippet", report, source],
                             capture_output=True, text=True)
        assert run.returncode == status, run.stdout + run.stderr
        return json.loads(report.read_text())

    result = check("private theorem good : True := trivial\nexample : True := trivial", 0)
    audit = ledger._check_report(result, source, ledger.InputHasher().environment)
    assert audit["anonymous"] > 0 and audit["declarations_checked"] > audit["anonymous"]
    assert "Lean" in result["artifacts"]
    bad = check("""private axiom hidden : True
private theorem omitted : True := hidden
macro "partialExample" : command => `(example : True := by sorry)
partialExample
""", 1)
    assert any(v["declaration"].endswith("omitted") and v["axiom"].endswith("hidden")
               for v in bad["violations"])
    assert any(v["axiom"] == "sorryAx" for v in bad["violations"])
