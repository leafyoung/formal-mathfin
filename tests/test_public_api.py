"""API checks using small inventories and, after a build, actual exported Lean types."""

from __future__ import annotations

import json
import os
from pathlib import Path
import subprocess

import pytest

from tools.verify import public_api


MODULE = "MathFinLib.Original"


def declaration(module=MODULE, fingerprint="100", kind="theorem", umbrella=True):
    return {"module": module, "kind": kind, "fingerprint": fingerprint,
            "legacy_type_hash": "11", "umbrella": umbrella}


def inventory(tmp_path, revision, rows, modules=("MathFinLib", MODULE), reexports=None):
    path = tmp_path / f"{revision}.json"
    path.write_text(json.dumps({"schema": public_api.SCHEMA, "root": "MathFinLib",
                                "revision": revision, "toolchain": "4.36.0",
                                "modules": modules, "declarations": rows,
                                "reexports": reexports if reexports is not None else {m: [] for m in modules}}),
                    encoding="utf-8")
    return path


def check(base, head, *extra):
    return public_api.main([str(base), str(head), "--base-revision", "base", "--head-revision", "head", *extra])


def test_the_record_of_changes_is_well_formed():
    """The build reads it an hour in; a bad merge of two branches' records should fail at once."""
    declarations, imports = public_api.documented_changes(Path(__file__).parents[1] / "docs/api-changes.toml")
    assert declarations and imports


def test_additions_and_wider_visibility_preserve_compatibility(tmp_path, capsys):
    base = inventory(tmp_path, "base", {"MathFinLib.old": declaration(umbrella=False)})
    head = inventory(tmp_path, "head", {"MathFinLib.old": declaration(), "MathFinLib.new": declaration()})
    assert check(base, head) == 0
    assert "1 prior public declarations, 1 added" in capsys.readouterr().out


@pytest.mark.parametrize("replacement", [
    declaration(fingerprint="200"),
    declaration(module="MathFinLib.Other"),
    declaration(kind="opaque"),
    declaration(umbrella=False),
    None,
])
def test_changed_or_removed_public_declaration_fails(tmp_path, capsys, replacement):
    rows = {"MathFinLib.first": declaration(), "MathFinLib.unchanged": declaration()}
    modules = ("MathFinLib", MODULE, "MathFinLib.Other")
    base = inventory(tmp_path, "base", rows, modules)
    if replacement is None:
        del rows["MathFinLib.first"]
    else:
        rows["MathFinLib.first"] = replacement
    head = inventory(tmp_path, "head", rows, modules)
    assert check(base, head) == 1
    report = capsys.readouterr().out
    assert "MathFinLib.first" in report and "before =" in report and "after =" in report


def test_only_the_documented_declaration_transition_is_accepted(tmp_path, capsys):
    name = "MathFinLib.first"
    base = inventory(tmp_path, "base", {name: declaration()})
    head = inventory(tmp_path, "head", {name: declaration(fingerprint="200")})
    exceptions = tmp_path / "changes.toml"
    exceptions.write_text('''[[declaration]]
name = "MathFinLib.first"
before = ["MathFinLib.Original", "theorem", "100", "umbrella"]
after = ["MathFinLib.Original", "theorem", "200", "umbrella"]
reason = "Name the hypothesis explicitly."
''', encoding="utf-8")
    assert check(base, head, "--changes", str(exceptions)) == 0
    assert "Documented (Name the hypothesis explicitly.)" in capsys.readouterr().out
    changed_again = inventory(tmp_path, "head", {name: declaration(fingerprint="300")})
    assert check(base, changed_again, "--changes", str(exceptions)) == 1


def test_removing_even_an_empty_module_requires_a_targeted_record(tmp_path, capsys):
    rows = {"MathFinLib.first": declaration()}
    empty = "MathFinLib.Empty"
    base = inventory(tmp_path, "base", rows, ("MathFinLib", MODULE, empty))
    head = inventory(tmp_path, "head", rows)
    assert check(base, head) == 1
    assert f"Undocumented import removal: `{empty}`" in capsys.readouterr().out
    exceptions = tmp_path / "changes.toml"
    exceptions.write_text('''[[module]]
name = "MathFinLib.Empty"
base = "base"
reason = "Retire the old example import."
''', encoding="utf-8")
    assert check(base, head, "--changes", str(exceptions)) == 0


def test_keeps_transitive_public_routes_and_reports_a_narrowed_route(tmp_path, capsys):
    routes = {"MathFinLib": [MODULE], MODULE: ["MathFinLib.Other"],
              "MathFinLib.Other": [], "MathFinLib.Bridge": []}
    rows = {"MathFinLib.first": declaration()}
    base = inventory(tmp_path, "base", rows, tuple(routes), routes)
    routes[MODULE] = ["MathFinLib.Bridge"]
    routes["MathFinLib.Bridge"] = ["MathFinLib.Other"]
    head = inventory(tmp_path, "head", rows, tuple(routes), routes)
    assert check(base, head) == 0
    routes["MathFinLib.Bridge"] = []
    head = inventory(tmp_path, "head", rows, tuple(routes), routes)
    assert check(base, head) == 1
    assert f"public re-export loss: `{MODULE}` → `MathFinLib.Other`" in capsys.readouterr().out
    exceptions = tmp_path / "changes.toml"
    exceptions.write_text(f'''[[reexport]]
module = "{MODULE}"
dependency = "MathFinLib.Other"
base = "base"
reason = "Move the public import to a different entry point."
''', encoding="utf-8")
    assert check(base, head, "--changes", str(exceptions)) == 0


def test_retiring_a_bridge_does_not_silently_remove_other_routes(tmp_path, capsys):
    bridge, target = "MathFinLib.Bridge", "MathFinLib.Other"
    routes = {"MathFinLib": [MODULE], MODULE: [bridge], bridge: [target], target: []}
    rows = {"MathFinLib.first": declaration()}
    base = inventory(tmp_path, "base", rows, tuple(routes), routes)
    del routes[bridge]
    routes[MODULE] = []
    head = inventory(tmp_path, "head", rows, tuple(routes), routes)
    assert check(base, head) == 1
    report = capsys.readouterr().out
    assert f"import removal: `{bridge}`" in report
    assert f"public re-export loss: `{MODULE}` → `{target}`" in report


def test_missing_provenance_or_bad_revision_fails_closed(tmp_path):
    rows = {"MathFinLib.first": declaration()}
    base = inventory(tmp_path, "other-base", rows)
    head = inventory(tmp_path, "head", rows)
    assert check(base, head) == 2


def test_historical_index_is_an_explicit_lower_coverage_mode(tmp_path, capsys):
    name = "MathFinLib.old"
    legacy = tmp_path / "decl-index.json"
    legacy.write_text(json.dumps({"revision": "base", "toolchain": "4.36.0", "decls": [
        {"name": name, "module": MODULE, "kind": "theorem", "type_hash": "11"},
    ]}), encoding="utf-8")
    head = inventory(tmp_path, "head", {name: declaration()})
    assert check(legacy, head) == 2
    assert check(legacy, head, "--legacy-base") == 0
    assert "Historical coverage is limited" in capsys.readouterr().out


@pytest.mark.compiled
@pytest.mark.skipif(not os.getenv("MATHFINLIB_TEST_INDEX_COMMAND"), reason="requires the built Lean exporter")
def test_kernel_signatures_and_both_import_routes(tmp_path):
    executable = Path(os.environ["MATHFINLIB_TEST_INDEX_COMMAND"]).resolve()

    def compile_api(folder, explicitness, universes, names):
        folder.mkdir()
        module_dir = folder / "MathFinLib"
        module_dir.mkdir()
        (folder / "MathFinLib.lean").write_text("module\npublic import MathFinLib.Visible\n", encoding="utf-8")
        (module_dir / "Standalone.lean").write_text('''module
@[expose] public section
namespace SignatureFixture
def directOnly : Nat := 7
end SignatureFixture
''', encoding="utf-8")
        u, v = universes
        a, b = names
        (module_dir / "Visible.lean").write_text(f'''module
@[expose] public section
namespace SignatureFixture
universe {u} {v}
structure Carrier where
  value : Nat
def shape {explicitness} : Nat := x
def multipleUniverses ({a} : Type {u}) ({b} : Type {v}) : Type (max {u} {v}) := {a} × {b}
private def hidden : Nat := 9
end SignatureFixture
''', encoding="utf-8")
        env = dict(os.environ, LEAN_PATH=os.pathsep.join((str(folder), os.environ.get("LEAN_PATH", ""))),
                   MATHFINLIB_INDEX_REVISION="fixture")

        def run(*args):
            result = subprocess.run(args, env=env, cwd=folder, text=True,
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            assert result.returncode == 0, result.stdout

        for mod in ("MathFinLib/Visible", "MathFinLib/Standalone", "MathFinLib"):
            run("lean", "-o", f"{mod}.olean", f"{mod}.lean")
        run(str(executable), "--public-api", "api.json")
        return public_api.load(folder / "api.json", "fixture")

    old = compile_api(tmp_path / "old", "(x : Nat)", ("u", "v"), ("A", "B"))
    new = compile_api(tmp_path / "new", "{x : Nat}", ("w", "z"), ("X", "Y"))
    assert set(old.declarations) == set(new.declarations)
    assert {d.name for d in public_api.changes(old, new)} == {"SignatureFixture.shape"}
    assert old.declarations["SignatureFixture.shape"].legacy_hash == new.declarations["SignatureFixture.shape"].legacy_hash
    for suffix in ("mk", "value", "rec"):
        assert old.declarations[f"SignatureFixture.Carrier.{suffix}"].umbrella
    assert "SignatureFixture.hidden" not in old.declarations
    assert old.declarations["SignatureFixture.directOnly"].module == "MathFinLib.Standalone"
    assert not old.declarations["SignatureFixture.directOnly"].umbrella
    assert old.reexports["MathFinLib"] == {"MathFinLib.Visible"}
