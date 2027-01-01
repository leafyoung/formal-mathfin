"""Check the compiled public declarations against the exact base revision.

Generate each input with ``lake exe mathfinlib_index --public-api api-index.json``
and set ``MATHFINLIB_INDEX_REVISION`` to the commit that provided its compiled
library. An old declaration index may be used for a historical base with
``--legacy-base``. That path checks the names, modules and Lean hashes in the
old inventory. It cannot check the old binder modes, visibility or the
constructors and recursors that the old inventory did not record.

An intentional change is recorded in a TOML file passed with ``--changes``.
Each ``[[declaration]]`` entry has ``name``, ``before``, ``after`` and ``reason``.
The two sides list the defining module, exported kernel kind, canonical type
fingerprint and visibility (``umbrella`` or ``direct``). Use ``after = []``
for a removal. The gate prints both sides for each observed change. Each
``[[module]]`` entry documents removal of an import path with ``name``,
``base`` (the exact old source revision) and ``reason``. A ``[[reexport]]``
entry documents loss of a public route with ``module`` (the import used
by callers), ``dependency`` (the no-longer-exposed module), ``base`` and
``reason``. An equivalent transitive public route preserves compatibility.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
import json
from pathlib import Path
import tomllib

from .decl_index import DeclIndex


SCHEMA = "mathfinlib-public-api-v1"
LIBRARY = "MathFinLib"


@dataclass(frozen=True)
class Signature:
    module: str
    kind: str
    fingerprint: str
    umbrella: bool
    legacy_hash: str

    def transition_value(self) -> tuple[str, ...]:
        return (self.module, self.kind, self.fingerprint, "umbrella" if self.umbrella else "direct")


@dataclass(frozen=True)
class PublicAPI:
    revision: str
    toolchain: str
    modules: frozenset[str]
    reexports: dict[str, frozenset[str]]
    declarations: dict[str, Signature]


def _unique_keys(pairs: list[tuple[str, object]]) -> dict[str, object]:
    result: dict[str, object] = {}
    for key, value in pairs:
        if key in result:
            raise ValueError(f"duplicate index key {key!r}")
        result[key] = value
    return result


def load(path: Path, revision: str) -> PublicAPI:
    data = json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=_unique_keys)
    if data.get("schema") != SCHEMA or data.get("root") != LIBRARY:
        raise ValueError(f"{path} is not a {LIBRARY} {SCHEMA} inventory")
    if data.get("revision") != revision:
        raise ValueError(f"expected {path} at {revision}, got {data.get('revision')!r}")
    module_rows = data["modules"]
    modules = frozenset(module_rows)
    if (not isinstance(module_rows, list) or len(modules) != len(module_rows)
            or LIBRARY not in modules or any(
                not isinstance(module, str) or not (module == LIBRARY or module.startswith(f"{LIBRARY}."))
                for module in modules)):
        raise ValueError(f"invalid public module inventory in {path}")
    public_imports = data["reexports"]
    if public_imports.keys() != modules:
        raise ValueError(f"incomplete public import graph in {path}")
    reexports: dict[str, frozenset[str]] = {}
    for module, imports in public_imports.items():
        if not isinstance(imports, list) or module in imports or not modules.issuperset(imports):
            raise ValueError(f"invalid public imports for {module!r} in {path}")
        reexports[module] = frozenset(imports)
    signatures: dict[str, Signature] = {}
    for name, row in data["declarations"].items():
        module, kind, fingerprint = row["module"], row["kind"], row["fingerprint"]
        legacy_hash, umbrella = row["legacy_type_hash"], row["umbrella"]
        if (not name or module not in modules or not isinstance(kind, str) or not kind
                or not isinstance(fingerprint, str) or not fingerprint.isdecimal()
                or not isinstance(legacy_hash, str) or not legacy_hash.isdecimal()
                or not isinstance(umbrella, bool)):
            raise ValueError(f"invalid signature for {name!r} in {path}")
        signatures[name] = Signature(module, kind, fingerprint, umbrella, legacy_hash)
    if not signatures:
        raise ValueError(f"empty public declaration inventory in {path}")
    toolchain = data["toolchain"]
    if not isinstance(toolchain, str) or not toolchain:
        raise ValueError(f"missing toolchain in {path}")
    return PublicAPI(revision, toolchain, modules, reexports, signatures)


@dataclass(frozen=True)
class DeclarationChange:
    name: str
    before: tuple[str, ...]
    after: tuple[str, ...]


def changes(base: PublicAPI, head: PublicAPI) -> list[DeclarationChange]:
    result = []
    for name, old in sorted(base.declarations.items()):
        new = head.declarations.get(name)
        if new is None:
            result.append(DeclarationChange(name, old.transition_value(), ()))
        elif (old.transition_value()[:3] != new.transition_value()[:3]
              or (old.umbrella and not new.umbrella)):
            result.append(DeclarationChange(name, old.transition_value(), new.transition_value()))
    return result


def _public_modules(api: PublicAPI, source: str, through: frozenset[str]) -> set[str]:
    """Walk public edges, expanding only the specified intermediate modules."""
    result: set[str] = set()
    pending = list(api.reexports[source])
    while pending:
        target = pending.pop()
        if target in result:
            continue
        result.add(target)
        if target in through:
            pending.extend(api.reexports[target])
    return result


def lost_reexports(base: PublicAPI, head: PublicAPI) -> list[tuple[str, str]]:
    """Preserve reachability along the old public routes between surviving modules.

    It suffices to preserve each old direct edge by some public path. If an
    intermediate module disappears, check its next surviving public targets.
    """
    lost = []
    removed = base.modules - head.modules
    for module in sorted(base.modules & head.modules):
        expected = _public_modules(base, module, removed) & head.modules
        if expected <= head.reexports[module]:
            continue
        reachable = _public_modules(head, module, head.modules)
        lost.extend((module, target) for target in sorted(expected - reachable))
    return lost


def _reason(row: dict) -> str:
    return " ".join(row["reason"].split())


def _side(value: object, *, may_remove: bool = False) -> tuple[str, ...]:
    if may_remove and value == []:
        return ()
    if (not isinstance(value, list) or len(value) != 4
            or not all(isinstance(part, str) and part for part in value)
            or value[3] not in {"umbrella", "direct"}):
        raise ValueError("an API declaration side needs [module, kind, fingerprint, visibility]")
    return tuple(value)


def documented_changes(path: Path | None) -> tuple[dict[DeclarationChange, str], dict[tuple[str, ...], str]]:
    if path is None:
        return {}, {}
    data = tomllib.loads(path.read_text(encoding="utf-8"))
    if data.keys() - {"declaration", "module", "reexport"}:
        raise ValueError(f"unknown sections in {path}")
    declarations: dict[DeclarationChange, str] = {}
    for row in data.get("declaration", []):
        name, reason = row["name"], _reason(row)
        change = DeclarationChange(name, _side(row["before"]), _side(row["after"], may_remove=True))
        if (not isinstance(name, str) or not name or not reason or change in declarations
                or change.before == change.after):
            raise ValueError(f"invalid or duplicate documented API change for {name!r}")
        declarations[change] = reason
    imports: dict[tuple[str, ...], str] = {}
    for row in data.get("module", []):
        module, revision, reason = row["name"], row["base"], _reason(row)
        key = (module, revision)
        if not all(isinstance(field, str) and field for field in (*key, reason)) or key in imports:
            raise ValueError(f"invalid or duplicate documented API module removal for {module!r}")
        imports[key] = reason
    for row in data.get("reexport", []):
        module, dependency, revision = row["module"], row["dependency"], row["base"]
        key, reason = (module, dependency, revision), _reason(row)
        if not all(isinstance(field, str) and field for field in (*key, reason)) or key in imports:
            raise ValueError(f"invalid or duplicate documented public route for {module!r} to {dependency!r}")
        imports[key] = reason
    return declarations, imports


def compare(base: PublicAPI, head: PublicAPI, path: Path | None) -> int:
    permitted, permitted_imports = documented_changes(path)
    differences = changes(base, head)
    removed_modules = sorted(base.modules - head.modules)
    added = len(head.declarations.keys() - base.declarations.keys())
    added_modules = len(head.modules - base.modules)
    print("## Public API compatibility\n")
    print(f"Compared `{base.revision}` with `{head.revision}`. "
          f"{len(base.declarations)} prior public declarations, {added} added. "
          f"{len(base.modules)} prior import paths, {added_modules} added.")
    if base.toolchain != head.toolchain:
        print(f"Compared canonical signatures across Lean {base.toolchain} and {head.toolchain}.")
    failures = 0
    for change in differences:
        reason = permitted.get(change)
        status = f"Documented ({reason})" if reason else "Undocumented"
        print(f"\n- {status}: `{change.name}`\n"
              f"  - `before = {json.dumps(change.before, ensure_ascii=False)}`\n"
              f"  - `after = {json.dumps(change.after, ensure_ascii=False)}`")
        failures += reason is None
    for name in removed_modules:
        reason = permitted_imports.get((name, base.revision))
        status = f"Documented ({reason})" if reason else "Undocumented"
        print(f"\n- {status} import removal: `{name}` (base `{base.revision}`)")
        failures += reason is None
    for source, target in lost_reexports(base, head):
        reason = permitted_imports.get((source, target, base.revision))
        status = f"Documented ({reason})" if reason else "Undocumented"
        print(f"\n- {status} public re-export loss: `{source}` → `{target}` (base `{base.revision}`)")
        failures += reason is None
    if failures:
        print(f"\n{failures} undocumented public API change(s).")
    else:
        print("\nPublic API compatibility check passed.")
    return int(failures > 0)


def compare_legacy(path: Path, revision: str, head: PublicAPI) -> int:
    base = DeclIndex.load(path)
    base.require_revision(revision)
    if base.toolchain != head.toolchain:
        raise ValueError("legacy expression hashes require the same Lean version at both revisions")
    public = {name: decl for name, decl in base.decls.items() if not decl.private}
    if not public:
        raise ValueError(f"empty historical public declaration index in {path}")
    print("## Public API compatibility with a historical index\n")
    print(f"Compared {len(public)} public declaration-index entries from `{revision}`. "
          "Historical coverage is limited to known names, modules and Lean expression hashes. "
          "The old index has no binder-mode, export-visibility or generated-constructor inventory.\n")
    failures = 0
    for name, old in sorted(public.items()):
        current = head.declarations.get(name)
        if current is None:
            print(f"- Missing public declaration `{name}` from `{old.module}`")
        elif current.module != old.module:
            print(f"- Moved `{name}` from `{old.module}` to `{current.module}`")
        elif current.legacy_hash != old.type_hash:
            print(f"- Changed Lean expression hash for `{name}`")
        else:
            continue
        failures += 1
    return int(failures > 0)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("base", type=Path)
    parser.add_argument("head", type=Path)
    parser.add_argument("--base-revision", required=True)
    parser.add_argument("--head-revision", required=True)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--changes", type=Path, help="exact, documented API transitions in TOML")
    modes.add_argument("--legacy-base", action="store_true", help="compare against a historical decl-index")
    args = parser.parse_args(argv)
    try:
        head = load(args.head, args.head_revision)
        if args.legacy_base:
            return compare_legacy(args.base, args.base_revision, head)
        return compare(load(args.base, args.base_revision), head, args.changes)
    except (AttributeError, KeyError, OSError, TypeError, ValueError) as exc:
        print(f"Public API check could not run: {exc}")
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
