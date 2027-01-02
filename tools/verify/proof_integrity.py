"""Audit the compiled library and its clients for unpermitted proof dependencies.

Run after `lake build`. The scope follows the Lake libraries, including leaf modules
outside their aggregate imports and the named comparator solutions. Challenge and
frontier statements have their own comparison boundary. Lean also re-elaborates files
with examples and files changed against an optional base, since the compiler discards
anonymous examples. Use `--source-mode all` to re-elaborate every scoped file.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from . import library
from .mathfinlib_index import strip_comments

REPO = Path(__file__).resolve().parents[2]
PROVED_ROOTS = ("MathFinLib", "MathFinLibExamples", "MathFinLibTest")
SOLUTION_ROOTS = ("Catedra", "Palomar")
EXAMPLE = re.compile(r"\bexample\b")
EXECUTABLE = "mathfinlib_proof_integrity"


def discover_sources(root: Path) -> list[Path]:
    """Return the file-based scope of the compiled audit."""
    sources = set(library.modules(aggregators=True, root=root))
    for name in PROVED_ROOTS:
        umbrella = Path(name + ".lean")
        if not (root / umbrella).is_file() or not (root / name).is_dir():
            raise ValueError(f"Missing source library {name}")
        sources.add(umbrella)
        if name != "MathFinLib":
            sources.update(path.relative_to(root) for path in (root / name).rglob("*.lean")
                           if not path.name.startswith("."))
    for name in SOLUTION_ROOTS:
        sources.update(path.relative_to(root) for path in (root / name).rglob("Solution.lean"))
    if len({library.module_name(path) for path in sources}) != len(sources):
        raise ValueError("Two proof sources resolve to the same Lean module name")
    return sorted(sources)


def select_sources(inputs: dict[Path, bytes], mode: str, changed: set[Path]) -> list[Path]:
    if mode == "none":
        return []
    if mode == "all":
        return list(inputs)
    return [path for path, content in inputs.items()
            if path in changed or EXAMPLE.search(strip_comments(content.decode("utf-8")))]


def changed_paths(root: Path, base: str) -> set[Path]:
    base = subprocess.check_output(
        ["git", "rev-parse", "--verify", "--end-of-options", f"{base}^{{commit}}"],
        cwd=root, text=True).strip()
    names = subprocess.check_output(
        ["git", "diff", "--name-only", "--no-renames", "--diff-filter=ACMT", "-z", base, "HEAD"],
        cwd=root)
    return {Path(os.fsdecode(name)) for name in names.split(b"\0") if name}


def lake_environment(root: Path) -> dict[str, str]:
    """The environment `lake env` sets, read once: loading the workspace costs seconds, and the
    source audit starts one process per file."""
    dump = "import json, os; print(json.dumps(dict(os.environ)))"
    return json.loads(subprocess.check_output(
        ["lake", "env", sys.executable, "-c", dump], cwd=root, text=True))


def run_backend(root: Path, path: Path, args: list[str], expected: dict, env: dict[str, str]) -> dict:
    path.unlink(missing_ok=True)
    binary = root / ".lake" / "build" / "bin" / EXECUTABLE
    run = subprocess.run([str(binary), *args], cwd=root, env=env, check=False)
    if not path.is_file():
        raise ValueError(f"Lean wrote no {expected['mode']} proof report (exit {run.returncode})")
    result = json.loads(path.read_text(encoding="utf-8"))
    if not isinstance(result, dict) or any(result.get(key) != value for key, value in expected.items()):
        raise ValueError(f"Lean returned a different {expected['mode']} proof scope")
    status = result.get("status")
    count = result.get("declarations_checked")
    violations = result.get("violations")
    if ((run.returncode, status) not in {(0, "passed"), (1, "failed")}
            or type(count) is not int or count < 0 or not isinstance(violations, list)
            or bool(violations) != (status == "failed")):
        raise ValueError(f"Lean returned inconsistent {expected['mode']} proof evidence")
    if expected["mode"] == "compiled":
        counts = result.get("module_counts")
        if (not isinstance(counts, dict) or set(counts) != set(expected["modules"])
                or not count or any(type(n) is not int or n < 0 for n in counts.values())
                or sum(counts.values()) != count):
            raise ValueError("Lean returned inconsistent counts for compiled modules")
    return result


def audit(root: Path, output: Path, *, revision: str | None, base: str | None, source_mode: str,
          shard: str = "1/1", jobs: int = 1) -> int:
    report: dict = {"schema": 1, "status": "error"}
    try:
        head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=root, text=True).strip()
        if revision is not None and head != revision:
            raise ValueError(f"Checked out revision {head}, expected {revision}")
        inputs = {path: (root / path).read_bytes() for path in discover_sources(root)}
        modules = [library.module_name(path) for path in inputs]
        changed = changed_paths(root, base) if base is not None else set()
        selected = select_sources(inputs, source_mode, changed)
        index, count = map(int, shard.split("/"))
        if not 1 <= index <= count or (count > 1 and (source_mode != "all" or count > len(selected))):
            raise ValueError("expected nonempty i/N shards of --source-mode all")
        selected = selected[index - 1::count]
        report.update({
            "revision": head,
            "toolchain_pin": (root / "lean-toolchain").read_text(encoding="utf-8").strip(),
            "manifest_sha256": hashlib.sha256((root / "lake-manifest.json").read_bytes()).hexdigest(),
            "source_sha256": {path.as_posix(): hashlib.sha256(data).hexdigest()
                              for path, data in inputs.items()},
            "source_mode": source_mode,
            "source_files": [path.as_posix() for path in selected],
            "source_audits": [],
        })
        subprocess.run(["lake", "build", EXECUTABLE], cwd=root, check=True)
        env = lake_environment(root)
        with tempfile.TemporaryDirectory(prefix="mathfin-proof-audit-") as directory:
            path = Path(directory) / "proof.json"
            report["compiled"] = run_backend(root, path, [str(path), *modules],
                                             {"mode": "compiled", "modules": modules}, env)

            def check(source: Path) -> dict:
                name, module = source.as_posix(), library.module_name(source)
                path = Path(directory) / f"{module}.json"
                return run_backend(root, path, ["--source", str(path), name, module],
                                   {"mode": "source", "source": name, "module": module}, env)

            # `map` keeps the order of `selected` and raises the first error a file met.
            with ThreadPoolExecutor(jobs) as pool:
                report["source_audits"].extend(pool.map(check, selected))
        compiled = report["compiled"]
        count = sum(result["declarations_checked"] for result in report["source_audits"])
        failed = compiled["status"] == "failed" or any(
            result["status"] == "failed" for result in report["source_audits"])
        report["status"] = "failed" if failed else "passed"
        print(f"Proof integrity {report['status']}: {compiled['declarations_checked']} compiled "
              f"declarations and {count} anonymous example declarations in {len(selected)} files.")
        return 1 if failed else 0
    except (OSError, ValueError, subprocess.SubprocessError) as error:
        report["error"] = str(error)
        print(f"Proof integrity could not finish: {error}", file=sys.stderr)
        return 2
    finally:
        output.parent.mkdir(parents=True, exist_ok=True)
        output.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--report", type=Path, required=True, help="output audit JSON")
    parser.add_argument("--revision", help="require this checked-out commit")
    parser.add_argument("--shard", default="1/1", help="source shard i/N of an all-source audit")
    parser.add_argument("--jobs", type=int, default=1,
                        help="source files to re-elaborate at once (about 1 GB of memory each)")
    parser.add_argument("--base", help="also re-elaborate scoped Lean files changed since this commit")
    parser.add_argument("--source-mode", choices=("examples", "all", "none"), default="examples",
                        help="re-elaborate example and changed sources, every source, or no sources")
    args = parser.parse_args()
    return audit(REPO, args.report.resolve(), revision=args.revision, base=args.base,
                 source_mode=args.source_mode, shard=args.shard, jobs=args.jobs)


if __name__ == "__main__":
    sys.exit(main())
