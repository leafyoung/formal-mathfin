"""Export a shared proof closure from a built checkout and check it with pinned Doppio.

Run from the root after `lake build MathFinLib`. Replay a downloaded pair with
`python3 -m tools.verify.doppio --replay DIRECTORY` at its built revision. The
isolated controls need only the pinned toolchain, not the built library.
"""
from __future__ import annotations

import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import resource
import shutil
import subprocess
import sys
import tempfile
import time
from urllib.request import urlopen

from . import library
from .landmarks import LANDMARKS, load_landmarks

COMMIT = "83734e6c1ea9fd9afcfa489e7d4fb64cebf7ac47"
SHA256 = "ad803a392c206e5ace44983dac0fac5e2b6b59371b280e47b41e69c58fa17bfa"
BINARY = {"commit": COMMIT, "sha256": SHA256,
          "url": f"https://raw.githubusercontent.com/leanprover/doppio/{COMMIT}/checker/bin/doppio"}
METADATA = {"lean": {"version": "4.36.0", "githash": "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"},
            "exporter": {"name": "lean4export", "version": "3.1.0"}, "format": {"version": "3.1.0"}}
ALLOWED = ("propext", "Classical.choice", "Quot.sound")
PILOT = {
    "MathFinLib.noArbitrage_iff_exists_isEMM": "MathFinLib.Pricing.FTAP.DalangMortonWillinger",
    "MathFinLib.Contracts.BlackScholes.price_europeanCall_eq_bsCallPrice_of_isPricingMeasure":
        "MathFinLib.Models.BlackScholes.Completeness",
    "MathFinLib.FilteredIto.itoProcess_martingale":
        "MathFinLib.Probability.Brownian.Ito.Filtered.ItoIntegralProcess",
}
SCOPES = ("pilot", "landmarks", "library")
SCRIPT = Path("scripts/doppio.lean")
FIXTURE = Path("tests/fixtures/DoppioControls.lean")
ARCHIVE = "doppio.ndjson.gz"
REPORT = "doppio.json"
MAX_EXPORT = 4 << 30
MAX_ARCHIVE = 2 << 30


def digest(path: Path) -> str:
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def request(scope: str, sources: list[Path]) -> dict:
    if scope == "pilot":
        modules, targets = list(PILOT.values()), list(PILOT)
    elif scope == "landmarks":
        modules = ["MathFinLib"]
        names = (n for row in load_landmarks(required=True) for n in [row["decl"], *row.get("also", [])])
        targets = list(dict.fromkeys([*PILOT, *names]))
    elif scope == "library":
        modules, targets = [library.module_name(p) for p in sources], []
    else:
        raise ValueError(f"unknown scope: {scope}")
    return {"modules": modules, "targets": targets, "wholeLibrary": scope == "library"}


def install_checker(path: Path, binary: Path | None) -> None:
    with (binary.open("rb") if binary else urlopen(BINARY["url"], timeout=30)) as src:
        data = src.read((8 << 20) + 1)
    if hashlib.sha256(data).hexdigest() != SHA256:
        raise ValueError("Doppio binary digest mismatch")
    path.write_bytes(data)
    path.chmod(0o500)


def run(command: list[str], seconds: int, *, output: Path | None = None) -> dict:
    """Keep large exports off the heap. GNU timeout signals the entire command group."""
    def limit() -> None:
        cap = MAX_EXPORT if output else 64 << 20
        resource.setrlimit(resource.RLIMIT_FSIZE, (cap, cap))
        resource.setrlimit(resource.RLIMIT_CORE, (0, 0))

    start = time.monotonic()
    with (output.open("xb") if output else tempfile.TemporaryFile()) as out, tempfile.TemporaryFile() as err:
        with subprocess.Popen(["timeout", "--kill-after=10s", str(seconds), *command],
                              stdin=subprocess.DEVNULL, stdout=out, stderr=err, preexec_fn=limit) as p:
            _, status, usage = os.wait4(p.pid, 0)
            p.returncode = os.waitstatus_to_exitcode(status)
        err.seek(0)
        out.seek(0)
        return {"exit": p.returncode, "seconds": round(time.monotonic() - start, 3),
                "peak_rss_kib": usage.ru_maxrss, "stderr": err.read(4096).decode(errors="replace"),
                "stdout": "" if output else out.read().decode()}


def require_success(result: dict, stage: str) -> None:
    if result["exit"] or result["stderr"]:
        raise ValueError(f"{stage} failed ({result['exit']}): {result['stderr']} {result['stdout'][:1000]}")


def require_verdict(result: dict, expected: int) -> None:
    if (result["exit"] != expected or result["stderr"] or
            result["stdout"].strip() != f"verdict {expected}"):
        raise ValueError(f"expected Doppio verdict {expected}, got {result}")


def check_coverage(data: dict, req: dict) -> None:
    rows = data["targets"]
    names = [row["name"] for row in rows]
    if (not names or len(set(names)) != len(names) or data["constants"] < len(names)
            or (not req["wholeLibrary"] and names != req["targets"])):
        raise ValueError("incomplete or different theorem scope")
    modules = set(req["modules"]) if req["wholeLibrary"] else None
    for row in rows:
        name, module = row["name"], row["module"]
        if not name or not row["type_hash"] or not row["proof_hash"]:
            raise ValueError("missing declaration identity")
        if name in PILOT and module != PILOT[name]:
            raise ValueError(f"wrong defining module for {name}")
        if modules is not None and module not in modules:
            raise ValueError(f"out-of-scope declaration: {name}")
    if not isinstance(data["axioms"], list) or set(data["axioms"]) - set(ALLOWED):
        raise ValueError("unpermitted axiom in export closure")


def check_header(path: Path) -> None:
    with path.open("rb") as f:
        if json.loads(f.readline(4096)) != {"meta": METADATA}:
            raise ValueError("wrong Lean or export version")


def controls(work: Path, checker: Path) -> dict:
    """Run both gates, even when one is expected to reject the fixture."""
    compiled = run(["lean", "-j", "2", "-R", str(FIXTURE.parent), "-o",
                    str(work / "DoppioControls.olean"), str(FIXTURE)], 60)
    require_success(compiled, "control compilation")
    spec = work / "controls.json"
    lean = ["env", f"LEAN_PATH={work}", "lean", "-j", "2", "--run", str(SCRIPT), str(spec)]
    names = ["DoppioControls.other", "DoppioControls.valid"]
    results = {}
    for label, targets, verdict, reason in [
        ("valid", names, 0, None),
        ("sorry", ["DoppioControls.hole"], 2, "unexpected axiom: sorryAx"),
        ("empty", names, 0, "requested theorem missing from export"),
        ("missing", [*names, "DoppioControls.hole"], 0, "requested theorem missing from export"),
        ("wrong_statement", names, 0, "wrong statement: DoppioControls.valid"),
        ("incorrect", names, 1, "wrong proof: DoppioControls.valid"),
    ]:
        req = {"modules": ["DoppioControls"], "targets": targets, "wholeLibrary": False}
        spec.write_text(json.dumps(req))
        path = work / f"{label}.ndjson"
        if label in {"valid", "sorry"}:
            require_success(run([*lean, "export"], 60, output=path), f"{label} export")
        else:
            lines = (work / "valid.ndjson").read_bytes().splitlines(keepends=True)
            if label == "empty":
                lines = lines[:1]
            elif label != "missing":
                # The last theorem is `valid`. Substitute a different, well-typed
                # statement/proof pair, or use its type as its proof (ill-typed).
                thms = [r["thm"] for line in lines if "thm" in (r := json.loads(line))]
                last = thms[-1]
                if label == "wrong_statement":
                    last.update(type=thms[-2]["type"], value=thms[-2]["value"])
                else:
                    last["value"] = last["type"]
                lines[-1] = (json.dumps({"thm": last}, separators=(",", ":")) + "\n").encode()
            path.write_bytes(b"".join(lines))
        check_header(path)
        result = run([*lean, "check", str(path)], 60)
        if reason is None:
            require_success(result, "valid control")
            check_coverage(json.loads(result["stdout"]), req)
        elif result["exit"] != 1 or reason not in result["stdout"] + result["stderr"]:
            raise ValueError(f"{label} control did not fail for {reason}: {result}")
        observed = run([str(checker), str(path)], 30)
        require_verdict(observed, verdict)
        results[label] = {"sha256": digest(path), "statement_check": reason or "passed", "verdict": verdict}
    return results


def unpack(archive: Path, path: Path, export: dict) -> None:
    size = export["bytes"]
    if not 0 < size <= MAX_EXPORT or archive.stat().st_size >= MAX_ARCHIVE:
        raise ValueError("invalid export size")
    if digest(archive) != export["archive_sha256"]:
        raise ValueError("archive digest mismatch")
    with gzip.open(archive, "rb") as src, path.open("xb") as dst:
        while block := src.read(1 << 20):
            if dst.tell() + len(block) > size:
                raise ValueError("export exceeds certified length")
            dst.write(block)
    if path.stat().st_size != size or digest(path) != export["sha256"]:
        raise ValueError("raw export length or digest mismatch")


def pack(path: Path, archive: Path) -> None:
    with path.open("rb") as src, gzip.GzipFile(archive, "xb", compresslevel=1, mtime=0) as dst:
        shutil.copyfileobj(src, dst, 1 << 20)
    if archive.stat().st_size >= MAX_ARCHIVE:
        raise ValueError("compressed export exceeds release asset limit")


def certify(work: Path, checker: Path, directory: Path, scope: str, revision: str | None,
            previous: dict | None, report: dict) -> None:
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()
    if revision is not None and head != revision:
        raise ValueError(f"expected {revision}, checked out {head}")
    sources = [library.UMBRELLA, *library.modules(aggregators=True)]
    req = request(scope, sources)
    inputs = [Path(p) for p in ("lean-toolchain", "lakefile.lean", "lake-manifest.json",
                                "tools/verify/doppio.py", "tools/verify/library.py", "tools/verify/landmarks.py")]
    if scope == "landmarks":
        inputs.append(LANDMARKS)
    report.update(revision=head, scope=scope, metadata=METADATA, allowed_axioms=list(ALLOWED),
                  inputs={str(p): digest(p) for p in [*inputs, SCRIPT, FIXTURE, *sources]},
                  comparison="Lean Expr.eqv on exported type and proof after LeanExport metadata normalization")
    spec = work / "request.json"
    spec.write_text(json.dumps(req))
    lean = ["lake", "env", "lean", "-j", "2", "--run", str(SCRIPT), str(spec)]
    path, archive = work / "doppio.ndjson", directory / ARCHIVE
    if previous is None:
        print(f"Exporting {scope} with shared dependencies", flush=True)
        report["exporter"] = run([*lean, "export"], 1800, output=path)
        require_success(report["exporter"], "export")
    else:
        for key in ("schema", "revision", "scope", "metadata", "inputs", "binary", "controls",
                    "allowed_axioms", "comparison"):
            if previous[key] != report[key]:
                raise ValueError(f"certificate {key} mismatch")
        require_verdict(previous["checker"], 0)
        unpack(archive, path, previous["export"])
    check_header(path)
    raw = digest(path)
    report["export"] = {"bytes": path.stat().st_size, "sha256": raw}
    print(f"Checking {path.stat().st_size} bytes against compiled declarations", flush=True)
    statement = run([*lean, "check", str(path)], 1800)
    report["statement_check"] = statement
    require_success(statement, "statement and closure check")
    coverage = json.loads(statement.pop("stdout"))
    check_coverage(coverage, req)
    report["coverage"] = coverage
    modules = {row["module"] for row in coverage["targets"]}
    if not modules <= {library.module_name(p) for p in sources}:
        raise ValueError("theorem outside MathFinLib source inventory")
    oleans = [Path(".lake/build/lib/lean") / library.module_path(m).with_suffix(".olean") for m in sorted(modules)]
    report["olean_sha256"] = {str(p): digest(p) for o in oleans for p in
                              (o, Path(f"{o}.server"), Path(f"{o}.private")) if p == o or p.exists()}
    if previous is not None and previous["coverage"] != coverage:
        raise ValueError("certificate proof coverage mismatch")
    if digest(path) != raw or digest(checker) != SHA256:
        raise ValueError("export or binary changed before replay")
    print(f"Doppio: {len(coverage['targets'])} targets, {coverage['constants']} constants", flush=True)
    report["checker"] = run([str(checker), str(path)], 600)
    require_verdict(report["checker"], 0)
    if digest(path) != raw:
        raise ValueError("export changed during replay")
    if previous is None:
        pack(path, archive)
        report["export"].update(archive=ARCHIVE, archive_sha256=digest(archive))
    else:
        # Regenerate the full closure as well: matching roots alone would not
        # detect substituting a different definition under a referenced name.
        path.unlink()
        require_success(run([*lean, "export"], 1800, output=path), "re-export")
        if digest(path) != raw:
            raise ValueError("re-export from the built revision differs from the certified proof closure")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--scope", choices=SCOPES, help="default: landmarks; replay uses the recorded scope")
    parser.add_argument("--revision", help="require this checked-out commit")
    parser.add_argument("--binary", type=Path, help="use a local copy of the pinned binary")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--controls-only", action="store_true")
    mode.add_argument("--replay", type=Path, metavar="DIRECTORY")
    mode.add_argument("--output", type=Path, default=Path("doppio-certificates"), help="new directory")
    args = parser.parse_args()
    directory = args.replay or args.output
    create = not args.replay and not args.controls_only
    report = {"schema": 1, "binary": BINARY, "status": "failed"}
    if create:
        directory.mkdir(parents=True, exist_ok=False)
    try:
        previous = None
        if args.replay:
            previous = json.loads((directory / REPORT).read_text())
            if previous["status"] != "passed":
                raise ValueError("not a passing certificate")
        scope = args.scope or (previous["scope"] if previous else "landmarks")
        with tempfile.TemporaryDirectory(prefix="doppio-") as tmp:
            work = Path(tmp)
            checker = work / "doppio"
            install_checker(checker, args.binary)
            report["controls"] = controls(work, checker)
            print("Doppio controls passed:", ", ".join(report["controls"]), flush=True)
            if not args.controls_only:
                certify(work, checker, directory, scope, args.revision, previous, report)
                report["status"] = "passed"
                print(f"Doppio passed: {report['revision']} ({scope})")
        return 0
    except (OSError, ValueError, KeyError, TypeError, EOFError, subprocess.SubprocessError) as error:
        report["error"] = str(error)
        print(f"Doppio certification failed: {error}", file=sys.stderr)
        return 1
    finally:
        if create:
            (directory / REPORT).write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")


if __name__ == "__main__":
    sys.exit(main())
