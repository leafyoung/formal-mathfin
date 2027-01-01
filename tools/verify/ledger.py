"""Input-bound benchmark verification receipts (stdlib; Lean only for verify).

    python3 -m tools.verify.ledger status [--strict]
    python3 -m tools.verify.ledger plan --strict --scope stale --shards 4
    python3 -m tools.verify.ledger verify --exec --stale --shard 1/4 --fragment part.json
    python3 -m tools.verify.ledger merge-fragments --expected plan.json part*.json

Status retains a read-only comparison with historical hashes during migration.
Verification and fragment handling always require v2. A receipt is evidence of a
specific check, not a signature: CI must authenticate its producer separately.
"""

from __future__ import annotations

import argparse
import datetime as dt
import hashlib
import json
import math
import os
import re
import socket
import statistics
import subprocess
import sys
import tempfile
import time
from functools import cached_property
from pathlib import Path

from . import library
from .ledger_merge import unique_object
from .mathfinlib_index import strip_comments

REPO = Path(__file__).resolve().parents[2]
LEDGER_PATH = REPO / "verification_ledger.json"
BENCH_DIR = REPO / "benchmarks"
PIN_FILES = ("lean-toolchain", "lake-manifest.json", "lakefile.lean")
VERIFIER_FILES = ("tools/verify/ledger.py", "tools/verify/library.py", "tools/verify/ledger_merge.py",
                  "MathFinLibTools/ProofIntegrity.lean")
CHECKER = "mathfinlib_proof_integrity"
ALLOWED = ["propext", "Classical.choice", "Quot.sound"]
POLICY = {
    "mode": "snippet", "axiom_collector": "Lean.collectAxioms", "allowed_axioms": ALLOWED,
    "options": {"autoImplicit": False, "relaxedAutoImplicit": False,
                "Elab.async": False, "internal.cmdlineSnapshots": False},
}
DAEMON_HOST = "127.0.0.1"
DAEMON_PORT = 7878

# Only for reconstructing historical hashes. Never remove a pin from a new receipt.
PIN_EXCLUDED_PACKAGES = frozenset({"LeanArchitect", "Hammer", "Duper", "auto", "«premise-selection»"})


def _pin_bytes(path: Path) -> bytes:
    data = path.read_bytes()
    if path.name != "lake-manifest.json":
        return data
    manifest = json.loads(data)
    manifest["packages"] = [p for p in manifest.get("packages", [])
                            if p.get("name") not in PIN_EXCLUDED_PACKAGES]
    return json.dumps(manifest, sort_keys=True).encode()


def _sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _digest(value) -> str:
    return _sha(json.dumps(value, sort_keys=True, allow_nan=False).encode())


def module_digest(text: str) -> str:
    """Historical module digest; v2 uses exact bytes, including whitespace in literals."""
    if "#guard_msgs" in text:
        return _sha(text.encode("utf-8"))
    code = strip_comments(text, keep_columns=True)
    return _sha("\n".join(line.rstrip() for line in code.splitlines() if line.strip()).encode())


def _project(name: str) -> bool:
    return name == "MathFinLib" or name.startswith("MathFinLib.")


def _roots(code: str) -> list[str]:
    roots = library.imports(code)
    for name in roots:
        if name.partition(".")[0] not in {"MathFinLib", "Mathlib", "BrownianMotion", "Architect",
                                          "Lean", "Std", "Init"}:
            raise ValueError(f"unresolved benchmark dependency {name}")
    return [name for name in roots if _project(name)]


class InputHasher:
    """One immutable checkout snapshot per classification, never reused across a build."""

    def __init__(self) -> None:
        self._modules: dict[tuple[str, bool], tuple[str, list[str]]] = {}

    @cached_property
    def legacy_pins(self) -> str:
        return "".join(_sha(_pin_bytes(REPO / p)) for p in ("lean-toolchain", "lake-manifest.json"))

    @cached_property
    def environment(self) -> dict:
        return {
            "schema": 2,
            "toolchain": (REPO / "lean-toolchain").read_text().strip().split(":v")[-1],
            "pins": _digest({p: _sha((REPO / p).read_bytes()) for p in PIN_FILES}),
            "verifier": _digest({"policy": POLICY,
                                 "files": {p: _sha((REPO / p).read_bytes()) for p in VERIFIER_FILES}}),
        }

    def closure(self, code: str, *, legacy: bool = False) -> dict[str, str]:
        seen: dict[str, str] = {}
        frontier = _roots(code)
        while frontier:
            name = frontier.pop()
            if name in seen:
                continue
            key = name, legacy
            if key not in self._modules:
                path = library.module_path(name, REPO)
                if legacy:
                    text = path.read_text(encoding="utf-8")
                    digest = module_digest(text)
                else:
                    data = path.read_bytes()
                    text, digest = data.decode(), _sha(data)
                self._modules[key] = digest, _roots(text)
            seen[name], imports = self._modules[key]
            frontier.extend(imports)
        return seen

    def legacy_hash(self, code: str) -> str:
        return _digest({"code": code, "modules": sorted(self.closure(code, legacy=True).items()),
                        "pins": self.legacy_pins})

    def inputs(self, fname: str, tid: str, code: str) -> dict:
        inputs = {**self.environment, "id": tid, "benchmark_file": fname,
                  "snippet": _sha(code.encode()), "dependencies": _digest(self.closure(code))}
        return {**inputs, "input_hash": _digest(inputs)}


def _read(path: Path) -> dict:
    value = json.loads(path.read_bytes(), object_pairs_hook=unique_object)
    if not isinstance(value, dict):
        raise ValueError(f"{path}: expected a JSON object")
    return value


def _write(path: Path, value: dict) -> None:
    file = tempfile.NamedTemporaryFile(dir=path.parent, mode="w", encoding="utf-8", delete=False)
    tmp = Path(file.name)
    try:
        with file:
            json.dump(value, file, indent=2, ensure_ascii=False, allow_nan=False, sort_keys=True)
            file.write("\n")
        # The container and the host consuming its fragment need not share a uid.
        tmp.chmod(0o644)
        tmp.replace(path)
    finally:
        tmp.unlink(missing_ok=True)


def iter_entries():
    ids = set()
    for path in sorted(BENCH_DIR.glob("*.json")):
        data = json.loads(path.read_bytes(), object_pairs_hook=unique_object)
        for theorem in data["theorems"] if isinstance(data, dict) else data:
            tid = theorem["id"]
            if not isinstance(tid, str) or not tid or tid in ids:
                raise ValueError(f"invalid or duplicate benchmark id: {tid!r}")
            ids.add(tid)
            yield path.name, theorem
    if not ids:
        raise ValueError("empty benchmark inventory")


def load_ledger() -> dict:
    if not LEDGER_PATH.is_file():
        return {"_meta": {"description": "benchmark verification ledger; see tools/verify/ledger.py"},
                "entries": {}}
    ledger = _read(LEDGER_PATH)
    if not isinstance(ledger.get("entries"), dict):
        raise ValueError("invalid verification ledger")
    return ledger


def save_ledger(ledger: dict) -> None:
    _write(LEDGER_PATH, ledger)


def _duration(row) -> float | None:
    value = row.get("elapsed_s") if isinstance(row, dict) else None
    if type(value) in (int, float) and 0 < value <= sys.float_info.max:
        return value
    return None


def _hex(value, n=64) -> bool:
    return isinstance(value, str) and len(value) == n and re.fullmatch("[a-f0-9]+", value) is not None


def _audit_valid(audit: dict) -> bool:
    if not isinstance(audit, dict) or set(audit) != {"declarations_checked", "anonymous", "axioms"}:
        return False
    count, anon, axioms = audit["declarations_checked"], audit["anonymous"], audit["axioms"]
    return (type(count) is int and count > 0 and type(anon) is int and 0 <= anon <= count
            and isinstance(axioms, list) and all(a in ALLOWED for a in axioms)
            and len(set(axioms)) == len(axioms))


def _valid(row, inputs: dict) -> bool:
    if not isinstance(row, dict) or set(row) != inputs.keys() | {
        "status", "verified_at_commit", "date", "elapsed_s", "checker_hash", "compiled_hash",
        "build_hash", "audit", "receipt_hash",
    }:
        return False
    try:
        date = dt.date.fromisoformat(row["date"])
    except (TypeError, ValueError):
        return False
    return (row["status"] == "passed" and row["date"] == date.isoformat()
            and _duration(row) is not None and _hex(row["verified_at_commit"], 40)
            and _hex(row["checker_hash"]) and _hex(row["compiled_hash"]) and _audit_valid(row["audit"])
            and all(row[k] == v and type(row[k]) is type(v) for k, v in inputs.items())
            and row["build_hash"] == _digest([inputs["input_hash"], row["checker_hash"], row["compiled_hash"]])
            and row["receipt_hash"] == _digest({k: v for k, v in row.items() if k != "receipt_hash"}))


def _legacy(row) -> bool:
    return isinstance(row, dict) and "input_hash" in row and row.keys() <= {
        "benchmark_file", "input_hash", "date", "verified_at_commit", "elapsed_s", "pin_rebased_from"}


def classify(hasher: InputHasher, ledger: dict, *, strict: bool = False):
    """Return fresh/stale/missing lists of (filename, id, code, hash) for host callers."""
    fresh, stale, missing = [], [], []
    for fname, theorem in iter_entries():
        tid, code = theorem["id"], theorem["code"]["lean"]
        row = ledger["entries"].get(tid)
        if not strict and _legacy(row):
            digest = hasher.legacy_hash(code)
            bucket = fresh if row["input_hash"] == digest else stale
        else:
            inputs = hasher.inputs(fname, tid, code)
            digest = inputs["input_hash"]
            if row is None or _legacy(row):
                bucket = missing
            else:
                bucket = fresh if _valid(row, inputs) else stale
        bucket.append((fname, tid, code, digest))
    return fresh, stale, missing


def _shards(ids, entries: dict, count: int) -> list[list[str]]:
    """Longest processing time first; use median history for unknown durations."""
    if count < 1:
        raise ValueError("shard count must be positive")
    weights = {tid: _duration(entries.get(tid)) for tid in ids}
    known = [w for w in weights.values() if w is not None]
    fallback = statistics.median(known) if known else 1
    loads = [0.0] * count
    shards: list[list[str]] = [[] for _ in loads]
    for tid in sorted(weights, key=lambda k: (-(weights[k] or fallback), k)):
        index = min(range(count), key=loads.__getitem__)
        shards[index].append(tid)
        loads[index] += weights[tid] or fallback
    return shards


def _plan(ledger: dict, scope: str, count: int, strict: bool = True) -> tuple[dict, dict]:
    fresh, stale, missing = classify(InputHasher(), ledger, strict=strict)
    selected = stale + missing
    if scope == "all":
        selected.extend(fresh)
    targets = {item[1]: item for item in selected}
    entries = ledger["entries"]
    plan = {
        "strict": strict, "scope": scope, "total": len(fresh) + len(stale) + len(missing),
        "fresh": len(fresh), "stale": len(stale), "missing": len(missing),
        "legacy": sum(_legacy(entries.get(item[1])) for group in (fresh, stale, missing) for item in group),
        "selected": len(targets), "expected": sorted(targets), "shards": _shards(targets, entries, count),
        "inputs": {tid: item[3] for tid, item in targets.items()},
    }
    return plan, targets


def cmd_status(args) -> int:
    ledger = load_ledger()
    fresh, stale, missing = classify(InputHasher(), ledger, strict=args.strict)
    print(f"fresh: {len(fresh)}  stale: {len(stale)}  missing: {len(missing)}")
    legacy = sum(_legacy(ledger["entries"].get(item[1])) for group in (fresh, stale, missing) for item in group)
    if legacy:
        treatment = "missing v2 evidence" if args.strict else "historical hashes only; use --strict for v2"
        print(f"legacy: {legacy} ({treatment})")
    for label, items in (("STALE", stale), ("MISSING", missing)):
        for fname, tid, _, _ in items:
            print(f"  {label:8} {fname:32} {tid}")
    return int(bool(stale or missing))


def daemon_check(code: str, timeout: float) -> dict:
    """Advisory check for draft_gates; the daemon cannot attest to a build."""
    with socket.create_connection((DAEMON_HOST, DAEMON_PORT), timeout=30) as conn:
        conn.settimeout(timeout)
        conn.sendall(code.encode("utf-8"))
        conn.shutdown(socket.SHUT_WR)
        chunks = []
        while data := conn.recv(65536):
            chunks.append(data)
    return json.loads(b"".join(chunks))


def _file_hash(path: Path) -> str:
    with path.open("rb") as file:
        return hashlib.file_digest(file, "sha256").hexdigest()


def _compiled(report: dict, code: str, closure: dict, cache: dict) -> str:
    modules, artifacts = report.get("modules"), report.get("artifacts")
    if (not isinstance(modules, list) or not all(isinstance(m, str) for m in modules)
            or not isinstance(artifacts, dict) or len(artifacts) != len(modules)
            or set(modules) != artifacts.keys() or {m for m in modules if _project(m)} != closure.keys()
            or not set(library.imports(code)) <= artifacts.keys()):
        raise ValueError("compiled imports disagree with source closure")
    # Mathlib is shared by thousands of imports. Read each artifact once per checked
    # build, including private data and interpreter code, never just its .hash sidecar.
    hashes = []
    for name in modules:
        raw = artifacts[name]
        if not isinstance(raw, str) or not raw.endswith(".olean"):
            raise ValueError(f"invalid compiled path for {name}")
        if name not in cache:
            olean = REPO / raw
            if _project(name):
                expected = REPO / ".lake/build/lib/lean" / library.module_path(name).with_suffix(".olean")
                if olean.resolve() != expected.resolve():
                    raise ValueError(f"unexpected compiled dependency for {name}")
            parts = {"olean": _file_hash(olean)}
            for suffix in (".olean.private", ".olean.server", ".ir", ".ir.sig"):
                part = olean.with_suffix(suffix)
                if part.is_file():
                    parts[suffix] = _file_hash(part)
            cache[name] = raw, _digest([name, parts])
        previous, digest = cache[name]
        if raw != previous:
            raise ValueError(f"compiled dependency moved within the build: {name}")
        hashes.append(digest)
    return _digest(hashes)


def _check_report(report: dict, source: Path, inputs: dict) -> dict:
    expected = {**POLICY, "toolchain": inputs["toolchain"], "source": str(source),
                "status": "passed", "violations": []}
    audit = {key: report.get(key) for key in ("declarations_checked", "anonymous", "axioms")}
    if any(report.get(k) != v for k, v in expected.items()) or not _audit_valid(audit):
        raise ValueError("missing or inconsistent snippet audit")
    return audit


def _verify_local(items: list, head: str, timeout: float) -> dict:
    # One freshness gate per job, not per snippet. No ambient search path or REPL cache.
    env = os.environ.copy()
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT"):
        env.pop(key, None)
    upstream = {f"+{m}:olean" for _, _, code, _ in items for m in library.imports(code)
                if m.partition(".")[0] in {"Mathlib", "BrownianMotion", "Architect"}}
    subprocess.run(["lake", "--rehash", "--no-build", "build", "MathFinLib", *sorted(upstream)],
                   cwd=REPO, env=env, check=True)
    subprocess.run(["lake", "--rehash", "build", CHECKER], cwd=REPO, env=env, check=True)
    binary = REPO / ".lake/build/bin" / CHECKER
    executable = _file_hash(binary)
    hasher = InputHasher()
    cache, rows = {}, {}
    with tempfile.TemporaryDirectory(prefix="ledger-") as directory:
        source, report = Path(directory) / "LedgerSnippet.lean", Path(directory) / "result.json"
        for i, (fname, tid, code, digest) in enumerate(items, 1):
            inputs = hasher.inputs(fname, tid, code)
            if inputs["input_hash"] != digest:
                raise ValueError(f"{tid}: build checkout does not match plan")
            source.write_text(code, encoding="utf-8")
            report.unlink(missing_ok=True)
            start = time.monotonic()
            print(f"[{i}/{len(items)}] checking {tid}", flush=True)
            subprocess.run(["lake", "env", binary, "--snippet", report, source],
                           cwd=REPO, env=env, timeout=timeout, check=True)
            elapsed = time.monotonic() - start
            result = _read(report)
            audit = _check_report(result, source, inputs)
            compiled = _compiled(result, code, hasher.closure(code), cache)
            row = {**inputs, "status": "passed", "verified_at_commit": head,
                   "date": dt.date.today().isoformat(), "elapsed_s": elapsed, "audit": audit,
                   "checker_hash": executable, "compiled_hash": compiled,
                   "build_hash": _digest([digest, executable, compiled])}
            rows[tid] = {**row, "receipt_hash": _digest(row)}
    return rows


def _verify_container(items: list, head: str, timeout: float) -> dict:
    compose = ["docker", "compose", "-f", "docker/docker-compose.yml"]
    if subprocess.check_output([*compose, "ps", "--status", "running", "--quiet", "lean-repl"], cwd=REPO):
        raise ValueError("stop lean-repl before using the shared build volume")
    # The verify service mounts the ledger read-only and has no Git checkout. Pass the
    # host selection and revision; independently compare its build inputs on both sides.
    with tempfile.TemporaryDirectory(dir=REPO / "MathFinLib", prefix=".ledger-") as directory:
        output = Path(directory) / "rows.json"
        subprocess.run([*compose, "run", "--rm", "--no-deps", "--pull", "never", "-T", "--entrypoint",
                        "python3", "verify", "-c",
                        "import json,sys; from pathlib import Path; "
                        "from tools.verify.ledger import _write, _verify_local; "
                        "_write(Path(sys.argv[1]), _verify_local(*json.load(sys.stdin)))",
                        output.relative_to(REPO)], cwd=REPO, check=True,
                       input=json.dumps([items, head, timeout]), text=True)
        return _read(output)


def _parse_shard(spec: str) -> tuple[int, int]:
    try:
        raw_index, raw_count = spec.split("/", 1)
        index, count = int(raw_index), int(raw_count)
    except ValueError:
        raise ValueError(f"--shard expects 'i/N', got {spec!r}") from None
    if not (1 <= index <= count):
        raise ValueError(f"--shard index out of range: {spec!r}")
    return index - 1, count


def _validate(rows: dict, targets: dict) -> None:
    if rows.keys() != targets.keys():
        raise ValueError(f"inventory mismatch: missing {sorted(targets.keys() - rows.keys())}, "
                         f"unexpected {sorted(rows.keys() - targets.keys())}")
    hasher = InputHasher()
    for tid, (fname, _, code, digest) in targets.items():
        inputs = hasher.inputs(fname, tid, code)
        if digest != inputs["input_hash"] or not _valid(rows[tid], inputs):
            raise ValueError(f"{tid}: stale or malformed verification receipt")


def _publish(ledger: dict, rows: dict, output: Path | None) -> None:
    if output:
        if output.resolve() == LEDGER_PATH.resolve():
            raise ValueError("fragment output cannot replace the ledger")
        _write(output, rows)
    elif rows:
        ledger["entries"].update(rows)
        save_ledger(ledger)


def cmd_verify(args) -> int:
    if args.limit < 0 or args.timeout <= 0 or not math.isfinite(args.timeout):
        raise ValueError("invalid verification limit or timeout")
    index, count = _parse_shard(args.shard)
    ledger = load_ledger()
    plan, targets = _plan(ledger, args.scope, count, args.strict)
    ids = plan["shards"][index]
    if args.limit:
        ids = ids[:args.limit]
    rows = {}
    if ids:
        head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=REPO, text=True).strip()
        rows = args.checker([targets[tid] for tid in ids], head, args.timeout)
        ledger = load_ledger()
        current, targets = _plan(ledger, args.scope, count, args.strict)
        if current != plan:
            raise ValueError("inventory or inputs changed while checking snippets")
        _validate(rows, {tid: targets[tid] for tid in ids})
    _publish(ledger, rows, args.fragment)
    print(f"verified {len(rows)} entries")
    return 0


def cmd_merge_fragments(args) -> int:
    ledger = load_ledger()
    plan, targets = _plan(ledger, args.scope, len(args.fragments), args.strict)
    if args.expected and _digest(_read(args.expected)) != _digest(plan):
        raise ValueError("expected plan disagrees with current inventory, inputs or shard count")
    rows = {}
    for index, path in enumerate(args.fragments):
        fragment = _read(path)
        if rows.keys() & fragment.keys():
            raise ValueError(f"{path}: duplicate fragment rows")
        if args.expected and fragment.keys() != set(plan["shards"][index]):
            raise ValueError(f"{path}: wrong shard inventory")
        rows.update(fragment)
    _validate(rows, targets)
    _publish(ledger, rows, args.output)
    print(f"merged {len(rows)} rows from {len(args.fragments)} fragment(s)")
    return 0


def _adopt(ledger: dict, sources: list[dict]) -> tuple[dict, int]:
    """Restore exact v2 receipts, never rewrite an old proof under a new hash."""
    hasher = InputHasher()
    _, stale, missing = classify(hasher, ledger, strict=True)
    rows = {}
    for fname, tid, code, _ in stale + missing:
        inputs = hasher.inputs(fname, tid, code)
        for source in sources:
            if _valid(source.get(tid), inputs):
                rows[tid] = source[tid]
                break
    return rows, len(stale) + len(missing) - len(rows)


def cmd_adopt(args) -> int:
    ledger = load_ledger()
    sources = []
    for rev in args.revs:
        data = subprocess.check_output(["git", "show", "--end-of-options", f"{rev}:{LEDGER_PATH.name}"], cwd=REPO)
        sources.append(json.loads(data, object_pairs_hook=unique_object)["entries"])
    rows, remaining = _adopt(ledger, sources)
    _publish(ledger, rows, None)
    print(f"adopted: {len(rows)}  still need verification: {remaining}")
    return 0


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)
    status = sub.add_parser("status", help="fresh/stale/missing report (exit 1 if not all fresh)")
    plan = sub.add_parser("plan", help="JSON inventory and shard assignments")
    plan.add_argument("--shards", type=int, default=1)
    verify = sub.add_parser("verify", help="audit snippets against a current Lake build")
    selection = verify.add_mutually_exclusive_group()
    for scope in ("stale", "all"):
        selection.add_argument(f"--{scope}", dest="scope", action="store_const", const=scope)
    verify.set_defaults(scope="stale")
    checker = _verify_local if os.environ.get("LEDGER_EXEC_LOCAL") == "1" else _verify_container
    verify.add_argument("--exec", dest="checker", action="store_const", const=checker, default=checker,
                        help="stateless compiled checker (default and only backend)")
    verify.add_argument("--limit", type=int, default=0)
    verify.add_argument("--timeout", type=float, default=1800.0, help="per-entry timeout in seconds")
    verify.add_argument("--shard", default="1/1", help="i/N (1-based)")
    verify.add_argument("--fragment", type=Path, help="write a fragment instead of changing the ledger")
    merge = sub.add_parser("merge-fragments", help="validate complete coverage before publishing")
    merge.add_argument("fragments", type=Path, nargs="+")
    merge.add_argument("--expected", type=Path, help="plan JSON; supply one fragment per shard in order")
    merge.add_argument("--output", type=Path, help="write a merged fragment instead of changing the ledger")
    for command in (merge, plan):
        command.add_argument("--scope", choices=("all", "stale"), default="stale")
    for command in (status, plan, verify, merge):
        command.add_argument("--strict", action="store_true", default=command in (verify, merge),
                             help="require v2 receipts (always in force for verification and merge)")
    adopt = sub.add_parser("adopt", help="recover exact current v2 receipts after a merge")
    adopt.add_argument("revs", nargs="+")
    args = parser.parse_args(argv)
    try:
        if args.command == "status":
            return cmd_status(args)
        if args.command == "plan":
            result, _ = _plan(load_ledger(), args.scope, args.shards, args.strict)
            print(json.dumps(result, sort_keys=True))
            return 0
        if args.command == "merge-fragments":
            return cmd_merge_fragments(args)
        if args.command == "adopt":
            return cmd_adopt(args)
        return cmd_verify(args)
    except (OSError, ValueError, KeyError, subprocess.SubprocessError) as exc:
        print(f"ledger: {exc}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
