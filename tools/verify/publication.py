"""Checks for the release archive and content-based reconciliation of the Hub mirror."""

from __future__ import annotations

import hashlib
import json
import re
from pathlib import Path

from .migrate_mathfinlib import LEGACY_HUB_FILES, MOVES


def check_tag(tag: str, citation: str, revision: str, refs: dict[str, str]) -> bool:
    """True if the tag must be created. Never move a pre-existing tag."""
    if not re.fullmatch(r"v[0-9]+\.[0-9]+\.[0-9]+", tag):
        raise ValueError("expected a vX.Y.Z release tag")
    versions = [line for line in citation.splitlines() if line.startswith("version:")]
    if versions != [f'version: "{tag[1:]}"']:
        raise ValueError("the tag does not match the top-level version in CITATION.cff")
    name = f"refs/tags/{tag}"
    # ls-remote includes a peeled ^{} entry for annotated tags.
    target = refs.get(name + "^{}", refs.get(name))
    if target is not None and target != revision:
        raise ValueError("existing release tag points at a different revision")
    return target is None


def check_export(revision: str, assurance: Path, certificates: Path) -> None:
    """The large compressed export travels separately from the assurance manifest."""
    report = (assurance / "doppio.json").read_bytes()
    if report != (certificates / "doppio.json").read_bytes():
        raise ValueError("Doppio report differs from the one checked by release assurance")
    data = json.loads(report)
    if (data.get("revision") != revision or data.get("scope") != "landmarks"
            or data.get("status") != "passed"):
        raise ValueError("expected successful Doppio landmark evidence for the release revision")
    with (certificates / "doppio.ndjson.gz").open("rb") as f:
        if hashlib.file_digest(f, "sha256").hexdigest() != data["export"]["archive_sha256"]:
            raise ValueError("Doppio export digest mismatch")


def _matches(path: Path, oid: str) -> bool:
    # The Hub reports Git blob IDs for ordinary files and raw SHA-256 for LFS files.
    with path.open("rb") as f:
        if len(oid) == 64:
            return hashlib.file_digest(f, "sha256").hexdigest() == oid
        blob = hashlib.sha1(f"blob {path.stat().st_size}\0".encode(), usedforsecurity=False)
        return hashlib.file_digest(f, lambda: blob).hexdigest() == oid


def hub_changes(root: Path, remote: dict[str, str]) -> tuple[dict[str, Path], list[str]]:
    """Repair missing/changed files, deleting only paths owned by the source mirror."""
    files = {}
    for path in root.rglob("*"):
        if path.is_symlink():
            raise ValueError(f"unexpected symlink in Hub staging directory: {path}")
        if path.is_file():
            files[path.relative_to(root).as_posix()] = path
    if not {"README.md", "verification.json", "MathFinLib.lean"} <= files.keys():
        raise ValueError("incomplete Hub staging directory")
    changed = {name: path for name, path in files.items()
               if name not in remote or not _matches(path, remote[name])}
    legacy = next(old for old, new in MOVES.items() if new == "MathFinLib")
    removed = sorted(name for name in remote.keys() - files.keys()
                     if name in LEGACY_HUB_FILES or name == f"{legacy}.lean"
                     or name.startswith(f"{legacy}/")
                     or (name.startswith("MathFinLib/") and name.endswith(".lean")))
    return changed, removed
