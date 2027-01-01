"""Fast certificate checks. Each actual certification also runs the Lean/Doppio controls."""
import json
from pathlib import Path

import pytest

from tools.verify import doppio


def test_landmarks_share_one_scope_including_companions_and_pilot(tmp_path, monkeypatch):
    monkeypatch.chdir(tmp_path)
    Path("docs").mkdir()
    Path("docs/landmarks.toml").write_text("""
[[landmark]]
decl = "Lib.one"
title = "One"
summary = "First"
scope = "Finite"
also = ["Lib.two", "Lib.three"]
[[landmark]]
decl = "Lib.two"
title = "Two"
summary = "Second"
scope = "Finite"
also = ["Lib.three"]
""")
    names = doppio.request("landmarks", [])["targets"]
    assert set(names) == {*doppio.PILOT, "Lib.one", "Lib.two", "Lib.three"}
    assert len(names) == len(set(names))


def test_nonempty_success_does_not_cover_a_missing_target():
    def row(name):
        return {"name": name, "module": "M", "type_hash": "37", "proof_hash": "41"}

    req = {"targets": ["A", "B"], "wholeLibrary": False}
    for names in ([], ["A"], ["A", "A"], ["A", "C"]):
        with pytest.raises(ValueError, match="theorem scope"):
            doppio.check_coverage({"targets": list(map(row, names)), "constants": 50, "axioms": []}, req)
    with pytest.raises(ValueError, match="unpermitted axiom"):
        doppio.check_coverage({"targets": [row("A"), row("B")], "constants": 50,
                               "axioms": ["propext", "Upstream.postulate"]}, req)


@pytest.mark.parametrize(("status", "out", "err"), [
    (1, "verdict 0", ""), (124, "verdict 0", ""), (0, "verdict 2", ""),
    (0, "", ""), (0, "verdict 0\nverdict 0", ""), (0, "verdict 0", "truncated"),
])
def test_checker_requires_one_clean_consistent_verdict(status, out, err):
    with pytest.raises(ValueError, match="verdict"):
        doppio.require_verdict({"exit": status, "stdout": out, "stderr": err}, 0)


def test_corrupt_checker_is_not_installed(tmp_path):
    src, dest = tmp_path / "input", tmp_path / "checker"
    src.write_bytes(b"not the pinned binary")
    with pytest.raises(ValueError, match="digest mismatch"):
        doppio.install_checker(dest, src)
    assert not dest.exists()


def test_archive_replay_checks_compressed_and_raw_bytes_and_expansion_limit(tmp_path):
    raw, archive = tmp_path / "raw", tmp_path / doppio.ARCHIVE
    raw.write_bytes(b"a" * 8192)
    doppio.pack(raw, archive)
    export = {"archive_sha256": doppio.digest(archive), "sha256": doppio.digest(raw), "bytes": raw.stat().st_size}
    doppio.unpack(archive, tmp_path / "out", export)
    assert (tmp_path / "out").read_bytes() == raw.read_bytes()
    with pytest.raises(ValueError, match="exceeds certified length"):
        doppio.unpack(archive, tmp_path / "too-long", dict(export, bytes=5))
    with pytest.raises(ValueError, match="raw export"):
        doppio.unpack(archive, tmp_path / "wrong-export", dict(export, sha256="0" * 64))
    with archive.open("ab") as f:
        f.write(b"unaccounted bytes")
    with pytest.raises(ValueError, match="archive digest"):
        doppio.unpack(archive, tmp_path / "tampered", export)


def test_same_version_unpinned_lean_build_is_rejected(tmp_path):
    path = tmp_path / "export.ndjson"
    meta = {**doppio.METADATA, "lean": dict(doppio.METADATA["lean"], githash="0" * 40)}
    path.write_text(json.dumps({"meta": meta}) + "\n")
    with pytest.raises(ValueError, match="Lean or export"):
        doppio.check_header(path)
