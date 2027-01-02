"""Publication must not combine revisions or mistake a matching card for a matching tree."""

import gzip
import hashlib
import json
from pathlib import Path

import pytest

from tools.verify.publication import check_export, check_tag, hub_changes

SHA = "a" * 40
OTHER = "b" * 40
TAG = "v1.2.3"
REF = "refs/tags/" + TAG
CITATION = 'version: "1.2.3"\n'


def test_release_peels_annotated_tags_and_never_moves_a_tag() -> None:
    assert check_tag(TAG, CITATION, SHA, {REF + "0": OTHER})
    assert not check_tag(TAG, CITATION, SHA, {REF: SHA})
    assert not check_tag(TAG, CITATION, SHA, {REF: OTHER, REF + "^{}": SHA})
    for refs in ({REF: OTHER}, {REF: SHA, REF + "^{}": OTHER}):
        with pytest.raises(ValueError, match="different revision"):
            check_tag(TAG, CITATION, SHA, refs)


@pytest.mark.parametrize(("tag", "citation"), [
    (TAG + "\n", CITATION), ("v1.2.3-rc1", CITATION), (TAG, 'version: "1x2x3"'),
    (TAG, "preferred-citation:\n  " + CITATION), (TAG, CITATION + 'version: "1.2.4"\n'),
])
def test_only_the_exact_top_level_citation_version_is_releasable(tag: str, citation: str) -> None:
    with pytest.raises(ValueError):
        check_tag(tag, citation, SHA, {})


def test_export_must_match_assured_bytes_and_scope(tmp_path: Path) -> None:
    certificates = tmp_path / "certificates"
    certificates.mkdir()
    archive = certificates / "doppio.ndjson.gz"
    content = gzip.compress(b'{"name":"A"}\n', mtime=0)
    archive.write_bytes(content)
    data = {"revision": SHA, "scope": "landmarks", "status": "passed",
            "export": {"archive_sha256": hashlib.sha256(content).hexdigest()}}
    report = tmp_path / "doppio.json"
    export_report = certificates / report.name
    report.write_text(json.dumps(data))
    export_report.write_bytes(report.read_bytes())
    check_export(SHA, tmp_path, certificates)
    archive.write_bytes(content[:-1])
    with pytest.raises(ValueError, match="digest mismatch"):
        check_export(SHA, tmp_path, certificates)
    archive.write_bytes(content)
    export_report.write_text(json.dumps(data, indent=2))
    with pytest.raises(ValueError, match="report differs"):
        check_export(SHA, tmp_path, certificates)
    for change in ({"revision": OTHER}, {"scope": "sample"}, {"status": "failed"}):
        report.write_text(json.dumps(data | change))
        export_report.write_bytes(report.read_bytes())
        with pytest.raises(ValueError, match="landmark evidence"):
            check_export(SHA, tmp_path, certificates)


def test_matching_card_does_not_mask_missing_modified_or_stale_hub_files(tmp_path: Path) -> None:
    module = "MathFinLib/Prices.lean"
    data = {"README.md": b"card", "MathFinLib.lean": b"root", module: b"source",
            "verification.json": b"{}", "mathfinlib-theorems.jsonl": b"dataset"}
    for name, content in data.items():
        path = tmp_path / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(content)
    remote = {name: hashlib.sha1(b"blob %d\0" % len(content) + content, usedforsecurity=False).hexdigest()
              for name, content in data.items()}
    remote["mathfinlib-theorems.jsonl"] = hashlib.sha256(b"dataset").hexdigest()
    remote[".gitattributes"] = OTHER
    assert hub_changes(tmp_path, remote) == ({}, [])
    del remote["verification.json"]
    remote[module] = OTHER
    remote["mathfinlib-theorems.jsonl"] = hashlib.sha256(b"wrong").hexdigest()
    remote["MathFinLib/Deleted.lean"] = OTHER
    changed, removed = hub_changes(tmp_path, remote)
    assert changed == {name: tmp_path / name for name in
                       (module, "verification.json", "mathfinlib-theorems.jsonl")}
    assert removed == ["MathFinLib/Deleted.lean"]


def test_incomplete_staging_cannot_delete_remote_lean_files(tmp_path: Path) -> None:
    with pytest.raises(ValueError, match="incomplete"):
        hub_changes(tmp_path, {"MathFinLib/Prices.lean": OTHER})
