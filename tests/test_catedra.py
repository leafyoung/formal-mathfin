"""The cátedra's catalogue fields keep their shapes, pinned statements stay pinned, and every
stated problem has a comparator config (docs/specs/2026-11-20-catedra-design.md)."""

from __future__ import annotations

import json
from pathlib import Path

import pytest

from tools.verify import blueprint_issues as bi
from tools.verify import catedra as c
from tools.verify import research_problems as rp


def test_catalogue_fields_hold():
    assert c.problems(rp.load()) == []


def _record(status="stated", pinned=None, referee=None, lean="MathFinLibFrontier.q"):
    ls = {"status": status, "needs": ["def:x"] if status == "blocked" else [], "lean": lean}
    if pinned:
        ls["pinned"] = pinned
    r = {"id": "MF-OP-999", "formalization": {"lean_statement": ls}, "review": {},
         "issue_number": 7, "sources": [], "statement": "Is q true?", "title": "The question",
         "mathematical_status": "solved" if status == "proved" else "open"}
    if referee:
        r["review"]["referee"] = referee
    return r


STATEMENT = "theorem MathFinLibFrontier.q (n : ℕ) :\n    n = n :="


def _tree(tmp_path, statement=STATEMENT, cfg=True):
    root, comp = tmp_path / "MathFinLibFrontier", tmp_path / "comparator"
    root.mkdir()
    comp.mkdir()
    (root / "Q.lean").write_text(f"module\n\n{statement} by\n  sorry\n")
    if cfg:
        (comp / "MF-OP-999.json").write_text(json.dumps(
            {"challenge_module": c.module_of((root / "Q.lean").relative_to(tmp_path)),
             "theorem_names": ["MathFinLibFrontier.q"]}))
    return root, comp


def _reviewed(path, text=STATEMENT, name="MathFinLibFrontier.q", verdict="faithful"):
    record = _record(pinned={"commit": "a" * 40, "pr": 1, "statement_sha256": c.statement_hash(text)},
                     lean=name)
    record["review"]["referee"] = {
        "verdict": verdict, "date": "2026-11-26",
        "comment": f"https://github.com/{bi.REPO}/issues/7#issuecomment-123",
        "target_sha256": c._target_hash(record, path, name)}
    return record


def test_a_changed_statement_breaks_its_pin(tmp_path, monkeypatch):
    monkeypatch.chdir(tmp_path)
    root, comp = _tree(tmp_path)
    r = _reviewed(root / "Q.lean")
    assert c.problems([r], root, comp) == []
    (root / "Q.lean").write_text("module\n\ntheorem MathFinLibFrontier.q (n : ℕ) :\n  n ≤ n := sorry\n")
    assert any("no longer matches" in e for e in c.problems([r], root, comp))
    # Changing the recorded pin as well does not carry the old verdict forward.
    r["formalization"]["lean_statement"]["pinned"]["statement_sha256"] = c.statement_hash(
        STATEMENT.replace("n = n", "n ≤ n"))
    assert any("target_sha256" in e for e in c.problems([r], root, comp))
    assert c.next_chair(r)[0] == "referee"


def test_shapes_and_missing_config(tmp_path, monkeypatch):
    monkeypatch.chdir(tmp_path)
    root, comp = _tree(tmp_path, cfg=False)
    root_rel, comp_rel = root.relative_to(tmp_path), comp.relative_to(tmp_path)
    bad = {
        "no comparator config": _record(),
        "attempts": dict(_record(), attempts={"referee": 1}),
        "review.referee": _record(referee={"verdict": "fine", "date": "2026-11-26", "comment": "u"}),
        "pinned, but": _record(status="blocked", lean=None, pinned={"commit": "0" * 40}),
        "`parked` needs": dict(_record(), parked={"date": "2026-12-09", "reason": "no route"}),
    }
    for fragment, rec in bad.items():
        errs = c.problems([rec], root_rel, comp_rel)
        assert any(fragment in e for e in errs), (fragment, errs)


def test_statement_pin_includes_the_type_after_a_let(tmp_path):
    statement = "theorem MathFinLibFrontier.q :\n  let x : ℕ := 1\n  x ≤ 2 :="
    root, _ = _tree(tmp_path, statement)
    path, original = c.declaration("MathFinLibFrontier.q", root)
    assert original == statement
    path.write_text(path.read_text().replace("x ≤ 2", "x = 2"))
    assert c.statement_hash(c.declaration("MathFinLibFrontier.q", root)[1]) != c.statement_hash(original)


def test_a_solved_record_keeps_its_comparator_and_sources(tmp_path):
    rec = _record(status="proved", lean=None)
    comp = tmp_path / "comparator"
    comp.mkdir()
    assert any("missing" in e for e in c.problems([rec], comparator=comp))
    prefix = "Catedra.MF_OP_999."
    cfg = {"challenge_module": prefix + "Challenge", "solution_module": prefix + "Solution",
           "theorem_names": ["q"], "permitted_axioms": ["propext"]}
    path = comp / "MF-OP-999.json"
    path.write_text(json.dumps(cfg))
    for suffix in ("Challenge", "Solution"):
        assert any(suffix in e for e in c.problems([rec], comparator=comp))
        module = c.module_path(prefix + suffix, tmp_path)
        module.parent.mkdir(parents=True, exist_ok=True)
        module.touch()
    challenge = c.module_path(cfg["challenge_module"], tmp_path)
    challenge.write_text("theorem q : True := by sorry\n")
    rec["formalization"]["lean_statement"]["archive_sha256"] = c.archive_hash(challenge, ["q"])
    # An archive without pre-proof evidence can be historical. The base gate distinguishes it.
    assert c.problems([rec], comparator=comp) == []
    reviewed = _reviewed(challenge, "theorem q : True :=", "q")
    rec["review"] = reviewed["review"]
    assert any("pinned" in e for e in c.problems([rec], comparator=comp))
    rec["formalization"]["lean_statement"]["pinned"] = reviewed["formalization"]["lean_statement"]["pinned"]
    assert c.problems([rec], comparator=comp) == []
    challenge.write_text("theorem q : False := by sorry\n")
    assert any("archive_sha256" in e for e in c.problems([rec], comparator=comp))
    original = rec["formalization"]["lean_statement"]["archive_sha256"]
    rec["formalization"]["lean_statement"]["archive_sha256"] = c.archive_hash(challenge, ["q"])
    assert any("target_sha256" in e for e in c.problems([rec], comparator=comp))
    rec["formalization"]["lean_statement"]["archive_sha256"] = original
    challenge.write_text("/-- The question. -/\ntheorem q : True := by sorry\n")
    assert c.problems([rec], comparator=comp) == []
    path.write_text(json.dumps(cfg | {"theorem_names": ["other"]}))
    assert any("archive_sha256" in e for e in c.problems([rec], comparator=comp))
    path.write_text(json.dumps(cfg | {"theorem_names": [], "permitted_axioms": ["sorryAx"]}))
    assert len(c.problems([rec], comparator=comp)) == 2


def _row(**kw):
    row = {"date": "2026-12-09", "chair": "referee", "model": None, "target": "MF-OP-999",
           "issue": None, "outcome": "verdict", "tokens": None, "link": None, "note": "a pass"}
    return row | kw


def test_next_chair_follows_the_life_of_a_problem(tmp_path, monkeypatch):
    monkeypatch.chdir(tmp_path)
    root, _ = _tree(tmp_path)
    reviewed = _reviewed(root / "Q.lean")
    pin = reviewed["formalization"]["lean_statement"]["pinned"]
    cases = [(_record(status="blocked", lean=None), "builder"),
             (_record(status="statable", lean=None), "formalizer"),
             (_record(), "referee"),
             (_record(pinned=pin), "referee"),
             (_reviewed(root / "Q.lean", verdict="not_faithful"), "formalizer"),
             (_record(referee=reviewed["review"]["referee"]), None),
             (reviewed, "prover"),
             (_record(status="not_a_proposition", lean=None), "prover"),
             (_record(status="proved", lean=None), None)]
    for rec, chair in cases:
        assert c.next_chair(rec)[0] == chair, (rec, c.next_chair(rec))


def test_the_referee_rounds_are_read_off_the_log(tmp_path, monkeypatch):
    monkeypatch.chdir(tmp_path)
    root, _ = _tree(tmp_path)
    rec = _reviewed(root / "Q.lean", verdict="not_faithful")
    log = [_row(), _row(outcome="nothing"), _row(target="MF-OP-998")]
    assert c.next_chair(rec, log)[0] == "formalizer"
    assert c.next_chair(rec, log + [_row(), _row()])[0] is None


def test_narrowing_requires_disclosure_and_a_changed_question_needs_review(tmp_path, monkeypatch):
    monkeypatch.chdir(tmp_path)
    root, _ = _tree(tmp_path)
    path = root / "Q.lean"
    rec = _reviewed(path, verdict="faithful_with_narrowing")
    assert c.next_chair(rec)[0] == "referee"
    scope = "Only for natural numbers."
    rec["review"]["referee"]["narrowing"] = scope
    rec["formalization"]["lean_statement"]["note"] = scope
    assert c.next_chair(rec)[0] == "referee"
    path.write_text(f"/-! {scope} -/\n" + path.read_text())
    assert c.next_chair(rec)[0] == "prover"
    rec["statement"] = "Is q false?"
    assert c.next_chair(rec)[0] == "referee"


def test_manual_proof_and_disproof_cannot_skip_review_or_pin(tmp_path, monkeypatch):
    monkeypatch.chdir(tmp_path)
    root, _ = _tree(tmp_path)
    rec = _reviewed(root / "Q.lean")
    monkeypatch.setattr(rp, "load", lambda: [rec])
    item = {"target": rec["id"], "issue": 7, "title": "q", "why": "chosen"}
    assert c.main(["status", rec["id"], "--chair", "disprover"]) == 0
    rec["formalization"]["lean_statement"].pop("pinned")
    for chair in ("prover", "disprover"):
        with pytest.raises(SystemExit):
            c.main(["status", rec["id"], "--chair", chair])
        with pytest.raises(ValueError, match="cannot assign"):
            c.brief(dict(item, chair=chair), "m")
        with pytest.raises(ValueError, match="catalogue id"):
            c.brief(dict(item, target="#7", chair=chair), "m")


def test_solution_requires_the_same_reviewed_pin_on_base(monkeypatch, tmp_path):
    root, _ = _tree(tmp_path)
    rec = _reviewed(root / "Q.lean")
    base = {"problems": [rec]}
    monkeypatch.setattr(c, "_at", lambda sha, path: json.dumps(base) if path == rp.PROBLEMS_JSON
                        else json.dumps(_row()))
    solved = json.loads(json.dumps(rec))
    solved["formalization"]["lean_statement"].update(status="proved", lean=None)
    solved["mathematical_status"] = "solved"

    def errors(log=None):
        return c.transition_problems([solved], [_row()] if log is None else log, "a" * 40)

    assert errors() == []
    assert any("append-only" in e for e in errors([]))
    assert any("next_action" in e for e in errors([_row(), _row()]))
    rec["formalization"]["lean_statement"].pop("pinned")
    assert any("on the base" in e for e in errors())
    base["problems"] = []
    assert any("on the base" in e for e in errors())
    base["problems"] = [json.loads(json.dumps(solved))]
    solved["formalization"]["lean_statement"]["archive_sha256"] = "b" * 64
    assert any("preserve" in e for e in errors())


def test_legacy_comment_neither_authorizes_proof_nor_transfers_to_another_target(
        tmp_path, monkeypatch):
    monkeypatch.chdir(tmp_path)
    root, _ = _tree(tmp_path)
    path = root / "Q.lean"
    rec = _reviewed(path)
    ref = rec["review"]["referee"]
    ref.pop("target_sha256")
    base = {rp.PROBLEMS_JSON: json.dumps({"problems": [rec]}), c.ATTEMPTS: "",
            Path("MathFinLibFrontier/Q.lean"): path.read_text()}
    monkeypatch.setattr(c, "_at", lambda sha, p: base[p])
    assert c.problems([rec]) == []
    assert c.transition_problems([rec], [], "b" * 40) == []
    assert c.next_chair(rec)[0] == "referee"
    ref["comment"] += "4"
    assert any("new reviews" in e for e in c.transition_problems([rec], [], "b" * 40))
    path.write_text("open scoped NewNotation\n" + path.read_text())
    ref["target_sha256"] = c._target_hash(rec, path, "MathFinLibFrontier.q")
    assert any("matching statement" in e for e in c.transition_problems([rec], [], "b" * 40))


def test_field_resolution_cannot_skip_the_lean_transition(monkeypatch):
    rec = _record(status="not_a_proposition", lean=None)
    base = json.dumps({"problems": [rec]})
    monkeypatch.setattr(c, "_at", lambda sha, p: base if p == rp.PROBLEMS_JSON else "")
    assert c.transition_problems([rec], [], "b" * 40) == []
    rec["mathematical_status"] = "resolution_reported"
    assert c.transition_problems([rec], [], "b" * 40) == []
    rec["mathematical_status"] = "solved"
    assert any("new solution" in e for e in c.transition_problems([rec], [], "b" * 40))


def test_a_question_that_asks_for_an_answer_goes_to_the_prover():
    rec = _record(status="not_a_proposition", lean=None)
    rec["formalization"]["lean_statement"]["needs"] = ["def:a", "def:b"]
    chair, why = c.next_chair(rec)
    assert chair == "prover" and "work it on paper" in why and "Builder builds def:a, def:b" in why
    assert "Builder" not in c.next_chair(_record(status="not_a_proposition", lean=None))[1]


def test_a_parked_record_has_no_chair():
    rec = dict(_record(status="not_a_proposition", lean=None),
               parked={"date": "2026-12-09", "reason": "no route", "comment": "u"})
    assert c.next_chair(rec) == (None, "parked 2026-12-09: no route")


def test_the_attempt_log_holds_and_counts():
    records = rp.load()
    log = c.load_attempts()
    assert c.attempt_problems(log, records) == []
    assert c.attempt_counts(log)["MF-OP-017"]["referee"] == 1
    assert not any("attempts" in r for r in records)


def test_attempt_rows_are_checked():
    recs = [_record()]
    recs[0]["issue_number"] = 7
    assert c.attempt_problems([_row(), _row(target="#12", issue=12, chair="formalizer",
                                            outcome="statement", model="claude-sonnet-5-5",
                                            tokens=10, link="https://example.org/x")], recs) == []
    bad = {"keys": {"date": "2026-12-09"},
           "date": _row(date="9 December"),
           "chairs are": _row(chair="reviewer"),
           "outcomes are": _row(outcome="proved"),
           "tokens": _row(tokens=-1),
           "link": _row(link="x"),
           "note": _row(note=" "),
           "neither a record id": _row(target="MF-OP-998"),
           "needs issue": _row(target="#12", issue=13),
           "is not the issue of": _row(issue=8)}
    for fragment, row in bad.items():
        errs = c.attempt_problems([row], recs)
        assert any(fragment in e for e in errs), (fragment, errs)


def _issue(number, *labels, body=""):
    return {"number": number, "title": f"issue {number}", "labels": [{"name": x} for x in labels],
            "body": body}


def test_a_ready_issue_gets_a_chair_or_a_reason():
    cases = [(_issue(1, "status:ready", "type:proof", "chair:referee"), "referee"),
             (_issue(2, "status:ready", "type:proof", body="Blueprint: thm:bare"), None),
             (_issue(3, "status:ready", "type:proof", body="Blueprint: thm:stated"), None),
             (_issue(9, "status:ready", "chair:builder", "chair:prover"), None),
             (_issue(4, "status:ready", "type:research"), None),
             (_issue(8, "status:ready", "type:research", "chair:prover"), "prover"),
             (_issue(5, "status:ready", "type:docs"), None),
             (_issue(6, "status:ready", "chair:builder", "type:docs"), "builder"),
             (_issue(7, "status:ready", "chair:poet"), None)]
    for issue, chair in cases:
        got, why = c.issue_chair(issue)
        assert got == chair and why, (issue["number"], got, why)


def test_next_lists_records_and_ready_issues(tmp_path, capsys):
    issues = [_issue(549, "status:ready", "type:research"),       # a record's own issue
              _issue(900, "status:ready", "type:research"),
              _issue(901, "status:ready", "type:refactor"),
              _issue(902, "status:ready", "type:proof"),
              _issue(903, "status:ready", "type:proof", "chair:prover")]
    f = tmp_path / "issues.json"
    f.write_text(json.dumps(issues))
    assert c.main(["next", "--issues", str(f)]) == 0
    out = capsys.readouterr().out
    assert "MF-OP-013" in out and "#900" in out and "#903" in out
    assert "#901" not in out and "#902" not in out and "#549" not in out
    assert "MF-OP-006" not in out                                 # solved: nothing to work
    summary = out.strip().splitlines()[-1]
    assert "work items" in summary and "none " in summary
    assert c.main(["pick", "--issues", str(f), "--target", "#902"]) == 3
    assert c.main(["pick", "--issues", str(f), "--target", "#903"]) == 0
    assert json.loads(capsys.readouterr().out)["chair"] == "prover"
    # every item gets a chair or a stated reason
    for line in out.strip().splitlines()[:-1]:
        assert line.rstrip().split("  ")[-1].strip()


def test_the_runner_picks_lean_work_least_attempted_first():
    records = rp.load()
    issues = [_issue(900, "status:ready", "type:proof"),
              _issue(901, "status:ready", "type:proof"),
              _issue(902, "status:ready", "type:research", "chair:prover"),
              _issue(904, "status:ready", "type:research", "chair:formalizer")]
    rows = [("#900", "a", "prover", "labelled"), ("#901", "b", "prover", "labelled"),
            ("#902", "c", "prover", "labelled"), ("#903", "d", None, "not chair work"),
            ("MF-OP-013", "boundary control", "prover", "on paper")]
    log = [c.log_row("prover", "m", "#900", 900, "nothing", "stopped",
                     obstruction="wrong type", next_action="generalize")]
    skip = c.paper_work(records, issues, bi.load_nodes(), bi.connector_names())
    assert "MF-OP-013" in skip and "#902" in skip and "#900" not in skip and "#904" not in skip
    assert c.pick(records, rows, log, ("prover",), skip=skip)["target"] == "#901"
    assert c.pick(records, rows, [], ("prover",), skip=skip)["target"] == "#900"
    assert c.pick(records, rows, [], ("formalizer",), skip=skip) is None
    # a named target is worked even when it is paper work
    item = c.pick(records, rows, [], ("prover",), target="MF-OP-013", skip=skip)
    assert item["issue"] == 549 and item["chair"] == "prover"


def test_the_brief_asks_for_the_report_and_the_comment():
    item = {"target": "#900", "issue": 900, "chair": "prover", "title": "a lemma",
            "why": "labelled"}
    with pytest.raises(ValueError, match="not assigned"):
        c.brief(item, "m", issues=[_issue(900, "status:ready", "type:proof")])
    text = c.brief(item, "claude-sonnet-5-5", issues=[_issue(900, "status:ready", "chair:prover")])
    assert "gh issue view 900" in text and str(c.REPORT) in text and str(c.COMMENT) in text
    assert "Prover chair, model: claude-sonnet-5-5." in text
    assert all(o in text for o in c.OUTCOMES)
    assert "On a library issue" in text and "catedra status" not in text
    rec = c.brief({"target": "MF-OP-999", "issue": 7, "chair": "formalizer", "title": "t",
                   "why": "statement"}, "m", records=[_record(status="statable", lean=None)])
    assert "catedra status MF-OP-999" in rec and "On a library issue" not in rec
    for chair in ("formalizer", "prover"):                     # the section the brief points at
        assert "## On a library issue" in Path(f".claude/agents/{chair}.md").read_text()


def test_later_chairs_get_recent_target_work_but_referee_is_blind(tmp_path, monkeypatch, capsys):
    monkeypatch.chdir(tmp_path)
    root, _ = _tree(tmp_path)
    path = root / "Q.lean"
    path.write_text("/-! Formalizer rationale -/\n" + path.read_text())
    rec = _reviewed(path)
    rec["sources"] = [{"role": "openness", "locator": "page 7", "finding": "source opinion"}]
    log = [_row(note="oldest"), _row(note="earlier"), _row(note="middle", target="#7", issue=7),
           _row(note="latest", obstruction="endpoint fails", next_action="try strict bounds"),
           _row(note="unrelated", target="#8", issue=8)]
    monkeypatch.setattr(rp, "load", lambda: [rec])
    monkeypatch.setattr(c, "load_attempts", lambda: log)
    item = {"target": rec["id"], "issue": 7, "title": "biased title", "why": "biased reason"}
    text = c.brief(dict(item, chair="prover"), "m", log)
    assert text.index("latest") < text.index("middle") < text.index("earlier")
    assert "endpoint fails" in text and "try strict bounds" in text
    assert "oldest" not in text and "unrelated" not in text
    assert c.main(["status", rec["id"]]) == 0
    assert json.loads(capsys.readouterr().out)["findings"][0]["note"] == "latest"
    assert c.main(["status", rec["id"], "--chair", "referee"]) == 0
    for view in (capsys.readouterr().out, c.brief(dict(item, chair="referee"), "m", log)):
        assert "page 7" in view and "MathFinLibFrontier.q" in view and "target_sha256" in view
        for forbidden in ("biased", "latest", "endpoint fails", "faithful", "source opinion",
                          "Formalizer rationale", "issuecomment", "gh issue view", "catedra status"):
            assert forbidden not in view


def test_standalone_referee_receives_sources_and_goal_not_issue_prose(tmp_path, monkeypatch):
    monkeypatch.chdir(tmp_path)
    _tree(tmp_path)
    issue = _issue(100, "status:ready", "chair:referee",
                   body="Blueprint: thm:test\nhttps://doi.org/10.1000/q\nThe previous reviewer said yes.")
    nodes = {"thm:test": bi.Node("thm:test", "q", "frontier", lean="MathFinLibFrontier.q")}
    monkeypatch.setattr(bi, "load_nodes", lambda: nodes)
    view = c.brief({"target": "#100", "issue": 100, "chair": "referee"},
                   "m", records=[], issues=[issue])
    assert "https://doi.org/10.1000/q" in view and "MathFinLibFrontier.q" in view
    assert "previous reviewer" not in view and "gh issue" not in view


def test_log_appends_a_checked_row(tmp_path, monkeypatch):
    monkeypatch.setattr(c, "ATTEMPTS", tmp_path / "attempts.jsonl")
    assert c.main(["log", "--chair", "prover", "--model", "claude-sonnet-5-5", "--target", "#900",
                   "--issue", "900", "--outcome", "proof", "--note", "proved it",
                   "--link", "https://github.com/x/y/pull/1", "--next-action", "review PR"]) == 0
    row = c.load_attempts(tmp_path / "attempts.jsonl")[0]
    assert row["target"] == "#900" and row["outcome"] == "proof" and row["tokens"] is None
    with pytest.raises(SystemExit):
        c.main(["log", "--chair", "prover", "--model", "m", "--target", "#900", "--issue", "901",
                "--outcome", "proof", "--note", "x", "--next-action", "review PR"])
    with pytest.raises(SystemExit):
        c.main(["log", "--chair", "prover", "--target", "#900", "--issue", "900",
                "--outcome", "partial", "--note", "tried induction", "--next-action", "review"])
    assert row["next_action"] == "review PR" and row["obstruction"] is None


def test_a_run_is_delivered_only_as_it_ended():
    usage = {"usage": {"input_tokens": 3, "output_tokens": 4, "cache_read_input_tokens": 10}}
    report = {"outcome": "proof", "note": " proved it ", "next_action": "review",
              "obstruction": None}
    done = c.ending({"subtype": "success", "is_error": False, **usage}, report)
    assert done == {**report, "note": "proved it", "tokens": 17, "keep": True}
    out = c.ending({"subtype": "error_max_turns", "is_error": True, "num_turns": 300}, None)
    assert out["outcome"] == "nothing" and not out["keep"] and "300 turns" in out["note"]
    for result, report in (({}, None),                                   # claude never ran
                           ({"subtype": "success", "is_error": False}, None),  # no report
                           ({"subtype": "error_during_execution", "is_error": True}, None),
                           ({}, report),
                           ({"subtype": "error_during_execution", "is_error": True}, report),
                           ({"subtype": "success"}, dict(report, outcome="solved")),
                           ({"subtype": "success"}, dict(report, note=" ")),
                           ({"subtype": "success"}, dict(report, next_action="x\nmore")),
                           ({"subtype": "success"}, dict(report, next_action="x" * 401)),
                           ({"subtype": "success"}, dict(report, outcome="gap"))):
        with pytest.raises(ValueError):
            c.ending(result, report)


def test_ending_reads_the_files(tmp_path, capsys):
    res, rep = tmp_path / "result.json", tmp_path / "report.json"
    res.write_text('{"subtype": "success", "is_error": false}')
    rep.write_text('{"outcome":"verdict","note":"faithful","obstruction":null,"next_action":"pin"}')
    assert c.main(["ending", str(res), "--report", str(rep)]) == 0
    assert json.loads(capsys.readouterr().out)["outcome"] == "verdict"
    res.write_text("")                                                   # a crash leaves nothing
    assert c.main(["ending", str(res), "--report", str(tmp_path / "none.json")]) == 1
    assert "not delivered" in capsys.readouterr().err
