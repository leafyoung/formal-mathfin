"""One issue on one of GitHub's machines, from its words to a draft pull request whose own build is green.

    statement -> a reader compares it with the issue, before any proof is paid for
    work      -> the same session proves it and finishes the change
    gates     -> every fault at once, over the library the agent compiled
    draft     -> the pull request's build judges it on another machine, while the reader reads the result

In CI the reader judges before publication. A clean runner opens the draft and a red build can go back to a
fresh session, within the same budget. No transcript crosses that boundary. Only a person can merge.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

from tools.verify import automation
from tools.verify import blueprint_issues as bi
from tools.verify.decl_index import DeclIndex
from . import client, gates, land, pick, solve, verifier, workspace
from .records import SOURCE, derived

CHECKS, READINGS, MOVES = 8, 5, 3
CLAIM = "working on this one now. i'll write here if i get stuck."
DRAFT = "scratch/Statement.lean"
STATEMENT = f"""This first turn ends with step 1. Look at what the library has and plan the proof, so that the statement is one you
can prove, and name the tagged object of the library that will join it to the map. Then leave the definitions and
statements you will deliver in {DRAFT}, compiled, with `sorry` for each proof and above each a sentence that says it
in words. If the issue's claim is false as written, state and prove the counterexample there, and beside it the
theorem you propose instead. Write no REPORT.md yet and end the turn. A reader compares the statement with the issue
at once, and you go on in this same session."""
GO = """A reader who saw only the issue and your statement says this about it. Test each point, and correct the statement
where the reader is right. Then go on with steps 2 to 4, to the end.

"""
QUESTION = """An agent is about to prove what an issue of MathFinLib asks. Its Lean statements are below. They compile, and
each `sorry` stands for a proof to come. Decide one thing before that work is paid for: whether proofs of exactly these
statements would deliver the issue. Read the definitions they use in the sources. Do not review style or placement.

Reconstruct each statement in words with every hypothesis. Look for an added assumption, a narrower range, a conclusion
that holds trivially, hypotheses that contradict one another, a definition that does not mean what its name says, a
statement that is false, and a requested item that is missing.

claim: what would be proved, in your words. delivers: all, part or none of what the issue asks. gaps: each requested item
that is missing, weaker or false as stated, with what would close it. A natural formalization of an informal phrase is no
gap. overstated: each sentence beside a statement that says more than the statement.

The issue:
"""
BUILD = """The pull request's own build failed on GitHub. Fix the cause and update REPORT.md. If the cause is GitHub's machine
and not your change, change nothing and end the turn: the build then runs once more.

"""


def say(text: str) -> None:
    print(time.strftime("%H:%M"), text, flush=True)


def write_token() -> dict[str, str]:
    """The operator's token, for the claim, the branch and the draft. Every other call uses the job's own."""
    return dict(os.environ, GH_TOKEN=os.environ["PUSH_TOKEN"])


# --- The machine -----------------------------------------------------------------------------------------------------

TOOL = """#!/bin/sh
exec timeout 900 /lean/bin/{0} "$@"
"""
SHELL = """#!/bin/bash
umask 0
export PATH=/slot:/lean/bin:$PATH HOME=/root
exec bash -c "$1"
"""
GATES = """#!/bin/sh
exec python3 -I -B /solver/tools/solver/preview.py {0}
"""


def room(root: Path, state: dict) -> None:
    """The agent's container, over its checkout and the compiled library. Its own run of the gates reads the rules from here."""
    shutil.copyfile(solve.HERE / "records.py", root / "tools/records.py")
    solve.write(root / "tools/job.json", json.dumps({k: state[k] for k in ("issue", "labels", "base", "context")}))
    if subprocess.run(["docker", "start", state["container"]], capture_output=True, timeout=120).returncode == 0:
        return
    solve.write(root / "slot/shell", SHELL, 0o755)
    for tool in ("lake", "lean"):
        solve.write(root / "slot" / tool, TOOL.format(tool), 0o755)
    solve.write(root / "slot/gates", GATES.format(root / "tools"), 0o755)
    src = root / "src"
    gates.box(state["container"], f"{src}:{src}", *(f"{p}:{p}:ro" for p in (src / ".git", root / "tools", state["context"])),
              f"{root / 'slot'}:/slot:ro", f"{workspace.REPO / 'tools'}:/solver/tools:ro")


# --- GitHub ----------------------------------------------------------------------------------------------------------

def choose(number: int | None) -> int:
    """The issue somebody named, or the best free one the solver has not tried before."""
    for issue, _ in pick.free(number):
        if number is not None:
            return issue.number
        said = json.loads(subprocess.check_output(
            ["gh", "issue", "view", str(issue.number), "--repo", bi.REPO, "--json", "comments"], timeout=120))["comments"]
        if not any(c["body"].strip() == CLAIM for c in said):
            return issue.number
    raise SystemExit("No issue is left that is free, ready and untried")


def claim(number: int) -> None:
    """Tell people that the issue is being worked on, once, from the operator's account."""
    raw = json.loads(subprocess.check_output(
        ["gh", "issue", "view", str(number), "--repo", bi.REPO, "--json", "comments"], timeout=120))
    if not any(c["author"]["login"] == pick.MAINTAINER and c["body"].strip() == CLAIM for c in raw["comments"]):
        subprocess.run(["gh", "issue", "comment", str(number), "--repo", bi.REPO, "--body", CLAIM], check=True,
                       stdout=subprocess.DEVNULL, timeout=120, env=write_token())


def clashes(tree: Path) -> bool:
    """Whether the commit conflicts with main as it is now. GitHub builds no pull request that does."""
    subprocess.run(["git", "fetch", "--quiet", f"https://github.com/{bi.REPO}.git", "main"], cwd=tree, check=True, timeout=600)
    done = subprocess.run(["git", "merge-tree", "--write-tree", "HEAD", "FETCH_HEAD"], cwd=tree, capture_output=True,
                          timeout=300)
    if done.returncode not in (0, 1):
        raise RuntimeError(done.stderr.decode()[-300:])
    return done.returncode == 1


def follow(root: Path, state: dict) -> None:
    """Put the change on a main that holds what it clashes with, once that main has been built."""
    for _ in range(40):
        if (base := land.newest()) != state["base"]:
            break
        time.sleep(60)
    else:
        raise RuntimeError("Main holds a conflicting change, and no build of it has passed yet")
    subprocess.run(["docker", "rm", "-f", state["container"]], capture_output=True, timeout=120)
    land.move(root, state, base)


def draft(root: Path, state: dict) -> str:
    """Push the change as one commit, and open the draft or bring it up to date. The commit that GitHub now builds."""
    tree = root / "pull"
    sha = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=tree, timeout=30).decode().strip()
    return _push(root, state, tree, sha, *land.words(root, state))


def _push(root: Path, state: dict, tree: Path, sha: str, title: str, body: str) -> str:
    if run_id := os.environ.get("GITHUB_RUN_ID"):
        body += f"\n\n[Solver run](https://github.com/{bi.REPO}/actions/runs/{run_id})"
    env = write_token()
    ref = f"refs/heads/{state['branch']}"
    # The first push creates the branch. Only replace a revision this run published itself.
    subprocess.run(["git", "-c", "credential.helper=!gh auth git-credential", "push", "--quiet",
                    f"--force-with-lease={ref}:{state.get('published_head', '')}",
                    f"https://github.com/{bi.REPO}.git", f"{sha}:{ref}"], cwd=tree, check=True,
                   timeout=600, env=env)
    solve.save(root, state, published_head=sha)
    if state.get("pull"):
        subprocess.run(["gh", "api", "--silent", "-X", "PATCH", f"repos/{bi.REPO}/pulls/{state['pull'].rpartition('/')[2]}",
                        "-f", f"title={title}", "-f", f"body={body}"], check=True, timeout=300, env=env)
    else:
        url = subprocess.check_output(
            ["gh", "pr", "create", "--draft", "--repo", bi.REPO, "--base", "main", "--head", state["branch"], "--title",
             title, "--body-file", "-"], input=body.encode(), timeout=300, env=env).decode().strip()
        solve.save(root, state, pull=url, note=f"draft {url}")
    return sha


def _proposal(root: Path, state: dict) -> None:
    """The only data to leave the agent runner. In particular, no checkout, session or commands."""
    out = Path(state["prepare"])
    out.mkdir()
    title, body = land.words(root, state)
    spent = state["usd"] + state["reader_usd"]
    data = {key: state[key] for key in ("base", "issue", "phase", "readings", "checks")}
    data.update(title=title, body=body, spent=spent, moves=state.get("moves", 0))
    solve.write(out / "proposal.json", json.dumps(data))
    for name in ("contribution.patch", *solve.LETTERS):
        shutil.copyfile(root / name, out / name)


def publish(out: Path, number: int, previous: str = "", pull: str = "") -> tuple[str, str]:
    """Publish only on the trusted runner. Neither the ref nor a lease comes from the proposal."""
    data = json.loads((out / "proposal.json").read_text())
    if data["issue"] != number or data["phase"] not in ("ready", "partial"):
        raise ValueError("wrong issue or unfinished proposal")
    if bool(previous) != bool(pull) or (previous and not re.fullmatch("[0-9a-f]{40}", previous)):
        raise ValueError("a repair needs the original draft and revision")
    if pull and not re.fullmatch(rf"https://github\.com/{re.escape(bi.REPO)}/pull/[1-9]\d*", pull):
        raise ValueError("invalid draft URL")
    base = land.newest()
    if data["base"] != base:
        raise ValueError("the verified main revision moved; refusing a stale proposal")
    title, body = data["title"], data["body"]
    if (not title.strip() or len(title) > 100 or "\n" in title or not body.strip() or len(body) > 60000
            or bi.closes(body) != ({number} if data["phase"] == "ready" else set())):
        raise ValueError("invalid proposal text or issue reference")
    tree = automation.tree("solver", out / "contribution.patch", base)
    sha = subprocess.check_output(["git", "commit-tree", tree, "-p", base, "-m", f"solver: draft for #{number}"],
                                  text=True, timeout=30).strip()
    state = dict(branch=f"solver/{number}", phase=data["phase"], published_head=previous, pull=pull)
    _push(out.parent, state, Path.cwd(), sha, title, body)
    return sha, state["pull"]


def _repair(root: Path, state: dict, out: Path) -> None:
    """Start afresh from the first draft, charging its entire spend to the same allowance."""
    data = json.loads((out / "proposal.json").read_text())
    if state["issue"] != data["issue"] or state["base"] != data["base"]:
        raise ValueError("repair does not match the issue and base")
    spent = data["spent"]
    if not math.isfinite(spent) or spent < 0:
        raise ValueError("invalid prior spend")
    # The new author session has its own cumulative receipt (initially zero).
    state.update(reader_usd=spent, checks=data["checks"], readings=data["readings"], moves=data["moves"],
                 phase="work", pending=state["pending"] + "\n\n" + BUILD + (out / "failure.txt").read_text())
    subprocess.run(["git", "apply", "--whitespace=nowarn", "--", str(out / "contribution.patch")],
                   cwd=root / "src", check=True, timeout=90)
    for name in solve.LETTERS:
        shutil.copyfile(out / name, root / "src" / name)


def built(sha: str, minutes: int = 60) -> str:
    """Wait for the pull request's own checks. What failed, or nothing."""
    end, runs = time.time() + 60 * minutes, []
    while time.time() < end:
        time.sleep(20)
        try:
            runs = json.loads(subprocess.check_output(
                ["gh", "run", "list", "--repo", bi.REPO, "--commit", sha, "--event", "pull_request", "--json",
                 "databaseId,name,status,conclusion"], timeout=120))
        except subprocess.SubprocessError:
            continue  # GitHub is out of reach for a moment
        finished = [r for r in runs if r["status"] == "completed"]
        bad = [r for r in finished if r["conclusion"] not in ("success", "skipped", "neutral")
               or (r["name"] == "build" and r["conclusion"] != "success")]
        if bad:
            log = subprocess.run(["gh", "run", "view", str(bad[0]["databaseId"]), "--repo", bi.REPO, "--log-failed"],
                                 capture_output=True, timeout=300).stdout.decode(errors="replace")
            lines = [x.split("\t")[-1].partition(" ")[2] for x in log.splitlines()]
            return f"{bad[0]['name']}: {bad[0]['conclusion']}\n\n" + "\n".join(lines)[-6000:]
        if any(r["name"] == "build" for r in runs) and all(r["status"] == "completed" for r in runs):
            return ""
    raise RuntimeError(f"The pull request's build did not finish in {minutes} minutes: {runs}")


# --- The work --------------------------------------------------------------------------------------------------------

def statement(root: Path, state: dict) -> dict:
    out = root / f"checks/statement{state['readings'] + 1}"
    out.mkdir(parents=True)
    return solve.consult(root, state, out, b"", QUESTION + (root / "tools/issue.md").read_text()
                         + "\n\nThe statements:\n\n" + (root / "src" / DRAFT).read_text())


def timed(state: dict, part: str, task, *args, **kw):
    began = time.time()
    try:
        return task(*args, **kw)
    finally:
        spent = state.setdefault("seconds", {})
        spent[part] = round(spent.get(part, 0) + time.time() - began)


def ran(root: Path, state: dict) -> bool:
    receipt = root / f"turns/{state['turns']}.json"
    return bool(json.loads(receipt.read_text())["commands"]) if receipt.is_file() else True


def deliver(root: Path, state: dict, word: str) -> str:
    """Bring a change that passed the gates onto main, publish it and hear both judges. What they object to, or nothing."""
    last = root / f"checks/{state['checks']}"
    for name, source in (("contribution.patch", last / "verified.patch"), *((x, root / "src" / x) for x in solve.LETTERS)):
        shutil.copyfile(source, root / name)
    solve.save(root, state, phase=word, note="passes the gates")
    land.commit(root, state)
    if state.get("moves", 0) < MOVES and timed(state, "main", clashes, root / "pull"):
        timed(state, "main", follow, root, state)  # it sets the phase, and what the agent is told
        return state["pending"]
    sha = None if state.get("prepare") else draft(root, state)
    verdict = timed(state, "reader", solve.reading, root, state)
    if verdict["overstated"] or not (verdict["delivers"] == "all" or word == "partial" and verdict["delivers"] == "part"):
        solve.save(root, state, phase="work", note="the reading goes back to the agent")
        return ("The change passes the gates. A reader who saw the issue and the statements, not your "
                "reasoning, found this. Test each point. Close a gap if you can. If you cannot, say so in REPORT.md and make "
                "its first word partial. If the reader is wrong, leave the work as it is and say why in REPORT.md.\n\n"
                + json.dumps(verdict, indent=2, ensure_ascii=False))
    if sha is None:
        _proposal(root, state)
        return ""
    if failed := timed(state, "build", built, sha):
        solve.save(root, state, phase="work", note=f"GitHub's build failed: {failed.splitlines()[0]}")
        return BUILD + failed
    solve.save(root, state, phase=word, note="the reader agrees and the pull request's build is green")
    return ""


def work(root: Path, state: dict, minutes: float) -> str:
    """The whole way of one issue. It ends with a green draft, or with a report that says why not."""
    end, seen, idle = time.time() + 60 * minutes, set(), 0
    if not state.get("repair"):
        state.update(phase="statement", pending=f"{state['pending']}\n{STATEMENT}\n")
    while True:
        remaining = solve.remaining_usd(state)
        if remaining <= 0:
            return "exhausted"
        if state["phase"] != "check":
            if time.time() > end or remaining <= solve.HANDOVER or state["checks"] >= CHECKS or state["readings"] >= READINGS:
                state["pending"] = ("Stop the work now. Update REPORT.md for whoever continues: what is proved, what is left, "
                                    "what you tried and why it failed.")
                room(root, state)
                timed(state, "agent", solve.turn, root, state, min(remaining, solve.HANDOVER), 600)
                return "exhausted"
            room(root, state)
            timed(state, "agent", solve.turn, root, state, remaining - solve.HANDOVER, max(60, end - time.time()))
            idle = 0 if ran(root, state) else idle + 1
            if idle == 3:
                raise RuntimeError("Three turns in a row did no work. The client or the provider is at fault")
        word = solve.ending(root)
        if word != "blocked" and solve.remaining_usd(state) <= 0:
            return "exhausted"
        if state["phase"] == "statement" and not word:
            if (root / "src" / DRAFT).is_file():
                verdict = timed(state, "reader", statement, root, state)
                state.update(phase="work", pending=GO + json.dumps(verdict, indent=2, ensure_ascii=False))
            else:
                state["pending"] = f"There is no {DRAFT} yet.\n\n{STATEMENT}"
            continue
        if word == "blocked":
            return word
        if not word:
            state["pending"] = ("Your turn ended without a REPORT.md that begins with ready, partial or blocked. Continue the "
                                "work, or write it if you have finished.")
            continue
        if wrong := solve.letter(root):
            state.update(phase="work", pending=f"{wrong} Write it, and change nothing else.\n\n{solve.PULL}")
            continue
        ok, log = timed(state, "gates", solve.check, root, state, word)
        again = state["checks"] and solve.repeated(root, state["checks"] + 1)
        solve.save(root, state, checks=state["checks"] + 1, phase="work",
                   note="passes the gates" if ok else "refused: " + log.splitlines()[0][:160],
                   pending=f"The gates refuse the change, for every reason below. Fix them all, run `gates` again and update "
                           f"REPORT.md.\n\n{log}")
        if not ok:
            state.setdefault("refused", []).append(log.splitlines()[0][:160])
            if again:  # the agent answered a refusal without a change, so a person has to look
                return "disputed"
            continue
        patch = hashlib.sha256((root / f"checks/{state['checks']}/source.patch").read_bytes()).hexdigest()
        if not (objection := deliver(root, state, word)):
            return word
        state["pending"] = objection
        if state["phase"] == "work":
            if (patch, objection.startswith(BUILD)) in seen:
                return "disputed"
            seen.add((patch, objection.startswith(BUILD)))


def waited(root: Path) -> float:
    """Seconds the agent spent waiting for its commands."""
    busy = end = 0.0
    log = root / "shell.log"
    for began, ended in sorted(tuple(map(float, x.split())) for x in log.read_text().splitlines()) if log.is_file() else ():
        busy, end = busy + max(0.0, ended - max(began, end)), max(end, ended)
    return busy


def summary(root: Path, state: dict, outcome: str) -> str:
    """What the run did, for whoever opens it. The report is the agent's note to a person, not its transcript."""
    spent = dict(state.get("seconds", {}))
    lean = min(waited(root), spent.get("agent", 0))
    parts = {"thinking and writing": spent.pop("agent", 0) - lean, "its Lean and shell commands": lean,
             "gates": spent.pop("gates", 0), "reader": spent.pop("reader", 0), "GitHub's build": spent.pop("build", 0),
             "catching up with main": spent.pop("main", 0)}
    report = root / "src/REPORT.md"
    rows = "\n".join(f"| {k} | {v / 60:.0f} min |" for k, v in parts.items())
    refused = "".join(f"\n- {x}" for x in state.get("refused", [])) or " none"
    if state.get("prepare") and outcome in ("ready", "partial"):
        outcome = f"{outcome} proposal awaiting publication and CI"
    return (f"## #{state['issue']}: {outcome}\n\n{state.get('pull', '')}\n\n"
            f"{(time.time() - state['started']) / 60:.0f} minutes, {state['usd'] + state['reader_usd']:.2f} USD on "
            f"{state['author']}, {state['turns']} turns, {state['checks']} passes of the gates, {state['readings']} readings.\n\n"
            f"| part | time |\n| --- | --- |\n{rows}\n\nRefusals:{refused}\n\n"
            + (report.read_text() if report.is_file() and not report.is_symlink() else "The agent left no report."))


FAULTS = """
private theorem selftest_shape (n : ℕ) : n + 0 = n := Nat.add_zero n

theorem MathFinLib.selftest_idle : (1 : ℕ) + 1 = 2 := rfl
"""


def rehearse(root: Path, state: dict) -> None:
    """The agent's own command, on the same change and then on one with two faults that Lean does not mind."""
    state["container"] = solve.fresh(state["issue"])
    room(root, state)
    try:
        for faults, expected in (("", ("The gates accept this change.",)),
                                 (FAULTS, ("selftest_idle", "private_mathlib_shaped"))):
            if faults:
                name = json.loads((root / "checks/1/job.json").read_text())["results"][0]
                index = DeclIndex.load(root / "checks/1/candidate-index.json")
                with (root / "src" / index.decls[name].path).open("a") as module:
                    module.write(faults)
            began = time.time()
            done = subprocess.run(["docker", "exec", "-w", root / "src", state["container"], "/slot/shell", "gates"],
                                  capture_output=True, text=True, timeout=3600)
            print(f"the agent's gates, {'two faults' if faults else 'the same change'}: exit {done.returncode} in "
                  f"{(time.time() - began) / 60:.1f} minutes")
            if done.returncode != bool(faults) or not all(x in done.stdout for x in expected):
                raise SystemExit(done.stdout + done.stderr)
    finally:
        subprocess.run(["docker", "rm", "-f", state["container"]], capture_output=True, timeout=120)


def replay(home: Path, commit: str) -> None:
    """The gates on a change that main already took, to test this machine without a model."""
    def git(*args, **kw):
        return subprocess.run(["git", *args], cwd=workspace.REPO, check=True, capture_output=True, timeout=300, **kw).stdout
    parent = git("rev-parse", f"{commit}^").decode().strip()
    files = git("diff", "--name-only", "--no-renames", parent, commit).decode().splitlines()
    ours = [f for f in files if SOURCE.fullmatch(f) and not derived(f)]
    # What a person added to the change, such as a source for the bibliography, belongs to its base.
    index = dict(os.environ, GIT_INDEX_FILE=str(home / "index"), GIT_AUTHOR_NAME="x", GIT_AUTHOR_EMAIL="x",
                 GIT_COMMITTER_NAME="x", GIT_COMMITTER_EMAIL="x")
    git("read-tree", parent, env=index)
    if theirs := [f for f in files if f not in ours and not derived(f)]:
        git("apply", "--cached", "-", input=git("diff", "--binary", parent, commit, "--", *theirs), env=index)
    base = git("commit-tree", git("write-tree", env=index).decode().strip(), "-p", parent, "-m", "x", env=index).decode().strip()
    root = home / "replay"
    root.mkdir()
    solve.checkout(root, base)
    workspace.apply_patch(root / "src", git("diff", "--binary", base, commit, "--", *ours))
    solve.write(root / "src/REPORT.md", "ready\n")
    (root / "issues.json").write_bytes(workspace.tracker())
    old, new = (solve.frontier(git("show", f"{c}:{solve.FRONTIER}").decode()) for c in (base, commit))
    said = git("log", "-1", "--format=%b", commit).decode()
    state = dict(issue=min(bi.closes(said), default=0), base=base, labels=sorted(old.keys() - new.keys()), checks=0,
                 context=str(workspace.references(home / "refs", parent)))
    began = time.time()
    ok, log = solve.check(root, state, "ready")
    print(f"{'accepted' if ok else 'refused'} {commit[:9]} in {(time.time() - began) / 60:.1f} minutes")
    print((root / "checks/1/steps.log").read_text())
    if not ok:
        raise SystemExit(log)
    rehearse(root, state)


def main() -> int:
    cli = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    cli.add_argument("home", type=Path, help="an empty folder outside the checkout")
    cli.add_argument("--issue", type=int, help="default: the best free one")
    cli.add_argument("--usd", type=float, default=10.0)
    cli.add_argument("--minutes", type=float, default=100.0, help="when to stop proving and hand over")
    cli.add_argument("--replay", metavar="COMMIT", help="run the gates on a merged change instead, without a model")
    cli.add_argument("--prepare", type=Path, help="write the reader-approved proposal here instead of posting it")
    cli.add_argument("--repair", type=Path, help="resume from the published proposal and its build failure")
    args = cli.parse_args()
    if not math.isfinite(args.usd) or args.usd <= 0:
        cli.error("--usd must be a finite positive amount")
    if args.repair and not args.prepare:
        cli.error("--repair requires --prepare")
    if args.prepare and (not args.issue or args.issue <= 0 or "PUSH_TOKEN" in os.environ):
        cli.error("--prepare requires a claimed issue and no push credential")
    verifier.equipped()
    home = args.home.resolve()
    home.mkdir(parents=True, exist_ok=True)
    if args.replay:
        replay(home, args.replay)
        return 0
    number, base = args.issue if args.repair else choose(args.issue), land.newest()
    say(f"#{number} on {base[:9]}")
    root = home / str(number)
    state = solve.start(root, number, base, dict(author=solve.MODEL, reader=solve.MODEL, limit_usd=args.usd))
    if args.prepare:
        state.update(prepare=str(args.prepare.resolve()), repair=bool(args.repair))
        if args.repair:
            _repair(root, state, args.repair.resolve())
    else:
        claim(number)
    outcome = "stopped"
    try:
        outcome = work(root, state, args.minutes)
    except client.Refused as e:
        say(f"The provider refused the call: {e}")
    finally:
        text = summary(root, state, outcome)
        if target := os.environ.get("GITHUB_STEP_SUMMARY"):
            Path(target).write_text(text)
        print(text.partition("\nRefusals:")[0])
        subprocess.run(["docker", "rm", "-f", state["container"]], capture_output=True, timeout=120)
    return 0 if outcome in ("ready", "partial", "blocked") else 3


if __name__ == "__main__":
    sys.exit(main())
