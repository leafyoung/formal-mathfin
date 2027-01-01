"""List the issues an agent can take now, best first."""
from __future__ import annotations

import sys

from tools.verify import blueprint_issues as bi
from tools.verify import research_problems as rp

MAINTAINER = "raphaelrrcoelho"
SIZE = {"difficulty:good-first": 0, "difficulty:small": 0, "difficulty:medium": 1}


def unavailable(issue: bi.Issue, catalogue: set[int]) -> str:
    """Checks on the issue itself, repeated when the solver reads its assignment."""
    if issue.is_pr or issue.state != "open":
        return "not an open issue"
    if issue.assigned or issue.author != MAINTAINER:
        return "the issue must be unassigned and opened by the maintainer"
    owner = bi.issue_owner(issue.number, issue.labels, catalogue)
    if owner == "catedra":
        return "reserved for the cátedra"
    if owner != "solver":
        return "not a type:proof issue for the solver"
    if "status:in-progress" in issue.labels or any(x.startswith("status:blocked") for x in issue.labels):
        return "already in progress or blocked"
    return ""


def ready(issues: list[bi.Issue], nodes: dict[str, bi.Node], catalogue: set[int],
          target: int | None = None) -> list[tuple[bi.Issue, int]]:
    """A named retry bypasses ranking and prior attempts, never the eligibility checks."""
    working: set[str] = set()
    closing: dict[int, list[int]] = {}
    for pr in issues:
        if pr.is_pr and pr.state == "open":
            working.update(pr.nodes)
            for number in bi.closes(pr.body):
                closing.setdefault(number, []).append(pr.number)

    rows = []
    for i in issues:
        if target is not None and i.number != target:
            continue
        reason = unavailable(i, catalogue)
        if not reason:
            if i.number in closing:
                reason = "closed by " + ", ".join(f"#{n}" for n in sorted(closing[i.number]))
            elif not working.isdisjoint(i.nodes):
                reason = "an open pull request names the same node"
            elif not i.nodes or any(k not in nodes or nodes[k].status != "frontier" for k in i.nodes):
                reason = "expected frontier nodes on the blueprint"
            elif any(nodes[u].status == "frontier" for k in i.nodes for u in nodes[k].uses
                     if u in nodes and u not in i.nodes):
                reason = "waiting for another frontier node"
        if reason:
            if target is not None:
                raise SystemExit(f"#{target} is not free: {reason}")
            continue
        mine = set(i.nodes)
        rows.append((i, sum(not mine.isdisjoint(n.uses) for n in nodes.values() if n.status == "frontier")))
        if target is not None:
            return rows
    if target is not None:
        raise SystemExit(f"#{target} is not an open issue")
    size = lambda i: min((SIZE[x] for x in i.labels if x in SIZE), default=2)  # noqa: E731
    return sorted(rows, key=lambda r: (size(r[0]), -r[1], r[0].number))


def free(target: int | None = None) -> list[tuple[bi.Issue, int]]:
    """The live queue, with every open PR considered even when one issue was requested."""
    return ready(bi.fetch_issues(open_only=True), bi.load_nodes(), bi.catalogue_issues(rp.load()), target)


def main() -> int:
    for issue, unlocks in free():
        size = next((x.partition(":")[2] for x in issue.labels if x.startswith("difficulty:")), "-")
        print(f"#{issue.number:<5}{size:<8}unlocks {unlocks}  {issue.title}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
