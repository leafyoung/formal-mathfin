"""The headline theorems and the talk pages that select from them."""

from __future__ import annotations

import json
import tomllib
from pathlib import Path

from .. import library, research_problems
from ..decl_index import DeclIndex, IndexedDecl
from ..landmarks import LANDMARKS, load_landmarks
from .model import Site, decl_url, transitive_reduction
from .modules import worked_examples
from .shell import REPO_URL, icon, page
from .statements import Linker
from .text import _inline, breakable, esc, math_text

TALKS = Path("docs/talks")
PROBLEMS = Path("docs/research-problems/problems.json")


def landmark_path(idx: DeclIndex, decl: str, anchors: dict[str, str]) -> list[tuple[str, str]]:
    """The anchor declarations `decl` builds on, transitively through the uses recorded in the
    index, as (name, titles of the anchors it uses directly) from the nearest to the foundations.
    `anchors` maps a declaration name to its display title (blueprint nodes and curated
    landmarks). Edges are the transitive reduction of reachability among the anchors."""
    def reach(start: str) -> set[str]:
        seen: set[str] = set()
        stack = [start]
        while stack:
            d = idx.decls.get(stack.pop())
            if d is None:
                continue
            for u in d.uses:
                if u not in seen and u != start:
                    seen.add(u)
                    stack.append(u)
        return seen

    below = {a for a in reach(decl) if a in anchors}
    nodes = below | {decl}
    r = {a: reach(a) & nodes for a in nodes}
    kept = transitive_reduction(nodes, {(a, b) for a in nodes for b in r[a]})
    depth = {decl: 0}                       # longest chain from `decl`; foundations come last
    for a in sorted(nodes, key=lambda a: (-len(r[a]), a)):
        for x, y in kept:
            if x == a:
                depth[y] = max(depth.get(y, 0), depth.get(a, 0) + 1)
    order = sorted(below, key=lambda a: (depth.get(a, 0), anchors[a], a))
    return [(a, ", ".join(sorted(anchors[y] for x, y in kept if x == a))) for a in order]


def _landmark_stmt(link: Linker, d: IndexedDecl) -> str:
    src = f'{REPO_URL}/blob/{esc(link.idx.revision or "main")}/{library.module_path(d.module)}#L{d.line}'
    ns, _, last = d.name.rpartition(".")
    return (f'<article class="decl" data-lean="{esc(d.name)}"><div class="decl-h"><span class="kind k-{d.kind}">{d.kind}</span>'
            f'<span class="dname"><span class="ns">{breakable(ns)}.</span>{breakable(last)}</span>'
            f'<a class="src" href="{src}">source</a>'
            f' <a class="src" href="{decl_url(d)}">module page</a></div>'
            f'{link.block(d.type)}</article>')


def landmark_card(site: Site, link: Linker, e: dict, anchors: dict[str, str]) -> str:
    d = site.idx.decls.get(e["decl"])
    aid = esc(e["decl"])
    if d is None or d.private:
        return (f'<section class="landmark missing" id="{aid}"><h2>{esc(e["title"])}</h2>'
                f'<p class="muted">Not in this build: <code>{esc(e["decl"])}</code> is not in the '
                f"declaration index this site was generated from.</p></section>")
    stmts = _landmark_stmt(link, d)
    companions = ""
    for a in e.get("also", ()):
        c = site.idx.decls.get(a)
        companions += (_landmark_stmt(link, c) if c is not None and not c.private else
                  f'<p class="muted">Companion <code>{esc(a)}</code> is not in this build.</p>')
    if companions:
        stmts += (f'<details><summary>Companion statements ({len(e["also"])})</summary>'
                  f'{companions}</details>')
    path = [(a, via) for a, via in landmark_path(site.idx, e["decl"], anchors)
            if a in site.idx.decls and not site.idx.decls[a].private]
    chain = ""
    if path:
        items = "".join(
            f'<li><a href="{decl_url(site.idx.decls[a])}">{esc(anchors[a])}</a>'
            + (f' <span class="muted">uses {esc(via)}</span>' if via else "") + "</li>"
            for a, via in path)
        chain = (f'<details><summary>Dependencies ({len(path)})</summary>'
                 '<p class="muted">Blueprint nodes and landmarks used directly or indirectly, '
                 'from the nearest to the foundations.</p>'
                 f'<ol class="lm-path">{items}</ol></details>')
    search = esc(" ".join([e["title"], e["decl"], e["summary"], *e.get("also", [])]))
    return (f'<details class="landmark result" id="{aid}" data-text="{search}">'
            f'<summary><span>{esc(e["title"])}</span>{icon("down")}</summary>'
            f'<div class="actions"><a href="#{aid}">Permalink</a>'
            f'<a href="{decl_url(d)}">Module and uses</a></div>'
            f'<p class="lm-summary">{math_text(e["summary"])}</p>'
            f'<p class="lm-scope"><strong>Scope.</strong> {math_text(e["scope"])}</p>'
            f'{worked_examples(site, d.name, "")}<h2 class="statement-title">Lean statement</h2>{stmts}{chain}</details>')


def build_landmarks(site: Site, out: Path, landmarks: list[dict], nodes_json: list[dict],
                    link: Linker) -> None:
    anchors = {n["name"]: n["title"] for n in nodes_json if n.get("name")}
    anchors.update({e["decl"]: e["title"] for e in landmarks})
    cards = "".join(landmark_card(site, link, e, anchors) for e in landmarks)
    body = f"""<h1>Headline theorems</h1>
<p class="lede ink2">Open a result to read its scope, the Lean statement and a worked proof that uses it.
Follow linked names to their definitions or open the source for the original notation.</p>
<div class="filter-row js"><input class="filter" type="search" data-filter="#landmarks"
 placeholder="Filter by topic or Lean name" aria-label="Filter headline theorems">
<button class="button" data-search="theorem">{icon("search")} Search all theorems</button></div>
<div id="landmarks">{cards}</div>"""
    (out / "landmarks.html").write_text(
        page("Headline theorems — MathFinLib", body, "", "landmarks.html",
             "The library's headline theorems with their exact Lean statements and scope."),
        encoding="utf-8")


TALK_KEYS = ("slug", "title", "event", "intro")


def load_talks(talks_dir: Path = TALKS, landmarks: list[dict] | None = None,
               problems_path: Path = PROBLEMS) -> list[dict]:
    """The talk pages (docs/talks/*.toml). A talk selects landmarks and catalogue problems by
    name and restates neither; a name that selects nothing is an error, never a dropped card."""
    if not talks_dir.exists():
        return []
    known = {e["decl"] for e in (load_landmarks() if landmarks is None else landmarks)}
    ids = ({p["id"] for p in json.loads(problems_path.read_text(encoding="utf-8"))["problems"]}
           if problems_path.exists() else set())
    talks = []
    for path in sorted(talks_dir.glob("*.toml")):
        t = tomllib.loads(path.read_text(encoding="utf-8"))
        for k in TALK_KEYS:
            if not isinstance(t.get(k), str) or not t[k].strip():
                raise ValueError(f"{path}: missing or empty string key `{k}`")
        if extra := set(t) - set(TALK_KEYS) - {"landmarks", "problems", "link"}:
            raise ValueError(f"{path}: unknown keys {sorted(extra)}")
        if bad := [d for d in t.get("landmarks", []) if d not in known]:
            raise ValueError(f"{path}: landmarks not in {LANDMARKS}: {bad}")
        if bad := [i for i in t.get("problems", []) if i not in ids]:
            raise ValueError(f"{path}: problems not in {problems_path}: {bad}")
        for ln in t.get("link", []):
            if not all(isinstance(ln.get(k), str) and ln[k].strip() for k in ("title", "url", "text")):
                raise ValueError(f"{path}: a [[link]] needs title, url and text")
        talks.append(t)
    return talks


def problem_card(p: dict, *, heading: bool = True) -> str:
    """One catalogue record: its question, its mathematical status and its Lean status, kept
    apart as the catalogue keeps them."""
    lean = p.get("formalization", {}).get("lean_statement", {}).get("status", "")
    issue = (f' · <a href="{esc(p["issue_url"])}">discussion</a>' if p.get("issue_url") else "")
    credit = " · ".join(
        f'{label}: <a href="{esc(c["url"])}">{esc(c["by"])}</a>'
        for label, c in research_problems.credit_items(p))
    credit = f'<p class="muted">{credit}</p>' if credit else ""
    if not heading:
        return (f'<p>{_inline(p["statement"])}</p><p>Lean statement · '
                f'<strong>{esc(lean.replace("_", " ") or "none")}</strong>{issue}</p>{credit}')
    return (f'<section class="landmark" data-math id="{esc(p["id"])}"><h2>{esc(p["id"])}: '
            f'{esc(p["title"])}</h2><p class="lm-summary">{_inline(p["statement"])}</p>'
            f'<p class="muted">Mathematical status: <strong>{esc(p["mathematical_status"].replace("_", " "))}</strong>'
            f' · Lean statement: {esc(lean.replace("_", " ") or "none")}{issue}</p>{credit}</section>')


def build_talks(site: Site, out: Path, landmarks: list[dict], nodes_json: list[dict],
                link: Linker) -> None:
    by_decl = {e["decl"]: e for e in landmarks}
    anchors = {n["name"]: n["title"] for n in nodes_json if n.get("name")}
    anchors.update({e["decl"]: e["title"] for e in landmarks})
    problems = ({p["id"]: p for p in json.loads(PROBLEMS.read_text(encoding="utf-8"))["problems"]}
                if PROBLEMS.exists() else {})
    for t in load_talks(landmarks=landmarks):
        links = "".join(f'<li><a href="{esc(ln["url"])}">{esc(ln["title"])}</a>: {esc(ln["text"])}</li>'
                        for ln in t.get("link", []))
        cards = "".join(landmark_card(site, link, by_decl[d], anchors) for d in t.get("landmarks", []))
        probs = "".join(problem_card(problems[i]) for i in t.get("problems", []))
        body = f"""<h1>{esc(t["title"])}</h1>
<p class="muted">{esc(t["event"])}</p>
<p class="lede ink2">{_inline(t["intro"])}</p>
<h2>Start here</h2><ul>{links}</ul>
<h2>The results, as Lean states them</h2>{cards}
<h2>Open problems in the catalogue</h2>
<p class="muted">Each record has a precise statement, dated sources and a resolution search. Its
mathematical status and its Lean status are separate: a problem can be solved on paper and not yet
stated in Lean, or stated in Lean and still open.</p>{probs}"""
        (out / f'{t["slug"]}.html').write_text(
            page(f'{t["title"]} — MathFinLib', body, "", "", t["event"], path=f'{t["slug"]}.html'), encoding="utf-8")
