"""Reader, research and contribution routes grounded in the repository and build snapshot."""

from __future__ import annotations

import json
from collections import Counter
from pathlib import Path

from ..blueprint_issues import named_nodes
from .landmarks import PROBLEMS, problem_card
from .model import Site, decl_url, status_counts
from .shell import DATASET_URL, GLOSSARY, MANUAL, REPO_URL, icon, page
from .text import esc

DOCS = REPO_URL + "/blob/main/docs"


def snippet(label: str, code: str) -> str:
    return (f'<div class="snippet"><div><span>{esc(label)}</span>'
            f'<button class="js" data-copy>{icon("copy")} Copy</button></div>'
            f'<pre><code>{esc(code)}</code></pre></div>')


def build_start(site: Site, out: Path) -> None:
    revision = site.idx.revision
    example = site.idx.decls.get("MathFinLib.binomialPrice_call_tendsto_bs_closed")
    pin = ""
    if revision:
        dependency = f'[[require]]\nname = "MathFinLib"\ngit = "{REPO_URL}"\nrev = "{revision}"'
        pin = f"""<p>Match the library’s <a href="{REPO_URL}/blob/{esc(revision)}/lean-toolchain">lean-toolchain</a>
and add this dependency to your <code>lakefile.toml</code>. This pins your project to the
<a href="{REPO_URL}/tree/{esc(revision)}">source revision</a> behind these pages.</p>
{snippet("lakefile.toml", dependency)}{snippet("Terminal", "lake update\nlake exe cache get\nlake build")}"""
    else:
        pin = f'<p>This index has no recorded revision. Follow the <a href="{REPO_URL}#building-and-using">release instructions</a>.</p>'
    walkthrough = ('<h2 id="verify">Inspect a proof</h2>'
                   '<p>Save the Lean file as <code>Check.lean</code> in your project.</p>'
                   + snippet("Terminal", "lake env lean Check.lean"))
    if example and not example.private:
        name = example.name
        walkthrough = f"""<h2 id="verify">Inspect a proof</h2>
<p>For the <a href="{decl_url(example)}">binomial call price limit</a>, check the assumption of
no arbitrage at every positive step count. The
<a href="landmarks.html#{esc(name)}">scope and companion statements</a> explain when it holds.
Save the following file in your project.</p>
{snippet("Check.lean", f"import MathFinLib\n\n#check {name}\n#print axioms {name}")}
{snippet("Terminal", "lake env lean Check.lean")}
<p><code>#check</code> displays the type. <code>#print axioms</code> lists the proof’s axiom
dependencies. For library theorems cited by the corpus the build checks that these are drawn
from <code>propext</code>, <code>Classical.choice</code> and <code>Quot.sound</code>.
A dependency on an unfinished proof would appear as <code>sorryAx</code>.</p>"""
    st = status_counts(site.all_entries)
    body = f"""<h1>Get started with MathFinLib</h1>
<p class="lede ink2">Read a result in the browser, reproduce it in a Lean project or teach from a worked proof.</p>
<div class="reading"><article>
<h2 id="read">Read a statement</h2>
<p>Pick a <a href="landmarks.html">headline theorem</a> or search for a name with <kbd>/</kbd>.
The module page links the objects in its type. Start with the conclusion, then read back
through the hypotheses and variables. The source link opens the proof at its recorded line.</p>
<h2 id="install">Add the library to a project</h2>{pin}{walkthrough}
<h2 id="cite">Cite the right claim</h2>
<p>The <a href="corpus.html">corpus</a> compares each Lean snippet with its literature source.
Only the first two categories support citation as the named result.</p>
<ul>
<li><a href="corpus.html?s=full">{st["full"]:,} full statements</a> prove the stated result.</li>
<li><a href="corpus.html?s=library_wrapper">{st["library_wrapper"]} library wrappers</a> restate a lemma from Mathlib or BrownianMotion.</li>
<li><a href="corpus.html?s=reduced_core">{st["reduced_core"]} reduced cores</a> prove a narrower claim.
Check the scope for the missing hypotheses or conclusion.</li></ul>
<p>For the library, cite the <a href="https://arxiv.org/abs/2606.01356">paper</a> or
<a href="https://doi.org/10.5281/zenodo.20477781">software DOI</a>. Record the revision for reproducibility.</p>
</article><aside class="rail"><h2>In the classroom</h2>
<p>Use the <a href="{MANUAL}">beginners’ manual</a> for checked exercises.
Then <a href="build.html">construct a payoff</a> and compare it with a
<a href="applications.html">worked application</a>.</p>
<h2>References</h2><a href="{GLOSSARY}">Project glossary</a>
<a href="{REPO_URL}/blob/{esc(revision or 'main')}/lake-manifest.json">Dependency pins</a>
<a href="references.html">Bibliography</a><a href="{DATASET_URL}">Theorem dataset</a></aside></div>"""
    (out / "start.html").write_text(page("Get started — MathFinLib", body, "", "start.html"), encoding="utf-8")


def build_contribute(out: Path, issues: list[dict] | None, blueprint: list[dict]) -> None:
    """Offer only explicitly labelled open issues. Never infer readiness from missing data."""
    labels = {n["label"]: n["title"] for n in blueprint}
    tasks = []
    for issue in sorted(issues or [], key=lambda i: -i["number"]):
        tags = issue.get("labels", [])
        if issue["state"] != "open" or issue.get("is_pr") or "status:ready" not in tags:
            continue
        info = [t.split(":", 1)[1] for t in tags if t.startswith(("type:", "difficulty:"))]
        links = "".join(f'<a href="blueprint.html#bp-{esc(k)}">{esc(labels[k])}</a>'
                        for k in named_nodes(issue.get("body")) if k in labels)
        number = int(issue["number"])
        tasks.append(f'<li><div><span class="muted">#{number} · {esc(" · ".join(info))}</span>'
                     f'<a class="m-title" href="{REPO_URL}/issues/{number}">{esc(issue["title"])}</a></div>'
                     f'<div class="actions">{links}</div></li>')
    snapshot = (f'<p>These {len(tasks)} issues were open and marked <code>status:ready</code> when the site was generated. '
                'Check the discussion for current assignments before starting. Linked blueprint nodes show the context.</p>'
                f'<ul class="tasks">{"".join(tasks)}</ul>' if tasks else
                '<p>No ready issues are included in this snapshot. Check the issue tracker for current work.</p>')
    body = f"""<h1>Contribute to MathFinLib</h1>
<p class="lede ink2">Prove a missing step, connect existing results or show how a theorem answers a financial question.</p>
<div class="reading"><article>
<h2>Choose a result</h2>
<p>Start with the <a href="blueprint.html">blueprint</a>. Open a statement, inspect the
results it uses and check the issue for its intended scope. For a question that may
still be open in the literature, consult the <a href="frontier.html">research catalogue</a>.</p>
<h2>Find what you can reuse</h2>
<p>Search <a href="modules.html">MathFinLib</a>, then BrownianMotion and Mathlib.
Use the existing payoff, market or risk measure. Read the
<a href="{DOCS}/design.md">statement design guide</a> for how to handle boundary cases.</p>
<h2>Show the theorem at work</h2>
<p>For a foundational result, add a named public theorem under
<code>MathFinLibExamples/Applications/</code> that imports the library and proves a further claim.
Document the inputs and limits, include the file in the aggregate import and follow the
<a href="{REPO_URL}/blob/main/CONTRIBUTING.md">contribution checks</a>.</p>
</article><aside class="rail"><h2>First contribution</h2>
<a href="{DOCS}/onboarding.md">From clone to pull request</a>
<a href="{REPO_URL}/issues?q=is%3Aopen+is%3Aissue+label%3A%22good+first+issue%22">Good first issues</a>
<a href="applications.html">Worked proof examples</a>
<a href="{DOCS}/issue-labels.md">Issue labels</a>
<a href="{DOCS}/contributors.md">Contributor credits</a>
<a href="{REPO_URL}/blob/main/CODE_OF_CONDUCT.md">Code of conduct</a></aside></div>
<div class="section-head"><h2 id="ready">Ready issues</h2>
<a href="{REPO_URL}/issues?q=is%3Aopen+is%3Aissue+label%3Astatus%3Aready">Live issue list {icon("up")}</a></div>
{snapshot}"""
    (out / "contribute.html").write_text(page("Contribute — MathFinLib", body, "", "contribute.html"),
                                         encoding="utf-8")


def build_frontier(out: Path, frontier: list[dict], nodes: list[dict]) -> None:
    """Research status and Lean status are independent, including for unstatable problems."""
    catalogue = json.loads(PROBLEMS.read_text(encoding="utf-8"))
    records = catalogue["problems"]
    known = {n["label"] for n in frontier + nodes}
    counts = Counter(p["mathematical_status"] for p in records)
    options = "".join(f'<option value="{esc(k)}">{esc(k.replace("_"," "))} ({counts[k]})</option>'
                      for k in sorted(counts))
    rows = []
    for p in records:
        lean = p.get("formalization", {}).get("lean_statement", {})
        label = lean.get("blueprint")
        link = (f'<a href="blueprint.html#bp-{esc(label)}">Blueprint</a>' if label in known else "")
        text = " ".join([p["title"], p["id"], p["area"], *p["tags"], lean.get("status", "")])
        rows.append(f'<details class="bp" id="{esc(p["id"])}" data-text="{esc(text)}" '
                    f'data-tags="{esc(p["mathematical_status"])}"><summary><span>{esc(p["title"])}</span>'
                    f'<span class="badge">{esc(p["mathematical_status"].replace("_", " "))}</span></summary>'
                    f'<div data-math>{problem_card(p, heading=False)}</div>'
                    f'<div class="actions">{link}<a href="#{esc(p["id"])}">{esc(p["id"])}</a></div></details>')
    body = f"""<h1>Research frontier</h1>
<p class="lede ink2">A proof missing from the library may already exist on paper.
The blueprint tracks formalization work. The research catalogue tracks the mathematics.</p>
<div class="paths"><div><h3>Lean formalization</h3>
<p><a href="blueprint.html?s=frontier">{len(frontier)} frontier statements</a> await proofs in the library.
A proved core covers only part of a target.</p></div>
<div><h3>Research questions</h3><p><a href="#catalogue">{counts["open"]} open questions</a> in the
catalogue as of {esc(catalogue["updated_at"])}. A reported resolution awaits independent checking.</p></div>
<div><h3>Literature</h3><p>Compare the <a href="tree-numbers.html#literature">literature sample</a>
with the corpus and read the <a href="{DOCS}/roadmap.md">roadmap</a>.</p></div></div>
<h2 id="catalogue">Research catalogue</h2>
<p class="ink2">Open a question for the statement and Lean status. “Stated” means an unproved
Lean statement. A blocked question still needs definitions or results. See the
<a href="{DOCS}/research-problems/README.md">sources and review process</a>.</p>
<div class="filter-row js"><select id="math-status" aria-label="Mathematical status">
<option value="">All mathematical statuses</option>{options}</select>
<input class="filter" type="search" placeholder="Topic, ID or Lean status" aria-label="Filter research catalogue"
 data-filter="#problems" data-select="math-status"></div>
<div id="problems">{"".join(rows)}</div>"""
    (out / "frontier.html").write_text(page("Research frontier — MathFinLib", body, "", "frontier.html"),
                                       encoding="utf-8")
