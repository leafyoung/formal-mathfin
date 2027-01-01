"""Entry points into the checked library, clients and research program."""

from __future__ import annotations

from collections import defaultdict
from pathlib import Path

from .. import taxonomy
from .model import Site, decl_url, section_of, section_url, status_counts
from .shell import MANUAL, REPO_URL, icon, page
from .surface import surface
from .text import esc, math_text, plain


def area_map(site: Site) -> str:
    """Keep the published #areas link. A row per branch, grouped by its economic question."""
    by_sec: dict[str, list[str]] = defaultdict(list)
    for m in site.modules():
        by_sec[section_of(m)].append(m)

    columns = [[], [], []]
    for part in taxonomy.parts():
        cells = part["branches"] or [part]
        rows = []
        for cell in cells:
            key = cell["key"] if cell is part else f'{part["key"]}/{cell["key"]}'
            if mods := by_sec.get(key):
                title = cell["title"] if cell is not part else "All modules"
                rows.append(f'<li><a href="{section_url(key)}">{esc(title)}'
                            f'<span>{len(mods)}<span class="sr"> modules</span></span></a></li>')
        if rows:
            column = {"valuation": 1, "choice": 2, "risk": 2}.get(part["key"], 0)
            columns[column].append(f'<h3>{esc(part["title"])}</h3><ul>{"".join(rows)}</ul>')
    return "".join(f'<div>{"".join(group)}</div>' for group in columns if group)


# Selection and order only. Each statement, proof link and application comes from build inputs.
_FEATURED = (
    "MathFinLib.bsCallFormula_satisfies_bs_pde_via_feynmanKac",
    "MathFinLib.noArbitrage_iff_exists_isEMM",
    "ProbabilityTheory.IsBrownianReal.reflection_principle",
    "MathFinLib.coherentRisk_isLUB",
)


def featured(site: Site, landmarks: list[dict]) -> str:
    by_name = {e["decl"]: e for e in landmarks}
    items = []
    for name in _FEATURED:
        e, d = by_name.get(name), site.idx.decls.get(name)
        if not e or not d or d.private:
            continue
        app = next((a for a in site.applications if a.compiled and name in a.uses), None)
        use = (f'<a href="{app.url}">{icon("book")}{esc(plain(app.title))}</a>' if app else "")
        items.append(f"""<details name="featured"{'' if items else ' open'}>
<summary>{esc(e["title"])}{icon("down")}</summary>
<div><p>{math_text(e["summary"])}</p>
<div class="actions"><a href="landmarks.html#{esc(name)}">{icon("proof")}Statement and scope</a>
<a href="{decl_url(d)}">{icon("code")}Lean source and uses</a></div>
{f'<div class="application-link">Worked application {use}</div>' if use else ''}</div></details>""")
    if not items:
        return ""
    return f"""<section class="home-section"><div class="section-head"><h2>Selected theorems</h2>
<a href="landmarks.html">All headline theorems {icon("right")}</a></div>
<div class="featured">{"".join(items)}</div></section>"""


def worked(site: Site) -> str:
    app = next((a for a in site.applications if a.slug == "CappedCall" and a.compiled
                and any(t.name == "sample_checked" for t in a.theorems)), None)
    if not app:
        return ""
    return f"""<section class="example-split" id="applications"><div>
<h2>What does a capped call pay?</h2>
<p>A one-year call pays the rise of an index above 100, up to 20. In the example’s
Black–Scholes market, its value is the difference between calls struck at 100 and 120.</p>
<div class="actions"><a href="{app.url}#sample_checked">Read the worked proof {icon("right")}</a>
<a href="build.html?example=capped">Try this payoff in the builder</a></div></div>
<svg viewBox="0 0 370 173" role="img" aria-label="Payoff at one year. Zero up to 100, then rises one for one up to 120 and stays at 20.">
<path d="M35 35H342M153 35V126M248 35V126" stroke="currentColor" stroke-dasharray="3 4" opacity=".4"/>
<path d="M35 12V126H350" stroke="currentColor" fill="none"/>
<path d="M153 126 248 35H342V126Z" fill="currentColor" opacity=".12"/>
<path d="M35 126H153L248 35H342" fill="none" stroke="currentColor" stroke-width="3"/>
<g fill="currentColor"><circle cx="153" cy="126" r="4"/><circle cx="248" cy="35" r="4"/>
<text x="46" y="22">Payoff</text><text x="7" y="40">20</text><text x="14" y="130">0</text>
<text x="138" y="147">100</text><text x="236" y="147">120</text><text x="266" y="167">Index level</text></g></svg></section>"""


def build_home(site: Site, out: Path, blueprint: list[dict], landmarks: list[dict]) -> None:
    mods = site.modules()
    n_thm = sum(d.kind in ("theorem", "lemma") for m in mods for d in site.decls.get(m, ()))
    st = status_counts(site.all_entries)
    counts = [
        ("proof", n_thm, "Public theorems", "landmarks.html"),
        ("stack", len(mods), "Library modules", "#areas"),
        ("book", sum(a.worked for a in site.applications), "Worked applications", "applications.html"),
        ("graph", sum(n.get("leanOk", False) and n.get("module", "").startswith("MathFinLib.")
                      for n in blueprint), "Checked nodes", "tree.html"),
    ]
    metrics = "".join(f'<a href="{href}">{icon(mark)}<span><b>{num:,}</b>{text}</span></a>'
                      for mark, num, text, href in counts)
    figure = ""
    d = site.idx.decls.get("MathFinLib.breedenLitzenberger")
    if d and not d.private:
        (out / "assets/density.svg").write_text(surface(), encoding="utf-8")
        figure = f"""<figure class="density"><a href="{decl_url(d)}">
<img src="assets/density.svg" width="624" height="394"
 alt="Black–Scholes terminal density at spot 100, rate 3% and volatility 25%. It spreads with maturity T, plotted against strike K.">
<span>Black–Scholes terminal density {icon("up")}</span></a></figure>"""
    revision = site.idx.revision
    build = (f'<a href="{REPO_URL}/tree/{esc(revision)}">{esc(revision[:9])}</a>'
             if revision else "the declaration index")
    body = f"""<section class="hero"><div>
<h1>Mathematical finance,<br>verified in Lean.</h1>
<p>A library of machine-checked proofs for stochastic calculus, asset pricing, portfolio choice and risk.</p>
<div class="actions"><a class="button primary" href="landmarks.html">Explore theorems {icon("right")}</a>
<a class="button" href="start.html">{icon("book")} Get started</a></div>
</div>{figure}</section>
<nav class="metrics" aria-label="Library in numbers">{metrics}</nav>
{featured(site, landmarks)}
{worked(site)}
<section class="home-section" id="areas"><div class="section-head"><h2>Areas of the library</h2>
<a href="modules.html">All modules {icon("right")}</a></div>
<p class="ink2">Choose a topic to browse its modules. Each count is a number of modules.</p>
<div class="area-map">{area_map(site)}</div></section>
<section class="home-section"><h2>Working with MathFinLib</h2>
<div class="paths"><div><h3>Learn</h3><p>Follow the <a href="{MANUAL}">beginners’ manual</a>
or work through a <a href="applications.html">financial example</a> and its Lean proof.</p></div>
<div><h3>Use it</h3><p><a href="start.html">Import the library</a>, check the assumptions of a
result and inspect the axioms its proof uses.</p></div>
<div><h3>Research</h3><p>Trace dependencies in the <a href="tree.html">program tree</a>
and <a href="contribute.html">find a proof to contribute</a>.</p></div></div>
<p class="provenance">Generated from {build} with Lean {esc(site.idx.toolchain)}.
The <a href="corpus.html">{len(site.all_entries):,} corpus entries</a> include
{st["full"]:,} full statements, {st["library_wrapper"]} library wrappers and
<a href="corpus.html?s=reduced_core">{st["reduced_core"]} reduced cores</a>.</p></section>"""
    (out / "index.html").write_text(
        page("MathFinLib — mathematical finance in Lean", body, "", "index.html",
             "A Lean 4 library of formally verified mathematical finance."), encoding="utf-8")
