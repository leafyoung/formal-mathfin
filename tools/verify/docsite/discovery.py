"""Small cross-library directory alongside the public, unchanged declaration index."""

from __future__ import annotations

import json
from collections import defaultdict
from pathlib import Path

from .. import contract_atlas
from .model import Site, module_url, section_info, section_of, section_url
from .shell import page, topic
from .text import breakable, esc, plain


def build_directory(site: Site, out: Path, landmarks: list[dict], frontier: list[dict]) -> None:
    rows = []
    groups: dict[str, list[str]] = defaultdict(list)

    def add(kind: str, name: str, url: str, description: str = "") -> None:
        rows.append(dict(k=kind, n=plain(name), u=url, d=plain(description)))

    for e in landmarks:
        if e["decl"] in site.idx.decls and not site.idx.decls[e["decl"]].private:
            add("landmark", e["title"], f'landmarks.html#{e["decl"]}', e["decl"])
    for a in site.applications:
        add("application" if a.worked else "input", a.title, a.url, a.slug + " · " + a.summary[:160])
    for r in contract_atlas.load()["contracts"]:
        add("contract", r["name"], f'contracts.html#c{r["n"]}', r["pays"])
    for n in frontier:
        add("frontier", n["title"], f'blueprint.html#bp-{n["label"]}', n["label"])
    for m in site.modules():
        add("module", site.title(m), module_url(m), m)
        groups[section_of(m)].append(m)

    blocks = []
    for sec in sorted(groups, key=lambda s: section_info(s)[0] or "~"):
        title = section_info(sec)[0] if sec else "Library infrastructure"
        head = f'<a class="topic-link" href="{section_url(sec)}">About this area</a>' if sec else ""
        items = "".join(
            f'<li data-text="{esc(m + " " + site.title(m) + " " + title)}">'
            f'<a href="{module_url(m)}">{esc(plain(site.title(m)))}</a>'
            f'<div class="m-name mono">{breakable(m.removeprefix("MathFinLib."))}</div></li>'
            for m in sorted(groups[sec], key=site.title))
        blocks.append(topic(title, len(groups[sec]), f'{head}<ul class="modlist">{items}</ul>'))
    body = f"""<h1>All modules</h1><p class="lede ink2">Browse {len(site.modules()):,} modules by
<a href="index.html#areas">area</a> or <a href="subjects.html">subject code</a>.
Open a module for its imports, declarations and uses.</p>
<input class="filter js" type="search" data-filter="#directory" aria-label="Filter modules"
placeholder="Module title, import path or area">
<div id="directory">{"".join(blocks)}</div>"""
    (out / "modules.html").write_text(page("Modules — MathFinLib", body, "", "modules.html"), encoding="utf-8")
    (out / "directory.json").write_text(json.dumps(rows, ensure_ascii=False, separators=(",", ":")),
                                        encoding="utf-8")
