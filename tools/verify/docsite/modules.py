"""Area pages and module pages."""

from __future__ import annotations

import re
from collections import defaultdict
from pathlib import Path

from .. import library, taxonomy
from ..decl_index import IndexedDecl
from .model import (STATUS, Site, decl_url, module_url, section_info, section_of, section_url,
                    status_counts)
from .shell import REPO_URL, page
from .statements import Linker
from .text import breakable, esc, markdown, plain

GROUP_NAMES = {"BlackScholes": "Black–Scholes"}


def group_name(folder: str) -> str:
    return GROUP_NAMES.get(folder) or re.sub(r"(?<=[a-z])(?=[A-Z])", " ", folder)


def area_links(site: Site, sec: str, mods: list[str]) -> str:
    """The areas this one imports from, and the areas that import it."""
    below = {section_of(i) for m in mods for i in site.imports[m]} - {sec, ""}
    above = {section_of(i) for m in mods for i in site.importers.get(m, ())} - {sec, ""}

    def row(label: str, cells: set[str]) -> str:
        if not cells:
            return ""
        links = "".join(f'<a class="chip" href="../{section_url(c)}">{esc(section_info(c)[0])}</a>'
                        for c in sorted(cells, key=lambda c: section_info(c)[0]))
        return f'<div class="chips"><strong>{label}</strong>{links}</div>'

    return row("Builds on", below) + row("Used by", above)


def build_section(site: Site, out: Path, sec: str, mods: list[str]) -> None:
    name, _, blurb = section_info(sec)
    inside = set(mods)

    def near(label: str, names: list[str]) -> str:
        if not names:
            return ""
        links = ", ".join(f'<a href="../{module_url(n)}">{esc(plain(site.title(n)))}</a>'
                          for n in sorted(names, key=site.title))
        return f"<p><strong>{label}</strong> {links}</p>"

    def row(m: str) -> str:
        ins = [i for i in site.imports[m] if i in inside]
        outs = [i for i in site.importers.get(m, ()) if i in inside]
        counts = f"{len(site.decls.get(m, ()))} declarations"
        if site.entries.get(m):
            counts += f" · {len(site.entries[m])} corpus entries"
        links = ""
        if ins or outs:
            links = (f'<details><summary>Neighbours in this area: imports {len(ins)}, '
                     f'used by {len(outs)}</summary>{near("Imports", ins)}{near("Used by", outs)}'
                     "</details>")
        lede = site.lede(m)
        math = " data-math" if "$" in lede else ""
        return (f'<li data-text="{esc((site.title(m) + " " + m + " " + lede).lower())}">'
                f'<a class="m-title" href="../{module_url(m)}">{esc(plain(site.title(m)))}</a>'
                f'<span class="m-name mono">{breakable(m.removeprefix("MathFinLib."))}</span>'
                f'<div class="m-lede"{math}>{esc(plain(lede))}</div>'
                f'<div class="m-meta">{counts}</div>{links}</li>')

    groups: dict[str, list[str]] = defaultdict(list)
    for m in mods:
        parts = m.split(".")
        groups[parts[2] if len(parts) > 3 else ""].append(m)
    order = sorted(groups, key=lambda g: (g != "", g))
    toc, blocks = [], []
    for i, gname in enumerate(order):
        title = group_name(gname) or "General"
        head = ""
        if len(order) > 1:
            toc.append(f'<a class="chip" href="#g{i}">{esc(title)} · {len(groups[gname])}</a>')
            head = f'<h3 id="g{i}">{esc(title)}</h3>'
        blocks.append(f'<section>{head}<ul class="modlist">{"".join(map(row, groups[gname]))}</ul></section>')
    entries = {e["id"]: (f, e) for m in mods for f, e in site.entries.get(m, ())}
    st = status_counts(list(entries.values()))
    examples = sorted((a for a in site.applications if a.worked and a.cell == sec), key=lambda a: a.title)
    apps = ""
    if examples:
        items = "".join(f'<li><a href="../{a.url}">{esc(plain(a.title))}</a></li>' for a in examples)
        apps = f'<details><summary>Worked applications in this area ({len(examples)})</summary><ul class="toc">{items}</ul></details>'
    body = f"""<nav class="crumbs" aria-label="Breadcrumb"><a href="../index.html">Home</a> /
<a href="../index.html#areas">Areas</a> / {esc(name)}</nav>
<h1>{esc(name)}</h1><p class="lede ink2">{esc(blurb[:1].upper() + blurb[1:])}.</p>
<p class="muted">{len(mods)} modules · {sum(len(site.decls.get(m, ())) for m in mods):,} declarations ·
{sum(st.values())} corpus entries, {st["full"]} of them full statements</p>
{apps}
<details><summary>Related areas</summary>{area_links(site, sec, mods)}</details>
<h2>Modules</h2>
<div class="chips">{"".join(toc)}</div>
<input class="filter js" type="search" placeholder="Filter these modules" aria-label="Filter these modules" data-filter="#mods">
<div id="mods">{"".join(blocks)}</div>"""
    (out / section_url(sec)).write_text(
        page(f"{name} — MathFinLib", body, "../", "modules.html", f"{name}: {blurb}.", path=section_url(sec)),
        encoding="utf-8")


def worked_examples(site: Site, name: str, base: str = "../") -> str:
    """The applications that use a result: their pages, and the proof that does."""
    proofs = site.examples.get(name, [])
    listed = [a for a in site.applications if a.worked and name in a.uses]
    if not proofs and not listed:
        return ""
    pages = {a.module: a for a in site.applications}
    links = []
    for d in proofs:
        short = d.module.split(".")[-1]
        app = pages.get(d.module)
        source = f'{REPO_URL}/blob/{esc(site.idx.revision or "main")}/{esc(d.path)}#L{d.line}'
        links.append(f'<a href="{base}{app.statement_url(d.name)}">{esc(plain(app.title))}</a> (<a href="{source}">proof</a>)'
                     if app else f'<a href="{source}">{esc(short)}</a>')
    covered = {d.module for d in proofs}
    links += [f'<a href="{base}{a.url}">{esc(plain(a.title))}</a>' for a in listed
              if a.module not in covered]
    label = "Worked applications" if proofs else "Mentioned in application text"
    return f'<div class="meta use"><strong>{label}</strong> {", ".join(links)}</div>'


def decl_html(site: Site, d: IndexedDecl, link: Linker) -> str:
    src = f'{REPO_URL}/blob/{esc(site.idx.revision or "main")}/{library.module_path(d.module)}#L{d.line}'
    users = sorted(u for u in site.idx.used_by.get(d.name, ())
                   if u in link.public)
    used = ""
    if users:
        links = ", ".join(f'<a href="../{decl_url(site.idx.decls[u])}">{esc(link.short(u))}</a>'
                          for u in users[:16])
        more = f" and {len(users) - 16} more" if len(users) > 16 else ""
        used = f'<div class="meta">used by {len(users)}: {links}{more}</div>'
    ns, _, last = d.name.rpartition(".")
    prefix = f'<span class="ns">{breakable(ns)}.</span>' if ns else ""
    attrs = "".join(f' <span class="badge">@[{esc(a)}]</span>' for a in d.attrs)
    doc = ""
    if d.doc:
        math = " data-math" if "$" in d.doc else ""
        doc = f'<div class="doc"{math}>{markdown(d.doc, "../")}</div>'
    return (f'<article class="decl" id="{esc(d.name)}" data-lean="{esc(d.name)}"><div class="decl-h">'
            f'<span class="kind k-{d.kind}">{d.kind}</span>'
            f'<h3 class="dname"><a href="#{esc(d.name)}">{prefix}{breakable(last)}</a></h3>{attrs}'
            f'<a class="src" href="{src}">source</a></div>'
            f'{link.block(d.type)}{doc}{worked_examples(site, d.name)}{used}</article>')


def build_module(site: Site, out: Path, m: str, link: Linker) -> None:
    decls = site.decls.get(m, [])
    mdoc = site.docs.get(m)
    title = site.title(m)
    sec = section_of(m)
    crumb = (f'<a href="../{section_url(sec)}">{esc(section_info(sec)[0])}</a> / '
             if sec in taxonomy.cells() else "")
    body_doc = markdown(re.sub(r"^\s*#\s+.*\n", "", mdoc.text.strip() + "\n"), "../") if mdoc else ""
    chips = "".join(f'<a class="chip" href="../subjects/{esc(c.replace(" ", "-"))}.html" '
                    f'title="{esc(site.subjects.get(c, ""))}">{esc(c)}</a>'
                    for c in (mdoc.subjects if mdoc else ()))

    def neighbours(label: str, names: list[str]) -> str:
        items = "".join(f'<li><a href="../{module_url(n)}">{esc(plain(site.title(n)))}</a></li>'
                        for n in sorted(names, key=site.title))
        if not items:
            return ""
        return (f'<details{" open" if len(names) <= 8 else ""}><summary>{label} '
                f'<span class="muted">{len(names)}</span></summary><ul>{items}</ul></details>')

    near = (neighbours("Imports", site.imports.get(m, []))
            + neighbours("Imported by", site.importers.get(m, [])))
    names = {d.name for d in decls}
    applist = "".join(f'<li><a href="../{a.url}">{esc(plain(a.title))}</a></li>'
                      for a in site.applications if a.worked and a.uses & names)
    ents = site.entries.get(m, [])
    elist = "".join(
        f'<div class="entry"><div class="eid"><a href="../corpus/{Path(f).stem}.html#{esc(e["id"])}">{esc(e["id"])}</a> · '
        f'{STATUS.get(e.get("metadata", {}).get("formalization_status", "full"), "")}</div>'
        f'<div class="ename">{esc(e["name"])}</div><p>{esc(e.get("description", ""))}</p></div>'
        for f, e in ents)
    toc = "".join(f'<li data-text="{esc(d.name + " " + d.kind)}"><a href="#{esc(d.name)}">{breakable(d.name.rpartition(".")[2])}</a></li>'
                  for d in decls)
    path = library.module_path(m)
    math = " data-math" if "$" in body_doc else ""
    side = ((f"<h2>Worked applications</h2><ul>{applist}</ul>" if applist else "")
            + (f'<h2>Related modules</h2><div class="near">{near}</div>' if near else "")
            + (f"<details><summary>Corpus entries ({len(ents)})</summary>{elist}</details>" if elist else ""))
    jump = (f'<a class="chip" href="#declarations">{len(decls)} declarations</a>'
            f'<button class="chip js" data-copy="import {esc(m)}">Copy import</button>' if decls else "")
    contents = (f'<input class="filter js" type="search" aria-label="Find a declaration in this module" '
                f'placeholder="Find a declaration in this module" data-filter="#local-toc">'
                f'<ul class="toc lean" id="local-toc">{toc}</ul>' if decls else "")
    body = f"""<nav class="crumbs" aria-label="Breadcrumb"><a href="../index.html">Home</a> / {crumb}
<span class="mono">{breakable(m.removeprefix("MathFinLib."))}</span></nav>
<h1>{esc(plain(title))}</h1>
<div class="chips"><span class="chip mono">{breakable(m)}</span>{jump}{chips}
<a class="chip" href="{REPO_URL}/blob/{esc(site.idx.revision or "main")}/{path}">Source file</a></div>
<div class="modhead"><div class="doc"{math}>{body_doc}</div><aside>{side}</aside></div>
<h2 id="declarations">Declarations <span class="muted" style="font-size:1rem">{len(decls)}</span></h2>
{contents}
{"".join(decl_html(site, d, link) for d in decls)}"""
    (out / module_url(m)).write_text(
        page(f"{title} — MathFinLib", body, "../", "modules.html", site.lede(m), path=module_url(m)),
        encoding="utf-8")
