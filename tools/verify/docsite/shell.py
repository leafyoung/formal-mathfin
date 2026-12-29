"""Shared shell, navigation and search. All internal paths are relative to Pages."""

from __future__ import annotations

from .text import esc, plain

REPO_URL = "https://github.com/formal-applied-math/mathfinlib"
SITE_URL = "https://formal-applied-math.github.io/mathfinlib/"
SITE_PATH = "/mathfinlib/"
DATASET_URL = "https://huggingface.co/datasets/formal-applied-math/mathfinlib-theorems"
GLOSSARY = f"{REPO_URL}/blob/main/docs/glossary.md"
MANUAL = f"{REPO_URL}/blob/main/docs/beginners-manual.md"
KATEX = "assets/vendor/"
ABOUT = ("MathFinLib is a Lean 4 library of formally verified mathematical finance, "
         "built on Mathlib and BrownianMotion.")

NAV: list[tuple[str, str | list[tuple[str, str]]]] = [
    ("Library", [("landmarks.html", "Theorems"), ("index.html#areas", "Areas"), ("modules.html", "All modules"),
                 ("corpus.html", "Corpus and scope"), ("subjects.html", "Subject codes"),
                 ("references.html", "References"), (GLOSSARY, "Glossary")]),
    ("Applications", [("applications.html", "Worked applications"), ("contracts.html", "Contract atlas"),
                      ("build.html", "Contract builder"), ("joints.html", "Markets and bridges")]),
    ("Research", [("tree.html", "Program tree"), ("blueprint.html", "Blueprint"),
                  ("frontier.html", "Research frontier"), ("tree-numbers.html", "Coverage and literature"),
                  (f"{REPO_URL}/blob/main/docs/roadmap.md", "Roadmap")]),
    ("Contribute", "contribute.html"),
    ("Get started", "start.html"),
]

# Thin strokes at a common optical size. The adjacent text or button names the action.
_ICONS = {
    "search": '<circle cx="10.5" cy="10.5" r="6.8"/><path d="m16 16 5 5"/>',
    "moon": '<path d="M21 13A9 9 0 1 1 11 3a7.5 7.5 0 0 0 10 10Z"/>',
    "sun": '<circle cx="12" cy="12" r="4"/><path d="M12 2v2m0 16v2M2 12h2m16 0h2M5 5l1.5 1.5m11 11L19 19M5 19l1.5-1.5m11-11L19 5"/>',
    "menu": '<path d="M3 5h18M3 12h18M3 19h18"/>',
    "close": '<path d="M5 5l14 14M5 19 19 5"/>',
    "right": '<path d="M4 12h16m-6-6 6 6-6 6"/>',
    "up": '<path d="M5 19 19 5m-11 0h11v11"/>',
    "down": '<path d="m6 9 6 6 6-6"/>',
    "book": '<path d="M12 6Q8 3 2 4v15q6-1 10 2 4-3 10-2V4q-6-1-10 2v15"/>',
    "proof": '<path d="M12 2 3.5 5v6q0 7 8.5 11 8.5-4 8.5-11V5Z"/><path d="m8 12 3 3 5-6"/>',
    "code": '<path d="m6.5 7-5 5 5 5m11-10 5 5-5 5M14 4l-4 16"/>',
    "stack": '<path d="m2 7 10-5 10 5-10 5Zm0 5 10 5 10-5M2 17l10 5 10-5"/>',
    "chart": '<path d="M3 3v18h18M6 16l5-6 4 3 6-9"/>',
    "graph": '<circle cx="5" cy="17" r="3"/><circle cx="19" cy="17" r="3"/><circle cx="12" cy="5" r="3"/><path d="m6.5 14.4 4-6.8m3 0 4 6.8M8 17h8"/>',
    "copy": '<rect x="8" y="8" width="12" height="13" rx="2"/><path d="M15 5V3H3v13h2"/>',
    "link": '<path d="m9 15 6-6m-4-3 2-2a5 5 0 0 1 7 7l-3 3m-4 4-2 2a5 5 0 0 1-7-7l3-3"/>',
    "github": '<path d="M9 22v-3.5c-4.5 1.5-4.5-2-6.5-2.5M15 22v-3.8a3 3 0 0 0-.9-2.3C18 15.5 21 14 21 9.5a6 6 0 0 0-1.6-4A5 5 0 0 0 19 2l-4 1.6a14 14 0 0 0-6 0L5 2a5 5 0 0 0-.4 3.5A6 6 0 0 0 3 9.5c0 4.5 3 6 6.9 6.4A3 3 0 0 0 9 18.2"/>',
}


def icon(name: str) -> str:
    return (f'<svg class="icon i-{name}" aria-hidden="true" width="20" height="20" viewBox="0 0 24 24" '
            'fill="none" stroke="currentColor" stroke-width="1.8" stroke-linejoin="round" '
            f'stroke-linecap="round">{_ICONS[name]}</svg>')


def term(word: str, text: str = "") -> str:
    return f'<a href="{GLOSSARY}#{word.lower().replace(" ", "-")}">{text or word}</a>'


def topic(title: str, size: int, items: str, anchor: str = "") -> str:
    """Native disclosure with an optional incoming group link and a filterable count."""
    target = f' id="{esc(anchor)}"' if anchor else ""
    return (f'<details class="topic"{target}><summary>{esc(title)}'
            f'<span class="topic-count">{size}</span>{icon("down")}</summary>{items}</details>')


def _menu(base: str, current: str) -> str:
    def link(url: str, text: str) -> str:
        href = url if url.startswith("http") else base + url
        here = ' aria-current="page"' if url == current else ""
        return f'<a href="{href}"{here}>{text}</a>'

    out = []
    for label, target in NAV:
        if isinstance(target, str):
            out.append(link(target, label))
            continue
        inside = " here" if current in [u for u, _ in target] else ""
        out.append(f'<details class="menu{inside}" name="menu"><summary>{label}{icon("down")}</summary>'
                   f'<div>{"".join(link(u, t) for u, t in target)}</div></details>')
    return "".join(out)


def _search() -> str:
    return f"""<dialog id="finder" aria-label="Search MathFinLib">
<div class="query">{icon("search")}
<input id="q" type="search" role="combobox" aria-expanded="false" aria-controls="results"
 aria-autocomplete="list" autocomplete="off" spellcheck="false" placeholder="Search MathFinLib"
 aria-label="Search names, modules and statements">
<button class="tool" type="button" data-close aria-label="Close search">{icon("close")}</button></div>
<div class="search-scope"><label>Search in <select id="search-kind">
<option value="">Everything</option><option value="theorem">Theorems</option>
<option value="definition">Definitions</option><option value="module">Modules</option>
<option value="application">Applications</option><option value="contract">Contracts</option>
<option value="frontier">Frontier</option></select></label>
<span id="q-status" role="status"></span></div>
<div class="results" id="results" role="listbox" aria-label="Results"></div>
<div class="search-help">↑ ↓ to select &nbsp; Enter to open &nbsp; Esc to close</div></dialog>"""


def page(title: str, body: str, base: str, current: str = "", desc: str = "",
         path: str | None = None, scripts: tuple[str, ...] = ()) -> str:
    """Load KaTeX only on pages containing mathematics. The tree uses its MathML output."""
    desc = " ".join(plain(desc).split()) or ABOUT
    where = path if path is not None else current
    url = SITE_URL + ("" if where == "index.html" else where)
    extra = ""
    if where in ("tree.html", "tree-numbers.html"):
        extra += f'<link rel="stylesheet" href="{base}assets/tree.css">'
    if where == "tree.html" or ("data-math" in body and "$" in body):
        extra += (f'<link rel="stylesheet" href="{base}{KATEX}katex.min.css">'
                 f'<script src="{base}{KATEX}katex.min.js" defer></script>'
                 f'<script src="{base}{KATEX}auto-render.min.js" defer></script>')
    extra += "".join(f'<script src="{base + s}" defer></script>' for s in scripts)
    return f"""<!doctype html><html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>{esc(plain(title))}</title><meta name="description" content="{esc(desc)}">
<link rel="canonical" href="{esc(url)}"><link rel="icon" href="{base}assets/icon.svg" type="image/svg+xml">
<meta property="og:type" content="website"><meta property="og:site_name" content="MathFinLib">
<meta property="og:title" content="{esc(plain(title))}"><meta property="og:description" content="{esc(desc)}">
<meta property="og:url" content="{esc(url)}"><meta property="og:image" content="{SITE_URL}assets/card.png">
<meta name="twitter:card" content="summary_large_image">
<link rel="stylesheet" href="{base}assets/site.css">
<script>document.documentElement.classList.add("has-js");try{{const t=localStorage.getItem("mf-theme");if(t)document.documentElement.dataset.theme=t}}catch(e){{}}</script>
{extra}<script src="{base}assets/site.js" defer></script></head>
<body data-base="{base}"><a class="skip" href="#content">Skip to content</a>
<header class="top"><div class="top-in">
<a class="brand" href="{base}index.html"><img alt="" width="36" height="36" src="{base}assets/icon.svg">MathFinLib</a>
<button id="nav-toggle" class="tool js" aria-controls="navigation" aria-expanded="false" aria-label="Menu">{icon("menu")}{icon("close")}</button>
<nav class="nav" id="navigation" aria-label="Main">{_menu(base, current)}</nav>
<div class="tools-site">
<button class="search js" type="button" data-search aria-haspopup="dialog" aria-keyshortcuts="/ Control+k Meta+k" aria-label="Search library">{icon("search")}<span>Search library</span><kbd>/</kbd></button>
<button class="tool theme js" id="theme" type="button" aria-label="Dark theme" title="Dark theme">{icon("moon")}{icon("sun")}</button>
<a href="{REPO_URL}" class="tool github" aria-label="Repository on GitHub" title="GitHub">{icon("github")}</a>
</div></div></header>
{_search()}
<main id="content" tabindex="-1">{body}</main>
<footer><div class="foot"><div><strong>MathFinLib</strong><p>Built on Mathlib and BrownianMotion</p></div>
<nav aria-label="Documentation"><a href="{base}start.html">Use the library</a>
<a href="{base}contribute.html">Contribute</a><a href="{MANUAL}">Lean manual</a>
<a href="{REPO_URL}">GitHub</a></nav>
<nav aria-label="Data"><a href="{base}llms.txt">llms.txt</a><a href="{base}search.json">Search index</a>
<a href="{base}corpus.json">Corpus data</a><a href="{DATASET_URL}">Dataset</a></nav>
</div></footer><span id="feedback" role="status"></span>
</body></html>"""


def legend(items: list[tuple[str, str, str]]) -> str:
    """(css colour var, label, extra class) per item."""
    return '<div class="legend">' + "".join(
        f'<span><i class="{c}" style="background:var({v})"></i>{esc(t)}</span>'
        for v, t, c in items) + "</div>"
