"""The library as the host sees it: its modules, their imports, their docstrings.

One parser for the facts every host-side tool needs about ``MathFinLib/`` without a Lean
environment: which files are library modules, which of them are aggregators (they restate the
library rather than add to it), what a file or a benchmark snippet imports, and where a module's
docstring is. The ledger hashes the import closure with it, the architecture tests walk the
import graph with it, the doc standard and the ratchet read the modules it lists, the HF export
and the docs site resolve a snippet's modules through it. The Lean side's own account is the
declaration index (``decl_index.py``); ``MathFinLibTools/Index.lean`` keeps the same aggregator
list, and ``tests/test_library.py`` checks the two agree.

Pure stdlib; safe on the host.
"""

from __future__ import annotations

import re
from pathlib import Path

LIBRARY_DIR = Path("MathFinLib")
UMBRELLA = Path("MathFinLib.lean")

# They import the whole library to restate it (`#guard_msgs` axiom pins, blueprint tags): an
# edge from them shows nothing, their size and imports are their job, and their docstrings are
# their generator's.
AGGREGATORS = frozenset({"MathFinLib.AxiomAudit", "MathFinLib.AxiomAuditGen", "MathFinLib.Blueprint"})
# The conventions module: every module imports it, so an edge to it shows nothing either.
INIT = "MathFinLib.Init"

_TRIVIA = re.compile(r"\s+|--[^\n]*|/-")
_BLOCK = re.compile(r"/-|-/")
_PART = r"(?:[^\W\d][\w'!?]*|«[^»/\\.]+»)"
_IDENT = re.compile(rf"{_PART}(?:\.{_PART})*")
_MODULE_DOC = re.compile(r"/-!(.*?)-/", re.S)


def module_name(path: Path) -> str:
    return ".".join(Path(path).with_suffix("").parts)


def module_path(name: str, root: Path = Path(".")) -> Path:
    return root / (name.replace(".", "/") + ".lean")


def _header_tokens(src: str):
    """Comments can separate any two tokens, even across lines."""
    pos = 1 if src.startswith("\ufeff") else 0
    while True:
        while trivia := _TRIVIA.match(src, pos):
            pos = trivia.end()
            if trivia[0] == "/-":
                depth = 1
                while depth:
                    marker = _BLOCK.search(src, pos)
                    if not marker:
                        raise ValueError("unterminated Lean header comment")
                    pos = marker.end()
                    depth += 1 if marker[0] == "/-" else -1
        name = _IDENT.match(src, pos)
        if not name:
            yield None
            return
        pos = name.end()
        if pos < len(src) and not (src[pos].isspace() or src.startswith(("--", "/-"), pos)):
            yield None
            return
        yield name[0]


def imports(src: str) -> list[str]:
    """Parse Lean's ``module? prelude? (public? meta? import all? ident)*``.

    Unsupported import names must not turn into a shorter, apparently complete closure.
    The ledger also reconciles this projection with Lean's loaded project modules.
    """
    tokens = _header_tokens(src)
    token = next(tokens)
    if token == "module":
        token = next(tokens)
    if token == "prelude":
        token = next(tokens)
    names = []
    while token in ("public", "meta", "import"):
        if token == "public":
            token = next(tokens)
        if token == "meta":
            token = next(tokens)
        if token != "import":
            break
        name = next(tokens)
        if name == "all":
            name = next(tokens)
        if not name:
            raise ValueError("unresolved Lean import")
        names.append(name.replace("«", "").replace("»", ""))
        token = next(tokens)
    return names


def library_imports(src: str) -> list[str]:
    """The library modules a file or snippet imports (the umbrella `MathFinLib` included)."""
    return [m for m in imports(src) if m == "MathFinLib" or m.startswith("MathFinLib.")]


def modules(*, aggregators: bool = False, root: Path = Path(".")) -> list[Path]:
    """The library's module files, sorted; aggregators only on request. Tool temp files
    (`.name.lean`) are not modules."""
    return sorted(p.relative_to(root) if root != Path(".") else p
                  for p in (root / LIBRARY_DIR).rglob("*.lean")
                  if not p.name.startswith(".")
                  and (aggregators or module_name(p.relative_to(root)) not in AGGREGATORS))


def module_doc_text(src: str) -> str | None:
    """The body of a file's module docstring (its first `/-! … -/`), or `None`."""
    m = _MODULE_DOC.search(src)
    return m.group(1) if m else None
