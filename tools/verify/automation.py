"""Turn a runner's patch into a constrained Git tree. Never check out its contents."""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

from tools.solver.records import SOURCE, derived
from . import research_problems as catalogue

_CHAIR = re.compile(r"MathFinLibFrontier(?:/\w+)*\.lean|Catedra/\w+/(?:Challenge|Solution)\.lean|"
                    r"comparator/MF-OP-\d+\.json|docs/research-problems/problems\.json|docs/references\.bib")
_IMPORT = re.compile(r"(?:public )?import (?:[\w']+\.)*[\w']+(?:\s+--.*)?")


def _allowed(kind: str, name: str, status: str) -> bool:
    if kind == 'shake':
        if status == 'D':
            return name == 'MathFinLib/ShakeScaffold.lean'
        return status == 'M' and (name == 'ratchet.json' or bool(re.fullmatch(r'MathFinLib(?:/\w+)+\.lean', name)))
    if status == 'D':
        return kind == 'catedra' and bool(re.fullmatch(r'MathFinLibFrontier(?:/\w+)+\.lean', name))
    if name == 'verification_ledger.json':
        return False
    if kind == 'solver':
        return bool(SOURCE.fullmatch(name)) or (status == 'M' and derived(name))
    return kind == 'catedra' and bool(SOURCE.fullmatch(name) or _CHAIR.fullmatch(name))


def _imports(name: str, before: bytes, after: bytes) -> None:
    if name == 'ratchet.json':
        old, new = json.loads(before), json.loads(after)
        left, right = old.pop('baseline'), new.pop('baseline')
        if (old != new or left.keys() != right.keys() or
                any(type(v) is not int or not 0 <= v <= left[k] for k, v in right.items())):
            raise ValueError('shake can only lower the existing ratchet')
        return

    def body(data: bytes) -> list[str]:
        return [line for line in data.decode().splitlines() if line.strip() and not _IMPORT.fullmatch(line)]

    if body(before) != body(after):
        raise ValueError(f'shake changed more than imports in {name}')


def tree(kind: str, patch: Path, base: str) -> str:
    """Apply to an isolated index and inspect the actual result (including modes and rename sources)."""
    if not re.fullmatch('[0-9a-f]{40}', base):
        raise ValueError('expected a full base revision')
    if patch.is_symlink() or not patch.is_file() or patch.stat().st_size > 16 * 1024 * 1024:
        raise ValueError('expected a regular patch of at most 16 MiB')
    with tempfile.TemporaryDirectory() as temp:
        env = dict(os.environ, GIT_INDEX_FILE=str(Path(temp) / 'index'))

        def git(*args: str, data: bytes | None = None) -> bytes:
            return subprocess.check_output(['git', *args], env=env, timeout=90, input=data)

        git('read-tree', base)
        if patch.stat().st_size:
            git('apply', '--cached', '--whitespace=nowarn', '--', str(patch.resolve()))
        delta = git('diff', '--cached', '--raw', '--no-abbrev', '--no-renames', '-z', base).decode().split('\0')[:-1]
        fields = iter(delta)
        for header, name in zip(fields, fields, strict=True):
            old, new, src, dst, status = header[1:].split()
            if (old not in {'100644', '000000'} or new not in {'100644', '000000'} or
                    status not in {'A', 'M', 'D'} or not _allowed(kind, name, status)):
                raise ValueError(f'{kind} cannot deliver {status} {name!r} ({old} to {new})')
            if status != 'D':
                blob = git('cat-file', 'blob', dst)
                if b'\0' in blob:
                    raise ValueError(f'binary change in {name}')
                if kind == 'shake':
                    _imports(name, git('cat-file', 'blob', src), blob)
                if kind == 'catedra' and name == str(catalogue.PROBLEMS_JSON):
                    # The chair cannot submit README edits. Render just the derived table
                    # with the trusted checkout's code and the base's editorial text.
                    path = str(catalogue.README)
                    text = git('show', f'{base}:{path}').decode()
                    rendered = catalogue.catalogue_readme(text, json.loads(blob)['problems'])
                    oid = git('hash-object', '-w', '--stdin', data=rendered.encode()).decode().strip()
                    git('update-index', '--cacheinfo', '100644', oid, path)
        if kind == 'solver' and not delta:
            raise ValueError('empty solver proposal')
        return git('write-tree').decode().strip()


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('kind', choices=('shake', 'catedra', 'solver'))
    cli.add_argument('patch', type=Path)
    cli.add_argument('base')
    args = cli.parse_args()
    print(tree(args.kind, args.patch, args.base))
