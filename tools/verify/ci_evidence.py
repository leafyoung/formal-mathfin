"""Plan the work for one revision and reconcile the evidence before promotion.

Only an exact, successful main push can supply a baseline. Missing evidence costs a
recheck, never a pass. The caller selects the run; this module checks its contents.
"""
from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
from typing import Any

from . import ci_inputs, ledger, library, proof_integrity

INDEXES = ('decl-index.json', 'api-index.json', 'examples-index.json', 'frontier-index.json')
FILES = {
    'verification': (*INDEXES, 'proof-integrity.json', 'comparators.json', 'ledger-plan.json',
                     'benchmark-checks.json'),
    'assurance': ('doppio.json', 'replay.json', 'comparators.json', 'fragment-build.json', 'all-sources.json'),
}
PIN_FILES = {'lean-toolchain', 'lake-manifest.json', 'lakefile.lean'}


def read(path: Path):
    return json.loads(path.read_bytes())


def write(path: Path, obj) -> None:
    path.write_text(json.dumps(obj, sort_keys=True, separators=(',', ':')) + '\n')


def digest(path: Path) -> str:
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def git(*args: str) -> bytes:
    return subprocess.check_output(['git', *args])


def require(condition, message: str) -> None:
    if not condition:
        raise ValueError(message)


def coverage(expected, observed) -> None:
    counts = Counter(observed)
    wanted = set(expected)
    require(wanted and len(wanted) == len(expected), 'empty or duplicate expected inventory')
    require(counts == Counter(wanted), f'incomplete coverage: missing={sorted(wanted - counts.keys())}, '
            f'unexpected={sorted(counts.keys() - wanted)}, duplicates={sorted(k for k, n in counts.items() if n > 1)}')


def decision(paths: set[str], *, trusted: bool, pull_request: bool, reuse: bool) -> dict[str, bool]:
    # Do not infer safety by excluding a list of dangerous paths. A new file type
    # is a full build until its impact is understood. Even Markdown runs host gates.
    docs = bool(paths) and all(p in {'README.md', 'CONTRIBUTING.md', 'CODE_OF_CONDUCT.md'}
                               or (p.startswith('docs/') and p.endswith('.md')) for p in paths)
    candidate = pull_request and trusted and docs
    return dict(docs_only=candidate, compile=not (candidate and reuse),
                replay=bool(paths & (PIN_FILES | {'scripts/kernel-replay.sh', 'scripts/replay-module.lean',
                                                '.github/workflows/kernel-replay.yml'})))


def comparator_plan(entries: list[dict[str, str]], prior: dict[str, str], reuse: bool) -> dict[str, Any]:
    keys = {item['id']: item['key'] for item in entries}
    coverage(keys, [item['id'] for item in entries])
    for entry in entries:
        require(re.fullmatch(r'[a-zA-Z0-9_.-]+', entry['id']), 'invalid challenge id')
    same = {k: v for k, v in keys.items() if prior.get(k) == v}
    reused = same if reuse else {}
    return dict(expected=keys, candidates=sorted(same), reused=reused,
                matrix=[x for x in entries if x['id'] not in reused])


def judge(plan: dict[str, Any], receipts: list[dict[str, str]], revision: str) -> dict[str, Any]:
    expected = plan['expected']
    coverage(expected, [*plan['reused'], *(x['id'] for x in receipts)])
    for item in receipts:
        require(item['revision'] == revision and item['key'] == expected[item['id']]
                and item['status'] == 'passed', 'unmatched comparator receipt')
    require(all(expected[k] == v for k, v in plan['reused'].items()), 'invalid reused result')
    return dict(revision=revision, status='passed', keys=expected, reused=sorted(plan['reused']),
                shadow_checked=sorted(set(plan['candidates']) - plan['reused'].keys()))


def validate(directory: Path, kind: str, revision: str) -> dict[str, Any]:
    obj = read(directory / f'{kind}.json')
    require(obj['revision'] == revision and obj['status'] == 'passed' and obj['schema'] == 1,
            f'invalid {kind} manifest for {revision}')
    require(set(obj['artifacts']) == set(FILES[kind]), 'wrong evidence inventory')
    for name, sha in obj['artifacts'].items():
        path = directory / name
        require(not path.is_symlink() and digest(path) == sha, f'wrong digest: {name}')
    return obj


def manifest(directory: Path, kind: str, revision: str) -> None:
    require(git('rev-parse', 'HEAD').decode().strip() == revision, 'different checkout')
    for name in FILES[kind]:
        obj = read(directory / name)
        if name == 'ledger-plan.json':
            require(obj['total'] > 0 and obj['fresh'] == obj['total'] and not obj['selected'],
                    'ledger still needs verification')
        elif name == 'fragment-build.json':
            from .corpus import iter_entries
            coverage([entry['id'] for _, entry in iter_entries()], list(obj))
            require(all(row['verified_at_commit'] == revision for row in obj.values()),
                    'wrong release sweep revision')
        else:
            require(obj['revision'] == revision, f'wrong revision in {name}')
            if name not in INDEXES:
                require(obj['status'] == 'passed', f'failed: {name}')
            if name == 'doppio.json':
                require(obj['scope'] == 'landmarks', 'missing landmark certification')
            if name == 'all-sources.json':
                require(obj['source_mode'] == 'all', 'incomplete source audit')
            if name == 'comparators.json':
                require(obj['keys'] == {e['id']: e['key'] for e in ci_inputs.comparator_entries()},
                        'comparator inventory mismatch')
    write(directory / f'{kind}.json', dict(schema=1, revision=revision, status='passed',
          run_id=os.environ['GITHUB_RUN_ID'], attempt=os.environ['GITHUB_RUN_ATTEMPT'],
          toolchain=Path('lean-toolchain').read_text().strip(),
          inputs={file: digest(Path(file)) for file in (*PIN_FILES, ci_inputs.LEDGER)},
          artifacts={name: digest(directory / name) for name in FILES[kind]}))
    validate(directory, kind, revision)


def benchmark_checks(rows: dict, submitted: dict, revision: str, count: int) -> dict:
    # A locally compiled binary need not be byte-identical to a runner build.
    # Preserve the actual runner receipts, and require the same mathematical audit.
    require(len(rows) == count, 'wrong benchmark receipt count')
    for tid, row in rows.items():
        require(row['verified_at_commit'] == revision, f'{tid}: wrong verification revision')
        if submitted:
            require(row['audit'] == submitted[tid]['audit'], f'{tid}: inconsistent submitted audit')
    return dict(revision=revision, status='passed', receipts=rows)


def trusted_rows(proposed: dict[str, Any], base: dict[str, Any]) -> dict[str, Any]:
    """A proposed ledger edit is data to verify, not permission to skip verification."""
    return {key: row for key, row in proposed.items() if base.get(key) == row}


def accept(revision: str) -> dict[str, Any]:
    """What a run that passed records beside the ledger it proposes: the tree it checked and that
    ledger. The commit that adds the ledger changes neither."""
    return dict(schema=1, revision=revision, status='passed',
                tree=ci_inputs.tree_key(ci_inputs._ls_tree()), ledger=digest(Path(ci_inputs.LEDGER)))


def accepted_before(directory: Path, tree: str, ledger_hash: str) -> bool:
    """Whether an earlier run accepted this very tree, workflow files included, with these very
    receipts. Main never asks: it checks the merge itself."""
    path = directory / 'accepted.json'
    if not path.is_file():
        return False
    row = read(path)
    return (row['schema'], row['status'], row['tree'], row['ledger']) == (1, 'passed', tree, ledger_hash)


def _ledger_plan(out: Path, base: str, trusted: bool, pins: bool) -> dict[str, Any]:
    data = ledger.load_ledger()
    original, _ = ledger._plan(data, 'stale', 1)
    write(out / 'ledger-plan.json', original)
    # A full sweep ignores the verdicts but still uses the timing history.
    scope = 'all' if pins or not trusted else 'stale'
    count = original['total']
    if scope == 'stale':
        previous = json.loads(git('show', f'{base}:{ci_inputs.LEDGER}'))['entries']
        kept = trusted_rows(data['entries'], previous)
        count = original['selected']
        if kept != data['entries']:
            data['entries'] = kept
            masked, _ = ledger._plan(data, scope, 1)
            count = masked['selected']
    write(out / ci_inputs.LEDGER, data)
    return {'scope': scope, 'count': count, 'stale': original['selected'], 'large': count > 60}


def plan(base: str, reuse: bool, event: str, out: Path) -> None:
    out.mkdir()
    paths = set(os.fsdecode(p) for p in git('diff', '--no-renames', '--name-only', '-z', base, 'HEAD').split(b'\0') if p) if base else set()
    prior = {}
    baseline = Path(os.environ['RUNNER_TEMP']) / 'baseline'
    if base and (baseline / 'verification.json').exists():
        verified = validate(baseline, 'verification', base)
        ledger_hash = hashlib.sha256(git('show', f'{base}:{ci_inputs.LEDGER}')).hexdigest()
        require(verified['inputs'][ci_inputs.LEDGER] == ledger_hash, 'wrong ledger baseline')
        prior = read(baseline / 'comparators.json')['keys']
    tasks = decision(paths, trusted=bool(prior), pull_request=event == 'pull_request', reuse=reuse)
    current = ci_inputs.comparator_entries()
    checks = comparator_plan(current, prior, reuse)
    write(out / 'challenges.json', checks)
    # Always compare against the full decision before allowing a new reuse policy.
    print(f"Docs-only candidate: {tasks['docs_only']}; {len(checks['candidates'])}/{len(current)} "
          f"comparator input sets unchanged; reusing {len(checks['reused'])}.")
    results: dict[str, Any] = dict(tasks)
    if event != 'independent':
        results.update(_ledger_plan(out, base, bool(prior), bool(paths & PIN_FILES)))
        if results['count']:
            results['compile'] = True
    if (event == 'pull_request' and results['stale'] == 0 and accepted_before(
            Path(os.environ['RUNNER_TEMP']) / 'accepted', ci_inputs.tree_key(ci_inputs._ls_tree()),
            digest(Path(ci_inputs.LEDGER)))):
        print('An earlier run accepted this tree and proposed this ledger; its checks stand.')
        write(out / 'challenges.json', comparator_plan(current, {x['id']: x['key'] for x in current}, True))
        results.update(compile=False, replay=False, count=0, large=False)
    print(f"Computed plan: {results}")
    with open(os.environ['GITHUB_OUTPUT'], 'a') as output:
        for key, value in results.items():
            print(f'{key}={json.dumps(value) if isinstance(value, bool) else value}', file=output)


def combine_sources(reports: list[dict], revision: str, root: Path) -> dict:
    """Recompute the inventory independently; reordered or missing shards cannot hide a file."""
    files = proof_integrity.discover_sources(root)
    hashes = {str(path): digest(root / path) for path in files}
    audits = []
    require(reports, 'no source reports')
    for report in reports:
        require(report['revision'] == revision and report['status'] == 'passed'
                and report['source_mode'] == 'all' and report['source_sha256'] == hashes
                and report['compiled'] == reports[0]['compiled'], 'different source audit inputs')
        for audit in report['source_audits']:
            require(audit['status'] == 'passed', 'failed source audit')
            audits.append(audit)
    coverage(hashes, [row['source'] for row in audits])
    return {**reports[0], 'source_files': list(hashes),
            'source_audits': sorted(audits, key=lambda row: row['source'])}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest='action', required=True)
    commands.add_parser('accept')
    for name in ('validate', 'manifest'):
        cmd = commands.add_parser(name)
        cmd.add_argument('directory', type=Path)
        cmd.add_argument('kind', choices=FILES)
        cmd.add_argument('revision')
    cmd = commands.add_parser('plan')
    cmd.add_argument('--base', default='')
    cmd.add_argument('--reuse', action='store_true')
    cmd.add_argument('--independent', action='store_true')
    commands.add_parser('judge')
    commands.add_parser('replay')
    commands.add_parser('sources')
    commands.add_parser('benchmarks')
    args = parser.parse_args()
    if args.action in ('manifest', 'validate'):
        (manifest if args.action == 'manifest' else validate)(args.directory, args.kind, args.revision)
    elif args.action == 'plan':
        plan(args.base, args.reuse, 'independent' if args.independent else os.environ['GITHUB_EVENT_NAME'], Path('plan'))
    elif args.action == 'accept':
        write(Path('accepted.json'), accept(os.environ['GITHUB_SHA']))
    elif args.action == 'benchmarks':
        count = int(os.environ['COUNT'])
        rows = read(Path('fragment-build.json')) if count else {}
        submitted = {}
        if count and os.environ['STALE'] == '0':
            submitted = json.loads(git('show', f'HEAD:{ci_inputs.LEDGER}'))['entries']
        write(Path('benchmark-checks.json'), benchmark_checks(rows, submitted, os.environ['GITHUB_SHA'], count))
    elif args.action == 'sources':
        reports = [read(p) for p in Path('audited').glob('*/source.json')]
        write(Path('all-sources.json'), combine_sources(reports, os.environ['GITHUB_SHA'], Path('.')))
    elif args.action == 'judge':
        receipts = [read(p) for p in Path('judgments').glob('*/receipt.json')]
        write(Path('comparators.json'), judge(read(Path('challenges.json')), receipts, os.environ['GITHUB_SHA']))
    else:
        expected = [library.module_name(path) for path in library.modules()]
        observed = [m for p in Path('replayed').glob('*/modules.txt') for m in p.read_text().splitlines()]
        coverage(expected, observed)
        write(Path('replay.json'), dict(revision=os.environ['GITHUB_SHA'], status='passed', modules=sorted(observed)))


if __name__ == '__main__':
    main()
