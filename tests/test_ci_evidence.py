"""Acceptance depends on exact coverage, not just successful child processes."""
import json
import os
from pathlib import Path
import re
import subprocess

import pytest

from tools.verify import ci_evidence as evidence


def test_only_proven_docs_can_avoid_compilation():
    def compile(*paths, **options):
        flags = {'pull_request': True, 'reuse': True, 'trusted': True, **options}
        return evidence.decision(set(paths), **flags)['compile']

    assert not compile('README.md', 'docs/manual.md')
    assert compile('README.md', trusted=False)
    assert compile('README.md', reuse=False)
    assert compile('README.md', pull_request=False)
    assert compile('README.md', 'unknown')
    assert compile('docs/landmarks.toml')
    assert compile('verification_ledger.json')
    assert compile()
    for pin in evidence.PIN_FILES:
        assert evidence.decision({pin}, pull_request=True, reuse=True, trusted=True)['replay']


def test_matrix_and_receipts_partition_the_inventory():
    entries = [{'id': 'first', 'key': 'A'}, {'id': 'second', 'key': 'B'}]
    base = {'first': 'A', 'second': 'old', 'removed': 'C'}
    shadow = evidence.comparator_plan(entries, base, False)
    assert shadow['matrix'] == entries and shadow['candidates'] == ['first']
    plan = evidence.comparator_plan(entries, base, True)
    assert plan['matrix'] == entries[1:]
    receipt = dict(entries[1], revision='merge', status='passed')
    assert evidence.judge(plan, [receipt], 'merge')['keys'] == {'first': 'A', 'second': 'B'}
    for bad in ([], [receipt, receipt], [dict(receipt, key='old')], [dict(receipt, revision='head')],
                [dict(receipt, id='first')], [dict(receipt, status='cancelled')]):
        with pytest.raises(ValueError):
            evidence.judge(plan, bad, 'merge')
    unchanged = evidence.comparator_plan(entries, {'first': 'A', 'second': 'B'}, True)
    assert not unchanged['matrix']
    assert evidence.judge(unchanged, [], 'merge')['reused'] == ['first', 'second']
    for bad in ([], entries * 2):
        with pytest.raises(ValueError):
            evidence.comparator_plan(bad, {}, True)


def test_reexecution_binds_the_revision_and_the_mathematical_result():
    rows = {'a': dict(verified_at_commit='tested', audit={'axioms': ['propext']})}
    submitted = {'a': dict(verified_at_commit='author', audit=rows['a']['audit'])}
    assert evidence.benchmark_checks(rows, submitted, 'tested', 1)['receipts'] == rows
    with pytest.raises(ValueError, match='revision'):
        evidence.benchmark_checks(rows, submitted, 'old', 1)
    with pytest.raises(ValueError, match='count'):
        evidence.benchmark_checks({}, submitted, 'tested', 1)
    with pytest.raises(ValueError, match='inconsistent submitted audit'):
        evidence.benchmark_checks(rows, {'a': {'audit': {'axioms': []}}}, 'tested', 1)


def test_submitted_rows_are_not_proof_of_themselves():
    original = {'A': {'input_hash': 'a'}, 'B': {'input_hash': 'b'}}
    changed = {'A': {'input_hash': 'a'}, 'B': {'input_hash': 'new'}, 'C': {'input_hash': 'c'}}
    assert evidence.trusted_rows(changed, original) == {'A': original['A']}
    assert not evidence.trusted_rows(changed, {})


@pytest.mark.parametrize('kind', ['assurance', 'verification'])
def test_promotion_refuses_substitution_and_incomplete_inventory(tmp_path: Path, kind: str):
    artifacts = {}
    for filename in evidence.FILES[kind]:
        target = tmp_path / filename
        target.write_text(json.dumps({'revision': 'main', 'artifact': filename}))
        artifacts[filename] = evidence.digest(target)
    manifest = tmp_path / f'{kind}.json'
    report = {'schema': 1, 'revision': 'main', 'status': 'passed', 'artifacts': artifacts}
    evidence.write(manifest, report)
    assert evidence.validate(tmp_path, kind, 'main')['artifacts'] == artifacts
    with pytest.raises(ValueError, match='invalid'):
        evidence.validate(tmp_path, kind, 'other')
    target = tmp_path / evidence.FILES[kind][0]
    target.write_text('different evidence')
    with pytest.raises(ValueError, match='digest'):
        evidence.validate(tmp_path, kind, 'main')
    del artifacts[target.name]
    evidence.write(manifest, report)
    with pytest.raises(ValueError, match='inventory'):
        evidence.validate(tmp_path, kind, 'main')


def test_source_evidence_requires_disjoint_complete_coverage(tmp_path, monkeypatch):
    files = [Path('A.lean'), Path('B.lean')]
    monkeypatch.setattr(evidence.proof_integrity, 'discover_sources', lambda _: files)
    for path in files:
        (tmp_path / path).write_text(str(path))
    inputs = {str(path): evidence.digest(tmp_path / path) for path in files}
    reports = [dict(revision='main', status='passed', source_mode='all', source_sha256=inputs,
                    compiled={'status': 'passed'}, source_audits=[dict(source=name, status='passed')])
               for name in inputs]
    combined = evidence.combine_sources(reports[::-1], 'main', tmp_path)
    assert combined['source_files'] == list(inputs)
    for incomplete in (reports[:1], reports * 2, [reports[0], dict(reports[1], revision='other')]):
        with pytest.raises(ValueError):
            evidence.combine_sources(incomplete, 'main', tmp_path)


def test_replay_cannot_substitute_one_module_for_another():
    expected = ['Private', 'Parent', 'Parent.Child']
    for bad in (expected[1:], expected + ['Other'], ['Private', 'Parent', 'Parent']):
        with pytest.raises(ValueError, match='coverage'):
            evidence.coverage(expected, bad)


def test_a_ledger_commit_reuses_only_the_run_that_proposed_it(tmp_path: Path, monkeypatch):
    """Same tree, workflow files included, and same receipts; any other difference is checked."""
    monkeypatch.chdir(tmp_path)
    Path('verification_ledger.json').write_text('verified rows')
    monkeypatch.setattr(evidence.ci_inputs, '_ls_tree', lambda: [
        '100644 blob a\t.github/workflows/build.yml', '100644 blob old\tverification_ledger.json'])
    evidence.write(Path('accepted.json'), evidence.accept('first'))
    tree, rows = evidence.accept('second')['tree'], evidence.digest(Path('verification_ledger.json'))
    assert evidence.accepted_before(tmp_path, tree, rows)
    assert not evidence.accepted_before(tmp_path, 'another tree', rows)
    assert not evidence.accepted_before(tmp_path, tree, 'edited rows')
    assert not evidence.accepted_before(tmp_path / 'missing', tree, rows)
    evidence.write(Path('accepted.json'), dict(evidence.accept('first'), status='failed'))
    assert not evidence.accepted_before(tmp_path, tree, rows)


@pytest.mark.parametrize('event, stale, reused', [
    ('pull_request', 0, True), ('push', 0, False), ('merge_group', 0, False), ('pull_request', 2, False)])
def test_main_and_stale_rows_are_never_covered_by_an_earlier_run(tmp_path, monkeypatch, event, stale, reused):
    monkeypatch.chdir(tmp_path)
    Path('verification_ledger.json').write_text('rows')
    monkeypatch.setenv('RUNNER_TEMP', str(tmp_path))
    monkeypatch.setenv('GITHUB_OUTPUT', str(tmp_path / 'output'))
    monkeypatch.setattr(evidence.ci_inputs, '_ls_tree', lambda: ['100644 blob a\tA.lean'])
    monkeypatch.setattr(evidence.ci_inputs, 'comparator_entries', lambda: [{'id': 'first', 'key': 'A'}])
    monkeypatch.setattr(evidence, '_ledger_plan', lambda *_: {
        'scope': 'stale', 'count': 90, 'stale': stale, 'large': True})
    (tmp_path / 'accepted').mkdir()
    evidence.write(tmp_path / 'accepted/accepted.json', evidence.accept('first'))
    evidence.plan('', False, event, tmp_path / 'plan')
    output = dict(line.split('=') for line in (tmp_path / 'output').read_text().splitlines())
    matrix = evidence.read(tmp_path / 'plan/challenges.json')['matrix']
    if reused:
        assert (output['compile'], output['count'], output['large'], matrix) == ('false', '0', 'false', [])
    else:
        assert (output['compile'], output['count'], output['large']) == ('true', '90', 'true') and matrix


def test_every_job_of_the_build_is_part_of_the_verdict():
    text = (Path(__file__).parents[1] / '.github/workflows/build.yml').read_text()
    jobs = dict(re.findall(r'(?ms)^  ([a-z]+):\n(.*?)(?=^  [a-z]+:\n|\Z)', text.split('\njobs:\n')[1]))
    needs = re.search(r'needs: \[(.*?)\]', jobs['reconcile'])[1].split(', ')
    assert set(needs) == set(jobs) - {'reconcile', 'ledger', 'verification'}
    for name in needs:
        assert f'.{name}.result == ' in jobs['reconcile'], name


def test_a_forks_run_is_never_taken_for_this_branchs_own(tmp_path):
    """The lookup step, run as written: a fork may own a run on the same commit and forge its artifact."""
    text = (Path(__file__).parents[1] / '.github/workflows/build.yml').read_text()
    query = re.search(r"--jq '(\.workflow_runs\[\].*?)'\)", text, re.DOTALL)[1]
    ours = {'full_name': 'owner/library'}
    runs = [dict(id=1, head_repository={'full_name': 'fork/library'}, head_branch='topic'),
            dict(id=2, head_repository=ours, head_branch='other'), dict(id=3, head_repository=None, head_branch='topic'),
            dict(id=4, head_repository=ours, head_branch='topic')]
    result = subprocess.run(['jq', query], input=json.dumps({'workflow_runs': runs}), text=True, capture_output=True,
                            env={**os.environ, 'GITHUB_REPOSITORY': 'owner/library', 'HEAD_REF': 'topic'})
    assert result.stdout.split() == ['4'], result.stderr


def _run(event, status, conclusion='', branch='main', id=0):
    return dict(event=event, status=status, conclusion=conclusion, headBranch=branch, databaseId=id)


@pytest.mark.parametrize('answers,looks,push,dispatch', [
    ([[_run('push', 'queued')], [_run('push', 'in_progress')], [_run('push', 'completed', 'success', id=7)]], 3, '7', ''),
    ([[_run('push', 'completed', 'failure'), _run('workflow_dispatch', 'in_progress', branch='fix')],
      [_run('push', 'completed', 'failure', id=7), _run('workflow_dispatch', 'completed', 'success', 'fix', 8)]], 2, '', '8'),
    ([[_run('push', 'in_progress')], [_run('push', 'completed', 'failure', id=7)]], 2, '', ''),
    # Nothing to wait for: a finished base, no run at all, or runs that are not the base's own.
    ([[_run('push', 'completed', 'success', id=7), _run('workflow_dispatch', 'in_progress', id=8)]], 1, '7', ''),
    ([[]], 1, '', ''),
    ([[_run('pull_request', 'in_progress'), _run('push', 'completed', 'success', 'topic', 9)]], 1, '', ''),
])
def test_a_pull_request_waits_while_its_base_is_building(tmp_path, answers, looks, push, dispatch):
    """The wait, run as written, with GitHub's successive answers; `sleep` is a stub. The run comes
    from the last answer, not from another query: in the two minutes around the end of main's build
    the two can disagree."""
    text = (Path(__file__).parents[1] / '.github/workflows/build.yml').read_text()
    wait = re.search(r'(?ms)^ +for _ in \{1\.\.60\}; do\n.*?^ +done\n +built\(\).*?\n', text)[0]
    for i, answer in enumerate(answers, 1):
        (tmp_path / f'{i}.json').write_text(json.dumps(answer))
    stubs = ('looks=0; sleep() { looks=$((looks + 1)); }\n'
             'gh() { jq -r "${@: -1}" "$((looks + 1)).json"; }\n')
    script = f'{stubs}{wait}echo "looks $((looks + 1)) push $(built push) dispatch $(built workflow_dispatch)"'
    result = subprocess.run(['bash', '-euo', 'pipefail', '-c', script], cwd=tmp_path, text=True,
                            capture_output=True, env={**os.environ, 'BASE_REF': 'main', 'BASE_SHA': 'a' * 40})
    assert result.returncode == 0, result.stderr
    assert result.stdout.splitlines()[-1] == f'looks {looks} push {push} dispatch {dispatch}'
