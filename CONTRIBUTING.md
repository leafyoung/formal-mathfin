# Contributing

This is a Lean 4 library of formally verified mathematical-finance theorems. A plain
`lake build` from the repository root is the canonical verification. Please follow the
[Code of Conduct](CODE_OF_CONDUCT.md).

This file holds the rules. [`docs/onboarding.md`](docs/onboarding.md) walks through a first
contribution from clone to merged pull request, and
[`docs/troubleshooting.md`](docs/troubleshooting.md) lists setup failures with their fixes.
Issues labelled
[`good first issue`](https://github.com/formal-applied-math/mathfinlib/issues?q=is%3Aopen+label%3A%22good+first+issue%22)
are the entry points; [`docs/issue-labels.md`](docs/issue-labels.md) explains the labels.
Terms such as corpus, entry, frontier and ledger are defined in
[`docs/glossary.md`](docs/glossary.md).

## 1. Find what the library already has

Before writing a theorem, a definition, a tool or a doc, search for it. Search in this order:

1. The library itself. The declaration index is the environment's own record of every MathFinLib
   declaration (statement, docstring, uses). Search it with
   `python3 -m tools.verify.find forward measure`, `--mentions IsEMM` or
   `--used-by MathFinLib.X`; `python3 -m tools.verify.find --help` shows where to get a current
   index. Then grep `MathFinLib/` and read the module docstrings of the area you are entering.
2. BrownianMotion, Degenne's package, which the Brownian and Itô material builds on.
3. Mathlib (`scripts/loogle.sh`, or grep the pinned sources).

New work extends or instantiates what it finds. If an existing statement is too narrow,
generalise it and make the old one an instance. Do not build a parallel object beside it. When a
duplicate is removed, every caller moves to the surviving name, benchmark snippets included, and
no alias is left behind.

## 2. Where a result lives

One concept has one home. The source tree is layered, and imports point one way
(`tools/verify/layers.py`, enforced by `tests/test_architecture.py`):

- `Probability/`: the roots (martingales, Brownian and Itô calculus, Girsanov, jumps, Gaussian
  and other laws, dependence). It imports only Mathlib, BrownianMotion and itself, and is
  Mathlib-shaped.
- `Contracts/`: the payoff language, with no model.
- `Pricing/`: the pricing functional (EMMs, the FTAPs, state prices, numéraires, replication,
  superhedging, the value of a contract).
- the limbs `Models/`, `Risk/`, `Choice/`, `Insurance/`, `Markets/`.

A limb imports another limb only through a declared edge in `layers.EDGES`. A theorem that joins
two places lives in the module that uses it; there is no bridges directory.
[`docs/organization.md`](docs/organization.md) explains the organization.

Every module imports a library module or is imported by one. It also needs a
[consumer](docs/architecture.md#module-consumers); an import alone is not use.
A new module stands on what the library has (the normal law `Phi`,
`valueAtRisk`, `bsCallPrice`, the numéraire, `zcbPrice`, and so on). A formula the library can derive is
derived, not posited. A module that connects to nothing needs a bridge: a proved theorem tying it
to the library's objects.

Worked demonstrations go in `MathFinLibExamples/` and API checks in `MathFinLibTest/`. Both import only
`MathFinLib`, and nothing in `MathFinLib/` imports them. [`docs/design.md`](docs/design.md) states the
rules for definitions and statements: a term called a price, an expectation or a probability
carries the conditions that make it one.

For a foundational theorem, show how a reader can use it to answer another question. Add a
named public theorem in [Applications](MathFinLibExamples/Applications/) or extend an existing
application. Give the inputs, their sources, the conclusion and its limits. Use the public API,
including the existing contract or market definitions. Include the file in its aggregate module.
CI traces calls to public theorems across all areas of the library. A signature check or a
restatement of the theorem belongs in `MathFinLibTest/` and cannot serve as its application.

## 3. Module header and attribution

A module opens with the copyright block, then the `module` keyword, its `public import`s, the
module docstring, and `@[expose] public section`. `MathFinLib/Models/Binomial/Model.lean` is a
complete example. Without `@[expose] public section` the declarations are module-private:
importers see nothing while the build stays green (`tests/test_corpus.py` checks this). A module
that imports no other library module starts with `public import MathFinLib.Init`.

Put your own name on both the `Copyright (c) YEAR <name>` and the `Authors: <name>` line. The
copyright is yours, and a header copied from a neighbouring module carries someone else's name.
Commit under your own name. Contributions are merged with a merge commit, never squashed, so the
history credits you. If your git name differs from the one in your headers, add a line to
`.mailmap`. In your first pull request, add a linked GitHub avatar under Contributors in
`README.md` with your name as its alt text, and a line in `docs/contributors.md` saying what you
contributed (`tests/test_attribution.py` checks the README).

If your result is on paper somewhere, cite that work, also when you found your proof without it. For
an open problem of the catalogue, search GitHub as well as arXiv for an earlier proof, and say in the
pull request what you searched ([how a solution is recorded](docs/research-problems/README.md#how-a-solution-is-recorded)).

## 4. The documentation standard

Every module docstring has Mathlib's layout, checked by `tools/verify/doc_standard.py`:
`# Title`, a summary, `## Main definitions` and `## Main results` listing the public
declarations, then `## References` and `## Tags`. A reference cites a key of
`docs/references.bib` as `* [Author, *Title*][Key], §2.3`. Tags are search terms followed by
subject codes from `docs/subjects.toml`, for example `MSC 91G20, JEL G13`. A missing section
raises a ratchet count and fails CI.

## 5. The corpus entry

A theorem that belongs in the corpus gets an entry in the benchmark file for its area
(`benchmarks/*.json`, for example `black_scholes.json` or `risk_measures.json`). The proof stays in
`MathFinLib/`; the entry is a 5 to 25 line snippet that imports the module, restates the statement and
cites the library lemma. Only a single-line wrapper may stay inline.

- `metadata.formalization_status` is `full`, `library_wrapper` or `reduced_core`. `full` is derived
  from honest hypotheses. `library_wrapper` applies a named Mathlib or BrownianMotion lemma whose
  statement matches. `reduced_core` is a narrower check and says so. A `full` entry whose proof is
  a definitional `rfl` is rejected.
- `description` states what the Lean proves, not the textbook theorem it is named after, and
  `metadata.formalization_scope` discloses any narrowing in full. Both are published in the
  dataset, so neither may claim more than the statement.
- An entry touching a catalogued open problem (`docs/research-problems/`) says it solves the
  problem only when its snippet restates the pinned statement that the comparator checks
  (`docs/research-problems/README.md`, "How a solution is recorded"). An entry that proves a case,
  or a weaker form, names that case and does not claim the problem.
- A proof that was ported, vendored or drafted by a model records where it came from in
  `metadata.provenance` (`source`, `upstream`, `note`, `model`). The dataset publishes it beside
  `formalization_scope`.
- The verification ledger (`verification_ledger.json`) binds a check to the snippet, imports,
  pins, verifier, compiled inputs and axiom audit. After any `MathFinLib/` or benchmark edit, run
  `python3 -m tools.verify.ledger status --strict`. A historical input hash alone is not proof
  evidence. For a small change, stop `lean-repl`, build the current library in the verify service,
  then run `python3 -m tools.verify.ledger verify`. Leave large sweeps to the runners.
- A `library_wrapper` entry also needs a row in `UPSTREAM_CITATIONS`
  (`tools/verify/axiom_audit_gen.py`) naming, fully qualified, the upstream theorems it uses.
- Regenerate the exhaustive axiom audit after any benchmark edit:
  `python3 -m tools.verify.axiom_audit_gen --write`.
- Every `full` theorem depends only on `propext`, `Classical.choice` and `Quot.sound`. Check with
  `#print axioms myTheorem`; `sorryAx` means a gap.

`python3 -m tools.verify.coverage_report` prints the current split by status.

## 6. The blueprint link

The [blueprint](docs/blueprint.md) is the map of results. A math issue (`type:proof`,
`type:research`, `open-problem`) carries a body line `Blueprint: <label>` naming the node it
advances. A result that is not on the blueprint gets an entry in `docs/blueprint_frontier.toml`
first. A pull request that delivers a frontier node tags the declaration in
`MathFinLib/Blueprint.lean` under the same label and deletes the frontier entry.
`python3 -m tools.verify.blueprint_issues check` holds both directions.

## 7. Gates

Use a full checkout with Git history, Node, jq and a clean Python 3.12 environment on Linux:

```bash
python3 -m pip install --require-hashes -r requirements/verify.txt
python3 -m pytest tests/ -q -m 'not compiled' --strict-skips
```

`build.yml` defers only the ledger-row presence test to the stricter receipt check. It runs
`lake build`, `lake lint`, the compiled fixtures in `lake env`, index, ratchet, proof and API
checks. `scripts/reproduce.sh` runs both test lanes in a clean Lean checkout. Unexpected
skips fail CI. A green Python run alone does not check proofs. The main files:

- `tests/test_corpus.py`: Lean-only code, no `sorry`, `@[expose] public section`, a declared
  `formalization_status` on every entry.
- `tests/test_values.py`: no forbidden tactics or text in `MathFinLib/`, no `rfl`-backed `full`
  entry, the blueprint spine inside the curated audit, and a byte-fresh `AxiomAuditGen.lean`.
- `tests/test_ledger.py`: every entry has a ledger row, and ids are unique.
- `tests/test_architecture.py`: layers, import direction and connectivity. After compilation,
  `python3 -m tools.verify.downstream check decl-index.json examples-index.json --require-landmarks --require-consumers`
  checks application proofs and module use with the two indexes from the same build.
- `python3 -m tools.verify.catedra check --base <base-sha>`: new catalogue solutions must match
  the independently reviewed target on the base. After changing the catalogue, regenerate its
  table with `python3 -m tools.verify.research_problems render`.
- `tests/test_doc_standard.py`: the docstring layout of section 4.
- `tests/test_ratchet.py`: no debt count (long files, duplicate statements, off-blueprint entries,
  layer violations) rises above its baseline in `ratchet.json`.
- `tests/test_attribution.py`: header names and the Contributors list, from git history.
- `tests/test_blueprint_issues.py` and `tests/test_taxonomy.py`: the issue and taxonomy links.

### Proof integrity

The build audits the compiled declarations of the library, worked applications, API clients and
comparator solutions. Lean follows axiom dependencies through types and values, including private
proofs, generated helpers and unused axioms. The allowed axioms are `propext`, `Classical.choice`
and `Quot.sound`. The comparator challenges and frontier statements have their own build path.
The source pass re-elaborates anonymous examples in changed Lean files and in files that already
contain examples. CI publishes the findings as the `proof-integrity` artifact.

After `lake build`, run the same check in the pinned environment with
`python3 -m tools.verify.proof_integrity --report proof-integrity.json --base <base-sha>`.
Use `--source-mode all` to re-elaborate every source in the audit scope, and `--jobs N` to
re-elaborate several files at once where memory allows, as CI does.

### Required check and promotion

`verification` covers pull requests, merge groups and main. A missing base, unknown change or
missing receipt never authorizes a skip. For a same-repository PR up to date with its base,
CI can commit refreshed rows. A superseded head fails; approve or rerun checks on the new head.
That run takes over the evidence of the one that proposed the rows when the merge tree, workflow
files included, and the rows are exactly the ones it accepted; anything else is checked in full.
For a fork, download `proposed-ledger`, review the delta and apply it on the branch. Submitted
rows that differ from verified main are checked again. Manual `ledger-sweep.yml` runs return a
`ledger-fragment-build` artifact; merge it on the identical checkout with
`python3 -m tools.verify.ledger merge-fragments --scope stale fragment-build.json` (use `all`
for an all-entry sweep). Never edit hashes by hand.

Rollout: migrate historical rows through a real full sweep. Leave `MATHFINLIB_REUSE` unset
while comparing `verification-plan` with completed judgments and builds on documentation,
proof, pin and automation changes. Investigate any failure on a proposed skip before setting
this repository variable to `true`. Unset it to return to shadow mode. Only exact input matches
against a verified main push can reuse comparator results. Only allowlisted documentation-only
PRs may omit compilation; main still builds. Manual and periodic independent checks ignore reuse.

After a green migration and a tested merge-group run, a maintainer can require **verification**
from GitHub Actions in a `main` ruleset, require a current PR or merge queue, and block force
pushes and deletion. Retain merge commits and author credit. Check write-token permissions and
review workflow changes before enforcing the rule. This checkout cannot enforce server settings.

For a release, dispatch `assurance.yml` at the verified main tip before `release.yml`. It uses
a fresh project build, full benchmark and source inventories, kernel replay, downstream clients,
independent comparators and Doppio for the landmarks plus three pilot results. Doppio is an
additional check, not a replacement for Lean. The separate `doppio.yml` also accepts `pilot`
and `library`. To replay, put the archived `doppio.json` beside `doppio.ndjson.gz` and run
`python3 -m tools.verify.doppio --replay DIRECTORY` from the same built revision. Verify release
assets with `gh attestation verify FILE --repo formal-applied-math/mathfinlib`, then check
`SHA256SUMS` in the unpacked archive. A changed main tip needs new evidence before publication.

### Public API stability

The declaration index artifact includes `api-index.json`. It records the exact exported types,
binder modes, universes, declaration kinds, import paths and public re-exports. CI compares this inventory
with the verified inventory at the exact base of a pull request or main push. New declarations
extend the next baseline automatically. `MathFinLibTest/ApiStability.lean` also compiles typed
clients across the library using `import MathFinLib`.

For an intentional compatibility change, record the exact transition shown by CI and its reason
in [`docs/api-changes.toml`](docs/api-changes.toml). Describe the change and how callers migrate in
the pull request. If the exact base has no retained artifact, run the `build` workflow for that
revision to regenerate it. Generate an inventory with
`MATHFINLIB_INDEX_REVISION=$(git rev-parse HEAD) lake exe mathfinlib_index --public-api api-index.json`.
Compare two inventories with `python3 -m tools.verify.public_api base/api-index.json api-index.json`
and pass the full commit SHAs with `--base-revision` and `--head-revision`. Include reviewed
transitions with `--changes docs/api-changes.toml`.

The pull request run summary also lists additions, removals, renames and changes in statement.
Use the [pull request template](.github/PULL_REQUEST_TEMPLATE.md).

A change to a pin file (`lean-toolchain`, `lakefile.lean`, `lake-manifest.json`) follows
[`docs/pin-bumps.md`](docs/pin-bumps.md).

## 8. Style

- One theorem per file when it is non-trivial; helper lemmas live in the same file as `private`.
- Write no comments by default. Add one when the reason is not visible: a hidden invariant, a
  workaround for a specific Mathlib behaviour. Identifiers carry the what.
- Match the surrounding tactic style. [`docs/patterns.md`](docs/patterns.md) catalogues the
  patterns and the Mathlib house-style golf idioms (a bare proof term over `by exact`, no
  hand-written coercions, minimal typeclass assumptions, fewer `have`s).
- Automation (`grind`, `nlinarith`, search tools) scouts; the merged proof shows why the statement
  is true. An opaque premise dump is not merged.
- Before finishing, read each docstring and description you touched against its statement. The
  build is green when the prose claims more than the statement proves, so nothing else catches it.

## 9. Upstream contributions

Drafts for Mathlib and BrownianMotion are written in a worktree of the target repository.
[`docs/upstreaming.md`](docs/upstreaming.md) records what has been submitted. Keep the in-tree
copy until the upstream pull request lands.
