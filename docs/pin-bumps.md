# Bumping the pins

The library builds against exact versions of Lean, Mathlib, BrownianMotion and the other Lake
packages. [`lean-toolchain`](../lean-toolchain), [`lakefile.lean`](../lakefile.lean) and
[`lake-manifest.json`](../lake-manifest.json) are the pin files. This page says when the pins move
and what has to be true before a bump merges.

## Cadence

A bump moves Lean, Mathlib and BrownianMotion together, as the recent ones did, to revisions that
build together. MathFinLib builds on BrownianMotion, so it cannot move to a Lean or Mathlib version
that BrownianMotion does not build on.

The bumps recorded in the history of `lean-toolchain` came 12 to 56 days apart:

| Date | Lean |
|---|---|
| 2026-05-27 | v4.30.0-rc2 |
| 2026-06-11 | v4.30.0 |
| 2026-06-23 | v4.31.0 |
| 2026-07-27 | v4.32.0 |
| 2026-09-09 | v4.33.0-rc1 |
| 2026-11-04 | v4.35.0 |
| 2026-12-01 | v4.36.0 |

Bump when BrownianMotion's `master` has moved to a newer Lean release, preferring a stable release
to a release candidate, and when a full re-verification (below) can be run. Do not bump for its
own sake: a bump restales the whole corpus.

For 4.36.0, BrownianMotion's upstream revision [`8fd8dc52`](https://github.com/RemyDegenne/brownian-motion/commit/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f)
used the second release candidate. The [stable port](https://github.com/raphaelrrcoelho/brownian-motion/commit/5c2a915460b5616089741b52c1d7fe9ed1b37b23)
on the maintainer's fork adapts six modules to stable Mathlib. Its upstream base had already
removed the separate Kolmogorov extension package after Mathlib absorbed it. A subsequent pin can return to upstream when it
includes a compatible port.

## What has to be true before it merges

1. **The library builds at the new pins.** The regular `build` workflow compiles and lints the
   library once, then shares the identified build with kernel replay and the benchmark sweep.
   `pin-bump.yml` is a manual build diagnostic, not authorization to merge.
2. **The axiom audit is regenerated.** Run `python3 -m tools.verify.axiom_audit_gen --write` and
   commit the result, so that `MathFinLib/AxiomAuditGen.lean` is byte-fresh
   (`tests/test_values.py` checks it) and every cited theorem still depends only on `propext`,
   `Classical.choice` and `Quot.sound`.
3. **The whole corpus is re-verified.** A pin bump changes the pin part of every entry's input
   hash. CI verifies the entire inventory, balances shards by observed duration and rejects
   missing, duplicate or stale receipts. A fresh PR head must pass after any bot commit.
   `python3 -m tools.verify.ledger status --strict` must exit 0. Never transfer results by
   changing a pin hash.
4. **The repository checks pass.** Follow [the gates](../CONTRIBUTING.md#7-gates). Check the
   Doppio binary, exporter version and negative controls against the new toolchain before release.

## Re-test the automation at each bump

[`CLAUDE.md`](../CLAUDE.md) records a verdict that depends on the Lean version: **`grind`** does not
close nonlinear real inequalities on the corpus sample. Re-test it when the pins move, and update
the note if the answer changed. The trials and the boundary are in [`patterns.md`](patterns.md).

## The values review

A bump does not itself require a values review. The review cadence is enforced separately:
`tests/test_values.py::test_values_review_is_current` fails once the corpus has grown more than
12 entries past the last recorded review ([`values-review.md`](values-review.md)). If a bump pull
request fails that test, the cause is corpus growth, not the bump.
