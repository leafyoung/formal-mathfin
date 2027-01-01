## Summary

<!-- One paragraph: what theorem / doc / tooling change does this add, and why. -->

<!-- The blueprint node(s) this delivers or advances, on its own line (a bot reads it).
If it delivers a frontier node, tag the declaration in MathFinLib/Blueprint.lean with the same
label and remove the entry from docs/blueprint_frontier.toml in this PR. -->

Blueprint: thm:<node-label>

## Checklist

### Attribution

- [ ] New files name you on both the `Copyright` and the `Authors:` line, not a name copied from another module's header.
- [ ] Commits are authored under your own name, and you are listed under Contributors in `README.md`.

### For Lean proof contributions

- [ ] Proof lives in `MathFinLib/<Layer>/…/<Module>.lean`, not inlined in JSON (unless it's a single-line library wrapper).
- [ ] `@[expose] public section` present in the module after the docstring.
- [ ] `#print axioms <myTheorem>` shows only `[propext, Classical.choice, Quot.sound]` — no `sorryAx`.
- [ ] **`lake build && lake lint`** both exit cleanly. CI runs the linter and `lake build` does
      not — a green build alone will still go red on a missing `def` docstring or an unused
      argument. Every `def`, `structure` and `inductive` needs a doc comment.
- [ ] If the public API changes incompatibly, `docs/api-changes.toml` records the exact transition
      and the summary explains how callers migrate.
- [ ] `./scripts/lean-check.sh MathFinLib/<Layer>/…/<Module>.lean` returns `"success": true`.
- [ ] For each new foundational result, link a named proof in `MathFinLibExamples/Applications/`
      that uses the public API to solve a further problem. State the inputs and limits.
- [ ] Each new module follows the [layers](../docs/architecture.md) and has a consumer:
      another module's declaration, a worked proof or a theorem cited in a benchmark proof.
      Name the consumer; an import alone does not count.

### For corpus changes

- [ ] Add or update the re-export in `benchmarks/*.json`.
- [ ] `metadata.formalization_status` set to `full` / `library_wrapper` / `reduced_core` (never `placeholder` to merge).
- [ ] State any narrowing in `description` and detail it in `metadata.formalization_scope`.
      Record ported, vendored or model-drafted work in `metadata.provenance`. All three ship
      with the dataset; provenance is not a substitute for scope.
- [ ] `docs/coverage.md` updated when an entry's status or scope changes.
- [ ] `python3 -m tools.verify.axiom_audit_gen --write` re-run (regenerates `MathFinLib/AxiomAuditGen.lean`).

### For research claims

- [ ] Reconcile the [catalogue](../docs/research-problems/README.md) and any survey entry.
      Link the pre-proof pin and independent review for a new solution. Label partial results as such.

### Verification

- [ ] For library or benchmark edits, `python3 -m tools.verify.ledger status --strict` exits 0 on the final head, including any bot refresh.
- [ ] The [host checks](../CONTRIBUTING.md#7-gates) pass in a full checkout.

### For documentation contributions

- [ ] No dead relative links introduced.
- [ ] File referenced from `docs/README.md` or the appropriate index if it is new.

### For Python tooling contributions

- [ ] Host-side, Python stdlib only (no new deps unless discussed).
- [ ] The host checks pass and CI runs the compiled fixtures without skips.

## Related issues

Closes #
