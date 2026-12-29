/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# MF-OP-087: the pinned statement

M. Anthropelos, C. Kardaras and G. Vichos, *Effective risk aversion in thin risk-sharing markets*
(Mathematical Finance 30(4), 2020; arXiv:1707.05096), study a market in which each trader `i` has a
risk tolerance `δ i > 0` and a pre-transaction beta `β i`, with `∑ i, β i = 1`, and reports a
tolerance in `[0, ∞]`. Theorem 3.4 says that there is exactly one Nash equilibrium when at most one
beta exceeds `1`, and a footnote conjectures the same in all cases.

The statement is the conjecture. `best δ β T` is the best response of a trader to the total report
`T` of the others: (2.3) of the source for `T` in `(0, ∞)`, and (2.6) for `T = ∞`. For `T = 0` the
source sets it to `∞` when `β > 1`. Here it is `∞` for every `β`, which changes nothing: if the
others report `0` in an equilibrium then their betas are at most `-1`, so that `β > 1`.
-/

@[expose] public section

open Finset
open scoped ENNReal

/-- **MF-OP-087: the thin risk-sharing market has exactly one Nash equilibrium**, for all
pre-transaction betas. -/
theorem MathFinLibFrontier.existsUnique_thin_market_equilibrium {ι : Type*} [Fintype ι]
    [DecidableEq ι] (hcard : 2 ≤ Fintype.card ι) (δ β : ι → ℝ) (hδ : ∀ i, 0 < δ i)
    (hβ : ∑ i, β i = 1) :
    let best (δ β : ℝ) (T : ℝ≥0∞) : ℝ≥0∞ :=
      if T = ∞ then ENNReal.ofReal (δ * (1 + β))
      else if T = 0 then ∞
      else if β ≤ -1 then 0
      else if β < 1 + T.toReal / δ then
        ENNReal.ofReal (δ * T.toReal * (1 + β) / (T.toReal + δ * (1 - β)))
      else ∞
    ∃! θ : ι → ℝ≥0∞, 0 < ∑ i, θ i ∧ ∀ i, θ i = best (δ i) (β i) (∑ j ∈ univ.erase i, θ j) := by
  sorry
