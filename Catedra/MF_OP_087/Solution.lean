/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Risk.ThinRiskSharing

/-!
# MF-OP-087: the solution

The pinned statement of `Catedra/MF_OP_087/Challenge.lean`, repeated and proved by
`MathFinLib.ThinMarket.existsUnique_isEquilibrium`.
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
  obtain ⟨θ, h, hu⟩ := MathFinLib.ThinMarket.existsUnique_isEquilibrium hcard hδ hβ
  exact ⟨θ, ⟨h.total_pos, h.eq_bestResponse⟩, fun θ' h' ↦ hu θ' ⟨h'.1, h'.2⟩⟩
