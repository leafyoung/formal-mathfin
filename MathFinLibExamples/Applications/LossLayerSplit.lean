/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Risk.RiskSharing

/-!
# Two insurers share a loss: by layers or by quota

A pool loses `1` in one state and `2` in the other, and two insurers with CARA utilities share the
loss. By layers, the first insurer pays the first unit and the second pays the rest. By quota,
each pays a fixed fraction. Which treaty is efficient?

## Main results

* `not_isParetoOptimal_layers`: the layers are not Pareto optimal, whatever the risk aversions
  and the probabilities. The first insurer pays the same in both states and the second does not,
  so their ratios of marginal utility between the states differ.
* `isParetoOptimal_quota`: for risk aversions `1` and `3` the quotas `3/4` and `1/4` are Pareto
  optimal.

## References

* [K. Borch, *Equilibrium in a reinsurance market*][Borch1962]

## Tags

reinsurance, quota share, excess of loss, Pareto optimality, CARA utility, MSC 91G05, JEL G22
-/

@[expose] public section

namespace MathFinLib.Examples.LossLayerSplit

open MathFinLib.RiskSharing

variable {p : Fin 2 → ℝ}

/-- The treaty in which the first insurer pays the first unit of the loss and the second pays the
rest is not Pareto optimal. -/
theorem not_isParetoOptimal_layers {γ : Fin 2 → ℝ} (hγ : ∀ i, 0 < γ i) (hp : ∀ ω, 0 < p ω) :
    ¬ IsParetoOptimal (fun i ↦ caraUtility (γ i)) p ![-1, -2] ![![-1, -1], ![0, -1]] := by
  intro h
  obtain ⟨α, hα, lam, hlam⟩ := borch_of_isParetoOptimal
    ⟨fun i x ↦ (hasDerivAt_caraUtility (γ i) x).differentiableAt,
      fun i ↦ strictMono_caraUtility (hγ i), fun i ↦ strictConcaveOn_caraUtility (hγ i)⟩ hp h
  have h₁ : lam 0 = lam 1 := (hlam 0 0).symm.trans (hlam 0 1)
  have h₂ := (hlam 1 0).trans (h₁.trans (hlam 1 1).symm)
  simp only [(hasDerivAt_caraUtility _ _).deriv] at h₂
  have h₃ := Real.exp_injective
    (mul_left_cancel₀ (hγ 1).ne' (mul_left_cancel₀ (hα 1).ne' h₂))
  simp at h₃
  exact (hγ 1).ne h₃

/-- Insurers with risk aversions `1` and `3` who pay `3/4` and `1/4` of the loss share it
Pareto optimally. -/
theorem isParetoOptimal_quota (hp : ∀ ω, 0 ≤ p ω) :
    IsParetoOptimal (fun i ↦ caraUtility (![1, 3] i)) p ![-1, -2]
      ![![-(3 / 4), -(3 / 2)], ![-(1 / 4), -(1 / 2)]] := by
  convert isParetoOptimal_entropicSplit (γ := ![1, 3]) (by simp [Fin.forall_fin_two]) hp ![1, 2]
    using 1
  · simp
  · ext i ω
    fin_cases i <;> fin_cases ω <;> norm_num [sharedRiskAversion, Fin.sum_univ_two]

end MathFinLib.Examples.LossLayerSplit
