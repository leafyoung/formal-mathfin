/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# The square-root-of-time rule overstates the least risk

A stock has the drift `m`, the volatility `σ` and the Sharpe ratio `θ = (m - r) / σ` per year. The
square-root-of-time rule says that over `T` years the best Sharpe ratio is `θ √T`: an expected
wealth of `d` above the bank account then needs the standard deviation `d / (θ √T)`. Is that the
least risk for an investor who may rebalance all the time?

It is not. By the mean-variance theorem the least variance is `d² / (e^{θ² T} - 1)`, and
`e^{θ² T} - 1` is larger than `θ² T`. For every target other than the bank account there is a
self-financing strategy with that mean and a strictly smaller variance than the rule allows. The gap
grows with the horizon: at `θ² T = 1`, for example a Sharpe ratio of `1/2` over four years, the
least variance is below `3/5` of the variance of the rule. The rule's figure is a yardstick: no
strategy is claimed to have that variance, and the risk without rebalancing is not computed.

**Inputs.** One stock which follows a geometric Brownian motion with known constant drift and
volatility, a constant rate, continuous trading without costs, any real target.

**Limits.** The strategies have a square-integrable amount in the stock, and their wealth may become
negative. The variance is the one seen at the start. When `m > r`, the strategy that attains it
holds less stock the better it has done, which an investor who looks again later may not want to
follow.

## Main results

* `exists_variance_lt_sqrt_time`: a strategy with the target mean and less variance than the rule.
* `exists_variance_lt_three_fifths`: at `θ² T = 1`, less than `3/5` of it.

## References

* [C. H. Chiu and X. Y. Zhou, *The premium of dynamic trading*][ChiuZhou2011]

## Tags

mean-variance portfolio selection, Sharpe ratio, square-root-of-time rule, dynamic trading,
worked example, MSC 91G10, JEL G11
-/

@[expose] public section

open MeasureTheory ProbabilityTheory MathFinLib MathFinLib.ContinuousMeanVariance
open scoped NNReal

namespace MathFinLib.Examples.MeanVarianceHorizon

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {S₀ m r σ x z : ℝ}

/-- For every target mean `z` other than the bank account `x e^{rT}` there is a square-integrable
self-financing strategy with the mean `z` and a variance strictly below `(z - x e^{rT})² / (θ² T)`,
the variance of the square-root-of-time rule. -/
theorem exists_variance_lt_sqrt_time (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hS₀ : S₀ ≠ 0) (hσ : σ ≠ 0) (hmr : m ≠ r) (hT : 0 < T)
    (hz : z ≠ x * Real.exp (r * T)) :
    ∃ Δ ψ, IsSquareIntegrableStrategy hB S₀ m r σ T x Δ ψ ∧
      ∫ ω, wealth S₀ m r σ B Δ ψ T ω ∂μ = z ∧
      Var[wealth S₀ m r σ B Δ ψ T; μ]
        < (z - x * Real.exp (r * T)) ^ 2 / (((m - r) / σ) ^ 2 * T) := by
  obtain ⟨Δ, ψ, h, hm, hv⟩ := (isLeast_variance hB hBc hS₀ hσ hmr hT x z).1
  have hθ : 0 < ((m - r) / σ) ^ 2 * T :=
    mul_pos (sq_pos_of_ne_zero (div_ne_zero (sub_ne_zero.2 hmr) hσ)) hT
  refine ⟨Δ, ψ, h, hm, hv ▸ ?_⟩
  exact div_lt_div_of_pos_left (sq_pos_of_ne_zero (sub_ne_zero.2 hz)) hθ
    (by linarith [Real.add_one_lt_exp hθ.ne'])

/-- When `θ² T = 1`, for example `θ = 1/2` over four years, a strategy with the mean `z` has a
variance below `3/5` of the one of the square-root-of-time rule, which is `(z - x e^{rT})²`. -/
theorem exists_variance_lt_three_fifths (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hS₀ : S₀ ≠ 0) (hσ : σ ≠ 0) (hmr : m ≠ r) (hT : 0 < T)
    (hθ : ((m - r) / σ) ^ 2 * T = 1) (hz : z ≠ x * Real.exp (r * T)) :
    ∃ Δ ψ, IsSquareIntegrableStrategy hB S₀ m r σ T x Δ ψ ∧
      ∫ ω, wealth S₀ m r σ B Δ ψ T ω ∂μ = z ∧
      Var[wealth S₀ m r σ B Δ ψ T; μ] < 3 / 5 * (z - x * Real.exp (r * T)) ^ 2 := by
  obtain ⟨Δ, ψ, h, hm, hv⟩ := (isLeast_variance hB hBc hS₀ hσ hmr hT x z).1
  refine ⟨Δ, ψ, h, hm, hv ▸ ?_⟩
  have he : 5 / 3 < Real.exp 1 - 1 := by linarith [Real.exp_one_gt_d9]
  rw [hθ, div_lt_iff₀ (by linarith)]
  nlinarith [sq_pos_of_ne_zero (sub_ne_zero.2 hz)]

end MathFinLib.Examples.MeanVarianceHorizon
