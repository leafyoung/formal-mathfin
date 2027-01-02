/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib

/-!
# How long does a payoff on the short rate remember where the rate started?

In the Vasicek model the gap between the rate and its mean halves, on average, every `log 2 / κ`
years. Take a rate in its stationary law and a payoff that depends on it in a nonlinear way, such
as a digital that pays one unit when the rate is more than `k` above its mean `θ`. The payoff could
remember the start longer than the rate does. It does not: over any horizon of at least
`log 2 / κ`, the covariance of the payoff at the two dates is between `0` and half of its variance
(`autocovariance_le_half_variance`). For the digital the variance is at most `1/4`, so the
covariance is at most `1/8` (`autocovariance_digital_le`).

## Scope

The rate starts from its stationary law `N(θ, s²)`, `2κs² = σ²`, independently of a Brownian
motion with measurable coordinates. The payoff is a function of the rate at one date, square
integrable under that law. Nothing is discounted and no price is computed.

## What the library supplies

* `MathFinLib.autocovariance_vasicekShortRate_mem_Icc`: the covariance is between `0` and
  `e^{−κT}` times the variance.

## References

* [S. Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], ch. 14, §14.5 (the
  half-life of the slowest mode, here `log 2 / κ`)
-/

@[expose] public section

noncomputable section

namespace MathFinLib.Examples.RateMemory

open MeasureTheory ProbabilityTheory WienerIntegralL2
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} {κ σ θ : ℝ} {s T : ℝ≥0} {r₀ : Ω → ℝ}

/-- For `T` at least the half-life `log 2 / κ` of the rate and `f` in `L²(N(0, s²))`, the covariance
of `f(r₀ − θ)` with `f(r_T − θ)` is between `0` and half of the variance of `f(r₀ − θ)`. The start
`r₀ ~ N(θ, s²)`, `2κs² = σ²`, is independent of the Brownian motion. -/
theorem autocovariance_le_half_variance (hB : IsMeasurablePathPreBrownian B μ)
    (hκ : 0 < κ) (hs : s ≠ 0) (h : 2 * κ * s ^ 2 = σ ^ 2)
    (hr₀ : HasLaw r₀ (gaussianReal θ (s ^ 2)) μ) (hind : IndepFun r₀ (fun ω u ↦ B u ω) μ)
    (hT : Real.log 2 / κ ≤ T) {f : ℝ → ℝ} (hf : MemLp f 2 (gaussianReal 0 (s ^ 2))) :
    cov[fun ω ↦ f (r₀ ω - θ), fun ω ↦ f (vasicekSDEMean (r₀ ω) θ κ T
        + σ * wienerIntegralLp B hB.toIsPreBrownianReal T (ouKernelLp κ T) ω - θ); μ]
      ∈ Set.Icc 0 (Var[fun ω ↦ f (r₀ ω - θ); μ] / 2) := by
  have hmem := autocovariance_vasicekShortRate_mem_Icc hB hκ hs h T hr₀ hind hf
  refine ⟨hmem.1, hmem.2.trans ?_⟩
  have hexp : Real.exp (-(κ * T)) ≤ 2⁻¹ := by
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2⁻¹), Real.log_inv]
    exact Real.exp_le_exp.2 (neg_le_neg ((div_le_iff₀' hκ).1 hT))
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right hexp (variance_nonneg _ _)

/-- For the digital that pays one unit when the rate is more than `k` above its mean, the covariance
of the payoff on the starting rate with the payoff on the rate at `T` is between `0` and `1/8`, for
`T` at least the half-life `log 2 / κ` of the rate. -/
theorem autocovariance_digital_le (hB : IsMeasurablePathPreBrownian B μ)
    (hκ : 0 < κ) (hs : s ≠ 0) (h : 2 * κ * s ^ 2 = σ ^ 2)
    (hr₀ : HasLaw r₀ (gaussianReal θ (s ^ 2)) μ) (hind : IndepFun r₀ (fun ω u ↦ B u ω) μ)
    (hT : Real.log 2 / κ ≤ T) (k : ℝ) :
    cov[fun ω ↦ (Set.Ioi k).indicator (fun _ ↦ (1 : ℝ)) (r₀ ω - θ),
        fun ω ↦ (Set.Ioi k).indicator (fun _ ↦ (1 : ℝ)) (vasicekSDEMean (r₀ ω) θ κ T
          + σ * wienerIntegralLp B hB.toIsPreBrownianReal T (ouKernelLp κ T) ω - θ); μ]
      ∈ Set.Icc 0 (1 / 8) := by
  have hm : Measurable ((Set.Ioi k).indicator fun _ : ℝ ↦ (1 : ℝ)) :=
    measurable_const.indicator measurableSet_Ioi
  have hb (x : ℝ) : (Set.Ioi k).indicator (fun _ ↦ (1 : ℝ)) x ∈ Set.Icc 0 1 := by
    by_cases hx : x ∈ Set.Ioi k <;> simp [hx]
  have hf : MemLp ((Set.Ioi k).indicator fun _ : ℝ ↦ (1 : ℝ)) 2 (gaussianReal 0 (s ^ 2)) :=
    MemLp.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (hb x).1]
      exact (hb x).2)
  have hmem := autocovariance_le_half_variance hB hκ hs h hr₀ hind hT hf
  have hv := variance_le_sq_of_bounded (μ := μ) (a := 0) (b := 1)
    (ae_of_all _ fun ω ↦ hb (r₀ ω - θ))
    (hm.comp_aemeasurable (hr₀.aemeasurable.sub_const θ))
  refine ⟨hmem.1, hmem.2.trans ?_⟩
  norm_num at hv
  linarith

end MathFinLib.Examples.RateMemory
