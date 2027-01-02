/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Models.Rates.HJMTrading

/-!
# The futures–forward convexity adjustment in the Ho–Lee model

In the Heath–Jarrow–Morton form of the Ho–Lee model with volatility `σ`, let
`R = -log P(T₁,T₂) / (T₂ - T₁)` be the continuously compounded rate over `[T₁, T₂]`, known at `T₁`,
and `F = log (P(0,T₁) / P(0,T₂)) / (T₂ - T₁)` the forward rate for the same period from today's
bonds. On every path

  `R = F + ½ σ² T₁ T₂ + σ (B_{T₁} - B_0)`,

so the mean of `R` exceeds `F` by `½ σ² T₁ T₂`.

The mean is taken under the measure of the model, a pricing measure of the bond market up to the
model's horizon `H` (`hoLee_isPricingMeasure`). That it is the futures rate is a reading: the
futures contract and its daily margining are not modelled. The identity itself needs no
`T₂ ≤ H`, because the forward curve has a closed form. The rate is continuously compounded. For a
simply compounded rate the adjustment is different (Bagaria, eq. 8.9).

## Main results

* `hoLee_termRate_eq`: the term rate on every path.
* `hoLee_integral_termRate_sub_forward`: `𝔼[R] - F = ½ σ² T₁ T₂`.

## References

* [S. Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], ch. 8, the remark after
  eq. 8.9
* [T. Ho and S.-B. Lee, *Term structure movements and pricing interest rate contingent
  claims*][HoLee1986]

## Tags

futures rate, forward rate, convexity adjustment, Ho–Lee model, Heath–Jarrow–Morton,
MSC 91G30, JEL E43
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open MathFinLib.ItoIntegralL2 (timeMeasure)
open scoped NNReal

namespace MathFinLib.HJM

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} (hB : IsMeasurablePathPreBrownian B μ)
  (hBc : ∀ ω, Continuous fun t : ℝ≥0 ↦ B t ω) (H : ℝ≥0) (σ : ℝ) (f₀ : ℝ≥0 → ℝ)
  (hf₀ : Continuous f₀) {T₁ T₂ : ℝ≥0}

/-- **The Ho–Lee term rate on every path**: the continuously compounded rate over `[T₁, T₂]` is
today's forward rate plus `½ σ² T₁ T₂ + σ (B_{T₁} - B_0)`. The bonds at time `0` do not depend on
the path `ω₀`. -/
theorem hoLee_termRate_eq (h : T₁ < T₂) (ω ω₀ : Ω) :
    let P := (hoLee hB hBc H σ f₀ hf₀).bond;
    -Real.log (P T₁ T₂ ω) / ((T₂ : ℝ) - T₁)
      = Real.log (P 0 T₁ ω₀ / P 0 T₂ ω₀) / ((T₂ : ℝ) - T₁) + σ ^ 2 * T₁ * T₂ / 2
        + σ * (B T₁ ω - B 0 ω) := by
  intro P
  have hτ : (T₂ : ℝ) - T₁ ≠ 0 := (sub_pos.2 (NNReal.coe_lt_coe.2 h)).ne'
  have hint (a b : ℝ≥0) : IntegrableOn f₀ (Ioc a b) timeMeasure :=
    hf₀.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hsplit : ∫ u in Ioc 0 T₂, f₀ u ∂timeMeasure
      = (∫ u in Ioc 0 T₁, f₀ u ∂timeMeasure) + ∫ u in Ioc T₁ T₂, f₀ u ∂timeMeasure := by
    rw [← Ioc_union_Ioc_eq_Ioc (zero_le (a := T₁)) h.le]
    exact setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc (hint _ _) (hint _ _)
  simp only [P]
  rw [hoLee_bond_eq hB hBc H σ f₀ hf₀ h.le, hoLee_bond_zero, hoLee_bond_zero,
    ← Real.exp_sub, Real.log_exp, Real.log_exp, hsplit]
  field_simp
  ring

/-- **The Ho–Lee futures–forward convexity adjustment**: the mean of the continuously compounded
rate over `[T₁, T₂]` exceeds today's forward rate by `½ σ² T₁ T₂`. Reading the mean as the futures
rate is the textbook identification. -/
theorem hoLee_integral_termRate_sub_forward (h : T₁ < T₂) (ω₀ : Ω) :
    let P := (hoLee hB hBc H σ f₀ hf₀).bond
    ∫ ω, -Real.log (P T₁ T₂ ω) / ((T₂ : ℝ) - T₁) ∂μ
        - Real.log (P 0 T₁ ω₀ / P 0 T₂ ω₀) / ((T₂ : ℝ) - T₁)
      = σ ^ 2 * T₁ * T₂ / 2 := by
  intro P
  have hi (t : ℝ≥0) : Integrable (B t) μ := hB.integrable_eval t
  have hd : Integrable (fun ω ↦ σ * (B T₁ ω - B 0 ω)) μ := ((hi T₁).sub (hi 0)).const_mul σ
  have hm : ∫ ω, σ * (B T₁ ω - B 0 ω) ∂μ = 0 := by
    rw [integral_const_mul, integral_sub (hi T₁) (hi 0), hB.integral_eval, hB.integral_eval,
      sub_self, mul_zero]
  simp only [P, hoLee_termRate_eq hB hBc H σ f₀ hf₀ h _ ω₀]
  rw [integral_add (integrable_const _) hd, hm, integral_const, probReal_univ,
    one_smul, add_zero, add_sub_cancel_left]

end MathFinLib.HJM
