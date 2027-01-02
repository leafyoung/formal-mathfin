/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# What a quanto desk loses by ignoring the correlation

A foreign stock trades at 100 in its own currency, with volatility 20%. The exchange rate has
volatility 10%, the domestic rate is 3% and the foreign rate is 1%. A one-year quanto call struck
at 100 pays the excess of the stock over 100 in domestic currency. How far off is a desk that sets
the correlation of the stock with the exchange rate to zero when it is one half?

At correlation one half the quanto forward is exactly 100, since the adjustment
`ρ σ_S σ_X = 1%` cancels the foreign rate. At correlation zero it is `100 e^{0.01}`. So the desk
that ignores the correlation quotes the forward too high, and the call too dear. Both prices are
prices under the Girsanov measure of the two-currency market with that correlation.

The inputs are illustrative. The two drivers are a Brownian family, which
`exists_isBrownianFamily` provides. The rates, volatilities and correlation are constant, and the
correlation is taken as known.

## Main definitions

* `desk`: the constants of the two-currency market at correlation `ρ`.

## Main results

* `forward_half`, `forward_zero`: the quanto forwards are `100` and `100 e^{0.01}`.
* `call_price`: the price of the call at correlation `ρ` with `ρ² < 1`.
* `call_half`: at correlation one half it is `e^{−0.03} · 100 (Φ(0.1) − Φ(−0.1))`.
* `call_zero`: at correlation zero it is `e^{−0.03} (100 e^{0.01} Φ(0.15) − 100 Φ(−0.05))`.
* `call_half_lt_call_zero`: the first price is below the second.
* `exists_overpriced`: there is a space carrying the two drivers on which this happens.

## References

* [Reiner (1992)][Reiner1992]
* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], 30.4

## Tags

quanto option, quanto forward, foreign exchange correlation, model risk, MSC 91G20, JEL G13
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open MathFinLib MathFinLib.Contracts MathFinLib.FilteredIto
open scoped NNReal

namespace MathFinLib.Examples.QuantoCorrelation

/-- Stock at 100, unit exchange rate, drifts 8% and 0%, rates 3% and 1%, volatilities 20% and 10%,
and correlation `ρ`. -/
noncomputable def desk (ρ : ℝ) : QuantoParameters := ⟨100, 1, 0.08, 0, 0.03, 0.01, 0.2, 0.1, ρ⟩

/-- The quanto forward at correlation one half is the spot. -/
theorem forward_half : quantoForward 100 0.01 (1 / 2) 0.2 0.1 1 = 100 := by
  norm_num [quantoForward]

/-- The quanto forward at correlation zero grows at the foreign rate. -/
theorem forward_zero : quantoForward 100 0.01 0 0.2 0.1 1 = 100 * Real.exp 0.01 := by
  norm_num [quantoForward]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {W : Fin 2 → ℝ≥0 → Ω → ℝ} (h : IsBrownianFamily W 𝓕 P)

include h

/-- The price of the one-year call struck at 100 at correlation `ρ`: the measure prices the market,
and the price is the discounted Black formula on the quanto forward. -/
theorem call_price {ρ : ℝ} (hρ : ρ ^ 2 < 1) :
    ((desk ρ).market P h.adapted).IsPricingMeasure 1 ((desk ρ).pricingMeasure P W 1) ∧
      ((desk ρ).market P h.adapted).price ((desk ρ).pricingMeasure P W 1)
          (quantoCall 0.01 100 1)
        = Real.exp (-0.03) *
            bsCallFormula 100 0 0.2 (quantoForward 100 0.01 ρ 0.2 0.1 1) 1 := by
  refine ⟨(desk ρ).isPricingMeasure_pricingMeasure h (by norm_num [desk]) (by norm_num [desk])
    hρ le_rfl, ?_⟩
  have hc := (desk ρ).price_quantoCall h (K := 100) (T := 1) (H := 1) one_pos le_rfl
    (by norm_num [desk]) (by norm_num [desk]) (by norm_num) (by norm_num [desk])
  simpa [desk, bsCallFormula] using hc

/-- At correlation one half the call is worth `e^{−0.03} · 100 (Φ(0.1) − Φ(−0.1))`. -/
theorem call_half :
    ((desk (1 / 2)).market P h.adapted).price ((desk (1 / 2)).pricingMeasure P W 1)
        (quantoCall 0.01 100 1)
      = Real.exp (-0.03) * (100 * (Phi 0.1 - Phi (-0.1))) := by
  rw [(call_price h (by norm_num)).2, forward_half]
  norm_num [bsCallFormula, bsd1, bsd2, mul_sub]

/-- At correlation zero the call is worth `e^{−0.03} (100 e^{0.01} Φ(0.15) − 100 Φ(−0.05))`. -/
theorem call_zero :
    ((desk 0).market P h.adapted).price ((desk 0).pricingMeasure P W 1) (quantoCall 0.01 100 1)
      = Real.exp (-0.03) * (100 * Real.exp 0.01 * Phi 0.15 - 100 * Phi (-0.05)) := by
  rw [(call_price h (by norm_num)).2, forward_zero]
  norm_num [bsCallFormula, bsd1, bsd2, mul_div_cancel_left₀]

/-- **Ignoring a positive correlation overprices the call**: the price at correlation one half is
below the price at correlation zero. -/
theorem call_half_lt_call_zero :
    ((desk (1 / 2)).market P h.adapted).price ((desk (1 / 2)).pricingMeasure P W 1)
        (quantoCall 0.01 100 1)
      < ((desk 0).market P h.adapted).price ((desk 0).pricingMeasure P W 1)
          (quantoCall 0.01 100 1) := by
  rw [(call_price h (by norm_num)).2, (call_price h (by norm_num)).2, forward_half, forward_zero]
  have h1 : (100 : ℝ) < 100 * Real.exp 0.01 :=
    lt_mul_of_one_lt_right (by norm_num) (Real.one_lt_exp_iff.2 (by norm_num))
  exact mul_lt_mul_of_pos_left
    (strictMonoOn_bsCallFormula_S (by norm_num) (by norm_num) one_pos
      (Set.mem_Ioi.2 (by norm_num)) (Set.mem_Ioi.2 (by positivity)) h1) (Real.exp_pos _)

omit h in
/-- There is a probability space with the two drivers on which the desk that ignores the
correlation overprices the call. -/
theorem exists_overpriced :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
      (W : Fin 2 → ℝ≥0 → Ω → ℝ) (h : IsBrownianFamily W 𝓕 P),
      ((desk (1 / 2)).market P h.adapted).price ((desk (1 / 2)).pricingMeasure P W 1)
          (quantoCall 0.01 100 1)
        < ((desk 0).market P h.adapted).price ((desk 0).pricingMeasure P W 1)
            (quantoCall 0.01 100 1) := by
  obtain ⟨Ω, mΩ, P, _, 𝓕, W, h, -, -⟩ := exists_isBrownianFamily (Fin 2)
  exact ⟨Ω, mΩ, P, 𝓕, W, h, call_half_lt_call_zero h⟩

end MathFinLib.Examples.QuantoCorrelation
