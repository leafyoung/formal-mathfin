/-
Copyright (c) 2026 Andreas Löffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andreas Löffler
-/
module

public import MathFinLib

/-!
# Two applications of discounted cash flow valuation

## Valuing a growing perpetuity

Suppose that the expected cash flow one year from now is 100. Expected cash flows
subsequently grow at an annual rate of 3%, and the annual cost of capital is 8%.
If the transversality condition is satisfied, the value of the firm is
100 / (0.08 − 0.03) = 2,000.

## Determining the WACC under market-value financing

Suppose that a firm adjusts its debt annually to maintain a debt ratio of 50%.
The unlevered cost of capital is 12%, the risk-free interest rate is 5% and
the corporate tax rate is 30%. The Miles–Ezzell adjustment gives
WACC = 1.12 (1 − 0.30 × 0.05 × 0.50 / 1.05) − 1 = 11.2%.
-/

@[expose] public section

open MeasureTheory Filter MathFinLib.DCF
open scoped Topology

namespace MathFinLib.Examples.DiscreteDCF

/-- A conditional mean of 100 next year gives a current value of 2,000
under the Gordon–Shapiro assumptions and subjective transversality. -/
theorem growing_perpetuity_value
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℕ m} {CF V : ℕ → Ω → ℝ} {t : ℕ}
    (hCF : ∀ i, Integrable (CF i) P) (hV : ∀ i, Integrable (V i) P)
    (hknownCF : Measurable[F t] (CF t)) (hknownV : Measurable[F t] (V t))
    (hg : ∀ i, P[CF (i + 1) | F i] =ᵐ[P] (1 + (0.03 : ℝ)) • CF i)
    (hstep : ∀ i, (1 + (0.08 : ℝ)) • V i =ᵐ[P] P[CF (i + 1) + V (i + 1) | F i])
    (hnext : P[CF (t + 1) | F t] =ᵐ[P] fun _ => 100)
    (htrans : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ =>
      (P[V (t + n) | F t]) ω / (1 + (0.08 : ℝ)) ^ n) atTop (𝓝 0)) :
    V t =ᵐ[P] fun _ => 2000 := by
  have hv := (gordon_growth_iff_transversality (a := 0.03) (b := 0.08)
    hCF hV hknownCF hknownV hg (by norm_num) (by norm_num) (by norm_num) hstep).mpr htrans
  filter_upwards [hv, (hg t).symm.trans hnext] with ω hvalue hcash
  simp only [Pi.smul_apply, smul_eq_mul] at hvalue hcash
  rw [hvalue, div_mul_eq_mul_div, hcash]
  norm_num

/-- With a debt ratio of one half, the WACC is 11.2% at every preterminal valuation date. -/
theorem wacc_at_half_debt
    {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {F : Filtration ℕ m}
    {τ : ℝ → ℝ} {Bu Bl Xu Xl D Vu Vl : ℕ → Ω → ℝ} {g : ℕ → ℝ} {T : ℕ}
    (h : MarketValueFinancingInputs P Q F τ 0.30 Bu Bl Xu Xl D Vu Vl
      (fun _ => 0.05) (fun _ => 0.5) g T)
    (hu : ValuationInputs P F (firmCashFlowAfterTax τ Bu Xu) Vu (fun _ => 0.12) T) :
    DeterministicCostOfCapital P F (firmCashFlowAfterTax τ Bu Xu) Vl (fun _ => 0.112) T := by
  have rate : (1 + (0.12 : ℝ)) * (1 - 0.30 * 0.05 * 0.5 / (1 + 0.05)) - 1 = 0.112 := by
    norm_num
  simpa only [rate] using milesEzzell_from_unlevered h hu

end MathFinLib.Examples.DiscreteDCF
