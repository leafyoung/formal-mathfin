/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.OvernightCashflows
public import MathFinLib.Models.Rates.OvernightCompounding

/-!
# Backward-looking Black pricing of a compounded coupon

The annualized realized coupon is computed from the actual fixing schedule. If its law has
the stated backward-looking lognormal representation and the payment deflator is deterministic,
the market price of the one-coupon cap uses variance damping over the accrual dates, not the
settlement date. The distribution of the actual fixings is not inferred from the schedule.

## Main results

* `Market.price_overnightCap_black`: the variance-damped Black value through `Market.price`.

## References

* [S. Willems, *SABR smiles for RFR caplets*][Willems2020], §3.

## Tags

backward-looking caplet, overnight coupon, variance damping, MSC 91G30, JEL G13
-/

@[expose] public section

open MeasureTheory ProbabilityTheory MathFinLib.Contracts
open scoped NNReal BigOperators

namespace MathFinLib.Market

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω} (M : Market ι Ω) (Q : Measure Ω)

/-- A single compounded caplet priced under a deterministic payment deflator, if the
annualized amount obtained from its actual fixings has the backward-looking Black law.
The damping horizon is computed on the coupon's accrual boundaries, not its settlement date. -/
theorem price_overnightCap_black [IsProbabilityMeasure Q] (c : OvernightCoupon ι)
    {R₀ K σ q d : ℝ} {Z : Ω → ℝ}
    (hτ : c.accrualDate 0 < c.accrualDate c.resets) (hq : 0 < q)
    (hA : 0 < c.accrual) (hR₀ : 0 < R₀) (hK : 0 < K) (hσ : 0 < σ)
    (hD : ∀ᵐ ω ∂Q, M.deflator c.payment ω = d)
    (hZ : HasLaw Z (gaussianReal 0 1) Q)
    (hR : ∀ᵐ ω ∂Q, c.amount (scenarioAt M.asset ω) .compounded / c.accrual =
      bsTerminal R₀ 0 σ (onEffectiveTime (c.accrualDate 0) (c.accrualDate c.resets) q) (Z ω)) :
    let Θ := onEffectiveTime (c.accrualDate 0) (c.accrualDate c.resets) q
    M.price Q (overnightCap (fun _ ↦ c) K 1) = d * c.accrual *
      (R₀ * Phi (bsd1 R₀ K 0 σ Θ) - K * Phi (bsd2 R₀ K 0 σ Θ)) := by
  have ht : (c.accrualDate 0 : ℝ) < (c.accrualDate c.resets : ℝ) := NNReal.coe_lt_coe.2 hτ
  have ht' : 0 < (c.accrualDate c.resets : ℝ) := (c.accrualDate 0).coe_nonneg.trans_lt ht
  dsimp only
  rw [← backwardCaplet_black hq ht ht' hR₀ hK hσ hZ, ← integral_const_mul,
    Market.price_eq_integral_cashflowPV]
  refine integral_congr_ae ?_
  filter_upwards [hR, hD] with ω hω hDω
  simp only [Market.cashflowPV, HasCashflows.pathPV_contract, overnightCap, pathPV_payFlows,
    Finset.sum_range_one, Payoff.eval, eval_overnightPayoff, hDω]
  rw [← hω, mul_assoc, mul_max_of_nonneg _ _ hA.le, mul_zero, mul_sub,
    mul_div_cancel₀ _ hA.ne']

end MathFinLib.Market
