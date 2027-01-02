/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Contracts.Instruments.TargetRedemption
public import MathFinLib.Pricing.DynamicValue

/-!
# Pricing target redemption notes

Both variants use the same principal dates on every path. Under a market pricing measure
through maturity, with integrable deflated note cashflows, the full-coupon premium is the value
of the overshoot leg. The premium uses the deflator at the actual coupon date, and remains
valid in markets with stochastic discounting correlated with the coupon.

## Main results

* `Market.integrable_targetRedemptionOvershoot`: integrability of the rebate follows from the
  two note inputs.
* `Market.price_targetRedemption_full_sub_clipped`: the difference is the
  market price of the overshoot leg.
* `Market.price_targetRedemption_spread_eq_integral`: the explicit deflated
  coupon-spread formula.
* `Market.price_targetRedemption_clipped_le_full`: the clipped note cannot
  cost more than the full-coupon note.

## References

* [P. Bilokon, *The Contract Is Not the Model*][Bilokon2026], for contract/valuation separation.

## Tags

target redemption, price spread, coupon cap, deflator, MSC 91G20, JEL G13
-/

@[expose] public section

open MeasureTheory MathFinLib.Contracts
open scoped NNReal

namespace MathFinLib.Market

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {M : Market ι Ω} {Q : Measure Ω}

private theorem cashflowPV_targetRedemption_full_eq (p : TargetRedemption ι) (ω : Ω) :
    M.cashflowPV p.fullNote ω =
      M.cashflowPV p.clippedNote ω + M.cashflowPV p.overshootLeg ω := by
  simpa only [cashflowPV, HasCashflows.pathPV_contract] using
    p.pathPV_fullNote_eq_clippedNote_add (fun t ↦ M.deflator t ω) (scenarioAt M.asset ω)

/-- Deflated rebate cashflows are integrable whenever both deflated note values are integrable. -/
theorem integrable_targetRedemptionOvershoot (p : TargetRedemption ι)
    (hF : Integrable (M.cashflowPV p.fullNote) Q)
    (hC : Integrable (M.cashflowPV p.clippedNote) Q) :
    Integrable (M.cashflowPV p.overshootLeg) Q := by
  refine (hF.sub hC).congr (.of_forall fun ω ↦ ?_)
  change M.cashflowPV p.fullNote ω - M.cashflowPV p.clippedNote ω = _
  rw [cashflowPV_targetRedemption_full_eq, add_sub_cancel_left]

/-- The two notes' value difference comes from the deflated overshoot. To interpret the values
as prices, take a pricing measure through the last coupon date. -/
theorem price_targetRedemption_full_sub_clipped (p : TargetRedemption ι)
    (hF : Integrable (M.cashflowPV p.fullNote) Q)
    (hC : Integrable (M.cashflowPV p.clippedNote) Q) :
    M.price Q p.fullNote - M.price Q p.clippedNote = M.price Q p.overshootLeg := by
  simp only [price_eq_integral_cashflowPV, ← integral_sub hF hC]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  change M.cashflowPV p.fullNote ω - M.cashflowPV p.clippedNote ω = M.cashflowPV p.overshootLeg ω
  rw [cashflowPV_targetRedemption_full_eq, add_sub_cancel_left]

/-- Deflate the overshoot on the index where the cumulative coupon first crosses the target.
All other terms in the schedule vanish, including a coupon that lands exactly on target. -/
theorem price_targetRedemption_spread_eq_integral (p : TargetRedemption ι)
    (hF : Integrable (M.cashflowPV p.fullNote) Q)
    (hC : Integrable (M.cashflowPV p.clippedNote) Q) :
    M.price Q p.fullNote - M.price Q p.clippedNote =
      ∫ ω, ∑ k ∈ Finset.range (p.earlyCount + 1), M.deflator (p.date k) ω *
        (if (p.accruedPayoff k).eval (scenarioAt M.asset ω) < p.target ∧
          p.target < (p.accruedPayoff (k + 1)).eval (scenarioAt M.asset ω)
        then (p.accruedPayoff (k + 1)).eval (scenarioAt M.asset ω) - p.target else 0) ∂Q := by
  rw [price_targetRedemption_full_sub_clipped p hF hC, price_eq_integral_cashflowPV]
  simp only [cashflowPV, HasCashflows.pathPV_contract, TargetRedemption.overshootLeg,
    pathPV_payFlows, p.eval_overshootPayoff]

/-- Same principal and a nonnegative rebate imply the full note is never cheaper. -/
theorem price_targetRedemption_clipped_le_full (p : TargetRedemption ι)
    (hF : Integrable (M.cashflowPV p.fullNote) Q)
    (hC : Integrable (M.cashflowPV p.clippedNote) Q) :
    M.price Q p.clippedNote ≤ M.price Q p.fullNote := by
  rw [← sub_nonneg, price_targetRedemption_full_sub_clipped p hF hC,
    price_eq_integral_cashflowPV]
  apply integral_nonneg
  intro ω
  simp only [cashflowPV, HasCashflows.pathPV_contract, TargetRedemption.overshootLeg,
    pathPV_payFlows]
  exact Finset.sum_nonneg fun k _ ↦
    mul_nonneg (M.deflator_pos _ _).le (p.eval_overshootPayoff_nonneg _ k)

end MathFinLib.Market
