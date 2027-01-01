/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Contracts.Instruments.CashflowPurchase
public import MathFinLib.Pricing.ExerciseCashflows

/-!
# An option to buy a payment stream

A buyer elects at `t` whether to pay the strike at `t` and receive the underlying's payments
from `t` onward. Under the selected pricing law the optimal exercise value is the discounted
positive part of the cum-dividend mark less the strike. A coupon payable exactly at exercise
belongs to the buyer. A coupon paid before exercise does not.

## Main results

* `Market.deflator_mul_cumDividendPriceAt_buyCashflowsAt`: the exercise mark less the strike.
* `Market.isGreatest_cashflowPurchaseAt`: optimal valuation of the physically settled right.
* `Market.isGreatest_couponBondPurchaseAt`: the same valuation for a fixed coupon schedule.

## References

* [D. Brigo and F. Mercurio, *Interest Rate Models --- Theory and Practice*][BrigoMercurio2006],
  section 3.3.

## Tags

physical settlement, coupon bond option, compound option, conditional valuation, MSC 91G20
-/

@[expose] public section

open MathFinLib.Contracts MeasureTheory
open scoped NNReal

namespace MathFinLib.Market

variable {ι Ω : Type*} {m : MeasurableSpace Ω} (M : Market ι Ω)

/-- A strike paid at the election is deducted from the deflated payments from that date onward. -/
theorem cumDividendPV_buyCashflowsAt (t : ℝ≥0) (K : ℝ) (c : Contract ι) :
    M.cumDividendPV t (buyCashflowsAt t K c) =
      M.cumDividendPV t c - (fun ω ↦ M.deflator t ω * K) := by
  funext ω
  rw [Pi.sub_apply, M.cumDividendPV_eq_pathPV, M.cumDividendPV_eq_pathPV]
  simp [buyCashflowsAt, HasCashflows.pathPV_contract, Contract.pathPV_both, Contract.pathPV_pay,
    Payoff.eval, sub_eq_add_neg]

variable {Q : Measure Ω} [IsFiniteMeasure Q]

/-- Paying a known strike at exercise changes the cum-dividend mark by exactly that strike,
regardless of the settlement dates of the underlying stream. -/
theorem deflator_mul_cumDividendPriceAt_buyCashflowsAt (t : ℝ≥0) (K : ℝ) (c : Contract ι)
    (hc : Integrable (M.cumDividendPV t c) Q)
    (hK : Integrable (fun ω ↦ M.deflator t ω * K) Q) :
    (fun ω ↦ M.deflator t ω * M.cumDividendPriceAt Q t (buyCashflowsAt t K c) ω) =ᵐ[Q]
      fun ω ↦ M.deflator t ω * (M.cumDividendPriceAt Q t c ω - K) := by
  rw [M.deflator_mul_cumDividendPriceAt, M.cumDividendPV_buyCashflowsAt]
  refine (condExp_sub hc hK (M.𝓕 t)).trans ?_
  have hm : StronglyMeasurable[M.𝓕 t] (fun ω ↦ M.deflator t ω * K) :=
    (M.stronglyMeasurable_deflator t).mul stronglyMeasurable_const
  rw [condExp_of_stronglyMeasurable (M.𝓕.le t) hm hK]
  exact .of_forall fun ω ↦ by
    rw [Pi.sub_apply, ← congrFun (M.deflator_mul_cumDividendPriceAt (Q := Q) (c := c) t) ω,
      ← mul_sub]

/-- The optimal election value of a physically settled option on a payment stream is the
expected discounted positive part of its cum-dividend mark less the strike. -/
theorem isGreatest_cashflowPurchaseAt (t : ℝ≥0) (K : ℝ) (c : Contract ι)
    (hc : Integrable (M.cumDividendPV t c) Q)
    (hK : Integrable (fun ω ↦ M.deflator t ω * K) Q) :
    IsGreatest (M.cashflowChoiceValuesAt Q t (buyCashflowsAt t K c) (.zero : Contract ι))
      (∫ ω, M.deflator t ω * max (M.cumDividendPriceAt Q t c ω - K) 0 ∂Q) := by
  have hpv : M.cumDividendPV t (.zero : Contract ι) = 0 := by
    funext ω
    rw [M.cumDividendPV_eq_pathPV]
    rfl
  have hzero : (fun ω ↦ M.deflator t ω * M.cumDividendPriceAt Q t (.zero : Contract ι) ω) = 0 := by
    rw [M.deflator_mul_cumDividendPriceAt, hpv, condExp_zero]
  have hbuy : Integrable (M.cumDividendPV t (buyCashflowsAt t K c)) Q := by
    rw [M.cumDividendPV_buyCashflowsAt]
    exact hc.sub hK
  have h := M.isGreatest_cashflowChoiceAt t (buyCashflowsAt t K c) (.zero : Contract ι) hbuy
    (hpv.symm ▸ integrable_zero _ _ _)
  have he : (∫ ω, max (M.deflator t ω * M.cumDividendPriceAt Q t (buyCashflowsAt t K c) ω)
      (M.deflator t ω * M.cumDividendPriceAt Q t (.zero : Contract ι) ω) ∂Q) =
      ∫ ω, M.deflator t ω * max (M.cumDividendPriceAt Q t c ω - K) 0 ∂Q := by
    refine integral_congr_ae ?_
    filter_upwards [M.deflator_mul_cumDividendPriceAt_buyCashflowsAt t K c hc hK] with ω hw
    rw [hw, congrFun hzero ω, Pi.zero_apply, mul_max_of_nonneg _ _ (M.deflator_pos t ω).le,
      mul_zero]
  rwa [he] at h

/-- A coupon bond option exercises against the mark of the actual coupon schedule, with the
current coupon included. No term-structure model or closed-form bond price is assumed. -/
theorem isGreatest_couponBondPurchaseAt (t : ℝ≥0) (K : ℝ) (dates : ℕ → ℝ≥0)
    (amounts : ℕ → ℝ) (n : ℕ)
    (hc : Integrable (M.cumDividendPV t (fixedFlows dates amounts n : Contract ι)) Q)
    (hK : Integrable (fun ω ↦ M.deflator t ω * K) Q) :
    IsGreatest (M.cashflowChoiceValuesAt Q t (buyCouponBondAt t K dates amounts n) .zero)
      (∫ ω, M.deflator t ω *
        max (M.cumDividendPriceAt Q t (fixedFlows dates amounts n : Contract ι) ω - K) 0 ∂Q) :=
  M.isGreatest_cashflowPurchaseAt t K (fixedFlows dates amounts n) hc hK

end MathFinLib.Market
