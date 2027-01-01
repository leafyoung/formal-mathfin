/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# A two-fixing caplet with a later settlement

The first fixing is the pre-revelation quote. The second is a shifted lognormal fixing whose
mean equals that quote. Compounding the two observations gives a lognormal annualized rate.
Its linear damping time is one, despite a last accrual date of three and a payment date of four.

## Main results

* `AccrualClockCaplet.isPricingMeasure`: the Gaussian law prices the fixing asset through payment.
* `AccrualClockCaplet.price_lt_settlement_clock`: using the payment time as the variance time
  strictly overprices the caplet, even with zero rates.

## References

* [S. Willems, *SABR smiles for RFR caplets*][Willems2020], §3.

## Tags

overnight caplet, payment lag, total variance, worked example, MSC 91G30
-/

@[expose] public section

open MeasureTheory ProbabilityTheory MathFinLib.Contracts
open scoped NNReal

namespace MathFinLib.Examples.AccrualClockCaplet

/-- The unit-strike caplet uses two equally weighted fixings and pays once at date four. -/
noncomputable def terms : OvernightCoupon Unit where
  resets := 2
  index _ := ()
  accrualDate j := if j = 0 then 0 else if j = 1 then 1 else 3
  fixing j := if j = 0 then 1 else 3
  daycount _ := 1 / 2
  payment := 4

/-- The accrual dates `0` and `3` produce effective time `1` under linear damping. -/
theorem effective_time : onEffectiveTime (terms.accrualDate 0) (terms.accrualDate terms.resets) 1 = 1 := by
  change onEffectiveTime 0 3 1 = 1
  rw [onEffectiveTime_one (by norm_num : (0 : ℝ) < 3)]
  norm_num

/-- The revealed fixing, shifted so that its discounted mean is one and the compounded coupon
has forward rate `5/4`. -/
noncomputable def revealedFixing (z : ℝ) : ℝ := (4 / 3) * (bsTerminal (5 / 4) 0 1 1 z - 1 / 2)

/-- The shifted lognormal fixing is measurable for the Gaussian law. -/
theorem measurable_revealedFixing : Measurable revealedFixing := by
  unfold revealedFixing bsTerminal
  fun_prop

/-- A zero-rate market with quote one before date three and the final fixing from then on. -/
noncomputable def market : Market Unit ℝ :=
  Market.revealed (gaussianReal 0 1) measurable_revealedFixing (measurable_const (a := (3 : ℝ))) 1 0

/-- The Gaussian law is a pricing law all the way to and after settlement. -/
theorem isPricingMeasure (T : ℝ≥0) : market.IsPricingMeasure T (gaussianReal 0 1) := by
  unfold market
  refine Market.isPricingMeasure_revealed Measure.AbsolutelyContinuous.rfl
    Measure.AbsolutelyContinuous.rfl
    (((integrable_bsTerminal_gaussianReal (5 / 4) 0 1 1).sub' (integrable_const _)).const_mul _) ?_ T
  intro t
  by_cases ht : (t : ℝ) < 3
  · have he : {z : ℝ | (t : ℝ) < 3} = Set.univ := Set.eq_univ_of_forall fun _ ↦ ht
    have hmean : ∫ z, bsTerminal (5 / 4) 0 1 1 z ∂gaussianReal 0 1 = 5 / 4 := by
      simpa [bsTerminal] using integral_bsTerminal_eq_forward (5 / 4) 0 1 1 (by norm_num)
    rw [he, setIntegral_univ, probReal_univ, mul_one, integral_const_mul,
      integral_sub (integrable_bsTerminal_gaussianReal (5 / 4) 0 1 1) (integrable_const _),
      hmean, integral_const]
    norm_num [probReal_univ]
  · have he : {z : ℝ | (t : ℝ) < 3} = ∅ := Set.eq_empty_of_forall_notMem fun _ ↦ ht
    simp [he]

private theorem accrual_eq_one : terms.accrual = 1 := by
  norm_num [OvernightCoupon.accrual, terms, Finset.sum_range_succ]

private theorem amount_eq (z : ℝ) :
    terms.amount (scenarioAt market.asset z) .compounded = bsTerminal (5 / 4) 0 1 1 z := by
  have h₁ : market.asset () 1 z = 1 := by norm_num [market, Market.revealed]
  have h₃ : market.asset () 3 z = revealedFixing z := by norm_num [market, Market.revealed]
  simp only [OvernightCoupon.amount, terms, scenarioAt, Finset.prod_range_succ, Finset.prod_range_zero,
    ite_true, ite_eq_right (by decide : 1 ≠ 0), h₁, h₃, revealedFixing]
  ring

/-- The actual price uses one unit of variance time, not the coupon's payment date. -/
theorem price_eq_accrual_clock :
    market.price (gaussianReal 0 1) (overnightCap (fun _ ↦ terms) 1 1) =
      bsCallFormula 1 0 1 (5 / 4) 1 := by
  have hm : market.IsMoneyMarket 0 := ⟨fun _ _ ↦ rfl⟩
  have h := market.price_overnightCap_black (gaussianReal 0 1) terms
    (R₀ := 5 / 4) (K := 1) (σ := 1) (q := 1) (d := 1) (Z := id)
    (by change (0 : ℝ≥0) < 3; norm_num) one_pos (by rw [accrual_eq_one]; exact one_pos)
    (by norm_num) one_pos one_pos
    (.of_forall fun z ↦ by rw [Market.deflator_of_numeraire_exp hm]; simp) HasLaw.id
    (.of_forall fun z ↦ by rw [amount_eq, accrual_eq_one, div_one, effective_time]; rfl)
  simpa [bsCallFormula, accrual_eq_one, effective_time] using h

/-- Replacing the accrual-clock time by the payment date strictly overprices this caplet. -/
theorem price_lt_settlement_clock :
    market.price (gaussianReal 0 1) (overnightCap (fun _ ↦ terms) 1 1) <
      bsCallFormula 1 0 1 (5 / 4) terms.payment := by
  rw [price_eq_accrual_clock]
  change bsCallFormula 1 0 1 (5 / 4) 1 < bsCallFormula 1 0 1 (5 / 4) 4
  rw [bsCallFormula_of_totalVariance (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1),
    bsCallFormula_of_totalVariance (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 4)]
  exact strictMonoOn_bsCallFormula_sigma (K := 1) (r := 0) (T := 1) (S := 5 / 4)
    one_pos one_pos (by norm_num) (Real.sqrt_pos.2 (by norm_num))
    (Real.sqrt_pos.2 (by norm_num)) (Real.sqrt_lt_sqrt (by norm_num) (by norm_num))

end MathFinLib.Examples.AccrualClockCaplet
