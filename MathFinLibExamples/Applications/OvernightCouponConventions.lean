/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# Pricing overnight coupon conventions

Two unequal daycounts and two distinct fixings give a forward-start coupon. The same term sheet
with settlement moved one date later is worth less than the start bond minus the end bond. A
spread applied once and a spread compounded daily also have different exact prices in this market.

## Main definitions

* `OvernightCouponConventions.market`, `OvernightCouponConventions.terms`: a deterministic funding
  account with two fixing assets and the two-reset term sheet.

## Main results

* `OvernightCouponConventions.ordinary_coupon_is_par`: the end-paid compounded leg matches
  the start bond less the end bond.
* `OvernightCouponConventions.payment_lag_is_not_par`: moving the payment with fixings unchanged
  reduces the price from `9/50` to `9/64`.
* `OvernightCouponConventions.lagged_convention_prices`: the simple-average, spread-once and
  daily-spread conventions have different prices on the same fixings.
* `OvernightCouponConventions.lagged_cap_floor_prices`: the cap and floor are on the full
  compounded period and pay on its specified settlement date.
* `OvernightCouponConventions.lagged_swap_has_its_own_par_rate`: the actual swap has par rate
  `9/20`, not the `72/125` obtained by using the unlagged rollover value with a lagged annuity.

## References

* [A. Lyashenko and F. Mercurio, *Looking forward to backward-looking rates*][LyashenkoMercurio2019]
* [S. Willems, *SABR smiles for RFR caplets*][Willems2020], §3

## Tags

overnight coupon, payment lag, simple spread, compounded spread, worked example, MSC 91G30
-/

@[expose] public section

open MeasureTheory ProbabilityTheory MathFinLib.Contracts
open scoped NNReal BigOperators

namespace MathFinLib.Examples.OvernightCouponConventions

/-- A positive deterministic funding account; dates 1, 2, 3 and 4 have balances
`2`, `5/2`, `25/8` and `4` respectively. -/
noncomputable def account (t : ℝ≥0) : ℝ :=
  if t < 1 then 1 else if t < 2 then 2 else if t < 3 then 5 / 2 else
    if t < 4 then 25 / 8 else 4

/-- The funding account stays strictly positive. -/
theorem account_pos (t : ℝ≥0) : 0 < account t := by
  unfold account
  split_ifs <;> norm_num

/-- There is a single outcome. -/
noncomputable def law : Measure Unit := Measure.dirac ()

instance : IsProbabilityMeasure law := by
  unfold law
  infer_instance

/-- The holding of the funding account represented by each fixing instrument. -/
noncomputable def units (i : Bool) : ℝ := if i then 2 / 15 else 1 / 4

/-- Each fixing instrument is traded at a constant holding of the funding account. In
particular the first observation is `1/2` at date 1 and the second is `1/3` at date 2. -/
noncomputable def market : Market Bool Unit where
  P := law
  𝓕 := Filtration.const ℝ≥0 _ le_rfl
  asset i t _ := units i * account t
  numeraire t _ := account t
  numeraire_pos t _ := account_pos t
  asset_adapted _ _ := stronglyMeasurable_const
  numeraire_adapted _ := stronglyMeasurable_const

/-- The deterministic law prices both assets, since their deflated values are constant. -/
theorem pricingLaw (T : ℝ≥0) : market.IsPricingMeasure T law := by
  refine ⟨inferInstance, .rfl, .rfl, fun i ↦ ?_⟩
  have h : market.deflated i = (fun _ _ ↦ units i) := by
    funext t ω
    exact mul_div_cancel_right₀ _ (account_pos t).ne'
  rw [h]
  exact martingale_const _ _ _

/-- A single coupon accrues over dates 1–2 and 2–3, with year fractions `1/2` and `3/4`.
Only its separate settlement date is changed in the payment-lag comparison. -/
noncomputable def terms (payment : ℝ≥0) (_ : ℕ) : OvernightCoupon Bool where
  resets := 2
  index j := if j = 0 then false else true
  accrualDate j := (j : ℝ≥0) + 1
  fixing j := (j : ℝ≥0) + 1
  daycount j := if j = 0 then 1 / 2 else 3 / 4
  payment := payment

private theorem deflator_eq (t : ℝ≥0) (ω : Unit) : market.deflator t ω = 1 / account t := by
  change account 0 / account t = _
  norm_num [account]

private theorem integral_law (f : Unit → ℝ) : ∫ ω, f ω ∂law = f () :=
  integral_dirac f ()

/-- With ordinary settlement the actual compounded leg is the start bond less the end bond.
The growth of the funding account is checked on both subperiods with the actual fixings. -/
theorem ordinary_coupon_is_par :
    market.price law (overnightLeg (terms 3) .compounded 1) =
      market.price law (zeroCouponBond 1) - market.price law (zeroCouponBond 3) := by
  let T : ℕ → ℝ≥0 := fun i ↦ if i = 0 then 1 else 3
  refine market.price_overnightLeg_eq_bond_difference law (terms 3) T 1 ?_ ?_ ?_ ?_
    Integrable.of_finite Integrable.of_finite
  · intro i hi
    interval_cases i
    norm_num [T, terms]
  · intro i hi
    interval_cases i
    norm_num [T, terms]
  · intro i hi
    interval_cases i
    rfl
  · refine ae_of_all _ fun ω i hi j hj ↦ ?_
    interval_cases i
    change j < 2 at hj
    interval_cases j <;> norm_num [terms, market, units, account]

private theorem price_leg_one (payment : ℝ≥0) (rule : OvernightConvention) :
    market.price law (overnightLeg (terms payment) rule 1) =
      (1 / account payment) * (terms payment 0).amount (scenarioAt market.asset ()) rule := by
  rw [market.price_overnightLeg, integral_law]
  simp [terms, deflator_eq]

/-- Deferring the same `9/16` coupon from date 3 to date 4 changes the price from `9/50`
(the start bond less the end bond) to `9/64`. The reset factors have not changed. -/
theorem payment_lag_is_not_par :
    market.price law (overnightLeg (terms 4) .compounded 1) = 9 / 64 ∧
      market.price law (overnightLeg (terms 4) .compounded 1) <
        market.price law (overnightLeg (terms 3) .compounded 1) := by
  have hp : market.price law (overnightLeg (terms 4) .compounded 1) = 9 / 64 := by
    rw [price_leg_one]
    norm_num [terms, OvernightCoupon.amount, Finset.prod_range_succ, scenarioAt, market, units,
      account]
  refine ⟨hp, ?_⟩
  rw [hp, ordinary_coupon_is_par, market.price_zeroCouponBond, market.price_zeroCouponBond,
    integral_law, integral_law]
  norm_num [deflator_eq, account]

/-- On the same fixings and the same date-4 payment, the simple average is worth `1/8`.
A spread of `1/6` paid once is worth `37/192`, while the daily-compounded spread is worth
`5/24`; treating them as interchangeable misprices the coupon by `1/64`. -/
theorem lagged_convention_prices :
    market.price law (overnightLeg (terms 4) .simpleAverage 1) = 1 / 8 ∧
      market.price law (overnightLeg (terms 4) (.spreadOnce (1 / 6)) 1) = 37 / 192 ∧
      market.price law (overnightLeg (terms 4) (.spreadDaily (1 / 6)) 1) = 5 / 24 := by
  simp only [price_leg_one]
  norm_num [terms, OvernightCoupon.amount, OvernightCoupon.accrual, Finset.sum_range_succ,
    Finset.prod_range_succ, scenarioAt, market, units, account]

/-- Strike the date-4 cap at `2/5` of the total daycount. The whole coupon exceeds its strike by
`1/16`, so the cap price is `1/64`; the floor at this strike expires worthless. -/
theorem lagged_cap_floor_prices :
    market.price law (overnightCap (terms 4) (2 / 5) 1) = 1 / 64 ∧
      market.price law (overnightFloor (terms 4) (2 / 5) 1) = 0 := by
  simp only [Market.price_eq_integral_cashflowPV, integral_law, Market.cashflowPV,
    HasCashflows.pathPV_contract, overnightCap, overnightFloor, pathPV_payFlows, Finset.sum_range_one]
  change (market.deflator 4 () * max
      ((overnightPayoff (terms 4 0) .compounded).eval (scenarioAt market.asset ()) -
        (terms 4 0).accrual * (2 / 5)) 0 = 1 / 64) ∧
    market.deflator 4 () * max ((terms 4 0).accrual * (2 / 5) -
      (overnightPayoff (terms 4 0) .compounded).eval (scenarioAt market.asset ())) 0 = 0
  simp only [eval_overnightPayoff, deflator_eq]
  norm_num [OvernightCoupon.amount, OvernightCoupon.accrual,
    Finset.sum_range_succ, Finset.prod_range_succ, terms, scenarioAt, market, units, account, max_def]

/-- In the lagged payer swap, the exact discounted annuity is `5/16`. Substituting the
unlagged floating bond difference gives `72/125`, which is not a par quote for this swap. -/
theorem lagged_swap_has_its_own_par_rate :
    market.price law (overnightLeg (terms 4) (.spreadOnce (-(9 / 20))) 1) = 0 ∧
      market.price law (overnightLeg (terms 4) (.spreadOnce (-(72 / 125))) 1) ≠ 0 := by
  have hA : market.price law (fixedFlows (fun i ↦ (terms 4 i).payment)
      (fun i ↦ (terms 4 i).accrual) 1) = 5 / 16 := by
    rw [Market.price_eq_integral_cashflowPV, integral_law]
    simp only [Market.cashflowPV, HasCashflows.pathPV_contract, pathPV_fixedFlows,
      Finset.sum_range_one, deflator_eq]
    norm_num [OvernightCoupon.accrual, terms, Finset.sum_range_succ, account]
  have hpar (K : ℝ) :
      market.price law (overnightLeg (terms 4) (.spreadOnce (-K)) 1) = 0 ↔ K = 9 / 20 := by
    rw [market.price_overnightPayerSwap_eq_zero_iff law (terms 4) 1 K
      Integrable.of_finite Integrable.of_finite (by norm_num [hA]),
      payment_lag_is_not_par.1, hA]
    norm_num
  exact ⟨(hpar _).2 rfl, fun h ↦ by have he := (hpar _).1 h; norm_num at he⟩

end MathFinLib.Examples.OvernightCouponConventions
