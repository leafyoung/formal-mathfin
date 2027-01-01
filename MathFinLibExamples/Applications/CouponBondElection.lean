/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib
public import MathFinLibExamples.Applications.FairCoin

/-!
# A coupon-bond option in two funding states

The bank account is one through the election date. The rate from date one to two is known at
exercise. The exercise-date coupon is one and principal is twelve, whose value at exercise is
twelve or six. The buyer pays eight only in the first state, so the option is worth `5/2`.
The bond's earlier coupon of 100 is not transferred.

## What the library supplies

* `Contracts.buyCouponBondAt`: dated delivery and exercise settlement.
* `Market.isGreatest_couponBondPurchaseAt`: valuation over elections adapted to the market.

## Source

A two-state money-market example; rates are expressed through the bank account rather than a
term-structure formula.
-/

@[expose] public section

namespace MathFinLib.Examples.CouponBondElection

open MeasureTheory ProbabilityTheory MathFinLib.Contracts
open scoped NNReal

/-- A dollar remains one until the last period, when it doubles only in the high-rate state. -/
noncomputable def account (t : ℝ≥0) (w : Bool) : ℝ := if 2 ≤ t ∧ w = false then 2 else 1

/-- The funding account is strictly positive in every state. -/
theorem account_pos (t : ℝ≥0) (w : Bool) : 0 < account t w := by
  unfold account
  split_ifs <;> norm_num

/-- The account depends on the rate state only after that state is public. -/
theorem account_adapted : StronglyAdapted FairCoin.market.𝓕 account := by
  intro t
  change StronglyMeasurable[Market.revealedSpace (fun _ : Bool ↦ 1) (t : ℝ)] (account t)
  refine Measurable.stronglyMeasurable
    (Market.measurable_revealedSpace_of_const_on (c := 1) Measurable.of_discrete ?_)
  intro w hw
  have ht : t < (1 : ℝ≥0) := NNReal.coe_lt_coe.mp hw
  simp [account, not_le.mpr (ht.trans (by norm_num : (1 : ℝ≥0) < 2))]

/-- The bank account is traded as well as used as the numéraire. The rate state is revealed on
date one under the fair-coin law. -/
noncomputable def market : Market Unit Bool where
  P := FairCoin.law
  𝓕 := FairCoin.market.𝓕
  asset _ := account
  numeraire := account
  numeraire_pos := account_pos
  asset_adapted _ := account_adapted
  numeraire_adapted := account_adapted

/-- The measure prices the market: the deflated traded asset is identically one. -/
theorem pricingLaw : market.IsPricingMeasure 2 FairCoin.law := by
  refine ⟨inferInstance, .rfl, .rfl, fun i ↦ ?_⟩
  have h : market.deflated i = (fun _ _ ↦ 1) := by
    funext t w
    change account t w / account t w = 1
    exact div_self (account_pos t w).ne'
  rw [h]
  exact martingale_const _ _ _

/-- Coupon amounts of 100 at date zero and one at date one, followed by principal. -/
def flows (k : ℕ) : ℝ := if k = 0 then 100 else if k = 1 then 1 else 12

private theorem deflator_eq (t : ℝ≥0) (w : Bool) : market.deflator t w = 1 / account t w := by
  change account 0 w / account t w = _
  norm_num [account]

private theorem remaining_bond (w : Bool) :
    market.cumDividendPV 1 (fixedFlows (fun k ↦ (k : ℝ≥0)) flows 3 : Contract Unit) w =
      if w then 13 else 7 := by
  rw [market.cumDividendPV_eq_pathPV, HasCashflows.pathPV_contract, pathPV_fixedFlows]
  cases w <;> norm_num [Finset.sum_range_succ, flows, deflator_eq, account]

private theorem mark (w : Bool) :
    market.cumDividendPriceAt FairCoin.law 1
      (fixedFlows (fun k ↦ (k : ℝ≥0)) flows 3 : Contract Unit) w = if w then 13 else 7 := by
  have hF : market.𝓕 1 = (inferInstance : MeasurableSpace Bool) :=
    Market.dateFiltration_of_not_lt (show ¬ (1 : ℝ≥0) < 1 from lt_irrefl 1)
  rw [Market.cumDividendPriceAt, condExp_of_stronglyMeasurable (market.𝓕.le 1)
    (by rw [hF]; exact Measurable.of_discrete.stronglyMeasurable) Integrable.of_finite,
    deflator_eq, remaining_bond]
  norm_num [account]

/-- The financed option is worth `5/2`, with exercise only in the low-rate state. -/
theorem coupon_bond_option_quote :
    IsGreatest (market.cashflowChoiceValuesAt FairCoin.law 1
      (buyCouponBondAt 1 8 (fun k ↦ (k : ℝ≥0)) flows 3) .zero) (5 / 2) := by
  have h := market.isGreatest_couponBondPurchaseAt (Q := FairCoin.law) 1 8 (fun k ↦ (k : ℝ≥0))
    flows 3 Integrable.of_finite Integrable.of_finite
  simp only [FairCoin.integral_eq, deflator_eq, mark] at h
  norm_num [account] at h
  exact h

end MathFinLib.Examples.CouponBondElection
