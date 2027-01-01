/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# A target note with overshoot, exact hit, and no hit

Three equally likely funding states are revealed on date one. The funding account is one
at issue, is worth `8`, `6` or `2` at the first coupon, and doubles again by maturity. The
first coupon is the account balance and the final coupon is one. The coupon target is six
and principal is twenty-four. The first two states redeem early; only the first overshoots.
The third state never attains six and pays its last coupon and principal at maturity.

## Main results

* `settlements`: cashflow lists for both rules in all three states.
* `prices`: the uniform-law quotes are `16/3` for the clipped note and `65/12` for the full note.
* `early_digital_matches_overshoot`: a date-one digital paying two only above seven has
  the same dated value as the overshoot on each realized path, for any discount curve.
* `uniform_quote_reserve_comparison`: `27/5` lies between the two model quotes, not
  necessarily between the capitals required to superhedge the notes.

## References

* [P. Bilokon, *The Contract Is Not the Model*][Bilokon2026], for contract/valuation separation.
  The funding states and note terms here are illustrative.

## Tags

target redemption, overshoot rebate, digital hedge, worked example, MSC 91G20, JEL G13
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set MathFinLib.Contracts
open scoped NNReal

namespace MathFinLib.Examples.TargetRedemption

/-- Three equally likely states. -/
noncomputable def law : Measure (Fin 3) := uniformOn univ

instance : IsProbabilityMeasure law := instIsProbabilityMeasure_uniformOn_univ

private theorem real_singleton (w : Fin 3) : law.real {w} = 1 / 3 := by
  simp [law, measureReal_def, uniformOn_univ]

private theorem integral_eq (f : Fin 3 → ℝ) :
    (∫ w, f w ∂law) = (f 0 + f 1 + f 2) / 3 := by
  rw [integral_fintype Integrable.of_finite, Fin.sum_univ_three]
  simp only [real_singleton, smul_eq_mul]
  ring

/-- First post-revelation balance in each state. -/
noncomputable def balance (w : Fin 3) : ℝ := ![8, 6, 2] w

/-- The traded funding account; its state is first known at date one. -/
noncomputable def account (t : ℝ≥0) (w : Fin 3) : ℝ :=
  if t < 1 then 1 else if t < 2 then balance w else 2 * balance w

private theorem balance_pos (w : Fin 3) : 0 < balance w := by
  fin_cases w <;> norm_num [balance]

/-- The funding account is strictly positive on all three paths. -/
theorem account_pos (t : ℝ≥0) (w : Fin 3) : 0 < account t w := by
  unfold account
  split_ifs
  · exact zero_lt_one
  · exact balance_pos w
  · exact mul_pos (by norm_num) (balance_pos w)

/-- The funding account only depends on the state after the revelation date. -/
theorem account_adapted : StronglyAdapted (Market.dateFiltration (Fin 3) 1) account := by
  intro t
  by_cases ht : t < 1
  · have he : account t = fun _ ↦ (1 : ℝ) := funext fun w ↦ by simp [account, ht]
    rw [he]
    exact stronglyMeasurable_const
  · rw [Market.dateFiltration_of_not_lt ht]
    exact (measurable_of_finite _).stronglyMeasurable

/-- The funding account is both traded and used as the numéraire. -/
noncomputable def market : Market Unit (Fin 3) where
  P := law
  𝓕 := Market.dateFiltration (Fin 3) 1
  asset _ := account
  numeraire := account
  numeraire_pos := account_pos
  asset_adapted _ := account_adapted
  numeraire_adapted := account_adapted

/-- The deflated traded price is constant, so the law prices the market at every horizon. -/
theorem pricingLaw (t : ℝ≥0) : market.IsPricingMeasure t law := by
  refine ⟨inferInstance, .rfl, .rfl, fun i ↦ ?_⟩
  have h : market.deflated i = fun _ _ ↦ 1 := by
    funext u w
    change account u w / account u w = 1
    exact div_self (account_pos u w).ne'
  rw [h]
  exact martingale_const _ _ _

private theorem deflator_eq (t : ℝ≥0) (w : Fin 3) : market.deflator t w = 1 / account t w := by
  change account 0 w / account t w = _
  have h : account 0 w = 1 := by norm_num [account]
  rw [h]

/-- The note has a funding-linked coupon on date one and a fixed coupon at maturity. -/
noncomputable def terms : Contracts.TargetRedemption Unit where
  date k := (k : ℝ≥0) + 1
  earlyCount := 1
  date_strict := by
    intro i j h
    have h' : (i : ℝ≥0) < (j : ℝ≥0) := by exact_mod_cast h
    change (i : ℝ≥0) + 1 < (j : ℝ≥0) + 1
    gcongr
  target := 6
  target_pos := by norm_num
  face := 24
  coupon k := if k = 0 then .obs () 1 else .const 1
  coupon_obs := by
    intro k o ho
    by_cases hk : k = 0
    · subst k
      simp [Payoff.obsList] at ho
      subst o
      norm_num
    · simp [hk, Payoff.obsList] at ho

/-- Observe the funding account along one of the three market paths. -/
noncomputable def scenario (w : Fin 3) : Scenario Unit := scenarioAt market.asset w

/-- Exact hitting also accelerates principal, while the low balance leaves principal and the
last coupon outstanding until maturity. Only the high balance earns an extra coupon. -/
theorem settlements (w : Fin 3) :
    terms.clippedNote.cashflows (scenario w) =
      [(1, ![30, 30, 2] w), (2, ![0, 0, 25] w)] ∧
    terms.fullNote.cashflows (scenario w) =
      [(1, ![32, 30, 2] w), (2, ![0, 0, 25] w)] := by
  fin_cases w <;> norm_num [terms, TargetRedemption.clippedNote, TargetRedemption.fullNote,
    cashflows_payFlows, List.range_succ, TargetRedemption.clippedCoupon,
    TargetRedemption.fullCoupon, TargetRedemption.principalPayoff, TargetRedemption.livePayoff,
    TargetRedemption.remainingPayoff, Payoff.put, TargetRedemption.accruedPayoff,
    TargetRedemption.offeredCoupon, Payoff.eval, scenario, scenarioAt, market, account, balance]

/-- A digital coupon of two paid at date one when the account is strictly above seven. -/
noncomputable def rebateDigital : Contract Unit :=
  .pay 1 (.mul (.const 2) (.indicatorLt (.const 7) (.obs () 1)))

private theorem overshoot_cashflows (w : Fin 3) :
    terms.overshootLeg.cashflows (scenario w) = [(1, ![2, 0, 0] w), (2, 0)] := by
  fin_cases w <;> norm_num [terms, TargetRedemption.overshootLeg, cashflows_payFlows,
    List.range_succ, TargetRedemption.overshootPayoff, TargetRedemption.livePayoff, Payoff.call,
    TargetRedemption.accruedPayoff, TargetRedemption.offeredCoupon, Payoff.eval, scenario,
    scenarioAt, market, account, balance]

/-- The clipped note and the early digital match the full note's path value at any discount
curve in this model. The digital is a written claim, not a traded asset of this market. -/
theorem early_digital_matches_overshoot (D : ℝ≥0 → ℝ) (w : Fin 3) :
    terms.fullNote.pathPV D (scenario w) =
      (terms.clippedNote.both rebateDigital).pathPV D (scenario w) := by
  rw [terms.pathPV_fullNote_eq_clippedNote_add, Contract.pathPV_both]
  congr 1
  rw [show terms.overshootLeg.pathPV D (scenario w) =
      ((terms.overshootLeg.cashflows (scenario w)).map fun q ↦ D q.1 * q.2).sum from rfl,
    overshoot_cashflows, rebateDigital, Contract.pathPV_pay]
  fin_cases w <;> norm_num [Payoff.eval, scenario, scenarioAt, market, account, balance]

private theorem clipped_price : market.price law terms.clippedNote = 16 / 3 := by
  rw [market.price_eq_integral_cashflowPV, integral_eq]
  simp only [Market.cashflowPV, HasCashflows.pathPV_contract, Contract.pathPV]
  change (((terms.clippedNote.cashflows (scenario 0)).map
      fun q ↦ market.deflator q.1 0 * q.2).sum +
    ((terms.clippedNote.cashflows (scenario 1)).map
      fun q ↦ market.deflator q.1 1 * q.2).sum +
    ((terms.clippedNote.cashflows (scenario 2)).map
      fun q ↦ market.deflator q.1 2 * q.2).sum) / 3 = _
  simp only [(settlements 0).1, (settlements 1).1, (settlements 2).1]
  norm_num [deflator_eq, account, balance]

private theorem rebate_price : market.price law terms.overshootLeg = 1 / 12 := by
  rw [market.price_eq_integral_cashflowPV, integral_eq]
  simp only [Market.cashflowPV, HasCashflows.pathPV_contract, Contract.pathPV]
  change (((terms.overshootLeg.cashflows (scenario 0)).map
      fun q ↦ market.deflator q.1 0 * q.2).sum +
    ((terms.overshootLeg.cashflows (scenario 1)).map
      fun q ↦ market.deflator q.1 1 * q.2).sum +
    ((terms.overshootLeg.cashflows (scenario 2)).map
      fun q ↦ market.deflator q.1 2 * q.2).sum) / 3 = _
  simp only [overshoot_cashflows]
  norm_num [deflator_eq, account, balance]

/-- The market law prices both notes. Deflation at the early date, not at maturity,
makes the one-state overshoot of two cost `1/12` at issue. -/
theorem prices : market.price law terms.clippedNote = 16 / 3 ∧
    market.price law terms.fullNote = 65 / 12 := by
  have h := Market.price_targetRedemption_full_sub_clipped (M := market) (Q := law)
    terms Integrable.of_finite Integrable.of_finite
  rw [clipped_price, rebate_price] at h
  exact ⟨clipped_price, by linarith⟩

/-- Under the chosen uniform pricing law, `27/5` lies between the two quotes.
No claim is made that this reserve finances a hedge using the traded account. -/
theorem uniform_quote_reserve_comparison : market.price law terms.clippedNote ≤ 27 / 5 ∧
    27 / 5 < market.price law terms.fullNote := by
  rw [prices.1, prices.2]
  norm_num

end MathFinLib.Examples.TargetRedemption
