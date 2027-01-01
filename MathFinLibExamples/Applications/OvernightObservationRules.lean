/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# Three observation rules on a nonuniform overnight calendar

A synthetic one-outcome market distinguishes the conventions using the same coupon, a single
benchmark, and nonuniform weights. The coupon accrues over date indices 2 to 5 and pays at 6.
The one-day lookback and observation shift both read indices 1, 2 and 3, but apply different
weights. A two-interval lockout uses fixing 2 in all three factors, retaining all three weights.
Changing fixing 4 in a second market moves the ordinary coupon price but not the lockout price.
There are no empirical inputs and no distributional approximation.

## Main definitions

* `OvernightObservationRules.calendar`, `OvernightObservationRules.period`: the calendar
  and a three-interval coupon with delayed payment.
* `OvernightObservationRules.market`: the original and revised deterministic markets with
  constant deflated benchmark prices.

## Main results

* `OvernightObservationRules.valueInputs`: deflated cashflows are integrable and payments adapted
  in both markets for every rule on this coupon.
* `OvernightObservationRules.observation_weight_totals`: original weights sum to `2/3`;
  shifted weights sum to `19/12`.
* `OvernightObservationRules.lookback_and_shift_prices`: prices of `77/576` and `5/12`;
  the two rules read the same rates but the weights do not give the same price.
* `OvernightObservationRules.shift_not_observation_bond_difference`: the earlier funding
  match does not justify pricing as if settlement were on the shifted end date.
* `OvernightObservationRules.lockout_price`: the separate factors of the lockout are worth `23/144`.
* `OvernightObservationRules.revised_fixing_is_ignored_by_lockout`: changing the last ordinary
  fixing from `6` to `7` changes its coupon price from `7/24` to `5/16` but cannot move the lockout.

## References

* [A. Lyashenko and F. Mercurio, *Looking forward to backward-looking rates*][LyashenkoMercurio2019].

## Tags

overnight coupon, business-day calendar, lookback, observation shift, lockout, MSC 91G30, JEL G12
-/

@[expose] public section

open MeasureTheory ProbabilityTheory MathFinLib.Contracts
open scoped NNReal BigOperators

namespace MathFinLib.Examples.OvernightObservationRules

/-- Consecutive indexed dates with different year fractions at intervals 2, 3 and 4. -/
noncomputable def calendar : OvernightBusinessCalendar where
  date j := (j : ℝ≥0)
  date_strictMono := by
    intro a b hab
    change (a : ℝ≥0) < (b : ℝ≥0)
    exact_mod_cast hab
  daycount j := if j = 2 then 1 / 4 else if j = 3 then 1 / 3 else if j = 4 then 1 / 12 else 1
  daycount_pos j := by split_ifs <;> norm_num

/-- The accrual slots start at 2, 3 and 4, with payment at date 6. -/
noncomputable def period : OvernightAccrualPeriod calendar where
  start := 2
  resets := 3
  payment := 6
  end_le_payment := by norm_num [calendar]

/-- The account is worth `1, 2, 3, 6, 9, 12` at dates 1 through 6. The revised account
is instead worth `7` throughout the interval starting at date 4 and ending just before 5. -/
noncomputable def account (revised : Bool) (t : ℝ≥0) : ℝ :=
  if t < 2 then 1 else if t < 3 then 2 else if t < 4 then 3 else
    if t < 5 then (if revised then 7 else 6) else if t < 6 then 9 else 12

/-- There is one outcome. -/
noncomputable def law : Measure Unit := Measure.dirac ()

instance : IsProbabilityMeasure law := by
  unfold law
  infer_instance

/-- The benchmark asset is one unit of the funding account. -/
noncomputable def market (revised : Bool) : Market Unit Unit where
  P := law
  𝓕 := Filtration.const ℝ≥0 _ le_rfl
  asset _ t _ := account revised t
  numeraire t _ := account revised t
  numeraire_pos t _ := by unfold account; split_ifs <;> norm_num
  asset_adapted _ _ := stronglyMeasurable_const
  numeraire_adapted _ := stronglyMeasurable_const

/-- The deterministic law prices either market at any horizon: the deflated asset is one. -/
theorem pricingLaw (revised : Bool) (T : ℝ≥0) : (market revised).IsPricingMeasure T law := by
  refine ⟨inferInstance, .rfl, .rfl, fun i ↦ ?_⟩
  have h : (market revised).deflated i = (fun _ _ ↦ 1) := by
    funext t ω
    exact div_self ((market revised).numeraire_pos t ω).ne'
  rw [h]
  exact martingale_const _ _ _

/-- In either deterministic market, every convention for this coupon satisfies the analytic
inputs for dynamic valuation: the finite law makes the deflated payment integrable, and the
calendar proves it is known by settlement. -/
theorem valueInputs (revised : Bool) (obs : OvernightObservationRule period.start period.resets)
    (rule : OvernightConvention) :
    (market revised).CashflowValueInputs law (overnightLeg (fun _ ↦ period.toCoupon () obs) rule 1) :=
  (market revised).cashflowValueInputs_overnightObservationLeg law (fun _ ↦ period) (fun _ ↦ ())
    (fun _ ↦ obs) rule 1 (fun _ _ ↦ Integrable.of_finite)

private theorem integral_law (f : Unit → ℝ) : ∫ ω, f ω ∂law = f () :=
  integral_dirac f ()

private theorem deflator_eq (revised : Bool) (t : ℝ≥0) (ω : Unit) :
    (market revised).deflator t ω = 1 / account revised t := by
  change account revised 0 / account revised t = _
  norm_num [account]

private theorem earlierFunding : ∀ᵐ ω ∂law, ∀ (i : ℕ), i < 1 → ∀ j < period.resets,
    1 + calendar.daycount (period.start - 1 + j) *
      (market false).asset () (calendar.date (period.start - 1 + j)) ω =
        (market false).numeraire (calendar.date (period.start - 1 + (j + 1))) ω /
          (market false).numeraire (calendar.date (period.start - 1 + j)) ω := by
  refine ae_of_all _ fun ω _ _ j hj ↦ ?_
  change j < 3 at hj
  interval_cases j <;> norm_num [period, calendar, market, account]

/-- Shifting the calendar weights makes a difference even before applying any fixing rates. -/
theorem observation_weight_totals :
    (period.toCoupon () (.lookback 1 (by decide))).accrual = 2 / 3 ∧
      (period.toCoupon () (.observationShift 1 (by decide))).accrual = 19 / 12 := by
  norm_num [OvernightAccrualPeriod.accrual_toCoupon, OvernightObservationRule.weightIndex,
    period, calendar, Finset.sum_range_succ]

/-- Fixing rates `1, 2, 3` are read in both cases. The lookback reweights their funding increments,
whereas the observation shift has gross funding growth `6 / 1` before settlement discounting. -/
theorem lookback_and_shift_prices :
    (market false).price law (overnightLookbackLeg (fun _ ↦ period) (fun _ ↦ ())
      (fun _ ↦ 1) (fun _ ↦ by decide) .compounded 1) = 77 / 576 ∧
    (market false).price law (overnightObservationShiftLeg (fun _ ↦ period) (fun _ ↦ ())
      (fun _ ↦ 1) (fun _ ↦ by decide) .compounded 1) = 5 / 12 := by
  constructor
  · rw [(market false).price_overnightLookback_of_rollover law (fun _ ↦ period) (fun _ ↦ ())
      (fun _ ↦ 1) (fun _ ↦ by decide) 1 earlierFunding, integral_law, Finset.sum_range_one,
      deflator_eq]
    norm_num [period, calendar, market, account, Finset.prod_range_succ]
  · rw [(market false).price_overnightObservationShift_of_rollover law (fun _ ↦ period) (fun _ ↦ ())
      (fun _ ↦ 1) (fun _ ↦ by decide) 1 earlierFunding, integral_law, Finset.sum_range_one,
      deflator_eq]
    norm_num [period, calendar, market, account]

/-- The shifted window starts at 1 and ends at 4, but the actual coupon pays at 6. It is
worth `5/12`, not the `5/6` obtained using the discount factor at the shifted end. -/
theorem shift_not_observation_bond_difference :
    (market false).price law (overnightObservationShiftLeg (fun _ ↦ period) (fun _ ↦ ())
      (fun _ ↦ 1) (fun _ ↦ by decide) .compounded 1) ≠
    (market false).price law (zeroCouponBond 1) - (market false).price law (zeroCouponBond 4) := by
  rw [lookback_and_shift_prices.2]
  norm_num [Market.price_zeroCouponBond, integral_law, deflator_eq, account]

private theorem price_one (revised : Bool) (obs : OvernightObservationRule period.start period.resets) :
    (market revised).price law (overnightLeg (fun _ ↦ period.toCoupon () obs) .compounded 1) =
      (1 / 12) * (period.toCoupon () obs).amount (scenarioAt (market revised).asset ())
        .compounded := by
  rw [(market revised).price_overnightLeg, integral_law, Finset.sum_range_one]
  change (market revised).deflator 6 () * _ = _
  rw [deflator_eq]
  norm_num [account]

/-- The lockout repeats fixing `2` with weights `1/4, 1/3, 1/12` in separate factors. -/
theorem lockout_price :
    (market false).price law (overnightLockoutLeg (fun _ ↦ period) (fun _ ↦ ())
      (fun _ ↦ 2) (fun _ ↦ by decide) .compounded 1) = 23 / 144 := by
  rw [overnightLockoutLeg, price_one, ← eval_overnightPayoff, eval_compounded_lockout]
  norm_num [period, calendar, market, account, scenarioAt, Finset.prod_range_succ, min_def]

/-- Raising the date-4 fixing moves the ordinary leg but leaves the lockout leg unchanged.
The invariance is proved by agreement on only the eligible fixing and payment deflator. -/
theorem revised_fixing_is_ignored_by_lockout :
    (market true).price law (overnightLockoutLeg (fun _ ↦ period) (fun _ ↦ ())
        (fun _ ↦ 2) (fun _ ↦ by decide) .compounded 1) =
      (market false).price law (overnightLockoutLeg (fun _ ↦ period) (fun _ ↦ ())
        (fun _ ↦ 2) (fun _ ↦ by decide) .compounded 1) ∧
    (market false).price law (overnightLeg (fun _ ↦ period.toCoupon () .ordinary) .compounded 1) =
      7 / 24 ∧
    (market true).price law (overnightLeg (fun _ ↦ period.toCoupon () .ordinary) .compounded 1) =
      5 / 16 := by
  refine ⟨?_, ?_, ?_⟩
  · refine (market true).price_overnightLockout_congr law (market false) (fun _ ↦ period)
      (fun _ ↦ ()) (fun _ ↦ 2) (fun _ ↦ by decide) .compounded 1 ?_ ?_
    · exact ae_of_all _ fun ω _ _ ↦ by norm_num [period, deflator_eq, account]
    · refine ae_of_all _ fun ω _ _ j hj ↦ ?_
      change j < 1 at hj
      interval_cases j
      norm_num [period, calendar, market, account]
  all_goals
    rw [price_one]
    norm_num [OvernightCoupon.amount, OvernightAccrualPeriod.toCoupon,
      OvernightObservationRule.fixingIndex, OvernightObservationRule.weightIndex,
      period, calendar, market, account, scenarioAt, Finset.prod_range_succ]

end MathFinLib.Examples.OvernightObservationRules
