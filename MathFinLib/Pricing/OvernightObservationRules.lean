/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Contracts.Instruments.OvernightObservationRules
public import MathFinLib.Pricing.OvernightCashflows

/-!
# Valuing calendar-based overnight coupons

Each coupon uses the observed dates and year fractions selected by its own rule but settles
on the original payment date. The cashflows are ordinary `payFlows`; the valuation is the
existing cashflow integral. Settlement-date adaptedness follows from the calendar bounds.
The integral is a financial price when the measure prices the market through the payment
horizon and the deflated payments are integrable.

## Main results

* `valueOf_overnightObservationLeg`: the cashflow integral for a mix of observation rules.
* `Market.cashflowValueInputs_overnightObservationLeg`: dynamic valuation inputs from the
  fixing-date bounds and integrability of the individual deflated payments.
* `Market.price_overnightObservationShift_of_rollover`: the earlier funding-account ratio is
  discounted at original settlement, not at the end of the observation window.
* `Market.price_overnightLookback_of_rollover`: each earlier funding return must be reweighted
  before compounding if accrual uses the original year fractions.
* `Market.price_overnightLockout_congr`: the price is independent of post-cutoff rates if the
  eligible fixings and actual payment deflators agree.

These results do not impose a distribution on the fixing strip or price an option on it by Black.
The rollover formulas require the funding identity on the actual observed intervals, not merely
on the coupon's accrual dates.

## References

* [Lyashenko and Mercurio, *Looking forward to backward-looking rates*][LyashenkoMercurio2019].

## Tags

overnight coupon, observation shift, lookback, lockout, discounting, MSC 91G30, JEL G12
-/

@[expose] public section

open MeasureTheory MathFinLib.Contracts
open scoped NNReal BigOperators

namespace MathFinLib.Contracts

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {cal : OvernightBusinessCalendar}

/-- Evaluate a schedule of calendar-based coupons in the common `valueOf` interpreter.
The same schedule can mix observation rules; each coupon uses its own settlement date. -/
theorem valueOf_overnightObservationLeg (Q : Measure Ω) (D : ℝ≥0 → Ω → ℝ)
    (X : ι → ℝ≥0 → Ω → ℝ) (p : ℕ → OvernightAccrualPeriod cal) (index : ℕ → ι)
    (obs : ∀ i, OvernightObservationRule (p i).start (p i).resets)
    (rule : OvernightConvention) (n : ℕ) :
    HasCashflows.valueOf Q D X (fun _ ↦ overnightLeg (fun i ↦ (p i).toCoupon (index i) (obs i))
        rule n) = ∫ ω, ∑ i ∈ Finset.range n,
        D (p i).payment ω * ((p i).toCoupon (index i) (obs i)).amount (scenarioAt X ω) rule ∂Q := by
  simp only [HasCashflows.valueOf, pathPV_overnightLeg, OvernightAccrualPeriod.payment_toCoupon]

end MathFinLib.Contracts

namespace MathFinLib.Market

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {cal : OvernightBusinessCalendar}
  (M : Market ι Ω) (Q : Measure Ω)

/-- The observation schedule itself guarantees payment-date adaptedness. With integrable
individual deflated payments, the existing cashflow price process applies to the whole leg. -/
theorem cashflowValueInputs_overnightObservationLeg (p : ℕ → OvernightAccrualPeriod cal)
    (index : ℕ → ι) (obs : ∀ i, OvernightObservationRule (p i).start (p i).resets)
    (rule : OvernightConvention) (n : ℕ)
    (hint : ∀ i < n, Integrable (fun ω ↦ M.deflator (p i).payment ω *
      ((p i).toCoupon (index i) (obs i)).amount (scenarioAt M.asset ω) rule) Q) :
    M.CashflowValueInputs Q (overnightLeg (fun i ↦ (p i).toCoupon (index i) (obs i)) rule n) := by
  unfold overnightLeg
  apply CashflowValueInputs.payFlows
  · intro i _ u hu
    rw [obsList_overnightPayoff] at hu
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hu
    exact ((p i).fixing_lt_payment (index i) (obs i) (List.mem_range.mp hj)).le
  · simpa only [eval_overnightPayoff, OvernightAccrualPeriod.payment_toCoupon] using hint

/-- Under the funding match on the observation window, the observation-shift leg prices the
funding-account growth over that window less principal at each original settlement date. The
expectation need not reduce to an observation-window bond difference. -/
theorem price_overnightObservationShift_of_rollover (p : ℕ → OvernightAccrualPeriod cal)
    (index : ℕ → ι) (lag : ℕ → ℕ) (h : ∀ i, lag i ≤ (p i).start) (n : ℕ)
    (hroll : ∀ᵐ ω ∂Q, ∀ i < n, ∀ j < (p i).resets,
      1 + cal.daycount ((p i).start - lag i + j) *
        M.asset (index i) (cal.date ((p i).start - lag i + j)) ω =
          M.numeraire (cal.date ((p i).start - lag i + (j + 1))) ω /
            M.numeraire (cal.date ((p i).start - lag i + j)) ω) :
    M.price Q (overnightObservationShiftLeg p index lag h .compounded n) =
      ∫ ω, ∑ i ∈ Finset.range n, M.deflator (p i).payment ω *
        (M.numeraire (cal.date ((p i).start - lag i + (p i).resets)) ω /
          M.numeraire (cal.date ((p i).start - lag i)) ω - 1) ∂Q := by
  rw [overnightObservationShiftLeg, M.price_overnightLeg]
  refine integral_congr_ae ?_
  filter_upwards [hroll] with ω hω
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [OvernightAccrualPeriod.payment_toCoupon,
    amount_observationShift_of_rollover (p i) (index i) (lag i) (h i) (scenarioAt M.asset ω)
    (fun t ↦ M.numeraire t ω) (fun t ↦ M.numeraire_pos t ω) (hω i (Finset.mem_range.mp hi))]

/-- For a lookback, the same funding match on the observation window requires an interval-wise
ratio of year fractions before forming each growth factor, rather than a telescoping ratio. -/
theorem price_overnightLookback_of_rollover (p : ℕ → OvernightAccrualPeriod cal)
    (index : ℕ → ι) (lag : ℕ → ℕ) (h : ∀ i, lag i ≤ (p i).start) (n : ℕ)
    (hroll : ∀ᵐ ω ∂Q, ∀ i < n, ∀ j < (p i).resets,
      1 + cal.daycount ((p i).start - lag i + j) *
        M.asset (index i) (cal.date ((p i).start - lag i + j)) ω =
          M.numeraire (cal.date ((p i).start - lag i + (j + 1))) ω /
            M.numeraire (cal.date ((p i).start - lag i + j)) ω) :
    M.price Q (overnightLookbackLeg p index lag h .compounded n) =
      ∫ ω, ∑ i ∈ Finset.range n, M.deflator (p i).payment ω *
        ((∏ j ∈ Finset.range (p i).resets, (1 + cal.daycount ((p i).start + j) /
          cal.daycount ((p i).start - lag i + j) *
          (M.numeraire (cal.date ((p i).start - lag i + (j + 1))) ω /
            M.numeraire (cal.date ((p i).start - lag i + j)) ω - 1))) - 1) ∂Q := by
  rw [overnightLookbackLeg, M.price_overnightLeg]
  refine integral_congr_ae ?_
  filter_upwards [hroll] with ω hω
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [OvernightAccrualPeriod.payment_toCoupon,
    amount_lookback_of_rollover (p i) (index i) (lag i) (h i) (scenarioAt M.asset ω)
    (fun t ↦ M.numeraire t ω) (hω i (Finset.mem_range.mp hi))]

/-- Under a common law, changing post-cutoff rates alone cannot reprice a lockout leg. It
suffices that the models agree almost surely on the eligible fixings and on the deflator
at each actual settlement. For pricing in both markets, the law must be a pricing measure
in each and the deflated payments must be integrable. -/
theorem price_overnightLockout_congr (M' : Market ι Ω) (p : ℕ → OvernightAccrualPeriod cal)
    (index : ℕ → ι) (cut : ℕ → ℕ) (h : ∀ i, cut i < (p i).resets)
    (rule : OvernightConvention) (n : ℕ)
    (hD : ∀ᵐ ω ∂Q, ∀ i < n, M.deflator (p i).payment ω = M'.deflator (p i).payment ω)
    (hfix : ∀ᵐ ω ∂Q, ∀ i < n, ∀ j < (p i).resets - cut i,
      M.asset (index i) (cal.date ((p i).start + j)) ω =
        M'.asset (index i) (cal.date ((p i).start + j)) ω) :
    M.price Q (overnightLockoutLeg p index cut h rule n) =
      M'.price Q (overnightLockoutLeg p index cut h rule n) := by
  simp only [overnightLockoutLeg, price_overnightLeg, OvernightAccrualPeriod.payment_toCoupon]
  refine integral_congr_ae ?_
  filter_upwards [hD, hfix] with ω hDω hfixω
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' := Finset.mem_range.mp hi
  change M.deflator (p i).payment ω * _ = M'.deflator (p i).payment ω * _
  rw [hDω i hi', amount_lockout_congr (p i) (index i) (cut i) (h i)
    (s := scenarioAt M.asset ω) (t := scenarioAt M'.asset ω) (hfixω i hi') rule]

end MathFinLib.Market
