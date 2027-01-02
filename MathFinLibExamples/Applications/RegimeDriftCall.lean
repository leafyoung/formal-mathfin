/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib

/-!
# A call on a stock whose expected return switches

A stock has volatility 20% and an expected return of 8%. If the Brownian motion that drives it is
negative after one year, the expected return becomes −10% from then on. The rate is 3%. What is a
two-year call struck at 100 worth when the stock is at 100, and does a desk that ignores the switch
quote a different price?

The drift is bounded and predictable, so the Girsanov measure of its market price of risk prices
the market (`isPricingMeasure_driftGirsanovMeasure`). The call is worth the Black–Scholes value
`bsCallPrice 100 0.03 0.2 100 2`, and every contract that reads the stock at fixed dates within the
two years has the price given by a desk that uses 8% throughout.

The inputs are illustrative. The driver is BrownianMotion's canonical Brownian motion with its
natural filtration. Prices are those under the Girsanov measure of each market.

## Main definitions

* `regimeDrift`: the expected return that switches from 8% to −10%.
* `regimeMarket`, `regimeMeasure`: the market with this drift and its Girsanov measure.

## Main results

* `isStronglyPredictable_regimeDrift`: the switching drift is predictable.
* `abs_regimeDrift_le`: it is at most 10% in absolute value.
* `call_value`: the two-year call has its Black–Scholes value.
* `desks_agree`: every fixed-dated contract read within two years has the price of the constant
  drift.

## References

* [S. E. Shreve, *Stochastic Calculus for Finance II: Continuous-Time Models*][ShreveSCFII], 5.2

## Tags

random drift, regime switch, Black–Scholes model, risk-neutral valuation, MSC 91G20, JEL G13
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open MathFinLib MathFinLib.ItoIntegralL2 MathFinLib.Contracts MathFinLib.Contracts.BlackScholes
open MathFinLib.BlackScholes.AmericanPut.Stopping (brownian_filtered)
open scoped NNReal

namespace MathFinLib.Examples.RegimeDriftCall

/-- The expected return: 8%, and −10% after time 1 on the event that the driver is negative at 1. -/
noncomputable def regimeDrift (u : ℝ≥0) (ω : ℝ≥0 → ℝ) : ℝ :=
  0.08 - (Set.Ioi (1 : ℝ≥0) ×ˢ {ω | brownian 1 ω < 0}).indicator (fun _ ↦ 0.18) (u, ω)

/-- The switch is decided at time 1 and acts strictly later, so the drift is predictable. -/
theorem isStronglyPredictable_regimeDrift :
    IsStronglyPredictable (natFiltration measurable_brownian) regimeDrift :=
  stronglyMeasurable_const.sub (stronglyMeasurable_const.indicator
    (measurableSet_predictable_Ioi_prod
      ((brownian_filtered.stronglyAdapted 1).measurable measurableSet_Iio)))

/-- The drift is at most 10% in absolute value. -/
theorem abs_regimeDrift_le (u : ℝ≥0) (ω : ℝ≥0 → ℝ) : |regimeDrift u ω| ≤ 0.1 := by
  classical
  rw [regimeDrift, Set.indicator_apply]
  split_ifs <;> norm_num [abs_le]

/-- The stock with the switching drift and the bank account at 3%. -/
noncomputable def regimeMarket : Market Unit (ℝ≥0 → ℝ) :=
  driftMarket gaussianLimit brownian_filtered.stronglyAdapted
    isStronglyPredictable_regimeDrift 100 0.03 0.2

/-- The Girsanov measure of the switching drift over two years. -/
noncomputable def regimeMeasure : Measure (ℝ≥0 → ℝ) :=
  driftGirsanovMeasure brownian_filtered isStronglyPredictable_regimeDrift
    abs_regimeDrift_le 0.03 0.2 2

/-- The Girsanov measure prices the market for two years, and the two-year call struck at 100 is
worth its Black–Scholes value. -/
theorem call_value : regimeMarket.IsPricingMeasure 2 regimeMeasure ∧
    regimeMarket.price regimeMeasure (europeanCall 100 2)
      = bsCallPrice 100 0.03 0.2 100 (2 : ℝ≥0) :=
  ⟨isPricingMeasure_driftGirsanovMeasure _ _ _ (by norm_num) le_rfl,
    price_europeanCall_driftMarket _ _ _ (by norm_num) le_rfl (by norm_num)⟩

/-- A desk that expects 8% throughout quotes the same price for every contract that pays at fixed
dates and reads the stock within the two years. -/
theorem desks_agree (c : Contract Unit) (hc : c.FixedDated) (h : ∀ p ∈ c.obsList, p.2 ≤ 2) :
    regimeMarket.price regimeMeasure c
      = (market gaussianLimit measurable_brownian 100 0.08 0.03 0.2).price
          (constGirsanovMeasure isMeasurablePathPreBrownian_brownian
            ((0.08 - 0.03) / 0.2) 2) c :=
  price_driftMarket_eq_market _ _ _ (by norm_num) 0.08 2 c hc h

end MathFinLib.Examples.RegimeDriftCall
