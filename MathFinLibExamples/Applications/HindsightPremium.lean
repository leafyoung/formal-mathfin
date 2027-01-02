/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# When hindsight costs exactly one put

A floating-strike lookback call, bought at inception, pays `S_T - min_{t ≤ T} S_t`: its holder buys
at the lowest price of the period. The payoff is never below that of the call struck at today's
price, so hindsight has a price. How large is it?

In the Black–Scholes market without dividends, when the rate is `r = σ² / 2`, the lookback call is
worth the at-the-money call plus the at-the-money put, under every pricing measure up to the
maturity (`price_lookback_eq_call_add_put`). Hindsight then costs one at-the-money put. The equality
is between the prices and not between the payoffs: the lookback and the straddle pay different
amounts on almost every path.

The rate `σ² / 2` is the one for which the logarithm of the price has no drift under the pricing
measure. The closed form then loses its power of the spot and its carry term
(`lookbackFloatingFormula_half_sq`). For another rate the two prices differ in general, and the
difference is not computed here. The minimum is monitored continuously, there are no trading costs,
and the rate and the volatility are constant.

## Main results

* `lookbackFloatingFormula_half_sq`: at `r = σ² / 2` the closed form is the Black–Scholes straddle.
* `price_lookback_eq_call_add_put`: the same for the prices, under every pricing measure.

## References

* [M. B. Goldman, H. B. Sosin and M. A. Gatto, *Path dependent options: 'Buy at the low,
  sell at the high'*][GoldmanSosinGatto1979]
* [F. Black and M. Scholes, *The Pricing of Options and Corporate Liabilities*][BlackScholes1973]

## Tags

lookback option, hindsight, straddle, at-the-money put, path-dependent option, JEL G13, MSC 91G20
-/

@[expose] public section

namespace MathFinLib.Examples.HindsightPremium

open MeasureTheory ProbabilityTheory
open MathFinLib MathFinLib.Contracts MathFinLib.Contracts.BlackScholes MathFinLib.Market
open scoped NNReal

/-- **The lookback formula at `r = σ² / 2`** is the sum of the Black–Scholes call and put struck at
the spot. -/
theorem lookbackFloatingFormula_half_sq {S σ T : ℝ} (hS : 0 < S) (hσ : 0 < σ) (hT : 0 < T) :
    lookbackFloatingFormula 1 S S (σ ^ 2 / 2) 0 σ T
      = bsCallFormula S (σ ^ 2 / 2) σ S T + bsPutFormula S (σ ^ 2 / 2) σ S T := by
  have hs : √T ≠ 0 := (Real.sqrt_pos.2 hT).ne'
  have h1 : bsd1 S S (σ ^ 2 / 2) σ T = σ * √T := by
    rw [bsd1, div_self hS.ne', Real.log_one, div_eq_iff (mul_ne_zero hσ.ne' hs)]
    linear_combination -σ ^ 2 * Real.sq_sqrt hT.le
  have h2 : bsd2 S S (σ ^ 2 / 2) σ T = 0 := by rw [bsd2, h1, sub_self]
  have h3 : -(σ * √T) + 2 * (σ ^ 2 / 2) * √T / σ = 0 := by
    field_simp
    ring
  have h4 : σ ^ 2 / (2 * (σ ^ 2 / 2)) = 1 := by field_simp
  have he : Real.exp (-(σ ^ 2 / 2 * T)) * Real.exp (σ ^ 2 / 2 * T) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  simp only [lookbackFloatingFormula, bsCallFormula, bsPutFormula, sub_zero, h1, h2, h3, h4,
    one_mul, neg_mul, neg_zero, zero_mul, Real.exp_zero, mul_one, div_self hS.ne', Real.one_rpow]
  linear_combination (-S * Phi (-(σ * √T))) * he

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ R : Measure Ω} [IsProbabilityMeasure μ]
  {W : ℝ≥0 → Ω → ℝ}

/-- **At `r = σ² / 2` hindsight costs one at-the-money put**: under every pricing measure up to
`T`, the floating-strike lookback call started at the spot `S` is worth the call and the put struck
at `S` together. -/
theorem price_lookback_eq_call_add_put (hW : IsMeasurablePathPreBrownian W μ)
    (hWcont : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) {S a σ : ℝ} {T : ℝ≥0}
    (hR : (market μ hW.measurable S a (σ ^ 2 / 2) σ).IsPricingMeasure T R)
    (hS : 0 < S) (hσ : 0 < σ) (hT : 0 < T) :
    (market μ hW.measurable S a (σ ^ 2 / 2) σ).price R (FloatingLookbackCall.mk T S)
      = (market μ hW.measurable S a (σ ^ 2 / 2) σ).price R (europeanCall S T)
        + (market μ hW.measurable S a (σ ^ 2 / 2) σ).price R (europeanPut S T) := by
  have hT' : (0 : ℝ) < T := NNReal.coe_pos.2 hT
  rw [price_floatingLookbackCall_of_isPricingMeasure hW hWcont hR (by positivity) hS le_rfl hσ hT
      le_rfl, lookbackFloatingFormula_half_sq hS hσ hT',
    price_europeanCall_eq_bsCallPrice_of_isPricingMeasure hW hWcont hS hσ hT' hR,
    price_europeanPut_eq_bsPutPrice_of_isPricingMeasure hW hWcont hS hσ hT' hR,
    bsCallPrice_eq_formula hS hS hσ hT', bsPutPrice_eq_formula hS hS hσ hT']

end MathFinLib.Examples.HindsightPremium
