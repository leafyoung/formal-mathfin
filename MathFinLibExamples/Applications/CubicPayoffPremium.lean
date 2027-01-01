/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib
public import MathFinLibExamples.Applications.FairCoin

/-!
# The cubic payoff premium in a two-state market

At zero interest the stock goes from `5` to either `8` or `2`, with equal pricing
probabilities. The third moment of its increment is zero, but the cubic payoff is worth
`260`, not the cube of today's stock price, `125`. The difference `135` comes from the
level times squared increment in the martingale third-moment formula.

## Main results

* `cubicPayoff_value_and_centered_moment`: checks the cubic payoff value and the vanishing third
  moment of the stock increment under the same arbitrage-free market law.

## References

* [S. E. Shreve, *Stochastic Calculus for Finance I*][ShreveSCFI], §1.1.

## Tags

martingale, third moment, cubic payoff, MSC 91G20
-/

@[expose] public section

namespace MathFinLib.Examples.CubicPayoffPremium

open MeasureTheory
open scoped NNReal

/-- The quoted stock, sampled at the integer dates and stopped at date two. The deflator is one. -/
noncomputable def stock (n : ℕ) (ω : Bool) : ℝ :=
  FairCoin.market.deflated () (min (n : ℝ≥0) 2) ω

private theorem stock_zero (ω : Bool) : stock 0 ω = 5 := by
  norm_num [stock, Market.deflated, FairCoin.numeraire_eq, FairCoin.asset_zero]

private theorem stock_one (ω : Bool) : stock 1 ω = FairCoin.stockValue ω := by
  norm_num [stock, Market.deflated, FairCoin.numeraire_eq, FairCoin.asset_of_one_le le_rfl]

/-- Under the pricing law the zero-rate cubic payoff is worth `260`, even though the third
moment of the stock increment is zero. The latter alone would miss a premium of `135`. -/
theorem cubicPayoff_value_and_centered_moment :
    (∫ ω, stock 1 ω ^ 3 ∂FairCoin.law) = 260 ∧
      (∫ ω, (stock 1 ω - stock 0 ω) ^ 3 ∂FairCoin.law) = 0 := by
  have hmart : Martingale stock
      (ContinuousMarket.sampledFiltration FairCoin.market.𝓕 (Nat.mono_cast (α := ℝ≥0)))
      FairCoin.law :=
    ContinuousMarket.martingale_comp_monotone (FairCoin.isPricingMeasure_law.martingale ())
      (Nat.mono_cast (α := ℝ≥0))
  have hi : Integrable (fun ω ↦ (stock 1 ω - stock 0 ω) ^ 3) FairCoin.law := .of_finite
  have hthird : (∫ ω, (stock 1 ω - stock 0 ω) ^ 3 ∂FairCoin.law) = 0 := by
    rw [FairCoin.integral_eq]
    norm_num [stock_zero, stock_one, FairCoin.stockValue]
  have hsecond : (∫ ω, stock 0 ω * (stock 1 ω - stock 0 ω) ^ 2 ∂FairCoin.law) = 45 := by
    rw [FairCoin.integral_eq]
    norm_num [stock_zero, stock_one, FairCoin.stockValue]
  have hbound (ω : Bool) : |stock 0 ω| ≤ 5 := by rw [stock_zero, abs_of_nonneg (by norm_num)]
  have h := integral_cube_sub_cube_of_martingale hmart (k := 0) hbound hi
  change (∫ ω, stock 1 ω ^ 3 - stock 0 ω ^ 3 ∂FairCoin.law) = _ at h
  rw [hsecond, hthird, integral_sub Integrable.of_finite Integrable.of_finite] at h
  have hinitial : (∫ ω, stock 0 ω ^ 3 ∂FairCoin.law) = 125 := by
    rw [FairCoin.integral_eq]
    norm_num [stock_zero]
  rw [hinitial] at h
  exact ⟨by linarith only [h], hthird⟩

end MathFinLib.Examples.CubicPayoffPremium
