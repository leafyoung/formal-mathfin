/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib
public import MathFinLibExamples.Applications.FairCoin

/-!
# What upfront charge justifies a lower conversion fee?

The input fuel costs 5 and one unit produces two units of output. On decision date 1 the output
quote is 8 or 2, with equal pricing probabilities. The gross conversion margins are therefore 11
and −1. Settlement is on date 2 at zero interest. The operator can choose between an exercise fee
of 5 with no upfront charge and an exercise fee of 3 with an upfront charge. Both offers lead to
conversion only in the high state, so the reduced exercise fee saves 2 in half the states.

## Main results

* `lower_fee_preferred_iff`: the lower exercise fee is worthwhile at upfront charges up to 1.

## References

* [E. Kirk, *Correlation in the energy markets*][Kirk1995], energy spread options.

## Tags

fuel conversion, tolling, fee comparison, break-even price, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.Examples.TollingBreakEven

open MeasureTheory MathFinLib.Contracts
open scoped NNReal

/-- Index `false` is the input fuel and `true` is the two-state output commodity. -/
noncomputable def market : Market Bool Bool where
  P := FairCoin.market.P
  𝓕 := FairCoin.market.𝓕
  asset i t ω := if i then FairCoin.market.asset () t ω else 5
  numeraire := FairCoin.market.numeraire
  numeraire_pos := FairCoin.market.numeraire_pos
  asset_adapted i t := by
    cases i
    · exact stronglyMeasurable_const
    · exact FairCoin.market.asset_adapted () t
  numeraire_adapted := FairCoin.market.numeraire_adapted

/-- The constant input and the fair-coin output are both martingales under the same law. -/
theorem isPricingMeasure : market.IsPricingMeasure 2 FairCoin.law := by
  have h := FairCoin.isPricingMeasure_law
  refine ⟨h.isProb, h.ac, h.ac', fun i ↦ ?_⟩
  cases i
  · have e : (fun t ω ↦ market.deflated false (min t 2) ω) = fun _ _ ↦ (5 : ℝ) := by
      funext t ω
      simp [Market.deflated, market, FairCoin.numeraire_eq]
    rw [e]
    exact martingale_const _ _ _
  · exact h.martingale ()

/-- One conversion decision at date 1 followed by cash settlement at date 2. -/
def terms : ConversionTolling Bool := ⟨false, true, by decide, ⟨2, by norm_num⟩, 1, 2, by norm_num⟩

private theorem grossMargin_eq (ω : Bool) : terms.grossMargin.eval (scenarioAt market.asset ω) =
    2 * FairCoin.stockValue ω - 5 := by
  simp [terms, ConversionTolling.grossMargin, Payoff.eval, scenarioAt, market,
    FairCoin.asset_of_one_le le_rfl]

private theorem deflator_eq (t : ℝ≥0) (ω : Bool) : market.deflator t ω = 1 :=
  FairCoin.deflator_eq t ω

/-- The fee-3 deal net of the upfront charge is at least as valuable as the fee-5 deal
exactly when the upfront charge does not exceed one currency unit. -/
theorem lower_fee_preferred_iff (charge : ℝ) :
    market.price FairCoin.law (terms.contract 5) + charge ≤
      market.price FairCoin.law (terms.contract 3) ↔ charge ≤ 1 := by
  have hband : ∀ᵐ ω ∂FairCoin.law, terms.grossMargin.eval (scenarioAt market.asset ω) ≤ 3 ∨
      5 ≤ terms.grossMargin.eval (scenarioAt market.asset ω) := by
    apply ae_of_all
    intro ω
    rw [grossMargin_eq]
    cases ω <;> norm_num [FairCoin.stockValue]
  have hs := market.price_conversionTolling_fee_saving FairCoin.law terms
    (by norm_num : (3 : ℝ) ≤ 5) Integrable.of_finite Integrable.of_finite hband
  have hd : market.price FairCoin.law
      (.pay terms.payment (.indicatorLt (.const 3) terms.grossMargin)) = 1 / 2 := by
    simp only [Market.price_contract, Contract.value_pay, Payoff.eval, grossMargin_eq,
      deflator_eq, one_mul, FairCoin.integral_eq]
    norm_num [FairCoin.stockValue]
  rw [hd] at hs
  constructor <;> intro h <;> linarith

end MathFinLib.Examples.TollingBreakEven
