/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# Touch and terminal loss are separate decisions

The note promises face 100 and coupon 5, subject to a written put with strike 100.
The only monitoring date is 1 with barrier 70. The put loss is settled on date 2.

## Main results

* `touch_and_terminal_loss`: the same terminal quote can yield 95 or 105 depending on whether
  the earlier quote was exactly at the barrier. A recovery to 110 leaves no loss even after a touch.
* `no_touch_protection_premium`: discounting the 10-unit avoided loss gives a price premium of `1/9`
  over an otherwise identical vanilla-funded note.

## References

* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], exotic options.

## Tags

barrier touch, reverse convertible, redemption, MSC 91G20, JEL G13
-/

@[expose] public section

open MeasureTheory MathFinLib.Contracts
open scoped NNReal

namespace MathFinLib.Examples.GridBarrierRedemption

/-- The date 1 quote touches or narrowly misses the barrier; the terminal quote is separate. -/
noncomputable def quote (touch : Bool) (terminal : ℝ) : Scenario Unit :=
  fun _ t ↦ if t = 1 then (if touch then 70 else 71) else terminal

/-- Touching exactly 70 activates exposure but does not fix the terminal loss. -/
theorem touch_and_terminal_loss :
    let note := barrierReverseConvertible 100 5 1 100 70 1 2 []
    note.pathPV (fun _ ↦ 1) (quote true 90) = 95 ∧
      note.pathPV (fun _ ↦ 1) (quote false 90) = 105 ∧
      note.pathPV (fun _ ↦ 1) (quote true 110) = 105 := by
  dsimp only
  norm_num [pathPV_barrierReverseConvertible, List.mem_singleton, quote, max_def,
    show (2 : ℝ≥0) ≠ 1 by norm_num]

/-- A deterministic law for the path that misses the barrier. -/
noncomputable def law : Measure Unit := Measure.dirac ()
instance : IsProbabilityMeasure law := by unfold law; infer_instance

/-- The account matches the no-touch quotes on the monitoring and terminal dates. -/
noncomputable def account (t : ℝ≥0) : ℝ := if t = 1 then 71 else if t = 2 then 90 else 1

/-- The deterministic funding account stays strictly positive. -/
theorem account_pos (t : ℝ≥0) : 0 < account t := by
  unfold account
  split_ifs <;> norm_num

/-- The observed traded bond has unit face at date 3, when the account is 1. -/
noncomputable def market : Market Unit Unit :=
  Rates.deterministicMarket law account account_pos (fun _ ↦ 3)

/-- The law prices the traded bond through the note's settlement. -/
theorem pricingLaw : market.IsPricingMeasure 2 law :=
  Rates.isPricingMeasure_deterministicMarket law account account_pos (fun _ ↦ 3) 2

/-- The barrier protects 10 at maturity without changing the face or the coupon. -/
theorem no_touch_protection_premium :
    market.price law (barrierReverseConvertible 100 5 1 100 70 1 2 []) -
      market.price law (reverseConvertible 100 5 1 100 2) = 1 / 9 := by
  rw [market.price_barrierReverseConvertible law _ _ _ _ _ _
      Integrable.of_finite Integrable.of_finite,
    Market.price_reverseConvertible (M := market) (Q := law) (T := 2)
      Integrable.of_finite Integrable.of_finite]
  simp only [downAndIn, europeanPut, Market.price_contract, Contract.value_eq_integral,
    Contract.pathPV_pay, law, integral_dirac, eval_downAndInPayoff, List.mem_singleton,
    scenarioAt, europeanPutPayoff, Payoff.eval]
  norm_num [Market.deflator, market, Rates.deterministicMarket, account, max_def,
    show (2 : ℝ≥0) ≠ 1 by norm_num, show (3 : ℝ≥0) ≠ 1 by norm_num, show (3 : ℝ≥0) ≠ 2 by norm_num]

end MathFinLib.Examples.GridBarrierRedemption
