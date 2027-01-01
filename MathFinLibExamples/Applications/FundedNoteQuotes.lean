/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib
public import MathFinLibExamples.Applications.FairCoin

/-!
# Which option legs finance the note?

One season after the stock has moved from 5 to either 2 or 8, settle notes of face 5. Lowering the
written put strike from 5 to 4 costs a half unit relative to the upside participation at 5.
Selling the call above 7 recovers exactly that half unit. For a reverse convertible struck at 5,
a coupon of 3/2 pays for the downside option precisely.

## Main results

* `capping_brings_buffer_to_face`: uncapped and capped quotes are respectively 11/2 and 5.
* `reverseConvertible_par_coupon`: 3/2 is the unique coupon yielding the price of the face payment.

## References

* [J. Hull, *Options, Futures, and Other Derivatives*][Hull], option portfolios.

## Tags

structured notes, funded option portfolios, reverse convertible, buffer, MSC 91G20
-/

@[expose] public section

namespace MathFinLib.Examples.FundedNoteQuotes

open MathFinLib.Contracts MeasureTheory
open scoped NNReal

private theorem vanillaQuotes :
    FairCoin.market.price FairCoin.law (zeroCouponBond 2) = 1 ∧
    FairCoin.market.price FairCoin.law (europeanCall 5 2) = 3 / 2 ∧
    FairCoin.market.price FairCoin.law (europeanCall 7 2) = 1 / 2 ∧
    FairCoin.market.price FairCoin.law (europeanPut 4 2) = 1 ∧
    FairCoin.market.price FairCoin.law (europeanPut 5 2) = 3 / 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Market.price_zeroCouponBond, FairCoin.integral_eq]
    norm_num [FairCoin.deflator_eq]
  all_goals
    simp only [Market.price_contract, europeanCall, europeanCallPayoff, europeanPut,
      europeanPutPayoff, Contract.value_pay, Payoff.eval, scenarioAt, FairCoin.deflator_eq,
      FairCoin.asset_of_one_le (by norm_num : (1 : ℝ≥0) ≤ 2), one_mul, FairCoin.integral_eq]
    norm_num [FairCoin.stockValue]

/-- The fair law prices this market. Capping the buffered note gives up half a unit of call
premium and brings the issue price back to its face payment. -/
theorem capping_brings_buffer_to_face :
    FairCoin.market.IsPricingMeasure 2 FairCoin.law ∧
    FairCoin.market.price FairCoin.law (bufferedNote 5 4 5 2) = 11 / 2 ∧
    FairCoin.market.price FairCoin.law (cappedBufferedNote 5 4 5 7 2) = 5 := by
  obtain ⟨hb, hc, hc', hp, _⟩ := vanillaQuotes
  refine ⟨FairCoin.isPricingMeasure_law, ?_, ?_⟩
  · rw [Market.price_bufferedNote Integrable.of_finite Integrable.of_finite, hb, hc, hp]
    norm_num
  · rw [Market.price_cappedBufferedNote Integrable.of_finite Integrable.of_finite, hb, hc, hc', hp]
    norm_num

/-- The coupon needed to issue the reverse convertible at face is the value of the written put,
not the payoff in the down state or the entire promised repayment. -/
theorem reverseConvertible_par_coupon (coupon : ℝ) :
    FairCoin.market.price FairCoin.law (reverseConvertible 5 coupon 1 5 2) = 5 ↔
      coupon = 3 / 2 := by
  obtain ⟨hb, _, _, _, hp⟩ := vanillaQuotes
  have he := Market.price_reverseConvertible_eq_face_iff
    (M := FairCoin.market) (Q := FairCoin.law) (T := 2)
    Integrable.of_finite Integrable.of_finite 5 coupon 1 5
  simpa only [hb, hp, mul_one, one_mul] using he

end MathFinLib.Examples.FundedNoteQuotes
