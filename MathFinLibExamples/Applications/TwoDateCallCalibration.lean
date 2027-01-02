/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib
public import MathFinLibExamples.Applications.FairCoin

/-!
# Two quoted calls with a positive shadow stock

With unit numéraire the stock is three on date one. It reveals one or five, with equal
probabilities, on date two. Calls at strikes two and three, respectively, both have price one.
The same calibration test rejects Lee's quotes.

## Main results

* `call_prices_and_certificate` computes the contract prices and certifies the sheet.
* `lee_quotes_rejected` rules out the two-date certificate at spread width one.

## Tags

calibration, option quotes, shadow price, martingale
-/

@[expose] public section

namespace MathFinLib.Examples.TwoDateCallCalibration

open MathFinLib.BidAskCalls MathFinLib.Contracts MeasureTheory ProbabilityTheory Set
open scoped NNReal

/-- The two terminal stock fixings. -/
def terminal (a : Bool) : ℝ := if a then 5 else 1

/-- A stock whose final value becomes known on the second date. -/
noncomputable def twoDateMarket : Market Unit Bool :=
  Market.revealed FairCoin.law (D := terminal) (θ := fun _ ↦ 2)
    Measurable.of_discrete measurable_const 3 0

private theorem hnum : twoDateMarket.IsMoneyMarket 0 := Market.isMoneyMarket_revealed

/-- The equal-probability law prices the revealed stock through the second date. -/
theorem law_prices_stock : twoDateMarket.IsPricingMeasure 2 FairCoin.law := by
  refine Market.isPricingMeasure_revealed .rfl .rfl Integrable.of_finite (fun t ↦ ?_) 2
  by_cases ht : (t : ℝ) < 2
  · rw [show {ω : Bool | (t : ℝ) < (2 : ℝ)} = univ from by simp [ht],
      setIntegral_univ, FairCoin.integral_eq, probReal_univ]
    norm_num [terminal]
  · simp [ht]

private theorem price_near : twoDateMarket.price FairCoin.law (europeanCall 2 1) = 1 := by
  rw [Market.price_europeanCall_of_numeraire_exp hnum, FairCoin.integral_eq]
  norm_num [twoDateMarket, Market.revealed]

private theorem price_far : twoDateMarket.price FairCoin.law (europeanCall 3 2) = 1 := by
  rw [Market.price_europeanCall_of_numeraire_exp hnum, FairCoin.integral_eq]
  norm_num [twoDateMarket, Market.revealed, terminal]

private theorem mass (b : Unit) :
    cellSum (fun _ : Bool ↦ ()) (fun a ↦ FairCoin.law.real {a}) b = 1 := by
  cases b
  norm_num [cellSum, FairCoin.real_singleton, Fintype.sum_bool]

private theorem fits :
    FitsTwoDates (fun _ : Unit ↦ 2) (fun _ ↦ 9/10) (fun _ ↦ 11/10)
      (fun _ : Unit ↦ 3) (fun _ ↦ 9/10) (fun _ ↦ 11/10)
      (1/2) (29/10) (31/10) (fun _ ↦ ()) (fun a ↦ FairCoin.law.real {a})
      (twoDateMarket.asset () 2) terminal (fun _ ↦ 3) (fun _ ↦ 3) := by
  refine ⟨⟨fun b ↦ (mass b).symm ▸ zero_le_one, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simp [mass]
  · intro b _
    norm_num
  · norm_num [statePricePricing, mass, mem_Icc]
  · intro i
    norm_num [statePricePricing, mass, mem_Icc]
  · have hD (a : Bool) : twoDateMarket.deflator 2 a = 1 := by
      simp [twoDateMarket, Market.revealed, Market.deflator]
    have hfix (a : Bool) (_ : 0 < FairCoin.law.real {a}) :
        1/2 ≤ twoDateMarket.asset () 2 a ∧
        0 < terminal a ∧ |twoDateMarket.asset () 2 a - terminal a| ≤ 1/2 := by
      cases a <;> norm_num [twoDateMarket, Market.revealed, terminal]
    apply (fitsSheet_iff_market_quotes twoDateMarket FairCoin.law 2 terminal hD hfix).2
    refine ⟨?_, fun i ↦ ?_⟩
    · norm_num [statePricePricing, FairCoin.real_singleton, Fintype.sum_bool, terminal, mem_Icc]
    · cases i
      rw [price_far]
      norm_num [mem_Icc]
  · intro b
    cases b
    rw [mass]
    norm_num [cellSum, FairCoin.real_singleton, Fintype.sum_bool, terminal]

/-- Both actual call prices are one and their finite joint calibration has a certificate. -/
theorem call_prices_and_certificate :
    twoDateMarket.price FairCoin.law (europeanCall 2 1) = 1 ∧
      twoDateMarket.price FairCoin.law (europeanCall 3 2) = 1 ∧
      ∃ p u₂ v₂ u₁ v₁, TwoDateCertificate
        (fun _ : Unit ↦ 2) (fun _ ↦ 9/10) (fun _ ↦ 11/10)
        (fun _ : Unit ↦ 3) (fun _ ↦ 9/10) (fun _ ↦ 11/10)
        (1/2) (29/10) (31/10) p u₂ v₂ u₁ v₁ :=
  ⟨price_near, price_far,
    finite_two_maturity_calibration_iff.mp ⟨Bool, Unit, inferInstance, inferInstance,
      inferInstance, _, _, _, _, _, _, fits⟩⟩

/-- The jointly quoted Lee sheet is infeasible. -/
theorem lee_quotes_rejected :
    ¬ ∃ p u₂ v₂ u₁ v₁, TwoDateCertificate
      (fun _ : Unit ↦ 3) (fun _ ↦ 499/100) (fun _ ↦ 501/100)
      (fun _ : Unit ↦ 5) (fun _ ↦ 199/100) (fun _ ↦ 201/100)
      1 (599/100) (601/100) p u₂ v₂ u₁ v₁ := by
  simpa only [mul_one] using lee_no_two_date_certificate (ε := 1) one_pos

end MathFinLib.Examples.TwoDateCallCalibration
