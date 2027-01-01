/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib
public import MathFinLibExamples.Applications.FairCoin

/-!
# Buying a seasoned payment stream before or after a stock is revealed

The stream paid 100 at issue. Its remaining payments are a coupon of one at date one and the
stock value at date two. The strike is six, payable on exercise. Before the stock is revealed,
the remaining stream is worth six and the right is worth zero. Exercising at date one instead
is worth `3/2`: the holder takes the stock and coupon only in the high stock state. Including the
sunk payment, omitting the exercise-date coupon or conditioning on the final stock too early
would each give the wrong exercise value.

## What the library supplies

* `Market.cumDividendPV_eq_pathPV`: the inclusive election cutoff.
* `Market.isGreatest_cashflowPurchaseAt`: admissible elections attain the conditional option value.
* `Market.valueOf_stoppingRule_cashflows_eq_integral_cumDividendPriceAt`: the mark of a realized
  rule that exercises in the high state and lapses otherwise.

## Source

An exact two-state example with the shared fair-coin pricing law.
-/

@[expose] public section

namespace MathFinLib.Examples.CashflowElections

open MeasureTheory Set MathFinLib.Contracts
open scoped NNReal

/-- A prior paid coupon, a current coupon and a delayed delivery of one share. -/
noncomputable def delivery : Contract Unit :=
  (Contract.pay 0 (.const 100)).both
    ((Contract.pay 1 (.const 1)).both (Contract.pay 2 (.obs () 2)))

private theorem remaining_delivery {t : ℝ≥0} (ht : 0 < t) (ht' : t ≤ 1) (w : Bool) :
    FairCoin.market.cumDividendPV t delivery w = 1 + FairCoin.stockValue w := by
  have ht₂ : t ≤ (2 : ℝ≥0) := ht'.trans (by norm_num)
  rw [FairCoin.market.cumDividendPV_eq_pathPV]
  simp [delivery, HasCashflows.pathPV_contract, Contract.pathPV_both, Contract.pathPV_pay,
    FairCoin.deflator_eq, Payoff.eval, scenarioAt, not_le.mpr ht, ht', ht₂,
    FairCoin.asset_of_one_le (show (1 : ℝ≥0) ≤ 2 by norm_num)]

private theorem mark_hidden (w : Bool) :
    FairCoin.market.cumDividendPriceAt FairCoin.law (1 / 2) delivery w = 6 := by
  have hF : FairCoin.market.𝓕 (1 / 2) = (⊥ : MeasurableSpace Bool) :=
    Market.dateFiltration_of_lt (by norm_num : (1 / 2 : ℝ≥0) < 1)
  rw [Market.cumDividendPriceAt, hF, condExp_bot, FairCoin.deflator_eq, div_one,
    FairCoin.integral_eq, remaining_delivery (by norm_num) (by norm_num),
    remaining_delivery (by norm_num) (by norm_num)]
  norm_num [FairCoin.stockValue]

private theorem mark_revealed (w : Bool) :
    FairCoin.market.cumDividendPriceAt FairCoin.law 1 delivery w = 1 + FairCoin.stockValue w := by
  have hm : StronglyMeasurable[FairCoin.market.𝓕 1] (FairCoin.market.cumDividendPV 1 delivery) := by
    have hF : FairCoin.market.𝓕 1 = (inferInstance : MeasurableSpace Bool) :=
      Market.dateFiltration_of_not_lt (show ¬ (1 : ℝ≥0) < 1 from lt_irrefl 1)
    rw [hF]
    exact Measurable.of_discrete.stronglyMeasurable
  rw [Market.cumDividendPriceAt,
    condExp_of_stronglyMeasurable (FairCoin.market.𝓕.le 1) hm Integrable.of_finite,
    FairCoin.deflator_eq, div_one, remaining_delivery (by norm_num) le_rfl]

/-- A date-half election is worth zero; letting the holder decide after revelation makes the
same right worth `3/2`. In both cases the earlier coupon is already paid. -/
theorem purchase_quotes :
    IsGreatest (FairCoin.market.cashflowChoiceValuesAt FairCoin.law (1 / 2)
      (buyCashflowsAt (1 / 2) 6 delivery) .zero) 0 ∧
    IsGreatest (FairCoin.market.cashflowChoiceValuesAt FairCoin.law 1
      (buyCashflowsAt 1 6 delivery) .zero) (3 / 2) := by
  constructor
  · have h := FairCoin.market.isGreatest_cashflowPurchaseAt (Q := FairCoin.law) (1 / 2) 6 delivery
      Integrable.of_finite Integrable.of_finite
    simpa only [FairCoin.deflator_eq, one_mul, mark_hidden, sub_self, max_self, integral_zero]
      using h
  · have h := FairCoin.market.isGreatest_cashflowPurchaseAt (Q := FairCoin.law) 1 6 delivery
      Integrable.of_finite Integrable.of_finite
    simp only [FairCoin.integral_eq, FairCoin.deflator_eq, one_mul, mark_revealed] at h
    norm_num [FairCoin.stockValue, max_def] at h
    exact h

/-- The late election is exercised at one in the high state and lapses at two otherwise. -/
def electionDate (w : Bool) : ℝ≥0 := if w then 1 else 2

/-- The election is announced only once the underlying stock value is public. -/
def notice : StoppingRule FairCoin.market.𝓕 2 where
  time := electionDate
  stopping := by
    intro t
    simp only [WithTop.coe_le_coe]
    by_cases h₂ : 2 ≤ t
    · have h₁ : (1 : ℝ≥0) ≤ t := (by norm_num : (1 : ℝ≥0) ≤ 2).trans h₂
      have hu : {w | electionDate w ≤ t} = (univ : Set Bool) := by
        ext w
        cases w <;> simp [electionDate, h₁, h₂]
      rw [hu]
      exact MeasurableSet.univ
    · by_cases h₁ : 1 ≤ t
      · have he : {w | electionDate w ≤ t} = ({true} : Set Bool) := by
          ext w
          cases w <;> simp [electionDate, h₁, h₂]
        have hF : FairCoin.market.𝓕 t = (inferInstance : MeasurableSpace Bool) :=
          Market.dateFiltration_of_not_lt h₁.not_gt
        rw [he, hF]
        exact measurableSet_singleton _
      · have he : {w | electionDate w ≤ t} = (∅ : Set Bool) := by
          ext w
          cases w <;> simp [electionDate, h₁, h₂]
        rw [he]
        exact @MeasurableSet.empty Bool (FairCoin.market.𝓕 t)
  le_horizon w := by cases w <;> norm_num [electionDate]

/-- The high-state election pays the strike and receives the stream. The other branch lapses. -/
noncomputable def chosenContract (w : Bool) : Contract Unit :=
  if w then buyCashflowsAt 1 6 delivery else .zero

/-- This explicit notice rule achieves the late quote with the actual elected cashflows, not
with a claim that observes the final payout before the election. -/
theorem elected_delivery_value :
    HasCashflows.valueOf FairCoin.law
      (fun u w ↦ if notice.time w ≤ u then FairCoin.market.deflator u w else 0)
      FairCoin.market.asset chosenContract = 3 / 2 := by
  have hinj : Function.Injective electionDate := by
    intro a b
    cases a <;> cases b <;> norm_num [electionDate]
  have he := FairCoin.market.valueOf_stoppingRule_cashflows_eq_integral_cumDividendPriceAt
    (Q := FairCoin.law) notice electionDate hinj chosenContract id (fun _ ↦ rfl)
    (fun _ ↦ Integrable.of_finite)
  have h₁ := congrFun (FairCoin.eq_of_ae
    (FairCoin.market.deflator_mul_cumDividendPriceAt_buyCashflowsAt (Q := FairCoin.law) 1 6 delivery
      Integrable.of_finite Integrable.of_finite)) true
  have h₂ : FairCoin.market.cumDividendPV 2 (.zero : Contract Unit) = 0 := by
    funext w
    rw [FairCoin.market.cumDividendPV_eq_pathPV]
    rfl
  have hz : FairCoin.market.deflator 2 false *
      FairCoin.market.cumDividendPriceAt FairCoin.law 2 (.zero : Contract Unit) false = 0 := by
    simp [congrFun (FairCoin.market.deflator_mul_cumDividendPriceAt (Q := FairCoin.law)
      (c := (.zero : Contract Unit)) 2) false, h₂]
  change HasCashflows.valueOf FairCoin.law
    (fun u w ↦ if notice.time w ≤ u then FairCoin.market.deflator u w else 0)
    FairCoin.market.asset (chosenContract ∘ id) = _
  rw [he, FairCoin.integral_eq]
  simp only [notice, electionDate, chosenContract, id_eq, ite_true, Bool.false_eq_true, ite_false]
  rw [h₁, hz]
  norm_num [FairCoin.deflator_eq, mark_revealed, FairCoin.stockValue]

end MathFinLib.Examples.CashflowElections
