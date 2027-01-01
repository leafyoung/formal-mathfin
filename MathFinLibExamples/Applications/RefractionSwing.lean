/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib
public import MathFinLibExamples.Applications.FairCoin

/-!
# A swing claim where refraction changes the price

Two exercise rights are available. Exercise on date one pays four; exercise on date two pays
one share's value. The date-one stock quote is either two or eight and remains unchanged on
date two. With refraction one both rights can be used; with refraction two only one can be used,
so the holder should take four in the low state and wait in the high state. The attainable
market prices peak at nine and six, respectively.

## Main definitions

* `schedulePrices`: prices of the canonical dated cashflows selected by feasible calendars.

## Main results

* `refraction_changes_price`: the optimal prices with and without skipping a date after exercise.

## Tags

swing option, refraction, finite exercise grid, MSC 60G40, MSC 91G20
-/

@[expose] public section

namespace MathFinLib.Examples.RefractionSwing

open MeasureTheory ProbabilityTheory MathFinLib.Contracts Set
open scoped NNReal BigOperators

/-- Grid index zero is physical date one, when the stock value is revealed. -/
def date (j : ℕ) : ℝ≥0 := (j : ℝ≥0) + 1

/-- Exercise dates are in chronological order. -/
theorem monotone_date : Monotone date := by
  intro i j h
  change (i : ℝ≥0) + 1 ≤ (j : ℝ≥0) + 1
  exact add_le_add_left (by exact_mod_cast h) 1

/-- The market information at the exercise dates. -/
noncomputable def info : Filtration ℕ (inferInstance : MeasurableSpace Bool) :=
  ContinuousMarket.sampledFiltration FairCoin.market.𝓕 monotone_date

private theorem fullInfo (j : ℕ) : info j = (inferInstance : MeasurableSpace Bool) := by
  change FairCoin.market.𝓕 (date j) = _
  exact Market.dateFiltration_of_not_lt (Ω := Bool) (τ := 1) (not_lt_of_ge (by
    change (1 : ℝ≥0) ≤ (j : ℝ≥0) + 1
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)))

/-- Exercise at the first date pays four; exercise at the second pays one share's value. -/
noncomputable def amount (j : ℕ) : Payoff Unit :=
  if j = 0 then .const 4 else .obs () (date j)

/-- The discounted reward through the market's canonical schedule. -/
noncomputable def reward : ℕ → Bool → ℝ := FairCoin.market.swingReward date amount 1

private theorem reward_zero (w : Bool) : reward 0 w = 4 := by
  simp [reward, Market.swingReward, amount, FairCoin.deflator_eq, Payoff.eval]

private theorem reward_one (w : Bool) : reward 1 w = FairCoin.stockValue w := by
  simp [reward, Market.swingReward, amount, FairCoin.deflator_eq, Payoff.eval, scenarioAt,
    FairCoin.asset_of_one_le (by norm_num [date] : 1 ≤ date 1)]

private noncomputable def v (δ r k : ℕ) := refractionValue FairCoin.law info reward 1 δ r k

private theorem condExp_full (k : ℕ) (f : Bool → ℝ) : FairCoin.law[f | info k] = f := by
  refine condExp_of_stronglyMeasurable (info.le k) ?_ Integrable.of_finite
  rw [fullInfo]
  exact Measurable.of_discrete.stronglyMeasurable

private theorem v_step (δ r : ℕ) {k : ℕ} (hk : k ≤ 1) (w : Bool) :
    v δ (r + 1) k w = max (reward k w + v δ r (k + δ) w) (v δ (r + 1) (k + 1) w) := by
  simpa only [v, condExp_full] using
    congrFun (refractionValue_succ (P := FairCoin.law) (𝓕 := info) (Z := reward) (δ := δ) r hk) w

private theorem v_after (δ r : ℕ) {k : ℕ} (hk : 1 < k) (w : Bool) : v δ r k w = 0 :=
  congrFun (refractionValue_after (P := FairCoin.law) (𝓕 := info) (Z := reward) (δ := δ) r hk) w

private theorem v_one {δ : ℕ} (hδ : 0 < δ) (r : ℕ) (w : Bool) :
    v δ (r + 1) 1 w = FairCoin.stockValue w := by
  rw [v_step δ r (le_refl 1), v_after δ r (by omega), v_after δ (r + 1) (by omega)]
  cases w <;> norm_num [reward_one, FairCoin.stockValue]

private theorem v_mean_one : (∫ w, v 1 2 0 w ∂FairCoin.law) = 9 := by
  have hz : 0 ≤ (1 : ℕ) := Nat.zero_le 1
  rw [FairCoin.integral_eq, v_step 1 1 hz true, v_step 1 1 hz false]
  norm_num [v_one (δ := 1) (by omega), reward_zero, FairCoin.stockValue]

private theorem v_mean_two : (∫ w, v 2 2 0 w ∂FairCoin.law) = 6 := by
  have hz : 0 ≤ (1 : ℕ) := Nat.zero_le 1
  rw [FairCoin.integral_eq, v_step 2 1 hz true, v_step 2 1 hz false]
  norm_num [v_one (δ := 2) (by omega), v_after 2 1 (by omega : 1 < 2), reward_zero,
    FairCoin.stockValue]

/-- The market prices delivered by all feasible schedules with the indicated refraction. -/
noncomputable def schedulePrices (δ : ℕ) : Set ℝ :=
  {x | ∃ D, RefractionFeasible info 1 δ 2 0 D ∧
    HasCashflows.valueOf FairCoin.law FairCoin.market.deflator FairCoin.market.asset
      (fun w ↦ swingCashflows date amount 1 (D w)) = x}

private theorem schedulePrices_isGreatest {δ : ℕ} (hδ : 0 < δ) :
    IsGreatest (schedulePrices δ) (∫ w, v δ 2 0 w ∂FairCoin.law) := by
  refine FairCoin.market.isGreatest_swingCashflows FairCoin.law monotone_date amount hδ 2 0
    (fun j _ p hp ↦ ?_) (fun _ _ ↦ Integrable.of_finite)
  by_cases hj : j = 0
  · simp [amount, hj, Payoff.obsList] at hp
  · simp [amount, hj, Payoff.obsList] at hp
    subst p
    exact le_rfl

/-- On the two-date grid, allowing consecutive exercises gives an attained price of nine;
requiring one intervening date reduces the attained price to six. -/
theorem refraction_changes_price :
    IsGreatest (schedulePrices 1) 9 ∧ IsGreatest (schedulePrices 2) 6 :=
  ⟨v_mean_one ▸ schedulePrices_isGreatest (by omega),
    v_mean_two ▸ schedulePrices_isGreatest (by omega)⟩

end MathFinLib.Examples.RefractionSwing
