/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib
public import MathFinLibExamples.Applications.FairCoin

/-!
# A cancellable swap with a payment between notice and effectiveness

The fair-coin stock is revealed at date one. The swap pays `3` at date `1/2`, `S₁ − 5` at
one and `2` at two. Giving notice at zero keeps the payment at `1/2` and replaces the last
two payments with a fee of `1` at date one. The date-three branch lapses for free.

## Main definitions

* `notice`, `effective`, `fee`: the two decisions and their settlement terms.
* `settle`, `net`: the three ordinary cashflows.

## Main results

* `payment_during_notice_lag`: the payment of `3` survives, followed by the fee of `1`.
  A notice-date cutoff erases the payment of `3`.
* `first_branch_cost` and `notice_cutoff_cost`: the first term sheet costs `4`, not `1`.
* `optimal_lagged_swap_cost`: the least discounted expected cost on the notice grid is `4`.
* `effective_day_hindsight_cost`: moving the first decision to date one lowers the least cost
  to `3`, by allowing the party to decide after the stock is revealed.
* `hindsight_cost_unattainable`: no adapted notice rule attains that lower cost.

## References

* [D. Brigo and F. Mercurio, *Interest Rate Models --- Theory and Practice*][BrigoMercurio2006],
  section 3.3. The two-state cashflows here are illustrative.

## Tags

cancellable swap, notice lag, signed cashflows, worked example, MSC 91G20
-/

@[expose] public section

open MeasureTheory Set MathFinLib.Contracts
open scoped NNReal

namespace MathFinLib.Examples.LaggedCancellableSwap

/-- The decision is made at zero or at the date-three lapse. -/
def notice (k : Fin 2) : ℝ≥0 := if k = 0 then 0 else 3

/-- The first notice takes effect at one, and the lapse takes effect at three. -/
def effective (k : Fin 2) : ℝ≥0 := if k = 0 then 1 else 3

/-- A fee of one is paid on effectiveness, except for the free lapse. -/
def fee (k : Fin 2) : ℝ := if k = 0 then 1 else 0

/-- The three ordinary settlements occur at one half, one and two. -/
noncomputable def settle (j : ℕ) : ℝ≥0 := if j = 0 then 1 / 2 else if j = 1 then 1 else 2

/-- Positive amounts are owed by the party with the cancellation right. -/
noncomputable def net (j : ℕ) : Payoff Unit :=
  if j = 0 then .const 3 else if j = 1 then .sub (.obs () 1) (.const 5) else .const 2

/-- Both decision opportunities are strictly ordered on the notice grid. -/
theorem notice_strict : StrictMono notice := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> norm_num [Fin.lt_def, notice] at *

/-- The effective dates form a grid too, used below only to compare with a later decision. -/
theorem effective_strict : StrictMono effective := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> norm_num [Fin.lt_def, effective] at *

/-- Each notice is given no later than the date it takes effect. -/
theorem notice_le_effective (k : Fin 2) : notice k ≤ effective k := by
  fin_cases k <;> norm_num [notice, effective]

/-- The actual branch preserves the interim payment, unlike a notice-date cutoff,
and pays the fee instead of the ordinary settlement on the effective date. -/
theorem payment_during_notice_lag (w : Bool) :
    notice 0 < settle 0 ∧ settle 0 < effective 0 ∧
      FairCoin.market.paymentAt (settle 0) (cancelScheduledSwap settle net 3 (effective 0) (fee 0))
        w = 3 ∧
      FairCoin.market.paymentAt (settle 0) (cancelScheduledSwap settle net 3 (notice 0) (fee 0))
        w = 0 ∧
      FairCoin.market.paymentAt (effective 0)
        (cancelScheduledSwap settle net 3 (effective 0) (fee 0)) w = 1 := by
  norm_num [notice, effective, fee, settle, net, Market.paymentAt,
    HasCashflows.pathPV_contract, cancelScheduledSwap, Contract.pathPV_both, Contract.pathPV_pay,
    pathPV_payFlows, Finset.sum_range_succ, Payoff.eval]

private theorem straight_cost : FairCoin.market.price FairCoin.law (payFlows settle net 3) = 5 := by
  rw [FairCoin.market.price_eq_integral_cashflowPV, FairCoin.integral_eq]
  norm_num [Market.cashflowPV, HasCashflows.pathPV_contract, pathPV_payFlows, settle, net,
    Finset.sum_range_succ, Payoff.eval, scenarioAt, FairCoin.deflator_eq, FairCoin.asset_of_one_le,
    FairCoin.stockValue]

/-- Giving notice immediately pays the interim settlement and the effective-date fee. -/
theorem first_branch_cost :
    FairCoin.market.laggedCancellationCostOf FairCoin.law notice_strict.monotone
      effective fee settle net 3 (StoppingRule.zero _ 1) = 4 := by
  change FairCoin.market.price FairCoin.law
    (cancelScheduledSwap settle net 3 (effective 0) (fee 0)) = 4
  rw [FairCoin.market.price_eq_integral_cashflowPV, FairCoin.integral_eq]
  norm_num [Market.cashflowPV, HasCashflows.pathPV_contract, cancelScheduledSwap,
    Contract.pathPV_both, Contract.pathPV_pay, pathPV_payFlows, Finset.sum_range_succ, settle, net,
    effective, fee, Payoff.eval, FairCoin.deflator_eq]

/-- Cutting off ordinary settlements at notice instead would give only the fee, costing `1`. -/
theorem notice_cutoff_cost :
    FairCoin.market.price FairCoin.law (cancelScheduledSwap settle net 3 (notice 0) (fee 0)) =
      1 := by
  rw [FairCoin.market.price_eq_integral_cashflowPV, FairCoin.integral_eq]
  norm_num [Market.cashflowPV, HasCashflows.pathPV_contract, cancelScheduledSwap,
    Contract.pathPV_both, Contract.pathPV_pay, pathPV_payFlows, Finset.sum_range_succ, settle, net,
    notice, fee, Payoff.eval, FairCoin.deflator_eq]

private noncomputable def saving (date : Fin 2 → ℝ≥0) :=
  FairCoin.market.cashflowExerciseReward FairCoin.law date
    (fun k ↦ laggedCancellationSavings settle net 3 (effective k) (fee k))

private theorem first_savings_pv {t : ℝ≥0} (ht : t ≤ 1) (w : Bool) :
    FairCoin.market.cumDividendPV t (laggedCancellationSavings settle net 3 1 1) w =
      FairCoin.stockValue w - 4 := by
  rw [FairCoin.market.cumDividendPV_eq_pathPV]
  have ht' : t ≤ 2 := ht.trans (by norm_num)
  have hhalf : ¬ (1 : ℝ≥0) ≤ 1 / 2 := by norm_num
  norm_num [HasCashflows.pathPV_contract, laggedCancellationSavings, buyCashflowsAt,
    Contract.pathPV_both, Contract.pathPV_pay, pathPV_payFlows, Finset.sum_range_succ, settle, net,
    Payoff.eval, scenarioAt, FairCoin.deflator_eq, FairCoin.asset_of_one_le, ht, ht', hhalf]
  ring

private theorem saving_notice (w : Bool) : saving notice 0 w = 1 := by
  change (fun b ↦ FairCoin.market.deflator 0 b * FairCoin.market.cumDividendPriceAt FairCoin.law
    0 (laggedCancellationSavings settle net 3 1 1) b) w = _
  have hinfo : FairCoin.market.𝓕 0 = ⊥ :=
    Market.dateFiltration_of_lt (Ω := Bool) (τ := 1) (by norm_num)
  rw [FairCoin.market.deflator_mul_cumDividendPriceAt, hinfo,
    funext (first_savings_pv (t := 0) (by norm_num)), condExp_bot, FairCoin.integral_eq]
  norm_num [FairCoin.stockValue]

private theorem saving_effective (w : Bool) : saving effective 0 w = FairCoin.stockValue w - 4 := by
  change (fun b ↦ FairCoin.market.deflator 1 b * FairCoin.market.cumDividendPriceAt FairCoin.law
    1 (laggedCancellationSavings settle net 3 1 1) b) w = _
  have hinfo : FairCoin.market.𝓕 1 = (inferInstance : MeasurableSpace Bool) :=
    Market.dateFiltration_of_not_lt (Ω := Bool) (τ := 1) (lt_irrefl _)
  rw [FairCoin.market.deflator_mul_cumDividendPriceAt, hinfo,
    condExp_of_stronglyMeasurable le_rfl Measurable.of_discrete.stronglyMeasurable
      Integrable.of_finite, first_savings_pv le_rfl]

private theorem saving_last (date : Fin 2 → ℝ≥0) : saving date 1 = 0 := by
  change (fun b ↦ FairCoin.market.deflator (date 1) b * FairCoin.market.cumDividendPriceAt
    FairCoin.law (date 1) (laggedCancellationSavings settle net 3 3 0) b) = _
  rw [FairCoin.market.deflator_mul_cumDividendPriceAt]
  have hp : FairCoin.market.cumDividendPV (date 1) (laggedCancellationSavings settle net 3 3 0) =
      0 := by
    funext w
    rw [FairCoin.market.cumDividendPV_eq_pathPV]
    have hhalf : ¬ (3 : ℝ≥0) ≤ 1 / 2 := by norm_num
    norm_num [HasCashflows.pathPV_contract, laggedCancellationSavings, buyCashflowsAt,
      Contract.pathPV_both, Contract.pathPV_pay, pathPV_payFlows, Finset.sum_range_succ, settle,
      Payoff.eval, hhalf]
  rw [hp, condExp_zero]

private theorem snell_initial {date : Fin 2 → ℝ≥0} (hdate : StrictMono date) (w : Bool) :
    snellEnvelope FairCoin.law
      (ContinuousMarket.sampledFiltration FairCoin.market.𝓕 (monotone_sampleTimes hdate.monotone))
      univ (saving date) 1 0 w = max (saving date 0 w) 0 := by
  rw [snellEnvelope_succ_of_mem Nat.zero_lt_one (mem_univ 0), Nat.zero_add,
    snellEnvelope_after_horizon le_rfl, saving_last, condExp_zero]
  rfl

private theorem optimal_cost {date : Fin 2 → ℝ≥0} (hdate : StrictMono date)
    (hle : ∀ k, date k ≤ effective k) :
    IsLeast (range (FairCoin.market.laggedCancellationCostOf FairCoin.law hdate.monotone
      effective fee settle net 3))
      (5 - (max (saving date 0 true) 0 / 2 + max (saving date 0 false) 0 / 2)) := by
  have h := FairCoin.market.isLeast_laggedCancellationCost FairCoin.law hdate effective
    hle fee settle net 3 Integrable.of_finite (fun _ ↦ Integrable.of_finite)
  change IsLeast _ (FairCoin.market.price FairCoin.law (payFlows settle net 3) -
    ∫ w, snellEnvelope FairCoin.law
      (ContinuousMarket.sampledFiltration FairCoin.market.𝓕
        (monotone_sampleTimes hdate.monotone)) univ (saving date) 1 0 w ∂FairCoin.law) at h
  rwa [straight_cost, FairCoin.integral_eq, snell_initial hdate, snell_initial hdate] at h

/-- The cheapest adapted notice policy costs `4`, against the straight swap value of `5`. -/
theorem optimal_lagged_swap_cost :
    IsLeast (range (FairCoin.market.laggedCancellationCostOf FairCoin.law notice_strict.monotone
      effective fee settle net 3)) 4 := by
  have h := optimal_cost notice_strict notice_le_effective
  norm_num [saving_notice] at h
  exact h

/-- Delaying the first decision to the effective date permits state-dependent exercise
and lowers the least cost to `3`. -/
theorem effective_day_hindsight_cost :
    IsLeast (range (FairCoin.market.laggedCancellationCostOf FairCoin.law effective_strict.monotone
      effective fee settle net 3)) 3 := by
  have h := optimal_cost effective_strict (fun _ ↦ le_rfl)
  norm_num [saving_effective, FairCoin.stockValue] at h
  exact h

/-- The effective-day hindsight cost is strictly below the cost of every adapted notice rule. -/
theorem hindsight_cost_unattainable {cost : ℝ}
    (hc : cost ∈ range (FairCoin.market.laggedCancellationCostOf FairCoin.law notice_strict.monotone
      effective fee settle net 3)) : 3 < cost :=
  lt_of_lt_of_le (by norm_num) (optimal_lagged_swap_cost.2 hc)

end MathFinLib.Examples.LaggedCancellableSwap
