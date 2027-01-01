/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib
public import MathFinLibExamples.Applications.FairCoin

/-!
# Notice choice in a cancellable two-settlement swap

The payer owes `3 − S₁` at date one and `4 + S₂` at date two. The stock is revealed at date one
and remains at either two or eight. Cancellation replaces payments from the notice date onward
by a fee of four. The date-three zero-fee lapse is after all ordinary payments. The low state
prefers notice at one (saving three versus two); the high state prefers notice at two (saving
eight versus three). The liability therefore costs `3/2` instead of the uncancelled seven.

## What the library supplies

* `Market.isLeast_cancellationCost`: a finite stopping rule attains the least actual liability.
* `Market.cashflowExerciseReward`: conditioned remaining payments net of the fee.
* `snellEnvelope_succ_of_mem`: conditioning and comparing the available exercise and continuation.

## Source

Exact two-state signed cashflows under the shared fair-coin pricing law.
-/

@[expose] public section

open MeasureTheory Set MathFinLib.Contracts
open scoped NNReal

namespace MathFinLib.Examples.CancellableSwap

/-- The two ordinary settlement dates. -/
def settle (j : ℕ) : ℝ≥0 := if j = 0 then 1 else 2

/-- Positive amounts are owed by the party with the cancellation right. -/
noncomputable def net (j : ℕ) : Payoff Unit :=
  if j = 0 then .sub (.const 3) (.obs () 1) else .add (.const 4) (.obs () 2)

/-- The signed, uncancelled liability. -/
noncomputable def swapLiability : Contract Unit := payFlows settle net 2

/-- Notices at one and two, with a lapse after the last settlement. -/
def schedule (k : Fin 3) : ℝ≥0 := (k.val : ℝ≥0) + 1

/-- The three dates form a strictly increasing notice grid. -/
theorem schedule_strict : StrictMono schedule := by
  intro i j hij
  simpa only [schedule, add_lt_add_iff_right, Nat.cast_lt] using (show i.val < j.val from hij)

/-- Cancelling costs four, but the final, post-settlement lapse is free. -/
def fee (k : Fin 3) : ℝ := if k.val < 2 then 4 else 0

/-- The market information sampled at the notice dates. -/
noncomputable def sampledInfo : Filtration ℕ (inferInstance : MeasurableSpace Bool) :=
  ContinuousMarket.sampledFiltration FairCoin.market.𝓕 (monotone_sampleTimes schedule_strict.monotone)

private theorem fullInfo (j : ℕ) : sampledInfo j = (inferInstance : MeasurableSpace Bool) := by
  change FairCoin.market.𝓕 (sampleTimes schedule j) = _
  exact Market.dateFiltration_of_not_lt (Ω := Bool) (τ := 1) (not_lt_of_ge (by
    change (1 : ℝ≥0) ≤ ((Fin.clamp j 2).val : ℝ≥0) + 1
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)))

/-- At a notice, the savings are the remaining liability less the notice fee. -/
noncomputable def saving := FairCoin.market.cashflowExerciseReward FairCoin.law schedule
  (fun k ↦ buyCashflowsAt (schedule k) (fee k) swapLiability)

private theorem saving_raw (j : ℕ) (w : Bool) :
    saving j w = FairCoin.market.cumDividendPV (sampleTimes schedule j) swapLiability w -
      fee (Fin.clamp j 2) := by
  let t := sampleTimes schedule j
  let k := fee (Fin.clamp j 2)
  let c := buyCashflowsAt t k swapLiability
  have hm : StronglyMeasurable[FairCoin.market.𝓕 t] (FairCoin.market.cumDividendPV t c) := by
    change StronglyMeasurable[sampledInfo j] _
    rw [fullInfo]
    exact Measurable.of_discrete.stronglyMeasurable
  change (fun w ↦ FairCoin.market.deflator t w *
    FairCoin.market.cumDividendPriceAt FairCoin.law t c w) w = _
  rw [FairCoin.market.deflator_mul_cumDividendPriceAt,
    condExp_of_stronglyMeasurable (FairCoin.market.𝓕.le t) hm Integrable.of_finite,
    FairCoin.market.cumDividendPV_buyCashflowsAt]
  simp [FairCoin.deflator_eq, k, t]

private theorem saving_zero (w : Bool) : saving 0 w = 3 := by
  rw [saving_raw, FairCoin.market.cumDividendPV_eq_pathPV]
  cases w <;> norm_num [swapLiability, pathPV_payFlows, settle, net, Finset.sum_range_succ,
    schedule, fee, sampleTimes, Fin.clamp,
    Contract.pathPV_both, Contract.pathPV_pay, Payoff.eval, scenarioAt, FairCoin.deflator_eq,
    FairCoin.asset_of_one_le, FairCoin.stockValue]

private theorem saving_one (w : Bool) : saving 1 w = FairCoin.stockValue w := by
  rw [saving_raw, FairCoin.market.cumDividendPV_eq_pathPV]
  cases w <;> norm_num [swapLiability, pathPV_payFlows, settle, net, Finset.sum_range_succ,
    schedule, fee, sampleTimes, Fin.clamp,
    Contract.pathPV_both, Contract.pathPV_pay, Payoff.eval, scenarioAt, FairCoin.deflator_eq,
    FairCoin.asset_of_one_le, FairCoin.stockValue]

private theorem saving_two (w : Bool) : saving 2 w = 0 := by
  rw [saving_raw, FairCoin.market.cumDividendPV_eq_pathPV]
  cases w <;> norm_num [swapLiability, pathPV_payFlows, settle, net, Finset.sum_range_succ,
    schedule, fee, sampleTimes, Fin.clamp,
    Contract.pathPV_both, Contract.pathPV_pay, Payoff.eval, scenarioAt, FairCoin.deflator_eq]

/-- The best conditional savings still available at each notice index. -/
noncomputable def envelope := snellEnvelope FairCoin.law sampledInfo univ saving 2

private theorem envelope_step {j : ℕ} (hj : j < 2) (w : Bool) :
    envelope j w = max (saving j w) (envelope (j + 1) w) := by
  unfold envelope
  rw [snellEnvelope_succ_of_mem hj (mem_univ j)]
  have hm : StronglyMeasurable[sampledInfo j] (snellEnvelope FairCoin.law sampledInfo univ saving 2
      (j + 1)) := by
    rw [fullInfo]
    exact Measurable.of_discrete.stronglyMeasurable
  rw [condExp_of_stronglyMeasurable (sampledInfo.le j) hm Integrable.of_finite]

private theorem envelope_one (w : Bool) : envelope 1 w = FairCoin.stockValue w := by
  rw [envelope_step (by norm_num), show envelope (1 + 1) w = saving 2 w from
    congrFun (snellEnvelope_after_horizon (by norm_num : (2 : ℕ) ≤ 1 + 1)) w,
    saving_one, saving_two]
  cases w <;> norm_num [FairCoin.stockValue]

/-- Low-state exercise at the first notice beats waiting, whereas high-state waiting beats the
first notice. Thus the optimal policy uses both exercise dates, not one fixed date. -/
theorem strict_notice_choices : envelope 1 false < saving 0 false ∧ saving 0 true < envelope 1 true := by
  rw [envelope_one, envelope_one, saving_zero, saving_zero]
  norm_num [FairCoin.stockValue]

/-- The actual paid liability has least expected value `3/2` over adapted notice rules. -/
theorem optimal_cancellation_cost :
    IsLeast (range (FairCoin.market.cancellationCostOf FairCoin.law schedule_strict.monotone
      fee swapLiability)) (3 / 2) := by
  have hs : (∫ w, envelope 0 w ∂FairCoin.law) = 11 / 2 := by
    rw [FairCoin.integral_eq, envelope_step (by norm_num) false, envelope_step (by norm_num) true]
    norm_num [saving_zero, envelope_one, FairCoin.stockValue, max_def]
  have hp : FairCoin.market.price FairCoin.law swapLiability = 7 := by
    rw [FairCoin.market.price_eq_integral_cashflowPV, FairCoin.integral_eq]
    norm_num [Market.cashflowPV, swapLiability, pathPV_payFlows, settle, net, Finset.sum_range_succ,
      Payoff.eval, scenarioAt, FairCoin.deflator_eq, FairCoin.asset_of_one_le, FairCoin.stockValue]
  have h := FairCoin.market.isLeast_cancellationCost FairCoin.law schedule_strict fee swapLiability
    Integrable.of_finite (fun _ ↦ Integrable.of_finite)
  change IsLeast _ (FairCoin.market.price FairCoin.law swapLiability -
    ∫ w, envelope 0 w ∂FairCoin.law) at h
  simpa only [hp, hs, show (7 : ℝ) - 11 / 2 = 3 / 2 by norm_num] using h

/-- The realized value is the same when each notice rule selects the written fixed-notice
swap term sheet. In particular the least price, not only the savings, is `3/2`. -/
theorem optimal_scheduled_swap_cost :
    IsLeast (range (fun η : StoppingRule sampledInfo 2 ↦
      HasCashflows.valueOf FairCoin.law FairCoin.market.deflator FairCoin.market.asset (fun ω ↦
        cancelScheduledSwap settle net 2 (sampleTimes schedule (η.time ω)) (fee (Fin.clamp (η.time ω) 2)))))
      (3 / 2) := by
  have he (η : StoppingRule sampledInfo 2) :
      FairCoin.market.cancellationCostOf FairCoin.law schedule_strict.monotone fee swapLiability η =
        HasCashflows.valueOf FairCoin.law FairCoin.market.deflator FairCoin.market.asset (fun ω ↦
          cancelScheduledSwap settle net 2 (sampleTimes schedule (η.time ω)) (fee (Fin.clamp (η.time ω) 2))) :=
    FairCoin.market.cancellationCostOf_eq_valueOf_cancelScheduledSwap
      FairCoin.law schedule_strict.monotone fee settle net 2 η
  obtain ⟨⟨η, hη⟩, hmin⟩ := optimal_cancellation_cost
  refine ⟨⟨η, (he η).symm.trans hη⟩, ?_⟩
  rintro _ ⟨θ, rfl⟩
  exact (hmin (mem_range_self θ)).trans_eq (he θ)

end MathFinLib.Examples.CancellableSwap
