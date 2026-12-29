/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# Routing orders between two unequal constant-product pools

The pools have reserves `(10,90)` and `(10,80)`, and effective input multipliers
`1` and `1/2`. The order of size two goes entirely through the first pool. An order
of size forty uses both pools and delivers one hundred output tokens.

## Main results

* `unique_best_settlement`: every nonnegative order has a unique optimal split.
* `two_tokens_use_first_pool` and `forty_tokens_use_both_pools` certify the unique best
  split by comparing the marked settlements of all budget-feasible allocations.

## Tags

AMM routing, slippage, settlement, decentralized finance
-/

@[expose] public section

namespace MathFinLib.Examples.ParallelPoolRouting

open MathFinLib.DeFi MathFinLib.Contracts Finset
open scoped NNReal

/-- Input reserves in the two pools. -/
def inputReserve : Fin 2 → ℝ := ![10, 10]

/-- Output reserves in the two pools. -/
def outputReserve : Fin 2 → ℝ := ![90, 80]

/-- Gross input multipliers in the two pools. -/
noncomputable def feeMultiplier : Fin 2 → ℝ := ![1, 1/2]

/-- Present value of the two deliveries when the output token and discount factor are both one. -/
noncomputable def settlement (a : Fin 2 → ℝ) : ℝ :=
  ∑ i, (swapDelivery () 1 (inputReserve i) (outputReserve i) (a i) (feeMultiplier i)).pathPV
    (fun _ ↦ 1) (fun _ _ ↦ 1)

private theorem reserves_positive :
    (∀ i, 0 < inputReserve i) ∧ (∀ i, 0 < outputReserve i) ∧ (∀ i, 0 < feeMultiplier i) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro i <;> fin_cases i <;>
    norm_num [inputReserve, outputReserve, feeMultiplier]

/-- For any nonnegative gross input the marked trades have a unique optimal split. -/
theorem unique_best_settlement {total : ℝ} (ht : 0 ≤ total) :
    ∃! a : Fin 2 → ℝ, (∀ i, 0 ≤ a i) ∧ (∑ i, a i) = total ∧
      ∀ b : Fin 2 → ℝ, (∀ i, 0 ≤ b i) → (∑ i, b i) = total → settlement b ≤ settlement a :=
  existsUnique_optimal_parallelDelivery () 1 (fun _ ↦ 1) (fun _ _ ↦ 1) one_pos one_pos
    reserves_positive.1 reserves_positive.2.1 reserves_positive.2.2 ht

private theorem routed (a b : Fin 2 → ℝ) (h : ∑ i, b i = ∑ i, a i)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) {rate : ℝ}
    (hr : ∀ i, swapMarginal (inputReserve i) (outputReserve i) (a i) (feeMultiplier i) ≤ rate ∧
      (0 < a i → swapMarginal (inputReserve i) (outputReserve i) (a i) (feeMultiplier i) = rate)) :
    settlement b ≤ settlement a ∧ (settlement b = settlement a ↔ b = a) :=
  parallel_delivery_optimal_of_marginal () 1 (fun _ ↦ 1) (fun _ _ ↦ 1)
    one_pos one_pos reserves_positive.1 reserves_positive.2.1 reserves_positive.2.2 ha hb h hr

/-- A size-two order gives fifteen tokens, uniquely, by leaving the second pool idle. -/
theorem two_tokens_use_first_pool (b : Fin 2 → ℝ) (hb : ∀ i, 0 ≤ b i) (h : ∑ i, b i = 2) :
    settlement b ≤ 15 ∧ (settlement b = 15 ↔ b = ![2, 0]) := by
  have hv : settlement ![2, 0] = 15 := by
    norm_num [settlement, Fin.sum_univ_two, swapDelivery, Contract.pathPV_scale,
      Contract.pathPV_pay, Payoff.eval, swapOutputWithFee, swapOutput, inputReserve,
      outputReserve, feeMultiplier]
  rw [← hv]
  refine routed ![2, 0] b (by norm_num [Fin.sum_univ_two] at h ⊢; exact h)
    (fun i ↦ by fin_cases i <;> norm_num) hb (rate := 25/4) ?_
  intro i
  fin_cases i <;> norm_num [swapMarginal, inputReserve, outputReserve, feeMultiplier]

/-- A size-forty order gives one hundred tokens, uniquely, by sending twenty to each pool. -/
theorem forty_tokens_use_both_pools (b : Fin 2 → ℝ) (hb : ∀ i, 0 ≤ b i) (h : ∑ i, b i = 40) :
    settlement b ≤ 100 ∧ (settlement b = 100 ↔ b = ![20, 20]) := by
  have hv : settlement ![20, 20] = 100 := by
    norm_num [settlement, Fin.sum_univ_two, swapDelivery, Contract.pathPV_scale,
      Contract.pathPV_pay, Payoff.eval, swapOutputWithFee, swapOutput, inputReserve,
      outputReserve, feeMultiplier]
  rw [← hv]
  refine routed ![20, 20] b (by norm_num [Fin.sum_univ_two] at h ⊢; exact h)
    (fun i ↦ by fin_cases i <;> norm_num) hb (rate := 1) ?_
  intro i
  fin_cases i <;> norm_num [swapMarginal, inputReserve, outputReserve, feeMultiplier]

/-- The inverse marginal formula recovers the two certified splits. -/
theorem inverse_marginal_splits :
    parallelAllocation inputReserve outputReserve feeMultiplier (2/5) = ![2, 0] ∧
      parallelAllocation inputReserve outputReserve feeMultiplier 1 = ![20, 20] := by
  have hs₁ : Real.sqrt (900 : ℝ) = 30 := by
    rw [show (900 : ℝ) = 30^2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hs₂ : Real.sqrt (400 : ℝ) = 20 := by
    rw [show (400 : ℝ) = 20^2 by norm_num, Real.sqrt_sq (by norm_num)]
  constructor <;> funext i <;> fin_cases i <;>
    norm_num [parallelAllocation, inputReserve, outputReserve, feeMultiplier, hs₁, hs₂]

end MathFinLib.Examples.ParallelPoolRouting
