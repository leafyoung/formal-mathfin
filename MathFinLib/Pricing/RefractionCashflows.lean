/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Contracts.Instruments.FixedIncome
public import MathFinLib.Pricing.DynamicValue
public import MathFinLib.Pricing.ContinuousMarket
public import MathFinLib.Probability.Discrete.RefractionStopping

/-!
# Dated swing cashflows with refraction

A holder may elect up to a fixed number of settlements from a dated schedule, with a minimum
number of grid steps between them. The elected payments settle on their own dates. The value
of this adapted election uses the same finite dated cashflows and deflator as other contracts.

## Main definitions

* `Contracts.swingCashflows`: the settlements of one elected exercise calendar.
* `Market.swingReward`: the per-date discounted exercise reward in the given market.

## Main results

* `Market.isGreatest_swingCashflows`: the expected refraction Bellman value is the attained
  greatest value of the realized contracts under the selected law.

## References

* [R. Carmona and N. Touzi, *Optimal multiple stopping and valuation of
  swing options*][CarmonaTouzi2008].

## Tags

swing option, refraction, scheduled settlement, exercise rights, MSC 91G20, MSC 60G40
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal BigOperators

namespace MathFinLib.Contracts

/-- Put the elected payments on the schedule, with zero amount at all omitted dates. A calendar
is validated separately on the market filtration by `RefractionFeasible`. -/
noncomputable def swingCashflows {ι : Type*} (date : ℕ → ℝ≥0) (a : ℕ → Payoff ι)
    (N : ℕ) (calendar : Finset ℕ) : Contract ι :=
  payFlows date (fun j ↦ if j ∈ calendar then a j else .const 0) (N + 1)

end MathFinLib.Contracts

namespace MathFinLib.Market

open MathFinLib.Contracts

variable {Ω ι : Type*} {m : MeasurableSpace Ω} (M : Market ι Ω) (Q : Measure Ω)

/-- Exercise pays the specified payoff at its own date and receives that date's discount;
there is no exercise past the last date. -/
noncomputable def swingReward (date : ℕ → ℝ≥0) (a : ℕ → Payoff ι) (N : ℕ) (j : ℕ)
    (ω : Ω) : ℝ :=
  if j ≤ N then M.deflator (date j) ω * (a j).eval (scenarioAt M.asset ω) else 0

/-- A feasible calendar's realized contract has the expected sum of the discounted
exercise amounts. This is a cashflow interpretation, independent of optimality. -/
theorem valueOf_swingCashflows {date : ℕ → ℝ≥0} (hdate : Monotone date)
    (a : ℕ → Payoff ι) {N δ r k : ℕ} {D : Ω → Finset ℕ}
    (hD : RefractionFeasible (ContinuousMarket.sampledFiltration M.𝓕 hdate) N δ r k D) :
    HasCashflows.valueOf Q M.deflator M.asset (fun ω ↦ swingCashflows date a N (D ω)) =
      ∫ ω, refractionPayoff (M.swingReward date a N) D ω ∂Q := by
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  change HasCashflows.pathPV (fun t ↦ M.deflator t ω) (scenarioAt M.asset ω)
    (swingCashflows date a N (D ω)) = _
  rw [HasCashflows.pathPV_contract, swingCashflows, pathPV_payFlows]
  unfold refractionPayoff
  rw [← Finset.sum_subset (s₁ := D ω) (fun j hj ↦
    Finset.mem_range.2 (Nat.lt_succ_of_le (hD.within ω hj).2))]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [ite_eq_left hj, swingReward, ite_eq_left (hD.within ω hj).2]
  · intro j _ hj
    simp only [ite_eq_right hj, Payoff.eval, mul_zero]

/-- The greatest value is attained among adapted exercise calendars starting at `k`, with at
most `r` exercises and at least `δ` grid steps between them. Each payoff is known at settlement
and is integrable after discounting. In a pricing model, choose the market's pricing law for `Q`;
this theorem does not assert a pricing law or permit choosing calendars using future information. -/
theorem isGreatest_swingCashflows [IsProbabilityMeasure Q] {date : ℕ → ℝ≥0} (hdate : Monotone date)
    (a : ℕ → Payoff ι) {N δ : ℕ} (hδ : 0 < δ) (r k : ℕ)
    (hobs : ∀ j ≤ N, ∀ p ∈ (a j).obsList, p.2 ≤ date j)
    (hint : ∀ j ≤ N, Integrable
      (fun ω ↦ M.deflator (date j) ω * (a j).eval (scenarioAt M.asset ω)) Q) :
    IsGreatest {x : ℝ | ∃ D,
      RefractionFeasible (ContinuousMarket.sampledFiltration M.𝓕 hdate) N δ r k D ∧
      HasCashflows.valueOf Q M.deflator M.asset (fun ω ↦ swingCashflows date a N (D ω)) = x}
      (∫ ω, refractionValue Q (ContinuousMarket.sampledFiltration M.𝓕 hdate)
        (M.swingReward date a N) N δ r k ω ∂Q) := by
  let 𝓖 := ContinuousMarket.sampledFiltration M.𝓕 hdate
  let Z := M.swingReward date a N
  have he (j : ℕ) : Z j = if j ≤ N then
      fun ω ↦ M.deflator (date j) ω * (a j).eval (scenarioAt M.asset ω) else 0 := by
    by_cases hj : j ≤ N <;> funext ω <;> simp [Z, swingReward, hj]
  have hZ : Adapted 𝓖 Z := fun j ↦ by
    rw [he]
    split_ifs with hj
    · exact (M.stronglyMeasurable_deflator (date j)).measurable.mul
        ((a j).measurable_eval_of_obsList_le M.asset (fun i t ↦ (M.asset_adapted i t).measurable)
          (hobs j hj))
    · exact measurable_const
  have hi (j : ℕ) : Integrable (Z j) Q := by
    rw [he]
    split_ifs with hj
    · exact hint j hj
    · exact integrable_zero _ _ _
  have hv := refractionValue_isGreatest (N := N) hδ hZ hi r k
  convert hv using 1
  ext x
  change (∃ D, RefractionFeasible 𝓖 N δ r k D ∧ _) ↔
    ∃ D, RefractionFeasible 𝓖 N δ r k D ∧ _
  exact exists_congr fun D ↦ and_congr_right fun hD ↦ by rw [M.valueOf_swingCashflows Q hdate a hD]

end MathFinLib.Market
