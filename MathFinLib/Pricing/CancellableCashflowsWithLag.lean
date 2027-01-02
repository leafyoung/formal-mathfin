/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.CancellableCashflows

/-!
# Cancellable swaps with a notice lag

A stopping rule chooses a notice date. Its effective date can be later: settlements strictly
before effectiveness are kept, including any made during the lag, and the cancellation fee
replaces the current and later settlements. The savings are valued conditional on notice, not
on effectiveness. A final effective date after all settlements with a zero fee permits lapse.

## Main definitions

* `Contracts.laggedCancellationSavings`: signed forgone settlements less the effective-date fee.
* `Market.laggedCancellationCostOf`: the value of the term sheets selected by a notice rule.

## Main results

* `Contracts.pathPV_cancelScheduledSwap_add_laggedSavings`: actual payments and savings add up
  to the original liability in every scenario.
* `Market.laggedCancellationCostOf_add_exerciseValue`: the corresponding expectation identity.
* `Market.isLeast_laggedCancellationCost`: the least value of actual payments is attained and
  equals the original value less the Snell value on the notice filtration.

## References

* [D. Brigo and F. Mercurio, *Interest Rate Models --- Theory and Practice*][BrigoMercurio2006],
  section 3.3.

## Tags

Bermudan exercise, cancellable swap, notice lag, Snell envelope, MSC 91G20
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal

namespace MathFinLib.Contracts

/-- The signed settlements forgone on or after `effective`, less the fee payable then.
The explicit cutoff allows this branch to be elected at an earlier notice. -/
noncomputable def laggedCancellationSavings {ι : Type*} (settle : ℕ → ℝ≥0) (net : ℕ → Payoff ι)
    (n : ℕ) (effective : ℝ≥0) (fee : ℝ) : Contract ι :=
  buyCashflowsAt effective fee
    (payFlows settle (fun j ↦ if effective ≤ settle j then net j else .const 0) n)

/-- Discounting the savings branch from notice onward and adding the actual effective-date
term sheet recovers all original settlements in every scenario. -/
theorem pathPV_cancelScheduledSwap_add_laggedSavings {ι : Type*}
    (settle : ℕ → ℝ≥0) (net : ℕ → Payoff ι) (n : ℕ) {notice effective : ℝ≥0}
    (hle : notice ≤ effective) (fee : ℝ) (D : ℝ≥0 → ℝ) (s : Scenario ι) :
    (cancelScheduledSwap settle net n effective fee).pathPV D s +
      (laggedCancellationSavings settle net n effective fee).pathPV
        (fun u ↦ if notice ≤ u then D u else 0) s = (payFlows settle net n).pathPV D s := by
  have hsave : (laggedCancellationSavings settle net n effective fee).pathPV
      (fun u ↦ if notice ≤ u then D u else 0) s =
      (buyCashflowsAt effective fee (payFlows settle net n)).pathPV
        (fun u ↦ if effective ≤ u then D u else 0) s := by
    simp only [laggedCancellationSavings, buyCashflowsAt, Contract.pathPV_both,
      Contract.pathPV_pay, Payoff.eval, hle, le_refl, ite_true, pathPV_payFlows, add_left_inj]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : effective ≤ settle j
    · simp [hj, hle.trans hj]
    · simp [hj, Payoff.eval]
  rw [pathPV_cancelScheduledSwap, hsave]
  exact (CashflowCancellation.mk (payFlows settle net n) effective fee).pathPV_add_savings D s

end MathFinLib.Contracts

namespace MathFinLib.Market

open Contracts

variable {ι Ω : Type*} {m : MeasurableSpace Ω} (M : Market ι Ω) (Q : Measure Ω)
  {N : ℕ} {notice : Fin (N + 1) → ℝ≥0}

/-- The discounted expected cost of the actual term sheet picked by the notice rule.
The original payments strictly before effectiveness and the fee at effectiveness are paid. -/
noncomputable def laggedCancellationCostOf (hnotice : Monotone notice)
    (effective : Fin (N + 1) → ℝ≥0) (fee : Fin (N + 1) → ℝ)
    (settle : ℕ → ℝ≥0) (net : ℕ → Payoff ι) (n : ℕ)
    (η : StoppingRule (ContinuousMarket.sampledFiltration M.𝓕 (monotone_sampleTimes hnotice)) N) :
    ℝ :=
  HasCashflows.valueOf Q M.deflator M.asset (fun ω ↦
    let k := Fin.clamp (η.time ω) N
    cancelScheduledSwap settle net n (effective k) (fee k))

/-- For every admissible notice rule the actual liability plus the elected savings has the
value of the straight swap. The savings branch is elected using the notice filtration. -/
theorem laggedCancellationCostOf_add_exerciseValue (hnotice : Monotone notice)
    (effective : Fin (N + 1) → ℝ≥0) (hle : ∀ k, notice k ≤ effective k)
    (fee : Fin (N + 1) → ℝ) (settle : ℕ → ℝ≥0) (net : ℕ → Payoff ι) (n : ℕ)
    (hc : Integrable (M.cashflowPV (payFlows settle net n)) Q)
    (hi : ∀ k, Integrable
      (M.cumDividendPV (notice k) (laggedCancellationSavings settle net n (effective k) (fee k)))
        Q)
    (η : StoppingRule (ContinuousMarket.sampledFiltration M.𝓕 (monotone_sampleTimes hnotice)) N) :
    M.laggedCancellationCostOf Q hnotice effective fee settle net n η +
      M.cashflowExerciseValueOf Q hnotice
        (fun k ↦ laggedCancellationSavings settle net n (effective k) (fee k)) η =
      M.price Q (payFlows settle net n) := by
  let U (j : ℕ) := M.cumDividendPV (sampleTimes notice j)
    (laggedCancellationSavings settle net n (effective (Fin.clamp j N)) (fee (Fin.clamp j N)))
  have hU : Integrable (fun ω ↦ U (η.time ω) ω) Q := by
    rw [← stoppedValue_natCast U η.time]
    exact integrable_stoppedValue ℕ η.stopping (fun j ↦ hi (Fin.clamp j N)) (N := N)
      (fun ω ↦ WithTop.coe_le_coe.mpr (η.le_horizon ω))
  have hsave : M.cashflowExerciseValueOf Q hnotice
      (fun k ↦ laggedCancellationSavings settle net n (effective k) (fee k)) η =
      ∫ ω, U (η.time ω) ω ∂Q := by
    apply integral_congr_ae
    exact .of_forall fun ω ↦ (M.cumDividendPV_eq_pathPV _ _ ω).symm
  have hcost : M.laggedCancellationCostOf Q hnotice effective fee settle net n η =
      ∫ ω, M.cashflowPV (payFlows settle net n) ω - U (η.time ω) ω ∂Q := by
    apply integral_congr_ae
    refine .of_forall fun ω ↦ ?_
    let k := Fin.clamp (η.time ω) N
    change (cancelScheduledSwap settle net n (effective k) (fee k)).pathPV
      (fun t ↦ M.deflator t ω) (scenarioAt M.asset ω) =
      M.cashflowPV (payFlows settle net n) ω -
        M.cumDividendPV (notice k) (laggedCancellationSavings settle net n (effective k) (fee k)) ω
    rw [M.cumDividendPV_eq_pathPV]
    exact eq_sub_of_add_eq (pathPV_cancelScheduledSwap_add_laggedSavings settle net n (hle k)
      (fee k) (fun t ↦ M.deflator t ω) (scenarioAt M.asset ω))
  rw [hcost, hsave, M.price_eq_integral_cashflowPV, integral_sub hc hU, sub_add_cancel]

/-- The cheapest adapted notice rule attains the straight swap value less the Snell value
of cancellation savings, with the branch at index `k` marked conditional on `notice k`. -/
theorem isLeast_laggedCancellationCost [IsProbabilityMeasure Q] (hnotice : StrictMono notice)
    (effective : Fin (N + 1) → ℝ≥0) (hle : ∀ k, notice k ≤ effective k)
    (fee : Fin (N + 1) → ℝ) (settle : ℕ → ℝ≥0) (net : ℕ → Payoff ι) (n : ℕ)
    (hc : Integrable (M.cashflowPV (payFlows settle net n)) Q)
    (hi : ∀ k, Integrable
      (M.cumDividendPV (notice k) (laggedCancellationSavings settle net n (effective k) (fee k)))
        Q) :
    IsLeast (range (M.laggedCancellationCostOf Q hnotice.monotone effective fee settle net n))
      (M.price Q (payFlows settle net n) - ∫ ω, snellEnvelope Q
        (ContinuousMarket.sampledFiltration M.𝓕 (monotone_sampleTimes hnotice.monotone)) univ
        (M.cashflowExerciseReward Q notice
          (fun k ↦ laggedCancellationSavings settle net n (effective k) (fee k))) N 0 ω ∂Q) := by
  obtain ⟨⟨η, hη⟩, hmax⟩ := M.isGreatest_cashflowExercise Q hnotice _ hi
  have hcost θ := eq_sub_of_add_eq
    (M.laggedCancellationCostOf_add_exerciseValue Q hnotice.monotone effective hle fee settle net n
      hc hi θ)
  refine ⟨⟨η, ?_⟩, ?_⟩
  · rw [hcost η, hη]
  · rintro _ ⟨θ, rfl⟩
    rw [hcost θ]
    exact sub_le_sub_left (hmax (mem_range_self θ)) _

end MathFinLib.Market
