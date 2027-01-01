/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.ExerciseCashflows
public import MathFinLib.Pricing.SampledExerciseRule
public import MathFinLib.Probability.Discrete.DiscreteStoppingValue

/-!
# Finite exercise schedules with delayed physical settlement

Exercising at `date k` elects branch `k`. It delivers that branch's current and future payments,
not payments dated before `date k`. Exercise is decided with the information available at
`date k`, even when the delivered cashflows depend on later observations.

## Main definitions

* `Market.cashflowExerciseValueOf`: the value of the cashflows elected by a sampled stopping rule.
* `Market.cashflowExerciseReward`: the deflated conditional marks of the exercisable branches.

## Main results

* `Market.cashflowExerciseValueOf_eq_integral`: a stopped conditional mark values actual payments.
* `Market.isGreatest_cashflowExercise`: the expected sampled Snell envelope is the attained best
  value of those cashflows over all stopping rules on the grid. A terminal lapse can be included
  as a zero-valued last branch.

## References

* [D. Lamberton and B. Lapeyre, *Introduction to Stochastic Calculus Applied to
  Finance*][LambertonLapeyre2008], §2.2.

## Tags

Bermudan exercise, cashflow election, physical settlement, Snell envelope, MSC 91G20
-/

@[expose] public section

open MeasureTheory Set MathFinLib.Contracts
open scoped NNReal

namespace MathFinLib.Market

variable {ι Ω C : Type*} {m : MeasurableSpace Ω} [HasCashflows ι C]
  (M : Market ι Ω) (Q : Measure Ω) {N : ℕ} {date : Fin (N + 1) → ℝ≥0}

/-- What can be earned at each exercise index: the deflated conditional mark of the stream
that is delivered at that index. The last branch is used at indices beyond the grid. -/
noncomputable def cashflowExerciseReward (date : Fin (N + 1) → ℝ≥0) (branch : Fin (N + 1) → C)
    (n : ℕ) (ω : Ω) : ℝ :=
  M.deflator (sampleTimes date n) ω *
    M.cumDividendPriceAt Q (sampleTimes date n) (branch (Fin.clamp n N)) ω

/-- Value the actual elected stream from the exercise date onward. In particular, observations
used in future payments need not be known at the exercise date. -/
noncomputable def cashflowExerciseValueOf (hdate : Monotone date) (branch : Fin (N + 1) → C)
    (η : StoppingRule (ContinuousMarket.sampledFiltration M.𝓕 (monotone_sampleTimes hdate)) N) :
    ℝ :=
  HasCashflows.valueOf Q
    (fun u ω ↦ if sampleTimes date (η.time ω) ≤ u then M.deflator u ω else 0)
    M.asset (fun ω ↦ branch (Fin.clamp (η.time ω) N))

variable [IsFiniteMeasure Q]

/-- Each stopped mark has the same expectation as the actual stream that the rule elects. -/
theorem cashflowExerciseValueOf_eq_integral (hdate : StrictMono date) (branch : Fin (N + 1) → C)
    (hi : ∀ k, Integrable (M.cumDividendPV (date k) (branch k)) Q)
    (η : StoppingRule (ContinuousMarket.sampledFiltration M.𝓕 (monotone_sampleTimes hdate.monotone))
      N) :
    M.cashflowExerciseValueOf Q hdate.monotone branch η =
      ∫ ω, M.cashflowExerciseReward Q date branch (η.time ω) ω ∂Q :=
  M.valueOf_stoppingRule_cashflows_eq_integral_cumDividendPriceAt
    η.toSampledRule date hdate.injective branch
    (fun ω ↦ Fin.clamp (η.time ω) N) (fun _ ↦ rfl) hi

omit [IsFiniteMeasure Q] in
/-- The conditional marks are functions of the information available when the branch is elected. -/
theorem adapted_cashflowExerciseReward (hdate : Monotone date) (branch : Fin (N + 1) → C) :
    Adapted (ContinuousMarket.sampledFiltration M.𝓕 (monotone_sampleTimes hdate))
      (M.cashflowExerciseReward Q date branch) := by
  intro n
  change Measurable[M.𝓕 (sampleTimes date n)]
    (fun ω ↦ M.deflator (sampleTimes date n) ω *
      M.cumDividendPriceAt Q (sampleTimes date n) (branch (Fin.clamp n N)) ω)
  rw [M.deflator_mul_cumDividendPriceAt]
  exact stronglyMeasurable_condExp.measurable

omit [IsFiniteMeasure Q] in
/-- The conditional mark is integrable at each exercise date. -/
theorem integrable_cashflowExerciseReward (branch : Fin (N + 1) → C) (n : ℕ) :
    Integrable (M.cashflowExerciseReward Q date branch n) Q := by
  unfold cashflowExerciseReward
  rw [M.deflator_mul_cumDividendPriceAt]
  exact integrable_condExp

/-- The sampled Snell envelope gives the greatest value of the delivered cashflows over all
admissible exercise rules on the grid. The sampled first-contact rule realizes this value. -/
theorem isGreatest_cashflowExercise [IsProbabilityMeasure Q] (hdate : StrictMono date)
    (branch : Fin (N + 1) → C) (hi : ∀ k, Integrable (M.cumDividendPV (date k) (branch k)) Q) :
    IsGreatest (range (M.cashflowExerciseValueOf Q hdate.monotone branch))
      (∫ ω, snellEnvelope Q
        (ContinuousMarket.sampledFiltration M.𝓕 (monotone_sampleTimes hdate.monotone)) univ
        (M.cashflowExerciseReward Q date branch) N 0 ω ∂Q) := by
  have ha := M.adapted_cashflowExerciseReward Q hdate.monotone branch
  have hb := M.integrable_cashflowExerciseReward Q (date := date) branch
  refine ⟨⟨snellRule (P := Q) ha N, ?_⟩, ?_⟩
  · rw [M.cashflowExerciseValueOf_eq_integral Q hdate branch hi,
      snellRule_attains_value ha hb N, stoppingValue_eq_integral_snellEnvelope ha hb N]
  · rintro _ ⟨η, rfl⟩
    rw [M.cashflowExerciseValueOf_eq_integral Q hdate branch hi]
    exact expected_discrete_payoff_le_snellEnvelope ha hb η.stopping η.le_horizon
      (fun _ ↦ .inl (mem_univ _))

end MathFinLib.Market
