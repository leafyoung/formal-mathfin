/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

import MathFinLib

/-!
# Signatures of representative downstream entry points

These typed clients check commonly used operations through the umbrella import. The compiled
public API inventory checks the rest of the library, including direct imports and binder modes.
-/

open MeasureTheory MathFinLib MathFinLib.Contracts
open scoped NNReal

-- Probability and contingent contracts.
noncomputable example : Measure ℝ → ℝ → ℝ := quantile

noncomputable example : ℝ → ℝ≥0 → Contract Unit := europeanCall

-- Contract valuation keeps the discount factor and the dated underlyings explicit.
noncomputable example {ι Ω : Type*} {mΩ : MeasurableSpace Ω} :
    Measure Ω → (ℝ≥0 → Ω → ℝ) → (ι → ℝ≥0 → Ω → ℝ) → Contract ι → ℝ :=
  @Contract.value ι Ω mΩ

example {ι Ω : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] {M : @Market ι Ω mΩ}
    {t : ℕ → ℝ≥0} (ht : Monotone t) {N : ℕ} [IsProbabilityMeasure M.P] :
    M.NoArbitrage ht N ↔ ∃ Q, (M.onGrid ht N).IsPricingMeasure N Q :=
  Market.noArbitrage_iff_exists_isPricingMeasure ht

-- Named models, risk, choice, insurance and execution.
noncomputable example : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ := bsCallPrice

noncomputable example {Ω : Type*} {mΩ : MeasurableSpace Ω} :
    (Ω → ℝ) → Measure Ω → ℝ → ℝ := @expectedShortfall Ω mΩ

noncomputable example {ι : Type*} : Finset ι → (ι → ℝ) → (ι → ℝ) → ℝ :=
  @expectedUtility ι

noncomputable example {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] :
    Measure Ω → (ℝ → ℝ) → (ℝ → ℝ) → ℝ → (Ω → ℝ) → (Ω → ℝ) → ℝ :=
  @distortionReinsuranceCost Ω _ _

noncomputable example {n : ℕ} :
    (ℝ → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → ℕ → Unit → ℝ :=
  @Propagator.executionPayments n
