/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye, Raphael Coelho
-/
module

public import MathFinLib.Probability.Brownian.Ito.Filtered.ItoProcess
public import MathFinLib.Probability.Martingales.StochasticIntegral

/-!
# Itô processes without drift

A process with `dX = ∑ⱼ σⱼ dBʲ` on `[0, T]`, stopped at `T`, agrees almost surely with a continuous
local martingale. If it is also nonnegative and integrable at time zero, that local martingale is a
supermartingale.

## Main results

* `HasItoDifferential.exists_isLocalMartingale_of_drift_eq_zero`: the local martingale.
* `HasItoDifferential.exists_supermartingale_of_drift_eq_zero`: the supermartingale.

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  Section 3.2

## Tags

Itô process, local martingale, supermartingale, MSC 60G44, MSC 60H05
-/

@[expose] public section

noncomputable section

namespace MathFinLib

open MeasureTheory ProbabilityTheory
open MathFinLib.AdaptedDrift (driftPath)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto
open scoped NNReal

namespace HasItoDifferential

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} [Fintype J] {B : J → ℝ≥0 → Ω → ℝ} {hB : IsBrownianFamily B ℱ μ}
  {T : ℝ≥0} {X : ℝ≥0 → Ω → ℝ} {σ : J → ℝ≥0 → Ω → ℝ}

/-- **An Itô process without drift is a local martingale up to its horizon.** On a filtration with
the null sets, almost surely `X` stopped at `T` agrees at all times with a continuous adapted local
martingale. -/
theorem exists_isLocalMartingale_of_drift_eq_zero (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hX : HasItoDifferential hB T X (fun _ _ ↦ 0) σ) :
    ∃ Y : ℝ≥0 → Ω → ℝ, IsLocalMartingale Y ℱ μ ∧ StronglyAdapted ℱ Y ∧
      (∀ ω, Continuous fun t ↦ Y t ω) ∧ ∀ᵐ ω ∂μ, ∀ t, X (min t T) ω = Y t ω := by
  obtain ⟨Z, hZa, -, hZe⟩ := hX.exists_version hBc h0
  obtain ⟨M, hM, hMa, hMc, -, -, he⟩ := hX.exists_isLocalMartingale h0 hBc
  refine ⟨fun t ω ↦ Z 0 ω + M t ω, isLocalMartingale_add (isLocalMartingale_const (hZa 0)) hM,
    fun t ↦ ((hZa 0).mono (ℱ.mono zero_le)).add (hMa t),
    fun ω ↦ continuous_const.add (hMc ω), ?_⟩
  filter_upwards [hZe, he] with ω h1 h2 t
  rw [h2 t, h1 0 zero_le]
  simp [driftPath]

/-- **A nonnegative Itô process without drift is a supermartingale up to its horizon**, if it is
integrable at time zero: the local martingale of `exists_isLocalMartingale_of_drift_eq_zero` is
one. The filtration contains the null sets. -/
theorem exists_supermartingale_of_drift_eq_zero (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hX : HasItoDifferential hB T X (fun _ _ ↦ 0) σ)
    (hX0 : ∀ᵐ ω ∂μ, ∀ t ≤ T, 0 ≤ X t ω) (hi : Integrable (X 0) μ) :
    ∃ Y : ℝ≥0 → Ω → ℝ, IsLocalMartingale Y ℱ μ ∧ Supermartingale Y ℱ μ ∧
      (∀ ω, Continuous fun t ↦ Y t ω) ∧ ∀ᵐ ω ∂μ, ∀ t, X (min t T) ω = Y t ω := by
  obtain ⟨Y, hY, hYa, hYc, he⟩ := hX.exists_isLocalMartingale_of_drift_eq_zero h0 hBc
  refine ⟨Y, hY, supermartingale_of_isLocalMartingale_of_integrable_le hY hYa (hi.congr ?_)
    fun _ ↦ ⟨fun _ ↦ 0, integrable_zero _ _ _, ?_⟩, hYc, he⟩
  · filter_upwards [he] with ω h
    simpa using h 0
  · filter_upwards [he, hX0] with ω h1 h2 t _
    rw [← h1 t]
    exact h2 _ (min_le_right t T)

end HasItoDifferential

end MathFinLib
