/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# Reading a real-rate shock under the inflation index tilt

A simulation records the original Brownian driver `X`, not its recentered version.
What distribution should a check of the recorded increments use after tilting by the index?
In the two-factor Jarrow–Yildirim specification the residual shock at `T` is Gaussian and
independent of the rate information through `T`. The tilt shifts the increment's mean by
`ρ σ (t - s)` and leaves its variance unchanged. This concerns driver increments, not the
short rate itself; the input correlation and signed index loading are model parameters, not data.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory MathFinLib.Inflation.JarrowYildirim
open scoped NNReal

namespace MathFinLib.Examples.IndexTilt

/-- The uncorrected increment under the index tilt, including the zero-length interval. -/
theorem hasLaw_increment {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ}
    [hX : IsFilteredPreBrownian X 𝓕 P] {R : Ω → ℝ} {ρ : ℝ} {s t T : ℝ≥0}
    (hρ : ρ ^ 2 ≤ 1) (hRm : Measurable R) (hR : HasLaw R (gaussianReal 0 T) P)
    (hind : ∀ Y : Ω → ℝ, Measurable[𝓕 T] Y → IndepFun R Y P) (σ : ℝ)
    (hst : s ≤ t) (ht : t ≤ T) :
    HasLaw (fun ω ↦ X t ω - X s ω) (gaussianReal (ρ * σ * ((t : ℝ) - s)) (t - s))
      (jyIndexTilt P X T R ρ σ) := by
  let Y := fun u ω ↦ X u ω + -(ρ * σ) * (u : ℝ)
  let drift := ρ * σ * ((t : ℝ) - s)
  obtain ⟨_, _, increments, _⟩ := jyRealDriver_brownian (X := X) hρ hRm hR hind σ
  have hm (u : ℝ≥0) : Measurable (Y u) := (hX.measurable_eval u).add_const _
  have hlaw : HasLaw (fun ω ↦ Y t ω - Y s ω) (gaussianReal 0 (t - s))
      (jyIndexTilt P X T R ρ σ) :=
    ⟨((hm t).sub (hm s)).aemeasurable, increments hst ht⟩
  have shift : (fun ω ↦ X t ω - X s ω) = fun ω ↦ Y t ω - Y s ω + drift := by
    funext ω
    unfold Y drift
    ring
  rw [shift]
  simpa only [zero_add] using gaussianReal_add_const hlaw drift

end MathFinLib.Examples.IndexTilt
