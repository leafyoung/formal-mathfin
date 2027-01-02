/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Martingales.Semimartingale.PredictableBracketIntegral

/-!
# Predictable brackets on stochastic intervals

Stopping either argument of a predictable bracket stops the bracket itself. For the difference of
processes stopped at two ordered stopping times, this gives the increment of the bracket on their
stochastic interval. The results apply in particular to bounded slices of continuous martingales;
no bound on the times and no path continuity beyond càdlàg are needed.

## Main results

* `IsPredictableBracket.stoppedProcess_left`: stopping just the first argument stops the bracket.
* `IsPredictableBracket.stoppedProcess_min`: independently stopping the two arguments stops the
  bracket at the earlier time.
* `IsPredictableBracket.stoppedProcess_sub_left`: slicing one argument slices the bracket.
* `IsPredictableBracket.stoppedProcess_sub`: slicing both arguments on the same ordered interval
  gives the same bracket increment.

## References

* [P. Protter, *Stochastic Integration and Differential Equations*][Protter2005], chapter II.

## Tags

predictable bracket, stochastic interval, stopping time, MSC 60G40, MSC 60H05
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ} {X Y B : ℝ≥0 → Ω → ℝ} {σ τ : Ω → WithTop ℝ≥0}

/-- Cutting the constant integrand `1` at a stopping time stops the pathwise Stieltjes integral.
This identity is pointwise, including on paths outside any exceptional set for the bracket. -/
private theorem stieltjesOperator_cutIoc_one (hB : IsCadlagFiniteVariation 𝓕 B) :
    hB.stieltjesOperator (cutIoc τ (1 : ℝ≥0 × Ω → ℝ)) = stoppedProcess B τ := by
  funext t ω
  let u := (min (t : WithTop ℝ≥0) (τ ω)).untopA
  have hb : IsPathBounded (cutIoc τ (1 : ℝ≥0 × Ω → ℝ)) ω := fun _ ↦
    ⟨1, fun s _ ↦ (abs_cutIoc_le τ _ (s, ω)).trans_eq (abs_one : |(1 : ℝ)| = 1)⟩
  have hpath {A : ℝ≥0 → Ω → ℝ} (hA : IsCadlagIncreasing 𝓕 A) :
      hA.pathIntegral (cutIoc τ (1 : ℝ≥0 × Ω → ℝ)) t ω = A u ω := by
    calc
      _ = ∫ s, (Ioc 0 u).indicator (fun _ ↦ (1 : ℝ)) s ∂hA.pathMeasure t ω := by
        refine integral_congr_ae ?_
        filter_upwards [hA.ae_mem_Ioc_pathMeasure t ω] with s hs
        have hsu : s ≤ u ↔ (s : WithTop ℝ≥0) ≤ τ ω := le_untopA_min_iff.trans (and_iff_right hs.2)
        by_cases h : s ≤ u
        · rw [cutIoc_of_le hs.1 (hsu.1 h), indicator_of_mem (show s ∈ Ioc 0 u from ⟨hs.1, h⟩),
            Pi.one_apply]
        · rw [cutIoc_of_lt (not_le.mp (mt hsu.2 h)),
            indicator_of_notMem (show s ∉ Ioc 0 u from fun hs' ↦ h hs'.2)]
      _ = A u ω := by
        rw [hA.pathIntegral_band 0 u zero_le, min_eq_left (WithTop.untopA_le (min_le_left _ _)),
          min_eq_left zero_le, hA.zero, sub_zero, one_mul]
  rw [hB.stieltjesOperator_of_isPathBounded hb, IsCadlagFiniteVariation.integral, hpath, hpath]
  change variationProcess B 0 u ω - (variationProcess B 0 u ω - B u ω) = B u ω
  exact sub_sub_cancel _ _

variable [IsFiniteMeasure P] [𝓕.IsComplete P]

/-- Stopping just the first argument stops its predictable bracket. The stopped process differs
from the stochastic integral of `1_(0,τ]` only by its initial value, which does not enter the
bracket. The pathwise Stieltjes formula identifies the bracket version exactly. -/
theorem IsPredictableBracket.stoppedProcess_left (hB : IsPredictableBracket 𝓕 P X Y B)
    (hX : IsLocalMartingale X 𝓕 P) (hXa : StronglyAdapted 𝓕 X) (hXc : ∀ ω, IsCadlag (X · ω))
    (hY : IsLocalMartingale Y 𝓕 P) (hYa : StronglyAdapted 𝓕 Y) (hYc : ∀ ω, IsCadlag (Y · ω))
    (hτ : IsStoppingTime 𝓕 τ) :
    IsPredictableBracket 𝓕 P (stoppedProcess X τ) Y (stoppedProcess B τ) := by
  let X₀ : ℝ≥0 → Ω → ℝ := fun _ ↦ X 0
  have hX₀a : StronglyAdapted 𝓕 X₀ := fun t ↦ (hXa 0).mono (𝓕.mono zero_le)
  have hXi := isIntegrator_of_isLocalMartingale hX hXa hXc
  have hI := hXi.isIntegralOperator_stochInt
  have hXs := hXi.stoppedProcess hτ
  have hK := stronglyMeasurable_cutIoc (E := ℝ) hτ stronglyMeasurable_one
  have hKb : IsLocallyBounded 𝓕 P (cutIoc τ (1 : ℝ≥0 × Ω → ℝ)) :=
    isLocallyBounded_of_bounded (c := 1) fun z ↦
      (abs_cutIoc_le τ _ z).trans_eq (by rw [Pi.one_apply, abs_one])
  have h := hB.stochInt hX hXa hXc hY hYa hYc hK hKb
  rw [stieltjesOperator_cutIoc_one] at h
  have h0 : IsPredictableBracket 𝓕 P X₀ Y 0 :=
    (isPredictableBracket_zero_iff (M := X₀) (N := Y) ((hXa 0).mul (hYa 0))).2
      (hY.mul_of_measurable_bot (hXa 0).measurable)
  have h1b : IsLocallyBounded 𝓕 P (1 : ℝ≥0 × Ω → ℝ) :=
    isLocallyBounded_of_bounded (c := 1) fun _ ↦ by simp
  have he : ∀ᵐ ω ∂P, ∀ t, (MathFinLib.stochInt 𝓕 P X (cutIoc τ 1) + X₀) t ω =
      stoppedProcess X τ t ω := by
    filter_upwards [hI.stoppedProcess_ae_eq hτ stronglyMeasurable_one h1b, hI.one_ae_eq]
      with ω hs ho t
    change MathFinLib.stochInt 𝓕 P X (cutIoc τ 1) t ω + X 0 ω = stoppedProcess X τ t ω
    rw [hs t]
    simp only [stoppedProcess, ho, sub_add_cancel]
  have h' : IsPredictableBracket 𝓕 P (MathFinLib.stochInt 𝓕 P X (cutIoc τ 1) + X₀) Y
      (stoppedProcess B τ) := by
    simpa only [one_smul, add_zero] using h.add_smul_left h0 1
  exact h'.congr_left he ((hI.adapted _ hK hKb).add hX₀a)
    (fun ω ↦ (hI.cadlag _ hK hKb ω).add (show IsCadlag (X₀ · ω) from .const))
    hXs.adapted hXs.cadlag hYa hYc

/-- Independently stopping both arguments stops the bracket at the earlier time. -/
theorem IsPredictableBracket.stoppedProcess_min (hB : IsPredictableBracket 𝓕 P X Y B)
    (hX : IsLocalMartingale X 𝓕 P) (hXa : StronglyAdapted 𝓕 X) (hXc : ∀ ω, IsCadlag (X · ω))
    (hY : IsLocalMartingale Y 𝓕 P) (hYa : StronglyAdapted 𝓕 Y) (hYc : ∀ ω, IsCadlag (Y · ω))
    (hσ : IsStoppingTime 𝓕 σ) (hτ : IsStoppingTime 𝓕 τ) :
    IsPredictableBracket 𝓕 P (stoppedProcess X σ) (stoppedProcess Y τ)
      (stoppedProcess B (fun ω ↦ min (σ ω) (τ ω))) := by
  have hXs := (isIntegrator_of_isLocalMartingale hX hXa hXc).stoppedProcess hσ
  have h := ((hB.stoppedProcess_left hX hXa hXc hY hYa hYc hσ).swap.stoppedProcess_left
    hY hYa hYc (isLocalMartingale_stoppedProcess hX (hXa 0) hσ) hXs.adapted hXs.cadlag hτ).swap
  simpa only [stoppedProcess_stoppedProcess', min_comm (τ _) (σ _)] using h

/-- The bracket is sliced when just one martingale is replaced by its stopped difference.
This identity does not require the endpoints to be ordered. -/
theorem IsPredictableBracket.stoppedProcess_sub_left (hB : IsPredictableBracket 𝓕 P X Y B)
    (hX : IsLocalMartingale X 𝓕 P) (hXa : StronglyAdapted 𝓕 X) (hXc : ∀ ω, IsCadlag (X · ω))
    (hY : IsLocalMartingale Y 𝓕 P) (hYa : StronglyAdapted 𝓕 Y) (hYc : ∀ ω, IsCadlag (Y · ω))
    (hσ : IsStoppingTime 𝓕 σ) (hτ : IsStoppingTime 𝓕 τ) :
    IsPredictableBracket 𝓕 P (stoppedProcess X τ - stoppedProcess X σ) Y
      (stoppedProcess B τ - stoppedProcess B σ) := by
  simpa only [sub_eq_add_neg, neg_one_smul] using
    (hB.stoppedProcess_left hX hXa hXc hY hYa hYc hτ).add_smul_left
      (hB.stoppedProcess_left hX hXa hXc hY hYa hYc hσ) (-1)

/-- If both martingales are sliced on the same ordered interval `(σ, τ]`, the bracket of the
sliced martingales is the bracket stopped at `τ` minus the bracket stopped at `σ`. -/
theorem IsPredictableBracket.stoppedProcess_sub (hB : IsPredictableBracket 𝓕 P X Y B)
    (hX : IsLocalMartingale X 𝓕 P) (hXa : StronglyAdapted 𝓕 X) (hXc : ∀ ω, IsCadlag (X · ω))
    (hY : IsLocalMartingale Y 𝓕 P) (hYa : StronglyAdapted 𝓕 Y) (hYc : ∀ ω, IsCadlag (Y · ω))
    (hσ : IsStoppingTime 𝓕 σ) (hτ : IsStoppingTime 𝓕 τ) (hle : σ ≤ τ) :
    IsPredictableBracket 𝓕 P (stoppedProcess X τ - stoppedProcess X σ)
      (stoppedProcess Y τ - stoppedProcess Y σ) (stoppedProcess B τ - stoppedProcess B σ) := by
  have h (ρ υ : Ω → WithTop ℝ≥0) (hρ : IsStoppingTime 𝓕 ρ) (hυ : IsStoppingTime 𝓕 υ) :=
    hB.stoppedProcess_min hX hXa hXc hY hYa hYc hρ hυ
  have hττ : IsPredictableBracket 𝓕 P
      (stoppedProcess X τ) (stoppedProcess Y τ) (stoppedProcess B τ) := by
    simpa only [min_self] using h τ τ hτ hτ
  have hστ : IsPredictableBracket 𝓕 P
      (stoppedProcess X σ) (stoppedProcess Y τ) (stoppedProcess B σ) := by
    simpa only [min_eq_left (hle _)] using h σ τ hσ hτ
  have hτσ : IsPredictableBracket 𝓕 P
      (stoppedProcess X τ) (stoppedProcess Y σ) (stoppedProcess B σ) := by
    simpa only [min_eq_right (hle _)] using h τ σ hτ hσ
  have hσσ : IsPredictableBracket 𝓕 P
      (stoppedProcess X σ) (stoppedProcess Y σ) (stoppedProcess B σ) := by
    simpa only [min_self] using h σ σ hσ hσ
  have h₀ := hτσ.add_smul_left hσσ (-1)
  have h₁ := hττ.add_smul_left hστ (-1)
  simp only [neg_one_smul, ← sub_eq_add_neg, sub_self] at h₀ h₁
  simpa only [neg_one_smul, ← sub_eq_add_neg, smul_zero, add_zero] using h₁.add_smul_right h₀ (-1)

end MathFinLib
