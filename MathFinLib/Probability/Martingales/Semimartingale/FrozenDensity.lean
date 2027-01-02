/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Martingales.Semimartingale.DensityProcess

/-!
# The law given by a martingale that is constant after a horizon

Let `L` be a positive càdlàg martingale that starts at one and is constant after `T`. The measure
with the density `L T` is a probability measure equivalent to the original one, and `L` is its
density process. Positivity and the initial value are only required almost surely.

## Main results

* `isDensityProcess_of_martingale_frozen`: the equivalence and the density process.

## Tags

martingale density, change of measure, MSC 60G44
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace MathFinLib

variable {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {L : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}

/-- A strictly positive càdlàg martingale that starts at one and is constant after `T` is the
density process of the measure with the density `L T`, a probability measure equivalent to `P`. -/
theorem isDensityProcess_of_martingale_frozen (hL : Martingale L 𝓕 P)
    (hc : ∀ ω, IsCadlag (L · ω)) (hp : ∀ᵐ ω ∂P, ∀ t, 0 < L t ω)
    (h0 : L 0 =ᵐ[P] fun _ ↦ 1) (hf : ∀ t, T ≤ t → L t = L T) :
    let Q := P.withDensity fun ω ↦ ENNReal.ofReal (L T ω)
    IsEquivProbMeasure P Q ∧ IsDensityProcess 𝓕 P Q L := by
  intro Q
  have hmean : ∫ ω, L T ω ∂P = 1 := by
    have h := hL.setIntegral_eq (zero_le : 0 ≤ T) MeasurableSet.univ
    rw [setIntegral_univ, setIntegral_univ, integral_congr_ae h0,
      integral_const, probReal_univ, one_smul] at h
    exact h.symm
  have hQ : IsEquivProbMeasure P Q := isEquivProbMeasure_withDensity_of_isProbabilityMeasure P
    (hL.integrable T).aemeasurable (hp.mono fun _ hw ↦ hw T) ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal (hL.integrable T) (hp.mono fun _ hw ↦ (hw T).le),
        hmean, ENNReal.ofReal_one]⟩
  have := hQ.isProb
  refine ⟨hQ, isDensityProcess_of_setIntegral_eq hL.stronglyAdapted hc
    (fun t ↦ hp.mono fun _ hw ↦ (hw t).le) hL.integrable fun t A hA ↦ ?_⟩
  have he : ∫ ω in A, L T ω ∂P = Q.real A := by
    dsimp only [Q, measureReal_def]
    rw [withDensity_apply _ (𝓕.le t A hA),
      ← ofReal_integral_eq_lintegral_ofReal (hL.integrable T).integrableOn
        (ae_restrict_of_ae (hp.mono fun _ hw ↦ (hw T).le)),
      ENNReal.toReal_ofReal
        (integral_nonneg_of_ae (ae_restrict_of_ae (hp.mono fun _ hw ↦ (hw T).le)))]
  rcases le_total t T with ht | ht
  · exact (hL.setIntegral_eq ht hA).trans he
  · rwa [hf t ht]

end MathFinLib
