/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Martingales.Semimartingale.VectorIntegral

/-!
# Vector integrals on a stochastic time window

Given two stopping times `σ ≤ τ`, the difference of the integrator stopped at `τ` and at `σ`
retains exactly the increments on `(σ, τ]`. A general predictable vector integrand is integrable
against this difference exactly when its restriction to `(σ, τ]` is integrable against the original
vector. The equality is for the entire gain process, not just the terminal payoff. Without an
order assumption, the difference of the two cutoffs gives the signed-window version.

## Main results

* `isVectorIntegral_stoppedProcess_sub_iff`: move a signed window from integrator to integrand.

## References

* [P. Protter, *Stochastic Integration and Differential Equations*][Protter2005], Chapter II.

## Tags

vector stochastic integral, stochastic interval, stopping times, predictable integrand, MSC 60H05
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace MathFinLib

variable {Ω ι : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsComplete P] {S : ι → ℝ≥0 → Ω → ℝ}
  {H : ι → ℝ≥0 × Ω → ℝ} {Y : ℝ≥0 → Ω → ℝ} {σ τ : Ω → WithTop ℝ≥0}

/-- The vector integral against the difference of two stopped versions of the same price is the
integral against that price with the signed difference of the cutoff integrands. For `σ ≤ τ`,
this integrand trades exactly on `(σ, τ]`, even when `H` is not locally bounded. -/
theorem isVectorIntegral_stoppedProcess_sub_iff (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (hH : ∀ i, StronglyMeasurable[𝓕.predictable] (H i)) (hσ : IsStoppingTime 𝓕 σ)
    (hτ : IsStoppingTime 𝓕 τ) :
    IsVectorIntegral 𝓕 P (fun i ↦ stoppedProcess (S i) τ - stoppedProcess (S i) σ) H Y ↔
      IsVectorIntegral 𝓕 P S (fun i ↦ cutIoc τ (H i) - cutIoc σ (H i)) Y := by
  let φ := normalizer H
  have hφ := stronglyMeasurable_normalizer hH
  have hφ0 (z : ℝ≥0 × Ω) : φ z ≠ 0 := (normalizer_pos H z).ne'
  have hφb : IsLocallyBounded 𝓕 P φ := isLocallyBounded_of_bounded (abs_normalizer_le H)
  have hb (i : ι) : IsLocallyBounded 𝓕 P (φ * H i) :=
    isLocallyBounded_of_bounded (abs_normalizer_mul_le H i)
  have hσi (i : ι) := (hS i).stoppedProcess hσ
  have hτi (i : ι) := (hS i).stoppedProcess hτ
  have hd (i : ι) : IsIntegrator 𝓕 P (stoppedProcess (S i) τ - stoppedProcess (S i) σ) := by
    simpa only [sub_eq_add_neg, neg_one_smul] using (hτi i).add ((hσi i).const_smul (-1))
  have hcut {η : Ω → WithTop ℝ≥0} (i : ι) : IsLocallyBounded 𝓕 P (cutIoc η (φ * H i)) :=
    (hb i).of_abs_le (abs_cutIoc_le η _)
  have hφcut (i : ι) : φ * (cutIoc τ (H i) - cutIoc σ (H i)) =
      cutIoc τ (φ * H i) - cutIoc σ (φ * H i) := by rw [mul_sub, cutIoc_mul, cutIoc_mul]
  have hbc (i : ι) : IsLocallyBounded 𝓕 P (φ * (cutIoc τ (H i) - cutIoc σ (H i))) := by
    rw [hφcut]
    exact (hcut i).sub (hcut i)
  rw [isVectorIntegral_iff_of_ne_zero hd hH hφ hφ0 hφb hb,
    isVectorIntegral_iff_of_ne_zero hS
      (fun i ↦ (stronglyMeasurable_cutIoc hτ (hH i)).sub (stronglyMeasurable_cutIoc hσ (hH i)))
      hφ hφ0 hφb hbc]
  have he (i : ι) : ∀ᵐ ω ∂P, ∀ t,
      stochInt 𝓕 P (stoppedProcess (S i) τ - stoppedProcess (S i) σ) (φ * H i) t ω =
        stochInt 𝓕 P (S i) (φ * (cutIoc τ (H i) - cutIoc σ (H i))) t ω := by
    have h := (hφ.mul (hH i) : StronglyMeasurable[𝓕.predictable] (φ * H i))
    let I := (hS i).isIntegralOperator_stochInt
    have e : cutIoc τ (φ * H i) + (-1 : ℝ) • cutIoc σ (φ * H i) =
        φ * (cutIoc τ (H i) - cutIoc σ (H i)) := by rw [hφcut, neg_one_smul, sub_eq_add_neg]
    filter_upwards [(hτi i).stochInt_sub_ae_eq (hσi i) h (hb i),
      I.ae_eq_cutIoc_of_stopped (hτi i).isIntegralOperator_stochInt hτ h (hb i),
      I.ae_eq_cutIoc_of_stopped (hσi i).isIntegralOperator_stochInt hσ h (hb i),
      I.add_smul (-1) _ _ (stronglyMeasurable_cutIoc hτ h) (hcut i)
        (stronglyMeasurable_cutIoc hσ h) (hcut i)] with ω h1 h2 h3 h4 t
    rw [h1 t, h2 t, h3 t, ← e, h4 t]
    simp [sub_eq_add_neg]
  have he' : ∀ᵐ ω ∂P, ∀ t,
      sumInt 𝓕 P (fun i ↦ stoppedProcess (S i) τ - stoppedProcess (S i) σ) (fun i ↦ φ * H i) t ω =
      sumInt 𝓕 P S (fun i ↦ φ * (cutIoc τ (H i) - cutIoc σ (H i))) t ω := by
    filter_upwards [ae_all_iff.2 he] with ω h t
    simp only [sumInt, Finset.sum_apply, h]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · intro h
    filter_upwards [h, he'] with ω hw hw' t using (hw t).trans (hw' t)
  · intro h
    filter_upwards [h, he'] with ω hw hw' t using (hw t).trans (hw' t).symm

end MathFinLib
