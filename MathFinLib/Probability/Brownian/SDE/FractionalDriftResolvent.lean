/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Brownian.SDE.FractionalResolventMeasure
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Recovering the drift of a fractional Volterra equation

Applying the first-kind resolvent to a fractional convolution recovers the primitive of the
original drift. The triangular Fubini integrand is integrable even for a signed integrable drift:
its absolute column integrals are the absolute values of the drift on the time interval. This
is the deterministic term in stochastic Volterra deconvolution, not an interchange with an
Itô integral.

## Main results

* `integral_fractionalResolvent_drift_convolution`: exact recovery of the drift primitive,
  including at time zero.

## References

* [E. Abi Jaber, M. Larsson and S. Pulido, *Affine Volterra processes*][AbiJaberLarssonPulido2019],
  Lemma 2.6.

## Tags

Volterra equation, fractional kernel, resolvent of the first kind, Fubini, MSC 45D05
-/

@[expose] public section

noncomputable section

namespace MathFinLib.FilteredIto

open MeasureTheory Set Filter
open MathFinLib.ItoIntegralL2 (timeMeasure timeMeasure_Ioc)
open scoped ENNReal NNReal

/-- Applying the first-kind fractional resolvent to the drift convolution on `[0,t]` recovers
its unweighted time integral. The drift can have either sign and need not be bounded. -/
theorem integral_fractionalResolvent_drift_convolution {α : ℝ} (hα : 0 < α) (hα₁ : α < 1)
    {t : ℝ≥0} {b : ℝ≥0 → ℝ} (hb : Measurable b) (hi : IntegrableOn b (Ioc 0 t) timeMeasure) :
    (∫ u in Ioc 0 t, (∫ s in Ioc 0 (t - u), fractionalKernel α (t - u - s) * b s ∂timeMeasure)
      ∂fractionalResolventMeasure α) = ∫ s in Ioc 0 t, b s ∂timeMeasure := by
  let L := fractionalResolventMeasure α
  let μ := timeMeasure.restrict (Ioc 0 t)
  let ν := L.restrict (Ioc 0 t)
  let F (s u : ℝ≥0) := if s + u ≤ t then fractionalKernel α (t - (s + u)) * b s else 0
  letI : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ, timeMeasure_Ioc]
    exact ENNReal.ofReal_lt_top⟩
  letI : IsFiniteMeasure ν := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono (Ioc_subset_Icc_self (a := 0) (b := t))).trans_lt
      (fractionalResolventMeasure_Icc_lt_top hα₁ t)⟩
  have hF : Measurable (Function.uncurry F) :=
    Measurable.ite (measurableSet_le (measurable_fst.add measurable_snd) measurable_const)
      (((measurable_fractionalKernel _).comp (measurable_const.sub
        (measurable_fst.add measurable_snd))).mul (hb.comp measurable_fst)) measurable_const
  have hμ : ∀ᵐ s ∂μ, s ∈ Ioo 0 t := by
    change ∀ᵐ s ∂timeMeasure.restrict (Ioc 0 t), s ∈ Ioo 0 t
    rw [← Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := timeMeasure) (a := 0) (b := t))]
    exact ae_restrict_mem measurableSet_Ioo
  have hν : ∀ᵐ u ∂ν, u ∈ Ioc 0 t := ae_restrict_mem measurableSet_Ioc
  have hcol : ∀ᵐ s ∂μ, Integrable (F s) ν ∧
      (∫ u, F s u ∂ν) = b s ∧ (∫ u, ‖F s u‖ ∂ν) = ‖b s‖ := by
    filter_upwards [hμ] with s hs
    let A := Ioc 0 (t - s)
    let k := fun u ↦ fractionalKernel α (t - s - u)
    have hA : MeasurableSet A := measurableSet_Ioc
    have hsub : ν.restrict A = L.restrict A :=
      Measure.restrict_restrict_of_subset (Ioc_subset_Ioc_right tsub_le_self)
    have hsec : F s =ᵐ[ν] A.indicator (fun u ↦ k u * b s) := by
      filter_upwards [hν] with u hu
      have he : u ∈ A ↔ s + u ≤ t := by
        simpa only [A, mem_Ioc, hu.1, true_and] using le_tsub_iff_left hs.2.le
      by_cases hh : s + u ≤ t
      · simp only [F, k, if_pos hh, indicator_of_mem (he.2 hh), tsub_add_eq_tsub_tsub]
      · simp only [F, if_neg hh, indicator_of_notMem (he.not.2 hh)]
    obtain ⟨hk, he⟩ := integral_fractionalKernel_resolventMeasure hα hα₁ (tsub_pos_of_lt hs.2)
    have hI : IntegrableOn (fun u ↦ k u * b s) A ν := by
      rw [IntegrableOn, hsub]
      exact hk.mul_const _
    have hn : (fun u ↦ ‖F s u‖) =ᵐ[ν] A.indicator (fun u ↦ k u * ‖b s‖) := by
      filter_upwards [hsec] with u hu
      rw [hu]
      by_cases hmem : u ∈ A
      · rw [indicator_of_mem hmem, indicator_of_mem hmem, norm_mul,
          Real.norm_of_nonneg (fractionalKernel_nonneg hα _)]
      · simp only [indicator_of_notMem hmem, norm_zero]
    refine ⟨(hI.integrable_indicator hA).congr hsec.symm, ?_, ?_⟩
    · rw [integral_congr_ae hsec, integral_indicator hA, hsub, integral_mul_const, he, one_mul]
    · rw [integral_congr_ae hn, integral_indicator hA, hsub, integral_mul_const, he, one_mul]
  have hFi : Integrable (Function.uncurry F) (μ.prod ν) :=
    (integrable_prod_iff hF.aestronglyMeasurable).2
      ⟨hcol.mono fun _ hs ↦ hs.1, hi.norm.congr (hcol.mono fun _ hs ↦ hs.2.2.symm)⟩
  have hrow : ∀ᵐ u ∂ν, (∫ s, F s u ∂μ) =
      ∫ s in Ioc 0 (t - u), fractionalKernel α (t - u - s) * b s ∂timeMeasure := by
    filter_upwards [hν] with u hu
    let A := Ioc 0 (t - u)
    have hcon : (fun s ↦ F s u) =ᵐ[μ]
        A.indicator (fun s ↦ fractionalKernel α (t - u - s) * b s) := by
      filter_upwards [hμ] with s hs
      have he : s ∈ A ↔ s + u ≤ t := by
        simpa only [A, mem_Ioc, hs.1, true_and] using le_tsub_iff_right hu.2
      by_cases hh : s + u ≤ t
      · simp only [F, if_pos hh, indicator_of_mem (he.2 hh), tsub_add_eq_tsub_tsub_swap]
      · simp only [F, if_neg hh, indicator_of_notMem (he.not.2 hh)]
    rw [integral_congr_ae hcon, integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict_of_subset (Ioc_subset_Ioc_right tsub_le_self)]
  calc
    _ = ∫ u, ∫ s, F s u ∂μ ∂ν := (integral_congr_ae hrow).symm
    _ = ∫ s, ∫ u, F s u ∂ν ∂μ := (integral_integral_swap hFi).symm
    _ = _ := integral_congr_ae (hcol.mono fun _ h ↦ h.2.1)

end MathFinLib.FilteredIto
