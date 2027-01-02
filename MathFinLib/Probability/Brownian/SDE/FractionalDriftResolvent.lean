/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Brownian.SDE.FractionalResolventMeasure
import MathFinLib.Probability.Martingales.LocalisationInMeasure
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
* `continuousOn_fractionalResolvent_path`: applying the resolvent to a continuous path
  starting at zero preserves continuity on the same horizon.
* `ae_forall_eq_fractionalResolvent_path`: for these paths, a fixed-time identity with a
  continuous target holds simultaneously at all times almost surely.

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
  let F (s u : ℝ≥0) := fractionalKernel α (t - u - s) * b s
  let : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ, timeMeasure_Ioc]
    exact ENNReal.ofReal_lt_top⟩
  let : IsFiniteMeasure ν := isFiniteMeasure_fractionalResolventMeasure_Ioc hα₁ t
  have hF : Measurable (Function.uncurry F) :=
    ((measurable_fractionalKernel _).comp ((measurable_const.sub measurable_snd).sub
      measurable_fst)).mul (hb.comp measurable_fst)
  have hμ : ∀ᵐ s ∂μ, s ∈ Ioo 0 t := by
    change ∀ᵐ s ∂timeMeasure.restrict (Ioc 0 t), s ∈ Ioo 0 t
    rw [← Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := timeMeasure) (a := 0) (b := t))]
    exact ae_restrict_mem measurableSet_Ioo
  have hcol : ∀ᵐ s ∂μ, Integrable (F s) ν ∧
      (∫ u, F s u ∂ν) = b s ∧ (∫ u, ‖F s u‖ ∂ν) = ‖b s‖ := by
    filter_upwards [hμ] with s hs
    obtain ⟨hk, he⟩ := integral_fractionalKernel_resolventMeasure_of_lt hα hα₁ hs.2
    change (∫ u, fractionalKernel α (t - u - s) ∂ν) = 1 at he
    refine ⟨hk.mul_const _, ?_, ?_⟩
    · simp only [F, integral_mul_const, he, one_mul]
    · simp only [F, norm_mul, Real.norm_of_nonneg (fractionalKernel_nonneg hα _),
        integral_mul_const, he, one_mul]
  have hFi : Integrable (Function.uncurry F) (μ.prod ν) :=
    (integrable_prod_iff hF.aestronglyMeasurable).2
      ⟨hcol.mono fun _ hs ↦ hs.1, hi.norm.congr (hcol.mono fun _ hs ↦ hs.2.2.symm)⟩
  have hrow : ∀ᵐ u ∂ν, (∫ s, F s u ∂μ) =
      ∫ s in Ioc 0 (t - u), fractionalKernel α (t - u - s) * b s ∂timeMeasure := by
    refine ae_of_all _ fun u ↦ setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
      (Ioc_subset_Ioc_right tsub_le_self) fun s hs ↦ ?_
    have hus : t - u ≤ s := le_of_not_ge fun h ↦ hs.2 ⟨hs.1.1, h⟩
    simp only [F, tsub_eq_zero_of_le hus, fractionalKernel_zero_of_lt_one hα₁, zero_mul]
  calc
    _ = ∫ u, ∫ s, F s u ∂μ ∂ν := (integral_congr_ae hrow).symm
    _ = ∫ s, ∫ u, F s u ∂ν ∂μ := (integral_integral_swap hFi).symm
    _ = _ := integral_congr_ae (hcol.mono fun _ h ↦ h.2.1)

/-- Applying the resolvent to a continuous path starting at zero preserves continuity on
the closed horizon. Extend the integrand by zero above `t` on one fixed finite interval. -/
theorem continuousOn_fractionalResolvent_path {α : ℝ} (hα : α < 1) {T : ℝ≥0}
    {f : ℝ≥0 → ℝ} (hf : ContinuousOn f (Icc 0 T)) (hzero : f 0 = 0) :
    ContinuousOn (fun t ↦ ∫ u in Ioc 0 t, f (t - u) ∂fractionalResolventMeasure α) (Icc 0 T) := by
  let L := fractionalResolventMeasure α
  let ν := L.restrict (Ioc 0 T)
  let : IsFiniteMeasure ν := isFiniteMeasure_fractionalResolventMeasure_Ioc hα T
  let F (t : ℝ≥0) := f (min t T)
  have hF : Continuous F := hf.comp_continuous (continuous_id.min continuous_const)
    (fun t ↦ ⟨zero_le, min_le_right t T⟩)
  have hc : Continuous (fun t ↦ ∫ u in Icc 0 T, F (t - u) ∂ν) :=
    continuous_parametric_integral_of_continuous (f := fun (t u : ℝ≥0) ↦ F (t - u))
      (hF.comp (continuous_fst.sub continuous_snd)) isCompact_Icc
  refine hc.continuousOn.congr fun t ht ↦ ?_
  have hν : ν.restrict (Icc 0 T) = ν := by
    change (L.restrict (Ioc 0 T)).restrict (Icc 0 T) = L.restrict (Ioc 0 T)
    rw [Measure.restrict_restrict measurableSet_Icc, inter_eq_right.mpr Ioc_subset_Icc_self]
  change (∫ u, f (t - u) ∂L.restrict (Ioc 0 t)) = ∫ u, F (t - u) ∂ν.restrict (Icc 0 T)
  rw [hν, ← Measure.restrict_restrict_of_subset (μ := L) (Ioc_subset_Ioc_right ht.2),
    ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem (μ := L) (s := Ioc 0 T) measurableSet_Ioc] with u hu
  simp only [F, min_eq_left (tsub_le_self.trans ht.2 : t - u ≤ T)]
  by_cases hut : u ≤ t
  · have hm : u ∈ Ioc 0 t := ⟨hu.1, hut⟩
    rw [indicator_of_mem hm]
  · have hm : u ∉ Ioc 0 t := fun h ↦ hut h.2
    rw [indicator_of_notMem hm, tsub_eq_zero_of_le (le_of_not_ge hut), hzero]

/-- A fixed-time resolvent identity between continuous paths holds for all times on one
full-measure event. This upgrades a fixed-time stochastic interchange, not its integrability
hypotheses. It also covers the horizon consisting of time zero alone. -/
theorem ae_forall_eq_fractionalResolvent_path {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {α : ℝ} (hα : α < 1) {T : ℝ≥0} {f g : ℝ≥0 → Ω → ℝ}
    (hf : ∀ᵐ ω ∂μ, ContinuousOn (fun t ↦ f t ω) (Icc 0 T) ∧ f 0 ω = 0)
    (hg : ∀ᵐ ω ∂μ, ContinuousOn (fun t ↦ g t ω) (Icc 0 T))
    (hfix : ∀ t ≤ T, ∀ᵐ ω ∂μ,
      (∫ u in Ioc 0 t, f (t - u) ω ∂fractionalResolventMeasure α) = g t ω) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T,
      (∫ u in Ioc 0 t, f (t - u) ω ∂fractionalResolventMeasure α) = g t ω := by
  exact (LocalisationInMeasure.ae_forall_eq_of_continuousOn
    (hf.mono fun _ h ↦ continuousOn_fractionalResolvent_path hα h.1 h.2) hg
    fun t ht ↦ hfix t ht.2).mono fun _ h t ht ↦ h t ⟨zero_le, ht⟩

end MathFinLib.FilteredIto
