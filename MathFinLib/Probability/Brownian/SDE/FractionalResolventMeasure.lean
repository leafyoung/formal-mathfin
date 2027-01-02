/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Brownian.SDE.FractionalKernelResolvent
public import Mathlib.MeasureTheory.Measure.Stieltjes

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# The first-kind fractional resolvent as a measure

For `0 < α < 1` the complementary fractional kernel is a density for a resolvent measure.
This establishes the positive, locally finite mass, the first-kind identity against the measure,
and decreasing mass in right-shifted windows. The convolution with a positively shifted kernel
gives the increasing Stieltjes weight of the deterministic past term in the boundary argument.
These results do not give existence of a nonnegative Volterra solution.

## Main definitions

* `fractionalResolventMeasure`: the time measure with complementary fractional density.
* `fractionalShiftedMemoryWeight`, `fractionalShiftedMemoryStieltjes`: the shifted convolution
  and its Stieltjes function.

## Main results

* `fractionalResolventMeasure_Icc_lt_top`: the resolvent has finite mass on bounded intervals.
* `fractionalResolventMeasure_antitone_window`: a fixed window loses mass when shifted right.
* `isFiniteMeasure_fractionalResolventMeasure_Ioc`: on a horizon the measure is finite.
* `setIntegral_fractionalResolventMeasure`: its integrals are time integrals against the density.
* `integral_fractionalKernel_resolventMeasure`: convolution against this measure is integrable
  and gives `1` at positive times.
* `fractionalShiftedMemoryWeight_resolvent`: the weight is `1` minus the translated resolvent tail.
* `fractionalShiftedMemoryWeight_monotone`, `fractionalShiftedMemoryWeight_mem_Icc`: the weight
  increases and lies in `[0, 1]`.
* `fractionalShiftedMemory_past_nonneg`: the Stieltjes past term for a continuous nonnegative path
  is integrable and contributes a nonnegative amount.

## References

* [E. Abi Jaber, M. Larsson and S. Pulido, *Affine Volterra processes*][AbiJaberLarssonPulido2019],
  condition (3.4), Theorem 3.6 and Example 3.7.

## Tags

fractional kernel, resolvent of the first kind, convolution, MSC 45D05
-/

@[expose] public section

noncomputable section

namespace MathFinLib.FilteredIto

open MeasureTheory Set
open MathFinLib.ItoIntegralL2 (timeMeasure measurePreserving_add_left_timeMeasure)
open scoped ENNReal NNReal

/-- The time measure with density given by the complementary fractional kernel. -/
def fractionalResolventMeasure (α : ℝ) : Measure ℝ≥0 :=
  timeMeasure.withDensity fun r ↦ ENNReal.ofReal (fractionalKernel (1 - α) r)

/-- The complementary density has finite mass up to any finite time, including time zero. -/
theorem fractionalResolventMeasure_Icc_lt_top {α : ℝ} (hα₁ : α < 1) (T : ℝ≥0) :
    fractionalResolventMeasure α (Icc 0 T) < ∞ := by
  have hβ : 0 < 1 - α := sub_pos.mpr hα₁
  rw [fractionalResolventMeasure, withDensity_apply _ measurableSet_Icc,
    Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := timeMeasure)).symm]
  have he (r : ℝ≥0) :
      ‖fractionalKernel (1 - α) r‖ₑ = ENNReal.ofReal (fractionalKernel (1 - α) r) := by
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (fractionalKernel_nonneg hβ r)]
  simpa only [he] using (integrableOn_fractionalKernel hβ T).lintegral_lt_top

/-- The mass of `[s, s + h]` decreases with `s`. The density decreases away from zero, and
atomlessness permits translation using the corresponding half-open time intervals. -/
theorem fractionalResolventMeasure_antitone_window {α : ℝ} (hα : 0 < α) (hα₁ : α < 1)
    (h : ℝ≥0) : Antitone fun s : ℝ≥0 ↦ fractionalResolventMeasure α (Icc s (s + h)) := by
  let f := fun r ↦ ENNReal.ofReal (fractionalKernel (1 - α) r)
  have hfm : Measurable f := (measurable_fractionalKernel _).ennreal_ofReal
  have hmove (s : ℝ≥0) : fractionalResolventMeasure α (Icc s (s + h)) =
      ∫⁻ r in Ioc 0 h, f (s + r) ∂timeMeasure := by
    rw [fractionalResolventMeasure, withDensity_apply _ measurableSet_Icc,
      Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := timeMeasure)).symm]
    exact ((measurePreserving_add_left_timeMeasure s h).lintegral_comp hfm).symm
  intro s t hst
  change fractionalResolventMeasure α (Icc t (t + h)) ≤
    fractionalResolventMeasure α (Icc s (s + h))
  rw [hmove t, hmove s]
  refine setLIntegral_mono' measurableSet_Ioc fun r hr ↦ ENNReal.ofReal_le_ofReal ?_
  have hs : 0 < s + r := hr.1.trans_le le_add_self
  have hst' : s + r ≤ t + r := add_le_add hst le_rfl
  exact fractionalKernel_antitoneOn (sub_pos.mpr hα₁) (by linarith) hs (hs.trans_le hst') hst'

/-- The resolvent measure of a horizon `(0, t]` is finite. -/
theorem isFiniteMeasure_fractionalResolventMeasure_Ioc {α : ℝ} (hα₁ : α < 1) (t : ℝ≥0) :
    IsFiniteMeasure ((fractionalResolventMeasure α).restrict (Ioc 0 t)) := ⟨by
  rw [Measure.restrict_apply_univ]
  exact (measure_mono Ioc_subset_Icc_self).trans_lt (fractionalResolventMeasure_Icc_lt_top hα₁ t)⟩

/-- An integral against the resolvent measure is a time integral against the complementary
fractional kernel. -/
theorem setIntegral_fractionalResolventMeasure {α : ℝ} (hα₁ : α < 1) (φ : ℝ≥0 → ℝ)
    {s : Set ℝ≥0} (hs : MeasurableSet s) :
    (∫ u in s, φ u ∂fractionalResolventMeasure α) =
      ∫ u in s, fractionalKernel (1 - α) u * φ u ∂timeMeasure := by
  rw [fractionalResolventMeasure, setIntegral_withDensity_eq_setIntegral_toReal_smul
    (measurable_fractionalKernel _).ennreal_ofReal (.of_forall fun _ ↦ ENNReal.ofReal_lt_top) _ hs]
  simp only [ENNReal.toReal_ofReal (fractionalKernel_nonneg (sub_pos.mpr hα₁) _), smul_eq_mul]

/-- Below order one, the fractional kernel vanishes at the truncated lag zero. -/
theorem fractionalKernel_zero_of_lt_one {α : ℝ} (hα₁ : α < 1) :
    fractionalKernel α 0 = 0 := by
  rw [fractionalKernel, NNReal.coe_zero, Real.zero_rpow (sub_ne_zero.mpr hα₁.ne), zero_div]

/-- Convolution of the fractional kernel against its first-kind resolvent measure has value
`1` at each positive time, and the integral is finite. -/
theorem integral_fractionalKernel_resolventMeasure {α : ℝ} (hα : 0 < α) (hα₁ : α < 1)
    {t : ℝ≥0} (ht : 0 < t) :
    IntegrableOn (fun r ↦ fractionalKernel α (t - r)) (Ioc 0 t)
        (fractionalResolventMeasure α) ∧
      (∫ r in Ioc 0 t, fractionalKernel α (t - r) ∂fractionalResolventMeasure α) = 1 := by
  have hβ : 0 < 1 - α := sub_pos.mpr hα₁
  have hreal (r : ℝ≥0) :
      (ENNReal.ofReal (fractionalKernel (1 - α) r)).toReal = fractionalKernel (1 - α) r :=
    ENNReal.toReal_ofReal (fractionalKernel_nonneg hβ r)
  have hm : Measurable (fun r ↦ ENNReal.ofReal (fractionalKernel (1 - α) r)) :=
    (measurable_fractionalKernel _).ennreal_ofReal
  have hfinite : ∀ᵐ r ∂timeMeasure.restrict (Ioc 0 t),
      ENNReal.ofReal (fractionalKernel (1 - α) r) < ∞ :=
    .of_forall fun _ ↦ ENNReal.ofReal_lt_top
  constructor
  · rw [fractionalResolventMeasure, IntegrableOn, restrict_withDensity measurableSet_Ioc,
      integrable_withDensity_iff_integrable_smul' hm hfinite]
    simpa only [IntegrableOn, hreal, smul_eq_mul, mul_comm] using
      integrableOn_fractionalKernel_convolution hα hβ t
  · rw [setIntegral_fractionalResolventMeasure hα₁ _ measurableSet_Ioc]
    simpa only [mul_comm] using (integral_fractionalKernel_complement hα hα₁ ht).1

/-- The convolution against the resolvent, read in the inner variable: for `s < t`, the integral
of `u ↦ K_α (t - u - s)` over `(0, t]` is `1`, since the kernel vanishes once `u ≥ t - s`. -/
theorem integral_fractionalKernel_resolventMeasure_of_lt {α : ℝ} (hα : 0 < α) (hα₁ : α < 1)
    {s t : ℝ≥0} (hst : s < t) :
    IntegrableOn (fun u ↦ fractionalKernel α (t - u - s)) (Ioc 0 t)
      (fractionalResolventMeasure α) ∧
      (∫ u in Ioc 0 t, fractionalKernel α (t - u - s) ∂fractionalResolventMeasure α) = 1 := by
  have he : (fun u ↦ fractionalKernel α (t - u - s)) =
      fun u ↦ fractionalKernel α (t - s - u) := by
    simp only [tsub_right_comm]
  have hz : ∀ u ∈ Ioc 0 t \ Ioc 0 (t - s), fractionalKernel α (t - s - u) = 0 := fun u hu ↦ by
    rw [tsub_eq_zero_of_le (le_of_not_ge fun h ↦ hu.2 ⟨hu.1.1, h⟩),
      fractionalKernel_zero_of_lt_one hα₁]
  obtain ⟨hi, hk⟩ := integral_fractionalKernel_resolventMeasure hα hα₁ (tsub_pos_of_lt hst)
  rw [he]
  exact ⟨hi.of_forall_sdiff_eq_zero measurableSet_Ioc hz,
    (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
      (Ioc_subset_Ioc_right tsub_le_self) hz).trans hk⟩

/-- Convolve the kernel shifted by `h` with the resolvent up to time `t`. -/
def fractionalShiftedMemoryWeight (α : ℝ) (h t : ℝ≥0) : ℝ :=
  ∫ s in Icc 0 t, fractionalKernel α (t + h - s) ∂fractionalResolventMeasure α

private theorem fractionalResolventMeasure_restrict_Icc (α : ℝ) (t : ℝ≥0) :
    (fractionalResolventMeasure α).restrict (Icc 0 t) =
      (fractionalResolventMeasure α).restrict (Ioc 0 t) := by
  letI : NullSingletonClass (fractionalResolventMeasure α) := by
    unfold fractionalResolventMeasure
    infer_instance
  exact Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := fractionalResolventMeasure α)).symm

@[simp] theorem fractionalShiftedMemoryWeight_zero (α : ℝ) (h : ℝ≥0) :
    fractionalShiftedMemoryWeight α h 0 = 0 := by
  rw [fractionalShiftedMemoryWeight, fractionalResolventMeasure_restrict_Icc]
  simp

private theorem integral_fractionalResolventMeasure_translated_tail {α : ℝ}
    (hα : 0 < α) (hα₁ : α < 1) (t h : ℝ≥0) :
    IntegrableOn (fun u ↦ fractionalKernel α (h - u) * fractionalKernel (1 - α) (t + u))
        (Ioc 0 h) timeMeasure ∧
      (∫ s in Ioc t (t + h), fractionalKernel α (t + h - s) ∂fractionalResolventMeasure α) =
        ∫ u in Ioc 0 h, fractionalKernel α (h - u) * fractionalKernel (1 - α) (t + u)
          ∂timeMeasure := by
  let f (s : ℝ≥0) := fractionalKernel α (t + h - s) * fractionalKernel (1 - α) s
  have hβ : 0 < 1 - α := sub_pos.mpr hα₁
  have hi : IntegrableOn f (Ioc t (t + h)) timeMeasure :=
    (integrableOn_fractionalKernel_convolution hα hβ (t + h)).mono_set
      (Ioc_subset_Ioc_left zero_le)
  have hcomp (u : ℝ≥0) :
      f (t + u) = fractionalKernel α (h - u) * fractionalKernel (1 - α) (t + u) := by
    simp only [f, add_tsub_add_eq_tsub_left]
  have hmove := measurePreserving_add_left_timeMeasure t h
  refine ⟨?_, ?_⟩
  · have he : f ∘ (t + ·) =
        (fun u ↦ fractionalKernel α (h - u) * fractionalKernel (1 - α) (t + u)) :=
      funext hcomp
    rw [← he]
    exact hmove.integrable_comp_of_integrable hi
  · rw [setIntegral_fractionalResolventMeasure hα₁ _ measurableSet_Ioc]
    have he : MeasurableEmbedding (t + · : ℝ≥0 → ℝ≥0) :=
      (measurable_const_add t).measurableEmbedding (add_right_injective t)
    calc
      _ = ∫ s in Ioc t (t + h), f s ∂timeMeasure := by simp only [f, mul_comm]
      _ = ∫ u in Ioc 0 h, f (t + u) ∂timeMeasure := (hmove.integral_comp he f).symm
      _ = _ := by simp only [hcomp]

/-- The shifted convolution is `1` minus the tail on `(t, t+h]`, written on `(0, h]` with
the translated complementary density. Both the past integral and the translated tail are
integrable, including when `t = 0`. -/
theorem fractionalShiftedMemoryWeight_resolvent {α : ℝ} (hα : 0 < α) (hα₁ : α < 1)
    {h : ℝ≥0} (hh : 0 < h) (t : ℝ≥0) :
    IntegrableOn (fun s ↦ fractionalKernel α (t + h - s)) (Icc 0 t)
        (fractionalResolventMeasure α) ∧
      IntegrableOn (fun u ↦ fractionalKernel α (h - u) * fractionalKernel (1 - α) (t + u))
        (Ioc 0 h) timeMeasure ∧
      fractionalShiftedMemoryWeight α h t =
        1 - ∫ u in Ioc 0 h, fractionalKernel α (h - u) * fractionalKernel (1 - α) (t + u)
          ∂timeMeasure := by
  have hle : t ≤ t + h := le_self_add
  obtain ⟨hi, he⟩ := integral_fractionalKernel_resolventMeasure hα hα₁ (t := t + h)
    (zero_le.trans_lt (lt_add_of_pos_right t hh))
  have hp := hi.mono_set (Ioc_subset_Ioc_right hle)
  have ht : IntegrableOn (fun s ↦ fractionalKernel α (t + h - s)) (Ioc t (t + h))
      (fractionalResolventMeasure α) :=
    hi.mono_set (Ioc_subset_Ioc_left zero_le)
  obtain ⟨hi', he'⟩ := integral_fractionalResolventMeasure_translated_tail hα hα₁ t h
  refine ⟨?_, hi', ?_⟩
  · simpa only [IntegrableOn, fractionalResolventMeasure_restrict_Icc] using hp
  · rw [← Ioc_union_Ioc_eq_Ioc zero_le hle,
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hp ht, he'] at he
    rw [fractionalShiftedMemoryWeight, fractionalResolventMeasure_restrict_Icc]
    exact eq_sub_of_add_eq he

private theorem fractionalShiftedMemory_tail_antitone {α : ℝ} (hα : 0 < α) (hα₁ : α < 1)
    (h : ℝ≥0) {u : ℝ≥0} (hu : 0 < u) :
    Antitone fun t : ℝ≥0 ↦ fractionalKernel α (h - u) * fractionalKernel (1 - α) (t + u) := by
  intro s t hst
  have hs : 0 < s + u := hu.trans_le le_add_self
  have hst' : s + u ≤ t + u := add_le_add hst le_rfl
  exact mul_le_mul_of_nonneg_left
    (fractionalKernel_antitoneOn (sub_pos.mpr hα₁) (by linarith) hs (hs.trans_le hst') hst')
    (fractionalKernel_nonneg hα _)

/-- Later times have a smaller resolvent tail, hence a larger shifted memory weight. -/
theorem fractionalShiftedMemoryWeight_monotone {α : ℝ} (hα : 0 < α) (hα₁ : α < 1)
    {h : ℝ≥0} (hh : 0 < h) : Monotone (fractionalShiftedMemoryWeight α h) := by
  intro s t hst
  obtain ⟨_, his, hs⟩ := fractionalShiftedMemoryWeight_resolvent hα hα₁ hh s
  obtain ⟨_, hit, ht⟩ := fractionalShiftedMemoryWeight_resolvent hα hα₁ hh t
  rw [hs, ht]
  exact sub_le_sub_left (setIntegral_mono_on hit his measurableSet_Ioc fun u hu ↦
    fractionalShiftedMemory_tail_antitone hα hα₁ h hu.1 hst) 1

/-- The shifted weight is between zero and one. -/
theorem fractionalShiftedMemoryWeight_mem_Icc {α : ℝ} (hα : 0 < α) (hα₁ : α < 1)
    {h : ℝ≥0} (hh : 0 < h) (t : ℝ≥0) : fractionalShiftedMemoryWeight α h t ∈ Icc 0 1 := by
  refine ⟨integral_nonneg fun _ ↦ fractionalKernel_nonneg hα _, ?_⟩
  rw [(fractionalShiftedMemoryWeight_resolvent hα hα₁ hh t).2.2]
  exact sub_le_self _ (integral_nonneg fun _ ↦
    mul_nonneg (fractionalKernel_nonneg hα _) (fractionalKernel_nonneg (sub_pos.mpr hα₁) _))

/-- For a positive shift, the shifted weight is strictly positive at positive times. -/
theorem fractionalShiftedMemoryWeight_pos {α : ℝ} (hα : 0 < α) (hα₁ : α < 1)
    {h t : ℝ≥0} (hh : 0 < h) (ht : 0 < t) : 0 < fractionalShiftedMemoryWeight α h t := by
  have hp : 0 < fractionalResolventMeasure α (Ioc 0 t) := by
    refine pos_iff_ne_zero.2 fun hz ↦ ?_
    have he := (integral_fractionalKernel_resolventMeasure hα hα₁ ht).2
    rw [Measure.restrict_eq_zero.2 hz, integral_zero_measure] at he
    exact zero_ne_one he
  have hi := (fractionalShiftedMemoryWeight_resolvent hα hα₁ hh t).1
  rw [fractionalShiftedMemoryWeight, fractionalResolventMeasure_restrict_Icc]
  refine (integral_pos_iff_support_of_nonneg (fun _ ↦ fractionalKernel_nonneg hα _) ?_).2 ?_
  · simpa only [IntegrableOn, fractionalResolventMeasure_restrict_Icc] using hi
  · refine lt_of_lt_of_le ?_ (measure_mono fun s (hs : s ∈ Ioc 0 t) ↦ ?_)
    · rwa [Measure.restrict_apply_self]
    · have hgap : 0 < t + h - s := tsub_pos_of_lt (hs.2.trans_lt (lt_add_of_pos_right t hh))
      exact (fractionalKernel_pos hα hgap).ne'

/-- The shifted weight is continuous, also at the initial time. The unshifted complementary
density dominates all translated tails in the integral representation. -/
theorem continuous_fractionalShiftedMemoryWeight {α : ℝ} (hα : 0 < α) (hα₁ : α < 1)
    {h : ℝ≥0} (hh : 0 < h) : Continuous (fractionalShiftedMemoryWeight α h) := by
  rw [show fractionalShiftedMemoryWeight α h = (fun t ↦
      1 - ∫ u in Ioc 0 h, fractionalKernel α (h - u) * fractionalKernel (1 - α) (t + u)
        ∂timeMeasure) from
    funext fun t ↦ (fractionalShiftedMemoryWeight_resolvent hα hα₁ hh t).2.2]
  have hβ : 0 < 1 - α := sub_pos.mpr hα₁
  have hmeas : Measurable (fun u : ℝ≥0 ↦ h - u) := measurable_const.sub measurable_id
  refine continuous_const.sub (continuous_of_dominated
    (bound := fun u ↦ fractionalKernel α (h - u) * fractionalKernel (1 - α) (0 + u))
    ?_ ?_ (fractionalShiftedMemoryWeight_resolvent hα hα₁ hh 0).2.1 ?_)
  · intro t
    exact (((measurable_fractionalKernel _).comp hmeas).mul
      ((measurable_fractionalKernel _).comp (measurable_const_add t))).aestronglyMeasurable
  · intro t
    filter_upwards [ae_restrict_mem (μ := timeMeasure) (measurableSet_Ioc :
      MeasurableSet (Ioc 0 h))] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (fractionalKernel_nonneg hα _) (fractionalKernel_nonneg hβ _))]
    exact fractionalShiftedMemory_tail_antitone hα hα₁ h hu.1 (zero_le : 0 ≤ t)
  · filter_upwards [ae_restrict_mem (μ := timeMeasure) (measurableSet_Ioc :
      MeasurableSet (Ioc 0 h))] with u hu
    refine continuous_const.mul (continuous_iff_continuousAt.2 fun t ↦ ?_)
    have hc : Continuous (fun t : ℝ≥0 ↦ ((t + u : ℝ≥0) : ℝ)) :=
      continuous_subtype_val.comp (continuous_id.add continuous_const)
    have htu : 0 < t + u := hu.1.trans_le le_add_self
    unfold fractionalKernel
    have hp := Real.continuousAt_rpow_const (↑(t + u) : ℝ) (1 - α - 1)
      (Or.inl (NNReal.coe_pos.2 htu).ne')
    exact ((hp.comp_of_eq (hc.continuousAt (x := t))) rfl).div_const _

/-- The increasing, continuous shifted weight as a Stieltjes function on nonnegative time. -/
def fractionalShiftedMemoryStieltjes {α : ℝ} (hα : 0 < α) (hα₁ : α < 1)
    {h : ℝ≥0} (hh : 0 < h) : StieltjesFunction ℝ≥0 where
  toFun := fractionalShiftedMemoryWeight α h
  mono' := fractionalShiftedMemoryWeight_monotone hα hα₁ hh
  right_continuous' _ :=
    (continuous_fractionalShiftedMemoryWeight hα hα₁ hh).continuousWithinAt

/-- For a continuous nonnegative past path, the initial-value and Stieltjes terms in the
boundary argument are nonnegative in sum. The separate endpoint term vanishes since the
shifted weight is zero at time `0`. -/
theorem fractionalShiftedMemory_past_nonneg {α : ℝ} (hα : 0 < α) (hα₁ : α < 1)
    {h t : ℝ≥0} (hh : 0 < h) {x : ℝ≥0 → ℝ} (hc : ContinuousOn x (Icc 0 t))
    (hx : ∀ u ∈ Icc 0 t, 0 ≤ x u) :
    IntegrableOn (fun u ↦ x (t - u)) (Ioc 0 t)
        (fractionalShiftedMemoryStieltjes hα hα₁ hh).measure ∧
      0 ≤ (1 - fractionalShiftedMemoryWeight α h t) * x 0 +
        ∫ u in Ioc 0 t, x (t - u) ∂(fractionalShiftedMemoryStieltjes hα hα₁ hh).measure := by
  have hsub (u : ℝ≥0) : t - u ∈ Icc 0 t := ⟨zero_le, tsub_le_self⟩
  have hc' : ContinuousOn (fun u ↦ x (t - u)) (Icc 0 t) :=
    hc.comp (continuous_const.sub continuous_id).continuousOn fun u _ ↦ hsub u
  refine ⟨hc'.integrableOn_Icc.mono_set Ioc_subset_Icc_self, add_nonneg ?_ ?_⟩
  · exact mul_nonneg (sub_nonneg.mpr (fractionalShiftedMemoryWeight_mem_Icc hα hα₁ hh t).2)
      (hx 0 ⟨le_rfl, zero_le⟩)
  · exact setIntegral_nonneg measurableSet_Ioc fun u _ ↦ hx _ (hsub u)

end MathFinLib.FilteredIto
