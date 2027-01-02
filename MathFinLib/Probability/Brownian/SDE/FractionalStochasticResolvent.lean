/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Brownian.SDE.FractionalResolventMeasure
public import MathFinLib.Probability.Brownian.SDE.VolterraKernel
public import MathFinLib.Probability.Brownian.Ito.StochasticFubiniIto
import MathFinLib.Probability.Analysis.FiniteMeasureCauchySchwarz
import MathFinLib.Probability.Brownian.Wiener.WienerIntegralIto
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Fixed-time recovery of a fractional Itô convolution

The first-kind fractional resolvent undoes the Volterra weighting of the Itô integrands.
The absolute integral in each time column is exactly the absolute value of the original
loading. Thus Fubini's joint integrability follows from the loading's square integrability
on the finite predictable trim. Uniform second moments of a predictable loading give a
continuous `L²` family of weighted integrands, hence Bochner integrability on the resolvent
horizon. The equation is in `L²` at a fixed time, not a process identity.

## Main definitions

* `volterraLoading`: the predictable `L²` class of a kernel-weighted loading.

## Main results

* `integral_ito_fractionalKernel_resolvent`: the outer resolvent integral of the weighted
  Itô integrals equals the unweighted Itô integral.
* `continuous_volterraLoading`: continuity of the kernel-weighted loading in predictable `L²`.
* `integral_ito_fractionalKernel_resolvent_of_lintegral_sq_le`: fixed-time recovery for
  predictable loadings with uniformly bounded second moments, for fractional order in `(1/2, 1)`.

## References

* [E. Abi Jaber, M. Larsson and S. Pulido, *Affine Volterra processes*][AbiJaberLarssonPulido2019],
  Lemma 2.6.

## Tags

Volterra equation, fractional kernel, Itô integral, stochastic Fubini, MSC 60H05
-/

@[expose] public section

noncomputable section

namespace MathFinLib.FilteredIto

open MeasureTheory Set Filter ProbabilityTheory
open MathFinLib.ItoIntegralL2 (timeMeasure)
open scoped ENNReal NNReal Topology

/-- Under the indicated Bochner integrability of the family, applying the resolvent at time
`T` to the Itô convolutions removes the fractional kernel. The representatives are zero on
future times by the zero value of the fractional kernel at truncated lag zero. -/
theorem integral_ito_fractionalKernel_resolvent {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredPreBrownian B ℱ μ) {α : ℝ} (hα : 0 < α) (hα₁ : α < 1) (T : ℝ≥0)
    (φ : ℝ≥0 → Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)) (g : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ))
    (hφ : IntegrableOn φ (Ioc 0 T) (fractionalResolventMeasure α))
    (hrep : ∀ᵐ u ∂(fractionalResolventMeasure α).restrict (Ioc 0 T),
      ⇑(φ u) =ᵐ[trimMeasureT (μ := μ) T ℱ] fun z ↦ fractionalKernel α (T - u - z.1) * g z) :
    (∫ u in Ioc 0 T, ItoIntegralCovariation.itoIsometry hB T (φ u) ∂fractionalResolventMeasure α) =
      ItoIntegralCovariation.itoIsometry hB T g := by
  let m := trimMeasureT (μ := μ) T ℱ
  let ν := (fractionalResolventMeasure α).restrict (Ioc 0 T)
  let : IsFiniteMeasure ν := isFiniteMeasure_fractionalResolventMeasure_Ioc hα₁ T
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  let ψ (u : ℝ≥0) (z : ℝ≥0 × Ω) := fractionalKernel α (T - u - z.1) * g z
  have hm : Measurable (Function.uncurry ψ) :=
    ((measurable_fractionalKernel _).comp ((measurable_const.sub measurable_fst).sub
      ((WienerIntegralIto.measurable_fst_predictable ℱ).comp measurable_snd))).mul
      ((Lp.stronglyMeasurable g).measurable.comp measurable_snd)
  have ht : ∀ᵐ z ∂m, z.1 < T := by
    have hmp := WienerIntegralIto.measurePreserving_fst_trimMeasure (μ := μ) T ℱ
    have hmap : ∀ᵐ s ∂Measure.map Prod.fst m, s < T := by
      rw [hmp.map_eq]
      exact ae_lt_timeMeasureT T
    exact ae_of_ae_map hmp.measurable.aemeasurable hmap
  have hcol : ∀ᵐ z ∂m, Integrable (fun u ↦ ψ u z) ν ∧
      (∫ u, ψ u z ∂ν) = g z ∧ (∫ u, ‖ψ u z‖ ∂ν) = ‖g z‖ := by
    filter_upwards [ht] with z hz
    obtain ⟨hi, he⟩ := integral_fractionalKernel_resolventMeasure_of_lt hα hα₁ hz
    change (∫ u, fractionalKernel α (T - u - z.1) ∂ν) = 1 at he
    refine ⟨hi.mul_const _, ?_, ?_⟩
    · simp only [ψ, integral_mul_const, he, one_mul]
    · simp only [ψ, norm_mul, Real.norm_of_nonneg (fractionalKernel_nonneg hα _),
        integral_mul_const, he, one_mul]
  have hj : StochasticFubini.JointIntegrable ψ ν m :=
    (integrable_prod_iff' hm.aestronglyMeasurable).2
      ⟨hcol.mono fun _ h ↦ h.1, ((Lp.memLp g).integrable one_le_two).norm.congr
        (hcol.mono fun _ h ↦ h.2.2.symm)⟩
  exact StochasticFubini.stochFubini_ito hB T φ hφ ψ hj hrep g
    (hcol.mono fun _ h ↦ h.2.1.symm)

section Loading

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {g : ℝ≥0 × Ω → ℝ} {M : ℝ≥0}

/-- A deterministic time weight transfers its squared energy to the predictable trim with
the uniform second moment of the loading as a bound. -/
theorem lintegral_sq_mul_loading_le {k : ℝ≥0 → ℝ} (hk : Measurable k)
    (hg : Measurable[ℱ.predictable] g)
    (hM : ∀ s ∈ Ioc 0 T, ∫⁻ ω, ‖g (s, ω)‖ₑ ^ 2 ∂μ ≤ M) :
    ∫⁻ z, ‖k z.1 * g z‖ₑ ^ 2 ∂trimMeasureT (μ := μ) T ℱ
      ≤ (M : ℝ≥0∞) * ∫⁻ s, ‖k s‖ₑ ^ 2 ∂timeMeasureT T := by
  have hm : Measurable[ℱ.predictable] (fun z ↦ ‖k z.1 * g z‖ₑ ^ 2) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact ((hk.comp (WienerIntegralIto.measurable_fst_predictable ℱ)).mul hg).eNorm.pow_const 2
  rw [trimMeasureT, lintegral_trim ℱ.predictable_le_prod hm,
    lintegral_prod _ (hm.mono ℱ.predictable_le_prod le_rfl).aemeasurable,
    ← lintegral_const_mul _ (hk.eNorm.pow_const 2)]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem (μ := timeMeasure) (s := Ioc 0 T) measurableSet_Ioc]
    with s hs
  simp only [eNorm_mul, mul_pow]
  rw [lintegral_const_mul' _ _ (by finiteness)]
  exact (mul_le_mul' le_rfl (hM s hs)).trans_eq (mul_comm _ _)

private theorem memLp_mul_loading {k : ℝ≥0 → ℝ} (hk : Measurable k)
    (hg : Measurable[ℱ.predictable] g)
    (hM : ∀ s ∈ Ioc 0 T, ∫⁻ ω, ‖g (s, ω)‖ₑ ^ 2 ∂μ ≤ M)
    (hk₂ : ∫⁻ s, ‖k s‖ₑ ^ 2 ∂timeMeasureT T ≠ ∞) :
    MemLp (fun z ↦ k z.1 * g z) 2 (trimMeasureT (μ := μ) T ℱ) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  have hm : AEStronglyMeasurable (fun z ↦ k z.1 * g z) (trimMeasureT (μ := μ) T ℱ) :=
    ((hk.comp (WienerIntegralIto.measurable_fst_predictable ℱ)).mul hg).aestronglyMeasurable
  exact (memLp_two_iff_lintegral hm).2
    (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hk₂)
      (lintegral_sq_mul_loading_le hk hg hM))

/-- A predictable loading with uniformly bounded second moments on the time band
is square integrable on the predictable trim. -/
theorem memLp_loading_of_lintegral_sq_le (hg : Measurable[ℱ.predictable] g)
    (hM : ∀ s ∈ Ioc 0 T, ∫⁻ ω, ‖g (s, ω)‖ₑ ^ 2 ∂μ ≤ M) :
    MemLp g 2 (trimMeasureT (μ := μ) T ℱ) := by
  simpa only [one_mul] using memLp_mul_loading (k := fun _ ↦ 1) measurable_const hg hM
    (by simp : ∫⁻ s, ‖(1 : ℝ)‖ₑ ^ 2 ∂timeMeasureT T ≠ ∞)

variable {K : ℝ≥0 → ℝ} {γ : ℝ}

/-- With the kernel zero at lag zero, the increment bound on the later history also bounds
the same increment on the entire time band. -/
private theorem lintegral_sq_kernel_sub_on_band_le (hK : IsVolterraKernel K γ)
    (h0 : K 0 = 0) {C : ℝ≥0∞} {s t : ℝ≥0}
    (hC : ∀ h ≤ T, ∫⁻ r in Ioc 0 h, ‖K r‖ₑ ^ 2 ∂timeMeasure ≤ C * (h : ℝ≥0∞) ^ γ ∧
      ∫⁻ r in Ioc 0 T, ‖K (r + h) - K r‖ₑ ^ 2 ∂timeMeasure ≤ C * (h : ℝ≥0∞) ^ γ)
    (hst : s ≤ t) (ht : t ≤ T) :
    ∫⁻ r, ‖K (t - r) - K (s - r)‖ₑ ^ 2 ∂timeMeasureT T
      ≤ 2 * C * ((t - s : ℝ≥0) : ℝ≥0∞) ^ γ := by
  let f (r : ℝ≥0) := ‖K (t - r) - K (s - r)‖ₑ ^ 2
  have he : (Ioc 0 t).indicator f =ᵐ[timeMeasureT T] f := by
    filter_upwards [ae_restrict_mem (μ := timeMeasure) (s := Ioc 0 T) measurableSet_Ioc]
      with r hr
    by_cases h : r ≤ t
    · have hm : r ∈ Ioc 0 t := ⟨hr.1, h⟩
      exact indicator_of_mem hm _
    · have hm : r ∉ Ioc 0 t := fun hh ↦ h hh.2
      rw [indicator_of_notMem hm]
      simp [f, tsub_eq_zero_of_le (le_of_not_ge h),
        tsub_eq_zero_of_le (hst.trans (le_of_not_ge h))]
  calc
    ∫⁻ r, f r ∂timeMeasureT T =
        ∫⁻ r, (Ioc 0 t).indicator f r ∂timeMeasureT T := lintegral_congr_ae he.symm
    _ = ∫⁻ r in Ioc 0 t, f r ∂timeMeasure := by
      rw [lintegral_indicator measurableSet_Ioc, timeMeasureT,
        Measure.restrict_restrict_of_subset (Ioc_subset_Ioc_right ht)]
    _ = ∫⁻ r in Ioc 0 t, ‖K (t - r) - (Iic s).indicator (fun v ↦ K (s - v)) r‖ₑ ^ 2
        ∂timeMeasure := by
      refine setLIntegral_congr_fun measurableSet_Ioc fun r _ ↦ ?_
      by_cases hr : r ≤ s
      · rw [indicator_of_mem (mem_Iic.2 hr)]
      · rw [indicator_of_notMem (notMem_Iic.2 (lt_of_not_ge hr))]
        simp only [f, tsub_eq_zero_of_le (le_of_not_ge hr), h0]
    _ ≤ _ := lintegral_sq_kernel_sub_le hK.measurable hC hst ht

private theorem lintegral_sq_backward_kernel_ne_top (hK : IsVolterraKernel K γ) (h0 : K 0 = 0)
    {s : ℝ≥0} (hs : s ≤ T) :
    (∫⁻ u, ‖K (s - u)‖ₑ ^ 2 ∂timeMeasureT T) ≠ ∞ := by
  obtain ⟨C, hC⟩ := hK.bound T
  have h := lintegral_sq_kernel_sub_on_band_le hK h0 hC (s := 0) (t := s) zero_le hs
  simp only [zero_tsub, h0, sub_zero, tsub_zero] at h
  have hc : (2 : ℝ≥0∞) * (C : ℝ≥0∞) ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top
    ENNReal.coe_ne_top
  exact ne_top_of_le_ne_top
    (ENNReal.mul_ne_top hc (ENNReal.rpow_ne_top_of_nonneg hK.pos.le ENNReal.coe_ne_top)) h

/-- The kernel-weighted loading is square integrable on the common predictable time band. -/
theorem memLp_volterraLoading (hK : IsVolterraKernel K γ) (h0 : K 0 = 0)
    (hg : Measurable[ℱ.predictable] g)
    (hM : ∀ s ∈ Ioc 0 T, ∫⁻ ω, ‖g (s, ω)‖ₑ ^ 2 ∂μ ≤ M) (u : ℝ≥0) :
    MemLp (fun z ↦ K (T - u - z.1) * g z) 2 (trimMeasureT (μ := μ) T ℱ) :=
  memLp_mul_loading (k := fun s ↦ K (T - u - s))
    (hK.measurable.comp (measurable_const.sub measurable_id)) hg hM
    (lintegral_sq_backward_kernel_ne_top hK h0 tsub_le_self)

/-- The canonical predictable `L²` class of the loading weighted by the backward kernel
with cutoff `T - u`. -/
def volterraLoading (hK : IsVolterraKernel K γ) (h0 : K 0 = 0)
    (hg : Measurable[ℱ.predictable] g)
    (hM : ∀ s ∈ Ioc 0 T, ∫⁻ ω, ‖g (s, ω)‖ₑ ^ 2 ∂μ ≤ M) (u : ℝ≥0) :
    Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ) :=
  (memLp_volterraLoading hK h0 hg hM u).toLp (fun z ↦ K (T - u - z.1) * g z)

theorem coeFn_volterraLoading (hK : IsVolterraKernel K γ) (h0 : K 0 = 0)
    (hg : Measurable[ℱ.predictable] g)
    (hM : ∀ s ∈ Ioc 0 T, ∫⁻ ω, ‖g (s, ω)‖ₑ ^ 2 ∂μ ≤ M) (u : ℝ≥0) :
    ⇑(volterraLoading hK h0 hg hM u) =ᵐ[trimMeasureT (μ := μ) T ℱ]
      fun z ↦ K (T - u - z.1) * g z :=
  (memLp_volterraLoading hK h0 hg hM u).coeFn_toLp

/-- The backward kernel weights vary continuously in predictable `L²`. This does not require
a countably generated predictable σ-algebra. -/
theorem continuous_volterraLoading (hK : IsVolterraKernel K γ) (h0 : K 0 = 0)
    (hg : Measurable[ℱ.predictable] g)
    (hM : ∀ s ∈ Ioc 0 T, ∫⁻ ω, ‖g (s, ω)‖ₑ ^ 2 ∂μ ≤ M) :
    Continuous (volterraLoading hK h0 hg hM) := by
  let φ := volterraLoading hK h0 hg hM
  obtain ⟨C, hC⟩ := hK.bound T
  let c : ℝ≥0∞ := (M : ℝ≥0∞) * (2 * (C : ℝ≥0∞))
  have hd (u v : ℝ≥0) (huv : T - v ≤ T - u) :
      edist (φ u) (φ v) ≤ (c * ((T - u - (T - v) : ℝ≥0) : ℝ≥0∞) ^ γ) ^ (1 / 2 : ℝ) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    let k (s : ℝ≥0) := K (T - u - s) - K (T - v - s)
    have hk : Measurable k :=
      (hK.measurable.comp (measurable_const.sub measurable_id)).sub
        (hK.measurable.comp (measurable_const.sub measurable_id))
    have he : (⇑(φ u) - ⇑(φ v)) =ᵐ[trimMeasureT (μ := μ) T ℱ] fun z ↦ k z.1 * g z := by
      filter_upwards [coeFn_volterraLoading hK h0 hg hM u, coeFn_volterraLoading hK h0 hg hM v]
        with z hu hv
      simp only [Pi.sub_apply, φ]
      rw [hu, hv]
      exact (sub_mul _ _ _).symm
    have hm : AEStronglyMeasurable (fun z ↦ k z.1 * g z) (trimMeasureT (μ := μ) T ℱ) :=
      ((hk.comp (WienerIntegralIto.measurable_fst_predictable ℱ)).mul hg).aestronglyMeasurable
    have he₂ : (∫⁻ z, ‖k z.1 * g z‖ₑ ^ (2 : ℝ) ∂trimMeasureT (μ := μ) T ℱ) =
        ∫⁻ z, ‖k z.1 * g z‖ₑ ^ (2 : ℕ) ∂trimMeasureT (μ := μ) T ℱ :=
      lintegral_congr fun _ ↦ ENNReal.rpow_two _
    rw [Lp.edist_def, eLpNorm_congr_ae he,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hm,
      show (2 : ℝ≥0∞).toReal = (2 : ℝ) by norm_num, he₂]
    refine ENNReal.rpow_le_rpow ((lintegral_sq_mul_loading_le hk hg hM).trans ?_) (by norm_num)
    have hE := lintegral_sq_kernel_sub_on_band_le hK h0 hC huv tsub_le_self
    exact (mul_le_mul' le_rfl hE).trans_eq (by simp only [c, mul_assoc])
  let d (u v : ℝ≥0) := max (T - u) (T - v) - min (T - u) (T - v)
  have hdist (u v : ℝ≥0) : edist (φ u) (φ v) ≤ (c * (d u v : ℝ≥0∞) ^ γ) ^ (1 / 2 : ℝ) := by
    rcases le_total (T - v) (T - u) with huv | huv
    · simpa only [d, max_eq_left huv, min_eq_right huv] using hd u v huv
    · simpa only [d, max_eq_right huv, min_eq_left huv, edist_comm (φ v) (φ u)] using hd v u huv
  refine continuous_iff_continuousAt.mpr fun v ↦ ?_
  change Tendsto φ (𝓝 v) (𝓝 (φ v))
  rw [tendsto_iff_edist_tendsto_0]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun _ ↦ zero_le) (fun u ↦ hdist u v)
  have hc : Continuous fun u ↦ (d u v : ℝ≥0∞) :=
    ENNReal.continuous_coe.comp (((continuous_const.sub continuous_id).max continuous_const).sub
      ((continuous_const.sub continuous_id).min continuous_const))
  have hlim : Tendsto (fun u ↦ (d u v : ℝ≥0∞)) (𝓝 v) (𝓝 0) := by
    simpa [d] using hc.tendsto v
  have hp := (ENNReal.tendsto_const_mul_rpow_nhds_zero_of_pos (c := c)
    (by dsimp [c]; finiteness) hK.pos).comp hlim
  have he : Tendsto (fun a : ℝ≥0∞ ↦ a ^ (1 / 2 : ℝ)) (𝓝 0) (𝓝 0) := by
    have h := (ENNReal.continuous_rpow_const (y := 1 / 2)).continuousAt (x := (0 : ℝ≥0∞))
    simpa only [ContinuousAt, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using h
  exact he.comp hp

/-- The normalized fractional loading is Bochner integrable on the resolvent horizon. -/
theorem integrableOn_volterraLoading_fractionalKernel {α : ℝ} (hα : 1 / 2 < α) (hα₁ : α < 1)
    (hg : Measurable[ℱ.predictable] g)
    (hM : ∀ s ∈ Ioc 0 T, ∫⁻ ω, ‖g (s, ω)‖ₑ ^ 2 ∂μ ≤ M) :
    IntegrableOn (volterraLoading (isVolterraKernel_fractionalKernel hα hα₁.le)
      (fractionalKernel_zero_of_lt_one hα₁) hg hM) (Ioc 0 T) (fractionalResolventMeasure α) :=
  (continuous_volterraLoading _ _ hg hM).continuousOn.integrableOn_of_subset_isCompact
    isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self
    ((measure_mono Ioc_subset_Icc_self).trans_lt
      (fractionalResolventMeasure_Icc_lt_top hα₁ T)).ne

/-- At a fixed time, the fractional resolvent recovers the Itô integral of a scalar
predictable loading with uniformly bounded second moments. The family of weighted integrands
is constructed from the loading itself. -/
theorem integral_ito_fractionalKernel_resolvent_of_lintegral_sq_le
    {B : ℝ≥0 → Ω → ℝ} (hB : IsFilteredPreBrownian B ℱ μ)
    {α : ℝ} (hα : 1 / 2 < α) (hα₁ : α < 1) (hg : Measurable[ℱ.predictable] g)
    (hM : ∀ s ∈ Ioc 0 T, ∫⁻ ω, ‖g (s, ω)‖ₑ ^ 2 ∂μ ≤ M) :
    (∫ u in Ioc 0 T, ItoIntegralCovariation.itoIsometry hB T
      (volterraLoading (isVolterraKernel_fractionalKernel hα hα₁.le)
        (fractionalKernel_zero_of_lt_one hα₁) hg hM u) ∂fractionalResolventMeasure α) =
      ItoIntegralCovariation.itoIsometry hB T
        ((memLp_loading_of_lintegral_sq_le hg hM).toLp g) := by
  refine integral_ito_fractionalKernel_resolvent hB (by linarith) hα₁ T _ _
    (integrableOn_volterraLoading_fractionalKernel hα hα₁ hg hM) (ae_of_all _ fun u ↦ ?_)
  filter_upwards [coeFn_volterraLoading (isVolterraKernel_fractionalKernel hα hα₁.le)
    (fractionalKernel_zero_of_lt_one hα₁) hg hM u,
    (memLp_loading_of_lintegral_sq_le hg hM).coeFn_toLp] with z hu hz
  rw [hu, hz]

end Loading

end MathFinLib.FilteredIto
