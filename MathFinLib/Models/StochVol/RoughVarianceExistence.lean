/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.StochVol.RoughVariancePositivity
public import MathFinLib.Probability.Brownian.SDE.SquareRootVolterraLaw
public import MathFinLib.Probability.Martingales.BracketCompensator
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Existence of the rough variance

For `0 < H < 1/2`, `0 ≤ v₀` and `0 ≤ κ θ` there are a probability space, a Brownian motion and a
continuous nonnegative process on `[0, T]` that solves

`V t = v₀ + ∫₀ᵗ K (t - s) κ (θ - V s) ds + ∫₀ᵗ K (t - s) ξ √(V s) dW s`

with the fractional kernel `K` of Hurst index `H`. The solution is weak: the space and the Brownian
motion are part of the conclusion. Nothing is said about uniqueness. This is the variance equation
alone, on a fixed horizon: no log-price is constructed with it, and there is no statement on the
characteristic function or on a price. The endpoint `H = 1/2`, the square-root equation, is not
covered.

The cutoff solutions have tight laws. Along a weakly convergent subsequence the resolved process and
its square minus the bracket are martingales under the limit law, so the limit law solves the
martingale problem of the rough variance, and that problem gives back the equation.

## Main results

* `exists_isSquareRootLaw`: the martingale problem of the rough variance has a solution.
* `exists_isVolterraSolution_roughVariance`: weak existence of a nonnegative rough variance.

## References

* [E. Abi Jaber, M. Larsson and S. Pulido, *Affine Volterra processes*][AbiJaberLarssonPulido2019],
  Theorems 3.4 and 3.6, in the scalar rough Heston case only.

## Tags

rough volatility, rough Heston, stochastic Volterra equation, weak existence, MSC 60H10, MSC 45D05,
JEL G13
-/

@[expose] public section

noncomputable section

namespace MathFinLib.Heston

open MeasureTheory ProbabilityTheory Filter Set
open MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto MathFinLib.Volterra
open MathFinLib.ItoIntegralL2 (timeMeasure timeMeasure_Ioc)
open MathFinLib.ItoLocalMartingale (nullAugmentation)
open MathFinLib.BracketCompensator (bracketProcess bracketProcess_eq bracketProcess_adapted
  condExp_sq_sub_bracket)
open MathFinLib.PointwiseBracket (bracketRep)
open scoped NNReal ENNReal Topology

variable {T : ℝ≥0}

/-! ### Moments -/

/-- Along random paths whose coordinates have uniformly bounded fourth moments, the resolved
process and the bracket have uniformly bounded fourth moments. -/
private theorem exists_lintegral_resolvedPath_rpow_four_le {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {α : ℝ} (hα₁ : α < 1) (κ θ ξ : ℝ) (T : ℝ≥0)
    {M4 : ℝ≥0∞} (hM4 : M4 ≠ ∞) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ U : ι → Ω → HorizonPath T, (∀ i, Measurable (U i)) →
      (∀ i r, ∫⁻ ω, ‖U i ω r‖ₑ ^ (4 : ℝ) ∂μ ≤ M4) → ∀ i t,
        ∫⁻ ω, ‖resolvedPath α κ θ t (U i ω)‖ₑ ^ (4 : ℝ) ∂μ ≤ C ∧
          ∫⁻ ω, ‖bracketPath ξ t (U i ω)‖ₑ ^ (4 : ℝ) ∂μ ≤ C := by
  set L := fractionalResolventMeasure α
  have hLfin (t : ℝ≥0) : IsFiniteMeasure (L.restrict (Ioc 0 t)) :=
    isFiniteMeasure_fractionalResolventMeasure_Ioc hα₁ t
  have htfin (t : ℝ≥0) : IsFiniteMeasure (timeMeasure.restrict (Ioc 0 t)) := ⟨by
    rw [Measure.restrict_apply_univ, timeMeasure_Ioc]
    exact ENNReal.ofReal_lt_top⟩
  set mL : ℝ≥0∞ := L (Ioc 0 T) with hmL
  have hmLtop : mL ≠ ∞ := by
    have := hLfin T
    rw [hmL, ← Measure.restrict_apply_univ]
    exact measure_ne_top _ _
  set CF : ℝ≥0∞ := 8 * (M4 + M4)
  set CG : ℝ≥0∞ := ‖κ‖ₑ ^ (4 : ℝ) * (8 * (‖θ‖ₑ ^ (4 : ℝ) + M4))
  set CΦ : ℝ≥0∞ := 8 * (mL ^ (4 : ℝ) * CF + (T : ℝ≥0∞) ^ (4 : ℝ) * CG)
  have h8 : (8 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
  have hr4 {a : ℝ≥0∞} (ha : a ≠ ∞) : a ^ (4 : ℝ) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) ha
  have hCFtop : CF ≠ ∞ := ENNReal.mul_ne_top h8 (ENNReal.add_ne_top.2 ⟨hM4, hM4⟩)
  have hCGtop : CG ≠ ∞ := ENNReal.mul_ne_top (hr4 eNorm_ne_top)
    (ENNReal.mul_ne_top h8 (ENNReal.add_ne_top.2 ⟨hr4 eNorm_ne_top, hM4⟩))
  have hCΦtop : CΦ ≠ ∞ := ENNReal.mul_ne_top h8 (ENNReal.add_ne_top.2
    ⟨ENNReal.mul_ne_top (hr4 hmLtop) hCFtop,
      ENNReal.mul_ne_top (hr4 ENNReal.coe_ne_top) hCGtop⟩)
  have htime (t : ℝ≥0) (ht : t ≤ T) : ∫⁻ _ in Ioc 0 t, (1 : ℝ≥0∞) ∂timeMeasure ≤ T := by
    rw [setLIntegral_one, timeMeasure_Ioc, NNReal.coe_zero, sub_zero, ENNReal.ofReal_coe_nnreal]
    exact ENNReal.coe_le_coe.2 ht
  set CA : ℝ≥0∞ := (T : ℝ≥0∞) ^ (4 : ℝ) * (‖ξ ^ 2‖ₑ ^ (4 : ℝ) * M4)
  have hCAtop : CA ≠ ∞ := ENNReal.mul_ne_top (hr4 ENNReal.coe_ne_top)
    (ENNReal.mul_ne_top (hr4 eNorm_ne_top) hM4)
  refine ⟨CΦ + CA, ENNReal.add_ne_top.2 ⟨hCΦtop, hCAtop⟩, fun U hUm hU i t ↦ ?_⟩
  have hUX (s : ℝ≥0) : ∫⁻ ω, ‖horizonProcess T s (U i ω)‖ₑ ^ (4 : ℝ) ∂μ ≤ M4 := hU _ _
  have hUj : Measurable (Function.uncurry fun (s : ℝ≥0) ω ↦ ‖horizonProcess T s (U i ω)‖ₑ) :=
    (continuous_horizonProcess.measurable.comp
      (((hUm i).comp measurable_snd).prodMk measurable_fst)).eNorm
  have htT : min t T ≤ T := min_le_right _ _
  have := hLfin (min t T)
  have := htfin (min t T)
  constructor
  · refine le_trans ?_ (le_self_add : CΦ ≤ CΦ + CA)
    let F (u : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
      ‖horizonProcess T (min t T - u) (U i ω)‖ₑ + ‖horizonProcess T 0 (U i ω)‖ₑ
    let G (s : ℝ≥0) (ω : Ω) : ℝ≥0∞ := ‖κ‖ₑ * (‖θ‖ₑ + ‖horizonProcess T s (U i ω)‖ₑ)
    have hFm : Measurable (Function.uncurry F) :=
      ((hUj).comp ((measurable_const.sub measurable_fst).prodMk measurable_snd)).add
        ((hUj).comp (measurable_const.prodMk measurable_snd))
    have hF4 (u : ℝ≥0) : ∫⁻ ω, F u ω ^ (4 : ℝ) ∂μ ≤ CF := by
      refine (lintegral_mono fun ω ↦ rpow_four_add_le _ _).trans ?_
      have hm : Measurable fun ω ↦ ‖horizonProcess T (min t T - u) (U i ω)‖ₑ ^ (4 : ℝ) :=
        ((hUj).comp (measurable_prodMk_left (x := min t T - u))).pow_const _
      rw [lintegral_const_mul' _ _ h8, lintegral_add_left hm]
      exact mul_le_mul' le_rfl (add_le_add (hUX _) (hUX _))
    have hpt (ω : Ω) : ‖resolvedPath α κ θ t (U i ω)‖ₑ ≤
        (∫⁻ u in Ioc 0 (min t T), 1 * F u ω ∂L)
          + ∫⁻ s in Ioc 0 (min t T), 1 * G s ω ∂timeMeasure := by
      simp only [one_mul]
      refine eNorm_sub_le.trans (add_le_add ?_ ?_)
      · exact (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun u ↦ eNorm_sub_le)
      · refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun s ↦ ?_)
        simp only [G, eNorm_mul]
        exact mul_le_mul' le_rfl eNorm_sub_le
    refine (lintegral_mono fun ω ↦ (ENNReal.rpow_le_rpow (hpt ω) (by norm_num)).trans
      (rpow_four_add_le _ _)).trans ?_
    have hm1 : Measurable fun ω ↦ (∫⁻ u in Ioc 0 (min t T), 1 * F u ω ∂L) ^ (4 : ℝ) := by
      simp only [one_mul]
      exact (hFm.comp measurable_swap).lintegral_prod_right'.pow_const _
    rw [lintegral_const_mul' _ _ h8, lintegral_add_left hm1]
    refine mul_le_mul' le_rfl (add_le_add ?_ ?_)
    · refine (lintegral_rpow_lintegral_mul_le measurable_const hFm (by norm_num : (1 : ℝ) ≤ 4)
        (ae_of_all _ hF4)).trans ?_
      refine mul_le_mul' (ENNReal.rpow_le_rpow ?_ (by norm_num)) le_rfl
      rw [setLIntegral_one]
      exact measure_mono (Ioc_subset_Ioc_right htT)
    · refine (lintegral_rpow_four_drift_le κ θ (V := fun s ω ↦ horizonProcess T s (U i ω))
        (continuous_horizonProcess.measurable.comp
          (((hUm i).comp measurable_snd).prodMk measurable_fst)) hUX measurable_const _).trans ?_
      exact mul_le_mul' (ENNReal.rpow_le_rpow (htime (min t T) htT) (by norm_num)) le_rfl
  · refine le_trans ?_ (le_add_self : CA ≤ CΦ + CA)
    let G (s : ℝ≥0) (ω : Ω) : ℝ≥0∞ := ‖ξ ^ 2‖ₑ * ‖horizonProcess T s (U i ω)‖ₑ
    have hGm : Measurable (Function.uncurry G) := (hUj).const_mul _
    have hG4 (s : ℝ≥0) : ∫⁻ ω, G s ω ^ (4 : ℝ) ∂μ ≤ ‖ξ ^ 2‖ₑ ^ (4 : ℝ) * M4 := by
      simp only [G, ENNReal.mul_rpow_of_nonneg _ _ (show (0 : ℝ) ≤ 4 by norm_num)]
      rw [lintegral_const_mul' _ _ (hr4 eNorm_ne_top)]
      exact mul_le_mul' le_rfl (hUX s)
    have hpt (ω : Ω) : ‖bracketPath ξ t (U i ω)‖ₑ ≤
        ∫⁻ s in Ioc 0 (min t T), 1 * G s ω ∂timeMeasure := by
      simp only [one_mul]
      refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun s ↦ ?_)
      simp only [G, eNorm_mul]
      refine mul_le_mul' le_rfl (eNorm_le_iff_norm_le.2 ?_)
      rw [Real.norm_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
      exact max_le (le_abs_self _) (abs_nonneg _)
    refine (lintegral_mono fun ω ↦ ENNReal.rpow_le_rpow (hpt ω) (by norm_num)).trans ?_
    refine (lintegral_rpow_lintegral_mul_le measurable_const hGm (by norm_num : (1 : ℝ) ≤ 4)
        (ae_of_all _ hG4)).trans ?_
    exact mul_le_mul' (ENNReal.rpow_le_rpow (htime (min t T) htT) (by norm_num)) le_rfl

/-! ### The cutoff equations -/

/-- **The drift error.** Let the nonnegative path `x` solve the resolved cutoff equation with noise
term `n` at `t`, and let `w` be `x` read on `[0, T]`. Then the resolved process of `w` is within
`|κ| T δ` of `n`. -/
private theorem abs_resolvedPath_sub_le {α κ θ δ n : ℝ} {T t : ℝ≥0} {x : ℝ≥0 → ℝ}
    {w : HorizonPath T} (hx : Continuous x) (h0 : ∀ s ≤ T, 0 ≤ x s)
    (hw : ∀ s, horizonProcess T s w = x (min s T)) (hδ : 0 ≤ δ) (ht : t ≤ T)
    (h : ∫ u in Ioc 0 t, (x (t - u) - x 0) ∂fractionalResolventMeasure α =
      (∫ s in Ioc 0 t, roughVarianceDriftApprox κ θ δ (x s) ∂timeMeasure) + n) :
    |resolvedPath α κ θ t w - n| ≤ |κ| * T * δ := by
  have : IsFiniteMeasure (timeMeasure.restrict (Ioc 0 t)) := ⟨by
    rw [Measure.restrict_apply_univ, timeMeasure_Ioc]
    exact ENNReal.ofReal_lt_top⟩
  have hint {f : ℝ≥0 → ℝ} (hf : Continuous f) : IntegrableOn f (Ioc 0 t) timeMeasure :=
    (hf.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hdi : IntegrableOn (fun s ↦ roughVarianceDriftApprox κ θ δ (x s)) (Ioc 0 t) timeMeasure :=
    hint ((lipschitzWith_roughVarianceDriftApprox κ θ δ).continuous.comp hx)
  have hli : IntegrableOn (fun s ↦ κ * (θ - x s)) (Ioc 0 t) timeMeasure :=
    hint (continuous_const.mul (continuous_const.sub hx))
  have hL1 : (∫ u in Ioc 0 t, (horizonProcess T (t - u) w - horizonProcess T 0 w)
      ∂fractionalResolventMeasure α) =
        ∫ u in Ioc 0 t, (x (t - u) - x 0) ∂fractionalResolventMeasure α := by
    refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
    simp only [hw, min_eq_left (tsub_le_self.trans ht : t - u ≤ T), min_eq_left zero_le]
  have hL2 : (∫ s in Ioc 0 t, κ * (θ - horizonProcess T s w) ∂timeMeasure) =
      ∫ s in Ioc 0 t, κ * (θ - x s) ∂timeMeasure := by
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    simp only [hw, min_eq_left (hs.2.trans ht)]
  have he : resolvedPath α κ θ t w - n =
      ∫ s in Ioc 0 t, (roughVarianceDriftApprox κ θ δ (x s) - κ * (θ - x s)) ∂timeMeasure := by
    rw [integral_sub hdi hli]
    simp only [resolvedPath, min_eq_left ht]
    rw [hL1, hL2, h]
    ring
  have hb : ∀ᵐ s ∂timeMeasure.restrict (Ioc 0 t),
      ‖roughVarianceDriftApprox κ θ δ (x s) - κ * (θ - x s)‖ ≤ |κ| * δ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have h := roughVarianceDriftApprox_error κ θ (x s) hδ
    rwa [max_eq_left (h0 s (hs.2.trans ht)), ← Real.norm_eq_abs] at h
  have h := norm_integral_le_of_norm_le_const hb
  rw [Measure.real, Measure.restrict_apply_univ, timeMeasure_Ioc, NNReal.coe_zero, sub_zero,
    ENNReal.toReal_ofReal t.coe_nonneg, ← he, Real.norm_eq_abs] at h
  refine h.trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 ht) (abs_nonneg _)) hδ

/-- **The bracket error.** For a cutoff `δ ≤ 1` and a nonnegative path `x` read as `w` on `[0, T]`,
the integral of the squared cutoff diffusion is within `√δ ∫₀ᵀ ξ² (2 + |x|)` of the bracket. -/
private theorem abs_setIntegral_sq_sub_bracketPath_le {ξ δ : ℝ} {T t : ℝ≥0} {x : ℝ≥0 → ℝ}
    {w : HorizonPath T} (hx : Continuous x) (h0 : ∀ s ≤ T, 0 ≤ x s)
    (hw : ∀ s, horizonProcess T s w = x (min s T)) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (ht : t ≤ T) :
    |(∫ s in Ioc 0 t, roughVarianceDiffusionApprox ξ δ (x s) ^ 2 ∂timeMeasure)
        - bracketPath ξ t w| ≤
      Real.sqrt δ * ∫ s in Ioc 0 T, ξ ^ 2 * (2 + |x s|) ∂timeMeasure := by
  have hμle : timeMeasure.restrict (Ioc 0 t) ≤ timeMeasure.restrict (Ioc 0 T) :=
    Measure.restrict_mono_set _ (Ioc_subset_Ioc_right ht)
  have hci {f : ℝ≥0 → ℝ} (hf : Continuous f) : Integrable f (timeMeasure.restrict (Ioc 0 T)) :=
    (hf.continuousOn.integrableOn_compact (isCompact_Icc (a := 0) (b := T))).mono_set
      Ioc_subset_Icc_self
  have hA : bracketPath ξ t w = ∫ s in Ioc 0 t, ξ ^ 2 * x s ∂timeMeasure := by
    unfold bracketPath
    rw [min_eq_left ht]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    simp only [hw, min_eq_left (hs.2.trans ht)]
    rw [max_eq_left (h0 s (hs.2.trans ht))]
  have h1 : Integrable (fun s ↦ roughVarianceDiffusionApprox ξ δ (x s) ^ 2)
      (timeMeasure.restrict (Ioc 0 t)) :=
    (hci (((lipschitzWith_roughVarianceDiffusionApprox ξ hδ).continuous.comp hx).pow 2)
      ).mono_measure hμle
  have h2 : Integrable (fun s ↦ ξ ^ 2 * x s) (timeMeasure.restrict (Ioc 0 t)) :=
    (hci (continuous_const.mul hx)).mono_measure hμle
  have hg : Integrable (fun s ↦ Real.sqrt δ * (ξ ^ 2 * (2 + |x s|)))
      (timeMeasure.restrict (Ioc 0 T)) :=
    hci (continuous_const.mul (continuous_const.mul (continuous_const.add hx.abs)))
  have hb : ∀ᵐ s ∂timeMeasure.restrict (Ioc 0 t),
      ‖roughVarianceDiffusionApprox ξ δ (x s) ^ 2 - ξ ^ 2 * x s‖ ≤
        Real.sqrt δ * (ξ ^ 2 * (2 + |x s|)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hxs := h0 s (hs.2.trans ht)
    rw [Real.norm_eq_abs, abs_of_nonneg hxs]
    exact (roughVarianceDiffusionApprox_sq_error ξ hδ.le hδ1 hxs).trans_eq (by ring)
  rw [hA, ← integral_sub h1 h2, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hg.mono_measure hμle) hb).trans ?_
  rw [← integral_const_mul]
  exact integral_mono_measure hμle (ae_of_all _ fun s ↦ by positivity) hg

/-- The time integral `∫₀ᵀ ξ² (2 + |X s|) ds` is integrable with mean at most `ξ² T (3 + M4)`
when the fourth moments of `X` are at most `M4`. -/
private theorem integrable_setIntegral_affine {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {ξ : ℝ} {T : ℝ≥0} {X : ℝ≥0 → Ω → Unit → ℝ}
    (hXj : Measurable (Function.uncurry fun s ω ↦ X s ω ())) {M4 : ℝ≥0∞} (hM4 : M4 ≠ ∞)
    (h4 : ∀ t ≤ T, ∫⁻ ω, ‖X t ω ()‖ₑ ^ (4 : ℝ) ∂Q ≤ M4) :
    Integrable (fun ω ↦ ∫ s in Ioc 0 T, ξ ^ 2 * (2 + |X s ω ()|) ∂timeMeasure) Q ∧
      ∫ ω, (∫ s in Ioc 0 T, ξ ^ 2 * (2 + |X s ω ()|) ∂timeMeasure) ∂Q
        ≤ ξ ^ 2 * (T * (3 + M4.toReal)) := by
  let μT := timeMeasure.restrict (Ioc 0 T)
  have : IsFiniteMeasure μT := ⟨by
    rw [Measure.restrict_apply_univ, timeMeasure_Ioc]
    exact ENNReal.ofReal_lt_top⟩
  have hμT : μT.real univ = (T : ℝ) := by
    rw [Measure.real, Measure.restrict_apply_univ, timeMeasure_Ioc, NNReal.coe_zero, sub_zero,
      ENNReal.toReal_ofReal T.coe_nonneg]
  have hXmeas (s : ℝ≥0) : Measurable fun ω ↦ X s ω () := hXj.comp measurable_prodMk_left
  let W (ω : Ω) : ℝ := ∫ s, ξ ^ 2 * (2 + |X s ω ()|) ∂μT
  have hXi : Integrable (fun p : ℝ≥0 × Ω ↦ |X p.1 p.2 ()|) (μT.prod Q) := by
    refine ⟨hXj.abs.aestronglyMeasurable, ?_⟩
    change ∫⁻ p, ‖|X p.1 p.2 ()|‖ₑ ∂(μT.prod Q) < ∞
    have hm : Measurable fun p : ℝ≥0 × Ω ↦ ‖|X p.1 p.2 ()|‖ₑ := hXj.abs.eNorm
    rw [lintegral_prod _ hm.aemeasurable]
    have hb : ∫⁻ s, ∫⁻ ω, ‖|X s ω ()|‖ₑ ∂Q ∂μT ≤ ∫⁻ _, (1 + M4) ∂μT := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      simpa only [Real.eNorm_abs, pow_one] using
        lintegral_pow_le_one_add (m := 1) (by norm_num) (h4 s hs.2)
    refine hb.trans_lt ?_
    rw [lintegral_const]
    exact ENNReal.mul_lt_top (ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, hM4.lt_top⟩)
      (measure_lt_top _ _)
  have hfi : Integrable (fun p : ℝ≥0 × Ω ↦ ξ ^ 2 * (2 + |X p.1 p.2 ()|)) (μT.prod Q) :=
    ((integrable_const 2).add hXi).const_mul _
  have hWi : Integrable W Q := hfi.integral_prod_right
  have hXs (s : ℝ≥0) (hs : s ≤ T) : Integrable (fun ω ↦ |X s ω ()|) Q ∧
      ∫ ω, |X s ω ()| ∂Q ≤ 1 + M4.toReal := by
    have hb : ∫⁻ ω, ‖|X s ω ()|‖ₑ ∂Q ≤ 1 + M4 := by
      simpa only [Real.eNorm_abs, pow_one] using
        lintegral_pow_le_one_add (m := 1) (by norm_num) (h4 s hs)
    have hfin : 1 + M4 ≠ ∞ := ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hM4⟩
    refine ⟨⟨(hXmeas s).abs.aestronglyMeasurable, hb.trans_lt hfin.lt_top⟩, ?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ abs_nonneg _)
      (hXmeas s).abs.aestronglyMeasurable]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    rw [ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg, ENNReal.ofReal_one,
      ENNReal.ofReal_toReal hM4]
    refine (lintegral_mono fun ω ↦ ?_).trans hb
    rw [Real.eNorm_eq_ofReal (abs_nonneg _)]
  refine ⟨hWi, ?_⟩
  change ∫ ω, W ω ∂Q ≤ _
  have hsw : ∫ ω, W ω ∂Q = ∫ s, ∫ ω, ξ ^ 2 * (2 + |X s ω ()|) ∂Q ∂μT :=
    (integral_integral_swap hfi).symm
  rw [hsw]
  have hb : ∀ᵐ s ∂μT, (∫ ω, ξ ^ 2 * (2 + |X s ω ()|) ∂Q) ≤ ξ ^ 2 * (3 + M4.toReal) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    obtain ⟨hi, hle⟩ := hXs s hs.2
    rw [integral_const_mul, integral_add (integrable_const 2) hi, integral_const,
      probReal_univ, one_smul]
    exact mul_le_mul_of_nonneg_left (by linarith only [hle]) (sq_nonneg _)
  refine (integral_mono_ae hfi.integral_prod_left (integrable_const _) hb).trans_eq ?_
  rw [integral_const, hμT, smul_eq_mul]
  ring

/-- For a solution of the cutoff equation with fourth moments at most `M4`, read as a random path:
its paths are nonnegative and start at `v₀`, and the resolved process and its square minus the
bracket are within `K √δ` in `L¹` of processes with the martingale property up to `T`. The constant
`K` does not depend on the cutoff `δ ≤ 1` or on the solution. -/
private theorem exists_roughVarianceApprox_martingale_error {Ω : Type} [mΩ : MeasurableSpace Ω]
    {Q : Measure Ω} [IsProbabilityMeasure Q] {𝓕 : Filtration ℝ≥0 mΩ} {B : Unit → ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianFamily B (nullAugmentation 𝓕 Q) Q) (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    {H κ θ ξ v₀ : ℝ} (hH : 0 < H) (hH₂ : H < 1 / 2) (hv₀ : 0 ≤ v₀) (hκθ : 0 ≤ κ * θ) (T : ℝ≥0)
    {M4 : ℝ≥0∞} (hM4 : M4 ≠ ∞) :
    ∃ K : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ X : ℝ≥0 → Ω → Unit → ℝ,
      IsVolterraSolution hB
        (convCoeff (roughVarianceKernel H) (fun _ x _ ↦ roughVarianceDriftApprox κ θ δ (x ())))
        (convCoeff (roughVarianceKernel H)
          (fun _ x _ _ ↦ roughVarianceDiffusionApprox ξ δ (x ())))
        T (fun _ _ _ ↦ v₀) X →
      (∀ᵐ ω ∂Q, X 0 ω () = v₀) → (∀ t ≤ T, ∫⁻ ω, ‖X t ω ()‖ₑ ^ (4 : ℝ) ∂Q ≤ M4) →
      ∀ U : Ω → HorizonPath T, (∀ ω r, U ω r = X r ω ()) → Measurable U →
        (∀ᵐ ω ∂Q, (∀ r, 0 ≤ U ω r) ∧ horizonProcess T 0 (U ω) = v₀) ∧
        ∃ M N : ℝ≥0 → Ω → ℝ,
          (∀ s t, s ≤ t → t ≤ T → Q[M t | nullAugmentation 𝓕 Q s] =ᵐ[Q] M s) ∧
          (∀ s t, s ≤ t → t ≤ T → Q[N t | nullAugmentation 𝓕 Q s] =ᵐ[Q] N s) ∧
          ∀ t ≤ T, Integrable (M t) Q ∧ Integrable (N t) Q ∧
            ∫ ω, |resolvedPath (H + 1 / 2) κ θ t (U ω) - M t ω| ∂Q ≤ K * Real.sqrt δ ∧
            ∫ ω, |resolvedPath (H + 1 / 2) κ θ t (U ω) ^ 2 - bracketPath ξ t (U ω) - N t ω| ∂Q
              ≤ K * Real.sqrt δ := by
  have hα : 1 / 2 < H + 1 / 2 := by linarith only [hH]
  have hα₁ : H + 1 / 2 < 1 := by linarith only [hH₂]
  set L := fractionalResolventMeasure (H + 1 / 2)
  have htfin (t : ℝ≥0) : IsFiniteMeasure (timeMeasure.restrict (Ioc 0 t)) := ⟨by
    rw [Measure.restrict_apply_univ, timeMeasure_Ioc]
    exact ENNReal.ofReal_lt_top⟩
  obtain ⟨CΦ, hCΦtop, hmom⟩ := exists_lintegral_resolvedPath_rpow_four_le (Ω := Ω)
    (ι := {U : Ω → HorizonPath T // Measurable U ∧
      ∀ r, ∫⁻ ω, ‖U ω r‖ₑ ^ (4 : ℝ) ∂Q ≤ M4}) (μ := Q) hα₁ κ θ ξ T hM4
  set c : ℝ := |κ| * T with hc
  have hc0 : 0 ≤ c := mul_nonneg (abs_nonneg _) T.coe_nonneg
  set KW : ℝ := ξ ^ 2 * (T * (3 + M4.toReal))
  set KΦ : ℝ := (1 + CΦ).toReal
  refine ⟨max c (2 * c * KΦ + 3 * c ^ 2 + KW),
    fun δ hδ hδ1 X hX hX0 h4 U hU hUm ↦ ?_⟩
  have hXadm (s : ℝ≥0) : Measurable[(nullAugmentation 𝓕 Q) s] fun ω ↦ X s ω () :=
    (measurable_pi_apply _).comp (hX.adapted s).measurable
  have hXmeas (s : ℝ≥0) : Measurable fun ω ↦ X s ω () :=
    (hXadm s).mono ((nullAugmentation 𝓕 Q).le s) le_rfl
  have hXc (ω : Ω) : Continuous fun s ↦ X s ω () := (continuous_apply _).comp (hX.continuous ω)
  have hXj : Measurable (Function.uncurry fun s ω ↦ X s ω ()) :=
    measurable_uncurry_of_continuous_of_measurable hXc hXmeas
  have hUe (ω : Ω) (s : ℝ≥0) : horizonProcess T s (U ω) = X (min s T) ω () := by
    exact hU _ _
  have hUX (r : Icc (0 : ℝ≥0) T) : ∫⁻ ω, ‖U ω r‖ₑ ^ (4 : ℝ) ∂Q ≤ M4 := by
    simp only [hU]
    exact h4 _ r.2.2
  have hΦ4 (t : ℝ≥0) : ∫⁻ ω, ‖resolvedPath (H + 1 / 2) κ θ t (U ω)‖ₑ ^ (4 : ℝ) ∂Q ≤ CΦ :=
    (hmom (fun i ↦ i.1) (fun i ↦ i.2.1) (fun i ↦ i.2.2) ⟨U, hUm, hUX⟩ t).1
  have hA4 (t : ℝ≥0) : ∫⁻ ω, ‖bracketPath ξ t (U ω)‖ₑ ^ (4 : ℝ) ∂Q ≤ CΦ :=
    (hmom (fun i ↦ i.1) (fun i ↦ i.2.1) (fun i ↦ i.2.2) ⟨U, hUm, hUX⟩ t).2
  let σ (s : ℝ≥0) (ω : Ω) := roughVarianceDiffusionApprox ξ δ (X s ω ())
  have hσM (s : ℝ≥0) (hs : s ≤ T) : ∫⁻ ω, ‖σ s ω‖ₑ ^ 2 ∂Q ≤ ‖ξ‖ₑ ^ 2 * (1 + M4) := by
    refine (lintegral_mono fun ω ↦
      roughVarianceDiffusionApprox_eNorm_sq_le ξ (X s ω ()) hδ.le).trans ?_
    rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top eNorm_ne_top),
      lintegral_add_left measurable_const, lintegral_one, measure_univ]
    exact mul_le_mul' le_rfl (add_le_add le_rfl (h4 s hs))
  have hMσ : ‖ξ‖ₑ ^ 2 * (1 + M4) ≠ ∞ := ENNReal.mul_ne_top (ENNReal.pow_ne_top eNorm_ne_top)
    (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hM4⟩)
  have hσp : PathwiseSquareIntegrable (nullAugmentation 𝓕 Q) T σ :=
    PathwiseSquareIntegrable.ofContinuous
      (fun s ↦ (lipschitzWith_roughVarianceDiffusionApprox ξ hδ).continuous.comp_stronglyMeasurable
        (hXadm s).stronglyMeasurable)
      fun ω ↦ (lipschitzWith_roughVarianceDiffusionApprox ξ hδ).continuous.comp (hXc ω)
  have hXsq (s : ℝ≥0) (hs : s ≤ T) :
      ∫⁻ ω, ‖X s ω ()‖ₑ ^ 2 ∂Q ≤ ((1 + M4).toNNReal : ℝ≥0∞) := by
    rw [ENNReal.coe_toNNReal (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hM4⟩)]
    exact lintegral_pow_le_one_add (by norm_num) (h4 s hs)
  have hdec :
      ∀ᵐ ω ∂Q, (∀ t ≤ T, ∫ u in Ioc 0 t, (X (t - u) ω () - v₀) ∂L =
          (∫ s in Ioc 0 t, roughVarianceDriftApprox κ θ δ (X s ω ()) ∂timeMeasure) +
            localItoMod (hB.filtered ()) hσp t ω) ∧
        (∀ t ≤ T, 0 ≤ X t ω ()) ∧ X 0 ω () = v₀ := by
    filter_upwards [roughVarianceApprox_deconvolution hB hBc hH hH₂ hδ hX
        hXsq hσp,
      roughVarianceApprox_nonneg hB hBc hH hH₂ hδ hv₀ hκθ hX hXsq,
      hX0] with ω h1 h2 h3
    exact ⟨h1, h2, h3⟩
  -- the Itô term in `L²`
  have hσm : Measurable[(nullAugmentation 𝓕 Q).predictable] (Function.uncurry σ) :=
    hσp.predictable.measurable
  have hσM' : ∀ s ∈ Ioc 0 T, ∫⁻ ω, ‖Function.uncurry σ (s, ω)‖ₑ ^ 2 ∂Q ≤
      ((‖ξ‖ₑ ^ 2 * (1 + M4)).toNNReal : ℝ≥0∞) := fun s hs ↦ by
    rw [ENNReal.coe_toNNReal hMσ]
    exact hσM s hs.2
  have hmem := memLp_loading_of_lintegral_sq_le hσm hσM'
  let φσ : Lp ℝ 2 (trimMeasureT (μ := Q) T (nullAugmentation 𝓕 Q)) :=
    hmem.toLp _
  let I (t : ℝ≥0) (ω : Ω) : ℝ :=
    itoProcessCLM (hB.filtered ()) T t φσ ω
  have hI (t : ℝ≥0) (ht : t ≤ T) :
      localItoMod (hB.filtered ()) hσp t =ᵐ[Q] I t :=
    localItoMod_ae_eq_itoProcessCLM (hB.filtered ()) (hBc ()) hσp hmem ht
  have hI2 (t : ℝ≥0) : MemLp (I t) 2 Q := Lp.memLp _
  let br (t : ℝ≥0) (ω : Ω) : ℝ :=
    bracketProcess (μ := Q) T φσ t ω
  have hφσ : ∀ᵐ ω ∂Q, ∀ᵐ s ∂timeMeasureT T, (φσ : ℝ≥0 × Ω → ℝ) (s, ω) = σ s ω :=
    ae_ae_of_ae_trimMeasureT hmem.coeFn_toLp
  let e (t : ℝ≥0) (ω : Ω) : ℝ :=
    ∫ s in Ioc 0 t, (roughVarianceDriftApprox κ θ δ (X s ω ())
      - κ * (θ - X s ω ())) ∂timeMeasure
  have hΦU (t : ℝ≥0) (ht : t ≤ T) :
      ∀ᵐ ω ∂Q, |resolvedPath (H + 1 / 2) κ θ t (U ω) - I t ω| ≤ c * δ := by
    filter_upwards [hdec, hI t ht] with ω ⟨h1, h2, h3⟩ h4'
    refine abs_resolvedPath_sub_le (hXc ω) h2 (hUe ω) hδ.le ht ?_
    rw [h3, h1 t ht, h4']
  have hW :
      ∃ W : Ω → ℝ, Integrable W Q ∧ ∫ ω, W ω ∂Q ≤ ξ ^ 2 * (T * (3 + M4.toReal)) ∧
        ∀ᵐ ω ∂Q, ∀ t ≤ T, |br t ω - bracketPath ξ t (U ω)| ≤ Real.sqrt δ * W ω := by
    obtain ⟨hWi, hWle⟩ := integrable_setIntegral_affine (ξ := ξ) (T := T) hXj hM4 h4
    refine ⟨_, hWi, hWle, ?_⟩
    filter_upwards [hdec, hφσ] with ω h h3
    intro t ht
    have hbr : br t ω = ∫ s in Ioc 0 t, σ s ω ^ 2 ∂timeMeasure := by
      simp only [br]
      rw [bracketProcess_eq (μ := Q) T φσ ht, bracketRep]
      refine integral_congr_ae ?_
      filter_upwards [ae_mono (Measure.restrict_mono_set _ (Ioc_subset_Ioc_right ht)) h3] with s hs
      rw [hs]
    rw [hbr]
    exact abs_setIntegral_sq_sub_bracketPath_le (hXc ω) h.2.1 (hUe ω) hδ hδ1 ht
  have hδc : c * δ ≤ c * Real.sqrt δ := by
    refine mul_le_mul_of_nonneg_left ?_ hc0
    have h := Real.sq_sqrt hδ.le
    nlinarith only [h, Real.sqrt_le_one.2 hδ1, Real.sqrt_nonneg δ]
  have h1CΦ : 1 + CΦ ≠ ∞ := ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hCΦtop⟩
  have hint {f : Ω → ℝ} (hf : AEStronglyMeasurable f Q)
      (h : ∫⁻ ω, ‖f ω‖ₑ ^ (4 : ℝ) ∂Q ≤ CΦ) : Integrable f Q ∧ ∫ ω, |f ω| ∂Q ≤ KΦ := by
    have hb : ∫⁻ ω, ‖f ω‖ₑ ∂Q ≤ 1 + CΦ := by
      simpa only [pow_one] using lintegral_pow_le_one_add (m := 1) (by norm_num) h
    refine ⟨⟨hf, hb.trans_lt h1CΦ.lt_top⟩, ?_⟩
    simp only [← Real.norm_eq_abs]
    rw [integral_norm_eq_lintegral_eNorm hf]
    exact ENNReal.toReal_mono h1CΦ hb
  have hΦi (t : ℝ≥0) := hint (f := fun ω ↦ resolvedPath (H + 1 / 2) κ θ t (U ω))
    ((continuous_resolvedPath hα₁ t).comp_aestronglyMeasurable hUm.aestronglyMeasurable) (hΦ4 t)
  have hAi (t : ℝ≥0) := (hint (f := fun ω ↦ bracketPath ξ t (U ω))
    ((continuous_bracketPath t).comp_aestronglyMeasurable hUm.aestronglyMeasurable) (hA4 t)).1
  obtain ⟨W, hWi, hWle, hWb⟩ := hW
  have hbri (t : ℝ≥0) (ht : t ≤ T) : Integrable (br t) Q := by
    have hdiff : Integrable (fun ω ↦ br t ω - bracketPath ξ t (U ω)) Q := by
      refine (hWi.const_mul (Real.sqrt δ)).mono' ?_ ?_
      · have hbm : AEStronglyMeasurable (br t) Q :=
          ((bracketProcess_adapted (μ := Q) T φσ t).mono
            ((nullAugmentation 𝓕 Q).le t) le_rfl).aestronglyMeasurable
        exact hbm.sub (hAi t).1
      · filter_upwards [hWb] with ω h
        rw [Real.norm_eq_abs]
        exact h t ht
    have he : br t = fun ω ↦ (br t ω - bracketPath ξ t (U ω)) + bracketPath ξ t (U ω) :=
      funext fun ω ↦ (sub_add_cancel _ _).symm
    rw [he]
    exact hdiff.add (hAi t)
  have hpaths : ∀ᵐ ω ∂Q, (∀ r, 0 ≤ U ω r) ∧ horizonProcess T 0 (U ω) = v₀ := by
    filter_upwards [hdec] with ω h
    refine ⟨fun r ↦ ?_, ?_⟩
    · rw [hU]
      exact h.2.1 _ r.2.2
    · rw [hUe, min_eq_left zero_le]
      exact h.2.2
  refine ⟨hpaths, I, fun t ω ↦ I t ω ^ 2 - br t ω,
    fun s t hst _ ↦ itoIntegralProcessGen_isMartingale (hB.filtered ()) T φσ hst,
    fun s t hst ht ↦ condExp_sq_sub_bracket (hB.filtered ()) T φσ hst ht, fun t ht ↦ ?_⟩
  have hIi : Integrable (I t) Q := (hI2 t).integrable one_le_two
  have hMqi : Integrable (fun ω ↦ I t ω ^ 2 - br t ω) Q := (hI2 t).integrable_sq.sub (hbri t ht)
  have hΦsq : Integrable (fun ω ↦ resolvedPath (H + 1 / 2) κ θ t (U ω) ^ 2) Q := by
    have hm : AEStronglyMeasurable (fun ω ↦ resolvedPath (H + 1 / 2) κ θ t (U ω) ^ 2) Q :=
      (((continuous_resolvedPath hα₁ t).pow 2).comp_aestronglyMeasurable hUm.aestronglyMeasurable)
    refine ⟨hm, ?_⟩
    have hb : ∫⁻ ω, ‖resolvedPath (H + 1 / 2) κ θ t (U ω) ^ 2‖ₑ ∂Q ≤ 1 + CΦ := by
      simp only [eNorm_pow]
      exact lintegral_pow_le_one_add (by norm_num) (hΦ4 t)
    exact hb.trans_lt h1CΦ.lt_top
  have hsd := Real.sqrt_nonneg δ
  have hsq {x i a b w : ℝ} (hx : |x - i| ≤ c * Real.sqrt δ) (hb : |b - a| ≤ Real.sqrt δ * w) :
      |x ^ 2 - a - (i ^ 2 - b)| ≤ Real.sqrt δ * (2 * c * |x| + 3 * c ^ 2 + w) := by
    have hc2 := mul_nonneg (sq_nonneg c) hsd
    have h1 := mul_le_mul_of_nonneg_left hx (mul_nonneg zero_le_two (abs_nonneg x))
    have h2 := pow_le_pow_left₀ (abs_nonneg _) hx 2
    have h3 := mul_le_mul_of_nonneg_left (Real.sqrt_le_one.2 hδ1) hc2
    rw [show x ^ 2 - a - (i ^ 2 - b) = 2 * x * (x - i) - (x - i) ^ 2 + (b - a) by ring]
    refine (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) hb).trans ?_)
    rw [abs_mul, abs_mul, abs_two, abs_pow]
    linarith only [h1, h2, h3, hc2]
  refine ⟨hIi, hMqi, ?_, ?_⟩
  · have h : ∀ᵐ ω ∂Q, |resolvedPath (H + 1 / 2) κ θ t (U ω) - I t ω| ≤ c * Real.sqrt δ := by
      filter_upwards [hΦU t ht] with ω h
      exact h.trans hδc
    refine (integral_mono_ae ((hΦi t).1.sub hIi).abs (integrable_const _) h).trans ?_
    rw [integral_const, probReal_univ, one_smul]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hsd
  · have h : ∀ᵐ ω ∂Q, |resolvedPath (H + 1 / 2) κ θ t (U ω) ^ 2 - bracketPath ξ t (U ω)
        - (I t ω ^ 2 - br t ω)| ≤ Real.sqrt δ *
          (2 * c * |resolvedPath (H + 1 / 2) κ θ t (U ω)| + 3 * c ^ 2 + W ω) := by
      filter_upwards [hΦU t ht, hWb] with ω h1 h2
      exact hsq (h1.trans hδc) (h2 t ht)
    have h1 : Integrable
        (fun ω ↦ 2 * c * |resolvedPath (H + 1 / 2) κ θ t (U ω)| + 3 * c ^ 2) Q :=
      ((hΦi t).1.abs.const_mul _).add (integrable_const _)
    have h2 : Integrable
        (fun ω ↦ 2 * c * |resolvedPath (H + 1 / 2) κ θ t (U ω)| + 3 * c ^ 2 + W ω) Q := h1.add hWi
    refine (integral_mono_ae ((hΦsq.sub (hAi t)).sub hMqi).abs (h2.const_mul _) h).trans ?_
    rw [integral_const_mul, integral_add h1 hWi,
      integral_add ((hΦi t).1.abs.const_mul _) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, one_smul, mul_comm]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (le_max_right _ _)) hsd
    have h3 := mul_le_mul_of_nonneg_left (hΦi t).2 (by positivity : (0 : ℝ) ≤ 2 * c)
    linarith only [h3, hWle]

/-! ### The limit law -/

/-- **The martingale problem of the rough variance has a solution.** For `0 < H < 1/2`, a
nonnegative start and `0 ≤ κ θ`, some law on `C([0, T], ℝ)` solves it. The proof takes a weak limit
of the laws of the cutoff solutions. -/
theorem exists_isSquareRootLaw {H : ℝ} (hH : 0 < H) (hH₂ : H < 1 / 2) (κ θ ξ v₀ : ℝ)
    (hv₀ : 0 ≤ v₀) (hκθ : 0 ≤ κ * θ) (T : ℝ≥0) :
    ∃ P : Measure (HorizonPath T),
      IsProbabilityMeasure P ∧ IsSquareRootLaw (H + 1 / 2) κ θ ξ v₀ T P := by
  have hα₁ : H + 1 / 2 < 1 := by linarith only [hH₂]
  -- the cutoff solutions
  obtain ⟨Ω, _, Q, _, 𝓕, B, hB₀, hBc, -⟩ := exists_isBrownianFamily Unit
  have hB := hB₀.nullAugmentation
  obtain ⟨X, hX, hX0, hXm⟩ := exists_roughVarianceApprox_family hB hBc le_sup_right
    hH hH₂.le κ θ ξ v₀
  let δ (n : ℕ) : {δ : ℝ // 0 < δ} := ⟨1 / (n + 1), by positivity⟩
  have hδ1 (n : ℕ) : (δ n).1 ≤ 1 :=
    (div_le_one (by positivity)).2 (le_add_of_nonneg_left (Nat.cast_nonneg n))
  have hδ0 : Tendsto (fun n ↦ (δ n).1) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨M4, hM4, h4⟩ := hXm 4 (by norm_num) T
  obtain ⟨Mt, hMt, hmt⟩ := hXm (2 / H) ((le_div_iff₀ hH).2 (by linarith only [hH₂])) T
  obtain ⟨U, hU, htight⟩ := roughVarianceApprox_family_tight hB hBc hH hH₂.le κ θ ξ v₀
    (fun d ↦ hX d T) hMt hmt
  have hUm (d) : Measurable (U d) := ContinuousMap.measurable_iff_eval.2 fun r ↦ by
    simp only [hU]
    exact (measurable_pi_apply _).comp
      ((((hX d T).adapted r.1).mono ((nullAugmentation 𝓕 Q).le _)).measurable)
  -- a weakly convergent subsequence of the laws
  let ν (n : ℕ) : ProbabilityMeasure (HorizonPath T) :=
    ⟨Q.map (U (δ n)), ⟨by
      rw [Measure.map_apply (hUm _) MeasurableSet.univ, preimage_univ, measure_univ]⟩⟩
  have hcpt : IsCompact (closure (range ν)) := by
    refine isCompact_closure_of_isTightMeasureSet (htight.subset ?_)
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    exact ⟨δ n, rfl⟩
  obtain ⟨P, -, φ, hφ, hlim⟩ := hcpt.tendsto_subseq fun n ↦ subset_closure (mem_range_self n)
  refine ⟨P, inferInstance, ?_⟩
  -- the approximate martingales along the subsequence
  obtain ⟨K, hK⟩ := exists_roughVarianceApprox_martingale_error (ξ := ξ) hB hBc hH hH₂ hv₀ hκθ T
    hM4
  choose hpos M N hM hN herr using fun n ↦ hK (δ (φ n)).1 (δ (φ n)).2 (hδ1 _) (X (δ (φ n)))
    (hX _ T) (hX0 _) (fun t ht ↦ h4 _ t ht) (U (δ (φ n))) (hU _) (hUm _)
  have hUad (n : ℕ) (s : ℝ≥0) :
      Measurable[(nullAugmentation 𝓕 Q) s] fun ω ↦ stopPath s (U (δ (φ n)) ω) := by
    refine measurable_stopPath_comp (m := (nullAugmentation 𝓕 Q) s) fun u hu ↦ ?_
    simp only [horizonProcess, hU]
    refine (measurable_pi_apply _).comp
      ((((hX _ T).adapted _).mono ((nullAugmentation 𝓕 Q).mono ?_)).measurable)
    exact (min_le_left _ _).trans hu
  have herr0 : Tendsto (fun n ↦ K * Real.sqrt (δ (φ n)).1) atTop (𝓝 0) := by
    have h := ((Real.continuous_sqrt.tendsto 0).comp (hδ0.comp hφ.tendsto_atTop)).const_mul K
    rwa [Real.sqrt_zero, mul_zero] at h
  -- the moments of the two tested processes
  obtain ⟨C, hC, hmom⟩ := exists_lintegral_resolvedPath_rpow_four_le (Ω := Ω) (ι := ℕ) (μ := Q)
    hα₁ κ θ ξ T hM4
  have hmomU := hmom (fun n ↦ U (δ (φ n))) (fun _ ↦ hUm _) fun n r ↦ by
    simp only [hU]
    exact h4 _ _ r.2.2
  have h1C : 1 + C ≠ ∞ := ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hC⟩
  have hlimit {F : ℝ≥0 → HorizonPath T → ℝ} (hFc : ∀ t, Continuous (F t))
      (hFs : ∀ s t, t ≤ s → ∀ w, F t (stopPath s w) = F t w) (hFT : ∀ t, F t = F (min t T))
      {C2 : ℝ≥0∞} (hC2 : C2 ≠ ∞) (h2 : ∀ n t, ∫⁻ ω, ‖F t (U (δ (φ n)) ω)‖ₑ ^ 2 ∂Q ≤ C2)
      (Z : ℕ → ℝ≥0 → Ω → ℝ)
      (hZ : ∀ n s t, s ≤ t → t ≤ T → Q[Z n t | nullAugmentation 𝓕 Q s] =ᵐ[Q] Z n s)
      (hZe : ∀ n, ∀ t ≤ T, Integrable (Z n t) Q ∧
        ∫ ω, |F t (U (δ (φ n)) ω) - Z n t ω| ∂Q ≤ K * Real.sqrt (δ (φ n)).1) :
      Martingale F (horizonPathFiltration T) (P : Measure (HorizonPath T)) :=
    (martingale_horizonPathFiltration_of_tendsto (fun n ↦ hUm (δ (φ n))) hUad (ν := ν ∘ φ)
      (fun _ ↦ rfl) hlim hFc hFs hFT hC2 h2 hZ (fun n t ht ↦ (hZe n t ht).1) fun t ht ↦
        squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
          (fun n ↦ (hZe n t ht).2) herr0).1
  have hΦm : Martingale (resolvedPath (H + 1 / 2) κ θ) (horizonPathFiltration T)
      (P : Measure (HorizonPath T)) :=
    hlimit (continuous_resolvedPath hα₁) (fun _ _ h w ↦ resolvedPath_stopPath h w)
      (fun t ↦ funext (resolvedPath_min t)) h1C
      (fun n t ↦ lintegral_pow_le_one_add (by norm_num) (hmomU n t).1) M hM
      fun n t ht ↦ ⟨(herr n t ht).1, (herr n t ht).2.2.1⟩
  have hNm : Martingale (fun t w ↦ resolvedPath (H + 1 / 2) κ θ t w ^ 2 - bracketPath ξ t w)
      (horizonPathFiltration T) (P : Measure (HorizonPath T)) := by
    refine hlimit (C2 := 2 * (C + (1 + C)))
      (fun t ↦ ((continuous_resolvedPath hα₁ t).pow 2).sub (continuous_bracketPath t))
      (fun s t h w ↦ by rw [resolvedPath_stopPath h, bracketPath_stopPath h])
      (fun t ↦ funext fun w ↦ by rw [resolvedPath_min, bracketPath_min])
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.add_ne_top.2 ⟨hC, h1C⟩))
      (fun n t ↦ ?_) N hN fun n t ht ↦ ⟨(herr n t ht).2.1, (herr n t ht).2.2.2⟩
    have hpt (ω : Ω) : ‖resolvedPath (H + 1 / 2) κ θ t (U (δ (φ n)) ω) ^ 2
        - bracketPath ξ t (U (δ (φ n)) ω)‖ₑ ^ 2 ≤
        2 * (‖resolvedPath (H + 1 / 2) κ θ t (U (δ (φ n)) ω)‖ₑ ^ (4 : ℝ)
          + (1 + ‖bracketPath ξ t (U (δ (φ n)) ω)‖ₑ ^ (4 : ℝ))) := by
      refine (pow_le_pow_left' eNorm_sub_le 2).trans
        (((sq_add_two_le _ _).trans_eq (mul_add _ _ _).symm).trans ?_)
      rw [eNorm_pow, ← pow_mul, ENNReal.rpow_ofNat (‖resolvedPath _ _ _ _ _‖ₑ)]
      exact mul_le_mul' le_rfl (add_le_add le_rfl (pow_le_one_add_rpow (by norm_num) _))
    have hm : Measurable fun ω ↦
        ‖resolvedPath (H + 1 / 2) κ θ t (U (δ (φ n)) ω)‖ₑ ^ (4 : ℝ) :=
      (((continuous_resolvedPath hα₁ t).measurable.comp (hUm _)).eNorm).pow_const _
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, lintegral_add_left hm,
      lintegral_add_left measurable_const, lintegral_one, measure_univ]
    exact mul_le_mul' le_rfl (add_le_add (hmomU n t).1 (add_le_add le_rfl (hmomU n t).2))
  refine ⟨?_, ⟨M4, hM4, fun r ↦ ?_⟩, hasMatrixBracket_resolvedPath hα₁ hΦm hNm⟩
  -- the limit law is carried by nonnegative paths from `v₀`
  · let F : Set (HorizonPath T) :=
      {w | (∀ r, 0 ≤ w r) ∧ horizonProcess T 0 w = v₀}
    have hFc : IsClosed F := by
      have h1 : IsClosed {w : HorizonPath T | ∀ r, 0 ≤ w r} := by
        rw [ofPred_forall]
        exact isClosed_iInter fun r ↦ isClosed_le continuous_const (continuous_eval_const r)
      exact h1.inter (isClosed_eq (continuous_eval_const _) continuous_const)
    have h1 (n : ℕ) : (ν (φ n) : Measure (HorizonPath T)) F = 1 := by
      change Q.map (U (δ (φ n))) F = 1
      rw [Measure.map_apply (hUm _) hFc.measurableSet, ← measure_univ (μ := Q)]
      exact measure_congr (eventuallyEqSet_univ.2 (hpos n))
    have h := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim hFc
    simp only [Function.comp_apply, h1, limsup_const] at h
    change ∀ᵐ w ∂(P : Measure (HorizonPath T)), w ∈ F
    rw [ae_iff]
    exact (prob_compl_eq_zero_iff hFc.measurableSet).2 (le_antisymm prob_le_one h)
  -- the fourth moments pass to the limit
  · have hsq (x : ℝ) : ‖x ^ 2‖ₑ ^ 2 = ‖x‖ₑ ^ (4 : ℝ) := by
      rw [eNorm_pow, ← pow_mul, ENNReal.rpow_ofNat]
    have h := lintegral_enorm_sq_le_of_tendsto hlim
      (φ := fun w : HorizonPath T ↦ w r ^ 2) (C := M4)
      ((continuous_eval_const _).pow 2) fun n ↦ by
        have hm : Measurable fun w : HorizonPath T ↦ ‖w r ^ 2‖ₑ ^ 2 :=
          (((continuous_eval_const _).measurable.pow_const 2).eNorm).pow_const _
        change ∫⁻ w, ‖w r ^ 2‖ₑ ^ 2 ∂Q.map (U (δ (φ n))) ≤ M4
        rw [lintegral_map hm (hUm _)]
        simp only [hsq, hU]
        exact h4 _ _ r.2.2
    simpa only [hsq] using h

/-- **Weak existence of the rough variance.** For `0 < H < 1/2`, a nonnegative start and
`0 ≤ κ θ`, there are a probability space, a Brownian motion `B` and a solution on `[0, T]` of the
Volterra equation with the fractional kernel, drift `κ (θ - v)` and diffusion `ξ √v`. Almost surely
the solution is nonnegative at all times and starts at `v₀`, and its fourth moments are bounded. -/
theorem exists_isVolterraSolution_roughVariance {H : ℝ} (hH : 0 < H) (hH₂ : H < 1 / 2)
    (κ θ ξ v₀ : ℝ) (hv₀ : 0 ≤ v₀) (hκθ : 0 ≤ κ * θ) (T : ℝ≥0) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (Q : Measure Ω) (_ : IsProbabilityMeasure Q)
      (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (B : Unit → ℝ≥0 → Ω → ℝ)
      (hB : IsBrownianFamily B ℱ Q) (V : ℝ≥0 → Ω → Unit → ℝ),
      (∀ j ω, Continuous fun t ↦ B j t ω) ∧
      IsVolterraSolution hB
        (convCoeff (roughVarianceKernel H) (fun _ v _ ↦ κ * (θ - v ())))
        (convCoeff (roughVarianceKernel H) (fun _ v _ _ ↦ ξ * Real.sqrt (v ())))
        T (fun _ _ _ ↦ v₀) V ∧
      (∀ᵐ ω ∂Q, (∀ t, 0 ≤ V t ω ()) ∧ V 0 ω () = v₀) ∧
      ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ t, ∫⁻ ω, ‖V t ω ()‖ₑ ^ (4 : ℝ) ∂Q ≤ C := by
  obtain ⟨P, _, hP⟩ := exists_isSquareRootLaw hH hH₂ κ θ ξ v₀ hv₀ hκθ T
  exact hP.exists_isVolterraSolution (by linarith only [hH]) (by linarith only [hH₂])

end MathFinLib.Heston
