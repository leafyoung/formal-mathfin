/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Analysis.DominatedConvergence
public import MathFinLib.Probability.Analysis.MomentBounds
public import MathFinLib.Probability.Brownian.Ito.Filtered.EnlargedRepresentation
public import MathFinLib.Probability.Brownian.SDE.FractionalLocalItoResolvent
public import MathFinLib.Probability.Brownian.SDE.VolterraExistence
public import MathFinLib.Probability.Martingales.PathSpaceLimit

/-!
# The square-root Volterra equation on path space

Take the equation `V = v₀ + K * (κ (θ - V) ds + ξ √V dB)`, where `K` is the fractional kernel of
order `α`, and let `L` be the resolvent of the first kind of `K`. Convolution with `L` takes the
kernel away. What is left is a functional of the path alone, `L * (w - w 0) - ∫ κ (θ - w)`, and the
martingale problem of the equation asks it to be a local martingale with bracket `∫ ξ² w`. This file
defines this functional and its bracket, the latter on the positive part of the path, for the paths
in `C([0, T], ℝ)`. For `α < 1` both are continuous in the path and in time. Neither sees the path
after the present. If the resolved process and its square minus the bracket are martingales, then
the resolved process is a continuous local martingale with that bracket.

## Main definitions

* `Volterra.resolvedPath`, `Volterra.bracketPath`, `Volterra.sqrtLoading`: the resolved process, its
  bracket and its diffusion loading.

## Main results

* `Volterra.continuous_resolvedPath`, `Volterra.continuous_bracketPath`: continuity in the path,
  with `α < 1` for the first.
* `Volterra.resolvedPath_stopPath`, `Volterra.bracketPath_stopPath`: the values at `t` depend on the
  path up to `t` only.
* `Volterra.hasMatrixBracket_resolvedPath`: the bracket follows from two martingale properties.
* `Volterra.lintegral_rpow_four_drift_le`: a bound on the fourth moment of a weighted time integral
  of the drift.

## References

* [E. Abi Jaber, M. Larsson and S. Pulido, *Affine Volterra processes*][AbiJaberLarssonPulido2019],
  Theorem 3.4.

## Tags

stochastic Volterra equation, square-root process, martingale problem, resolvent, MSC 60H10,
MSC 45D05
-/

@[expose] public section

noncomputable section

namespace MathFinLib.Volterra

open MeasureTheory ProbabilityTheory Filter Set
open MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto
open MathFinLib.ItoIntegralL2 (timeMeasure timeMeasure_Ioc)
open MathFinLib.AdaptedDrift (driftPath)
open scoped NNReal ENNReal Topology

variable {T : ℝ≥0} {α κ θ ξ : ℝ}

/-! ### The resolved process and its bracket -/

/-- `∫_(0,t] (w (t - u) - w 0) L(du) - ∫₀ᵗ κ (θ - w s) ds`, with `t` cut at `T` and `L` the
resolvent measure of the fractional kernel of order `α`. -/
def resolvedPath (α κ θ : ℝ) (t : ℝ≥0) (w : HorizonPath T) : ℝ :=
  (∫ u in Ioc 0 (min t T), (horizonProcess T (min t T - u) w - horizonProcess T 0 w)
      ∂fractionalResolventMeasure α)
    - ∫ s in Ioc 0 (min t T), κ * (θ - horizonProcess T s w) ∂timeMeasure

/-- `∫₀ᵗ ξ² w s ds` on the positive part of the path, with `t` cut at `T`. -/
def bracketPath (ξ : ℝ) (t : ℝ≥0) (w : HorizonPath T) : ℝ :=
  ∫ s in Ioc 0 (min t T), ξ ^ 2 * max (horizonProcess T s w) 0 ∂timeMeasure

/-- The loading `ξ √(w t)` on `[0, T]`, zero afterwards. -/
def sqrtLoading (ξ : ℝ) (t : ℝ≥0) (w : HorizonPath T) : ℝ :=
  (Iic T).indicator (fun s ↦ ξ * Real.sqrt (horizonProcess T s w)) t

private theorem isFiniteMeasure_time_Ioc (t : ℝ≥0) :
    IsFiniteMeasure (timeMeasure.restrict (Ioc 0 t)) := ⟨by
  rw [Measure.restrict_apply_univ, timeMeasure_Ioc]
  exact ENNReal.ofReal_lt_top⟩

private theorem continuous_path (w : HorizonPath T) :
    Continuous fun s ↦ horizonProcess T s w :=
  continuous_horizonProcess.comp (Continuous.prodMk_right w)

theorem continuous_resolvedPath (hα₁ : α < 1) (t : ℝ≥0) :
    Continuous (resolvedPath (T := T) α κ θ t) := by
  have := isFiniteMeasure_fractionalResolventMeasure_Ioc hα₁ (min t T)
  have := isFiniteMeasure_time_Ioc (min t T)
  refine (continuous_setIntegral_Ioc_of_uncurry (fractionalResolventMeasure α) (min t T) _ ?_).sub
    (continuous_setIntegral_Ioc_of_uncurry timeMeasure (min t T) _ ?_)
  · exact (continuous_horizonProcess.comp
      (continuous_fst.prodMk (continuous_const.sub continuous_snd))).sub
        (continuous_horizonProcess.comp (continuous_fst.prodMk continuous_const))
  · exact continuous_const.mul (continuous_const.sub continuous_horizonProcess)

theorem continuous_bracketPath (t : ℝ≥0) : Continuous (bracketPath (T := T) ξ t) := by
  have := isFiniteMeasure_time_Ioc (min t T)
  exact continuous_setIntegral_Ioc_of_uncurry timeMeasure (min t T) _
    (continuous_const.mul (continuous_horizonProcess.max continuous_const))

theorem resolvedPath_min (t : ℝ≥0) (w : HorizonPath T) :
    resolvedPath α κ θ t w = resolvedPath α κ θ (min t T) w := by
  simp only [resolvedPath, min_assoc, min_self]

theorem bracketPath_min (t : ℝ≥0) (w : HorizonPath T) :
    bracketPath ξ t w = bracketPath ξ (min t T) w := by
  simp only [bracketPath, min_assoc, min_self]

theorem resolvedPath_zero (w : HorizonPath T) : resolvedPath α κ θ 0 w = 0 := by
  simp only [resolvedPath, min_eq_left (zero_le (a := T)), Ioc_self, Measure.restrict_empty,
    integral_zero_measure, sub_self]

/-- The resolved process at `t` does not see the path after `t`. -/
theorem resolvedPath_stopPath {s t : ℝ≥0} (hts : t ≤ s) (w : HorizonPath T) :
    resolvedPath α κ θ t (stopPath s w) = resolvedPath α κ θ t w := by
  have h {u : ℝ≥0} (hu : u ≤ t) :
      horizonProcess T u (stopPath s w) = horizonProcess T u w :=
    horizonProcess_stopPath (hu.trans hts) w
  unfold resolvedPath
  congr 1
  · refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
    simp only [h (tsub_le_self.trans (min_le_left t T)), h zero_le]
  · refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    simp only [h (hu.2.trans (min_le_left t T))]

theorem bracketPath_stopPath {s t : ℝ≥0} (hts : t ≤ s) (w : HorizonPath T) :
    bracketPath ξ t (stopPath s w) = bracketPath ξ t w := by
  refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
  simp only [horizonProcess_stopPath (hu.2.trans ((min_le_left t T).trans hts))]

/-- The resolved process has continuous paths. -/
theorem continuous_resolvedPath_time (hα₁ : α < 1) (w : HorizonPath T) :
    Continuous fun t ↦ resolvedPath α κ θ t w := by
  let f (s : ℝ≥0) := horizonProcess T s w - horizonProcess T 0 w
  have h1 : ContinuousOn (fun t ↦ ∫ u in Ioc 0 t, f (t - u) ∂fractionalResolventMeasure α)
      (Icc 0 T) :=
    continuousOn_fractionalResolvent_path hα₁
      ((continuous_path w).sub continuous_const).continuousOn (sub_self _)
  have h2 : Continuous fun t ↦
      ∫ s in Ioc 0 t, κ * (θ - horizonProcess T s w) ∂timeMeasure := by
    have hc : Continuous fun s ↦ κ * (θ - horizonProcess T s w) :=
      continuous_const.mul (continuous_const.sub (continuous_path w))
    have h := Volterra.continuous_kernel_integral (k := fun _ ↦ 1) measurable_const
      (fun S ↦ by
        have := isFiniteMeasure_time_Ioc S
        exact integrable_const _) hc
    simpa only [one_mul] using h
  exact (h1.comp_continuous (continuous_id.min continuous_const)
    fun t ↦ ⟨zero_le, min_le_right _ _⟩).sub (h2.comp (continuous_id.min continuous_const))

theorem continuous_bracketPath_time (w : HorizonPath T) :
    Continuous fun t ↦ bracketPath ξ t w := by
  have h := Volterra.continuous_kernel_integral (k := fun _ ↦ 1) measurable_const
    (fun S ↦ by
      have := isFiniteMeasure_time_Ioc S
      exact integrable_const _)
    (continuous_const.mul ((continuous_path w).max continuous_const) :
      Continuous fun s ↦ ξ ^ 2 * max (horizonProcess T s w) 0)
  simp only [one_mul] at h
  exact h.comp (continuous_id.min continuous_const)

private theorem stronglyAdapted_sqrt_path (ξ : ℝ) :
    StronglyAdapted (horizonPathFiltration T) fun t w ↦ ξ * Real.sqrt (horizonProcess T t w) :=
  fun t ↦ (continuous_const.mul continuous_id.sqrt).comp_stronglyMeasurable
    (stronglyAdapted_horizonProcess t)

private theorem continuous_sqrt_path (ξ : ℝ) (w : HorizonPath T) :
    Continuous fun t ↦ ξ * Real.sqrt (horizonProcess T t w) :=
  continuous_const.mul (continuous_path w).sqrt

theorem pathwiseSquareIntegrable_sqrtLoading (T' : ℝ≥0) :
    PathwiseSquareIntegrable (horizonPathFiltration T) T' (sqrtLoading (T := T) ξ) := by
  have hY := PathwiseSquareIntegrable.ofContinuous (T := T') (stronglyAdapted_sqrt_path (T := T) ξ)
    (continuous_sqrt_path ξ)
  refine ⟨?_, fun w ↦ ?_⟩
  · let : MeasurableSpace (ℝ≥0 × HorizonPath T) := (horizonPathFiltration T).predictable
    have hS : MeasurableSet (Prod.fst ⁻¹' Iic T : Set (ℝ≥0 × HorizonPath T)) :=
      (WienerIntegralIto.measurable_fst_predictable (horizonPathFiltration T)) measurableSet_Iic
    have he : Function.uncurry (sqrtLoading (T := T) ξ) =
        (Prod.fst ⁻¹' Iic T).indicator (Function.uncurry fun t w ↦
          ξ * Real.sqrt (horizonProcess T t w)) := rfl
    change StronglyMeasurable (Function.uncurry (sqrtLoading (T := T) ξ))
    rw [he]
    exact StronglyMeasurable.indicator hY.predictable hS
  · have he : (fun s ↦ sqrtLoading ξ s w ^ 2) =
        (Iic T).indicator fun s ↦ (ξ * Real.sqrt (horizonProcess T s w)) ^ 2 := by
      funext s
      by_cases hs : s ∈ Iic T
      · simp only [sqrtLoading, indicator_of_mem hs]
      · simp only [sqrtLoading, indicator_of_notMem hs, zero_pow two_ne_zero]
    rw [he]
    exact (hY.integrable_sq w).indicator measurableSet_Iic

/-- If the resolved process and its square minus the bracket are martingales, then the resolved
process is a continuous local martingale with loading `ξ √w`. -/
theorem hasMatrixBracket_resolvedPath (hα₁ : α < 1) {P : Measure (HorizonPath T)}
    (hM : Martingale (resolvedPath α κ θ) (horizonPathFiltration T) P)
    (hN : Martingale (fun t w ↦ resolvedPath α κ θ t w ^ 2 - bracketPath ξ t w)
      (horizonPathFiltration T) P) :
    HasMatrixBracket (horizonPathFiltration T) P (fun _ : Unit ↦ resolvedPath α κ θ)
      (fun _ _ : Unit ↦ sqrtLoading ξ) := by
  have hbr : driftPath (fun s w ↦ ∑ _k : Unit,
      sqrtLoading ξ s w * sqrtLoading ξ s w) =
      fun t (w : HorizonPath T) ↦ bracketPath ξ t w := by
    funext t w
    have he : (fun s ↦ ∑ _k : Unit, sqrtLoading ξ s w * sqrtLoading ξ s w) =
        (Iic T).indicator fun s ↦ ξ ^ 2 * max (horizonProcess T s w) 0 := by
      funext s
      rw [Fintype.sum_unique]
      by_cases hs : s ∈ Iic T
      · simp only [sqrtLoading, indicator_of_mem hs]
        rw [← sq, mul_pow, Real.sq_sqrt']
      · simp only [sqrtLoading, indicator_of_notMem hs, mul_zero]
    rw [driftPath, he, setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic]
    rfl
  have hc := continuous_resolvedPath_time (T := T) (κ := κ) (θ := θ) hα₁
  refine ⟨fun _ ↦ hM.stronglyAdapted, fun _ w ↦ hc w, fun _ w ↦ resolvedPath_zero w,
    fun _ ↦ Martingale.IsLocalMartingale hM fun w ↦ (hc w).isCadlag,
    fun _ _ T' ↦ pathwiseSquareIntegrable_sqrtLoading T', fun _ _ ↦ ?_⟩
  have he : (fun t (w : HorizonPath T) ↦ resolvedPath α κ θ t w * resolvedPath α κ θ t w
      - driftPath (fun s w ↦ ∑ _k : Unit,
        sqrtLoading ξ s w * sqrtLoading ξ s w) t w) =
      fun t w ↦ resolvedPath α κ θ t w ^ 2 - bracketPath ξ t w := by
    funext t w
    rw [hbr, ← sq]
  rw [he]
  exact Martingale.IsLocalMartingale hN fun w ↦
    (((hc w).pow 2).sub (continuous_bracketPath_time w)).isCadlag

/-! ### The integrated drift -/

/-- The fourth moment of a weighted time integral of the drift bound `|κ| (|θ| + |V|)`, for a
process with fourth moments at most `M4`. -/
theorem lintegral_rpow_four_drift_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (κ θ : ℝ) {V : ℝ≥0 → Ω → ℝ} (hV : Measurable (Function.uncurry V))
    {M4 : ℝ≥0∞} (hVM : ∀ s, ∫⁻ ω, ‖V s ω‖ₑ ^ (4 : ℝ) ∂μ ≤ M4) {w : ℝ≥0 → ℝ≥0∞}
    (hw : Measurable w) (t : ℝ≥0) :
    ∫⁻ ω, (∫⁻ s in Ioc 0 t, w s * (‖κ‖ₑ * (‖θ‖ₑ + ‖V s ω‖ₑ)) ∂timeMeasure) ^ (4 : ℝ) ∂μ ≤
      (∫⁻ s in Ioc 0 t, w s ∂timeMeasure) ^ (4 : ℝ) *
        (‖κ‖ₑ ^ (4 : ℝ) * (8 * (‖θ‖ₑ ^ (4 : ℝ) + M4))) := by
  refine lintegral_rpow_lintegral_mul_le hw ((measurable_const.add hV.eNorm).const_mul _)
    (by norm_num : (1 : ℝ) ≤ 4) (ae_of_all _ fun s ↦ ?_)
  simp only [ENNReal.mul_rpow_of_nonneg _ _ (show (0 : ℝ) ≤ 4 by norm_num)]
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by norm_num) eNorm_ne_top)]
  refine mul_le_mul' le_rfl ((lintegral_mono fun ω ↦ rpow_four_add_le _ _).trans ?_)
  rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, lintegral_add_left measurable_const,
    lintegral_const, measure_univ, mul_one]
  exact mul_le_mul' le_rfl (add_le_add le_rfl (hVM s))

end MathFinLib.Volterra
