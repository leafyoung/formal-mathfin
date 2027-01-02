/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import BrownianMotion.Gaussian.BrownianMotion
public import MathFinLib.Probability.Brownian.UnifPart
public import MathFinLib.Probability.Gaussian.GaussianMoments
public import MathFinLib.Probability.Gaussian.GaussianProcessOfKernel
public import MathFinLib.Probability.Martingales.QuadraticSums
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-!
# Fractional Brownian motion

A fractional Brownian motion with Hurst parameter `0 < H < 1` is a centred Gaussian process with
continuous paths and covariance `(s²ᴴ + t²ᴴ − |t − s|²ᴴ) / 2`. Its increments have variance
`|t − s|²ᴴ`. Two adjacent increments of the same length have correlation `2²ᴴ⁻¹ − 1`: they tend to
have the same sign for `H > 1/2` and opposite signs for `H < 1/2`. For `H = 1/2` the process is
Brownian motion.

**Existence.** For `0 < H < 1` the covariance is positive semidefinite, because
`|x|²ᴴ ∫₀^∞ (1 − cos u) u⁻¹⁻²ᴴ du = ∫₀^∞ (1 − cos (x u)) u⁻¹⁻²ᴴ du`, and
`(1 − cos a) + (1 − cos b) − (1 − cos (b − a)) = (1 − cos a)(1 − cos b) + sin a sin b`. Kolmogorov's
extension theorem gives the Gaussian process, and his continuity criterion the continuous version.

**Squared increments.** Over `n ≥ 1` equal steps of `[0, T]` the mean of the sum of the squared
increments is `T²ᴴ n¹⁻²ᴴ`, for `H > 0`. It tends to `0` for `H > 1/2`, it is `T` for `H = 1/2`, and
for `0 < H < 1/2` and `T > 0` it tends to `∞`. These are statements about means. What they suggest,
that the process is no semimartingale for `0 < H < 1` and `H ≠ 1/2`, is proved by another argument
in `MathFinLib.Probability.Martingales.Semimartingale.FractionalBrownianMotion`.

## Main definitions

* `fbmCov`: the covariance function.
* `IsFractionalBrownianMotion`: the process.

## Main results

* `exists_isFractionalBrownianMotion`: existence for `0 < H < 1`.
* `posSemidef_fbmCov`: the covariance is positive semidefinite for `0 < H < 1`, by the integrals
  `integrableOn_one_sub_cos_mul_rpow`, `integral_one_sub_cos_mul_rpow` and
  `integral_one_sub_cos_mul_rpow_pos`.
* `isFractionalBrownianMotion_half_iff`: the case `H = 1/2` is Brownian motion.
* `fbmCov_self`, `IsFractionalBrownianMotion.memLp_two`,
  `IsFractionalBrownianMotion.ae_zero_eq_zero`: the variance, square-integrability and the start.
* `IsFractionalBrownianMotion.hasLaw_sub`, `IsFractionalBrownianMotion.integral_sq_sub`,
  `IsFractionalBrownianMotion.covariance_sub_sub`: the law and the mean square of an increment, and
  the covariance of two adjacent ones.
* `IsFractionalBrownianMotion.integral_sqSum`: the mean of the sum of the squared increments, with
  its limits `IsFractionalBrownianMotion.tendsto_integral_sqSum_zero`,
  `IsFractionalBrownianMotion.integral_sqSum_half` and
  `IsFractionalBrownianMotion.tendsto_integral_sqSum_atTop`.

## References

* [G. Shevchenko, *Fractional Brownian motion in a nutshell*][Shevchenko2014], §2 for the covariance
  and the increments, §4 for existence (by stochastic integrals there)

## Tags

fractional Brownian motion, Hurst parameter, Gaussian process, positive semidefinite kernel,
quadratic variation, MSC 60G22, MSC 60G15
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {H : ℝ} {B : ℝ≥0 → Ω → ℝ}

/-- The covariance `(s²ᴴ + t²ᴴ − |t − s|²ᴴ) / 2` of fractional Brownian motion. It is meant for
`0 < H < 1`; the definition puts no condition on `H`. -/
noncomputable def fbmCov (H : ℝ) (s t : ℝ≥0) : ℝ :=
  ((s : ℝ) ^ (2 * H) + (t : ℝ) ^ (2 * H) - |(t : ℝ) - s| ^ (2 * H)) / 2

/-- A **fractional Brownian motion** with Hurst parameter `H`: a centred Gaussian process on
`[0, ∞)` with covariance `(s²ᴴ + t²ᴴ − |t − s|²ᴴ) / 2` and almost surely continuous paths. That it
starts from `0` almost surely follows for `H > 0`
(`IsFractionalBrownianMotion.ae_zero_eq_zero`). The definition puts no condition on `H`; the process
exists for `0 < H < 1` (`exists_isFractionalBrownianMotion`). -/
structure IsFractionalBrownianMotion (H : ℝ) (B : ℝ≥0 → Ω → ℝ) (P : Measure Ω) : Prop where
  isGaussianProcess : IsGaussianProcess B P
  integral_eq_zero : ∀ t, ∫ ω, B t ω ∂P = 0
  covariance_eq : ∀ s t, cov[B s, B t; P] = fbmCov H s t
  continuous : ∀ᵐ ω ∂P, Continuous (B · ω)

/-- For `H > 0` the variance at `t` is `t²ᴴ`. -/
lemma fbmCov_self (hH : 0 < H) (t : ℝ≥0) : fbmCov H t t = (t : ℝ) ^ (2 * H) := by
  rw [fbmCov, sub_self, abs_zero, Real.zero_rpow (by positivity)]
  ring

/-- For `H > 0` an increment of a centred Gaussian process with covariance `fbmCov H` is centred
Gaussian with variance `|t − s|²ᴴ`. No continuity is assumed. -/
private lemma hasLaw_sub_of_covariance_eq (hg : IsGaussianProcess B P)
    (h0 : ∀ t, ∫ ω, B t ω ∂P = 0) (hcov : ∀ s t, cov[B s, B t; P] = fbmCov H s t) (hH : 0 < H)
    (s t : ℝ≥0) : HasLaw (fun ω ↦ B t ω - B s ω)
      (gaussianReal 0 (|(t : ℝ) - s| ^ (2 * H)).toNNReal) P := by
  have := hg.isProbabilityMeasure
  have hL := hg.hasGaussianLaw_fun_sub (s := t) (t := s)
  have hm (t : ℝ≥0) := (hg.hasGaussianLaw_eval t).memLp_two
  refine ⟨hL.aemeasurable, ?_⟩
  rw [hL.map_eq_gaussianReal, integral_sub ((hm t).integrable one_le_two)
    ((hm s).integrable one_le_two), h0, h0, sub_zero, variance_fun_sub (hm t) (hm s),
    ← covariance_self (hg.aemeasurable t), ← covariance_self (hg.aemeasurable s), hcov, hcov,
    hcov, fbmCov_self hH, fbmCov_self hH, fbmCov, abs_sub_comm]
  congr 2
  ring

namespace IsFractionalBrownianMotion

/-- The values are square-integrable. -/
lemma memLp_two (hB : IsFractionalBrownianMotion H B P) (t : ℝ≥0) : MemLp (B t) 2 P :=
  (hB.isGaussianProcess.hasGaussianLaw_eval t).memLp_two

/-- For `H > 0` the process starts from `0` almost surely. -/
lemma ae_zero_eq_zero (hB : IsFractionalBrownianMotion H B P) (hH : 0 < H) : B 0 =ᵐ[P] 0 := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have h : Var[B 0; P] = 0 := by
    rw [← covariance_self (hB.isGaussianProcess.aemeasurable 0), hB.covariance_eq,
      fbmCov_self hH, NNReal.coe_zero, Real.zero_rpow (by positivity)]
  filter_upwards [ae_eq_integral_of_variance_eq_zero (hB.memLp_two 0) h] with ω hω
  rw [hω, hB.integral_eq_zero, Pi.zero_apply]

/-- For `H > 0` the increment from `s` to `t` is centred Gaussian with variance `|t − s|²ᴴ`. -/
lemma hasLaw_sub (hB : IsFractionalBrownianMotion H B P) (hH : 0 < H) (s t : ℝ≥0) :
    HasLaw (fun ω ↦ B t ω - B s ω)
      (gaussianReal 0 (|(t : ℝ) - s| ^ (2 * H)).toNNReal) P :=
  hasLaw_sub_of_covariance_eq hB.isGaussianProcess hB.integral_eq_zero hB.covariance_eq hH s t

/-- For `H > 0` the mean square of an increment is `|t − s|²ᴴ`. -/
theorem integral_sq_sub (hB : IsFractionalBrownianMotion H B P) (hH : 0 < H) (s t : ℝ≥0) :
    ∫ ω, (B t ω - B s ω) ^ 2 ∂P = |(t : ℝ) - s| ^ (2 * H) := by
  have h := (hB.hasLaw_sub hH s t).integral_comp (f := fun x ↦ x ^ 2) (by fun_prop)
  simp only [Function.comp_def] at h
  rw [h, MathFinLib.integral_sq_gaussianReal, Real.coe_toNNReal _ (by positivity)]

/-- For `H > 0` two adjacent increments over steps of the same length `d ≥ 0` have covariance
`(2²ᴴ⁻¹ − 1) d²ᴴ`. The factor is positive for `H > 1/2`, zero for `H = 1/2` and negative for
`H < 1/2`. -/
theorem covariance_sub_sub (hB : IsFractionalBrownianMotion H B P) (hH : 0 < H) {s t u : ℝ≥0}
    {d : ℝ} (hd : 0 ≤ d) (hst : (t : ℝ) - s = d) (htu : (u : ℝ) - t = d) :
    cov[fun ω ↦ B t ω - B s ω, fun ω ↦ B u ω - B t ω; P]
      = (2 ^ (2 * H - 1) - 1) * d ^ (2 * H) := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have h2 : (u : ℝ) - s = 2 * d := by linarith
  have hut : MemLp (fun ω ↦ B u ω - B t ω) 2 P := (hB.memLp_two u).sub (hB.memLp_two t)
  rw [covariance_fun_sub_left (hB.memLp_two t) (hB.memLp_two s) hut,
    covariance_fun_sub_right (hB.memLp_two t) (hB.memLp_two u) (hB.memLp_two t),
    covariance_fun_sub_right (hB.memLp_two s) (hB.memLp_two u) (hB.memLp_two t),
    hB.covariance_eq, hB.covariance_eq, hB.covariance_eq, hB.covariance_eq, fbmCov_self hH,
    fbmCov, fbmCov, fbmCov, h2, hst, htu, abs_of_nonneg hd, abs_of_nonneg (by positivity),
    Real.mul_rpow two_pos.le hd, Real.rpow_sub_one two_ne_zero]
  ring

/-- **The mean of the sum of the squared increments** over `n ≠ 0` equal steps of `[0, T]` is
`T²ᴴ n¹⁻²ᴴ`, for `H > 0`. -/
theorem integral_sqSum (hB : IsFractionalBrownianMotion H B P) (hH : 0 < H) (T : ℝ≥0) {n : ℕ}
    (hn : n ≠ 0) :
    ∫ ω, sqSum B (unifPart T n) n ω ∂P = (T : ℝ) ^ (2 * H) * (n : ℝ) ^ (1 - 2 * H) := by
  have hi (k : ℕ) : Integrable (fun ω ↦
      (B (unifPart T n (k + 1)) ω - B (unifPart T n k) ω) ^ 2) P :=
    ((hB.memLp_two _).sub (hB.memLp_two _)).integrable_sq
  simp only [sqSum]
  rw [integral_finsetSum _ fun k _ ↦ hi k]
  simp only [hB.integral_sq_sub hH, unifPart_succ_sub]
  have hn' : (0 : ℝ) < n := by positivity
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, abs_of_nonneg (by positivity),
    Real.div_rpow T.coe_nonneg hn'.le, Real.rpow_sub hn', Real.rpow_one]
  ring

/-- For `H = 1/2` the mean of the sum of the squared increments over `n ≠ 0` equal steps is `T`. -/
theorem integral_sqSum_half (hB : IsFractionalBrownianMotion (1 / 2) B P) (T : ℝ≥0) {n : ℕ}
    (hn : n ≠ 0) : ∫ ω, sqSum B (unifPart T n) n ω ∂P = T := by
  rw [hB.integral_sqSum one_half_pos T hn, mul_one_div_cancel two_ne_zero, sub_self, Real.rpow_one,
    Real.rpow_zero, mul_one]

/-- For `H > 1/2` the mean of the sum of the squared increments over `n` equal steps of `[0, T]`
tends to `0`. -/
theorem tendsto_integral_sqSum_zero (hB : IsFractionalBrownianMotion H B P) (hH : 1 / 2 < H)
    (T : ℝ≥0) : Tendsto (fun n ↦ ∫ ω, sqSum B (unifPart T n) n ω ∂P) atTop (𝓝 0) := by
  have h := ((tendsto_rpow_neg_atTop (y := 2 * H - 1) (by linarith)).comp
    tendsto_natCast_atTop_atTop).const_mul ((T : ℝ) ^ (2 * H))
  rw [mul_zero] at h
  refine h.congr' ((eventually_ne_atTop 0).mono fun n hn ↦ ?_)
  beta_reduce
  rw [hB.integral_sqSum (by linarith) T hn, Function.comp_apply, neg_sub]

/-- For `0 < H < 1/2` and `T > 0` the mean of the sum of the squared increments over `n` equal steps
of `[0, T]` tends to `∞`. -/
theorem tendsto_integral_sqSum_atTop (hB : IsFractionalBrownianMotion H B P) (hH : 0 < H)
    (hH' : H < 1 / 2) {T : ℝ≥0} (hT : 0 < T) :
    Tendsto (fun n ↦ ∫ ω, sqSum B (unifPart T n) n ω ∂P) atTop atTop := by
  have h := ((tendsto_rpow_atTop (y := 1 - 2 * H) (by linarith)).comp
    tendsto_natCast_atTop_atTop).const_mul_atTop (r := (T : ℝ) ^ (2 * H)) (by positivity)
  refine h.congr' ((eventually_ne_atTop 0).mono fun n hn ↦ ?_)
  beta_reduce
  rw [hB.integral_sqSum hH T hn, Function.comp_apply]

end IsFractionalBrownianMotion

/-- Fractional Brownian motion with `H = 1/2` is Brownian motion. -/
theorem isFractionalBrownianMotion_half_iff :
    IsFractionalBrownianMotion (1 / 2) B P ↔ IsBrownianReal B P := by
  have hc (s t : ℝ≥0) : fbmCov (1 / 2) s t = min (s : ℝ) t := by
    rw [fbmCov, mul_one_div_cancel two_ne_zero, Real.rpow_one, Real.rpow_one, Real.rpow_one]
    rcases le_total s t with h | h
    · have h' : (s : ℝ) ≤ t := h
      rw [abs_of_nonneg (by linarith), min_eq_left h']; ring
    · have h' : (t : ℝ) ≤ s := h
      rw [abs_of_nonpos (by linarith), min_eq_right h']; ring
  constructor
  · intro h
    exact ⟨h.isGaussianProcess.isPreBrownianReal_of_covariance h.integral_eq_zero
      fun s t _ ↦ by rw [h.covariance_eq, hc]; simp_all, h.continuous⟩
  · intro h
    exact ⟨h.isGaussianProcess, h.integral_eval, fun s t ↦ by
      rw [h.covariance_eval, hc]; simp, h.cont⟩

/-! ### Existence -/

/-- `(1 − cos (x u)) u⁻¹⁻²ᴴ` is integrable on `(0, ∞)` for `0 < H < 1`. -/
lemma integrableOn_one_sub_cos_mul_rpow (hH : 0 < H) (hH' : H < 1) (x : ℝ) :
    IntegrableOn (fun u : ℝ ↦ (1 - Real.cos (x * u)) * u ^ (-(1 + 2 * H))) (Ioi 0) := by
  have hm : Measurable fun u : ℝ ↦ (1 - Real.cos (x * u)) * u ^ (-(1 + 2 * H)) := by fun_prop
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · have h : IntegrableOn (fun u : ℝ ↦ x ^ 2 / 2 * u ^ (1 - 2 * H)) (Ioc 0 1) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))).const_mul _
    refine h.mono' hm.aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ ?_)
    have h1 := Real.one_sub_sq_div_two_le_cos (x := x * u)
    have h2 := Real.cos_le_one (x * u)
    have h3 : u ^ (1 - 2 * H) = u ^ 2 * u ^ (-(1 + 2 * H)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hu.1]; congr 1; push_cast; ring
    rw [Real.norm_of_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hu.1.le _)), h3,
      ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (Real.rpow_nonneg hu.1.le _)
  · refine ((integrableOn_Ioi_rpow_of_lt (a := -(1 + 2 * H)) (by linarith)
      zero_lt_one).const_mul 2).mono' hm.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦ ?_)
    have hu0 : (0 : ℝ) ≤ u := zero_le_one.trans (le_of_lt hu)
    have h1 := Real.neg_one_le_cos (x * u)
    have h2 := Real.cos_le_one (x * u)
    rw [Real.norm_of_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hu0 _))]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hu0 _)

/-- For `H > 0`, by the substitution `v = |x| u`, the integral of `(1 − cos (x u)) u⁻¹⁻²ᴴ` over
`(0, ∞)` is `|x|²ᴴ` times its value at `x = 1`. The integrals are finite for `H < 1`. For `H ≥ 1`
and `x ≠ 0` they diverge, and both sides are the junk value `0`. -/
lemma integral_one_sub_cos_mul_rpow (hH : 0 < H) (x : ℝ) :
    ∫ u in Ioi (0 : ℝ), (1 - Real.cos (x * u)) * u ^ (-(1 + 2 * H))
      = |x| ^ (2 * H) * ∫ u in Ioi (0 : ℝ), (1 - Real.cos u) * u ^ (-(1 + 2 * H)) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Real.zero_rpow (show 2 * H ≠ 0 by positivity)]
  have hx' : 0 < |x| := abs_pos.2 hx
  have h := integral_comp_mul_left_Ioi
    (fun u : ℝ ↦ (1 - Real.cos u) * u ^ (-(1 + 2 * H))) 0 hx'
  rw [mul_zero, smul_eq_mul] at h
  have e : ∫ u in Ioi (0 : ℝ), (1 - Real.cos (|x| * u)) * (|x| * u) ^ (-(1 + 2 * H))
      = |x| ^ (-(1 + 2 * H)) *
        ∫ u in Ioi (0 : ℝ), (1 - Real.cos (x * u)) * u ^ (-(1 + 2 * H)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    have hc : Real.cos (|x| * u) = Real.cos (x * u) := by
      rw [← Real.cos_abs (x * u), abs_mul, abs_of_pos hu]
    simp only [hc, Real.mul_rpow hx'.le hu.le]
    ring
  rw [e] at h
  have h1 : |x| ^ (1 + 2 * H) * |x| ^ (-(1 + 2 * H)) = 1 := by
    rw [← Real.rpow_add hx', add_neg_cancel, Real.rpow_zero]
  have h2 : |x| ^ (1 + 2 * H) = |x| * |x| ^ (2 * H) := by
    rw [Real.rpow_add hx', Real.rpow_one]
  calc _ = |x| ^ (1 + 2 * H) * (|x| ^ (-(1 + 2 * H)) *
        ∫ u in Ioi (0 : ℝ), (1 - Real.cos (x * u)) * u ^ (-(1 + 2 * H))) := by
        rw [← mul_assoc, h1, one_mul]
    _ = _ := by rw [h, h2]; field_simp

/-- The integral of `(1 − cos u) u⁻¹⁻²ᴴ` over `(0, ∞)` is positive for `0 < H < 1`. -/
lemma integral_one_sub_cos_mul_rpow_pos (hH : 0 < H) (hH' : H < 1) :
    0 < ∫ u in Ioi (0 : ℝ), (1 - Real.cos u) * u ^ (-(1 + 2 * H)) := by
  have hi : IntegrableOn (fun u : ℝ ↦ (1 - Real.cos u) * u ^ (-(1 + 2 * H))) (Ioi 0) := by
    simpa only [one_mul] using integrableOn_one_sub_cos_mul_rpow hH hH' 1
  have h0 : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ (1 - Real.cos u) * u ^ (-(1 + 2 * H)) := fun u hu ↦
    mul_nonneg (sub_nonneg.2 (Real.cos_le_one u)) (Real.rpow_nonneg (le_of_lt hu) _)
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_mem measurableSet_Ioi).mono h0) hi]
  refine lt_of_lt_of_le (by simp : 0 < volume (Ioo (0 : ℝ) 1)) (measure_mono fun u hu ↦ ⟨?_, hu.1⟩)
  have hc : Real.cos u < 1 := by
    rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl
      (hu.2.le.trans (one_le_two.trans Real.two_le_pi)) hu.1
  exact (mul_pos (sub_pos.2 hc) (Real.rpow_pos_of_pos hu.1 _)).ne'

/-- **The covariance of fractional Brownian motion is positive semidefinite** for `0 < H < 1`: up to
a positive factor the quadratic form is
`∫₀^∞ ((∑ cᵢ (1 − cos (tᵢ u)))² + (∑ cᵢ sin (tᵢ u))²) u⁻¹⁻²ᴴ du`. -/
theorem posSemidef_fbmCov (hH : 0 < H) (hH' : H < 1) (I : Finset ℝ≥0) :
    (Matrix.of fun i j : I ↦ fbmCov H i j).PosSemidef := by
  set w : ℝ → ℝ := fun u ↦ u ^ (-(1 + 2 * H))
  set C : ℝ := ∫ u in Ioi (0 : ℝ), (1 - Real.cos u) * w u with hC
  have hC0 : 0 < C := integral_one_sub_cos_mul_rpow_pos hH hH'
  have hi (x : ℝ) := integrableOn_one_sub_cos_mul_rpow hH hH' x
  have hk (s t : ℝ≥0) : fbmCov H s t * (2 * C) = ∫ u in Ioi (0 : ℝ),
      ((1 - Real.cos (s * u)) * w u + (1 - Real.cos (t * u)) * w u
        - (1 - Real.cos ((t - s : ℝ) * u)) * w u) := by
    rw [integral_sub (f := fun u ↦ (1 - Real.cos (s * u)) * w u + (1 - Real.cos (t * u)) * w u)
      ((hi _).add (hi _)) (hi _), integral_add (hi _) (hi _),
      integral_one_sub_cos_mul_rpow hH, integral_one_sub_cos_mul_rpow hH,
      integral_one_sub_cos_mul_rpow hH,
      abs_of_nonneg s.coe_nonneg, abs_of_nonneg t.coe_nonneg, hC, fbmCov]
    ring
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.IsHermitian.ext fun i j ↦ ?_)
    fun c ↦ ?_
  · simp only [Matrix.of_apply, star_trivial, fbmCov, abs_sub_comm]
    ring
  have hq : (star c ⬝ᵥ (Matrix.of fun i j : I ↦ fbmCov H i j).mulVec c) * (2 * C)
      = ∫ u in Ioi (0 : ℝ), ((∑ i, c i * (1 - Real.cos (i.1 * u))) ^ 2
          + (∑ i, c i * Real.sin (i.1 * u)) ^ 2) * w u := by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial, Finset.sum_mul,
      Finset.mul_sum, mul_assoc]
    have hk' (i j : I) : c i * (fbmCov H i j * (c j * (2 * C))) = ∫ u in Ioi (0 : ℝ), c i * c j *
        ((1 - Real.cos (i.1 * u)) * w u + (1 - Real.cos (j.1 * u)) * w u
          - (1 - Real.cos ((j.1 - i.1 : ℝ) * u)) * w u) := by
      rw [integral_const_mul, ← hk]; ring
    simp only [hk']
    have hi' (i j : I) : IntegrableOn (fun u ↦ c i * c j *
        ((1 - Real.cos (i.1 * u)) * w u + (1 - Real.cos (j.1 * u)) * w u
          - (1 - Real.cos ((j.1 - i.1 : ℝ) * u)) * w u)) (Ioi 0) :=
      (((hi i.1).add (hi j.1)).sub (hi (j.1 - i.1 : ℝ))).const_mul (c i * c j)
    rw [← Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ hi' i j,
      ← integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hi' i j]
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    beta_reduce
    rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum]
    simp only [← Finset.sum_add_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sub_mul (j.1 : ℝ), Real.cos_sub]
    ring
  refine nonneg_of_mul_nonneg_left (hq ▸ ?_) (by positivity : 0 < 2 * C)
  exact setIntegral_nonneg measurableSet_Ioi fun u hu ↦
    mul_nonneg (by positivity) (Real.rpow_nonneg (le_of_lt hu) _)

/-- **Fractional Brownian motion exists** for `0 < H < 1`, with measurable values and with every
path continuous. -/
theorem exists_isFractionalBrownianMotion (hH : 0 < H) (hH' : H < 1) :
    ∃ (μ : Measure (ℝ≥0 → ℝ)) (B : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ), IsFractionalBrownianMotion H B μ ∧
      (∀ t, Measurable (B t)) ∧ ∀ ω, Continuous (B · ω) := by
  obtain ⟨μ, hg, h0, hcov⟩ :=
    exists_isGaussianProcess_of_posSemidef (fbmCov H) (posSemidef_fbmCov hH hH')
  have := hg.isProbabilityMeasure
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (2 * H))
  have hn1 : 1 < 2 * n * H := by
    rw [div_lt_iff₀ (by positivity)] at hn; linarith
  have hn0 : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; norm_num at hn1)
  have hlaw (s t : ℝ≥0) : HasLaw (fun ω : ℝ≥0 → ℝ ↦ ω s - ω t)
      (gaussianReal 0 ((nndist s t ^ H) ^ 2)) μ := by
    have hv : (|(s : ℝ) - t| ^ (2 * H)).toNNReal = (nndist s t ^ H) ^ 2 := by
      rw [← NNReal.coe_inj, Real.coe_toNNReal _ (by positivity), ← NNReal.rpow_natCast,
        ← NNReal.rpow_mul, NNReal.coe_rpow, coe_nndist, NNReal.dist_eq, Nat.cast_ofNat, mul_comm H]
    exact hv ▸ hasLaw_sub_of_covariance_eq hg h0 hcov hH t s
  have hK : IsKolmogorovProcess (fun t (ω : ℝ≥0 → ℝ) ↦ ω t) μ (2 * n) (2 * n * H)
      (Nat.doubleFactorial (2 * n - 1)) := by
    refine .mk_of_secondCountableTopology (fun t ↦ measurable_pi_apply t) (fun s t ↦ Eq.le ?_)
      (by positivity) (by positivity)
    have h := (hlaw s t).lintegral_comp (f := fun x ↦ (ENNReal.ofReal |x|) ^ (2 * n))
      (by fun_prop)
    have e (ω : ℝ≥0 → ℝ) : edist (ω s) (ω t) ^ (2 * n : ℝ)
        = ENNReal.ofReal |ω s - ω t| ^ (2 * n) := by
      rw [edist_dist, Real.dist_eq, ← ENNReal.rpow_natCast]; norm_cast
    simp only [e]
    refine h.trans ?_
    simp_rw [← fun x ↦ ENNReal.ofReal_pow (abs_nonneg x)]
    rw [← ofReal_integral_eq_lintegral_ofReal]
    · simp_rw [pow_abs_two_mul]
      rw [← centralMoment_of_integral_id_eq_zero _ (by simp),
        centralMoment_fun_two_mul_gaussianReal,
        ENNReal.ofReal_mul (by positivity), mul_comm, edist_nndist, ← NNReal.coe_pow,
        ENNReal.ofReal_coe_nnreal, ← NNReal.rpow_natCast, ← NNReal.rpow_mul,
        ← ENNReal.coe_rpow_of_nonneg _ (by positivity)]
      congr 1
      · simp
      · congr 2; push_cast; ring
    · simp_rw [← Real.norm_eq_abs]
      apply MemLp.integrable_norm_pow'
      exact IsGaussian.memLp_id _ _ (ENNReal.natCast_ne_top (2 * n))
    · exact ae_of_all _ fun _ ↦ by positivity
  obtain ⟨Y, hYm, hYX, hYc⟩ := exists_modification_holder_iSup
    isCoverWithBoundedCoveringNumber_Ico_nnreal (fun _ ↦ hK.IsAEKolmogorovProcess)
    (fun _ ↦ by finiteness) zero_lt_one (fun _ ↦ hn1)
  have hr : 0 < (2 * n * H - 1) / (2 * n) := div_pos (sub_pos.2 hn1) (by positivity)
  have hcont (ω : ℝ≥0 → ℝ) : Continuous fun t ↦ Y t ω := by
    refine continuous_iff_continuousAt.2 fun x ↦ ?_
    obtain ⟨W, hW, C, hC⟩ := hYc ω x ((2 * n * H - 1) / (2 * n) / 2).toNNReal
      (by simpa using half_pos hr) (by
        rw [ciSup_const, Real.coe_toNNReal _ (half_pos hr).le]
        exact half_lt_self hr)
    exact (hC.continuousOn (by simpa using half_pos hr)).continuousAt hW
  have hYcov (s t : ℝ≥0) : cov[Y s, Y t; μ] = fbmCov H s t := by
    rw [← hcov, covariance, covariance, integral_congr_ae (hYX s), integral_congr_ae (hYX t)]
    refine integral_congr_ae ?_
    filter_upwards [hYX s, hYX t] with ω h1 h2
    rw [h1, h2]
  refine ⟨μ, Y, ⟨hg.congr fun t ↦ (hYX t).symm, fun t ↦ (integral_congr_ae (hYX t)).trans (h0 t),
    hYcov, .of_forall hcont⟩, hYm, hcont⟩

end MathFinLib
