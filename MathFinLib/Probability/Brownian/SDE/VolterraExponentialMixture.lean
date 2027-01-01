/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Probability.Analysis.JointVersion
public import MathFinLib.Probability.Brownian.Ito.StochasticFubiniIto
public import MathFinLib.Probability.Brownian.SDE.FractionalResolventMeasure
public import MathFinLib.Probability.Brownian.SDE.VolterraKernel
public import MathFinLib.Probability.Brownian.Wiener.OUKernel
public import MathFinLib.Probability.Brownian.Wiener.WienerIntegralByParts
public import MathFinLib.Probability.Gaussian.IsonormalProcess
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# The fractional kernel as a mixture of exponentials

For `0 < H < 1/2` the fractional kernel `K(t) = t^(H - 1/2) / Γ(H + 1/2)` is a positive mixture of
exponentials for `t > 0`,

`K(t) = ∫₀^∞ e^(-xt) μ(dx)`, `μ(dx) = x^(-H - 1/2) dx / (Γ(H + 1/2) Γ(1/2 - H))`.

So the Riemann–Liouville process `X_t = ∫₀ᵗ K(t - s) dB_s` is the mixture `∫₀^∞ Y^x_t μ(dx)` of the
Ornstein–Uhlenbeck factors `Y^x_t = ∫₀ᵗ e^(-x(t - s)) dB_s`, all driven by the same Brownian motion.
The measure `μ` is infinite, but `∫ ‖Y^x_t‖₂ μ(dx)` is finite, and this is what the stochastic
Fubini theorem asks for.

A finite sum `Σ cᵢ Y^(xᵢ)` is a function of finitely many Ornstein–Uhlenbeck factors. By the Itô
isometry its mean square distance from `X_t` is `∫₀ᵗ (Σ cᵢ e^(-xᵢ u) - K(u))² du`. With nonnegative
weights and positive rates this distance can be made as small as desired, uniformly on `[0, T]`.
The proof takes simple functions that approximate the Bochner integral of the kernels against `μ`.
It gives no rate of convergence and no explicit weights or rates.

The kernel `K` is `FilteredIto.fractionalKernel (H + 1/2)`, and `μ` is `1 / Γ(H + 1/2)` times its
first-kind resolvent measure `fractionalResolventMeasure (H + 1/2)`, a measure on the rates in
`ℝ≥0`.

The process is given here at one time `t`, as a Wiener integral over `(0, t]`.
`Probability/Brownian/SDE/VolterraGaussian.lean` constructs a solution with continuous paths of the
stochastic Volterra equation with the kernel `t^(H - 1/2)` and a constant volatility. With the
volatility `1 / Γ(H + 1/2)` and zero forcing it has the same law at each time. That it is a version
of this Wiener integral is not proved here.

## Main definitions

* `fractionalKernelLp`: `s ↦ K(t - s)` in `L²((0, t])`.
* `mixingMeasure`: the measure `μ` on the rates.

## Main results

* `integral_exp_mixingMeasure`: `K(t) = ∫ e^(-xt) μ(dx)` for `t > 0`.
* `integrable_ouKernelLp`, `integral_ouKernelLp`: the same identity as a Bochner integral in
  `L²((0, t])`.
* `hasLaw_wienerIntegralLp_fractionalKernelLp`: `X_t` is `N(0, t^(2H) / (2H Γ(H + 1/2)²))`.
* `integral_wienerIntegralLp_ouKernelLp`, `exists_ae_eq_integral_ouFactor`: `X_t = ∫ Y^x_t μ(dx)`,
  in `L²` and almost surely.
* `integral_sum_sub_sq`: the mean square error of a finite sum.
* `variance_sum_ouFactor`: the variance of a finite sum with positive rates.
* `exists_sum_integral_sq_le`: finite sums approximate `X` in mean square, uniformly on `[0, T]`.
* `setIntegral_Ioc_comp_sub_left`: the integral over `(0, t]` of a function of `t - s`.
* `memLp_fractionalKernel`: `s ↦ K(t - s)` is in `L²((0, t])` for `α = H + 1/2 > 1/2`.

## References

* [E. Abi Jaber and O. El Euch, *Multifactor approximation of rough volatility
  models*][AbiJaberElEuch2019], equation (1.3), §3.1 and Proposition 3.3

## Tags

fractional kernel, Riemann–Liouville process, rough volatility, Ornstein–Uhlenbeck process, Laplace
transform, Markovian approximation, stochastic Fubini theorem, MSC 60G22, MSC 60H05, MSC 44A10
-/

@[expose] public section

noncomputable section

namespace MathFinLib.FractionalKernel

open MeasureTheory ProbabilityTheory Set Filter Topology
open MathFinLib.FilteredIto (fractionalKernel measurable_fractionalKernel fractionalKernel_nonneg
  fractionalResolventMeasure integrableOn_sq_fractionalKernel integral_sq_fractionalKernel)
open MathFinLib.ItoIntegralL2 (timeMeasure measurableEmbedding_nnrealCoe)
open MathFinLib.StochasticFubini MathFinLib.WienerIntegralL2
open MathFinLib.WienerIntegralIto (integrableOn_timeMeasure_coe_iff)
open scoped NNReal ENNReal InnerProductSpace

/-! ### The mixing measure -/

/-- The **mixing measure** `μ(dx) = x^(-H - 1/2) dx / (Γ(H + 1/2) Γ(1/2 - H))` of the fractional
kernel, on the rates: `1 / Γ(H + 1/2)` times the first-kind resolvent measure of the kernel of order
`H + 1/2`. It is meant for `0 < H < 1/2`. -/
def mixingMeasure (H : ℝ) : Measure ℝ≥0 :=
  ENNReal.ofReal (Real.Gamma (H + 1 / 2))⁻¹ • fractionalResolventMeasure (H + 1 / 2)

instance (H : ℝ) : SFinite (mixingMeasure H) := by
  unfold mixingMeasure fractionalResolventMeasure
  infer_instance

/-- The density of the mixing measure in the real variable. -/
private def mixingDensity (H x : ℝ) : ℝ :=
  x ^ (-H - 1 / 2) / (Real.Gamma (H + 1 / 2) * Real.Gamma (1 / 2 - H))

private lemma measurable_mixingDensity (H : ℝ) : Measurable (mixingDensity H) := by
  unfold mixingDensity
  fun_prop

private lemma mixingDensity_nonneg {H x : ℝ} (hH : 0 < H) (hH2 : H < 1 / 2) (hx : 0 ≤ x) :
    0 ≤ mixingDensity H x :=
  div_nonneg (Real.rpow_nonneg hx _)
    (mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith))).le

private lemma mixingMeasure_eq {H : ℝ} (hH : 0 < H) :
    mixingMeasure H
      = timeMeasure.withDensity fun x : ℝ≥0 ↦ ENNReal.ofReal (mixingDensity H x) := by
  have hG : 0 ≤ (Real.Gamma (H + 1 / 2))⁻¹ :=
    inv_nonneg.2 (Real.Gamma_pos_of_pos (by linarith)).le
  rw [mixingMeasure, fractionalResolventMeasure,
    ← withDensity_smul _ (measurable_fractionalKernel _).ennreal_ofReal]
  congr 1
  funext x
  rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul hG, fractionalKernel, mixingDensity,
    show 1 - (H + 1 / 2) - 1 = -H - 1 / 2 by ring, show 1 - (H + 1 / 2) = 1 / 2 - H by ring]
  congr 1
  ring

private lemma map_coe_timeMeasure :
    timeMeasure.map ((↑) : ℝ≥0 → ℝ) = volume.restrict (Ioi 0) := by
  rw [timeMeasure, measurableEmbedding_nnrealCoe.map_comap, NNReal.range_coe,
    restrict_Ioi_eq_restrict_Ici]

private lemma integral_mixingMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : ℝ} (hH : 0 < H) (hH2 : H < 1 / 2) (f : ℝ → E) :
    ∫ x : ℝ≥0, f x ∂mixingMeasure H = ∫ x in Ioi 0, mixingDensity H x • f x := by
  rw [mixingMeasure_eq hH, integral_withDensity_eq_integral_toReal_smul
    (f := fun x : ℝ≥0 ↦ ENNReal.ofReal (mixingDensity H x))
    ((measurable_mixingDensity H).comp measurable_coe_nnreal_real).ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), ← map_coe_timeMeasure,
    measurableEmbedding_nnrealCoe.integral_map]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [ENNReal.toReal_ofReal (mixingDensity_nonneg hH hH2 x.coe_nonneg)]

private lemma integrable_mixingMeasure_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : ℝ} (hH : 0 < H) (hH2 : H < 1 / 2) (f : ℝ → E) :
    Integrable (fun x : ℝ≥0 ↦ f x) (mixingMeasure H)
      ↔ IntegrableOn (fun x ↦ mixingDensity H x • f x) (Ioi 0) := by
  rw [mixingMeasure_eq hH, integrable_withDensity_iff_integrable_smul'
    (f := fun x : ℝ≥0 ↦ ENNReal.ofReal (mixingDensity H x))
    ((measurable_mixingDensity H).comp measurable_coe_nnreal_real).ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), IntegrableOn, ← map_coe_timeMeasure,
    measurableEmbedding_nnrealCoe.integrable_map_iff]
  refine integrable_congr (ae_of_all _ fun x ↦ ?_)
  simp only [Function.comp_apply,
    ENNReal.toReal_ofReal (mixingDensity_nonneg hH hH2 x.coe_nonneg)]

private lemma ae_mixingMeasure_pos {H : ℝ} (hH : 0 < H) : ∀ᵐ x ∂mixingMeasure H, 0 < x := by
  rw [mixingMeasure_eq hH]
  exact (withDensity_absolutelyContinuous _ _).ae_le
    ((Measure.ae_ne timeMeasure 0).mono fun _ hx ↦ pos_iff_ne_zero.2 hx)

/-- **The fractional kernel is a mixture of exponentials**: `K(t) = ∫₀^∞ e^(-xt) μ(dx)` for
`0 < H < 1/2` and `t > 0`. -/
theorem integral_exp_mixingMeasure {H : ℝ} (hH : 0 < H) (hH2 : H < 1 / 2) {t : ℝ≥0}
    (ht : 0 < t) :
    ∫ x : ℝ≥0, Real.exp (-(x * t)) ∂mixingMeasure H = fractionalKernel (H + 1 / 2) t := by
  have ht' : (0 : ℝ) < t := NNReal.coe_pos.2 ht
  have hG : Real.Gamma (1 / 2 - H) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG' : Real.Gamma (H + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  rw [integral_mixingMeasure hH hH2 fun x ↦ Real.exp (-(x * t))]
  have h : ∫ x in Ioi 0, mixingDensity H x • Real.exp (-(x * t))
      = ∫ x in Ioi 0, (Real.Gamma (H + 1 / 2) * Real.Gamma (1 / 2 - H))⁻¹
        * (x ^ ((1 / 2 - H) - 1) * Real.exp (-(t * x))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    simp only [smul_eq_mul]
    rw [mixingDensity, show (1 / 2 - H) - 1 = -H - 1 / 2 by ring, mul_comm (t : ℝ) x]
    ring
  rw [h, integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith) ht',
    fractionalKernel, one_div (t : ℝ), Real.inv_rpow ht'.le, ← Real.rpow_neg ht'.le,
    show -(1 / 2 - H) = H + 1 / 2 - 1 by ring, eq_div_iff hG', mul_inv]
  rw [show ∀ a b c : ℝ, a⁻¹ * b⁻¹ * (c * b) * a = c * (a⁻¹ * a) * (b⁻¹ * b) by intros; ring,
    inv_mul_cancel₀ hG, inv_mul_cancel₀ hG', mul_one, mul_one]

/-! ### The kernels as `L²` integrands -/

/-- The integral over `(0, t]` does not change when time runs backwards from `t`. -/
theorem _root_.MathFinLib.setIntegral_Ioc_comp_sub_left {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {t : ℝ} (ht : 0 ≤ t) (f : ℝ → E) :
    ∫ s in Ioc 0 t, f (t - s) = ∫ u in Ioc 0 t, f u := by
  rw [← intervalIntegral.integral_of_le ht, ← intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_comp_sub_left, sub_self, sub_zero]

private lemma integrableOn_fractionalKernel_toNNReal_sq {α : ℝ} (hα : 1 / 2 < α) (t : ℝ≥0) :
    IntegrableOn (fun u : ℝ ↦ fractionalKernel α u.toNNReal ^ 2) (Ioc (0 : ℝ) t) := by
  refine integrableOn_timeMeasure_coe_iff.1 ?_
  simpa only [Real.toNNReal_coe] using integrableOn_sq_fractionalKernel hα t

private lemma integral_fractionalKernel_toNNReal_sq {α : ℝ} (hα : 1 / 2 < α) (t : ℝ≥0) :
    ∫ u in Ioc (0 : ℝ) t, fractionalKernel α u.toNNReal ^ 2
      = (t : ℝ) ^ (2 * α - 1) / ((2 * α - 1) * Real.Gamma α ^ 2) := by
  rw [← intervalIntegral.integral_of_le t.coe_nonneg,
    ← MathFinLib.ItoIntegralL2.timeMeasure_Ioc_eq_interval
      (g := fun s ↦ fractionalKernel α s ^ 2)]
  exact integral_sq_fractionalKernel hα t

/-- The kernel `s ↦ K(t - s)` of order `α > 1/2` is in `L²((0, t])`. -/
lemma memLp_fractionalKernel {α : ℝ} (hα : 1 / 2 < α) (t : ℝ≥0) :
    MemLp (fun s : ℝ ↦ fractionalKernel α ((t : ℝ) - s).toNNReal) 2
      (volume.restrict (Ioc (0 : ℝ) t)) := by
  refine (memLp_two_iff_integrable_sq ((measurable_fractionalKernel α).comp
    (measurable_real_toNNReal.comp
      (measurable_const.sub measurable_id))).aestronglyMeasurable).2 ?_
  have h := (((intervalIntegrable_iff_integrableOn_Ioc_of_le t.coe_nonneg).2
    (integrableOn_fractionalKernel_toNNReal_sq hα t)).comp_sub_left t).symm
  simp only [sub_zero, sub_self] at h
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le t.coe_nonneg).1 h

/-- The kernel `s ↦ K(t - s)` as an element of `L²((0, t])`. -/
def fractionalKernelLp {H : ℝ} (hH : 0 < H) (t : ℝ≥0) :
    Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) t)) :=
  (memLp_fractionalKernel (α := H + 1 / 2) (by linarith) t).toLp _

private lemma measurable_uncurry_ouKernel (t : ℝ) :
    Measurable (Function.uncurry fun x : ℝ ↦ ouKernel x t) := by
  unfold ouKernel Function.uncurry
  fun_prop

private lemma norm_ouKernelLp_le_sqrt {x : ℝ} (hx : 0 < x) (t : ℝ≥0) :
    ‖ouKernelLp x t‖ ≤ √t := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [norm_ouKernelLp_sq hx.ne', div_le_iff₀ (by positivity)]
  linarith [Real.add_one_le_exp (-(2 * x * t))]

private lemma norm_ouKernelLp_le_rpow {x : ℝ} (hx : 0 < x) (t : ℝ≥0) :
    ‖ouKernelLp x t‖ ≤ x ^ (-(1 / 2) : ℝ) := by
  refine le_of_sq_le_sq ?_ (Real.rpow_nonneg hx.le _)
  rw [norm_ouKernelLp_sq hx.ne', ← Real.rpow_natCast, ← Real.rpow_mul hx.le,
    show (-(1 / 2) : ℝ) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one,
    div_le_iff₀ (by positivity)]
  have : x⁻¹ * (2 * x) = 2 := by field_simp
  linarith [Real.exp_pos (-(2 * x * t))]

/-- **The Ornstein–Uhlenbeck kernels are Bochner integrable in `L²((0, t])` against the mixing
measure**, for `0 < H < 1/2`, although the measure is infinite: `‖e^(-x(t - ·))‖₂` is at most `√t`
and at most `x^(-1/2)`, so the integrand is bounded by a multiple of `x^(-H - 1/2)` near `0` and of
`x^(-H - 1)` at infinity. The first bound is integrable because `H < 1/2`, the second because
`H > 0`. -/
theorem integrable_ouKernelLp {H : ℝ} (hH : 0 < H) (hH2 : H < 1 / 2) (t : ℝ≥0) :
    Integrable (fun x : ℝ≥0 ↦ ouKernelLp x t) (mixingMeasure H) := by
  have hsm (ν : Measure ℝ) : AEStronglyMeasurable (fun x ↦ ouKernelLp x t) ν :=
    aestronglyMeasurable_toLp_kernel (measurable_uncurry_ouKernel t)
      (fun x ↦ ouKernel_memLp x t) ν
  set G := Real.Gamma (H + 1 / 2) * Real.Gamma (1 / 2 - H) with hG
  have hm (s : Set ℝ) : AEStronglyMeasurable (fun x ↦ mixingDensity H x • ouKernelLp x t)
      (volume.restrict s) :=
    (measurable_mixingDensity H).aestronglyMeasurable.smul (hsm _)
  rw [integrable_mixingMeasure_iff hH hH2 fun x ↦ ouKernelLp x t,
    ← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · have h1 : IntegrableOn (fun x : ℝ ↦ x ^ (-H - 1 / 2) / G * √t) (Ioc 0 1) :=
      (((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))).div_const G).mul_const _
    refine h1.mono' (hm _) ((ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (mixingDensity_nonneg hH hH2 hx.1.le)]
    exact mul_le_mul_of_nonneg_left (norm_ouKernelLp_le_sqrt hx.1 t)
      (mixingDensity_nonneg hH hH2 hx.1.le)
  · have h2 : IntegrableOn (fun x : ℝ ↦ x ^ (-H - 1) / G) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).div_const G
    refine h2.mono' (hm _) ((ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦ ?_)
    have hx0 : 0 < x := one_pos.trans hx
    rw [norm_smul, Real.norm_of_nonneg (mixingDensity_nonneg hH hH2 hx0.le)]
    refine (mul_le_mul_of_nonneg_left (norm_ouKernelLp_le_rpow hx0 t)
      (mixingDensity_nonneg hH hH2 hx0.le)).trans_eq ?_
    rw [mixingDensity, div_mul_eq_mul_div, ← Real.rpow_add hx0]
    congr 2
    ring

private lemma measurable_uncurry_ouKernel_coe (t : ℝ) :
    Measurable (Function.uncurry fun x : ℝ≥0 ↦ ouKernel x t) :=
  (measurable_uncurry_ouKernel t).comp (measurable_coe_nnreal_real.prodMap measurable_id)

private lemma jointIntegrable_ouKernel {H : ℝ} (hH : 0 < H) (hH2 : H < 1 / 2) (t : ℝ≥0) :
    JointIntegrable (fun x : ℝ≥0 ↦ ouKernel x t) (mixingMeasure H)
      (volume.restrict (Ioc (0 : ℝ) t)) :=
  jointIntegrable_of_integrable_lp _ (integrable_ouKernelLp hH hH2 t) _
    (measurable_uncurry_ouKernel_coe t).aestronglyMeasurable
    (ae_of_all _ fun x ↦ (ouKernel_memLp x t).coeFn_toLp)

private lemma fractionalKernelLp_ae_eq {H : ℝ} (hH : 0 < H) (hH2 : H < 1 / 2) (t : ℝ≥0) :
    ⇑(fractionalKernelLp hH t) =ᵐ[volume.restrict (Ioc (0 : ℝ) t)]
      fun s ↦ ∫ x : ℝ≥0, ouKernel x t s ∂mixingMeasure H := by
  have hne : ∀ᵐ s : ℝ ∂volume.restrict (Ioc (0 : ℝ) t), s ≠ t :=
    ae_restrict_of_ae (Measure.ae_ne volume _)
  filter_upwards [(memLp_fractionalKernel (α := H + 1 / 2) (by linarith) t).coeFn_toLp,
    ae_restrict_mem measurableSet_Ioc, hne] with s h hs hst
  have hts : 0 < (t : ℝ) - s := sub_pos.2 (lt_of_le_of_ne hs.2 hst)
  rw [fractionalKernelLp, h, ← integral_exp_mixingMeasure hH hH2 (Real.toNNReal_pos.2 hts),
    Real.coe_toNNReal _ hts.le]
  rfl

/-- **The mixture holds in `L²((0, t])`**: the Bochner integral of the Ornstein–Uhlenbeck kernels
against the mixing measure is the fractional kernel, for `0 < H < 1/2`. -/
theorem integral_ouKernelLp {H : ℝ} (hH : 0 < H) (hH2 : H < 1 / 2) (t : ℝ≥0) :
    ∫ x : ℝ≥0, ouKernelLp x t ∂mixingMeasure H = fractionalKernelLp hH t :=
  Lp.ext ((coeFn_integral_ae_eq _ (integrable_ouKernelLp hH hH2 t) _
    (jointIntegrable_ouKernel hH hH2 t)
    (ae_of_all _ fun x ↦ (ouKernel_memLp x t).coeFn_toLp)).trans
      (fractionalKernelLp_ae_eq hH hH2 t).symm)

/-! ### The process as a mixture of Ornstein–Uhlenbeck factors -/

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ}

/-- **The law of the Riemann–Liouville process at time `t`**: `∫₀ᵗ K(t - s) dB_s` is
`N(0, t^(2H) / (2H Γ(H + 1/2)²))`, for `H > 0`. -/
theorem hasLaw_wienerIntegralLp_fractionalKernelLp (hB : IsPreBrownianReal B μ) {H : ℝ}
    (hH : 0 < H) (t : ℝ≥0) :
    HasLaw (wienerIntegralLp B hB t (fractionalKernelLp hH t))
      (gaussianReal 0 ((t : ℝ) ^ (2 * H) / (2 * H * Real.Gamma (H + 1 / 2) ^ 2)).toNNReal) μ :=
  wienerIntegralLp_hasLaw_gaussian_of_integral_sq hB t _ <| by
    have hα : (1 : ℝ) / 2 < H + 1 / 2 := by linarith
    rw [fractionalKernelLp, (memLp_fractionalKernel hα t).integral_sq_toLp,
      setIntegral_Ioc_comp_sub_left t.coe_nonneg fun u ↦
        fractionalKernel (H + 1 / 2) u.toNNReal ^ 2,
      integral_fractionalKernel_toNNReal_sq hα t, show 2 * (H + 1 / 2) - 1 = 2 * H by ring]

omit [IsProbabilityMeasure μ] in
/-- **The Riemann–Liouville process is a mixture of Ornstein–Uhlenbeck factors**, for
`0 < H < 1/2`: at each time `t`, `∫₀ᵗ K(t - s) dB_s = ∫₀^∞ (∫₀ᵗ e^(-x(t - s)) dB_s) μ(dx)`, a
Bochner integral in `L²`. -/
theorem integral_wienerIntegralLp_ouKernelLp (hB : IsPreBrownianReal B μ) {H : ℝ} (hH : 0 < H)
    (hH2 : H < 1 / 2) (t : ℝ≥0) :
    ∫ x : ℝ≥0, wienerIntegralLp B hB t (ouKernelLp x t) ∂mixingMeasure H
      = wienerIntegralLp B hB t (fractionalKernelLp hH t) :=
  stochFubini_wiener hB t _ (integrable_ouKernelLp hH hH2 t) _ (jointIntegrable_ouKernel hH hH2 t)
    (ae_of_all _ fun x ↦ (ouKernel_memLp x t).coeFn_toLp) _ (fractionalKernelLp_ae_eq hH hH2 t)

/-- **The mixture holds almost surely**, for `0 < H < 1/2` and a time `t`: there is a function
`Y (x, ω)`, jointly measurable, such that for almost every rate `x` the variable
`Y (x, ·)` is a version of the factor `∫₀ᵗ e^(-x(t - s)) dB_s`, and almost surely `x ↦ Y (x, ·)` is
integrable against `μ` with `∫₀ᵗ K(t - s) dB_s = ∫₀^∞ Y (x, ·) μ(dx)`. -/
theorem exists_ae_eq_integral_ouFactor (hB : IsPreBrownianReal B μ) {H : ℝ} (hH : 0 < H)
    (hH2 : H < 1 / 2) (t : ℝ≥0) :
    ∃ Y : ℝ≥0 × Ω → ℝ, StronglyMeasurable Y ∧
      (∀ᵐ x ∂mixingMeasure H, (fun ω ↦ Y (x, ω)) =ᵐ[μ] wienerIntegralLp B hB t (ouKernelLp x t)) ∧
      ∀ᵐ ω ∂μ, Integrable (fun x ↦ Y (x, ω)) (mixingMeasure H) ∧
        wienerIntegralLp B hB t (fractionalKernelLp hH t) ω = ∫ x, Y (x, ω) ∂mixingMeasure H := by
  have hW := (wienerIntegralLp B hB t).integrable_comp (integrable_ouKernelLp hH hH2 t)
  obtain ⟨Y, hYm, hY⟩ := Lp.exists_jointVersion_ae hW.aestronglyMeasurable
  refine ⟨Y, hYm, hY, ?_⟩
  have hY' := hY.mono fun _ h ↦ h.symm
  have hYi := jointIntegrable_of_integrable_lp _ hW (fun x ω ↦ Y (x, ω))
    hYm.aestronglyMeasurable hY'
  rw [← integral_wienerIntegralLp_ouKernelLp hB hH hH2 t]
  exact (Integrable.prod_left_ae hYi).and (coeFn_integral_ae_eq _ hW _ hYi hY')

/-! ### Finite sums of exponentials -/

private lemma norm_sum_sub_sq {H : ℝ} (hH : 0 < H) {ι : Type*} (s : Finset ι) (c x : ι → ℝ)
    (t : ℝ≥0) :
    ‖∑ i ∈ s, c i • ouKernelLp (x i) t - fractionalKernelLp hH t‖ ^ 2
      = ∫ u in Ioc (0 : ℝ) t,
        (∑ i ∈ s, c i * Real.exp (-(x i * u))
          - fractionalKernel (H + 1 / 2) u.toNNReal) ^ 2 := by
  rw [lp_two_norm_sq, ← setIntegral_Ioc_comp_sub_left t.coe_nonneg fun u ↦
    (∑ i ∈ s, c i * Real.exp (-(x i * u)) - fractionalKernel (H + 1 / 2) u.toNNReal) ^ 2]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (∑ i ∈ s, c i • ouKernelLp (x i) t) (fractionalKernelLp hH t),
    coeFn_map_sum_smul LinearMap.id s c fun i ↦ ouKernelLp (x i) t,
    (eventually_all_finset s).2 fun i _ ↦ (ouKernel_memLp (x i) t).coeFn_toLp,
    (memLp_fractionalKernel (α := H + 1 / 2) (by linarith) t).coeFn_toLp] with u h1 h2 h3 h4
  rw [h1, Pi.sub_apply, fractionalKernelLp, h4]
  exact congrArg (fun a ↦ (a - _) ^ 2)
    (h2.trans (Finset.sum_congr rfl fun i hi ↦ congrArg (c i * ·) (h3 i hi)))

/-- **The mean square error of a finite sum of factors**, for `H > 0` and any weights and rates:
`E (Σ cᵢ Y^(xᵢ)_t - X_t)² = ∫₀ᵗ (Σ cᵢ e^(-xᵢ u) - K(u))² du`. -/
theorem integral_sum_sub_sq (hB : IsPreBrownianReal B μ) {H : ℝ} (hH : 0 < H) {ι : Type*}
    (s : Finset ι) (c x : ι → ℝ) (t : ℝ≥0) :
    ∫ ω, (∑ i ∈ s, c i * wienerIntegralLp B hB t (ouKernelLp (x i) t) ω
        - wienerIntegralLp B hB t (fractionalKernelLp hH t) ω) ^ 2 ∂μ
      = ∫ u in Ioc (0 : ℝ) t,
        (∑ i ∈ s, c i * Real.exp (-(x i * u))
          - fractionalKernel (H + 1 / 2) u.toNNReal) ^ 2 := by
  rw [← norm_sum_sub_sq hH s c x t, ← wienerIntegralLp_norm hB t, map_sub, lp_two_norm_sq]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_map_sum_smul (wienerIntegralLp B hB t) s c fun i ↦ ouKernelLp (x i) t,
    Lp.coeFn_sub (wienerIntegralLp B hB t (∑ i ∈ s, c i • ouKernelLp (x i) t))
      (wienerIntegralLp B hB t (fractionalKernelLp hH t))] with ω h1 h2
  rw [h2, Pi.sub_apply, h1]

/-- **The variance of a finite sum of factors** with positive rates:
`Var (Σ cᵢ Y^(xᵢ)_t) = Σᵢ Σⱼ cᵢ cⱼ (1 - e^(-(xᵢ + xⱼ) t)) / (xᵢ + xⱼ)`. -/
theorem variance_sum_ouFactor (hB : IsPreBrownianReal B μ) {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) {x : ι → ℝ} (hx : ∀ i ∈ s, 0 < x i) (t : ℝ≥0) :
    Var[fun ω ↦ ∑ i ∈ s, c i * wienerIntegralLp B hB t (ouKernelLp (x i) t) ω; μ]
      = ∑ i ∈ s, ∑ j ∈ s, c i * c j * ((1 - Real.exp (-((x i + x j) * t))) / (x i + x j)) := by
  rw [← variance_congr
      (coeFn_map_sum_smul (wienerIntegralLp B hB t) s c fun i ↦ ouKernelLp (x i) t),
    ← covariance_self (Lp.aestronglyMeasurable _).aemeasurable, covariance_wienerIntegralLp hB,
    sum_inner]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [real_inner_smul_left, real_inner_smul_right,
    inner_ouKernelLp (add_pos (hx i hi) (hx j hj)).ne' t, mul_assoc]

/-- The fractional kernel is in the closure in `L²((0, T])` of the finite sums of exponentials with
nonnegative weights and positive rates: the simple functions that approximate the Bochner integral
`integral_ouKernelLp` take their values among the Ornstein–Uhlenbeck kernels and `0`. -/
private lemma fractionalKernelLp_mem_closure {H : ℝ} (hH : 0 < H) (hH2 : H < 1 / 2) (T : ℝ≥0) :
    fractionalKernelLp hH T ∈
      closure (Submodule.span ℝ≥0 ((fun x : ℝ ↦ ouKernelLp x T) '' Ioi 0) : Set _) := by
  let : MeasurableSpace (Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) T))) := borel _
  have : BorelSpace (Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) T))) := ⟨rfl⟩
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  set φ := fun x : ℝ≥0 ↦ ouKernelLp x T with hφ
  have hφm : Measurable φ :=
    measurable_toLp_kernel (measurable_uncurry_ouKernel_coe T) fun x ↦ ouKernel_memLp x T
  have hφi : Integrable φ (mixingMeasure H) := integrable_ouKernelLp hH hH2 T
  have h0 : (0 : Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) T))) ∈ insert 0 (φ '' Ioi 0) :=
    mem_insert _ _
  have h := tendsto_integral_approxOn_of_measurable hφi hφm (s := insert 0 (φ '' Ioi 0))
    ((ae_mixingMeasure_pos hH).mono fun x hx ↦
      subset_closure (mem_insert_of_mem _ (mem_image_of_mem φ hx))) h0 (integrable_zero _ _ _)
  rw [integral_ouKernelLp hH hH2 T] at h
  refine mem_closure_of_tendsto h (Eventually.of_forall fun n ↦ ?_)
  rw [SimpleFunc.integral_eq_integral _
      (SimpleFunc.integrable_approxOn hφm hφi h0 (integrable_zero _ _ _) n),
    SimpleFunc.integral_eq_sum _
      (SimpleFunc.integrable_approxOn hφm hφi h0 (integrable_zero _ _ _) n)]
  refine Submodule.sum_mem _ fun y hy ↦ ?_
  obtain ⟨x, rfl⟩ := SimpleFunc.mem_range.1 hy
  refine Submodule.smul_mem _ (⟨_, measureReal_nonneg⟩ : ℝ≥0) ?_
  rcases SimpleFunc.approxOn_mem hφm h0 n x with h1 | h1
  · rw [h1]
    exact Submodule.zero_mem _
  · obtain ⟨y, hy, hy'⟩ := h1
    exact Submodule.subset_span ⟨y, NNReal.coe_pos.2 hy, hy'⟩

/-- **Finitely many Ornstein–Uhlenbeck factors approximate the Riemann–Liouville process**, for
`0 < H < 1/2`: for every horizon `T` and `ε > 0` there are finitely many positive rates `x` and
nonnegative weights `c x` with `E (Σ c x · Y^x_t - X_t)² ≤ ε` at every `t ≤ T`. -/
theorem exists_sum_integral_sq_le (hB : IsPreBrownianReal B μ) {H : ℝ} (hH : 0 < H)
    (hH2 : H < 1 / 2) (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Finset ℝ) (c : ℝ → ℝ), (∀ x ∈ s, 0 < x ∧ 0 ≤ c x) ∧ ∀ t ≤ T,
      ∫ ω, (∑ x ∈ s, c x * wienerIntegralLp B hB t (ouKernelLp x t) ω
        - wienerIntegralLp B hB t (fractionalKernelLp hH t) ω) ^ 2 ∂μ ≤ ε := by
  obtain ⟨g, hg, hgε⟩ := Metric.mem_closure_iff.1 (fractionalKernelLp_mem_closure hH hH2 T)
    (√ε) (Real.sqrt_pos.2 hε)
  obtain ⟨l, hl, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination ℝ≥0).1 hg
  refine ⟨l.support, fun x ↦ l x, fun x hx ↦ ⟨hl hx, (l x).2⟩, fun t ht ↦ ?_⟩
  have hsum : Finsupp.linearCombination ℝ≥0 (fun x ↦ ouKernelLp x T) l
      = ∑ x ∈ l.support, (l x : ℝ) • ouKernelLp x T := rfl
  have hT := norm_sum_sub_sq hH l.support (fun x ↦ (l x : ℝ)) (fun x ↦ x) T
  rw [integral_sum_sub_sq hB hH l.support (fun x ↦ (l x : ℝ)) (fun x ↦ x) t]
  have hint : IntegrableOn (fun u : ℝ ↦ (∑ x ∈ l.support, (l x : ℝ) * Real.exp (-(x * u))
      - fractionalKernel (H + 1 / 2) u.toNNReal) ^ 2) (Ioc (0 : ℝ) T) :=
    ((MathFinLib.WienerByParts.memLp_kernel (by fun_prop) T).sub ((memLp_two_iff_integrable_sq
      ((measurable_fractionalKernel (H + 1 / 2)).comp
        measurable_real_toNNReal).aestronglyMeasurable).2
          (integrableOn_fractionalKernel_toNNReal_sq (by linarith) T))).integrable_sq
  calc _ ≤ ∫ u in Ioc (0 : ℝ) T, (∑ x ∈ l.support, (l x : ℝ) * Real.exp (-(x * u))
      - fractionalKernel (H + 1 / 2) u.toNNReal) ^ 2 :=
        setIntegral_mono_set hint (ae_of_all _ fun _ ↦ sq_nonneg _)
        (Eventually.of_forall (Ioc_subset_Ioc_right (NNReal.coe_le_coe.2 ht)))
    _ = ‖∑ x ∈ l.support, (l x : ℝ) • ouKernelLp x T - fractionalKernelLp hH T‖ ^ 2 := hT.symm
    _ ≤ √ε ^ 2 := by
      rw [← hsum, ← dist_eq_norm, dist_comm]
      gcongr
    _ = ε := Real.sq_sqrt hε.le

end MathFinLib.FractionalKernel
