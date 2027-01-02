/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, Yang Ye
-/
module

public import MathFinLib.Probability.Brownian.SDE.FractionalKernelResolvent
public import MathFinLib.Probability.Brownian.SDE.VolterraEquation

/-!
# Convolution kernels with Hölder increments in `L²`

A kernel `K` on `[0, ∞)` is taken with an exponent `γ > 0` when it is measurable and for every `T`
there is `C` with

`∫₀ʰ K² ≤ C h^γ` and `∫₀ᵀ (K(r + h) - K(r))² dr ≤ C h^γ` for all `h ≤ T`.

These are the two bounds that the increments of `t ↦ ∫₀ᵗ K(t - s) dB_s` need in mean square. The
kernel may be singular at `0`. For a kernel that is nonnegative and nonincreasing on `(0, ∞)` the
second bound follows from the first. So the fractional kernel `t^(H - 1/2)`, `0 < H ≤ 1/2`, has
the exponent `γ = 2 H`; the case `H = 1/2` is the constant kernel `1`.

## Main definitions

* `IsVolterraKernel K γ`: the two bounds.

## Main results

* `IsVolterraKernel.of_antitoneOn`: for a nonnegative nonincreasing kernel the bound near `0` is
  enough.
* `isVolterraKernel_rpow`: the fractional kernel, and `integral_sq_rpow_kernel` its mass.
* `IsVolterraKernel.integrableOn_sq`: the kernel is square integrable on every `(0, T]`.
* `lintegral_sq_kernel_sub_le`: the mean square distance of two backward kernel sections.
* `IsVolterraKernel.const_mul`: a multiple of such a kernel is such a kernel.
* `integrableOn_sq_fractionalKernel`, `integral_sq_fractionalKernel`: the normalized kernel
  `fractionalKernel α` is square integrable on `(0, T]` for `1/2 < α`, with mass
  `T^(2α - 1) / ((2α - 1) Γ(α)²)`.
* `isVolterraKernel_fractionalKernel`: for `1/2 < α ≤ 1` it has the exponent `2 α - 1`.

## References

* [E. Abi Jaber, M. Larsson and S. Pulido, *Affine Volterra processes*][AbiJaberLarssonPulido2019],
  Assumption 2.5 and Example 2.3

## Tags

convolution kernel, fractional kernel, singular kernel, rough volatility, MSC 45D05, MSC 60G22
-/

@[expose] public section

noncomputable section

namespace MathFinLib.FilteredIto

open MeasureTheory Set
open MathFinLib.ItoIntegralL2 (timeMeasure measurePreserving_add_left_timeMeasure
  measurePreserving_sub_left_timeMeasure setIntegral_timeMeasure_Ioc_eq_intervalIntegral)
open scoped NNReal ENNReal

/-- **A convolution kernel with Hölder increments in `L²`**, of exponent `γ`: on every `[0, T]` the
mass of `K²` on `(0, h]`, and the mean square distance on `(0, T]` of `K` from its translate by
`h`, are at most `C h^γ`. -/
structure IsVolterraKernel (K : ℝ≥0 → ℝ) (γ : ℝ) : Prop where
  /-- The kernel is measurable. -/
  measurable : Measurable K
  /-- The exponent is positive. -/
  pos : 0 < γ
  /-- The two bounds, with one constant for each horizon. -/
  bound : ∀ T : ℝ≥0, ∃ C : ℝ≥0, ∀ h ≤ T,
    ∫⁻ r in Ioc 0 h, ‖K r‖ₑ ^ 2 ∂timeMeasure ≤ C * (h : ℝ≥0∞) ^ γ ∧
    ∫⁻ r in Ioc 0 T, ‖K (r + h) - K r‖ₑ ^ 2 ∂timeMeasure ≤ C * (h : ℝ≥0∞) ^ γ

namespace IsVolterraKernel

variable {K : ℝ≥0 → ℝ} {γ : ℝ}

/-- The mass of `K²` on `(0, T]` is finite. -/
theorem lintegral_sq_ne_top (hK : IsVolterraKernel K γ) (T : ℝ≥0) :
    ∫⁻ r in Ioc 0 T, ‖K r‖ₑ ^ 2 ∂timeMeasure ≠ ∞ := by
  obtain ⟨C, hC⟩ := hK.bound T
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
    (ENNReal.rpow_ne_top_of_nonneg hK.pos.le ENNReal.coe_ne_top)) (hC T le_rfl).1

/-- The kernel is square integrable on every `(0, T]`. -/
theorem integrableOn_sq (hK : IsVolterraKernel K γ) (T : ℝ≥0) :
    IntegrableOn (fun s ↦ K s ^ 2) (Ioc 0 T) timeMeasure := by
  refine ⟨(hK.measurable.pow_const 2).aestronglyMeasurable, ?_⟩
  have h (r : ℝ≥0) : ‖K r ^ 2‖ₑ = ‖K r‖ₑ ^ 2 := by rw [pow_two, eNorm_mul, ← pow_two]
  simp only [HasFiniteIntegral, h]
  exact (hK.lintegral_sq_ne_top T).lt_top

/-- **For a nonincreasing kernel the bound near zero is enough.** Let `K` be measurable,
nonnegative and nonincreasing on `(0, ∞)`, with `∫₀ʰ K² ≤ C h^γ` for `h ≤ T`, for every `T`. -/
theorem of_antitoneOn (hKm : Measurable K) (h0 : ∀ r, 0 < r → 0 ≤ K r)
    (ha : AntitoneOn K (Ioi 0)) (hγ : 0 < γ)
    (h : ∀ T : ℝ≥0, ∃ C : ℝ≥0, ∀ h ≤ T,
      ∫⁻ r in Ioc 0 h, ‖K r‖ₑ ^ 2 ∂timeMeasure ≤ C * (h : ℝ≥0∞) ^ γ) :
    IsVolterraKernel K γ := by
  refine ⟨hKm, hγ, fun T ↦ ?_⟩
  obtain ⟨C, hC⟩ := h T
  refine ⟨C, fun d hd ↦ ⟨hC d hd, le_trans ?_ (hC d hd)⟩⟩
  have hm : Measurable fun r ↦ ‖K r‖ₑ ^ 2 := hKm.eNorm.pow_const 2
  set B := ∫⁻ r in Ioc d (d + T), ‖K r‖ₑ ^ 2 ∂timeMeasure with hB
  have hBfin : B ≠ ∞ := by
    obtain ⟨C', hC'⟩ := h (d + T)
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.rpow_ne_top_of_nonneg hγ.le ENNReal.coe_ne_top))
      ((lintegral_mono_set (Ioc_subset_Ioc_left zero_le)).trans (hC' _ le_rfl))
  have hshift : ∫⁻ r in Ioc 0 T, ‖K (d + r)‖ₑ ^ 2 ∂timeMeasure = B :=
    (measurePreserving_add_left_timeMeasure d T).lintegral_comp hm
  have hpt : ∫⁻ r in Ioc 0 T, (‖K (r + d) - K r‖ₑ ^ 2 + ‖K (d + r)‖ₑ ^ 2) ∂timeMeasure
      ≤ ∫⁻ r in Ioc 0 T, ‖K r‖ₑ ^ 2 ∂timeMeasure := by
    refine setLIntegral_mono' measurableSet_Ioc fun r hr ↦ ?_
    have hrd : 0 < r + d := hr.1.trans_le le_self_add
    have h1 : K (r + d) ≤ K r := ha hr.1 hrd le_self_add
    have h2 : 0 ≤ K (r + d) := h0 _ hrd
    have hsq (a : ℝ) : ‖a‖ₑ ^ 2 = ENNReal.ofReal (a ^ 2) := by
      rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg a), sq_abs]
    rw [add_comm d r, hsq, hsq, hsq, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith [mul_nonneg h2 (sub_nonneg.2 h1)]
  have hsplit : ∫⁻ r in Ioc 0 T, ‖K r‖ₑ ^ 2 ∂timeMeasure
      ≤ ∫⁻ r in Ioc 0 d, ‖K r‖ₑ ^ 2 ∂timeMeasure + B := by
    refine le_trans (lintegral_mono_set fun r hr ↦ ?_) (lintegral_union_le _ _ _)
    rcases le_or_gt r d with h | h
    · exact Or.inl ⟨hr.1, h⟩
    · exact Or.inr ⟨h, hr.2.trans le_add_self⟩
  rw [lintegral_add_right (fun r ↦ ‖K (r + d) - K r‖ₑ ^ 2)
    (g := fun r ↦ ‖K (d + r)‖ₑ ^ 2) (hm.comp (measurable_const_add d)), hshift] at hpt
  exact (ENNReal.add_le_add_iff_right hBfin).1 (hpt.trans hsplit)

/-- A multiple of a kernel with Hölder increments in `L²` has the same exponent. -/
theorem const_mul (hK : IsVolterraKernel K γ) (a : ℝ) :
    IsVolterraKernel (fun t ↦ a * K t) γ := by
  have hi (r : ℝ≥0) (g : ℝ≥0 → ℝ) :
      (∫⁻ s in Ioc 0 r, ‖a * g s‖ₑ ^ 2 ∂timeMeasure) =
        ‖a‖ₑ ^ 2 * ∫⁻ s in Ioc 0 r, ‖g s‖ₑ ^ 2 ∂timeMeasure := by
    simp only [eNorm_mul, mul_pow]
    exact lintegral_const_mul' _ _ (by finiteness)
  refine ⟨hK.measurable.const_mul a, hK.pos, fun T ↦ ?_⟩
  obtain ⟨C, hC⟩ := hK.bound T
  refine ⟨‖a‖₊ ^ 2 * C, fun h hh ↦ ?_⟩
  simp only [← mul_sub, hi, ENNReal.coe_mul, ENNReal.coe_pow, ← eNorm_eq_nnNorm, mul_assoc]
  exact ⟨mul_le_mul' le_rfl (hC h hh).1, mul_le_mul' le_rfl (hC h hh).2⟩

end IsVolterraKernel

/-- The mean square distance of the kernel read backwards from two times. -/
lemma lintegral_sq_kernel_sub_le {K : ℝ≥0 → ℝ} (hKm : Measurable K)
    {C : ℝ≥0∞} {γ : ℝ} {N s t : ℝ≥0}
    (hC : ∀ h ≤ N, ∫⁻ r in Ioc 0 h, ‖K r‖ₑ ^ 2 ∂timeMeasure ≤ C * (h : ℝ≥0∞) ^ γ ∧
      ∫⁻ r in Ioc 0 N, ‖K (r + h) - K r‖ₑ ^ 2 ∂timeMeasure ≤ C * (h : ℝ≥0∞) ^ γ)
    (hst : s ≤ t) (ht : t ≤ N) :
    ∫⁻ u in Ioc 0 t, ‖K (t - u) - (Iic s).indicator (fun u ↦ K (s - u)) u‖ₑ ^ 2 ∂timeMeasure
      ≤ 2 * C * ((t - s : ℝ≥0) : ℝ≥0∞) ^ γ := by
  have hh : t - s ≤ N := tsub_le_self.trans ht
  have hF : Measurable fun r ↦ ‖K r‖ₑ ^ 2 := hKm.eNorm.pow_const 2
  have h1 : ∫⁻ u in Ioc 0 s, ‖K (t - u) - (Iic s).indicator (fun u ↦ K (s - u)) u‖ₑ ^ 2
      ∂timeMeasure ≤ C * ((t - s : ℝ≥0) : ℝ≥0∞) ^ γ := by
    have hm : Measurable fun r ↦ ‖K (r + (t - s)) - K r‖ₑ ^ 2 :=
      ((hKm.comp (measurable_add_const _)).sub hKm).eNorm.pow_const 2
    have h : ∫⁻ u in Ioc 0 s, ‖K (t - u) - (Iic s).indicator (fun u ↦ K (s - u)) u‖ₑ ^ 2
        ∂timeMeasure = ∫⁻ u in Ioc 0 s, ‖K ((s - u) + (t - s)) - K (s - u)‖ₑ ^ 2 ∂timeMeasure :=
      setLIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by
        rw [indicator_of_mem (mem_Iic.2 hu.2), add_comm, tsub_add_tsub_cancel hst hu.2]
    rw [h, (measurePreserving_sub_left_timeMeasure s).lintegral_comp hm]
    exact (lintegral_mono_set (Ioc_subset_Ioc_right (hst.trans ht))).trans (hC _ hh).2
  have h2 : ∫⁻ u in Ioc s t, ‖K (t - u) - (Iic s).indicator (fun u ↦ K (s - u)) u‖ₑ ^ 2
      ∂timeMeasure ≤ C * ((t - s : ℝ≥0) : ℝ≥0∞) ^ γ := by
    set F : ℝ≥0 → ℝ≥0∞ := (Iio (t - s)).indicator fun r ↦ ‖K r‖ₑ ^ 2 with hFdef
    have hFm : Measurable F := hF.indicator measurableSet_Iio
    calc _ ≤ ∫⁻ u in Ioc s t, F (t - u) ∂timeMeasure := by
          refine setLIntegral_mono' measurableSet_Ioc fun u hu ↦ ?_
          have h3 : t - u < t - s := tsub_lt_tsub_left_of_le hu.2 hu.1
          rw [indicator_of_notMem (notMem_Iic.2 hu.1), sub_zero, hFdef,
            indicator_of_mem (mem_Iio.2 h3)]
      _ ≤ ∫⁻ u in Ioc 0 t, F (t - u) ∂timeMeasure :=
          lintegral_mono_set (Ioc_subset_Ioc_left zero_le)
      _ = ∫⁻ r in Ioc 0 t, F r ∂timeMeasure :=
          (measurePreserving_sub_left_timeMeasure t).lintegral_comp hFm
      _ ≤ ∫⁻ r in Ioc 0 (t - s), ‖K r‖ₑ ^ 2 ∂timeMeasure := by
          rw [hFdef, lintegral_indicator measurableSet_Iio,
            Measure.restrict_restrict measurableSet_Iio]
          exact lintegral_mono_set fun r hr ↦ ⟨hr.2.1, le_of_lt hr.1⟩
      _ ≤ _ := (hC _ hh).1
  calc _ ≤ _ := lintegral_mono_set (show Ioc 0 t ⊆ Ioc 0 s ∪ Ioc s t from fun u hu ↦
        (le_or_gt u s).imp (fun h ↦ ⟨hu.1, h⟩) fun h ↦ ⟨h, hu.2⟩)
    _ ≤ _ := lintegral_union_le _ _ _
    _ ≤ C * ((t - s : ℝ≥0) : ℝ≥0∞) ^ γ + C * ((t - s : ℝ≥0) : ℝ≥0∞) ^ γ := add_le_add h1 h2
    _ = _ := by ring

/-- The mass of the squared fractional kernel on `(0, h]`, for `H > 0`. -/
theorem integral_sq_rpow_kernel {H : ℝ} (hH : 0 < H) (h : ℝ≥0) :
    ∫ r in Ioc 0 h, ((r : ℝ) ^ (H - 1 / 2)) ^ 2 ∂timeMeasure = (h : ℝ) ^ (2 * H) / (2 * H) := by
  have h1 : ∫ r in Ioc 0 h, ((r : ℝ) ^ (H - 1 / 2)) ^ 2 ∂timeMeasure
      = ∫ r in Ioc 0 h, (r : ℝ) ^ (2 * H - 1) ∂timeMeasure := by
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
    have hr0 : (0 : ℝ) < r := NNReal.coe_pos.2 hr.1
    rw [← Real.rpow_natCast ((r : ℝ) ^ (H - 1 / 2)) 2, ← Real.rpow_mul hr0.le]
    congr 1
    push_cast
    ring
  rw [h1, setIntegral_timeMeasure_Ioc_eq_intervalIntegral (zero_le (a := h))
    (fun x ↦ x ^ (2 * H - 1)), integral_rpow (Or.inl (by linarith)), NNReal.coe_zero,
    show 2 * H - 1 + 1 = 2 * H by ring, Real.zero_rpow (by positivity), sub_zero]

/-- **The fractional kernel** `t^(H - 1/2)` has Hölder increments in `L²` of exponent `2 H`, for
`0 < H ≤ 1/2`. -/
theorem isVolterraKernel_rpow {H : ℝ} (hH : 0 < H) (hH2 : H ≤ 1 / 2) :
    IsVolterraKernel (fun t : ℝ≥0 ↦ (t : ℝ) ^ (H - 1 / 2)) (2 * H) := by
  have hm : Measurable fun t : ℝ≥0 ↦ (t : ℝ) ^ (H - 1 / 2) := by fun_prop
  refine IsVolterraKernel.of_antitoneOn hm (fun r _ ↦ Real.rpow_nonneg r.2 _)
    (fun a ha b _ hab ↦ Real.rpow_le_rpow_of_nonpos (NNReal.coe_pos.2 ha)
      (NNReal.coe_le_coe.2 hab) (by linarith)) (by linarith) fun _ ↦ ?_
  refine ⟨(2 * H)⁻¹.toNNReal, fun h _ ↦ le_of_eq ?_⟩
  have hsq (r : ℝ≥0) : ‖(r : ℝ) ^ (H - 1 / 2)‖ₑ ^ 2
      = ENNReal.ofReal (((r : ℝ) ^ (H - 1 / 2)) ^ 2) := by
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  have hint : IntegrableOn (fun r : ℝ≥0 ↦ ((r : ℝ) ^ (H - 1 / 2)) ^ 2) (Ioc 0 h) timeMeasure := by
    simpa only [one_mul] using integrableOn_sq_rpow_kernel hH 1 h
  simp only [hsq]
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ sq_nonneg _),
    integral_sq_rpow_kernel hH h, div_eq_inv_mul, ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg h) (by linarith : (0 : ℝ) ≤ 2 * H),
    ENNReal.ofReal_coe_nnreal]
  rfl

/-- The normalized fractional kernel is square integrable on `(0, T]` for `1/2 < α`. -/
theorem integrableOn_sq_fractionalKernel {α : ℝ} (hα : 1 / 2 < α) (T : ℝ≥0) :
    IntegrableOn (fun s ↦ fractionalKernel α s ^ 2) (Ioc 0 T) timeMeasure := by
  simpa only [fractionalKernel, inv_mul_eq_div, show α - 1 / 2 - 1 / 2 = α - 1 by ring] using
    integrableOn_sq_rpow_kernel (H := α - 1 / 2) (by linarith) (Real.Gamma α)⁻¹ T

/-- The mass of the squared normalized fractional kernel on `(0, T]`, for `1/2 < α`. -/
theorem integral_sq_fractionalKernel {α : ℝ} (hα : 1 / 2 < α) (T : ℝ≥0) :
    ∫ s in Ioc 0 T, fractionalKernel α s ^ 2 ∂timeMeasure
      = (T : ℝ) ^ (2 * α - 1) / ((2 * α - 1) * Real.Gamma α ^ 2) := by
  have h := integral_sq_rpow_kernel (H := α - 1 / 2) (by linarith) T
  rw [show α - 1 / 2 - 1 / 2 = α - 1 by ring, show 2 * (α - 1 / 2) = 2 * α - 1 by ring] at h
  simp only [fractionalKernel, div_pow]
  rw [integral_div, h, div_div]

/-- The normalized fractional kernel of order `1/2 < α ≤ 1` has Hölder increments in `L²` of
exponent `2 α - 1`. -/
theorem isVolterraKernel_fractionalKernel {α : ℝ} (hα : 1 / 2 < α) (hα₁ : α ≤ 1) :
    IsVolterraKernel (fractionalKernel α) (2 * α - 1) := by
  have h := (isVolterraKernel_rpow (H := α - 1 / 2) (by linarith) (by linarith)).const_mul
    (Real.Gamma α)⁻¹
  rw [show α - 1 / 2 - 1 / 2 = α - 1 by ring, show 2 * (α - 1 / 2) = 2 * α - 1 by ring] at h
  have e : fractionalKernel α = fun t : ℝ≥0 ↦ (Real.Gamma α)⁻¹ * (t : ℝ) ^ (α - 1) :=
    funext fun _ ↦ (inv_mul_eq_div _ _).symm
  rwa [e]

end MathFinLib.FilteredIto
