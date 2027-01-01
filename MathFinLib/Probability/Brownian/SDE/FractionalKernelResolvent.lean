/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Brownian.Ito.TimeMeasureIntegral
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# The Abel semigroup and its first-kind resolvent

At positive times, the convolution of the normalized kernels of orders `α` and `β` is the
kernel of order `α + β`. For `0 < α < 1`, the kernel of order `1 - α` is therefore the
first-kind resolvent density of the kernel of order `α`. The rough variance kernel uses
`α = H + 1 / 2`. These are deterministic identities, not a weak existence result.

## Main definitions

* `fractionalKernel`: the kernel `t^(α - 1) / Γ(α)` on nonnegative time.

## Main results

* `integral_rpow_mul_sub_rpow`: the real scaled Beta integral in the form used by convolution.
* `integral_fractionalKernel_convolution`: the Abel semigroup identity on `timeMeasure`.
* `integrableOn_fractionalKernel_convolution`: the convolution integrand is integrable.
* `integral_fractionalKernel_complement`: both orders of convolution with the complementary
  kernel give `1` at every positive time.
* `integrableOn_fractionalKernel`, `fractionalKernel_antitoneOn`: local integrability for positive
  orders and monotonicity on positive times for orders in `(0, 1]`.

## References

* [E. Abi Jaber, M. Larsson and S. Pulido, *Affine Volterra processes*][AbiJaberLarssonPulido2019],
  Theorem 3.6 and Example 3.7.

## Tags

fractional kernel, Abel convolution, resolvent of the first kind, MSC 45D05
-/

@[expose] public section

noncomputable section

namespace MathFinLib.FilteredIto

open MeasureTheory Set
open MathFinLib.ItoIntegralL2 (timeMeasure setIntegral_timeMeasure_Ioc_eq_intervalIntegral)
open scoped NNReal

/-- The normalized fractional kernel of order `α`, with the real-power convention at zero. -/
def fractionalKernel (α : ℝ) (t : ℝ≥0) : ℝ := (t : ℝ) ^ (α - 1) / Real.Gamma α

@[simp] theorem fractionalKernel_one (t : ℝ≥0) : fractionalKernel 1 t = 1 := by
  simp [fractionalKernel, Real.Gamma_one]

theorem measurable_fractionalKernel (α : ℝ) : Measurable (fractionalKernel α) :=
  (measurable_coe_nnreal_real.pow_const _).div_const _

theorem fractionalKernel_nonneg {α : ℝ} (hα : 0 < α) (t : ℝ≥0) :
    0 ≤ fractionalKernel α t :=
  div_nonneg (Real.rpow_nonneg t.coe_nonneg _) (Real.Gamma_pos_of_pos hα).le

theorem fractionalKernel_pos {α : ℝ} {t : ℝ≥0} (hα : 0 < α) (ht : 0 < t) :
    0 < fractionalKernel α t :=
  div_pos (Real.rpow_pos_of_pos (NNReal.coe_pos.2 ht) _) (Real.Gamma_pos_of_pos hα)

/-- A fractional kernel of order in `(0, 1]` is nonincreasing away from zero. -/
theorem fractionalKernel_antitoneOn {α : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1) :
    AntitoneOn (fractionalKernel α) (Ioi 0) := by
  intro x hx y _ hxy
  exact div_le_div_of_nonneg_right
    (Real.rpow_le_rpow_of_nonpos (NNReal.coe_pos.2 hx) (NNReal.coe_le_coe.2 hxy)
      (sub_nonpos.mpr hα₁)) (Real.Gamma_pos_of_pos hα).le

/-- The real scaled Beta integral on `(0,t]` with exponents `β-1` and `α-1`.
The integrand uses ordinary real powers, including at the endpoints. -/
theorem integral_rpow_mul_sub_rpow {α β t : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (ht : 0 < t) :
    (∫ s in (0 : ℝ)..t, s ^ (β - 1) * (t - s) ^ (α - 1)) =
      t ^ (α + β - 1) * (Real.Gamma β * Real.Gamma α / Real.Gamma (α + β)) := by
  have hα' : 0 < (α : ℂ).re := by simpa only [Complex.ofReal_re] using hα
  have hβ' : 0 < (β : ℂ).re := by simpa only [Complex.ofReal_re] using hβ
  have hAE : (fun s : ℝ ↦ ((s ^ (β - 1) * (t - s) ^ (α - 1) : ℝ) : ℂ)) =ᵐ[
      volume.restrict (Ioo 0 t)]
      fun s ↦ (s : ℂ) ^ ((β : ℂ) - 1) * ((t : ℂ) - (s : ℂ)) ^ ((α : ℂ) - 1) := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo : MeasurableSet (Ioo 0 t))]
      with s hs
    simp only [Complex.ofReal_mul, Complex.ofReal_cpow hs.1.le,
      Complex.ofReal_cpow (sub_nonneg.mpr hs.2.le), Complex.ofReal_sub, Complex.ofReal_one]
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  calc
    (∫ s in (0 : ℝ)..t, ((s ^ (β - 1) * (t - s) ^ (α - 1) : ℝ) : ℂ)) =
        ∫ s in (0 : ℝ)..t, (s : ℂ) ^ ((β : ℂ) - 1) * ((t : ℂ) - (s : ℂ)) ^ ((α : ℂ) - 1) := by
      simp only [intervalIntegral.integral_of_le ht.le]
      rw [← Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := volume) (a := 0) (b := t))]
      exact integral_congr_ae hAE
    _ = _ := by
      rw [Complex.betaIntegral_scaled (β : ℂ) (α : ℂ) ht,
        Complex.betaIntegral_eq_Gamma_mul_div _ _ hβ' hα',
        add_comm (β : ℂ) (α : ℂ), ← Complex.ofReal_add α β]
      simp only [Complex.Gamma_ofReal, Complex.ofReal_mul, Complex.ofReal_div,
        Complex.ofReal_cpow ht.le, Complex.ofReal_sub, Complex.ofReal_one]

/-- **The Abel semigroup.** At positive times the convolution of fractional kernels of positive
orders is the fractional kernel of the sum of their orders. -/
theorem integral_fractionalKernel_convolution {α β : ℝ} {t : ℝ≥0}
    (hα : 0 < α) (hβ : 0 < β) (ht : 0 < t) :
    (∫ s in Ioc 0 t, fractionalKernel α (t - s) * fractionalKernel β s ∂timeMeasure) =
      fractionalKernel (α + β) t := by
  have hΓ : Real.Gamma β * Real.Gamma α ≠ 0 :=
    mul_ne_zero (Real.Gamma_pos_of_pos hβ).ne' (Real.Gamma_pos_of_pos hα).ne'
  calc
    _ = ∫ s in Ioc 0 t, (s : ℝ) ^ (β - 1) * ((t : ℝ) - (s : ℝ)) ^ (α - 1) /
        (Real.Gamma β * Real.Gamma α) ∂timeMeasure := by
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      rw [mul_comm, fractionalKernel, fractionalKernel, NNReal.coe_sub hs.2, div_mul_div_comm]
    _ = _ := by
      rw [setIntegral_timeMeasure_Ioc_eq_intervalIntegral zero_le
        (fun s ↦ s ^ (β - 1) * ((t : ℝ) - s) ^ (α - 1) / (Real.Gamma β * Real.Gamma α)),
        NNReal.coe_zero, intervalIntegral.integral_div,
        integral_rpow_mul_sub_rpow hα hβ (NNReal.coe_pos.2 ht), fractionalKernel,
        ← mul_div_assoc, div_right_comm, mul_div_cancel_right₀ _ hΓ]

/-- The Abel convolution is integrable on each bounded time interval `(0, t]` at its upper
endpoint `t`; in particular its evaluation does not use the value of a divergent integral. -/
theorem integrableOn_fractionalKernel_convolution {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (t : ℝ≥0) : IntegrableOn (fun s ↦ fractionalKernel α (t - s) * fractionalKernel β s)
      (Ioc 0 t) timeMeasure := by
  rcases eq_or_lt_of_le (zero_le (a := t)) with rfl | ht
  · simp
  by_contra h
  have he := integral_fractionalKernel_convolution hα hβ ht
  rw [integral_undef h] at he
  exact (fractionalKernel_pos (add_pos hα hβ) ht).ne' he.symm

/-- Every positive-order fractional kernel is integrable on bounded time intervals starting at
zero, including when it is singular there. -/
theorem integrableOn_fractionalKernel {α : ℝ} (hα : 0 < α) (t : ℝ≥0) :
    IntegrableOn (fractionalKernel α) (Ioc 0 t) timeMeasure := by
  simpa only [fractionalKernel_one, one_mul] using
    integrableOn_fractionalKernel_convolution zero_lt_one hα t

/-- **First-kind resolvent density.** For `0 < α < 1`, convolution in either order with the
fractional kernel of order `1 - α` gives the constant `1` at positive times. -/
theorem integral_fractionalKernel_complement {α : ℝ} {t : ℝ≥0}
    (hα : 0 < α) (hα₁ : α < 1) (ht : 0 < t) :
    (∫ s in Ioc 0 t, fractionalKernel α (t - s) * fractionalKernel (1 - α) s ∂timeMeasure) = 1 ∧
    (∫ s in Ioc 0 t, fractionalKernel (1 - α) (t - s) * fractionalKernel α s ∂timeMeasure) = 1 := by
  constructor
  · simpa only [show α + (1 - α) = 1 by ring, fractionalKernel_one] using
      integral_fractionalKernel_convolution hα (sub_pos.mpr hα₁) ht
  · simpa only [sub_add_cancel, fractionalKernel_one] using
      integral_fractionalKernel_convolution (sub_pos.mpr hα₁) hα ht

end MathFinLib.FilteredIto
