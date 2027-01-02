/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Analysis.ExponentialDiscount
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# The integrating-factor product formula

Multiply an absolutely continuous path by the exponential of a cumulative integrable rate.
The product is absolutely continuous; on each subinterval its endpoint difference is the
integral of the product derivative. This is the path-calculus step in removing a running
collateral gain from total discounted gains.

## Main results

* `integral_exp_cumulativeIntensity_mul_eq_sub`: integrability of the product derivative and
  its interval integral, using `cumulativeIntensity` for the primitive.

## Tags

integrating factor, absolute continuity, cash collateral, MSC 28A25
-/

@[expose] public section

namespace MathFinLib

open Real MeasureTheory intervalIntegral Set Filter

/-- The product of an accumulated exponential and an absolutely continuous multiplier has
integrable derivative `(k * p) * g + k * g'`, where `k = exp ∘ cumulativeIntensity p` and
`g'` agrees almost everywhere on the given interval with the derivative of `g`. Its integral
over any subinterval is the difference of the endpoint products. -/
theorem integral_exp_cumulativeIntensity_mul_eq_sub
    {p g g' : ℝ → ℝ} {a b s t : ℝ}
    (hp : IntervalIntegrable p volume a b) (h0 : 0 ∈ uIcc a b)
    (hg : AbsolutelyContinuousOnInterval g a b)
    (hg' : ∀ᵐ x, x ∈ uIcc a b → HasDerivAt g (g' x) x)
    (hst : uIcc s t ⊆ uIcc a b) :
    let k := fun x ↦ Real.exp (cumulativeIntensity p x)
    IntervalIntegrable (fun x ↦ (k x * p x) * g x + k x * g' x) volume s t ∧
      (∫ x in s..t, (k x * p x) * g x + k x * g' x) = k t * g t - k s * g s := by
  let k := fun x ↦ Real.exp (cumulativeIntensity p x)
  have hJ : AbsolutelyContinuousOnInterval (cumulativeIntensity p) a b :=
    hp.absolutelyContinuousOnInterval_intervalIntegral h0
  obtain ⟨l, hl⟩ := (isCompact_uIcc.image_of_continuousOn hJ.continuousOn).bddBelow
  obtain ⟨r, hr⟩ := (isCompact_uIcc.image_of_continuousOn hJ.continuousOn).bddAbove
  obtain ⟨K, hK⟩ := (Real.contDiff_exp (n := 1)).contDiffOn.exists_lipschitzOnWith
    (by decide) (convex_Icc l r) isCompact_Icc
  have hk : AbsolutelyContinuousOnInterval k a b :=
    hK.comp_absolutelyContinuousOnInterval
      (fun x hx ↦ ⟨hl (mem_image_of_mem _ hx), hr (mem_image_of_mem _ hx)⟩) hJ
  have hkg := (hk.fun_mul hg).mono hst
  have hd : ∀ᵐ x, x ∈ uIoc s t →
      deriv (fun u ↦ k u * g u) x = (k x * p x) * g x + k x * g' x := by
    filter_upwards [hp.ae_hasDerivAt_integral, hg'] with x hx hy hmem
    have hmem' := hst (uIoc_subset_uIcc hmem)
    exact ((hx hmem' 0 h0).exp.mul (hy hmem')).deriv
  exact ⟨hkg.intervalIntegrable_deriv.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr hd),
    (intervalIntegral.integral_congr_ae hd).symm.trans hkg.integral_deriv_eq_sub⟩

end MathFinLib
