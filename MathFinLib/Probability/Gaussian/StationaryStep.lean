/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Probability.Gaussian.BivariateNormalCDF
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# One stationary step of a Gaussian autoregression

Let `X ~ N(0, s²)` and let `W ~ N(0, v)` be independent of it, with `v = s²(1 − a²)`. Then `aX + W`
has the law of `X`, and the pair `(X, aX + W)` has the law of `(aX + W, X)`: seen at two times, the
stationary autoregression is reversible. The operator that averages a function over the noise,
`f ↦ ∫ f(a x + w) dN(0, v)(w)`, therefore maps `L²(N(0, s²))` into itself and is symmetric there.

## Main results

* `map_gaussianStep_swap`: the pairs `(X, aX + W)` and `(aX + W, X)` have one law.
* `measurePreserving_gaussianStep`: `aX + W ~ N(0, s²)`.
* `memLp_integral_gaussianStep`: the average over the noise of a function in `L²(N(0, s²))` is in
  `L²(N(0, s²))`.
* `integral_mul_integral_gaussianStep`: the mean of `g(X) f(aX + W)` as an iterated integral.
* `integral_mul_integral_gaussianStep_comm`: the averaging operator is symmetric.

## References

* [S. Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], ch. 14, definition 14.12
  (reversibility)

## Tags

Gaussian measure, autoregression, reversibility, exchangeable pair, MSC 60G15, MSC 60J60
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

variable {s v : ℝ≥0} {a : ℝ} {f g : ℝ → ℝ}

/-- **The stationary pair is exchangeable**: for `X ~ N(0, s²)` and an independent
`W ~ N(0, v)` with `v = s²(1 − a²)`, the pairs `(X, aX + W)` and `(aX + W, X)` have one law. Divided
by `s ≠ 0`, the pair is a standard bivariate normal pair of correlation `a`, which is exchangeable
(`bivariateNormalLaw_map_swap`). -/
theorem map_gaussianStep_swap (hv : (v : ℝ) = s ^ 2 * (1 - a ^ 2)) :
    ((gaussianReal 0 (s ^ 2)).prod (gaussianReal 0 v)).map (fun p ↦ (p.1, a * p.1 + p.2))
      = ((gaussianReal 0 (s ^ 2)).prod (gaussianReal 0 v)).map
          (fun p ↦ (a * p.1 + p.2, p.1)) := by
  rcases eq_or_ne s 0 with rfl | hs
  · have : v = 0 := NNReal.eq (by simp [hv])
    simp [this, Measure.dirac_prod_dirac]
  have hs2 : (0 : ℝ) < s ^ 2 := pow_pos (NNReal.coe_pos.2 hs.bot_lt) 2
  have ha : a ^ 2 ≤ 1 :=
    sub_nonneg.1 (nonneg_of_mul_nonneg_right (v.coe_nonneg.trans_eq hv) hs2)
  have hscale (c : ℝ) (u : ℝ≥0) (hu : (u : ℝ) = c ^ 2) :
      (gaussianReal 0 1).map (c * ·) = gaussianReal 0 u := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    exact congrArg _ (NNReal.eq hu.symm)
  have hlaw : (gaussianReal 0 (s ^ 2)).prod (gaussianReal 0 v)
      = stdNormalPair.map fun p ↦ ((s : ℝ) * p.2, s * √(1 - a ^ 2) * p.1) := by
    calc _ = ((gaussianReal 0 1).map ((s : ℝ) * ·)).prod
          ((gaussianReal 0 1).map (s * √(1 - a ^ 2) * ·)) := by
          rw [hscale s (s ^ 2) (by simp), hscale _ v
            (by rw [hv, mul_pow, Real.sq_sqrt (sub_nonneg.2 ha)])]
      _ = (stdNormalPair.map Prod.swap).map
          (Prod.map ((s : ℝ) * ·) (s * √(1 - a ^ 2) * ·)) := by
          rw [Measure.prod_swap, Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)]
      _ = _ := Measure.map_map (by fun_prop) measurable_swap
  have hm : Measurable fun q : ℝ × ℝ ↦ ((s : ℝ) * q.1, (s : ℝ) * q.2) := by fun_prop
  calc _ = ((bivariateNormalLaw a).map Prod.swap).map
        fun q ↦ ((s : ℝ) * q.1, (s : ℝ) * q.2) := by
        rw [hlaw, bivariateNormalLaw, Measure.map_map (by fun_prop) (by fun_prop),
          Measure.map_map measurable_swap (by fun_prop), Measure.map_map hm (by fun_prop)]
        congr 1
        ext p <;> simp
        ring
    _ = _ := by
        rw [bivariateNormalLaw_map_swap ha, hlaw, bivariateNormalLaw,
          Measure.map_map hm (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
        congr 1
        ext p <;> simp
        ring

/-- The step preserves the law: `aX + W ~ N(0, s²)` for `X ~ N(0, s²)` and an independent
`W ~ N(0, v)` with `v = s²(1 − a²)`. -/
theorem measurePreserving_gaussianStep (hv : (v : ℝ) = s ^ 2 * (1 - a ^ 2)) :
    MeasurePreserving (fun p : ℝ × ℝ ↦ a * p.1 + p.2)
      ((gaussianReal 0 (s ^ 2)).prod (gaussianReal 0 v)) (gaussianReal 0 (s ^ 2)) := by
  refine ⟨by fun_prop, ?_⟩
  have h := congrArg (Measure.map Prod.fst) (map_gaussianStep_swap hv)
  rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)] at h
  exact h.symm.trans measurePreserving_fst.map_eq

/-- Averaging over the noise maps `L²(N(0, s²))` into itself: if `f` is in it, so is
`x ↦ ∫ f(a x + w) dN(0, v)(w)`, for `v = s²(1 − a²)`. -/
theorem memLp_integral_gaussianStep (hv : (v : ℝ) = s ^ 2 * (1 - a ^ 2))
    (hf : MemLp f 2 (gaussianReal 0 (s ^ 2))) :
    MemLp (fun x ↦ ∫ w, f (a * x + w) ∂gaussianReal 0 v) 2 (gaussianReal 0 (s ^ 2)) := by
  have hF := hf.comp_measurePreserving (measurePreserving_gaussianStep hv)
  have hm := hF.aestronglyMeasurable.integral_prod_right'
  refine (memLp_two_iff_integrable_sq hm).2
    (hF.integrable_sq.integral_prod_left.mono' (hm.pow 2) ?_)
  filter_upwards [hF.integrable_sq.prod_right_ae, hF.aestronglyMeasurable.prodMk_left]
    with x hx hx'
  have hL := (memLp_two_iff_integrable_sq hx').2 hx
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact sub_nonneg.1 ((variance_eq_sub hL).symm ▸ variance_nonneg _ _)

/-- `∫ g(x) ∫ f(a x + w) dN(0, v)(w) dN(0, s²)(x)` is the mean of `g(X) f(aX + W)`, for
`X ~ N(0, s²)` and an independent `W ~ N(0, v)` with `v = s²(1 − a²)`, and `f`, `g` in
`L²(N(0, s²))`. -/
theorem integral_mul_integral_gaussianStep (hv : (v : ℝ) = s ^ 2 * (1 - a ^ 2))
    (hf : MemLp f 2 (gaussianReal 0 (s ^ 2))) (hg : MemLp g 2 (gaussianReal 0 (s ^ 2))) :
    ∫ x, g x * ∫ w, f (a * x + w) ∂gaussianReal 0 v ∂gaussianReal 0 (s ^ 2)
      = ∫ p, g p.1 * f (a * p.1 + p.2)
          ∂(gaussianReal 0 (s ^ 2)).prod (gaussianReal 0 v) := by
  refine ((integral_prod _ ((hg.comp_measurePreserving measurePreserving_fst).integrable_mul
    (hf.comp_measurePreserving (measurePreserving_gaussianStep hv)))).trans ?_).symm
  simp [integral_const_mul]

/-- **The averaging operator is symmetric**: `f` and `g` can be exchanged in
`∫ g(x) ∫ f(a x + w) dN(0, v)(w) dN(0, s²)(x)`, for `f`, `g` in `L²(N(0, s²))` and
`v = s²(1 − a²)`: the stationary pair is exchangeable. -/
theorem integral_mul_integral_gaussianStep_comm (hv : (v : ℝ) = s ^ 2 * (1 - a ^ 2))
    (hf : MemLp f 2 (gaussianReal 0 (s ^ 2))) (hg : MemLp g 2 (gaussianReal 0 (s ^ 2))) :
    ∫ x, g x * ∫ w, f (a * x + w) ∂gaussianReal 0 v ∂gaussianReal 0 (s ^ 2)
      = ∫ x, f x * ∫ w, g (a * x + w) ∂gaussianReal 0 v ∂gaussianReal 0 (s ^ 2) := by
  rw [integral_mul_integral_gaussianStep hv hf hg, integral_mul_integral_gaussianStep hv hg hf]
  have hstep := measurePreserving_gaussianStep hv
  have hfst : MeasurePreserving Prod.fst
      ((gaussianReal 0 (s ^ 2)).prod (gaussianReal 0 v)) (gaussianReal 0 (s ^ 2)) :=
    measurePreserving_fst
  have hmeas : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ g q.1 * f q.2)
      (((gaussianReal 0 (s ^ 2)).prod (gaussianReal 0 v)).map
        (fun p ↦ (p.1, a * p.1 + p.2))) := by
    refine AEStronglyMeasurable.mul
      (hg.aestronglyMeasurable.comp_quasiMeasurePreserving ⟨by fun_prop, ?_⟩)
      (hf.aestronglyMeasurable.comp_quasiMeasurePreserving ⟨by fun_prop, ?_⟩)
    · rw [Measure.map_map (by fun_prop) (by fun_prop)]
      exact hfst.map_eq.absolutelyContinuous
    · rw [Measure.map_map (by fun_prop) (by fun_prop)]
      exact hstep.map_eq.absolutelyContinuous
  have hmeas' := hmeas
  rw [map_gaussianStep_swap hv] at hmeas'
  have h := congrArg (fun J ↦ ∫ q : ℝ × ℝ, g q.1 * f q.2 ∂J) (map_gaussianStep_swap hv)
  rw [integral_map (by fun_prop) hmeas, integral_map (by fun_prop) hmeas'] at h
  simpa only [mul_comm (f _)] using h

end MathFinLib
