/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Probability.Brownian.Wiener.WienerIntegralL2
public import Mathlib.Probability.Independence.Integration

/-!
# A value of Brownian motion observed with noise

Let `W` be a Brownian motion and `N ~ N(0, v)` a noise independent of its whole path. The noisy
value `W_τ + N` is centred Gaussian with variance `τ + v`, and its covariance with `W_b` is
`min τ b`: the noise does not correlate with the path.

## Main results

* `hasLaw_eval_add_noise`: the law of `W_τ + N`.
* `integral_eval_add_noise_mul_eval`: `E[(W_τ + N) W_b] = min τ b`.

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  §2.1

## Tags

Brownian motion, noisy observation, signal, covariance, MSC 60J65, MSC 60G15
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} {N : Ω → ℝ}
  {v : ℝ≥0}

/-- A value `W_τ` of a Brownian motion plus an independent noise `N ~ N(0, v)` has the law
`N(0, τ + v)`. -/
theorem hasLaw_eval_add_noise (hW : IsPreBrownianReal W P) (hN : HasLaw N (gaussianReal 0 v) P)
    (hi : IndepFun (fun ω u ↦ W u ω) N P) (τ : ℝ≥0) :
    HasLaw (fun ω ↦ W τ ω + N ω) (gaussianReal 0 (τ + v)) P :=
  ⟨(hW.aemeasurable τ).add hN.aemeasurable, by
    simpa using! gaussianReal_add_gaussianReal_of_indepFun
      (hi.comp (measurable_pi_apply τ) measurable_id) (hW.hasLaw_eval τ) hN⟩

/-- The covariance of a noisy value `W_τ + N` of a Brownian motion with the value `W_b` is
`min τ b`. -/
theorem integral_eval_add_noise_mul_eval (hW : IsPreBrownianReal W P)
    (hN : HasLaw N (gaussianReal 0 v) P) (hi : IndepFun (fun ω u ↦ W u ω) N P) (τ b : ℝ≥0) :
    ∫ ω, (W τ ω + N ω) * W b ω ∂P = min (τ : ℝ) b := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  have hWi (u : ℝ≥0) := (hW.isGaussianProcess.hasGaussianLaw_eval u).memLp_two
  have hNW : ∫ ω, N ω * W b ω ∂P = 0 := by
    have h : IndepFun N (W b) P := (hi.comp (measurable_pi_apply b) measurable_id).symm
    rw [h.integral_fun_mul_eq_mul_integral hN.aemeasurable.aestronglyMeasurable
      (hW.aemeasurable b).aestronglyMeasurable, hW.integral_eval, mul_zero]
  have h1 : Integrable (fun ω ↦ W τ ω * W b ω) P := (hWi τ).integrable_mul (hWi b)
  have h2 : Integrable (fun ω ↦ N ω * W b ω) P := hN.hasGaussianLaw.memLp_two.integrable_mul (hWi b)
  simp_rw [add_mul]
  rw [integral_add h1 h2, WienerIntegralL2.integral_mul_eval hW, NNReal.coe_min, hNW, add_zero]

end MathFinLib
