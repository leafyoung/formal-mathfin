/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# How many numbers drive a forward curve with humped volatility

A simulation of the forward curve has to carry the whole curve unless a few numbers determine it.
Take the volatility of the forward rate with time to maturity `x` to be `g x = (1 + x) e^{-κx}` with
`0 < κ < 1`. It rises up to `x = 1/κ - 1` and falls afterwards (`hump`).

In the Heath–Jarrow–Morton model `HJM.tenorVol` with this volatility, two numbers drive the curve at
each date `0 < t ≤ H`, and one number does not (`two_state_variables`). Two suffice because `g`
solves `g'' + 2κ g' + κ² g = 0`. One does not because `g` is not an exponential.

The numbers are square integrable random variables that enter the curve linearly. The statement says
nothing about nonlinear state variables. It does not say how to simulate the two numbers. The model
has one Brownian motion and a deterministic volatility, and it is stated under the measure given.

## Main results

* `hump`: the volatility rises and then falls.
* `two_state_variables`: two state variables, not one.

## References

* [Heath–Jarrow–Morton, *Bond pricing and the term structure*][HeathJarrowMorton1992]
* [S. Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], §12.2

## Tags

Heath–Jarrow–Morton, humped volatility, Markovian representation, state variables, forward curve
simulation, JEL E43, MSC 91G30, MSC 91G60
-/

@[expose] public section

noncomputable section

namespace MathFinLib.Examples.HumpedVolatility

open MeasureTheory ProbabilityTheory Set
open MathFinLib MathFinLib.HJM MathFinLib.FiniteTranslates
open scoped NNReal

/-- The volatility `(1 + x) e^{-κx}` at time to maturity `x`. -/
def g (κ x : ℝ) : ℝ := (1 + x) * Real.exp (-(κ * x))

/-- The derivative of `g`. -/
def g' (κ x : ℝ) : ℝ := (1 - κ - κ * x) * Real.exp (-(κ * x))

variable {κ : ℝ}

/-- `g'` is the derivative of `g`. -/
theorem hasDerivAt_g (κ x : ℝ) : HasDerivAt (g κ) (g' κ x) x := by
  have h := ((hasDerivAt_id' x).const_mul κ).fun_neg.exp
  refine (((hasDerivAt_id' x).const_add 1).mul h).congr_deriv ?_
  simp only [g']
  ring

private theorem hasDerivAt_g' (κ x : ℝ) :
    HasDerivAt (g' κ) (-(2 * κ) * g' κ x - κ ^ 2 * g κ x) x := by
  have h := ((hasDerivAt_id' x).const_mul κ).fun_neg.exp
  refine ((((hasDerivAt_id' x).const_mul κ).const_sub (1 - κ)).mul h).congr_deriv ?_
  simp only [g, g']
  ring

/-- The derivative of the hump is continuous. -/
theorem continuous_g' (κ : ℝ) : Continuous (g' κ) := by
  unfold g'
  fun_prop

/-- **The hump**: the volatility rises up to the time to maturity `1/κ - 1` and falls after it. -/
theorem hump (hκ : 0 < κ) :
    StrictMonoOn (g κ) (Iic (1 / κ - 1)) ∧ StrictAntiOn (g κ) (Ici (1 / κ - 1)) := by
  have hc : Continuous (g κ) :=
    continuous_iff_continuousAt.2 fun x ↦ (hasDerivAt_g κ x).continuousAt
  have h1 : κ * (1 / κ - 1) = 1 - κ := by field_simp
  constructor
  · refine strictMonoOn_of_deriv_pos (convex_Iic _) hc.continuousOn fun x hx ↦ ?_
    rw [interior_Iic, mem_Iio] at hx
    rw [(hasDerivAt_g κ x).deriv]
    exact mul_pos (by linarith [mul_lt_mul_of_pos_left hx hκ]) (Real.exp_pos _)
  · refine strictAntiOn_of_deriv_neg (convex_Ici _) hc.continuousOn fun x hx ↦ ?_
    rw [interior_Ici, mem_Ioi] at hx
    rw [(hasDerivAt_g κ x).deriv]
    exact mul_neg_of_neg_of_pos (by linarith [mul_lt_mul_of_pos_left hx hκ]) (Real.exp_pos _)

/-- `g` solves `g'' + 2κ g' + κ² g = 0`. -/
private theorem solvesLinearODE_g (κ : ℝ) : SolvesLinearODE 2 (g κ) := by
  have hc : ContDiff ℝ 2 (g κ) := by
    unfold g
    fun_prop
  refine ⟨hc.contDiffOn, ![κ ^ 2, 2 * κ], fun x hx ↦ ?_⟩
  have h1 : deriv (g κ) = g' κ := funext fun y ↦ (hasDerivAt_g κ y).deriv
  have h2 : iteratedDerivWithin 2 (g κ) (Ici 0) x = -(2 * κ) * g' κ x - κ ^ 2 * g κ x := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0) hc.contDiffAt hx,
      iteratedDeriv_succ, iteratedDeriv_one, h1, (hasDerivAt_g' κ x).deriv]
  have h3 : iteratedDerivWithin 1 (g κ) (Ici 0) x = g' κ x := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0)
      (hc.of_le (by norm_num)).contDiffAt hx, iteratedDeriv_one, h1]
  simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, iteratedDerivWithin_zero, h2, h3]
  ring

/-- `g` is not an exponential. -/
private theorem not_exp (κ : ℝ) : ¬ ∃ c : ℝ, ∀ x ∈ Ici (0 : ℝ), g κ x = Real.exp (-(c * x)) := by
  rintro ⟨c, h⟩
  have h1 := h 1 (by norm_num [mem_Ici])
  have h2 := h 2 (by norm_num [mem_Ici])
  have e1 : Real.exp (-(c * 2)) = Real.exp (-(c * 1)) ^ 2 := by
    rw [sq, ← Real.exp_add]
    ring_nf
  have e2 : Real.exp (-(κ * 2)) = Real.exp (-(κ * 1)) ^ 2 := by
    rw [sq, ← Real.exp_add]
    ring_nf
  rw [e1, ← h1] at h2
  simp only [g] at h2
  rw [e2] at h2
  nlinarith [pow_pos (Real.exp_pos (-(κ * 1))) 2]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} {f₀ : ℝ≥0 → ℝ} {H t : ℝ≥0}

/-- **Two state variables, not one.** In the HJM model with volatility `(1 + x) e^{-κx}` the curve
at a date `0 < t ≤ H` is driven linearly by two square integrable variables and not by one. -/
theorem two_state_variables (hB : IsMeasurablePathPreBrownian B μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hf₀ : Continuous f₀) (κ : ℝ) (ht0 : 0 < t)
    (ht : t ≤ H) :
    let M := tenorVol hB hBc H (hasDerivAt_g κ) (continuous_g' κ) hf₀
    M.HasLinearState t 2 ∧ ¬ M.HasLinearState t 1 := by
  intro M
  have hgc : ContinuousOn (g κ) (Ici 0) :=
    (continuous_iff_continuousAt.2 fun x ↦ (hasDerivAt_g κ x).continuousAt).continuousOn
  have hσ : ∀ (s T : ℝ≥0) ω, s ≤ T → M.vol s T ω = g κ ((T : ℝ) - s) := fun _ _ _ _ ↦ rfl
  refine ⟨(HJMModel.hasLinearState_iff_solvesLinearODE hgc ht0 ht hσ 2).2 (solvesLinearODE_g κ),
    fun h ↦ not_exp κ ?_⟩
  exact (HJMModel.hasLinearState_one_iff_exp hgc ht0 ht (by simp [g]) hσ).1 h

end MathFinLib.Examples.HumpedVolatility
