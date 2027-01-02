/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, Yang Ye
-/
module

public import MathFinLib.Probability.Brownian.BrownianExpMoment
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Moments.Variance

/-!
# The value function of geometric Brownian motion and its moments

`gbmValue S₀ μ σ t x = S₀ exp((μ − ½σ²) t + σ x)` is the value at time `t` of geometric Brownian
motion whose driver is at `x`. Along a Brownian motion every moment at a date is explicit, because
a power of `gbmValue` is a constant times one exponential of the driver. A natural power and the
variance need no sign for the start `S₀`; a real power needs `0 < S₀`.

That `gbmValue` along a Brownian motion solves `dS = μS dt + σS dB`, and is the only solution, is in
`Probability/Brownian/SDE/GeometricBrownianMotion.lean`.

## Main definitions

* `gbmValue`: the function `(t, x) ↦ S₀ exp((μ − ½σ²) t + σ x)`.

## Main results

* `gbmValue_eq_exp`: for `0 < S₀` the value is one exponential,
  `exp (log S₀ + (μ − ½σ²) t + σ x)`.
* `exp_neg_mul_gbmValue`: discounting at the rate `r` lowers the drift by `r`.
* `hasDerivAt_gbmValue_space`, `hasDerivAt_gbmValue_time`: the derivatives are `σ S` and
  `(μ − ½σ²) S`.
* `integral_rpow_gbmValue`: from a positive start the mean of the real power `p` at the date `t` is
  `S₀ ^ p exp((p μ + p (p − 1) σ² / 2) t)`.
* `integral_pow_gbmValue`, `integral_gbmValue`: the same for a natural power and for the mean, from
  any start.
* `variance_gbmValue`: the variance is `S₀² e^{2 μ t} (e^{σ² t} − 1)`, from any start.

## References

* [F. Black and M. Scholes, *The pricing of options and corporate liabilities*][BlackScholes1973]

## Tags

geometric Brownian motion, stock price, exponential, moments, lognormal variance, MSC 60J65,
MSC 91G20
-/

@[expose] public section

namespace MathFinLib

/-- **The value function of geometric Brownian motion** `S(t, x) = S₀ · exp((μ − ½σ²) t + σ x)`.
Evaluated at `x = B_t`, this is geometric Brownian motion. -/
noncomputable def gbmValue (S₀ μ σ t x : ℝ) : ℝ :=
  S₀ * Real.exp ((μ - σ ^ 2 / 2) * t + σ * x)

/-- From a positive spot the value is one exponential. -/
theorem gbmValue_eq_exp {S₀ : ℝ} (hS₀ : 0 < S₀) (μ σ t x : ℝ) :
    gbmValue S₀ μ σ t x = Real.exp (Real.log S₀ + (μ - σ ^ 2 / 2) * t + σ * x) := by
  rw [gbmValue, add_assoc, Real.exp_add (Real.log S₀), Real.exp_log hS₀]

/-- Discounting at the rate `r` lowers the drift by `r`. -/
theorem exp_neg_mul_gbmValue (S₀ μ r σ t x : ℝ) :
    Real.exp (-r * t) * gbmValue S₀ μ σ t x = gbmValue S₀ (μ - r) σ t x := by
  unfold gbmValue
  rw [mul_left_comm, ← Real.exp_add]
  exact congrArg (fun y ↦ S₀ * Real.exp y) (by ring)

/-- The space derivative is `∂_x S = σ S`. -/
lemma hasDerivAt_gbmValue_space (S₀ μ σ t x : ℝ) :
    HasDerivAt (fun y ↦ gbmValue S₀ μ σ t y) (σ * gbmValue S₀ μ σ t x) x := by
  have h_lin : HasDerivAt (fun y ↦ (μ - σ ^ 2 / 2) * t + σ * y) σ x := by
    simpa using ((hasDerivAt_id x).const_mul σ).const_add ((μ - σ ^ 2 / 2) * t)
  have h_exp := h_lin.exp
  have h := h_exp.const_mul S₀
  unfold gbmValue
  convert h using 1; ring

/-- The time derivative is `∂_t S = (μ − ½σ²) S`. -/
lemma hasDerivAt_gbmValue_time (S₀ μ σ t x : ℝ) :
    HasDerivAt (fun s ↦ gbmValue S₀ μ σ s x)
      ((μ - σ ^ 2 / 2) * gbmValue S₀ μ σ t x) t := by
  have h_lin : HasDerivAt (fun s ↦ (μ - σ ^ 2 / 2) * s + σ * x) (μ - σ ^ 2 / 2) t := by
    simpa using ((hasDerivAt_id t).const_mul (μ - σ ^ 2 / 2)).add_const (σ * x)
  have h := (h_lin.exp).const_mul S₀
  unfold gbmValue
  convert h using 1; ring

/-! ### Moments along a Brownian motion -/

section Moments

open MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

/-- A real power of the value from a positive start is one exponential of the driver. -/
private theorem rpow_gbmValue {S : ℝ} (hS : 0 < S) (b σ p t w : ℝ) :
    gbmValue S b σ t w ^ p
      = S ^ p * Real.exp (p * ((b - σ ^ 2 / 2) * t)) * Real.exp (p * σ * w) := by
  rw [gbmValue, Real.mul_rpow hS.le (Real.exp_pos _).le, ← Real.exp_mul, mul_assoc,
    ← Real.exp_add]
  congr 2
  ring

/-- From a positive start every real power of geometric Brownian motion at a date is integrable. -/
theorem integrable_rpow_gbmValue (hW : IsPreBrownianReal W P) {S : ℝ} (hS : 0 < S) (b σ p : ℝ)
    (t : ℝ≥0) : Integrable (fun ω ↦ gbmValue S b σ t (W t ω) ^ p) P := by
  simp only [rpow_gbmValue hS]
  exact (integrable_exp_mul_eval hW t _).const_mul _

/-- **The moments of geometric Brownian motion**: from a positive start `S`, the mean of the `p`-th
power at the date `t` is `S ^ p exp((p b + p (p - 1) σ² / 2) t)`. -/
theorem integral_rpow_gbmValue (hW : IsPreBrownianReal W P) {S : ℝ} (hS : 0 < S) (b σ p : ℝ)
    (t : ℝ≥0) :
    ∫ ω, gbmValue S b σ t (W t ω) ^ p ∂P
      = S ^ p * Real.exp ((p * b + p * (p - 1) * σ ^ 2 / 2) * t) := by
  simp only [rpow_gbmValue hS]
  rw [integral_const_mul, integral_exp_mul_eval hW, mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- The start factors out of a natural power, whatever its sign. -/
private theorem pow_gbmValue (S b σ t w : ℝ) (n : ℕ) :
    gbmValue S b σ t w ^ n = S ^ n * gbmValue 1 b σ t w ^ (n : ℝ) := by
  rw [Real.rpow_natCast, ← mul_pow, gbmValue, gbmValue, one_mul]

/-- Every natural power of geometric Brownian motion at a date is integrable, from any start. -/
theorem integrable_pow_gbmValue (hW : IsPreBrownianReal W P) (S b σ : ℝ) (n : ℕ) (t : ℝ≥0) :
    Integrable (fun ω ↦ gbmValue S b σ t (W t ω) ^ n) P := by
  simp only [pow_gbmValue S]
  exact (integrable_rpow_gbmValue hW one_pos b σ n t).const_mul _

/-- From any start `S`, the mean of the `n`-th power of geometric Brownian motion at the date `t` is
`S ^ n exp((n b + n (n - 1) σ² / 2) t)`. -/
theorem integral_pow_gbmValue (hW : IsPreBrownianReal W P) (S b σ : ℝ) (n : ℕ) (t : ℝ≥0) :
    ∫ ω, gbmValue S b σ t (W t ω) ^ n ∂P
      = S ^ n * Real.exp ((n * b + n * (n - 1) * σ ^ 2 / 2) * t) := by
  simp only [pow_gbmValue S]
  rw [integral_const_mul, integral_rpow_gbmValue hW one_pos, Real.one_rpow, one_mul]

/-- Geometric Brownian motion at a date is integrable, from any start. -/
theorem integrable_gbmValue (hW : IsPreBrownianReal W P) (S b σ : ℝ) (t : ℝ≥0) :
    Integrable (fun ω ↦ gbmValue S b σ t (W t ω)) P := by
  simpa using integrable_pow_gbmValue hW S b σ 1 t

/-- **The mean of geometric Brownian motion** at the date `t` is `S e^{b t}`, from any start. -/
theorem integral_gbmValue (hW : IsPreBrownianReal W P) (S b σ : ℝ) (t : ℝ≥0) :
    ∫ ω, gbmValue S b σ t (W t ω) ∂P = S * Real.exp (b * t) := by
  simpa using integral_pow_gbmValue hW S b σ 1 t

/-- Geometric Brownian motion at a date is square integrable, from any start. -/
theorem memLp_two_gbmValue (hW : IsPreBrownianReal W P) (S b σ : ℝ) (t : ℝ≥0) :
    MemLp (fun ω ↦ gbmValue S b σ t (W t ω)) 2 P :=
  (memLp_two_iff_integrable_sq (integrable_gbmValue hW S b σ t).aestronglyMeasurable).2
    (integrable_pow_gbmValue hW S b σ 2 t)

/-- **The variance of geometric Brownian motion** at the date `t` is
`S² e^{2 b t} (e^{σ² t} - 1)`, from any start. -/
theorem variance_gbmValue [IsProbabilityMeasure P] (hW : IsPreBrownianReal W P) (S b σ : ℝ)
    (t : ℝ≥0) :
    Var[fun ω ↦ gbmValue S b σ t (W t ω); P]
      = S ^ 2 * Real.exp (2 * b * t) * (Real.exp (σ ^ 2 * t) - 1) := by
  rw [variance_eq_sub (memLp_two_gbmValue hW S b σ t)]
  simp only [Pi.pow_apply]
  rw [integral_pow_gbmValue hW, integral_gbmValue hW, mul_pow, ← Real.exp_nat_mul,
    mul_sub_one (S ^ 2 * _), mul_assoc (S ^ 2), ← Real.exp_add]
  push_cast
  ring_nf

end Moments

end MathFinLib
