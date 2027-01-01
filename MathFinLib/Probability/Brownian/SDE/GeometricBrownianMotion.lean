/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, Yang Ye
-/
module

public import MathFinLib.Probability.Brownian.GeometricBrownianMotion
public import MathFinLib.Probability.Brownian.Ito.Filtered.FiniteMeanEnergy
public import MathFinLib.Probability.Brownian.SDE.LinearEquation

/-!
# Geometric Brownian motion as a process

For a Brownian motion `B` of a filtration `ℱ`, with continuous paths, the process
`X_t = gbmValue S m σ t (B_t) = S exp((m − σ²/2) t + σ B_t)` is predictable, solves

  `dX = m X dt + σ X dB`, `X_0 = S`,

on every horizon, and is the only solution. It is square integrable on `(0, T] × Ω`. The start `S`,
the drift `m` and the volatility `σ` are any reals: the distance of a wealth to its target is such a
process with a negative start, and a state-price density is one with a negative volatility.

The equation is the one-factor case of the linear equation (`LinearEquation.lean`), and the
integrability is the second moment (`Probability/Brownian/GeometricBrownianMotion.lean`).

## Main results

* `isStronglyPredictable_gbmValue`: geometric Brownian motion is predictable.
* `gbmValue_strong_solution`: it solves its equation, and every solution from the same start is
  indistinguishable from it on `[0, T]`.
* `hasItoDifferential_gbmValue`: its differential.
* `memLp_trimMeasureT_gbmValue`: it is square integrable on `(0, T] × Ω`.

## References

* [I. Karatzas and S. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991], §5.6

## Tags

geometric Brownian motion, linear stochastic differential equation, strong solution, predictable
process, square integrability, MSC 60H10, MSC 60J65
-/

@[expose] public section

namespace MathFinLib

open FilteredIto MeasureTheory ProbabilityTheory Set
open FilteredIto.LocalIto (memLp_trimMeasureT_of_integral_sq_le)
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {B : ℝ≥0 → Ω → ℝ}

/-- Geometric Brownian motion is predictable, on every filtration to which its driver is
adapted. -/
theorem isStronglyPredictable_gbmValue (hB : StronglyAdapted ℱ B)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (S m σ : ℝ) :
    IsStronglyPredictable ℱ fun (t : ℝ≥0) ω ↦ gbmValue S m σ t (B t ω) := by
  refine isStronglyPredictable_comp (f := fun (t : ℝ≥0) x ↦ gbmValue S m σ t x) ?_ hB hBc
  unfold gbmValue
  fun_prop

variable [IsProbabilityMeasure μ]

/-- **Geometric Brownian motion is the strong solution of `dX = m X dt + σ X dB`, `X₀ = S`.** Let
`B` be a Brownian motion of any filtration, with continuous paths. On every `[0, T]` the process
`X_t = S exp((m − σ²/2) t + σ B_t)` solves the equation, and every process with the same
differential and the same start is indistinguishable from it: almost surely the two agree at all
`t ≤ T` at once. No moment of the solution is assumed, and no continuity. The reals `S`, `m`, `σ`
have any sign. -/
theorem gbmValue_strong_solution (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (T : ℝ≥0) (S m σ : ℝ) :
    IsScalarSDESolution (.singleton hB) (fun _ x ↦ m * x) (fun _ x _ ↦ σ * x) T (fun _ ↦ S)
        (fun t ω ↦ gbmValue S m σ t (B t ω)) ∧
      ∀ X : ℝ≥0 → Ω → ℝ, HasItoDifferential (.singleton hB) T X (fun s ω ↦ m * X s ω)
          (fun _ s ω ↦ σ * X s ω) → X 0 =ᵐ[μ] (fun _ ↦ S) →
        ∀ᵐ ω ∂μ, ∀ t ≤ T, X t ω = gbmValue S m σ t (B t ω) := by
  have h (t : ℝ≥0) (ω : Ω) : S * Real.exp ((m - 1 / 2 * ∑ _j : Unit, σ ^ 2) * t
      + ∑ _j : Unit, σ * B t ω) = gbmValue S m σ t (B t ω) :=
    congrArg (fun x ↦ S * Real.exp x) (by rw [Fintype.sum_unique, Fintype.sum_unique]; ring)
  refine ⟨?_, fun X hX hX0 ↦ ?_⟩
  · have h1 := isScalarSDESolution_geometric (.singleton hB) (fun _ ↦ hBc)
      (measurable_const (a := S)) m (fun _ ↦ σ) T
    simpa only [h] using h1
  · filter_upwards [hX.ae_forall_eq_geometric (v := fun _ ↦ σ) (fun _ ↦ hBc) hX0] with ω h1 t ht
    rw [h1 t ht, h]

/-- **The differential of geometric Brownian motion**: `dX = m X dt + σ X dB` on every horizon. -/
theorem hasItoDifferential_gbmValue (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (T : ℝ≥0) (S m σ : ℝ) :
    HasItoDifferential (.singleton hB) T (fun t ω ↦ gbmValue S m σ t (B t ω))
      (fun s ω ↦ m * gbmValue S m σ s (B s ω)) fun _ s ω ↦ σ * gbmValue S m σ s (B s ω) :=
  (gbmValue_strong_solution hB hBc T S m σ).1.hasItoDifferential (fun _ ↦ hBc)
    (measurable_snd.const_mul m)

omit [IsProbabilityMeasure μ] in
/-- At a time `s ≤ T` the second moment of geometric Brownian motion is at most
`S² e^{|2m + σ²| T}`. -/
theorem integral_sq_gbmValue_le (hB : IsPreBrownianReal B μ) (S m σ : ℝ) {T s : ℝ≥0}
    (hs : s ≤ T) :
    ∫ ω, gbmValue S m σ s (B s ω) ^ 2 ∂μ ≤ S ^ 2 * Real.exp (|2 * m + σ ^ 2| * T) := by
  rw [integral_pow_gbmValue hB]
  have h : (((2 : ℕ) : ℝ) * m + (2 : ℕ) * ((2 : ℕ) - 1) * σ ^ 2 / 2) = 2 * m + σ ^ 2 := by
    push_cast
    ring
  rw [h]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ((mul_le_mul_of_nonneg_right (le_abs_self _)
    s.2).trans (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 hs) (abs_nonneg _)))) (sq_nonneg _)

/-- **Geometric Brownian motion is square integrable on `(0, T] × Ω`** for the predictable
measure: it is predictable, with second moments bounded on `(0, T]`. -/
theorem memLp_trimMeasureT_gbmValue (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (T : ℝ≥0) (S m σ : ℝ) :
    MemLp (Function.uncurry fun (s : ℝ≥0) ω ↦ gbmValue S m σ s (B s ω)) 2
      (trimMeasureT (μ := μ) T ℱ) :=
  memLp_trimMeasureT_of_integral_sq_le (isStronglyPredictable_gbmValue hB.stronglyAdapted hBc S m σ)
    fun s hs ↦ ⟨integrable_pow_gbmValue hB.toIsPreBrownianReal S m σ 2 s,
      integral_sq_gbmValue_le hB.toIsPreBrownianReal S m σ hs.2⟩

end MathFinLib
