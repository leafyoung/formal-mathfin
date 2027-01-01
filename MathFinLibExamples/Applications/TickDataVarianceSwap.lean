/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# What a variance swap pays when it settles on one-second quotes

A variance swap on one trading day, `T = 1/252`, settles on the sum of the squared returns of
`n = 23400` one-second quotes. The price moves as `σ B` with `σ = 20%`, and each quote carries an
independent error of standard deviation `η = 0.0005`.

The mean of the realised variance is `σ² T + 2 n η²`, more than `70` times the variance `σ² T` of
the day (`mean_realisedVariance`). The two-scale estimator of Zhang, Mykland and Aït-Sahalia with `K
= 800` has a mean that does not depend on `η` and lies between `96%` and `97%` of `σ² T`
(`mean_twoScale`). The setting is not empty (`exists_setting`).

Only means are compared. The library also bounds the mean square error of the two-scale estimator,
but that bound is meant for growing `n` and is not sharp here. The volatility is constant, the price
has no drift and no jumps, and the errors are independent of each other and of the price.

## Main results

* `mean_realisedVariance`: the noise dominates the realised variance.
* `mean_twoScale`: the two-scale estimator is close to the variance of the day in the mean.
* `exists_setting`: a price and errors with these properties.

## References

* [L. Zhang, P. A. Mykland and Y. Aït-Sahalia, *A tale of two time scales: determining integrated
  volatility with noisy high-frequency data*][ZhangMyklandAitSahalia2005]

## Tags

variance swap, realised variance, microstructure noise, two time scales, tick data, JEL C58,
JEL G13, MSC 91G70, MSC 62F10
-/

@[expose] public section

namespace MathFinLib.Examples.TickDataVarianceSwap

open MeasureTheory ProbabilityTheory
open MathFinLib
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {ε : ℕ → Ω → ℝ}

/-- The length of one trading day in years. -/
noncomputable def day : ℝ≥0 := 1 / 252

/-- A price and errors of standard deviation `η` exist. -/
theorem exists_setting (η : ℝ) : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
    (B : ℝ≥0 → Ω → ℝ) (ε : ℕ → Ω → ℝ), IsPreBrownianReal B P ∧ IsObservationNoise ε B η P := by
  obtain ⟨Q, ε, hB, hε, -⟩ := exists_isObservationNoise
    isMeasurablePathPreBrownian_brownian η
  exact ⟨_, _, Q, _, ε, hB, hε⟩

/-- **The realised variance measures the noise.** Its mean is `σ² T + 2 n η²`, which is more than
`70` times `σ² T`. -/
theorem mean_realisedVariance (hB : IsPreBrownianReal B P)
    (hε : IsObservationNoise ε B 0.0005 P) :
    ∫ ω, laggedSqSum (noisyObs 0.2 B ε day 23400 · ω) 23400 1 ∂P
        = 0.2 ^ 2 * day + 2 * 23400 * 0.0005 ^ 2 ∧
      70 * (0.2 ^ 2 * day) < ∫ ω, laggedSqSum (noisyObs 0.2 B ε day 23400 · ω) 23400 1 ∂P := by
  have h : ∫ ω, laggedSqSum (noisyObs 0.2 B ε day 23400 · ω) 23400 1 ∂P
      = 0.2 ^ 2 * day + 2 * 23400 * 0.0005 ^ 2 := by
    rw [integral_laggedSqSum hB hε day le_rfl (by norm_num)]
    norm_num [day]
  refine ⟨h, ?_⟩
  rw [h]
  norm_num [day]

/-- **The two-scale estimator** with `K = 800` has mean `σ² T · (n - K + 1)(K - 1) / (n K)`,
whatever the noise, and this lies between `96%` and `97%` of `σ² T`. -/
theorem mean_twoScale {η : ℝ} (hB : IsPreBrownianReal B P) (hε : IsObservationNoise ε B η P) :
    ∫ ω, twoScaleVariance (noisyObs 0.2 B ε day 23400 · ω) 23400 800 ∂P
        = 0.2 ^ 2 * day * ((23400 - 800 + 1) * (800 - 1) / (23400 * 800)) ∧
      0.96 * (0.2 ^ 2 * day) < ∫ ω, twoScaleVariance (noisyObs 0.2 B ε day 23400 · ω) 23400 800 ∂P ∧
      ∫ ω, twoScaleVariance (noisyObs 0.2 B ε day 23400 · ω) 23400 800 ∂P
        < 0.97 * (0.2 ^ 2 * day) := by
  have h : ∫ ω, twoScaleVariance (noisyObs 0.2 B ε day 23400 · ω) 23400 800 ∂P
      = 0.2 ^ 2 * day * ((23400 - 800 + 1) * (800 - 1) / (23400 * 800)) := by
    rw [integral_twoScaleVariance hB hε day (by norm_num) (by norm_num)]
    norm_num
  refine ⟨h, ?_, ?_⟩ <;> rw [h] <;> norm_num [day]

end MathFinLib.Examples.TickDataVarianceSwap
