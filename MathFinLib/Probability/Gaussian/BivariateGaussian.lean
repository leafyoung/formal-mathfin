/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Gaussian.GaussianRegression

/-!
# Conditional expectation of a bivariate Gaussian

For `(X, Y)` jointly Gaussian with means `μ_X, μ_Y`, `Var Y = σ_Y² > 0` and
`Cov(X, Y) = ρ σ_X σ_Y` with `σ_X > 0` (`BivariateGaussianHyp`):

    E[X | σ(Y)] = μ_X + (ρ σ_X / σ_Y) (Y − μ_Y)   a.s.

The hypotheses do not ask that `Var X = σ_X²` or `|ρ| < 1`: only the covariance of `X` with `Y`
enters. The standard bivariate normal law of `Probability/Gaussian/BivariateNormalCDF.lean`
satisfies them (`bivariateGaussianHyp_bivariateNormalLaw`), giving `E[X | Y] = r Y` there.

## Main definitions

* `BivariateGaussianHyp`: the hypotheses of the conditional-expectation formula for a pair
  `(X, Y)` with means `μ_X, μ_Y`, `Var Y = σ_Y² > 0` and `Cov(X, Y) = ρ σ_X σ_Y`.

## Main results

* `conditional_expectation_formula`: under `BivariateGaussianHyp`,
  `E[X | σ(Y)] = μ_X + (ρ σ_X / σ_Y) (Y − μ_Y)` almost surely.

## References

* [Y. F. Saporito, *Stochastic Processes*][Saporito], Theorem B.1.3(2)

## Tags

conditional expectation, jointly Gaussian, regression coefficient, correlation, bivariate normal,
MSC 60E05, MSC 60G15
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory

/-- Hypotheses for the bivariate Gaussian conditional-expectation formula. -/
structure BivariateGaussianHyp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : Ω → ℝ) (μ_X μ_Y σ_X σ_Y ρ : ℝ) : Prop where
  σ_X_pos : 0 < σ_X
  σ_Y_pos : 0 < σ_Y
  X_meas : Measurable X
  Y_meas : Measurable Y
  /-- (X, Y) is jointly Gaussian. -/
  joint_gaussian : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) P
  /-- Marginal mean of X. -/
  mean_X : ∫ ω, X ω ∂P = μ_X
  /-- Marginal mean of Y. -/
  mean_Y : ∫ ω, Y ω ∂P = μ_Y
  /-- Variance of Y is σ_Y². -/
  var_Y : Var[Y; P] = σ_Y ^ 2
  /-- Cov(X, Y) = ρ σ_X σ_Y. -/
  cov_XY : cov[X, Y; P] = ρ * σ_X * σ_Y

namespace BivariateGaussianHyp

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P]
  {X Y : Ω → ℝ} {μ_X μ_Y σ_X σ_Y ρ : ℝ}

/-- Conditional expectation formula for a bivariate Gaussian. -/
theorem conditional_expectation_formula
    (h : BivariateGaussianHyp P X Y μ_X μ_Y σ_X σ_Y ρ) :
    (P[X | MeasurableSpace.comap Y inferInstance])
      =ᵐ[P] fun ω ↦ μ_X + (ρ * σ_X / σ_Y) * (Y ω - μ_Y) := by
  have hβ : cov[X, Y; P] / Var[Y; P] = ρ * σ_X / σ_Y := by
    have := h.σ_Y_pos.ne'
    rw [h.cov_XY, h.var_Y]
    field_simp
  simpa only [hβ, h.mean_X, h.mean_Y]
    using condExp_eq_of_hasGaussianLaw_prod h.joint_gaussian h.X_meas h.Y_meas

end BivariateGaussianHyp

end MathFinLib
