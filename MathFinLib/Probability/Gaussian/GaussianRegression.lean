/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, Yang Ye
-/
module

public import MathFinLib.Probability.Analysis.FiniteMeasureCauchySchwarz
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-!
# The regression of a Gaussian variable on finitely many others

Let `X, Y₁, …, Yₙ` be jointly Gaussian. If the coefficients `b` solve the normal equations
`Cov(X, Yᵢ) = ∑ⱼ bⱼ Cov(Yⱼ, Yᵢ)`, the residual `X - ∑ⱼ bⱼ Yⱼ` is uncorrelated with every `Yᵢ`, hence
independent of them. So the best affine predictor is the conditional expectation:

  `E[X | Y₁, …, Yₙ] = E X + ∑ⱼ bⱼ (Yⱼ - E Yⱼ)`.

The covariance matrix of the `Yᵢ` may be singular: any solution of the normal equations will do. For
one variable `Y` the coefficient is `Cov(X, Y) / Var Y`, and if `Y` is constant both are `0`.

The bivariate formula (`BivariateGaussianHyp.conditional_expectation_formula`), the posterior mean
of Black and Litterman (`condExp_eq_posteriorMean1d`) and exact credibility
(`condExp_latent_gaussian`) are cases.

## Main definitions

None.

## Main results

* `condExp_eq_of_normal_equations`: the formula for finitely many variables.
* `condExp_eq_of_hasGaussianLaw_prod`: the formula for one.

## References

* [Y. F. Saporito, *Stochastic Processes*][Saporito], Theorem B.1.3(2)

## Tags

Gaussian regression, conditional expectation, normal equations, best affine predictor, MSC 60E05,
MSC 62H05
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}

/-- **Gaussian regression.** Let `X` and the `Yᵢ` be jointly Gaussian and let `b` solve the normal
equations `Cov(X, Yᵢ) = ∑ⱼ bⱼ Cov(Yⱼ, Yᵢ)`. Then the conditional expectation of `X` given the `Yᵢ`
is `E X + ∑ⱼ bⱼ (Yⱼ - E Yⱼ)`. -/
theorem condExp_eq_of_normal_equations {ι : Type*} [Fintype ι] {Y : ι → Ω → ℝ}
    (h : HasGaussianLaw (fun ω ↦ (X ω, fun i ↦ Y i ω)) P) (hX : Measurable X)
    (hY : ∀ i, Measurable (Y i)) {b : ι → ℝ}
    (hb : ∀ i, cov[X, Y i; P] = ∑ j, b j * cov[Y j, Y i; P]) :
    P[X | MeasurableSpace.comap (fun ω i ↦ Y i ω) inferInstance]
      =ᵐ[P] fun ω ↦ P[X] + ∑ j, b j * (Y j ω - P[Y j]) := by
  have hX2 : MemLp X 2 P := h.fst.memLp_two
  have hY2 (i : ι) : MemLp (Y i) 2 P := (h.snd.eval i).memLp_two
  have hS2 : MemLp (fun ω ↦ ∑ j, b j * Y j ω) 2 P :=
    memLp_finsetSum _ fun j _ ↦ (hY2 j).const_mul _
  have hXi : Integrable X P := hX2.integrable one_le_two
  have hYi (i : ι) : Integrable (Y i) P := (hY2 i).integrable one_le_two
  have hSi : Integrable (fun ω ↦ ∑ j, b j * Y j ω) P := hS2.integrable one_le_two
  have hYm : Measurable fun ω i ↦ Y i ω := .of_eval hY
  -- the residual is jointly Gaussian with the `Yᵢ` and uncorrelated with them
  let L : ℝ × (ι → ℝ) →L[ℝ] (Unit → ℝ) × (ι → ℝ) :=
    (ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.fst ℝ ℝ (ι → ℝ)
      - ∑ j, b j • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j ∘L
        ContinuousLinearMap.snd ℝ ℝ (ι → ℝ))).prod (ContinuousLinearMap.snd ℝ ℝ (ι → ℝ))
  have hL : (fun ω ↦ L (X ω, fun i ↦ Y i ω))
      = fun ω ↦ (fun _ : Unit ↦ X ω - ∑ j, b j * Y j ω, fun i ↦ Y i ω) := by
    funext ω
    simp [L]
  have hcov (i : ι) : cov[fun ω ↦ X ω - ∑ j, b j * Y j ω, Y i; P] = 0 := by
    rw [covariance_fun_sub_left hX2 hS2 (hY2 i),
      covariance_fun_sum_left (fun j ↦ (hY2 j).const_mul _) (hY2 i), hb]
    simp [covariance_const_mul_left]
  have hind : (fun ω ↦ X ω - ∑ j, b j * Y j ω) ⟂ᵢ[P] fun ω i ↦ Y i ω :=
    ((hL ▸ h.map_fun L).indepFun_of_covariance_eval fun _ i ↦ hcov i).comp (measurable_pi_apply ())
      measurable_id
  have hR := condExp_indep_eq (hX.sub (Finset.measurable_fun_sum _ fun j _ ↦
    (hY j).const_mul (b j))).comap_le hYm.comap_le (comap_measurable _).stronglyMeasurable hind
  have hS : P[fun ω ↦ ∑ j, b j * Y j ω | MeasurableSpace.comap (fun ω i ↦ Y i ω) inferInstance]
      = fun ω ↦ ∑ j, b j * Y j ω :=
    condExp_of_stronglyMeasurable hYm.comap_le
      ((by fun_prop : Measurable fun y : ι → ℝ ↦ ∑ j, b j * y j).comp
        (comap_measurable fun ω i ↦ Y i ω)).stronglyMeasurable hSi
  filter_upwards [hR, condExp_sub hXi hSi (MeasurableSpace.comap (fun ω i ↦ Y i ω) inferInstance)]
    with ω h1 h2
  have h3 := h2.symm.trans h1
  rw [Pi.sub_apply, hS, integral_sub' hXi hSi, integral_finsetSum _ fun j _ ↦ (hYi j).const_mul _]
    at h3
  simp only [integral_const_mul] at h3
  simp only [mul_sub, Finset.sum_sub_distrib]
  linarith

/-- **Gaussian regression on one variable**: `E[X | Y] = E X + Cov(X, Y) / Var Y · (Y - E Y)` for a
jointly Gaussian pair. When `Y` is constant the quotient is read as `0`. -/
theorem condExp_eq_of_hasGaussianLaw_prod {Y : Ω → ℝ} (h : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) P)
    (hX : Measurable X) (hY : Measurable Y) :
    P[X | MeasurableSpace.comap Y inferInstance]
      =ᵐ[P] fun ω ↦ P[X] + cov[X, Y; P] / Var[Y; P] * (Y ω - P[Y]) := by
  have hcov : cov[X, Y; P] = cov[X, Y; P] / Var[Y; P] * Var[Y; P] := by
    rcases eq_or_ne Var[Y; P] 0 with h0 | h0
    · have hcs := covariance_sq_le_variance_mul h.fst.memLp_two h.snd.memLp_two
      rw [h0, mul_zero] at hcs ⊢
      exact pow_eq_zero_iff two_ne_zero |>.1 (hcs.antisymm (sq_nonneg _))
    · rw [div_mul_cancel₀ _ h0]
  have hj : HasGaussianLaw (fun ω ↦ (X ω, fun _ : Unit ↦ Y ω)) P :=
    h.map_fun ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (ContinuousLinearMap.pi fun _ : Unit ↦ ContinuousLinearMap.snd ℝ ℝ ℝ))
  have hm : MeasurableSpace.comap (fun ω (_ : Unit) ↦ Y ω) inferInstance
      = MeasurableSpace.comap Y inferInstance :=
    le_antisymm
      ((by fun_prop : Measurable fun (y : ℝ) (_ : Unit) ↦ y).comp (comap_measurable Y)).comap_le
      ((measurable_pi_apply ()).comp (comap_measurable fun ω (_ : Unit) ↦ Y ω)).comap_le
  have := condExp_eq_of_normal_equations (Y := fun _ : Unit ↦ Y)
    (b := fun _ ↦ cov[X, Y; P] / Var[Y; P]) hj hX (fun _ ↦ hY)
    fun _ ↦ by simpa [covariance_self hY.aemeasurable] using hcov
  rw [hm] at this
  simpa using this

end MathFinLib
