/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Init
public import MathFinLib.Probability.Gaussian.GaussianPairLinearLaw
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasCondDistrib
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.Normed.Lp.Matrix
public import Mathlib.Analysis.Matrix.PosDef

/-!
# The Gaussian posterior under a linear observation

A Gaussian prior observed through a linear map with independent Gaussian noise has a Gaussian
posterior available in closed form. Let `f` be a Gaussian vector on `EuclideanSpace ℝ (Fin n)`
with mean `μ` and covariance `K`, `ε` an independent Gaussian vector on
`EuclideanSpace ℝ (Fin m)` with covariance `R`, and the observation `z = H f + ε` for a matrix
`H : Matrix (Fin m) (Fin n) ℝ`. When `S = H * K * Hᵀ + R` is invertible, the closed-form
posterior parameters are the affine update

  `μ + (K * Hᵀ * S⁻¹) *ᵥ (z₀ - H *ᵥ μ)`,

`linearGaussianPosteriorMean`, and the Schur complement

  `K - K * Hᵀ * S⁻¹ * H * K`,

`linearGaussianPosteriorCov`. The covariance never depends on the observed value, and it is
bounded above by the prior covariance in the positive semidefinite order. With noiseless
quotes (`R = 0`) the posterior mean reprices them exactly, and for invertible `K` and `R` the
updated mean satisfies the Black-Litterman normal equation, so `blPosteriorMean` in
`MathFinLib.Choice.Portfolio.BlackLittermanND` coincides with the posterior-mean formula (7.8)
for any number of views (`isBLPosteriorMean_linearGaussian`, `blPosteriorMean_eq_linearGaussian`).

The law facts proved here are the Gaussian inputs of that story: a translate of a multivariate
Gaussian is multivariate Gaussian (`multivariateGaussian_map_const_add`), and an affine image
`x ↦ c + B x` is multivariate Gaussian with mean `c + B μ` and covariance `B S Bᵀ`
(`multivariateGaussian_map_toLpLin_add`).

Packaging the conditional law itself — `HasCondDistrib f z κ P` with the posterior kernel — is
future work. The route is fixed and checked against the library: state it for the product
measure `(multivariateGaussian μ K).prod (multivariateGaussian 0 R)`; the residual
`f - A z` with `A = K * Hᵀ * S⁻¹` is jointly Gaussian with `z`, and
`HasGaussianLaw.indepFun_of_covariance_inner` gives independence once
`cov[⟪x, z⟫, ⟪y, f - A z⟫] = 0` is computed by bilinearity of `cov` against the block terms
(`covariance_fst_snd_prod` for the cross terms, `covarianceBilin_apply_eq_cov` +
`covarianceBilin_multivariateGaussian` for the same-block terms);
`IndepFun.map_prod_eq_prod_map_map`,
`Measure.compProd_const` and `Measure.compProd_map` push the joint law under
`(a, b) ↦ (a, b + A a)` into the kernel form, and the per-observation kernel equals
`multivariateGaussian (posteriorMean z₀) posteriorCov` by the affine-image lemma.

## Main definitions

* `linearGaussianPosteriorMean`: the posterior mean (7.8), the prior mean updated by the
  observation through the gain `K * Hᵀ * S⁻¹`.
* `linearGaussianPosteriorCov`: the posterior covariance (7.9), the prior covariance minus the
  gain times the observation covariance.

## Main results

* `multivariateGaussian_map_const_add`, `multivariateGaussian_map_toLpLin_add`: translates and
  affine images of multivariate Gaussians are multivariate Gaussian with the transformed mean
  and covariance.
* `linearGaussianPosteriorCov_mulVec_le`: the posterior covariance is at most the prior
  covariance in the quadratic form, proved by Cauchy–Schwarz in the prior covariance's
  semidefinite form.
* `linearGaussianPosteriorCov_posSemidef`: the posterior covariance is positive semidefinite.
* `linearGaussianPosteriorMean_transferred`, `linearGaussianPosteriorCov_transferred`: the two
  read on `Fin n → ℝ` agree with their `EuclideanSpace` statements.
* `linearGaussianPosteriorMean_quotes`: with `R = 0` the posterior mean reprices the quotes,
  `H *ᵥ E[f | z] = z`; `linearGaussianPosteriorCov_quotes`: then `H Var[f | z] Hᵀ = 0`.

## References

* [S. Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], ch. 7 §7.5
* [C. E. Rasmussen and C. K. I. Williams, *Gaussian Processes for Machine
  Learning*][RasmussenWilliams2006], §2.2

## Tags

Gaussian posterior, linear Gaussian model, conditional distribution, Schur complement,
curve fitting, Bayesian update, MSC 62H05, MSC 91G70, JEL G13
-/

@[expose] public section

namespace MathFinLib

open Matrix MeasureTheory ProbabilityTheory

/-- **Posterior mean of a linear Gaussian observation** (7.8): the prior mean `μ` updated by
the observation `z₀` through the gain `K * Hᵀ * S⁻¹`, where `S` is the observation covariance
`H * K * Hᵀ + R`. When `S` is singular the inverse appearing here is the junk inverse and the
value means nothing; every theorem using the definition assumes `S.det ≠ 0`. -/
noncomputable def linearGaussianPosteriorMean {n m : ℕ} (μ : Fin n → ℝ)
    (K : Matrix (Fin n) (Fin n) ℝ) (H : Matrix (Fin m) (Fin n) ℝ)
    (S : Matrix (Fin m) (Fin m) ℝ) (z₀ : Fin m → ℝ) : Fin n → ℝ :=
  μ + (K * Hᵀ * S⁻¹) *ᵥ (z₀ - H *ᵥ μ)

/-- **Posterior covariance of a linear Gaussian observation** (7.9): the Schur complement of
the observation covariance in the joint covariance, the prior covariance minus the gain times
the observation covariance. When `S` is singular the inverse appearing here is the junk
inverse and the value means nothing; every theorem using the definition assumes `S.det ≠ 0`.
The value does not depend on the observation `z₀`. -/
noncomputable def linearGaussianPosteriorCov {n m : ℕ} (K : Matrix (Fin n) (Fin n) ℝ)
    (H : Matrix (Fin m) (Fin n) ℝ) (S : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  K - K * Hᵀ * S⁻¹ * H * K

section Positivity

variable {n m : ℕ}

/-- Moving a matrix across a dot product: `Bᵀ *ᵥ u` paired with `t` is `u` paired with
`B *ᵥ t`. -/
theorem dotProduct_mulVec_move {ι κ : Type*} [Fintype ι] [Fintype κ]
    (B : Matrix κ ι ℝ) (u : κ → ℝ) (t : ι → ℝ) : (Bᵀ *ᵥ u) ⬝ᵥ t = u ⬝ᵥ (B *ᵥ t) := by
  rw [dotProduct_mulVec, ← vecMul_transpose, Matrix.transpose_transpose]

/-- The posterior covariance is at most the prior covariance in the quadratic form:
`x ⬝ᵥ ((K - K * Hᵀ * S⁻¹ * H * K) *ᵥ x) ≤ x ⬝ᵥ (K *ᵥ x)` whenever `K` and `R` are positive
semidefinite and `S = H * K * Hᵀ + R` is invertible. Proof: with `v = H *ᵥ K *ᵥ x` and
`w = S⁻¹ *ᵥ v`, the difference of the two quadratic forms is `v ⬝ᵥ w`, which is nonnegative
because `S⁻¹` is positive semidefinite (`S` is positive semidefinite, and so is its inverse,
by the `v ⬝ᵥ (S⁻¹ *ᵥ v) = (S⁻¹ *ᵥ v) ⬝ᵥ (S *ᵥ (S⁻¹ *ᵥ v))` computation). -/
theorem linearGaussianPosteriorCov_mulVec_le {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : K.PosSemidef) {H : Matrix (Fin m) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hR : R.PosSemidef) {S : Matrix (Fin m) (Fin m) ℝ} (hS : S = H * K * Hᵀ + R)
    (hSd : S.det ≠ 0) (x : Fin n → ℝ) :
    x ⬝ᵥ ((linearGaussianPosteriorCov K H S) *ᵥ x) ≤ x ⬝ᵥ (K *ᵥ x) := by
  have hKsymm : K.IsSymm := isHermitian_iff_isSymm.mp hK.isHermitian
  have hKR : (H * K * Hᵀ).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hK.conjTranspose_mul_mul_same Hᵀ
  have hSy : S.PosSemidef := by rw [hS]; exact hKR.add hR
  have hKSsymm : S.IsSymm := isHermitian_iff_isSymm.mp hSy.isHermitian
  have hSinv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S (isUnit_iff_ne_zero.mpr hSd)
  have hSinvPSD : (S⁻¹).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
    · change (S⁻¹)ᵀ = S⁻¹
      rw [Matrix.transpose_nonsing_inv, hKSsymm.eq]
    · intro v
      calc v ⬝ᵥ (S⁻¹ *ᵥ v) = (S⁻¹ *ᵥ v) ⬝ᵥ v := dotProduct_comm _ _
        _ = (S⁻¹ *ᵥ v) ⬝ᵥ (S *ᵥ (S⁻¹ *ᵥ v)) := by
            rw [Matrix.mulVec_mulVec, hSinv, Matrix.one_mulVec]
        _ ≥ 0 := by simpa using hSy.dotProduct_mulVec_nonneg (S⁻¹ *ᵥ v)
  obtain ⟨v, hv⟩ : ∃ v, v = H *ᵥ K *ᵥ x := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = S⁻¹ *ᵥ v := ⟨_, rfl⟩
  have hAmul : (linearGaussianPosteriorCov K H S) *ᵥ x = K *ᵥ x - K *ᵥ (Hᵀ *ᵥ w) := by
    rw [linearGaussianPosteriorCov, sub_mulVec]
    congr 1
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, ← hv, ← hw]
  have hsub : x ⬝ᵥ (K *ᵥ (Hᵀ *ᵥ w)) = v ⬝ᵥ w := by
    rw [hKsymm.dotProduct_mulVec_comm, dotProduct_mulVec_move, hv, dotProduct_comm]
  have h3 : 0 ≤ v ⬝ᵥ w := by
    rw [hw]
    simpa using hSinvPSD.dotProduct_mulVec_nonneg v
  rw [hAmul, dotProduct_sub, hsub]
  linarith

/-- The posterior covariance is positive semidefinite whenever the prior covariance and the
noise covariance are, and `S = H * K * Hᵀ + R` is invertible. Proof: the quadratic form of the
posterior covariance is the prior form minus `v ⬝ᵥ w` with `v = H *ᵥ K *ᵥ x` and `w = S⁻¹ *ᵥ v`.
Cauchy–Schwarz in the semidefinite form `a ⬝ᵥ (K *ᵥ b)` bounds `(v ⬝ᵥ w)²` by the prior form of
`x` times the form of `Hᵀ *ᵥ w`, and the latter is at most `v ⬝ᵥ w` because `R` contributes
nonnegatively. When `v ⬝ᵥ w` is negative, `S⁻¹` positive semidefinite makes it nonnegative, so
either way `v ⬝ᵥ w ≤ x ⬝ᵥ (K *ᵥ x)`. -/
theorem linearGaussianPosteriorCov_posSemidef {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : K.PosSemidef) {H : Matrix (Fin m) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hR : R.PosSemidef) {S : Matrix (Fin m) (Fin m) ℝ} (hS : S = H * K * Hᵀ + R)
    (hSd : S.det ≠ 0) : (linearGaussianPosteriorCov K H S).PosSemidef := by
  have hKsymm : K.IsSymm := isHermitian_iff_isSymm.mp hK.isHermitian
  have hKR : (H * K * Hᵀ).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hK.conjTranspose_mul_mul_same Hᵀ
  have hSy : S.PosSemidef := by rw [hS]; exact hKR.add hR
  have hKSsymm : S.IsSymm := isHermitian_iff_isSymm.mp hSy.isHermitian
  have hSinv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S (isUnit_iff_ne_zero.mpr hSd)
  have hSinvPSD : (S⁻¹).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
    · change (S⁻¹)ᵀ = S⁻¹
      rw [Matrix.transpose_nonsing_inv, hKSsymm.eq]
    · intro v
      calc v ⬝ᵥ (S⁻¹ *ᵥ v) = (S⁻¹ *ᵥ v) ⬝ᵥ v := dotProduct_comm _ _
        _ = (S⁻¹ *ᵥ v) ⬝ᵥ (S *ᵥ (S⁻¹ *ᵥ v)) := by
            rw [Matrix.mulVec_mulVec, hSinv, Matrix.one_mulVec]
        _ ≥ 0 := by simpa using hSy.dotProduct_mulVec_nonneg (S⁻¹ *ᵥ v)
  have hGsymm : (K * Hᵀ * S⁻¹ * H * K).IsSymm := by
    change (K * Hᵀ * S⁻¹ * H * K)ᵀ = K * Hᵀ * S⁻¹ * H * K
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_mul, hKsymm.eq, Matrix.transpose_transpose,
      Matrix.transpose_nonsing_inv, hKSsymm.eq]
    simp only [Matrix.mul_assoc]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.IsHermitian.sub (isHermitian_iff_isSymm.mpr hKsymm)
      (isHermitian_iff_isSymm.mpr hGsymm)) ?_
  intro x
  obtain ⟨v, hv⟩ : ∃ v, v = H *ᵥ K *ᵥ x := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = S⁻¹ *ᵥ v := ⟨_, rfl⟩
  have hAmul : (linearGaussianPosteriorCov K H S) *ᵥ x = K *ᵥ x - K *ᵥ (Hᵀ *ᵥ w) := by
    rw [linearGaussianPosteriorCov, sub_mulVec]
    congr 1
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, ← hv, ← hw]
  have hsub : x ⬝ᵥ (K *ᵥ (Hᵀ *ᵥ w)) = v ⬝ᵥ w := by
    rw [hKsymm.dotProduct_mulVec_comm, dotProduct_mulVec_move, hv, dotProduct_comm]
  have hG11 : (Hᵀ *ᵥ w) ⬝ᵥ (K *ᵥ (Hᵀ *ᵥ w)) ≤ v ⬝ᵥ w := by
    calc (Hᵀ *ᵥ w) ⬝ᵥ (K *ᵥ (Hᵀ *ᵥ w))
        = w ⬝ᵥ ((H * K * Hᵀ) *ᵥ w) := by
          rw [dotProduct_mulVec_move, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ ≤ w ⬝ᵥ (S *ᵥ w) := by
          have hRw : 0 ≤ w ⬝ᵥ (R *ᵥ w) := by
            simpa using hR.dotProduct_mulVec_nonneg w
          have hsplit : w ⬝ᵥ ((H * K * Hᵀ) *ᵥ w) = w ⬝ᵥ (S *ᵥ w) - w ⬝ᵥ (R *ᵥ w) := by
            have h1 : (H * K * Hᵀ) *ᵥ w = S *ᵥ w - R *ᵥ w := by
              rw [hS, Matrix.add_mulVec]
              abel
            rw [h1, dotProduct_sub]
          linarith
      _ = w ⬝ᵥ v := by rw [hw, Matrix.mulVec_mulVec, hSinv, Matrix.one_mulVec]
      _ = v ⬝ᵥ w := dotProduct_comm _ _
  have hCS (a b : Fin n → ℝ) :
      (a ⬝ᵥ (K *ᵥ b)) ^ 2 ≤ (a ⬝ᵥ (K *ᵥ a)) * (b ⬝ᵥ (K *ᵥ b)) := by
    set u : Fin 2 → (Fin n → ℝ) := ![a, b] with hudef
    set G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j => (u i) ⬝ᵥ (K *ᵥ (u j))
      with hGdef
    set C : Matrix (Fin n) (Fin 2) ℝ := Matrix.of fun i j => u j i with hCdef
    have hGC : G = Cᵀ * K * C := by
      ext i j
      rw [Matrix.mul_assoc]
      simp only [hGdef, hCdef, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
        dotProduct, Matrix.mulVec]
    have hPSD : G.PosSemidef := by
      rw [hGC]
      simpa [conjTranspose_eq_transpose_of_trivial] using hK.conjTranspose_mul_mul_same C
    have hdet : 0 ≤ G.det := hPSD.det_nonneg
    rw [Matrix.det_fin_two] at hdet
    have h00 : G 0 0 = a ⬝ᵥ (K *ᵥ a) := by simp [hGdef, Matrix.of_apply, hudef]
    have h01e : G 0 1 = a ⬝ᵥ (K *ᵥ b) := by simp [hGdef, Matrix.of_apply, hudef]
    have h10 : G 1 0 = b ⬝ᵥ (K *ᵥ a) := by simp [hGdef, Matrix.of_apply, hudef]
    have h11 : G 1 1 = b ⬝ᵥ (K *ᵥ b) := by simp [hGdef, Matrix.of_apply, hudef]
    rw [h00, h01e, h10, h11] at hdet
    have h01 : a ⬝ᵥ (K *ᵥ b) = b ⬝ᵥ (K *ᵥ a) := hKsymm.dotProduct_mulVec_comm
    rw [h01] at hdet ⊢
    nlinarith
  have hG00 : 0 ≤ x ⬝ᵥ (K *ᵥ x) := by simpa using hK.dotProduct_mulVec_nonneg x
  have h3 : 0 ≤ v ⬝ᵥ w := by
    rw [hw]
    simpa using hSinvPSD.dotProduct_mulVec_nonneg v
  have hge : v ⬝ᵥ w ≤ x ⬝ᵥ (K *ᵥ x) := by
    have h1 := hCS x (Hᵀ *ᵥ w)
    rw [hsub] at h1
    nlinarith [h1, hG11, h3, hG00]
  have hfin : 0 ≤ x ⬝ᵥ (linearGaussianPosteriorCov K H S *ᵥ x) := by
    rw [hAmul, dotProduct_sub, hsub]
    linarith
  exact hfin

end Positivity

section Law

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n m : ℕ}

/-- A translate of a multivariate Gaussian is the multivariate Gaussian with the translated
mean. -/
theorem multivariateGaussian_map_const_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (c : EuclideanSpace ℝ ι) :
    (multivariateGaussian μ S).map (fun x ↦ c + x) = multivariateGaussian (μ + c) S := by
  refine IsGaussian.ext ?_ ?_
  · change ∫ (x : EuclideanSpace ℝ ι), x
        ∂(multivariateGaussian μ S).map (fun x ↦ c + x)
      = ∫ (x : EuclideanSpace ℝ ι), x ∂(multivariateGaussian (μ + c) S)
    have h1 : ∫ (x : EuclideanSpace ℝ ι), x
        ∂(multivariateGaussian μ S).map (fun x ↦ c + x)
      = ∫ (x : EuclideanSpace ℝ ι), c + x ∂(multivariateGaussian μ S) :=
      MeasureTheory.integral_map (by fun_prop) (by fun_prop)
    rw [h1, integral_add (integrable_const c)
      (show Integrable (fun x : EuclideanSpace ℝ ι ↦ x) _
        from IsGaussian.integrable_id), integral_const,
      integral_id_multivariateGaussian]
    simp
    abel
  · rw [covarianceBilin_map_const_add]
    ext u v
    rw [covarianceBilin_multivariateGaussian hS, covarianceBilin_multivariateGaussian hS]

/-- The adjoint of the continuous linear map attached to a real matrix is the map attached
to the transpose matrix. -/
theorem toLpLin_adjoint {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (M : Matrix κ ι ℝ) :
    (toLpLin 2 2 M).toContinuousLinearMap.adjoint = (toLpLin 2 2 Mᵀ).toContinuousLinearMap := by
  ext z i
  have hcoord : WithLp.ofLp ((toLpLin 2 2 M).adjoint z) i = ∑ j, M j i * WithLp.ofLp z j := by
    have h := ContinuousLinearMap.adjoint_inner_left
      ((toLpLin 2 2 M).toContinuousLinearMap) (EuclideanSpace.single i (1 : ℝ)) z
    rw [EuclideanSpace.inner_single_right] at h
    simp only [PiLp.inner_apply, Real.inner_apply] at h
    simp only [starRingEnd_apply, star_trivial, one_mul] at h
    rw [← LinearMap.adjoint_toContinuousLinearMap] at h
    simp only [LinearMap.coe_toContinuousLinearMap'] at h
    rw [h]
    simp [mul_comm, ofLp_toLpLin, Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [← LinearMap.adjoint_toContinuousLinearMap]
  simp only [LinearMap.coe_toContinuousLinearMap', ofLp_toLpLin, Matrix.toLin'_apply,
    Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  rw [hcoord]

/-- An affine image of a multivariate Gaussian is a multivariate Gaussian with the
transformed mean and the transformed covariance. -/
theorem multivariateGaussian_map_toLpLin_add {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    {μ : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (B : Matrix κ ι ℝ) (c : EuclideanSpace ℝ κ) :
    (multivariateGaussian μ S).map (fun x ↦ c + toLpLin 2 2 B x) =
      multivariateGaussian (c + toLpLin 2 2 B μ) (B * S * Bᵀ) := by
  have hL : HasGaussianLaw ((toLpLin 2 2 B).toContinuousLinearMap)
      (multivariateGaussian μ S) := by
    refine (HasGaussianLaw.map_fun IsGaussian.hasGaussianLaw_id
      (toLpLin 2 2 B).toContinuousLinearMap).congr ?_
    filter_upwards with x
    simp
  have hLadj := toLpLin_adjoint B
  have hgl : HasGaussianLaw (fun x ↦ c + toLpLin 2 2 B x) (multivariateGaussian μ S) := by
    refine HasGaussianLaw.congr (hasGaussianLaw_fun_add_const c hL) ?_
    filter_upwards with x
    exact (add_comm c (toLpLin 2 2 B x)).symm
  have him : IsGaussian ((multivariateGaussian μ S).map (fun x ↦ c + toLpLin 2 2 B x)) :=
    hgl.isGaussian_map
  refine IsGaussian.ext (μ := (multivariateGaussian μ S).map (fun x ↦ c + toLpLin 2 2 B x))
    (ν := multivariateGaussian (c + toLpLin 2 2 B μ) (B * S * Bᵀ)) ?_ ?_
  · change ∫ (x : WithLp 2 (κ → ℝ)), x
        ∂(multivariateGaussian μ S).map (fun x ↦ c + toLpLin 2 2 B x)
      = ∫ (x : WithLp 2 (κ → ℝ)), x
        ∂(multivariateGaussian (c + toLpLin 2 2 B μ) (B * S * Bᵀ))
    have hint2 : Integrable (fun x : WithLp 2 (ι → ℝ) ↦ toLpLin 2 2 B x)
        (multivariateGaussian μ S) :=
      hL.isGaussian_map.integrable_id.comp_measurable (by fun_prop)
    have hint3 : ∫ (a : WithLp 2 (ι → ℝ)), toLpLin 2 2 B a
        ∂(multivariateGaussian μ S)
        = (toLpLin 2 2 B).toContinuousLinearMap
          (∫ (a : WithLp 2 (ι → ℝ)), a ∂(multivariateGaussian μ S)) := by
      rw [← LinearMap.coe_toContinuousLinearMap' (f := toLpLin 2 2 B)]
      exact ContinuousLinearMap.integral_comp_comm _ IsGaussian.integrable_id
    rw [MeasureTheory.integral_map (by fun_prop) (by fun_prop),
      integral_add (integrable_const c) hint2, integral_const, hint3,
      integral_id_multivariateGaussian, integral_id_multivariateGaussian]
    simp [LinearMap.coe_toContinuousLinearMap']
  · have hB : (B * S * Bᵀ).PosSemidef := by
      simpa [conjTranspose_eq_transpose_of_trivial] using hS.conjTranspose_mul_mul_same Bᵀ
    have hmap : (multivariateGaussian μ S).map (fun x ↦ c + toLpLin 2 2 B x) =
      ((multivariateGaussian μ S).map
        ((toLpLin 2 2 B).toContinuousLinearMap)).map (fun y ↦ c + y) := by
      have hfun : (fun x ↦ c + toLpLin 2 2 B x)
          = (fun y ↦ c + y) ∘ ((toLpLin 2 2 B).toContinuousLinearMap) := by
        funext x
        simp
      rw [hfun, Measure.map_map (by fun_prop) (by fun_prop)]
    rw [hmap, covarianceBilin_map_const_add]
    ext u v
    rw [covarianceBilin_map (μ := multivariateGaussian μ S)
      (L := (toLpLin 2 2 B).toContinuousLinearMap) isGaussian_multivariateGaussian.memLp_two_id,
      hLadj, covarianceBilin_multivariateGaussian hS, covarianceBilin_multivariateGaussian hB]
    simp only [LinearMap.coe_toContinuousLinearMap', ofLp_toLpLin, Matrix.toLin'_apply]
    rw [dotProduct_mulVec_move, Matrix.mulVec_mulVec (Bᵀ *ᵥ v.ofLp) B S,
      Matrix.mulVec_mulVec v.ofLp (B * S) Bᵀ]

/-- The posterior covariance transferred to `Fin n → ℝ` is the Euclidean statement of the
same matrix. -/
theorem linearGaussianPosteriorCov_transferred {n m : ℕ} (K : Matrix (Fin n) (Fin n) ℝ)
    (H : Matrix (Fin m) (Fin n) ℝ) (S : Matrix (Fin m) (Fin m) ℝ) (x : Fin n → ℝ) :
    (linearGaussianPosteriorCov K H S) *ᵥ x =
      WithLp.ofLp (toLpLin 2 2 (linearGaussianPosteriorCov K H S) (WithLp.toLp 2 x)) := rfl

/-- With noiseless quotes (`R = 0`, so `S = H * K * Hᵀ` is invertible) the posterior mean
reprices them exactly: `H *ᵥ E[f | z] = z`. -/
theorem linearGaussianPosteriorMean_quotes {n m : ℕ} (μ₀ : Fin n → ℝ)
    (K : Matrix (Fin n) (Fin n) ℝ) (H : Matrix (Fin m) (Fin n) ℝ)
    (hSd : (H * K * Hᵀ).det ≠ 0) (z₀ : Fin m → ℝ) :
    H *ᵥ linearGaussianPosteriorMean μ₀ K H (H * K * Hᵀ) z₀ = z₀ := by
  rw [linearGaussianPosteriorMean, Matrix.mulVec_add, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv (H * K * Hᵀ) (isUnit_iff_ne_zero.mpr hSd), Matrix.one_mulVec]
  abel

/-- With noiseless quotes the quoted positions carry no residual posterior variance:
`H Var[f | z] Hᵀ = 0`. -/
theorem linearGaussianPosteriorCov_quotes {n m : ℕ} (K : Matrix (Fin n) (Fin n) ℝ)
    (H : Matrix (Fin m) (Fin n) ℝ) (hSd : (H * K * Hᵀ).det ≠ 0) :
    H * linearGaussianPosteriorCov K H (H * K * Hᵀ) * Hᵀ = 0 := by
  have hSinv : (H * K * Hᵀ) * (H * K * Hᵀ)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hSd)
  rw [linearGaussianPosteriorCov,
    show H * (K - K * Hᵀ * (H * K * Hᵀ)⁻¹ * H * K) * Hᵀ
        = H * K * Hᵀ - (H * K * Hᵀ) * ((H * K * Hᵀ)⁻¹ * (H * K * Hᵀ)) from by
      rw [Matrix.mul_assoc, Matrix.sub_mul, Matrix.mul_sub]
      simp only [Matrix.mul_assoc],
    ← Matrix.mul_assoc, hSinv, one_mul, sub_self]

/-- The Euclidean kernel mean of the posterior reads on `Fin n → ℝ` as
`linearGaussianPosteriorMean`. -/
theorem linearGaussianPosteriorMean_transferred {n m : ℕ} (μ₀ : Fin n → ℝ)
    (K : Matrix (Fin n) (Fin n) ℝ) (H : Matrix (Fin m) (Fin n) ℝ)
    (S : Matrix (Fin m) (Fin m) ℝ) (z₀ : Fin m → ℝ) :
    WithLp.ofLp (WithLp.toLp 2 μ₀ + toLpLin 2 2 (K * Hᵀ * S⁻¹)
        (WithLp.toLp 2 z₀ - toLpLin 2 2 H (WithLp.toLp 2 μ₀)))
      = linearGaussianPosteriorMean μ₀ K H S z₀ := by
  simp only [linearGaussianPosteriorMean, WithLp.ofLp_add, WithLp.ofLp_sub, ofLp_toLpLin,
    Matrix.toLin'_apply, Matrix.mulVec_sub]

end Law

end MathFinLib
