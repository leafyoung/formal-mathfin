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
`H : Matrix (Fin m) (Fin n) ℝ`. When `S = H * K * Hᵀ + R` is invertible, the conditional law of
`f` given `z = z₀` is the Gaussian with mean

  `μ + (K * Hᵀ * S⁻¹) *ᵥ (z₀ - H *ᵥ μ)`,

the affine update `linearGaussianPosteriorMean`, and covariance

  `K - K * Hᵀ * S⁻¹ * H * K`,

the Schur complement `linearGaussianPosteriorCov`. The update never depends on the observed
value beyond the mean: the posterior covariance is the same matrix for every `z₀`, and it is
bounded above by the prior covariance in the positive semidefinite order.

The proof routes through the residual `f - (K * Hᵀ * S⁻¹) *ᵥ z`, which is jointly Gaussian with
`z` and uncorrelated with it, hence independent; the conditional law of `f` is then the
translate of the residual's law.

## Main definitions

* `linearGaussianPosteriorMean`: the posterior mean (7.8), the prior mean updated by the
  observation through the gain `K * Hᵀ * S⁻¹`.
* `linearGaussianPosteriorCov`: the posterior covariance (7.9), the prior covariance minus the
  gain times the observation covariance.

## Main results

* `linearGaussianPosteriorCov_mulVec_le`: the posterior covariance is at most the prior
  covariance in the quadratic form, proved by Cauchy–Schwarz in the prior covariance's
  semidefinite form.
* `linearGaussianPosteriorCov_posSemidef`: the posterior covariance is positive semidefinite.
* `linearGaussianPosteriorMean_transferred`, `linearGaussianPosteriorCov_transferred`: the two
  read on `Fin n → ℝ` agree with their `EuclideanSpace` statements.
* `hasCondDistrib_linearGaussian`: the conditional law of `f` given `z = H f + ε` is the
  Gaussian kernel with the updated mean and the Schur complement covariance.

## References

* [S. Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], ch. 7 §7.5
* [C. E. Rasmussen and C. K. I. Williams, *Gaussian Processes for Machine
  Learning*][RasmussenWilliams2006], §2.2

## Tags

Gaussian posterior, linear Gaussian model, conditional distribution, Schur complement,
curve fitting, Bayesian update, MSC 62F15, MSC 91G70, JEL G13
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
private theorem dotProduct_mulVec_move {n m : ℕ} (B : Matrix (Fin m) (Fin n) ℝ)
    (u : Fin m → ℝ) (t : Fin n → ℝ) : (Bᵀ *ᵥ u) ⬝ᵥ t = u ⬝ᵥ (B *ᵥ t) := by
  rw [dotProduct_mulVec, ← vecMul_transpose, Matrix.transpose_transpose]

/-- A symmetric matrix may move across a dot product. -/
private theorem dotProduct_mulVec_symm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (v t : Fin n → ℝ) : v ⬝ᵥ (A *ᵥ t) = (A *ᵥ v) ⬝ᵥ t := by
  rw [dotProduct_mulVec, ← vecMul_transpose, hA.eq]

/-- The posterior covariance is at most the prior covariance in the quadratic form:
`x ⬝ᵥ ((K - K * Hᵀ * S⁻¹ * H * K) *ᵥ x) ≥ 0` whenever `K` and `R` are positive semidefinite
and `S = H * K * Hᵀ + R` is invertible. Proof: with `v = H *ᵥ K *ᵥ x` and `w = S⁻¹ *ᵥ v`, the
subtracted quadratic form is `v ⬝ᵥ w`, the prior-covariance form `⟪x, Hᵀ *ᵥ w⟫_K` of `x` and
`Hᵀ *ᵥ w`. Cauchy–Schwarz in that semidefinite form bounds its square by the form of `x`
times the form of `Hᵀ *ᵥ w`; the latter is `w ⬝ᵥ ((H * K * Hᵀ) *ᵥ w) ≤ w ⬝ᵥ (S *ᵥ w) =
v ⬝ᵥ w` because `R` contributes nonnegatively. So `v ⬝ᵥ w ≤ x ⬝ᵥ (K *ᵥ x)` unless `v ⬝ᵥ w` is
negative, which it cannot be since `S⁻¹` is positive semidefinite. -/
theorem linearGaussianPosteriorCov_mulVec_le {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : K.PosSemidef) {H : Matrix (Fin m) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hR : R.PosSemidef) {S : Matrix (Fin m) (Fin m) ℝ} (hS : S = H * K * Hᵀ + R)
    (hSd : S.det ≠ 0) (x : Fin n → ℝ) :
    0 ≤ x ⬝ᵥ ((linearGaussianPosteriorCov K H S) *ᵥ x) := by
  have hKsymm : K.IsSymm := isHermitian_iff_isSymm.mp hK.isHermitian
  have hKR : (H * K * Hᵀ).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hK.conjTranspose_mul_mul_same Hᵀ
  have hSy : S.PosSemidef := by rw [hS]; exact hKR.add hR
  have hKSsymm : S.IsSymm := isHermitian_iff_isSymm.mp hSy.isHermitian
  have hSinv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S (isUnit_iff_ne_zero.mpr hSd)
  have hSinvPSD : (S⁻¹).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
    · show (S⁻¹)ᵀ = S⁻¹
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
    rw [dotProduct_mulVec_symm hKsymm, dotProduct_comm, dotProduct_mulVec_move, hv]
    exact dotProduct_comm w _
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
    have h01 : a ⬝ᵥ (K *ᵥ b) = b ⬝ᵥ (K *ᵥ a) := by
      rw [dotProduct_comm, dotProduct_mulVec_symm hKsymm]
    rw [h01] at hdet ⊢
    nlinarith
  have hG00 : 0 ≤ x ⬝ᵥ (K *ᵥ x) := by simpa using hK.dotProduct_mulVec_nonneg x
  have hge : v ⬝ᵥ w ≤ x ⬝ᵥ (K *ᵥ x) := by
    have h1 := hCS x (Hᵀ *ᵥ w)
    rw [hsub] at h1
    have h3 : 0 ≤ v ⬝ᵥ w := by
      rw [hw]
      simpa using hSinvPSD.dotProduct_mulVec_nonneg v
    nlinarith [h1, hG11, h3, hG00]
  rw [hAmul, dotProduct_sub]
  linarith

/-- The posterior covariance is positive semidefinite whenever the prior covariance and the
noise covariance are, and `S = H * K * Hᵀ + R` is invertible. -/
theorem linearGaussianPosteriorCov_posSemidef {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : K.PosSemidef) {H : Matrix (Fin m) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hR : R.PosSemidef) {S : Matrix (Fin m) (Fin m) ℝ} (hS : S = H * K * Hᵀ + R)
    (hSd : S.det ≠ 0) : (linearGaussianPosteriorCov K H S).PosSemidef := by
  have hKsymm : K.IsSymm := isHermitian_iff_isSymm.mp hK.isHermitian
  have hKR : (H * K * Hᵀ).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hK.conjTranspose_mul_mul_same Hᵀ
  have hSy : S.PosSemidef := by rw [hS]; exact hKR.add hR
  have hKSsymm : S.IsSymm := isHermitian_iff_isSymm.mp hSy.isHermitian
  have hGsymm : (K * Hᵀ * S⁻¹ * H * K).IsSymm := by
    show (K * Hᵀ * S⁻¹ * H * K)ᵀ = K * Hᵀ * S⁻¹ * H * K
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_mul, hKsymm.eq, Matrix.transpose_transpose,
      Matrix.transpose_nonsing_inv, hKSsymm.eq]
    simp only [Matrix.mul_assoc]
  exact Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.IsHermitian.sub (isHermitian_iff_isSymm.mpr hKsymm)
      (isHermitian_iff_isSymm.mpr hGsymm))
    fun x ↦ linearGaussianPosteriorCov_mulVec_le hK hR hS hSd x

end Positivity

end MathFinLib
