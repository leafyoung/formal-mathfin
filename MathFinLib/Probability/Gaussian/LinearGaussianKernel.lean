/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Init
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasCondDistrib
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Kernel.Composition.Prod

/-!
# Conditional normal laws under a linear map with independent noise

Let `X ~ N(m, P)` and let `V ~ N(0, R)` be independent of `X`. For the observation `Y = a + B X + V`
with `R` positive definite,

  `Y ~ N(a + B m, S)`, `S = B P Bᵀ + R`, and
  `X | Y = y ~ N(m + K (y - (a + B m)), P - K S Kᵀ)`, `K = P Bᵀ S⁻¹`.

This is Bayes' rule for a normal prior and a linear observation. The conditional covariance does not
depend on `y`. The covariance `P` may be singular, so a known component of `X` is allowed. The proof
compares the characteristic functions of the two sides of the disintegration of the joint law.

The same two facts hold conditionally on a third variable `H`, when the law of `X` given `H` is
normal with a mean that depends on `H` and a fixed covariance. These are the two steps of the Kalman
filter (`MathFinLib.StateSpaceModel`), with `H` the past observations. No law is assumed for `H`.

## Main definitions

* `gaussianKernel m hm S`: the kernel `a ↦ N(m a, S)`.
* `gaussianGain B P R`, `gaussianUpdateCov B P R`: the gain `K` and the covariance `P - K S Kᵀ`.

## Main results

* `posSemidef_gaussianUpdateCov`: `P - K S Kᵀ` is positive semidefinite.
* `posDef_innovationCov`: `S` is positive definite.
* `ProbabilityTheory.HasLaw.toLp_unique`: a real normal variable as a vector with one entry.
* `map_prod_multivariateGaussian`: the law of `c + Φ X + W`, for an independent `W ~ N(0, Q)`.
* `map_prod_multivariateGaussian_eq_compProd`: Bayes' rule, as the disintegration of the law of
  `(Y, X)`.
* `ProbabilityTheory.HasCondDistrib.prodMk_of_indepFun`: an independent variable enters a
  conditional law as a product.
* `ProbabilityTheory.HasCondDistrib.gaussian_predict`,
  `ProbabilityTheory.HasCondDistrib.gaussian_update`: the two facts conditionally on `H`.

## References

* [S. Särkkä, *Bayesian Filtering and Smoothing*][Sarkka2013], Lemmas A.1 and A.2 and the proof of
  Theorem 4.2

## Tags

normal law, conditional distribution, Bayes' rule, linear observation, MSC 60E05, MSC 62M10
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped NNReal RealInnerProductSpace MatrixOrder

variable {α ι κ : Type*} [MeasurableSpace α] [Fintype ι] [DecidableEq ι] [Fintype κ]
  [DecidableEq κ]

/-- The kernel whose value at `a` is the normal law with mean `m a` and covariance `S`. The matrix
`S` is a covariance only when it is positive semidefinite. -/
noncomputable def gaussianKernel (m : α → EuclideanSpace ℝ ι) (hm : Measurable m)
    (S : Matrix ι ι ℝ) : Kernel α (EuclideanSpace ℝ ι) where
  toFun a := multivariateGaussian (m a) S
  measurable' := measurable_multivariateGaussian.comp (hm.prodMk measurable_const)

@[simp]
theorem gaussianKernel_apply (m : α → EuclideanSpace ℝ ι) (hm : Measurable m) (S : Matrix ι ι ℝ)
    (a : α) : gaussianKernel m hm S a = multivariateGaussian (m a) S := rfl

instance (m : α → EuclideanSpace ℝ ι) (hm : Measurable m) (S : Matrix ι ι ℝ) :
    IsMarkovKernel (gaussianKernel m hm S) :=
  ⟨fun a ↦ by rw [gaussianKernel_apply]; infer_instance⟩

omit [Fintype κ] [DecidableEq κ] in
@[fun_prop]
theorem measurable_toEuclideanLin [Finite κ] (A : Matrix κ ι ℝ) : Measurable (toEuclideanLin A) :=
  have := Fintype.ofFinite κ
  (toEuclideanLin A).continuous_of_finiteDimensional.measurable

/-- A real matrix moves across the inner product as its transpose. -/
theorem inner_toEuclideanLin_left (A : Matrix κ ι ℝ) (x : EuclideanSpace ℝ ι)
    (y : EuclideanSpace ℝ κ) : ⟪toEuclideanLin A x, y⟫ = ⟪x, toEuclideanLin Aᵀ y⟫ := by
  rw [← conjTranspose_eq_transpose_of_trivial, toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.adjoint_inner_right]

/-- The gain of an observation `a + B X + V` of a vector `X` with covariance `P`, where
`V` has covariance `R`: `K = P Bᵀ (B P Bᵀ + R)⁻¹`. It has this meaning when `B P Bᵀ + R` is
invertible (`posDef_innovationCov`). -/
noncomputable def gaussianGain (B : Matrix κ ι ℝ) (P : Matrix ι ι ℝ) (R : Matrix κ κ ℝ) :
    Matrix ι κ ℝ :=
  P * Bᵀ * (B * P * Bᵀ + R)⁻¹

/-- The covariance left after the observation, `P - K S Kᵀ` with `S = B P Bᵀ + R`. -/
noncomputable def gaussianUpdateCov (B : Matrix κ ι ℝ) (P : Matrix ι ι ℝ) (R : Matrix κ κ ℝ) :
    Matrix ι ι ℝ :=
  P - gaussianGain B P R * (B * P * Bᵀ + R) * (gaussianGain B P R)ᵀ

section Matrix

variable {B : Matrix κ ι ℝ} {P : Matrix ι ι ℝ} {R : Matrix κ κ ℝ}

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem _root_.Matrix.PosSemidef.mul_mul_transpose_add (hP : P.PosSemidef) (hR : R.PosSemidef)
    (B : Matrix κ ι ℝ) : (B * P * Bᵀ + R).PosSemidef := by
  simpa using (hP.mul_mul_conjTranspose_same B).add hR

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem posDef_innovationCov (hP : P.PosSemidef) (hR : R.PosDef) (B : Matrix κ ι ℝ) :
    (B * P * Bᵀ + R).PosDef := by
  simpa using hR.posSemidef_add (hP.mul_mul_conjTranspose_same B)

omit [DecidableEq ι] in
private lemma gain_mul (hP : P.PosSemidef) (hR : R.PosDef) :
    gaussianGain B P R * (B * P * Bᵀ + R) = P * Bᵀ := by
  rw [gaussianGain, Matrix.mul_assoc, Matrix.nonsing_inv_mul _
    (posDef_innovationCov hP hR B).det_pos.ne'.isUnit, Matrix.mul_one]

/-- The update as a sum of two congruences, `(1 - K B) P (1 - K B)ᵀ + K R Kᵀ`. -/
private lemma gaussianUpdateCov_eq_add (hP : P.PosSemidef) (hR : R.PosDef) :
    gaussianUpdateCov B P R = (1 - gaussianGain B P R * B) * P * (1 - gaussianGain B P R * B)ᵀ
      + gaussianGain B P R * R * (gaussianGain B P R)ᵀ := by
  have hKS := gain_mul (B := B) hP hR
  have hPt : Pᵀ = P := by simpa using hP.isHermitian.eq
  have hSt : (B * P * Bᵀ + R)ᵀ = B * P * Bᵀ + R := by
    simpa using (posDef_innovationCov hP hR B).isHermitian.eq
  rw [gaussianUpdateCov]
  generalize gaussianGain B P R = K at *
  obtain ⟨S, hS⟩ : ∃ S, S = B * P * Bᵀ + R := ⟨_, rfl⟩
  rw [← hS] at hKS hSt ⊢
  have h1 : K * (B * P) = K * (S * Kᵀ) := by
    rw [show B * P = (P * Bᵀ)ᵀ by rw [transpose_mul, transpose_transpose, hPt], ← hKS,
      transpose_mul, hSt]
  have h2 : K * (S * Kᵀ) = K * (B * (P * (Bᵀ * Kᵀ))) + K * (R * Kᵀ) := by
    simp only [hS, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  have h3 : P * (Bᵀ * Kᵀ) = K * (S * Kᵀ) := by
    rw [← Matrix.mul_assoc, ← hKS, Matrix.mul_assoc]
  simp only [transpose_sub, transpose_one, transpose_mul, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  rw [h1, eq_sub_of_add_eq' h2.symm, h3]
  abel

omit [DecidableEq ι] in
/-- For `P` positive semidefinite and `R` positive definite, the covariance after the observation is
positive semidefinite: it is `(1 - K B) P (1 - K B)ᵀ + K R Kᵀ`. -/
theorem posSemidef_gaussianUpdateCov (hP : P.PosSemidef) (hR : R.PosDef) (B : Matrix κ ι ℝ) :
    (gaussianUpdateCov B P R).PosSemidef := by
  classical
  rw [gaussianUpdateCov_eq_add hP hR]
  refine hP.mul_mul_transpose_add ?_ _
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact hR.posSemidef.mul_mul_conjTranspose_same _

end Matrix

/-! ### The two laws -/

/-- Mathlib's `charFun_multivariateGaussian`, with inner products only. -/
theorem integral_exp_inner_multivariateGaussian (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (t : EuclideanSpace ℝ ι) :
    ∫ x, Complex.exp (⟪x, t⟫ * Complex.I) ∂multivariateGaussian m S
      = Complex.exp (⟪m, t⟫ * Complex.I - (⟪t, toEuclideanLin S t⟫ : ℝ) / 2) := by
  rw [← charFun_apply, charFun_multivariateGaussian hS, real_inner_comm]
  congr 3
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

/-- A real normal variable is a multivariate normal vector on a one-point index type. -/
theorem _root_.ProbabilityTheory.HasLaw.toLp_unique {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [Unique ι] {X : Ω → ℝ} {m : ℝ} {q : ℝ≥0} (h : HasLaw X (gaussianReal m q) μ) :
    HasLaw (fun ω ↦ (toLp 2 fun _ ↦ X ω : EuclideanSpace ℝ ι))
      (multivariateGaussian (toLp 2 fun _ ↦ m) ((q : ℝ) • 1)) μ := by
  have hX := h.aemeasurable
  have hg : Measurable fun z : ℝ ↦ (toLp 2 fun _ ↦ z : EuclideanSpace ℝ ι) := by fun_prop
  refine ⟨by fun_prop, ?_⟩
  have h1 : μ.map (fun ω ↦ (toLp 2 fun _ ↦ X ω : EuclideanSpace ℝ ι))
      = (gaussianReal m q).map fun z ↦ (toLp 2 fun _ ↦ z : EuclideanSpace ℝ ι) := by
    rw [← h.map_eq, AEMeasurable.map_map_of_aemeasurable (by fun_prop) hX]
    rfl
  rw [h1]
  refine Measure.ext_of_charFun (funext fun (t : EuclideanSpace ℝ ι) ↦ ?_)
  rw [charFun_apply, integral_map hg.aemeasurable (by fun_prop),
    charFun_multivariateGaussian (PosSemidef.one.smul q.coe_nonneg)]
  have h2 := charFun_gaussianReal (μ := m) (v := q) (t default)
  rw [charFun_apply] at h2
  simp only [RCLike.inner_apply, conj_trivial, PiLp.inner_apply, Finset.univ_unique,
    Finset.sum_singleton, dotProduct, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul]
    at h2 ⊢
  rw [h2]
  congr 1
  push_cast
  ring

/-- **An affine map with independent normal noise**: if `X ~ N(m, P)` and `W ~ N(0, Q)` are
independent, `c + Φ X + W ~ N(c + Φ m, Φ P Φᵀ + Q)`, for positive semidefinite `P` and `Q`. -/
theorem map_prod_multivariateGaussian (m : EuclideanSpace ℝ ι) (c : EuclideanSpace ℝ κ)
    (Φ : Matrix κ ι ℝ) {P : Matrix ι ι ℝ} {Q : Matrix κ κ ℝ} (hP : P.PosSemidef)
    (hQ : Q.PosSemidef) :
    ((multivariateGaussian m P).prod (multivariateGaussian 0 Q)).map
        (fun p ↦ c + toEuclideanLin Φ p.1 + p.2)
      = multivariateGaussian (c + toEuclideanLin Φ m) (Φ * P * Φᵀ + Q) := by
  have hg : Measurable fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦
      c + toEuclideanLin Φ p.1 + p.2 := by fun_prop
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  rw [charFun_apply, charFun_apply, integral_map hg.aemeasurable (by fun_prop),
    integral_exp_inner_multivariateGaussian _ (hP.mul_mul_transpose_add hQ Φ)]
  have h (p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) :
      Complex.exp (⟪c + toEuclideanLin Φ p.1 + p.2, t⟫ * Complex.I)
        = Complex.exp (⟪c, t⟫ * Complex.I)
          * (Complex.exp (⟪p.1, toEuclideanLin Φᵀ t⟫ * Complex.I)
            * Complex.exp (⟪p.2, t⟫ * Complex.I)) := by
    rw [← Complex.exp_add, ← Complex.exp_add, inner_add_left, inner_add_left,
      inner_toEuclideanLin_left]
    congr 1
    push_cast
    ring
  simp_rw [h]
  rw [integral_const_mul, integral_prod_mul (fun x ↦ Complex.exp (⟪x, _⟫ * Complex.I))
    (fun x ↦ Complex.exp (⟪x, t⟫ * Complex.I)), integral_exp_inner_multivariateGaussian _ hP,
    integral_exp_inner_multivariateGaussian _ hQ,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  simp only [inner_add_left, inner_zero_left, map_add, LinearMap.add_apply, inner_add_right,
    toLpLin_mul_same, LinearMap.comp_apply, inner_toEuclideanLin_left, transpose_transpose]
  push_cast
  ring

/-- **Bayes' rule for normal laws**: let `X ~ N(m, P)` and `V ~ N(0, R)` be independent, `P`
positive semidefinite and `R` positive definite, and `Y = a + B X + V`. Then `Y ~ N(a + B m, S)`
with `S = B P Bᵀ + R`, and given `Y = y` the law of `X` is `N(m + K (y - (a + B m)), P - K S Kᵀ)`
with the gain `K = P Bᵀ S⁻¹`. The statement is the disintegration of the joint law of `(Y, X)`. -/
theorem map_prod_multivariateGaussian_eq_compProd (m : EuclideanSpace ℝ ι)
    (a : EuclideanSpace ℝ κ) (B : Matrix κ ι ℝ) {P : Matrix ι ι ℝ} {R : Matrix κ κ ℝ}
    (hP : P.PosSemidef) (hR : R.PosDef) :
    ((multivariateGaussian m P).prod (multivariateGaussian 0 R)).map
        (fun p ↦ (a + toEuclideanLin B p.1 + p.2, p.1))
      = multivariateGaussian (a + toEuclideanLin B m) (B * P * Bᵀ + R) ⊗ₘ
        gaussianKernel (fun y ↦ m + toEuclideanLin (gaussianGain B P R)
          (y - (a + toEuclideanLin B m))) (by fun_prop) (gaussianUpdateCov B P R) := by
  have hg : Measurable fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦
      (a + toEuclideanLin B p.1 + p.2, p.1) := by fun_prop
  set K := gaussianGain B P R with hK
  set S := B * P * Bᵀ + R with hS
  have hKS : K * S = P * Bᵀ := gain_mul hP hR
  have hPt : Pᵀ = P := by simpa using hP.isHermitian.eq
  have hSt : Sᵀ = S := (conjTranspose_eq_transpose_of_trivial S).symm.trans
    (posDef_innovationCov hP hR B).isHermitian.eq
  refine Measure.ext_of_charFunDual (funext fun L ↦ ?_)
  obtain ⟨s, t, hL⟩ : ∃ s t, ∀ p : EuclideanSpace ℝ κ × EuclideanSpace ℝ ι,
      L p = ⟪p.1, s⟫ + ⟪p.2, t⟫ := by
    refine ⟨(InnerProductSpace.toDual ℝ _).symm (L.comp (.inl ℝ _ _)),
      (InnerProductSpace.toDual ℝ _).symm (L.comp (.inr ℝ _ _)), fun p ↦ ?_⟩
    rw [real_inner_comm, real_inner_comm (_ : EuclideanSpace ℝ ι),
      InnerProductSpace.toDual_symm_apply, InnerProductSpace.toDual_symm_apply]
    simp [← map_add]
  simp only [charFunDual_apply, hL]
  rw [integral_map hg.aemeasurable (by fun_prop), Measure.integral_compProd
    (Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun p ↦
      (Complex.norm_exp_ofReal_mul_I _).le))]
  have h (p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) :
      Complex.exp (((⟪a + toEuclideanLin B p.1 + p.2, s⟫ + ⟪p.1, t⟫ : ℝ) : ℂ) * Complex.I)
        = Complex.exp (⟪a, s⟫ * Complex.I)
          * (Complex.exp (⟪p.1, toEuclideanLin Bᵀ s + t⟫ * Complex.I)
            * Complex.exp (⟪p.2, s⟫ * Complex.I)) := by
    rw [← Complex.exp_add, ← Complex.exp_add, inner_add_left, inner_add_left,
      inner_toEuclideanLin_left, inner_add_right]
    congr 1
    push_cast
    ring
  have h' (y : EuclideanSpace ℝ κ) : ∫ x, Complex.exp (((⟪y, s⟫ + ⟪x, t⟫ : ℝ) : ℂ) * Complex.I)
        ∂gaussianKernel (fun y ↦ m + toEuclideanLin K (y - (a + toEuclideanLin B m)))
          (by fun_prop) (gaussianUpdateCov B P R) y
      = Complex.exp (⟪m - toEuclideanLin K (a + toEuclideanLin B m), t⟫ * Complex.I
          - (⟪t, toEuclideanLin (gaussianUpdateCov B P R) t⟫ : ℝ) / 2)
        * Complex.exp (⟪y, s + toEuclideanLin Kᵀ t⟫ * Complex.I) := by
    have h1 (x : EuclideanSpace ℝ ι) : Complex.exp (((⟪y, s⟫ + ⟪x, t⟫ : ℝ) : ℂ) * Complex.I)
        = Complex.exp (⟪y, s⟫ * Complex.I) * Complex.exp (⟪x, t⟫ * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    simp_rw [h1]
    rw [integral_const_mul, gaussianKernel_apply,
      integral_exp_inner_multivariateGaussian _ (posSemidef_gaussianUpdateCov hP hR B),
      ← Complex.exp_add,
      ← Complex.exp_add]
    congr 1
    simp only [map_sub, inner_add_left, inner_sub_left, inner_add_right,
      inner_toEuclideanLin_left]
    push_cast
    ring
  refine (integral_congr_ae (ae_of_all _ h)).trans
    (Eq.trans ?_ (integral_congr_ae (ae_of_all _ h')).symm)
  rw [integral_const_mul, integral_prod_mul (fun x ↦ Complex.exp (⟪x, _⟫ * Complex.I))
    (fun x ↦ Complex.exp (⟪x, s⟫ * Complex.I)), integral_exp_inner_multivariateGaussian _ hP,
    integral_exp_inner_multivariateGaussian _ hR.posSemidef, integral_const_mul,
    integral_exp_inner_multivariateGaussian _ (posDef_innovationCov hP hR B).posSemidef,
    ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← hS]
  congr 1
  have e1 : ⟪s, toEuclideanLin S (toEuclideanLin Kᵀ t)⟫
      = ⟪t, toEuclideanLin P (toEuclideanLin Bᵀ s)⟫ := by
    rw [real_inner_comm, inner_toEuclideanLin_left, inner_toEuclideanLin_left, transpose_transpose,
      hSt, ← LinearMap.comp_apply, ← toLpLin_mul_same, hKS, toLpLin_mul_same, LinearMap.comp_apply]
  have e2 : ⟪t, toEuclideanLin K (toEuclideanLin S s)⟫
      = ⟪t, toEuclideanLin P (toEuclideanLin Bᵀ s)⟫ := by
    rw [← LinearMap.comp_apply, ← toLpLin_mul_same, hKS, toLpLin_mul_same, LinearMap.comp_apply]
  have e3 : ⟪s, toEuclideanLin B (toEuclideanLin P t)⟫
      = ⟪t, toEuclideanLin P (toEuclideanLin Bᵀ s)⟫ := by
    rw [real_inner_comm, inner_toEuclideanLin_left, inner_toEuclideanLin_left, hPt]
  have e4 : ⟪s, toEuclideanLin S s⟫
      = ⟪s, toEuclideanLin B (toEuclideanLin P (toEuclideanLin Bᵀ s))⟫
        + ⟪s, toEuclideanLin R s⟫ := by
    simp only [hS, map_add, LinearMap.add_apply, inner_add_right, toLpLin_mul_same,
      LinearMap.comp_apply]
  have e5 : ⟪t, toEuclideanLin (gaussianUpdateCov B P R) t⟫ = ⟪t, toEuclideanLin P t⟫
      - ⟪t, toEuclideanLin K (toEuclideanLin S (toEuclideanLin Kᵀ t))⟫ := by
    simp only [gaussianUpdateCov, ← hK, ← hS, map_sub, LinearMap.sub_apply, inner_sub_right,
      toLpLin_mul_same, LinearMap.comp_apply]
  simp only [inner_add_left, inner_sub_left, inner_zero_left, map_add, inner_add_right,
    inner_toEuclideanLin_left, transpose_transpose, e1, e2, e3, e4, e5]
  push_cast
  ring

/-! ### The laws conditional on a third variable -/

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {H : Ω → α}
  {X : Ω → EuclideanSpace ℝ ι} {W : Ω → EuclideanSpace ℝ κ} {m : α → EuclideanSpace ℝ ι}
  {hm : Measurable m} {P : Matrix ι ι ℝ}

/-- If the law of `X` given `H` is `η` and `W ~ ρ` is independent of `(H, X)`, the law of `(X, W)`
given `H` is the product `η × ρ`. -/
theorem _root_.ProbabilityTheory.HasCondDistrib.prodMk_of_indepFun {β γ : Type*}
    [MeasurableSpace β] [MeasurableSpace γ] {X : Ω → β} {W : Ω → γ} {η : Kernel α β}
    {ρ : Measure γ} [IsMarkovKernel η] [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ]
    (h : HasCondDistrib X H η μ) (hW : HasLaw W ρ μ)
    (hi : IndepFun (fun ω ↦ (H ω, X ω)) W μ) :
    HasCondDistrib (fun ω ↦ (X ω, W ω)) H (η ×ₖ Kernel.const _ ρ) μ := by
  have hX := h.aemeasurable_snd
  have hH := h.aemeasurable_fst
  have hWm := hW.aemeasurable
  have hη : η ×ₖ Kernel.const _ ρ = η ⊗ₖ Kernel.const _ ρ := by
    ext1 a
    rw [Kernel.prod_apply, Kernel.const_apply, Kernel.compProd_apply_eq_compProd_sectR,
      ← Measure.compProd_const]
    rfl
  refine ⟨by fun_prop, ?_⟩
  rw [hη, ← Measure.compProd_assoc', Measure.compProd_const, ← h.map_eq, ← hW.map_eq,
    ← hi.map_prod_eq_prod_map_map (by fun_prop) hWm,
    AEMeasurable.map_map_of_aemeasurable (by fun_prop) (by fun_prop)]
  rfl

/-- **The prediction step**: if the law of `X` given `H` is `N(m(H), P)`, and `W ~ N(0, Q)` is
independent of `(H, X)`, with `P` and `Q` positive semidefinite, the law of `c + Φ X + W` given `H`
is `N(c + Φ m(H), Φ P Φᵀ + Q)`. -/
theorem _root_.ProbabilityTheory.HasCondDistrib.gaussian_predict [IsProbabilityMeasure μ]
    (h : HasCondDistrib X H (gaussianKernel m hm P) μ) (hP : P.PosSemidef) {Q : Matrix κ κ ℝ}
    (hQ : Q.PosSemidef) (hW : HasLaw W (multivariateGaussian 0 Q) μ)
    (hi : IndepFun (fun ω ↦ (H ω, X ω)) W μ) (c : EuclideanSpace ℝ κ) (Φ : Matrix κ ι ℝ) :
    HasCondDistrib (fun ω ↦ c + toEuclideanLin Φ (X ω) + W ω) H
      (gaussianKernel (fun a ↦ c + toEuclideanLin Φ (m a)) (by fun_prop) (Φ * P * Φᵀ + Q)) μ := by
  have hg : Measurable fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦
      c + toEuclideanLin Φ p.1 + p.2 := by fun_prop
  refine Eq.subst (motive := fun η ↦ HasCondDistrib _ H η μ) (Kernel.ext fun a ↦ ?_)
    ((h.prodMk_of_indepFun hW hi).comp_left hg)
  rw [Kernel.map_apply _ hg, Kernel.prod_apply, Kernel.const_apply, gaussianKernel_apply,
    gaussianKernel_apply,
    map_prod_multivariateGaussian _ _ _ hP hQ]

/-- **The update step**: if the law of `X` given `H` is `N(m(H), P)` with `P` positive semidefinite,
and `V ~ N(0, R)` is independent of `(H, X)` with `R` positive definite, then for the observation
`Y = a + B X + V`, the law of `(Y, X)` given `H` is `N(a + B m(H), S)` for `Y`, followed by
`N(m(H) + K (Y - (a + B m(H))), P - K S Kᵀ)` for `X`, where `S = B P Bᵀ + R` and `K = P Bᵀ S⁻¹`. -/
theorem _root_.ProbabilityTheory.HasCondDistrib.gaussian_update [IsProbabilityMeasure μ]
    (h : HasCondDistrib X H (gaussianKernel m hm P) μ) (hP : P.PosSemidef) {R : Matrix κ κ ℝ}
    (hR : R.PosDef) (hV : HasLaw W (multivariateGaussian 0 R) μ)
    (hi : IndepFun (fun ω ↦ (H ω, X ω)) W μ) (a : EuclideanSpace ℝ κ) (B : Matrix κ ι ℝ) :
    HasCondDistrib (fun ω ↦ (a + toEuclideanLin B (X ω) + W ω, X ω)) H
      (gaussianKernel (fun h ↦ a + toEuclideanLin B (m h)) (by fun_prop) (B * P * Bᵀ + R) ⊗ₖ
        gaussianKernel (fun p ↦ m p.1 + toEuclideanLin (gaussianGain B P R)
          (p.2 - (a + toEuclideanLin B (m p.1)))) (by fun_prop) (gaussianUpdateCov B P R)) μ := by
  have hg : Measurable fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦
      (a + toEuclideanLin B p.1 + p.2, p.1) := by fun_prop
  refine Eq.subst (motive := fun η ↦ HasCondDistrib _ H η μ) (Kernel.ext fun b ↦ ?_)
    ((h.prodMk_of_indepFun hV hi).comp_left hg)
  rw [Kernel.map_apply _ hg, Kernel.prod_apply, Kernel.const_apply, gaussianKernel_apply,
    map_prod_multivariateGaussian_eq_compProd _ _ _ hP hR, Kernel.compProd_apply_eq_compProd_sectR,
    gaussianKernel_apply]
  rfl

end MathFinLib
