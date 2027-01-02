/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Probability.Analysis.LpMulIsometry
public import MathFinLib.Probability.Brownian.SDE.OUHermite
public import MathFinLib.Probability.Laws.PolynomialCompleteness
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Moments.Covariance

/-!
# The Hermite polynomials are a Hilbert basis of `L²` of a normal law

For `s > 0` the normalised Hermite polynomials `φ_n(x) = He_n(x/s)/√n!` are an orthonormal family
in `L²(N(0, s²))`, and a Hilbert basis: every `f ∈ L²(N(0, s²))` is the `L²` sum of
`c_n(f) φ_n`, with `c_n(f) = ∫ φ_n f dN(0, s²)`.

Orthogonality is Gaussian integration by parts, which lowers the two degrees together.
Completeness is `ae_eq_zero_of_forall_integral_pow_mul_eq_zero`, since the recurrence of the
Hermite polynomials makes a function orthogonal to every `φ_n` orthogonal to every power of `x`.

## Main definitions

* `hermiteMode s n`: the polynomial `φ_n = He_n(x/s)/√n!`.
* `hermiteLp s n`: its class in `L²(N(0, s²))`.
* `hermiteCoeff s f n`: the coefficient `∫ φ_n f dN(0, s²)`.
* `hermiteBasis`: the Hilbert basis `(φ_n)` of `L²(N(0, s²))`, for `s ≠ 0`.

## Main results

* `integral_hermiteReal_mul_hermiteReal`: `∫ He_m He_n dN(0, 1)` is `n!` if `m = n` and `0`
  otherwise.
* `integral_hermiteMode_mul_hermiteMode`, `orthonormal_hermiteLp`: the `φ_n` are orthonormal.
* `inner_hermiteLp`: the inner product of `φ_n` and `f` in `L²(N(0, s²))` is `hermiteCoeff s f n`.
* `coe_hermiteBasis`, `hermiteBasis_ae_eq`: the vectors of `hermiteBasis` are the `hermiteLp s n`,
  that is `x ↦ He_n(x/s)/√n!` almost everywhere.
* `hasSum_covariance`: `Cov(f, g) = ∑_{n ≥ 1} c_n(f) c_n(g)` under `N(0, s²)`.

## References

* [G. A. Pavliotis, *Stochastic Processes and Applications*][Pavliotis2014], §4.4
* [S. Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], ch. 14 (definition 14.11
  and eq. (14.18), the weighted inner product)

## Tags

Hermite polynomials, orthogonal polynomials, Hilbert basis, Gaussian measure, MSC 60G15,
MSC 60J60
-/

@[expose] public section

namespace MathFinLib.OUSpectral

open MeasureTheory ProbabilityTheory Polynomial
open scoped NNReal ENNReal Nat InnerProductSpace

/-! ### Orthogonality -/

/-- **The Hermite polynomials are orthogonal under `N(0, 1)`**: `∫ He_m He_n dN(0, 1)` is `n!` if
`m = n` and `0` otherwise. -/
theorem integral_hermiteReal_mul_hermiteReal (m n : ℕ) :
    ∫ x, (hermiteReal m).eval x * (hermiteReal n).eval x ∂gaussianReal 0 1
      = if m = n then (n ! : ℝ) else 0 := by
  have hstep (m n : ℕ) :
      ∫ x, (hermiteReal (m + 1)).eval x * (hermiteReal n).eval x ∂gaussianReal 0 1
        = ∫ x, (hermiteReal m).eval x * (hermiteReal n).derivative.eval x
            ∂gaussianReal 0 1 := by
    have hs := integral_mul_eval_gaussianReal (hermiteReal m * hermiteReal n) 1
    have hi (p q : Polynomial ℝ) :
        Integrable (fun x ↦ p.eval x * q.eval x) (gaussianReal 0 1) :=
      (integrable_eval_gaussianReal (p * q) 0 1).congr (ae_of_all _ fun x ↦ by simp)
    simp only [derivative_mul, eval_add, eval_mul, NNReal.coe_one, one_mul] at hs
    rw [integral_add (hi _ _) (hi _ _)] at hs
    simp only [hermiteReal_succ, eval_sub, eval_mul, eval_X, sub_mul, mul_assoc]
    rw [integral_sub (by simpa using hi X (hermiteReal m * hermiteReal n)) (hi _ _), hs]
    ring
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => simp [hermiteReal_zero]
    | succ n =>
      simp_rw [mul_comm ((hermiteReal 0).eval _)]
      rw [hstep]
      simp [hermiteReal_zero]
  | succ m ih =>
    rw [hstep]
    cases n with
    | zero => simp [hermiteReal_zero]
    | succ n =>
      simp only [derivative_hermiteReal_succ, eval_smul, smul_eq_mul, mul_left_comm,
        integral_const_mul, ih, Nat.add_right_cancel_iff]
      split_ifs <;> simp [Nat.factorial_succ]

/-- The normalised Hermite polynomial `φ_n(x) = He_n(x/s)/√n!`. At `s = 0` it is the constant
`He_n(0)/√n!`, since `x/0 = 0` in Lean; the orthonormality and the basis below assume `s ≠ 0`. -/
noncomputable def hermiteMode (s : ℝ≥0) (n : ℕ) : Polynomial ℝ :=
  (√(n ! : ℝ))⁻¹ • scaledHermite s n

/-- The normalised Hermite polynomials are orthonormal under `N(0, s²)`, for `s ≠ 0`. -/
theorem integral_hermiteMode_mul_hermiteMode {s : ℝ≥0} (hs : s ≠ 0) (m n : ℕ) :
    ∫ x, (hermiteMode s m).eval x * (hermiteMode s n).eval x ∂gaussianReal 0 (s ^ 2)
      = if m = n then 1 else 0 := by
  have hs' : (s : ℝ) ≠ 0 := by exact_mod_cast hs
  have hm : gaussianReal 0 (s ^ 2) = (gaussianReal 0 1).map ((s : ℝ) * ·) := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext; simp
  rw [hm, (measurableEmbedding_mulLeft₀ hs').integral_map]
  simp only [hermiteMode, eval_smul, smul_eq_mul, scaledHermite_eval, mul_div_cancel_left₀ _ hs',
    mul_mul_mul_comm _ _ (√(n ! : ℝ))⁻¹, integral_const_mul,
    integral_hermiteReal_mul_hermiteReal]
  split_ifs with h
  · subst h
    rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
    exact inv_mul_cancel₀ (by positivity)
  · simp

/-- The class of `φ_n` in `L²(N(0, s²))`. -/
noncomputable def hermiteLp (s : ℝ≥0) (n : ℕ) : Lp ℝ 2 (gaussianReal 0 (s ^ 2)) :=
  (memLp_eval_gaussianReal (hermiteMode s n) 0 (s ^ 2)).toLp

/-- The Hermite coefficient `c_n(f) = ∫ φ_n f dN(0, s²)`. For `f` in `L²(N(0, s²))` it is the
inner product of `φ_n` and `f` (`inner_hermiteLp`); when `φ_n f` is not integrable it is the
default value `0` of the integral. -/
noncomputable def hermiteCoeff (s : ℝ≥0) (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  ∫ x, (hermiteMode s n).eval x * f x ∂gaussianReal 0 (s ^ 2)

/-- `⟪φ_n, f⟫` in `L²(N(0, s²))` is `hermiteCoeff s f n`. -/
theorem inner_hermiteLp (s : ℝ≥0) {f : ℝ → ℝ} (hf : MemLp f 2 (gaussianReal 0 (s ^ 2))) (n : ℕ) :
    ⟪hermiteLp s n, hf.toLp f⟫_ℝ = hermiteCoeff s f n := by
  rw [inner_eq_integral_mul, hermiteCoeff]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp,
    (memLp_eval_gaussianReal (hermiteMode s n) 0 (s ^ 2)).coeFn_toLp] with x hx hx'
  rw [hx, hermiteLp, hx']

/-- The classes of the `φ_n` are orthonormal in `L²(N(0, s²))`, for `s ≠ 0`. -/
theorem orthonormal_hermiteLp {s : ℝ≥0} (hs : s ≠ 0) : Orthonormal ℝ (hermiteLp s) :=
  orthonormal_iff_ite.2 fun m n ↦
    (inner_hermiteLp s _ m).trans (integral_hermiteMode_mul_hermiteMode hs m n)

/-- For `s ≠ 0`, a function in `L²(N(0, s²))` orthogonal to every mode is orthogonal to every power
times a mode: the recurrence `y He_n(y) = He_{n+1}(y) + He_n'(y)` trades a power of `x`
for a change of mode. -/
private theorem integral_pow_mul_scaledHermite_mul_eq_zero {s : ℝ≥0} (hs : s ≠ 0) {f : ℝ → ℝ}
    (hf : MemLp f 2 (gaussianReal 0 (s ^ 2))) (h : ∀ n, hermiteCoeff s f n = 0) (k n : ℕ) :
    ∫ x, x ^ k * ((scaledHermite s n).eval x * f x) ∂gaussianReal 0 (s ^ 2) = 0 := by
  have hs' : (s : ℝ) ≠ 0 := by exact_mod_cast hs
  have hi (k n : ℕ) : Integrable (fun x ↦ x ^ k * ((scaledHermite s n).eval x * f x))
      (gaussianReal 0 (s ^ 2)) :=
    ((memLp_eval_gaussianReal (X ^ k * scaledHermite s n) 0 _).integrable_mul hf).congr
      (ae_of_all _ fun x ↦ by simp [eval_pow, mul_assoc])
  induction k generalizing n with
  | zero =>
    have := h n
    simp only [hermiteCoeff, hermiteMode, eval_smul, smul_eq_mul, mul_assoc,
      integral_const_mul] at this
    simpa using (mul_eq_zero.1 this).resolve_left (by positivity)
  | succ k ih =>
    cases n with
    | zero =>
      have (x : ℝ) : x ^ (k + 1) * ((scaledHermite s 0).eval x * f x)
          = s * (x ^ k * ((scaledHermite s 1).eval x * f x)) := by
        simp only [scaledHermite_eval, hermiteReal_succ 0, hermiteReal_zero, derivative_one,
          eval_sub, eval_mul, eval_X, eval_one, eval_zero]
        field_simp
        ring
      simp_rw [this, integral_const_mul, ih, mul_zero]
    | succ n =>
      have (x : ℝ) : x ^ (k + 1) * ((scaledHermite s (n + 1)).eval x * f x)
          = s * (x ^ k * ((scaledHermite s (n + 2)).eval x * f x))
            + s * (n + 1) * (x ^ k * ((scaledHermite s n).eval x * f x)) := by
        simp only [scaledHermite_eval, hermiteReal_succ (n + 1), derivative_hermiteReal_succ,
          eval_sub, eval_mul, eval_X, eval_smul, smul_eq_mul]
        field_simp
        ring
      simp_rw [this]
      rw [integral_add ((hi _ _).const_mul _) ((hi _ _).const_mul _), integral_const_mul,
        integral_const_mul, ih, ih, mul_zero, mul_zero, add_zero]

/-- **The Hermite polynomials are a Hilbert basis of `L²(N(0, s²))`**, for `s ≠ 0`: the vectors are
the `φ_n` (`coe_hermiteBasis`). -/
noncomputable def hermiteBasis {s : ℝ≥0} (hs : s ≠ 0) :
    HilbertBasis ℕ ℝ (Lp ℝ 2 (gaussianReal 0 (s ^ 2))) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_hermiteLp hs) <| by
    refine (Submodule.eq_bot_iff _).2 fun g hg ↦ ?_
    have hg' (n : ℕ) : hermiteCoeff s g n = 0 := by
      rw [← inner_hermiteLp s (Lp.memLp g), Lp.toLp_coeFn]
      exact (Submodule.mem_orthogonal _ _).1 hg _ (Submodule.subset_span ⟨n, rfl⟩)
    refine Lp.eq_zero_iff_ae_eq_zero.2
      (ae_eq_zero_of_forall_integral_pow_mul_eq_zero integrable_exp_mul_gaussianReal
        (Lp.memLp g) fun n ↦ ?_)
    simpa [scaledHermite_eval, hermiteReal_zero] using
      integral_pow_mul_scaledHermite_mul_eq_zero hs (Lp.memLp g) hg' n 0

/-- The vectors of `hermiteBasis` are the classes of the `φ_n`. -/
theorem coe_hermiteBasis {s : ℝ≥0} (hs : s ≠ 0) : ⇑(hermiteBasis hs) = hermiteLp s :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _

/-- The `n`-th vector of `hermiteBasis` is `x ↦ He_n(x/s)/√n!` almost everywhere. -/
theorem hermiteBasis_ae_eq {s : ℝ≥0} (hs : s ≠ 0) (n : ℕ) :
    hermiteBasis hs n =ᵐ[gaussianReal 0 (s ^ 2)]
      fun x ↦ (√(n ! : ℝ))⁻¹ * (scaledHermite s n).eval x := by
  rw [coe_hermiteBasis]
  filter_upwards [(memLp_eval_gaussianReal (hermiteMode s n) 0 (s ^ 2)).coeFn_toLp] with x hx
  rw [hermiteLp, hx, hermiteMode, eval_smul, smul_eq_mul]

/-- The covariance of `f` and `g` under `N(0, s²)` is `∑_{n ≥ 1} c_n(f) c_n(g)`, for `s ≠ 0` and
`f`, `g` in `L²(N(0, s²))`: Parseval's identity without the constant mode. -/
theorem hasSum_covariance {s : ℝ≥0} (hs : s ≠ 0) {f g : ℝ → ℝ}
    (hf : MemLp f 2 (gaussianReal 0 (s ^ 2)))
    (hg : MemLp g 2 (gaussianReal 0 (s ^ 2))) :
    HasSum (fun n ↦ hermiteCoeff s f (n + 1) * hermiteCoeff s g (n + 1))
      cov[f, g; gaussianReal 0 (s ^ 2)] := by
  have h := (hermiteBasis hs).hasSum_inner_mul_inner (hf.toLp f) (hg.toLp g)
  simp only [coe_hermiteBasis, inner_hermiteLp, real_inner_comm (hermiteLp s _) (hf.toLp f)] at h
  have h0 (f : ℝ → ℝ) : hermiteCoeff s f 0 = ∫ x, f x ∂gaussianReal 0 (s ^ 2) := by
    simp [hermiteCoeff, hermiteMode, scaledHermite_eval, hermiteReal_zero]
  have hi : ⟪hf.toLp f, hg.toLp g⟫_ℝ = ∫ x, f x * g x ∂gaussianReal 0 (s ^ 2) := by
    rw [inner_eq_integral_mul]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hx'
    rw [hx, hx']
  rw [← hasSum_nat_add_iff' 1] at h
  rw [covariance_eq_sub hf hg]
  simpa [h0, hi] using h

end MathFinLib.OUSpectral
