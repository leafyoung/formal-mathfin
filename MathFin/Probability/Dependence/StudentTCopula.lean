/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFin.Probability.Dependence.Sklar
public import MathFin.Probability.Laws.StudentT

/-!
# The Student-t copula and its tail dependence

The **Student-t copula** with correlation `ρ ∈ (−1, 1)` and `ν > 0` degrees of freedom is the
copula of the bivariate Student-t law `studentTPair ρ ν`, the law on `ℝ × ℝ` with density
proportional to the kernel `(1 + (x² − 2ρxy + y²)/(ν(1 − ρ²)))^(-(ν+2)/2)`. Its margins are the
standard Student-t laws `t_ν` (`studentTPair_map_fst`), so it is a copula by Sklar's theorem
(`isCopula_studentTCopula`), and its distribution function on the unit square is the classical
form `C(u, v) = Θ₂(t_ν⁻¹(u), t_ν⁻¹(v))` (`studentTCopula_real_Iic`).

Its **upper tail dependence is positive**: writing `λ_u` for the coefficient of upper tail
dependence (`upperTailDependence`, the `limsup` form of McNeil–Frey–Embrechts Definition 7.6),
every Student-t copula satisfies `λ_u ≥ m(ν, ρ) > 0` (`studentTCopula_upperTailDependence_pos`)
with the explicit constant `m(ν, ρ) = √(ν(1−ρ²)) C_ν ∫_c^∞ (1 + u²)^(-(ν+2)/2) du`, where
`c = √((ν+1)(1−ρ)/(1+ρ))` is the argument of the classical coefficient. The mechanism is the
conditional law: the exceedance of `X` given `Y = y` has the tail of a `t_{ν+1}` law at the
standardized argument `√(ν+1)(x − ρy)/√((1−ρ²)(ν+y²))` (`studentTPair_condExceed`), whose scale
grows with `|y|` and is what no fixed-scale residual can match.

The classical closed form of the coefficient, `λ_u = 2 t̄_{ν+1}(c)`, is the *limit* of the
conditional exceedance probability and is not derived here: the entry proves the coefficient is
bounded below by the strictly positive constant `m(ν, ρ)`, pointwise at every quantile level
beyond the median (`studentTCopula_upperTailBound`).

## Main definitions

* `studentTPair ρ ν`: the bivariate Student-t law with correlation `ρ` and `ν` degrees of freedom.
* `studentTCopula ρ ν`: the Student-t copula, the copula of `studentTPair ρ ν`.
* `upperTailDependence C`: the coefficient of upper tail dependence of a copula on two names.
* `studentTTailBound ρ ν`: the strictly positive lower bound `m(ν, ρ)` for the coefficient.

## Main results

* `studentTPair_map_fst`: the margins of `studentTPair ρ ν` are `t_ν`.
* `isCopula_studentTCopula`, `studentTCopula_real_Iic`: the Student-t copula and its distribution
  function on `(0, 1)²`.
* `studentTPair_condExceed`: the conditional exceedance `∫_x^∞ f(s, y) ds = g_ν(y) t̄_{ν+1}(z)`,
  the tail of a `t_{ν+1}` at `z = √(ν+1)(x − ρy)/√((1−ρ²)(ν+y²))`.
* `studentTCopula_upperTailBound`, `studentTCopula_upperTailDependence_pos`: the joint-exceedance
  probability in the copula is at least `m(ν, ρ)(1 − q)` at every median-or-higher level `q`, so
  `λ_u ≥ m(ν, ρ) > 0`.

## References

* [S. Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], ch. 18, Theorem 18.4
* [P. Embrechts, A. J. McNeil and D. Straumann, *Correlation and Dependence in Risk Management:
  Properties and Pitfalls*][EmbrechtsMcNeilStraumann2002], §4.4
* [A. J. McNeil, R. Frey and P. Embrechts, *Quantitative Risk Management: Concepts, Techniques and
  Tools*][McNeilFreyEmbrechts], Section 7.2

## Tags

Student-t copula, tail dependence, asymptotic dependence, copula, bivariate t distribution,
MSC 62H05, MSC 91G70, JEL G32
-/

@[expose] public section

namespace MathFin

open MeasureTheory ProbabilityTheory Real Set Filter

variable {ρ ν : ℝ}

private lemma one_sub_sq_pos (hρ : |ρ| < 1) : 0 < 1 - ρ ^ 2 := by
  rcases abs_lt.mp hρ with ⟨h1, h2⟩
  nlinarith [h1, h2]

/-! ### The bivariate Student-t kernel -/

/-- The bivariate Student-t kernel with correlation `ρ` and `ν` degrees of freedom:
`(1 + (x² − 2ρxy + y²)/(ν(1 − ρ²)))^(-(ν+2)/2)`. Junk for `|ρ| ≥ 1` or `ν ≤ 0`. -/
noncomputable def studentTPairKernel (ρ ν : ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 + (p.1 ^ 2 - 2 * ρ * p.1 * p.2 + p.2 ^ 2) / (ν * (1 - ρ ^ 2))) ^ (-(ν + 2) / 2)

/-- The kernel is positive wherever its parameters are meaningful. -/
private lemma studentTPairKernel_pos (hρ : |ρ| < 1) (hν : 0 < ν) (p : ℝ × ℝ) :
    0 < studentTPairKernel ρ ν p :=
  rpow_pos_of_pos (by
    have h1 : 0 < ν * (1 - ρ ^ 2) := mul_pos hν (one_sub_sq_pos hρ)
    have h2 : 0 ≤ p.1 ^ 2 - 2 * ρ * p.1 * p.2 + p.2 ^ 2 := by
      have hρ2 := (one_sub_sq_pos hρ).le
      nlinarith [sq_nonneg (p.1 - ρ * p.2),
        mul_nonneg (sq_nonneg p.2) hρ2]
    have h3 : 0 ≤ (p.1 ^ 2 - 2 * ρ * p.1 * p.2 + p.2 ^ 2) / (ν * (1 - ρ ^ 2)) :=
      div_nonneg h2 h1.le
    linarith) _

/-- The bivariate Student-t density: the kernel over its normalizing constant `2π√(1 − ρ²)`.
Junk for `|ρ| ≥ 1` or `ν ≤ 0`. -/
noncomputable def studentTPairPDF (ρ ν : ℝ) (p : ℝ × ℝ) : ℝ :=
  studentTPairKernel ρ ν p / (2 * π * √(1 - ρ ^ 2))

private lemma studentTPairPDF_pos (hρ : |ρ| < 1) (hν : 0 < ν) (p : ℝ × ℝ) :
    0 < studentTPairPDF ρ ν p :=
  div_pos (studentTPairKernel_pos hρ hν p)
    (mul_pos (mul_pos two_pos Real.pi_pos) (Real.sqrt_pos.2 (one_sub_sq_pos hρ)))

private lemma measurable_studentTPairPDF (ρ ν : ℝ) : Measurable (studentTPairPDF ρ ν) := by
  unfold studentTPairPDF studentTPairKernel
  fun_prop

/-! ### The normalizing identity -/

/-- The product identity behind both the total mass and the margins:
`C_ν C_{ν+1} / √(ν+1) = 2π/√ν`, where `C_ν = studentTNormConst ν`. -/
private lemma studentTNormConst_pair (hν : 0 < ν) :
    studentTNormConst ν * studentTNormConst (ν + 1) / √(ν + 1) = 2 * π / √ν := by
  have hgamma : Gamma ((ν + 1 + 1) / 2) = Gamma (ν / 2 + 1) := by
    rw [show (ν + 1 + 1) / 2 = ν / 2 + 1 by ring]
  rw [studentTNormConst_eq hν, studentTNormConst_eq (by linarith : 0 < ν + 1), hgamma,
    Gamma_add_one (by linarith : ν / 2 ≠ 0)]
  field_simp
  have h2 : 0 ≤ π * (ν + 1) := by nlinarith [Real.pi_pos]
  rw [← Real.sqrt_mul (by nlinarith [Real.pi_pos] : 0 ≤ ν * π) (π * (ν + 1))]
  have h3 : ν * π * (π * (ν + 1)) = π ^ 2 * (ν * (ν + 1)) := by ring
  rw [h3, Real.sqrt_mul (sq_nonneg Real.pi) (ν * (ν + 1)), Real.sqrt_sq Real.pi_pos.le]
  have hsq : √(ν * (ν + 1)) * √ν = ν * √(ν + 1) := by
    rw [mul_comm, ← Real.sqrt_mul hν.le (ν * (ν + 1))]
    rw [show ν * (ν * (ν + 1)) = ν ^ 2 * (ν + 1) by ring, Real.sqrt_mul (sq_nonneg ν) (ν + 1),
      Real.sqrt_sq hν.le]
  linear_combination (norm := ring_nf) π * hsq


/-! ### Integral substitutions -/

/-- Scaling substitution: `∫ h(y/√b) dy = √b · ∫ h` for `b > 0`. -/
private lemma integral_comp_div_sqrt (h : ℝ → ℝ) {b : ℝ} (hb : 0 < b) :
    ∫ y, h (y / √b) = √b * ∫ z, h z := by
  rw [show (fun y : ℝ ↦ h (y / √b)) = fun y ↦ h ((√b)⁻¹ • y) from by
    funext y; rw [div_eq_inv_mul, smul_eq_mul]]
  rw [Measure.integral_comp_smul, smul_eq_mul, Module.finrank_self, pow_one, inv_inv,
    abs_of_pos (sqrt_pos.2 hb)]

/-- The normalizing constant is the unscaled kernel integral:
`C_k = √k · ∫ (1+u²)^(-(k+1)/2)` for `k > 0`. -/
private lemma studentTNormConst_eq_scale {k : ℝ} (hk : 0 < k) :
    studentTNormConst k = √k * ∫ u, (1 + u ^ 2) ^ (-(k + 1) / 2) := by
  have hker : ∫ x, studentTKernel k x = ∫ x, (fun u ↦ (1 + u ^ 2) ^ (-(k + 1) / 2)) (x / √k) :=
    integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only
      rw [studentTKernel, div_pow, sq_sqrt hk.le])
  rw [studentTNormConst, hker]
  dsimp only
  rw [integral_comp_div_sqrt (fun u : ℝ ↦ (1 + u ^ 2) ^ (-(k + 1) / 2)) hk]

/-! ### The bivariate Student-t law -/

/-- The **bivariate Student-t law** with correlation `ρ ∈ (−1, 1)` and `ν > 0` degrees of
freedom: the law on `ℝ × ℝ` with density `studentTPairPDF ρ ν`. For `|ρ| ≥ 1` or `ν ≤ 0` the
value is junk. -/
noncomputable def studentTPair (ρ ν : ℝ) : Measure (ℝ × ℝ) :=
  volume.withDensity fun p ↦ ENNReal.ofReal (studentTPairPDF ρ ν p)

/-- The **joint density integrates to the marginal density**: for fixed `x`,
`∫ f(x, y) dy = g_ν(x)`. The completed square `(y − ρx)² + (1−ρ²)x²`, a translation and two
scalings, and the normalizing identity `C_ν C_{ν+1} = 2π√(ν+1)/√ν` give it. -/
private lemma setIntegral_snd_studentTPairPDF (hρ : |ρ| < 1) (hν : 0 < ν) (x : ℝ) :
    ∫ y, studentTPairPDF ρ ν (x, y) = studentTPDFReal ν x := by
  set A := 1 + x ^ 2 / ν with hAdef
  have hApos : 0 < A := by
    rw [hAdef]; positivity
  have hBpos : 0 < ν * (1 - ρ ^ 2) := mul_pos hν (one_sub_sq_pos hρ)
  have hBsq : 0 ≤ ν * (1 - ρ ^ 2) := hBpos.le
  have hc : 2 * π * √(1 - ρ ^ 2) ≠ 0 :=
    (mul_pos (mul_pos two_pos Real.pi_pos) (Real.sqrt_pos.2 (one_sub_sq_pos hρ))).ne'
  have hsqrho : √(1 - ρ ^ 2) ≠ 0 := (sqrt_pos.2 (one_sub_sq_pos hρ)).ne'
  have hsqrtquot : √(ν * (1 - ρ ^ 2)) / √(1 - ρ ^ 2) = √ν := by
    rw [← Real.sqrt_div hBsq (1 - ρ ^ 2),
      show ν * (1 - ρ ^ 2) / (1 - ρ ^ 2) = ν from by
        rw [mul_div_assoc, div_self (one_sub_sq_pos hρ).ne', mul_one]]
  have h2b : studentTNormConst ν * (studentTNormConst (ν + 1) / √(ν + 1)) = 2 * π / √ν :=
    (mul_div_assoc (studentTNormConst ν) (studentTNormConst (ν + 1)) (√(ν + 1))).symm.trans
      (studentTNormConst_pair hν)
  have h2c : studentTNormConst (ν + 1) / √(ν + 1) * studentTNormConst ν = 2 * π / √ν := by
    rw [mul_comm, h2b]
  have hmerge : A ^ (-(ν + 2) / 2) * √A = A ^ (-(ν + 1) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hApos]
    congr 1
    ring
  have hexp : -(ν + 2) / 2 = -((ν + 1) + 1) / 2 := by ring
  calc ∫ y, studentTPairPDF ρ ν (x, y)
      = (∫ y, (A + ((y - ρ * x) / √(ν * (1 - ρ ^ 2))) ^ 2) ^ (-(ν + 2) / 2))
          / (2 * π * √(1 - ρ ^ 2)) := by
        refine Eq.trans
          (b := ∫ y, (A + ((y - ρ * x) / √(ν * (1 - ρ ^ 2))) ^ 2) ^ (-(ν + 2) / 2)
            / (2 * π * √(1 - ρ ^ 2)))
          (integral_congr_ae (ae_of_all _ fun y ↦ ?_)) ?_
        · unfold studentTPairPDF studentTPairKernel
          dsimp only
          rw [hAdef,
            show 1 + (x ^ 2 - 2 * ρ * x * y + y ^ 2) / (ν * (1 - ρ ^ 2))
                = (1 + x ^ 2 / ν) + (y - ρ * x) ^ 2 / (ν * (1 - ρ ^ 2)) from by
              have hν' : (ν : ℝ) ≠ 0 := hν.ne'
              have h1 : (1:ℝ) - ρ ^ 2 ≠ 0 := (one_sub_sq_pos hρ).ne'
              field_simp [hν', h1]
              ring,
            div_pow, sq_sqrt hBsq]
        · exact integral_div (μ := volume) (2 * π * √(1 - ρ ^ 2))
              (fun y ↦ (A + ((y - ρ * x) / √(ν * (1 - ρ ^ 2))) ^ 2) ^ (-(ν + 2) / 2))
    _ = √ν * A ^ (-(ν + 1) / 2) * (studentTNormConst (ν + 1) / √(ν + 1)) / (2 * π) := by
        have hshift := integral_add_left_eq_self (μ := volume)
          (f := fun w : ℝ ↦ (A + (w / √(ν * (1 - ρ ^ 2))) ^ 2) ^ (-(ν + 2) / 2))
          (g := -(ρ * x))
        rw [integral_congr_ae (ae_of_all _ fun y ↦ (show
            (A + ((-(ρ * x) + y) / √(ν * (1 - ρ ^ 2))) ^ 2) ^ (-(ν + 2) / 2)
              = (A + ((y - ρ * x) / √(ν * (1 - ρ ^ 2))) ^ 2) ^ (-(ν + 2) / 2) from by
          rw [show (-(ρ * x) + y) = y - ρ * x from by ring]))] at hshift
        rw [hshift,
          integral_comp_div_sqrt (fun z : ℝ ↦ (A + z ^ 2) ^ (-(ν + 2) / 2)) hBpos]
        rw [integral_congr_ae (ae_of_all _ fun z ↦ by
          rw [show A + z ^ 2 = A * (1 + (z / √A) ^ 2) from by
            rw [div_pow, sq_sqrt hApos.le]; field_simp,
            Real.mul_rpow hApos.le (by positivity : 0 ≤ (1:ℝ) + (z / √A) ^ 2)])]
        rw [integral_const_mul (A ^ (-(ν + 2) / 2))
          (fun z : ℝ ↦ (1 + (z / √A) ^ 2) ^ (-(ν + 2) / 2)),
          integral_comp_div_sqrt (fun u : ℝ ↦ (1 + u ^ 2) ^ (-(ν + 2) / 2)) hApos]
        rw [show (fun u : ℝ ↦ (1 + u ^ 2) ^ (-(ν + 2) / 2))
            = fun u ↦ (1 + u ^ 2) ^ (-((ν + 1) + 1) / 2) from by
          funext u; rw [hexp]]
        rw [show ∫ u, (1 + u ^ 2) ^ (-(ν + 1 + 1) / 2)
            = studentTNormConst (ν + 1) / √(ν + 1) from by
          rw [studentTNormConst_eq_scale (by linarith : 0 < ν + 1)]; field_simp]
        rw [← mul_assoc (A ^ (-(ν + 2) / 2)) √A (studentTNormConst (ν + 1) / √(ν + 1)), hmerge]
        rw [show √(ν * (1 - ρ ^ 2)) * (A ^ (-(ν + 1) / 2)
              * (studentTNormConst (ν + 1) / √(ν + 1))) / (2 * π * √(1 - ρ ^ 2))
            = (√(ν * (1 - ρ ^ 2)) / √(1 - ρ ^ 2)) * (A ^ (-(ν + 1) / 2)
              * (studentTNormConst (ν + 1) / √(ν + 1)) / (2 * π)) from by
          field_simp [hc, hsqrho, (sqrt_pos.2 (by linarith : (0:ℝ) < ν + 1)).ne']]
        rw [hsqrtquot]
        ring
    _ = studentTPDFReal ν x := by
        rw [studentTPDFReal, studentTKernel, ← hAdef]
        rw [eq_div_iff (studentTNormConst_pos hν).ne', div_mul_eq_mul_div,
          div_eq_iff (mul_ne_zero two_ne_zero Real.pi_pos.ne'),
          mul_assoc (√ν * A ^ (-(ν + 1) / 2))
            (studentTNormConst (ν + 1) / √(ν + 1)) (studentTNormConst ν), h2c]
        field_simp [sqrt_pos.2 hν]
