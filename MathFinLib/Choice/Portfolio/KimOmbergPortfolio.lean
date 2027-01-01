/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Choice.Portfolio.MertonPortfolio
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Kim and Omberg's portfolio problem with a mean-reverting price of risk

An investor with the wealth `w` at the time `t₀` holds the fraction `π_t` of the wealth in a stock
with the return `(r + σ X_t) dt + σ dB`, where the price of risk `X` is an Ornstein-Uhlenbeck
process,

`dX = κ (θ - X) dt + ξ (ρ dB + √(1 - ρ²) dB')`,

and keeps the rest in a bank account with the rate `r`. With relative risk aversion `γ > 1`, the
investor maximises the expected utility `E[crraUtility γ (W_T)]` of the terminal wealth. The answer
(Kim and Omberg) is to hold the fraction

`(X + ρ ξ (B + C X)) / (γ σ)`,

where `B`, `C` solve Riccati and linear ordinary differential equations in the time `τ` to the
horizon: `C` solves the Riccati equation

`C' = ξ² (1 + (1 - γ) ρ² / γ) C² + 2 ((1 - γ) ρ ξ / γ - κ) C + (1 - γ) / γ`, `C 0 = 0`,

`B` solves the linear equation `B' = ((1 - γ) ρ ξ / γ - κ + ξ² C) B + κ θ C`, `B 0 = 0`, and `A`
collects the rest. The largest expected utility is the utility of the wealth that grows at the
rate `r`, times the exponential of the quadratic `A(τ) + B(τ) X + C(τ) X² / 2` of the current
price of risk.

The second term of the optimal fraction hedges changes in the price of risk.

## Main definitions

* `KimOmbergPortfolio.riccatiQuad`, `riccatiLin`, `riccatiConst`, `riccatiCurv`: the coefficients
  of the Riccati equation and the curvature of its solution.
* `KimOmbergPortfolio.kimOmbergC`: the Riccati coefficient of the value function, as a function of
  the time to the horizon.

## Main results

* `KimOmbergPortfolio.hasDerivAt_kimOmbergC`: the Riccati equation.
* `KimOmbergPortfolio.kimOmbergC_nonpos`: the Riccati coefficient stays between the negative root
  of the equation and zero.

## References

* [T. S. Kim, E. Omberg, *Dynamic nonmyopic portfolio behavior*][KimOmberg1996]
* [R. Liu, J. Muhle-Karbe, *Portfolio choice with stochastic investment opportunities: a user's
  guide*][LiuMuhleKarbe2013], §3.5

## Tags

Kim-Omberg model, portfolio choice, mean-reverting price of risk, Riccati equation, stochastic
control, intertemporal hedging, MSC 91G10, MSC 49L20, JEL G11, JEL C61
-/

@[expose] public section

noncomputable section
namespace MathFinLib.KimOmbergPortfolio

open MeasureTheory Filter Set Topology Real MathFinLib.StochasticControl
open scoped NNReal ENNReal

/-! ### The coefficients of the Riccati equation -/

/-- The quadratic coefficient `ξ² (1 + (1 - γ) ρ² / γ)` of the Riccati equation of `kimOmbergC`.
It is positive whenever `ξ ≠ 0`, `0 < γ` and `|ρ| ≤ 1`: the second factor is `γ + (1 - γ) ρ²`,
which is `γ (1 - ρ²) + ρ²`. -/
def riccatiQuad (ξ ρ γ : ℝ) : ℝ := ξ ^ 2 * (1 + (1 - γ) * ρ ^ 2 / γ)

/-- Half the linear coefficient of the Riccati equation of `kimOmbergC`: the equation reads
`C' = riccatiQuad · C² + 2 riccatiLin · C + riccatiConst`. -/
def riccatiLin (κ ξ ρ γ : ℝ) : ℝ := (1 - γ) * ρ * ξ / γ - κ

/-- The constant coefficient `(1 - γ) / γ` of the Riccati equation of `kimOmbergC`. Negative
for `1 < γ`. -/
def riccatiConst (γ : ℝ) : ℝ := (1 - γ) / γ

/-- The curvature `√(riccatiLin² - riccatiQuad · riccatiConst)` of the Riccati solution. For
`1 < γ`, `ξ ≠ 0` and `|ρ| ≤ 1` it is larger than `|riccatiLin|`, because the subtracted product
is negative. -/
def riccatiCurv (κ ξ ρ γ : ℝ) : ℝ :=
  Real.sqrt (riccatiLin κ ξ ρ γ ^ 2 - riccatiQuad ξ ρ γ * riccatiConst γ)

variable {κ θ ξ ρ γ : ℝ}

/-- The quadratic coefficient of the Riccati equation is positive. -/
theorem riccatiQuad_pos (hγ : 1 < γ) (hξ : ξ ≠ 0) (hρ : |ρ| ≤ 1) : 0 < riccatiQuad ξ ρ γ := by
  have hγ' : 0 < γ := lt_trans zero_lt_one hγ
  have hρ1 : ρ ≤ 1 := (abs_le.1 hρ).2
  have hρ2 : -1 ≤ ρ := (abs_le.1 hρ).1
  have h1 : ρ ^ 2 ≤ 1 := by nlinarith [hρ1, hρ2]
  have h2 : 0 ≤ γ * (1 - ρ ^ 2) := mul_nonneg hγ'.le (by linarith)
  have h3 : γ + (1 - γ) * ρ ^ 2 = γ * (1 - ρ ^ 2) + ρ ^ 2 := by ring
  rcases eq_or_lt_of_le (sq_nonneg ρ) with h0 | h0
  · have hr0 : ρ = 0 := by nlinarith [h0, sq_nonneg ρ]
    subst hr0
    rw [riccatiQuad]
    norm_num
    exact sq_pos_of_ne_zero hξ
  · rw [riccatiQuad]
    refine mul_pos (sq_pos_of_ne_zero hξ) ?_
    have h5 : 1 + (1 - γ) * ρ ^ 2 / γ = (γ * (1 - ρ ^ 2) + ρ ^ 2) / γ := by
      field_simp
      ring
    rw [h5]
    exact div_pos (by linarith) hγ'

/-- The constant coefficient of the Riccati equation is negative for `1 < γ`. -/
theorem riccatiConst_neg (hγ : 1 < γ) : riccatiConst γ < 0 := by
  rw [riccatiConst]
  exact div_neg_of_neg_of_pos (sub_neg.2 hγ) (lt_trans zero_lt_one hγ)

/-- The product of the quadratic and the constant coefficient is negative for `1 < γ`, `ξ ≠ 0`,
`|ρ| ≤ 1`. -/
theorem riccatiQuad_mul_riccatiConst_neg' (hγ : 1 < γ) (hξ : ξ ≠ 0) (hρ : |ρ| ≤ 1) :
    riccatiQuad ξ ρ γ * riccatiConst γ < 0 :=
  mul_neg_of_pos_of_neg (riccatiQuad_pos hγ hξ hρ) (riccatiConst_neg hγ)

/-- The quantity under the square root of `riccatiCurv` is positive. -/
theorem riccatiCurv_sq_pos (hγ : 1 < γ) (hξ : ξ ≠ 0) (hρ : |ρ| ≤ 1) :
    0 < riccatiLin κ ξ ρ γ ^ 2 - riccatiQuad ξ ρ γ * riccatiConst γ := by
  have hprod : riccatiQuad ξ ρ γ * riccatiConst γ < 0 :=
    riccatiQuad_mul_riccatiConst_neg' hγ hξ hρ
  have hsq : 0 ≤ riccatiLin κ ξ ρ γ ^ 2 := sq_nonneg _
  linarith

/-- The curvature is positive. -/
theorem riccatiCurv_pos (hγ : 1 < γ) (hξ : ξ ≠ 0) (hρ : |ρ| ≤ 1) : 0 < riccatiCurv κ ξ ρ γ :=
  Real.sqrt_pos.2 (riccatiCurv_sq_pos hγ hξ hρ)

/-- The square of the curvature: the quantity under the square root. -/
theorem riccatiCurv_sq (hγ : 1 < γ) (hξ : ξ ≠ 0) (hρ : |ρ| ≤ 1) :
    riccatiCurv κ ξ ρ γ ^ 2 = riccatiLin κ ξ ρ γ ^ 2 - riccatiQuad ξ ρ γ * riccatiConst γ :=
  Real.sq_sqrt (le_of_lt (riccatiCurv_sq_pos hγ hξ hρ))

/-- The curvature dominates the linear coefficient in absolute value. -/
theorem abs_riccatiLin_lt_riccatiCurv (hγ : 1 < γ) (hξ : ξ ≠ 0) (hρ : |ρ| ≤ 1) :
    |riccatiLin κ ξ ρ γ| < riccatiCurv κ ξ ρ γ := by
  have hμ0 : 0 ≤ riccatiCurv κ ξ ρ γ := le_of_lt (riccatiCurv_pos hγ hξ hρ)
  have hsq : |riccatiLin κ ξ ρ γ| ^ 2 < riccatiCurv κ ξ ρ γ ^ 2 := by
    rw [sq_abs, riccatiCurv_sq hγ hξ hρ]
    linarith [riccatiQuad_mul_riccatiConst_neg' hγ hξ hρ]
  have key (z μ : ℝ) (hz0 : 0 ≤ z) (hμ0 : 0 ≤ μ) (hsq : z ^ 2 < μ ^ 2) : z < μ := by
    by_cases h : z < μ
    · exact h
    · exfalso
      push Not at h
      nlinarith [hsq, h, hz0, hμ0]
  exact key _ _ (abs_nonneg _) hμ0 hsq

/-! ### The Riccati coefficient C -/

/-- The Riccati coefficient `C` of the Kim-Omberg value function, as a function of the time `τ`
to the horizon: the explicit solution of the Riccati equation
`C' = riccatiQuad · C² + 2 riccatiLin · C + riccatiConst` with `C 0 = 0`. -/
def kimOmbergC (κ ξ ρ γ : ℝ) (τ : ℝ) : ℝ :=
  riccatiConst γ * Real.sinh (riccatiCurv κ ξ ρ γ * τ)
    / (riccatiCurv κ ξ ρ γ * Real.cosh (riccatiCurv κ ξ ρ γ * τ)
      - riccatiLin κ ξ ρ γ * Real.sinh (riccatiCurv κ ξ ρ γ * τ))

/-- The denominator of `kimOmbergC` is positive: the curvature dominates the linear coefficient
and `cosh ≥ |sinh|`. -/
theorem kimOmbergC_den_pos (hγ : 1 < γ) (hξ : ξ ≠ 0) (hρ : |ρ| ≤ 1) (τ : ℝ) : 0 <
    riccatiCurv κ ξ ρ γ * Real.cosh (riccatiCurv κ ξ ρ γ * τ)
      - riccatiLin κ ξ ρ γ * Real.sinh (riccatiCurv κ ξ ρ γ * τ) := by
  have hμ : 0 < riccatiCurv κ ξ ρ γ := riccatiCurv_pos hγ hξ hρ
  have hle : |Real.sinh (riccatiCurv κ ξ ρ γ * τ)| ≤
      Real.cosh (riccatiCurv κ ξ ρ γ * τ) := by
    rw [abs_le]
    have h1 := Real.cosh_add_sinh (riccatiCurv κ ξ ρ γ * τ)
    have h2 := Real.cosh_sub_sinh (riccatiCurv κ ξ ρ γ * τ)
    have h3 : (0:ℝ) < Real.exp (riccatiCurv κ ξ ρ γ * τ) := Real.exp_pos _
    have h4 : (0:ℝ) < Real.exp (-(riccatiCurv κ ξ ρ γ * τ)) := Real.exp_pos _
    constructor <;> linarith
  have h1 : -(riccatiLin κ ξ ρ γ * Real.sinh (riccatiCurv κ ξ ρ γ * τ))
      ≤ |riccatiLin κ ξ ρ γ| * |Real.sinh (riccatiCurv κ ξ ρ γ * τ)| := by
    have hle2 := le_abs_self (riccatiLin κ ξ ρ γ * Real.sinh (riccatiCurv κ ξ ρ γ * τ))
    have hneg := neg_abs_le (riccatiLin κ ξ ρ γ * Real.sinh (riccatiCurv κ ξ ρ γ * τ))
    rw [abs_mul] at hle2 hneg
    linarith
  have h2 : |riccatiLin κ ξ ρ γ| * |Real.sinh (riccatiCurv κ ξ ρ γ * τ)|
      < riccatiCurv κ ξ ρ γ * Real.cosh (riccatiCurv κ ξ ρ γ * τ) := by
    by_cases hsy : |Real.sinh (riccatiCurv κ ξ ρ γ * τ)| = 0
    · rw [hsy, mul_zero]
      positivity
    · calc |riccatiLin κ ξ ρ γ| * |Real.sinh (riccatiCurv κ ξ ρ γ * τ)|
          < riccatiCurv κ ξ ρ γ * |Real.sinh (riccatiCurv κ ξ ρ γ * τ)| :=
            mul_lt_mul_of_pos_right (abs_riccatiLin_lt_riccatiCurv hγ hξ hρ) (by positivity)
        _ ≤ riccatiCurv κ ξ ρ γ * Real.cosh (riccatiCurv κ ξ ρ γ * τ) :=
            mul_le_mul_of_nonneg_left hle (le_of_lt hμ)
  have h3 : riccatiLin κ ξ ρ γ * Real.sinh (riccatiCurv κ ξ ρ γ * τ)
      ≤ |riccatiLin κ ξ ρ γ| * |Real.sinh (riccatiCurv κ ξ ρ γ * τ)| := by
    have := le_abs_self (riccatiLin κ ξ ρ γ * Real.sinh (riccatiCurv κ ξ ρ γ * τ))
    rw [abs_mul] at this
    exact this
  linarith

/-- The Riccati coefficient starts at zero. -/
theorem kimOmbergC_zero (hγ : 1 < γ) (hξ : ξ ≠ 0) (hρ : |ρ| ≤ 1) :
    kimOmbergC κ ξ ρ γ 0 = 0 := by
  have hμ0 : riccatiCurv κ ξ ρ γ ≠ 0 := (riccatiCurv_pos hγ hξ hρ).ne'
  rw [kimOmbergC, mul_zero, Real.sinh_zero]
  field_simp [Real.cosh_zero, mul_zero]
  norm_num

/-- The derivative of the hyperbolic sine composed with a line. -/
private theorem hasDerivAt_sinh_mul (μ : ℝ) (τ : ℝ) :
    HasDerivAt (fun t ↦ Real.sinh (μ * t)) (μ * Real.cosh (μ * τ)) τ := by
  have h := (Real.hasDerivAt_sinh (μ * τ)).comp τ ((hasDerivAt_id' τ).const_mul μ)
  simpa only [Function.comp_def, mul_one] using h.congr_deriv (mul_comm _ _).symm

/-- The derivative of the hyperbolic cosine composed with a line. -/
private theorem hasDerivAt_cosh_mul (μ : ℝ) (τ : ℝ) :
    HasDerivAt (fun t ↦ Real.cosh (μ * t)) (μ * Real.sinh (μ * τ)) τ := by
  have h := (Real.hasDerivAt_cosh (μ * τ)).comp τ ((hasDerivAt_id' τ).const_mul μ)
  simpa only [Function.comp_def, mul_one] using h.congr_deriv (mul_comm _ _).symm

/-- **The Riccati equation of the Kim-Omberg value function.** `C' = riccatiQuad · C² +
2 riccatiLin · C + riccatiConst`, at every time. -/
theorem hasDerivAt_kimOmbergC (hγ : 1 < γ) (hξ : ξ ≠ 0) (hρ : |ρ| ≤ 1) (τ : ℝ) :
    HasDerivAt (kimOmbergC κ ξ ρ γ)
      (riccatiQuad ξ ρ γ * kimOmbergC κ ξ ρ γ τ ^ 2
        + 2 * riccatiLin κ ξ ρ γ * kimOmbergC κ ξ ρ γ τ + riccatiConst γ) τ := by
  set μ := riccatiCurv κ ξ ρ γ with hμdef
  set b := riccatiLin κ ξ ρ γ with hbdef
  set c := riccatiConst γ with hcdef
  set S := Real.sinh (μ * τ) with hSdef
  set CH := Real.cosh (μ * τ) with hCHdef
  set a := riccatiQuad ξ ρ γ with hadef
  have hDpos : 0 < μ * CH - b * S := by
    rw [hμdef, hbdef, hSdef, hCHdef]
    exact kimOmbergC_den_pos hγ hξ hρ τ
  have hμsq : μ * μ = b * b - a * c := by
    rw [← sq, ← sq]
    rw [hμdef, hbdef, hadef, hcdef]
    exact riccatiCurv_sq hγ hξ hρ
  have hch : Real.cosh (μ * τ) ^ 2 = 1 + Real.sinh (μ * τ) ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq (μ * τ)]
  have hSd := hasDerivAt_sinh_mul μ τ
  have hCHd := hasDerivAt_cosh_mul μ τ
  have hDd : HasDerivAt (fun t ↦ μ * Real.cosh (μ * t) - b * Real.sinh (μ * t))
      (μ * (μ * Real.sinh (μ * τ)) - b * (μ * Real.cosh (μ * τ))) τ :=
    (hCHd.const_mul μ).sub (hSd.const_mul b)
  have hD0 : μ * Real.cosh (μ * τ) - b * Real.sinh (μ * τ) ≠ 0 := hDpos.ne'
  have h1 : HasDerivAt (fun t ↦ c * Real.sinh (μ * t)
      / (μ * Real.cosh (μ * t) - b * Real.sinh (μ * t)))
      (c * (μ * Real.cosh (μ * τ) * (μ * Real.cosh (μ * τ) - b * Real.sinh (μ * τ))
          - Real.sinh (μ * τ) * (μ * μ * Real.sinh (μ * τ) - b * μ * Real.cosh (μ * τ)))
        / (μ * Real.cosh (μ * τ) - b * Real.sinh (μ * τ)) ^ 2) τ := by
    refine HasDerivAt.congr_deriv ((hSd.const_mul c).div hDd hD0) ?_
    ring
  refine h1.congr_deriv ?_
  have hC : kimOmbergC κ ξ ρ γ τ = c * S / (μ * CH - b * S) := by
    rw [kimOmbergC, hSdef, hCHdef, hμdef, hbdef, hcdef]
  rw [hC, ← hSdef, ← hCHdef]
  field_simp
  linear_combination (norm := ring_nf) -(c * S * S) * hμsq


/-- The Riccati coefficient is nonpositive: for `τ ≥ 0` the hyperbolic sine is nonnegative and
the constant coefficient negative. -/
theorem kimOmbergC_nonpos (hγ : 1 < γ) (hξ : ξ ≠ 0) (hρ : |ρ| ≤ 1) {τ : ℝ} (hτ : 0 ≤ τ) :
    kimOmbergC κ ξ ρ γ τ ≤ 0 := by
  have hμ : 0 < riccatiCurv κ ξ ρ γ := riccatiCurv_pos hγ hξ hρ
  have hsn : 0 ≤ Real.sinh (riccatiCurv κ ξ ρ γ * τ) :=
    Real.sinh_nonneg_iff.2 (mul_nonneg hμ.le hτ)
  have hc := riccatiConst_neg hγ
  have hnum : riccatiConst γ * Real.sinh (riccatiCurv κ ξ ρ γ * τ) ≤ 0 := by
    have h1 := mul_le_mul_of_nonneg_right hc.le hsn
    rw [zero_mul] at h1
    exact h1
  rw [kimOmbergC]
  exact div_nonpos_of_nonpos_of_nonneg hnum (le_of_lt (kimOmbergC_den_pos hγ hξ hρ τ))

/-- The Riccati coefficient is strictly negative away from the horizon. -/
theorem kimOmbergC_neg (hγ : 1 < γ) (hξ : ξ ≠ 0) (hρ : |ρ| ≤ 1) {τ : ℝ} (hτ : 0 < τ) :
    kimOmbergC κ ξ ρ γ τ < 0 := by
  have hμ : 0 < riccatiCurv κ ξ ρ γ := riccatiCurv_pos hγ hξ hρ
  have hsn : 0 < Real.sinh (riccatiCurv κ ξ ρ γ * τ) := by
    have h := (Real.sinh_strictMono.lt_iff_lt).2 (mul_pos hμ hτ)
    rwa [Real.sinh_zero] at h
  have hc := riccatiConst_neg hγ
  rw [kimOmbergC]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hc hsn) (kimOmbergC_den_pos hγ hξ hρ τ)

/-! ### The linear coefficients B and A -/

/-- The rate of the linear equation of `kimOmbergB`: `riccatiLin + riccatiQuad · C`. -/
def kimOmbergRate (κ ξ ρ γ : ℝ) (τ : ℝ) : ℝ :=
  riccatiLin κ ξ ρ γ + riccatiQuad ξ ρ γ * kimOmbergC κ ξ ρ γ τ

/-- The integrating factor of the linear equation: the exponential of the integral of the rate. -/
def kimOmbergFactor (κ ξ ρ γ : ℝ) (τ : ℝ) : ℝ :=
  Real.exp (∫ x in 0..τ, kimOmbergRate κ ξ ρ γ x)

/-- The linear coefficient `B` of the Kim-Omberg value function, as a function of the time `τ`
to the horizon: the solution of `B' = kimOmbergRate · B + κ θ C`, `B 0 = 0`, by the
integrating-factor construction. -/
def kimOmbergB (κ θ ξ ρ γ : ℝ) (τ : ℝ) : ℝ :=
  kimOmbergFactor κ ξ ρ γ τ
    * (κ * θ * ∫ x in 0..τ, (kimOmbergFactor κ ξ ρ γ x)⁻¹ * kimOmbergC κ ξ ρ γ x)

/-- The constant coefficient `A` of the Kim-Omberg value function, as a function of the time `τ`
to the horizon: the integral of the terms of the Hamilton-Jacobi-Bellman equation without
derivatives. -/
def kimOmbergA (κ θ ξ ρ γ : ℝ) (τ : ℝ) : ℝ :=
  ∫ x in 0..τ, (1 - γ) * ρ ^ 2 * ξ ^ 2 / (2 * γ) * kimOmbergB κ θ ξ ρ γ x ^ 2
    + κ * θ * kimOmbergB κ θ ξ ρ γ x
    + ξ ^ 2 / 2 * (kimOmbergC κ ξ ρ γ x + kimOmbergB κ θ ξ ρ γ x ^ 2)

/-- The Riccati coefficient is continuous. -/
theorem continuous_kimOmbergC (hγ : 1 < γ) (hξ : ξ ≠ 0) (hρ : |ρ| ≤ 1) :
    Continuous (kimOmbergC κ ξ ρ γ ·) := by
  have hden : Continuous fun τ : ℝ ↦ riccatiCurv κ ξ ρ γ * Real.cosh (riccatiCurv κ ξ ρ γ * τ)
      - riccatiLin κ ξ ρ γ * Real.sinh (riccatiCurv κ ξ ρ γ * τ) := by fun_prop
  refine Continuous.div ?_ hden fun τ => ne_of_gt (kimOmbergC_den_pos hγ hξ hρ τ)
  fun_prop

/-- The rate of the linear equation is continuous. -/
theorem continuous_kimOmbergRate (hγ : 1 < γ) (hξ : ξ ≠ 0) (hρ : |ρ| ≤ 1) :
    Continuous (kimOmbergRate κ ξ ρ γ ·) :=
  continuous_const.add (continuous_const.mul (continuous_kimOmbergC hγ hξ hρ))

/-- The Riccati coefficient starts at zero, and so do `B` and `A`. -/
theorem kimOmbergBA_zero (hγ : 1 < γ) (hξ : ξ ≠ 0) (hρ : |ρ| ≤ 1) :
    kimOmbergC κ ξ ρ γ 0 = 0 ∧ kimOmbergB κ θ ξ ρ γ 0 = 0 ∧ kimOmbergA κ θ ξ ρ γ 0 = 0 := by
  refine ⟨kimOmbergC_zero hγ hξ hρ, ?_, ?_⟩
  · rw [kimOmbergB, intervalIntegral.integral_same, mul_zero, mul_zero]
  · rw [kimOmbergA, intervalIntegral.integral_same]

/-- Strong measurability at `𝓝 τ` from continuity on a compact interval reaching past `τ`. -/
private theorem smaf_of_continuousOn_Icc_ge {f : ℝ → ℝ} {τ : ℝ} (hτ : 0 < τ)
    (hf : ContinuousOn f (Set.Icc 0 (τ + 1))) : StronglyMeasurableAtFilter f (𝓝 τ) := by
  have hsub : Set.Ioc (τ / 2) (τ + 1) ⊆ Set.Icc 0 (τ + 1) := fun x hx ↦
    ⟨le_of_lt (lt_of_le_of_lt (div_nonneg hτ.le (by norm_num)) hx.1), hx.2⟩
  have hmem : Set.Ioc (τ / 2) (τ + 1) ∈ 𝓝 τ :=
    mem_nhds_iff.2 ⟨Set.Ioo (τ / 2) (τ + 1),
      fun x hx ↦ ⟨hx.1, le_of_lt hx.2⟩, isOpen_Ioo, ⟨by linarith, by linarith⟩⟩
  exact AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem
    ((hf.mono hsub).aestronglyMeasurable measurableSet_Ioc) hmem

/-- The derivative of the integrating factor. -/
theorem hasDerivAt_kimOmbergFactor (hγ : 1 < γ) (hξ : ξ ≠ 0) (hρ : |ρ| ≤ 1) (τ : ℝ) :
    HasDerivAt (kimOmbergFactor κ ξ ρ γ)
      (kimOmbergRate κ ξ ρ γ τ * kimOmbergFactor κ ξ ρ γ τ) τ := by
  have hcont := continuous_kimOmbergRate (κ := κ) hγ hξ hρ
  have hint : IntervalIntegrable (kimOmbergRate κ ξ ρ γ) volume 0 τ :=
    hcont.intervalIntegrable 0 τ
  have hmeas : StronglyMeasurableAtFilter (kimOmbergRate κ ξ ρ γ) (𝓝 τ) :=
    (hcont.measurable.aestronglyMeasurable).stronglyMeasurableAtFilter
  have hRAt : ContinuousAt (kimOmbergRate κ ξ ρ γ) τ :=
    (((hasDerivAt_const τ (riccatiLin κ ξ ρ γ)).add
      ((hasDerivAt_const τ (riccatiQuad ξ ρ γ)).mul
        (hasDerivAt_kimOmbergC (κ := κ) hγ hξ hρ τ))).continuousAt)
  refine (((intervalIntegral.integral_hasDerivAt_right hint hmeas hRAt).exp
    ).congr_deriv (by rw [kimOmbergFactor]; ring))

/-- The derivative of the linear coefficient `B`: the linear equation
`B' = kimOmbergRate · B + κ θ C`. -/
theorem hasDerivAt_kimOmbergB (hγ : 1 < γ) (hξ : ξ ≠ 0) (hρ : |ρ| ≤ 1) {τ : ℝ} (hτ : 0 < τ) :
    HasDerivAt (kimOmbergB κ θ ξ ρ γ)
      (kimOmbergRate κ ξ ρ γ τ * kimOmbergB κ θ ξ ρ γ τ + κ * θ * kimOmbergC κ ξ ρ γ τ) τ := by
  have hFd := hasDerivAt_kimOmbergFactor (κ := κ) hγ hξ hρ τ
  have hFne : kimOmbergFactor κ ξ ρ γ τ ≠ 0 := Real.exp_ne_zero _
  have hCAt := (hasDerivAt_kimOmbergC (κ := κ) hγ hξ hρ τ).continuousAt
  have hIintegrand : ContinuousAt (fun x : ℝ ↦ (kimOmbergFactor κ ξ ρ γ x)⁻¹
      * kimOmbergC κ ξ ρ γ x) τ :=
    (hFd.continuousAt.inv₀ hFne).mul hCAt
  have hT1 : (0 : ℝ) ≤ τ + 1 := by linarith
  have hFon : ContinuousOn (kimOmbergFactor κ ξ ρ γ ·) (Set.Icc 0 (τ + 1)) := by
    have h : ContinuousOn (fun x : ℝ ↦ kimOmbergFactor κ ξ ρ γ x) (Set.uIcc 0 (τ + 1)) :=
      Real.continuous_exp.comp_continuousOn
        (intervalIntegral.continuousOn_primitive_interval'
          ((continuous_kimOmbergRate (κ := κ) hγ hξ hρ).continuousOn
            (s := Set.uIcc 0 (τ + 1))).intervalIntegrable Set.left_mem_uIcc)
    rwa [Set.uIcc_of_le hT1] at h
  have hC : ContinuousOn (kimOmbergC κ ξ ρ γ) Set.univ :=
    (continuous_kimOmbergC (κ := κ) hγ hξ hρ).continuousOn (s := Set.univ)
  have hBint : ContinuousOn (fun x : ℝ ↦ (kimOmbergFactor κ ξ ρ γ x)⁻¹
      * kimOmbergC κ ξ ρ γ x) (Set.Icc 0 (τ + 1)) :=
    (ContinuousOn.inv₀ hFon fun x _ => ne_of_gt (Real.exp_pos _)).mul
      (hC.mono fun x _ ↦ Set.mem_univ x)
  have hsub2 : ContinuousOn (fun x : ℝ ↦ (kimOmbergFactor κ ξ ρ γ x)⁻¹
      * kimOmbergC κ ξ ρ γ x) (Set.uIcc 0 τ) := by
    rw [Set.uIcc_of_le hτ.le]
    exact hBint.mono (Set.Icc_subset_Icc le_rfl (by linarith))
  have hint := hsub2.intervalIntegrable (μ := volume)
  have hmeas : StronglyMeasurableAtFilter (fun x : ℝ ↦ (kimOmbergFactor κ ξ ρ γ x)⁻¹
      * kimOmbergC κ ξ ρ γ x) (𝓝 τ) := smaf_of_continuousOn_Icc_ge hτ hBint
  have hI : HasDerivAt (fun u : ℝ ↦ ∫ x in 0..u,
      (kimOmbergFactor κ ξ ρ γ x)⁻¹ * kimOmbergC κ ξ ρ γ x)
      ((kimOmbergFactor κ ξ ρ γ τ)⁻¹ * kimOmbergC κ ξ ρ γ τ) τ :=
    intervalIntegral.integral_hasDerivAt_right hint hmeas hIintegrand
  refine (hFd.mul (hI.const_mul (κ * θ))).congr_deriv ?_
  simp only [kimOmbergB]
  field_simp

/-- The derivative of the constant coefficient `A`. -/
theorem hasDerivAt_kimOmbergA (hγ : 1 < γ) (hξ : ξ ≠ 0) (hρ : |ρ| ≤ 1) {τ : ℝ} (hτ : 0 < τ) :
    HasDerivAt (kimOmbergA κ θ ξ ρ γ)
      ((1 - γ) * ρ ^ 2 * ξ ^ 2 / (2 * γ) * kimOmbergB κ θ ξ ρ γ τ ^ 2
        + κ * θ * kimOmbergB κ θ ξ ρ γ τ
        + ξ ^ 2 / 2 * (kimOmbergC κ ξ ρ γ τ + kimOmbergB κ θ ξ ρ γ τ ^ 2)) τ := by
  have hBAt := (hasDerivAt_kimOmbergB (κ := κ) (θ := θ) hγ hξ hρ hτ).continuousAt
  have hT1 : (0 : ℝ) ≤ τ + 1 := by linarith
  have hFon : ContinuousOn (kimOmbergFactor κ ξ ρ γ ·) (Set.Icc 0 (τ + 1)) := by
    have h : ContinuousOn (fun x : ℝ ↦ kimOmbergFactor κ ξ ρ γ x) (Set.uIcc 0 (τ + 1)) :=
      Real.continuous_exp.comp_continuousOn
        (intervalIntegral.continuousOn_primitive_interval'
          ((continuous_kimOmbergRate (κ := κ) hγ hξ hρ).continuousOn
            (s := Set.uIcc 0 (τ + 1))).intervalIntegrable Set.left_mem_uIcc)
    rwa [Set.uIcc_of_le hT1] at h
  have hC : ContinuousOn (kimOmbergC κ ξ ρ γ) Set.univ :=
    (continuous_kimOmbergC (κ := κ) hγ hξ hρ).continuousOn (s := Set.univ)
  have hBint : ContinuousOn (fun x : ℝ ↦ (kimOmbergFactor κ ξ ρ γ x)⁻¹
      * kimOmbergC κ ξ ρ γ x) (Set.Icc 0 (τ + 1)) :=
    (ContinuousOn.inv₀ hFon fun x _ => ne_of_gt (Real.exp_pos _)).mul
      (hC.mono fun x _ ↦ Set.mem_univ x)
  have hBintU : ContinuousOn (fun x : ℝ ↦ (kimOmbergFactor κ ξ ρ γ x)⁻¹
      * kimOmbergC κ ξ ρ γ x) (Set.uIcc 0 (τ + 1)) := by
    rw [Set.uIcc_of_le hT1]
    exact hBint
  have hJon : ContinuousOn (fun u : ℝ ↦ ∫ x in 0..u,
      (kimOmbergFactor κ ξ ρ γ x)⁻¹ * kimOmbergC κ ξ ρ γ x) (Set.Icc 0 (τ + 1)) := by
    have h : ContinuousOn (fun u : ℝ ↦ ∫ x in 0..u,
        (kimOmbergFactor κ ξ ρ γ x)⁻¹ * kimOmbergC κ ξ ρ γ x) (Set.uIcc 0 (τ + 1)) :=
      intervalIntegral.continuousOn_primitive_interval' (hBintU.intervalIntegrable (μ := volume))
        Set.left_mem_uIcc
    rwa [Set.uIcc_of_le hT1] at h
  have hBcOn : ContinuousOn (kimOmbergB κ θ ξ ρ γ ·) (Set.Icc 0 (τ + 1)) := by
    have h1 : ContinuousOn (fun u : ℝ ↦ kimOmbergFactor κ ξ ρ γ u
        * (κ * θ * ∫ x in 0..u, (kimOmbergFactor κ ξ ρ γ x)⁻¹ * kimOmbergC κ ξ ρ γ x))
        (Set.Icc 0 (τ + 1)) :=
      hFon.mul (hJon.const_mul (κ * θ))
    exact h1.congr fun u _ => rfl
  have hCcon : ContinuousOn (kimOmbergC κ ξ ρ γ ·) (Set.Icc 0 (τ + 1)) := by
    exact ((continuous_kimOmbergC (κ := κ) hγ hξ hρ).continuousOn (s := Set.univ)).mono
      fun x _ ↦ Set.mem_univ x
  have hintegrand : ContinuousOn (fun x : ℝ ↦ (1 - γ) * ρ ^ 2 * ξ ^ 2 / (2 * γ)
      * kimOmbergB κ θ ξ ρ γ x ^ 2 + κ * θ * kimOmbergB κ θ ξ ρ γ x
      + ξ ^ 2 / 2 * (kimOmbergC κ ξ ρ γ x + kimOmbergB κ θ ξ ρ γ x ^ 2))
      (Set.Icc 0 (τ + 1)) :=
    ContinuousOn.add
      (ContinuousOn.add ((hBcOn.pow 2).const_mul ((1 - γ) * ρ ^ 2 * ξ ^ 2 / (2 * γ)))
        (hBcOn.const_mul (κ * θ)))
      ((hCcon.add (hBcOn.pow 2)).const_mul (ξ ^ 2 / 2))
  have hintegrandU : ContinuousOn (fun x : ℝ ↦ (1 - γ) * ρ ^ 2 * ξ ^ 2 / (2 * γ)
      * kimOmbergB κ θ ξ ρ γ x ^ 2 + κ * θ * kimOmbergB κ θ ξ ρ γ x
      + ξ ^ 2 / 2 * (kimOmbergC κ ξ ρ γ x + kimOmbergB κ θ ξ ρ γ x ^ 2)) (Set.uIcc 0 τ) := by
    rw [Set.uIcc_of_le hτ.le]
    exact hintegrand.mono (Set.Icc_subset_Icc le_rfl (by linarith))
  have hint := hintegrandU.intervalIntegrable (μ := volume)
  have hmeas := smaf_of_continuousOn_Icc_ge hτ hintegrand
  have hCcAt : ContinuousAt (fun x : ℝ ↦ kimOmbergC κ ξ ρ γ x) τ :=
    (continuous_kimOmbergC (κ := κ) hγ hξ hρ).continuousAt
  have hintegrandAt : ContinuousAt (fun x : ℝ ↦ (1 - γ) * ρ ^ 2 * ξ ^ 2 / (2 * γ)
      * kimOmbergB κ θ ξ ρ γ x ^ 2 + κ * θ * kimOmbergB κ θ ξ ρ γ x
      + ξ ^ 2 / 2 * (kimOmbergC κ ξ ρ γ x + kimOmbergB κ θ ξ ρ γ x ^ 2)) τ :=
    ContinuousAt.add
      (ContinuousAt.add (ContinuousAt.const_mul (hBAt.pow 2) _)
        (ContinuousAt.const_mul hBAt _))
      (ContinuousAt.const_mul (hCcAt.add (hBAt.pow 2)) _)
  exact intervalIntegral.integral_hasDerivAt_right hint hmeas hintegrandAt

/-! ### The value function -/

/-- The candidate value function of the Kim-Omberg problem without the wealth variable, as a
function of the time to the horizon `τ` and the state `(wealth, price of risk)`: a power of the
wealth discounted at the riskless rate, times the exponential of the quadratic in the price of
risk with the coefficients `kimOmbergA`, `kimOmbergB`, `kimOmbergC`. -/
def valueSlice (κ θ ξ ρ γ r : ℝ) (τ : ℝ) (y : Fin 2 → ℝ) : ℝ :=
  crraUtility γ (y 0 * Real.exp (r * τ)) * Real.exp (kimOmbergA κ θ ξ ρ γ τ
    + kimOmbergB κ θ ξ ρ γ τ * y 1 + kimOmbergC κ ξ ρ γ τ * y 1 ^ 2 / 2)

/-- The candidate value function of the Kim-Omberg problem at a time `t` before the horizon `T`. -/
def value (κ θ ξ ρ γ r : ℝ) (T : ℝ≥0) (p : ℝ × (Fin 2 → ℝ)) : ℝ :=
  valueSlice κ θ ξ ρ γ r ((T : ℝ) - p.1) p.2

/-- The time-to-horizon derivative of `valueSlice`. -/
def sliceDT (κ θ ξ ρ γ r : ℝ) (τ : ℝ) (y : Fin 2 → ℝ) : ℝ :=
  valueSlice κ θ ξ ρ γ r τ y * ((1 - γ) * r
    + ((1 - γ) * ρ ^ 2 * ξ ^ 2 / (2 * γ) * kimOmbergB κ θ ξ ρ γ τ ^ 2
        + κ * θ * kimOmbergB κ θ ξ ρ γ τ
        + ξ ^ 2 / 2 * (kimOmbergC κ ξ ρ γ τ + kimOmbergB κ θ ξ ρ γ τ ^ 2))
    + (kimOmbergRate κ ξ ρ γ τ * kimOmbergB κ θ ξ ρ γ τ + κ * θ * kimOmbergC κ ξ ρ γ τ) * y 1
    + (riccatiQuad ξ ρ γ * kimOmbergC κ ξ ρ γ τ ^ 2
        + 2 * riccatiLin κ ξ ρ γ * kimOmbergC κ ξ ρ γ τ + riccatiConst γ) * y 1 ^ 2 / 2)

/-- The derivative of the value function in time. -/
def valueT (κ θ ξ ρ γ r : ℝ) (T : ℝ≥0) (p : ℝ × (Fin 2 → ℝ)) : ℝ :=
  -sliceDT κ θ ξ ρ γ r ((T : ℝ) - p.1) p.2

/-- The derivative of the value function in the wealth coordinate: the marginal utility
`(1 - γ) · V / wealth`. -/
def valueW (κ θ ξ ρ γ r : ℝ) (T : ℝ≥0) (p : ℝ × (Fin 2 → ℝ)) : ℝ :=
  (1 - γ) * valueSlice κ θ ξ ρ γ r ((T : ℝ) - p.1) p.2 / p.2 0

/-- The derivative of the value function in the price of risk. -/
def valueX (κ θ ξ ρ γ r : ℝ) (T : ℝ≥0) (p : ℝ × (Fin 2 → ℝ)) : ℝ :=
  valueSlice κ θ ξ ρ γ r ((T : ℝ) - p.1) p.2
    * (kimOmbergB κ θ ξ ρ γ ((T : ℝ) - p.1) + kimOmbergC κ ξ ρ γ ((T : ℝ) - p.1) * p.2 1)

/-- The second derivative of the value function in the wealth coordinate:
`-γ (1 - γ) · V / wealth²`. -/
def valueWW (κ θ ξ ρ γ r : ℝ) (T : ℝ≥0) (p : ℝ × (Fin 2 → ℝ)) : ℝ :=
  -(γ * (1 - γ)) * valueSlice κ θ ξ ρ γ r ((T : ℝ) - p.1) p.2 / p.2 0 ^ 2

/-- The mixed second derivative of the value function. -/
def valueWX (κ θ ξ ρ γ r : ℝ) (T : ℝ≥0) (p : ℝ × (Fin 2 → ℝ)) : ℝ :=
  valueW κ θ ξ ρ γ r T p
    * (kimOmbergB κ θ ξ ρ γ ((T : ℝ) - p.1) + kimOmbergC κ ξ ρ γ ((T : ℝ) - p.1) * p.2 1)

/-- The second derivative of the value function in the price of risk. -/
def valueXX (κ θ ξ ρ γ r : ℝ) (T : ℝ≥0) (p : ℝ × (Fin 2 → ℝ)) : ℝ :=
  valueSlice κ θ ξ ρ γ r ((T : ℝ) - p.1) p.2
    * (kimOmbergC κ ξ ρ γ ((T : ℝ) - p.1)
      + (kimOmbergB κ θ ξ ρ γ ((T : ℝ) - p.1) + kimOmbergC κ ξ ρ γ ((T : ℝ) - p.1) * p.2 1) ^ 2)

/-- CRRA utility is continuous away from zero. -/
private theorem continuousOn_crraUtility {γ : ℝ} (hγ : γ ≠ 1) :
    ContinuousOn (crraUtility γ) {z : ℝ | z ≠ 0} := fun _z hz ↦
  (hasDerivAt_crraUtility hγ hz).continuousAt.continuousWithinAt

/-- The integrating factor `F = exp(∫ rate)` is continuous. -/
private theorem continuous_kimOmbergFactor (hγ : 1 < γ) (hξ : ξ ≠ 0) (hρ : |ρ| ≤ 1) :
    Continuous (kimOmbergFactor κ ξ ρ γ) := by
  refine (Real.continuous_exp.comp (intervalIntegral.continuous_primitive ?_ 0) :
    Continuous fun τ : ℝ ↦ Real.exp (∫ x in 0..τ, kimOmbergRate κ ξ ρ γ x))
  intro a b
  exact (continuous_kimOmbergRate (κ := κ) hγ hξ hρ).intervalIntegrable a b

/-- The linear coefficient `B` is continuous. -/
private theorem continuous_kimOmbergB (hγ : 1 < γ) (hξ : ξ ≠ 0) (hρ : |ρ| ≤ 1) :
    Continuous (kimOmbergB κ θ ξ ρ γ ·) := by
  have hF := continuous_kimOmbergFactor (κ := κ) hγ hξ hρ
  have hFinv : Continuous fun x : ℝ => (kimOmbergFactor κ ξ ρ γ x)⁻¹ :=
    hF.inv₀ fun x => Real.exp_ne_zero _
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun x : ℝ =>
      (kimOmbergFactor κ ξ ρ γ x)⁻¹ * kimOmbergC κ ξ ρ γ x) volume a b := fun a b =>
    (hFinv.mul (continuous_kimOmbergC hγ hξ hρ)).intervalIntegrable a b
  exact hF.mul (continuous_const.mul (intervalIntegral.continuous_primitive hint 0))

/-- The intercept coefficient `A` is continuous. -/
private theorem continuous_kimOmbergA (hγ : 1 < γ) (hξ : ξ ≠ 0) (hρ : |ρ| ≤ 1) :
    Continuous (kimOmbergA κ θ ξ ρ γ ·) := by
  have hB := continuous_kimOmbergB (κ := κ) (θ := θ) hγ hξ hρ
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun x : ℝ => (1 - γ) * ρ ^ 2 * ξ ^ 2 / (2 * γ)
      * kimOmbergB κ θ ξ ρ γ x ^ 2 + κ * θ * kimOmbergB κ θ ξ ρ γ x
      + ξ ^ 2 / 2 * (kimOmbergC κ ξ ρ γ x + kimOmbergB κ θ ξ ρ γ x ^ 2)) volume a b := by
    intro a b
    have hC := continuous_kimOmbergC (κ := κ) hγ hξ hρ
    have hI : Continuous (fun x : ℝ => (1 - γ) * ρ ^ 2 * ξ ^ 2 / (2 * γ)
        * kimOmbergB κ θ ξ ρ γ x ^ 2 + κ * θ * kimOmbergB κ θ ξ ρ γ x
        + ξ ^ 2 / 2 * (kimOmbergC κ ξ ρ γ x + kimOmbergB κ θ ξ ρ γ x ^ 2)) := by
      exact ((((hB.pow 2).const_mul ((1 - γ) * ρ ^ 2 * ξ ^ 2 / (2 * γ : ℝ))).add
        (continuous_const.mul hB)).add
        ((hC.add (hB.pow 2)).const_mul (ξ ^ 2 / 2 : ℝ)))
    exact hI.intervalIntegrable a b
  exact intervalIntegral.continuous_primitive hint 0

/-- The time-to-horizon derivative of the candidate value function: the exponent derivative
chain rule. -/
theorem hasDerivAt_valueSlice (hγ : 1 < γ) (hξ : ξ ≠ 0) (hρ : |ρ| ≤ 1) {τ : ℝ} (hτ : 0 < τ)
    (y : Fin 2 → ℝ) (hy0 : 0 < y 0) :
    HasDerivAt (fun s : ℝ ↦ valueSlice κ θ ξ ρ γ r s y)
      (sliceDT κ θ ξ ρ γ r τ y) τ := by
  have hz : 0 < y 0 * Real.exp (r * τ) := mul_pos hy0 (Real.exp_pos _)
  have hzy : y 0 * Real.exp (r * τ) ≠ 0 := hz.ne'
  have hexp : HasDerivAt (fun s : ℝ ↦ y 0 * Real.exp (r * s))
      (y 0 * (r * Real.exp (r * τ))) τ := by
    have h := (Real.hasDerivAt_exp (r * τ)).comp τ ((hasDerivAt_id' τ).const_mul r)
    simpa only [Function.comp_def] using (h.const_mul (y 0)).congr_deriv (by ring)
  have hA : HasDerivAt (fun s : ℝ ↦ kimOmbergA κ θ ξ ρ γ s)
      ((1 - γ) * ρ ^ 2 * ξ ^ 2 / (2 * γ) * kimOmbergB κ θ ξ ρ γ τ ^ 2
        + κ * θ * kimOmbergB κ θ ξ ρ γ τ
        + ξ ^ 2 / 2 * (kimOmbergC κ ξ ρ γ τ + kimOmbergB κ θ ξ ρ γ τ ^ 2)) τ :=
    hasDerivAt_kimOmbergA (κ := κ) (θ := θ) hγ hξ hρ hτ
  have hB : HasDerivAt (fun s : ℝ ↦ kimOmbergB κ θ ξ ρ γ s * y 1)
      ((kimOmbergRate κ ξ ρ γ τ * kimOmbergB κ θ ξ ρ γ τ
        + κ * θ * kimOmbergC κ ξ ρ γ τ) * y 1) τ :=
    (hasDerivAt_kimOmbergB (κ := κ) (θ := θ) hγ hξ hρ hτ).mul_const (y 1)
  have hC : HasDerivAt (fun s : ℝ ↦ kimOmbergC κ ξ ρ γ s * y 1 ^ 2 / 2)
      ((riccatiQuad ξ ρ γ * kimOmbergC κ ξ ρ γ τ ^ 2
        + 2 * riccatiLin κ ξ ρ γ * kimOmbergC κ ξ ρ γ τ + riccatiConst γ) * y 1 ^ 2 / 2) τ :=
    ((hasDerivAt_kimOmbergC (κ := κ) hγ hξ hρ τ).mul_const (y 1 ^ 2)).div_const 2
  have hG : HasDerivAt (fun s : ℝ ↦ kimOmbergA κ θ ξ ρ γ s + kimOmbergB κ θ ξ ρ γ s * y 1
      + kimOmbergC κ ξ ρ γ s * y 1 ^ 2 / 2)
      (((1 - γ) * ρ ^ 2 * ξ ^ 2 / (2 * γ) * kimOmbergB κ θ ξ ρ γ τ ^ 2
          + κ * θ * kimOmbergB κ θ ξ ρ γ τ
          + ξ ^ 2 / 2 * (kimOmbergC κ ξ ρ γ τ + kimOmbergB κ θ ξ ρ γ τ ^ 2))
        + (kimOmbergRate κ ξ ρ γ τ * kimOmbergB κ θ ξ ρ γ τ
          + κ * θ * kimOmbergC κ ξ ρ γ τ) * y 1
        + (riccatiQuad ξ ρ γ * kimOmbergC κ ξ ρ γ τ ^ 2
          + 2 * riccatiLin κ ξ ρ γ * kimOmbergC κ ξ ρ γ τ + riccatiConst γ) * y 1 ^ 2 / 2) τ :=
    (hA.add hB).add hC
  have hzz : y 0 * (r * Real.exp (r * τ)) = r * (y 0 * Real.exp (r * τ)) := by ring
  have hkey : (y 0 * Real.exp (r * τ)) ^ (-γ) * (y 0 * (r * Real.exp (r * τ)))
      = crraUtility γ (y 0 * Real.exp (r * τ)) * ((1 - γ) * r) := by
    have h1γ : (1 - γ : ℝ) ≠ 0 := sub_ne_zero.2 (Ne.symm hγ.ne')
    rw [hzz, mul_left_comm ((y 0 * Real.exp (r * τ)) ^ (-γ)) r (y 0 * Real.exp (r * τ)),
      ← Real.rpow_add_one hzy, show (-γ : ℝ) + 1 = 1 - γ by ring, crraUtility,
      mul_comm ((y 0 * Real.exp (r * τ)) ^ (1 - γ) / (1 - γ)) ((1 - γ) * r),
      ← mul_div_assoc, mul_comm (1 - γ) r]
    field_simp
  have h0 : HasDerivAt (fun s : ℝ ↦ crraUtility γ (y 0 * Real.exp (r * s)))
      ((y 0 * Real.exp (r * τ)) ^ (-γ) * (y 0 * (r * Real.exp (r * τ)))) τ := by
    refine ((hasDerivAt_crraUtility hγ.ne' hzy).comp τ hexp).congr_of_eventuallyEq ?_
    exact Filter.eventuallyEq_of_mem univ_mem fun s _ ↦ rfl
  refine (((h0.congr_deriv (by rw [hkey])).mul (hG.exp)).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem univ_mem fun s _ ↦ rfl)).congr_deriv ?_
  rw [sliceDT, valueSlice]
  ring

/-- The marginal utility identity used for the wealth derivatives:
`z ^ (-gamma) * (z / y0) = (1 - gamma) * crraUtility gamma z / y0`. -/
private theorem rpow_marginal {γ z y0 : ℝ} (hγ1 : γ ≠ 1) (hz : 0 < z) :
    z ^ (-γ) * (z / y0) = (1 - γ) * crraUtility γ z / y0 := by
  rw [← mul_div_assoc, ← Real.rpow_add_one hz.ne', show (-γ : ℝ) + 1 = 1 - γ by ring, crraUtility]
  field_simp

/-- The e-form of the marginal utility identity. -/
private theorem rpow_marginal_e {γ z y0 : ℝ} (hγ1 : γ ≠ 1) (hz : 0 < z) (_hy0 : y0 ≠ 0)
    {e : ℝ} (he : e = z / y0) :
    z ^ (-γ) * e = (1 - γ) * crraUtility γ z / y0 := by
  rw [he]
  exact rpow_marginal hγ1 hz

/-- The wealth-direction derivative of the candidate value function. -/
private theorem hasDerivAt_slice_w (hγ : 1 < γ) {τ : ℝ} (y : Fin 2 → ℝ) (hy0 : 0 < y 0) :
    HasDerivAt (fun s : ℝ ↦ valueSlice κ θ ξ ρ γ r τ (Function.update y 0 (y 0 + s)))
      ((y 0 * Real.exp (r * τ)) ^ (-γ) * Real.exp (r * τ)
        * Real.exp (kimOmbergA κ θ ξ ρ γ τ + kimOmbergB κ θ ξ ρ γ τ * y 1
          + kimOmbergC κ ξ ρ γ τ * y 1 ^ 2 / 2)) 0 := by
  have hz : 0 < y 0 * Real.exp (r * τ) := mul_pos hy0 (Real.exp_pos _)
  have hexp : HasDerivAt (fun s : ℝ ↦ (y 0 + s) * Real.exp (r * τ))
      (Real.exp (r * τ)) 0 := by
    refine (((hasDerivAt_id' 0).add_const (y 0)).mul_const (Real.exp (r * τ))).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem univ_mem fun s _ ↦ by ring) |>.congr_deriv (by ring)
  have hzU : (y 0 + 0) * Real.exp (r * τ) ≠ 0 := by
    rw [add_zero]
    exact mul_ne_zero hy0.ne' (Real.exp_ne_zero _)
  have hU : HasDerivAt (fun s : ℝ ↦ crraUtility γ ((y 0 + s) * Real.exp (r * τ)))
      ((y 0 * Real.exp (r * τ)) ^ (-γ) * Real.exp (r * τ)) 0 := by
    have h := ((hasDerivAt_crraUtility hγ.ne' hzU).comp 0 hexp).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem univ_mem fun s _ ↦ rfl)
    refine h.congr_deriv ?_
    rw [add_zero]
  have hE : HasDerivAt (fun s : ℝ ↦ Real.exp (kimOmbergA κ θ ξ ρ γ τ
      + kimOmbergB κ θ ξ ρ γ τ * y 1 + kimOmbergC κ ξ ρ γ τ * y 1 ^ 2 / 2)) 0 0 :=
    (hasDerivAt_const 0 _).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem univ_mem fun s _ ↦ rfl)
  refine ((hU.mul hE).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem univ_mem fun s _ ↦ by
      simp [valueSlice, Function.update])).congr_deriv ?_
  rw [add_zero]
  ring

/-- The price-of-risk-direction derivative of the candidate value function. -/
private theorem hasDerivAt_slice_x {τ : ℝ} (y : Fin 2 → ℝ) :
    HasDerivAt (fun s : ℝ ↦ valueSlice κ θ ξ ρ γ r τ (Function.update y 1 (y 1 + s)))
      (valueSlice κ θ ξ ρ γ r τ y * (kimOmbergB κ θ ξ ρ γ τ + kimOmbergC κ ξ ρ γ τ * y 1)) 0 := by
  have h1 : HasDerivAt (fun s : ℝ ↦ y 1 + s) 1 0 := by
    refine ((hasDerivAt_id' 0).add_const (y 1)).congr_of_eventuallyEq ?_
    exact Filter.eventuallyEq_of_mem univ_mem fun s _ ↦ add_comm (y 1) s
  have hG : HasDerivAt (fun s : ℝ ↦ kimOmbergA κ θ ξ ρ γ τ + kimOmbergB κ θ ξ ρ γ τ
      * (y 1 + s) + kimOmbergC κ ξ ρ γ τ * (y 1 + s) ^ 2 / 2)
      (kimOmbergB κ θ ξ ρ γ τ + kimOmbergC κ ξ ρ γ τ * y 1) 0 := by
    refine ((((hasDerivAt_const _ (kimOmbergA κ θ ξ ρ γ τ)).add
      (h1.const_mul (kimOmbergB κ θ ξ ρ γ τ))).add
      (((h1.pow 2).const_mul (kimOmbergC κ ξ ρ γ τ)).div_const 2)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem univ_mem fun s _ ↦ rfl)).congr_deriv ?_
    norm_num [Real.rpow_one]
    rw [mul_div_assoc, show ((2 : ℝ) * y 1) / 2 = y 1 from by field_simp]
  have hU : HasDerivAt (fun s : ℝ ↦ crraUtility γ (y 0 * Real.exp (r * τ))) 0 0 :=
    (hasDerivAt_const 0 _).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem univ_mem fun s _ ↦ rfl)
  refine ((hU.mul (hG.exp)).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem univ_mem fun s _ ↦ by
      simp [valueSlice, Function.update])).congr_deriv ?_
  rw [valueSlice]
  ring

/-- The time derivative of the candidate value function: the time-to-horizon derivative
composed with `τ = T − t`. -/
theorem hasLineDerivAt_value_time (hγ : 1 < γ) (hξ : ξ ≠ 0) (hρ : |ρ| ≤ 1) {T : ℝ≥0}
    (p : ℝ × (Fin 2 → ℝ)) (hp : p.1 < (T : ℝ)) (hy0 : 0 < p.2 0) :
    HasLineDerivAt ℝ (value κ θ ξ ρ γ r T) (valueT κ θ ξ ρ γ r T p) p (1, 0) := by
  have hτ0 : 0 < (T : ℝ) - p.1 := by linarith
  have hvs : HasDerivAt (fun s : ℝ ↦ valueSlice κ θ ξ ρ γ r s p.2)
      (sliceDT κ θ ξ ρ γ r ((T : ℝ) - p.1) p.2) ((T : ℝ) - p.1) :=
    hasDerivAt_valueSlice hγ hξ hρ hτ0 p.2 hy0
  have hmin : HasDerivAt (fun s : ℝ ↦ (T : ℝ) - p.1 - s) (-1) 0 := by
    refine (((hasDerivAt_id' 0).neg).add_const ((T : ℝ) - p.1)).congr_of_eventuallyEq ?_
    exact Filter.eventuallyEq_of_mem univ_mem fun s _ ↦ by
      simp only [Pi.neg_apply, sub_eq_add_neg]; ring
  have hd0 := HasDerivAt.scomp_of_eq 0 hvs hmin
    (show ((T : ℝ) - p.1) = ((T : ℝ) - p.1 - 0) from by rw [sub_zero])
  have hd : HasDerivAt (fun s : ℝ ↦ valueSlice κ θ ξ ρ γ r ((T : ℝ) - p.1 - s) p.2)
      (-(sliceDT κ θ ξ ρ γ r ((T : ℝ) - p.1) p.2)) 0 := by
    refine hd0.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem univ_mem fun s _ ↦ rfl) |>.congr_deriv ?_
    ring
  simp only [HasLineDerivAt, value]
  refine hd.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem univ_mem fun s _ ↦ ?_)
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_one,
    smul_zero, add_zero]
  rw [show ((T : ℝ) - (p.1 + s) : ℝ) = ((T : ℝ) - p.1 - s) from by ring]

/-- The wealth-direction line derivative of the value function. -/
theorem hasLineDerivAt_value_w (hγ : 1 < γ) {T : ℝ≥0}
    (p : ℝ × (Fin 2 → ℝ)) (hy0 : 0 < p.2 0) :
    HasLineDerivAt ℝ (value κ θ ξ ρ γ r T) (valueW κ θ ξ ρ γ r T p) p (0, Pi.single 0 1) := by
  have hw := hasDerivAt_slice_w (κ := κ) (θ := θ) (ξ := ξ) (ρ := ρ) (r := r)
      (τ := ((T : ℝ) - p.1)) hγ p.2 hy0
  simp only [HasLineDerivAt, value]
  refine (hw.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem univ_mem fun s _ ↦ ?_)).congr_deriv ?_
  · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      mul_zero, add_zero]
    congr 2
    funext i
    fin_cases i <;> simp [Function.update]
  · have hz : 0 < p.2 0 * Real.exp (r * ((T : ℝ) - p.1)) := mul_pos hy0 (Real.exp_pos _)
    rw [rpow_marginal_e hγ.ne' hz hy0.ne'
      (show Real.exp (r * ((T : ℝ) - p.1))
        = (p.2 0 * Real.exp (r * ((T : ℝ) - p.1))) / p.2 0 from by field_simp), valueW,
      valueSlice]
    field_simp

/-- The price-of-risk-direction line derivative of the value function. -/
theorem hasLineDerivAt_value_x {T : ℝ≥0} (p : ℝ × (Fin 2 → ℝ)) :
    HasLineDerivAt ℝ (value κ θ ξ ρ γ r T) (valueX κ θ ξ ρ γ r T p) p (0, Pi.single 1 1) := by
  have hx := hasDerivAt_slice_x (κ := κ) (θ := θ) (ξ := ξ) (ρ := ρ) (γ := γ) (r := r)
      (τ := ((T : ℝ) - p.1)) p.2
  simp only [HasLineDerivAt, value]
  refine hx.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem univ_mem fun s _ ↦ ?_)
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    mul_zero, add_zero]
  congr 2
  funext i
  fin_cases i <;> simp [Function.update]

/-- The second derivative of the value function in the wealth coordinate, along the wealth
direction. -/
theorem hasLineDerivAt_value_ww (hγ : 1 < γ) {T : ℝ≥0}
    (p : ℝ × (Fin 2 → ℝ)) (hp : p.1 < (T : ℝ)) (hy0 : 0 < p.2 0) :
    HasLineDerivAt ℝ (valueW κ θ ξ ρ γ r T) (valueWW κ θ ξ ρ γ r T p) p (0, Pi.single 0 1) := by
  have hτ0 : 0 < (T : ℝ) - p.1 := by linarith
  have hy0' : 0 + p.2 0 ≠ 0 := by rw [zero_add]; exact hy0.ne'
  have hw := hasDerivAt_slice_w (κ := κ) (θ := θ) (ξ := ξ) (ρ := ρ) (r := r)
    (τ := ((T : ℝ) - p.1)) hγ p.2 hy0
  have hz : 0 < p.2 0 * Real.exp (r * ((T : ℝ) - p.1)) := mul_pos hy0 (Real.exp_pos _)
  simp only [HasLineDerivAt, valueW]
  refine ((((hw.const_mul (1 - γ)).div ((hasDerivAt_id' 0).add_const (p.2 0)) hy0')
    ).congr_of_eventuallyEq (Filter.eventuallyEq_of_mem univ_mem fun s _ ↦ ?_)).congr_deriv ?_
  · have hzero : p.2 0 + s * ((Pi.single (0 : Fin 2) 1 : Fin 2 → ℝ) 0) = s + p.2 0 := by
      simp [add_comm]
    have hvec : p.2 + s • Pi.single (0 : Fin 2) 1 = Function.update p.2 0 (p.2 0 + s) := by
      funext i
      fin_cases i <;> simp [Function.update]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_zero,
      add_zero, Pi.add_apply, Pi.smul_apply]
    rw [hzero, hvec]
    rfl
  · have hupd : valueSlice κ θ ξ ρ γ r ((T : ℝ) - p.1) (Function.update p.2 0 (p.2 0))
      = valueSlice κ θ ξ ρ γ r ((T : ℝ) - p.1) p.2 := by
      simp [valueSlice]
    rw [add_zero, hupd, valueWW, valueSlice, rpow_marginal_e hγ.ne' hz hy0.ne'
      (show Real.exp (r * ((T : ℝ) - p.1))
        = (p.2 0 * Real.exp (r * ((T : ℝ) - p.1))) / p.2 0 from by field_simp)]
    have hy0'' : p.2 0 ≠ 0 := hy0.ne'
    field_simp
    ring

/-- The mixed line derivative: the wealth coefficient varies in the price-of-risk direction. -/
theorem hasLineDerivAt_value_wx {T : ℝ≥0} (p : ℝ × (Fin 2 → ℝ)) :
    HasLineDerivAt ℝ (valueW κ θ ξ ρ γ r T) (valueWX κ θ ξ ρ γ r T p) p (0, Pi.single 1 1) := by
  have hx := hasDerivAt_slice_x (κ := κ) (θ := θ) (ξ := ξ) (ρ := ρ) (γ := γ) (r := r)
    (τ := ((T : ℝ) - p.1)) p.2
  simp only [HasLineDerivAt, valueW]
  refine (((hx.const_mul (1 - γ)).div_const (p.2 0)).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem univ_mem fun s _ ↦ ?_)).congr_deriv ?_
  · have hdens : p.2 0 + s * ((Pi.single (1 : Fin 2) 1 : Fin 2 → ℝ) 0) = p.2 0 := by
      simp
    have hvecx : p.2 + s • Pi.single (1 : Fin 2) 1 = Function.update p.2 1 (p.2 1 + s) := by
      funext i
      fin_cases i <;> simp [Function.update]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_zero,
      add_zero, Pi.add_apply, Pi.smul_apply]
    rw [hdens, hvecx]
  · rw [valueWX, valueW]
    ring

/-- The mixed line derivative: the price-of-risk coefficient varies in the wealth direction. -/
theorem hasLineDerivAt_value_xw (hγ : 1 < γ) {T : ℝ≥0} (p : ℝ × (Fin 2 → ℝ))
    (hy0 : 0 < p.2 0) :
    HasLineDerivAt ℝ (valueX κ θ ξ ρ γ r T) (valueWX κ θ ξ ρ γ r T p) p (0, Pi.single 0 1) := by
  have hw := hasDerivAt_slice_w (κ := κ) (θ := θ) (ξ := ξ) (ρ := ρ) (r := r)
    (τ := ((T : ℝ) - p.1)) hγ p.2 hy0
  have hz : 0 < p.2 0 * Real.exp (r * ((T : ℝ) - p.1)) := mul_pos hy0 (Real.exp_pos _)
  have hc := hw.mul_const (kimOmbergB κ θ ξ ρ γ ((T : ℝ) - p.1)
    + kimOmbergC κ ξ ρ γ ((T : ℝ) - p.1) * p.2 1)
  simp only [HasLineDerivAt, valueX]
  refine (hc.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem univ_mem fun s _ ↦ ?_)).congr_deriv ?_
  · have hdensx : p.2 1 + s * ((Pi.single (0 : Fin 2) 1 : Fin 2 → ℝ) 1) = p.2 1 := by
      simp
    have hvec : p.2 + s • Pi.single (0 : Fin 2) 1 = Function.update p.2 0 (p.2 0 + s) := by
      funext i
      fin_cases i <;> simp [Function.update]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_zero,
      add_zero, Pi.add_apply, Pi.smul_apply]
    rw [hdensx, hvec]
  · rw [valueWX, valueW, valueSlice, rpow_marginal_e hγ.ne' hz hy0.ne'
      (show Real.exp (r * ((T : ℝ) - p.1))
        = (p.2 0 * Real.exp (r * ((T : ℝ) - p.1))) / p.2 0 from by field_simp)]
    ring

/-- The second line derivative in the price-of-risk direction: the product of the slice and
the affine coefficient, both shifting with the state. -/
theorem hasLineDerivAt_value_xx {T : ℝ≥0} (p : ℝ × (Fin 2 → ℝ)) :
    HasLineDerivAt ℝ (valueX κ θ ξ ρ γ r T) (valueXX κ θ ξ ρ γ r T p) p (0, Pi.single 1 1) := by
  have hx := hasDerivAt_slice_x (κ := κ) (θ := θ) (ξ := ξ) (ρ := ρ) (γ := γ) (r := r)
    (τ := ((T : ℝ) - p.1)) p.2
  have h1 : HasDerivAt (fun s : ℝ ↦ p.2 1 + s) 1 0 := by
    refine ((hasDerivAt_id' 0).add_const (p.2 1)).congr_of_eventuallyEq ?_
    exact Filter.eventuallyEq_of_mem univ_mem fun s _ ↦ add_comm (p.2 1) s
  have hB : HasDerivAt (fun s : ℝ ↦ kimOmbergB κ θ ξ ρ γ ((T : ℝ) - p.1)
      + kimOmbergC κ ξ ρ γ ((T : ℝ) - p.1) * (p.2 1 + s))
      (kimOmbergC κ ξ ρ γ ((T : ℝ) - p.1)) 0 := by
    refine (((hasDerivAt_const 0 (kimOmbergB κ θ ξ ρ γ ((T : ℝ) - p.1))).add
      (h1.const_mul (kimOmbergC κ ξ ρ γ ((T : ℝ) - p.1)))).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem univ_mem fun s _ ↦ rfl)).congr_deriv (by ring)
  have hprod := hx.mul hB
  simp only [HasLineDerivAt, valueX]
  refine (hprod.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem univ_mem fun s _ ↦ ?_)).congr_deriv ?_
  · have hdensx : p.2 1 + s * ((Pi.single (1 : Fin 2) 1 : Fin 2 → ℝ) 1) = p.2 1 + s := by
      simp
    have hvecx : p.2 + s • Pi.single (1 : Fin 2) 1 = Function.update p.2 1 (p.2 1 + s) := by
      funext i
      fin_cases i <;> simp [Function.update]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_zero,
      add_zero, Pi.add_apply, Pi.smul_apply, Pi.mul_apply]
    rw [hdensx, hvecx]
  · have hupd1 : valueSlice κ θ ξ ρ γ r ((T : ℝ) - p.1) (Function.update p.2 1 (p.2 1))
      = valueSlice κ θ ξ ρ γ r ((T : ℝ) - p.1) p.2 := by
      simp [valueSlice]
    show (valueSlice κ θ ξ ρ γ r ((T : ℝ) - p.1) p.2 * (kimOmbergB κ θ ξ ρ γ ((T : ℝ) - p.1)
        + kimOmbergC κ ξ ρ γ ((T : ℝ) - p.1) * p.2 1)
        * (kimOmbergB κ θ ξ ρ γ ((T : ℝ) - p.1) + kimOmbergC κ ξ ρ γ ((T : ℝ) - p.1)
          * (p.2 1 + 0))
      + valueSlice κ θ ξ ρ γ r ((T : ℝ) - p.1) (Function.update p.2 1 (p.2 1 + 0))
        * kimOmbergC κ ξ ρ γ ((T : ℝ) - p.1)) = valueXX κ θ ξ ρ γ r T p
    rw [add_zero, hupd1, valueXX, valueSlice]
    ring

/-! ### Continuity of the candidate and its derivatives -/

/-- The domain of the value function at horizon `T`: strictly before the horizon, positive
wealth. -/
def kimDomain (T : ℝ≥0) : Set (ℝ × (Fin 2 → ℝ)) :=
  {p : ℝ × (Fin 2 → ℝ) | p.1 < (T : ℝ) ∧ 0 < p.2 0}

theorem isOpen_kimDomain {T : ℝ≥0} : IsOpen (kimDomain T) :=
  isOpen_lt continuous_fst continuous_const |>.inter
    (isOpen_Ioi.preimage (((continuous_apply 0).comp continuous_snd)))

/-- The candidate value slice, as a function of `(time-to-horizon, state)`, is continuous on
positive times and wealths. -/
private theorem continuousOn_valueSlicePair (hγ : 1 < γ) (hξ : ξ ≠ 0) (hρ : |ρ| ≤ 1) :
    ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) => valueSlice κ θ ξ ρ γ r q.1 q.2)
      ({q : ℝ × (Fin 2 → ℝ) | 0 < q.2 0}) := by
  have hcoord0 : Continuous fun q : ℝ × (Fin 2 → ℝ) => q.2 0 :=
    (continuous_apply 0).comp continuous_snd
  have hcoord1 : Continuous fun q : ℝ × (Fin 2 → ℝ) => q.2 1 :=
    (continuous_apply 1).comp continuous_snd
  have hexp : Continuous fun q : ℝ × (Fin 2 → ℝ) => Real.exp (r * q.1) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_fst)
  have hu : ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) => q.2 0 * Real.exp (r * q.1))
      ({q : ℝ × (Fin 2 → ℝ) | 0 < q.2 0}) := (hcoord0.mul hexp).continuousOn
  have hz : {q : ℝ × (Fin 2 → ℝ) | 0 < q.2 0} ⊆
      (fun q : ℝ × (Fin 2 → ℝ) => q.2 0 * Real.exp (r * q.1)) ⁻¹' {z : ℝ | z ≠ 0} := by
    intro q hq
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hq ⊢
    exact mul_ne_zero (ne_of_gt hq) (Real.exp_ne_zero _)
  have h1 : ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) =>
      crraUtility γ (q.2 0 * Real.exp (r * q.1)))
      ({q : ℝ × (Fin 2 → ℝ) | 0 < q.2 0}) :=
    (continuousOn_crraUtility hγ.ne').comp hu hz
  have hB : ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) => kimOmbergB κ θ ξ ρ γ q.1)
      ({q : ℝ × (Fin 2 → ℝ) | 0 < q.2 0}) :=
    ((continuous_kimOmbergB (κ := κ) (θ := θ) hγ hξ hρ).comp continuous_fst).continuousOn
  have hA : ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) => kimOmbergA κ θ ξ ρ γ q.1)
      ({q : ℝ × (Fin 2 → ℝ) | 0 < q.2 0}) :=
    ((continuous_kimOmbergA (κ := κ) (θ := θ) hγ hξ hρ).comp continuous_fst).continuousOn
  have hC : ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) => kimOmbergC κ ξ ρ γ q.1)
      ({q : ℝ × (Fin 2 → ℝ) | 0 < q.2 0}) :=
    ((continuous_kimOmbergC hγ hξ hρ).comp continuous_fst).continuousOn
  have h2 : ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) =>
      Real.exp (kimOmbergA κ θ ξ ρ γ q.1 + kimOmbergB κ θ ξ ρ γ q.1 * q.2 1
        + kimOmbergC κ ξ ρ γ q.1 * q.2 1 ^ 2 / 2))
      ({q : ℝ × (Fin 2 → ℝ) | 0 < q.2 0}) :=
    Real.continuous_exp.comp_continuousOn
      ((hA.add (hB.mul hcoord1.continuousOn)).add
        ((hC.mul (hcoord1.pow 2).continuousOn).div_const 2))
  exact h1.mul h2

/-- The affine coefficient `B + C·x`, as a function of the pair, is continuous. -/
private theorem continuousOn_tauAffine (hγ : 1 < γ) (hξ : ξ ≠ 0) (hρ : |ρ| ≤ 1) :
    ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) =>
      kimOmbergB κ θ ξ ρ γ q.1 + kimOmbergC κ ξ ρ γ q.1 * q.2 1)
      ({q : ℝ × (Fin 2 → ℝ) | 0 < q.2 0}) := by
  have hcoord1 : Continuous fun q : ℝ × (Fin 2 → ℝ) => q.2 1 :=
    (continuous_apply 1).comp continuous_snd
  have hB : ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) => kimOmbergB κ θ ξ ρ γ q.1)
      ({q : ℝ × (Fin 2 → ℝ) | 0 < q.2 0}) :=
    ((continuous_kimOmbergB (κ := κ) (θ := θ) hγ hξ hρ).comp continuous_fst).continuousOn
  have hC : ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) => kimOmbergC κ ξ ρ γ q.1)
      ({q : ℝ × (Fin 2 → ℝ) | 0 < q.2 0}) :=
    ((continuous_kimOmbergC hγ hξ hρ).comp continuous_fst).continuousOn
  exact hB.add (hC.mul hcoord1.continuousOn)

/-- The time-derivative slice is continuous on the same domain. -/
private theorem continuousOn_sliceDTPair (hγ : 1 < γ) (hξ : ξ ≠ 0) (hρ : |ρ| ≤ 1) :
    ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) => sliceDT κ θ ξ ρ γ r q.1 q.2)
      ({q : ℝ × (Fin 2 → ℝ) | 0 < q.2 0}) := by
  have hcoord1 : Continuous fun q : ℝ × (Fin 2 → ℝ) => q.2 1 :=
    (continuous_apply 1).comp continuous_snd
  have hB : ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) => kimOmbergB κ θ ξ ρ γ q.1)
      ({q : ℝ × (Fin 2 → ℝ) | 0 < q.2 0}) :=
    ((continuous_kimOmbergB (κ := κ) (θ := θ) hγ hξ hρ).comp continuous_fst).continuousOn
  have hC : ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) => kimOmbergC κ ξ ρ γ q.1)
      ({q : ℝ × (Fin 2 → ℝ) | 0 < q.2 0}) :=
    ((continuous_kimOmbergC hγ hξ hρ).comp continuous_fst).continuousOn
  have hR : ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) => kimOmbergRate κ ξ ρ γ q.1)
      ({q : ℝ × (Fin 2 → ℝ) | 0 < q.2 0}) :=
    ((continuous_kimOmbergRate hγ hξ hρ).comp continuous_fst).continuousOn
  have hVs := continuousOn_valueSlicePair (κ := κ) (θ := θ) (ξ := ξ) (ρ := ρ) (γ := γ) (r := r) hγ hξ hρ
  have hB2 := hB.pow 2
  have hC2 := hC.pow 2
  have hA' : ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) =>
      (1 - γ) * ρ ^ 2 * ξ ^ 2 / (2 * γ) * kimOmbergB κ θ ξ ρ γ q.1 ^ 2
        + κ * θ * kimOmbergB κ θ ξ ρ γ q.1
        + ξ ^ 2 / 2 * (kimOmbergC κ ξ ρ γ q.1 + kimOmbergB κ θ ξ ρ γ q.1 ^ 2))
      ({q : ℝ × (Fin 2 → ℝ) | 0 < q.2 0}) :=
    (((continuousOn_const.mul hB2).add (continuousOn_const.mul hB)).add
      ((hC.add hB2).const_mul (ξ ^ 2 / 2 : ℝ)))
  have hB' : ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) =>
      kimOmbergRate κ ξ ρ γ q.1 * kimOmbergB κ θ ξ ρ γ q.1 + κ * θ * kimOmbergC κ ξ ρ γ q.1)
      ({q : ℝ × (Fin 2 → ℝ) | 0 < q.2 0}) :=
    (hR.mul hB).add (continuousOn_const.mul hC)
  have hC' : ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) =>
      riccatiQuad ξ ρ γ * kimOmbergC κ ξ ρ γ q.1 ^ 2
        + 2 * riccatiLin κ ξ ρ γ * kimOmbergC κ ξ ρ γ q.1 + riccatiConst γ)
      ({q : ℝ × (Fin 2 → ℝ) | 0 < q.2 0}) :=
    ((continuousOn_const.mul hC2).add (continuousOn_const.mul hC)).add
      continuousOn_const
  exact hVs.mul ((((continuousOn_const.add hA').add (hB'.mul hcoord1.continuousOn)).add
    ((hC'.mul (hcoord1.pow 2).continuousOn).div_const 2)))

/-- The value function and its four derivative families, as pair functions, are continuous
on positive times and wealths. -/
private theorem continuousOn_pair_bundle (hγ : 1 < γ) (hξ : ξ ≠ 0) (hρ : |ρ| ≤ 1) :
    ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) =>
        (1 - γ) * valueSlice κ θ ξ ρ γ r q.1 q.2 / q.2 0)
      ({q : ℝ × (Fin 2 → ℝ) | 0 < q.2 0}) ∧
    ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) => valueSlice κ θ ξ ρ γ r q.1 q.2
        * (kimOmbergB κ θ ξ ρ γ q.1 + kimOmbergC κ ξ ρ γ q.1 * q.2 1))
      ({q : ℝ × (Fin 2 → ℝ) | 0 < q.2 0}) ∧
    ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) =>
        -(γ * (1 - γ)) * valueSlice κ θ ξ ρ γ r q.1 q.2 / q.2 0 ^ 2)
      ({q : ℝ × (Fin 2 → ℝ) | 0 < q.2 0}) ∧
    ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) =>
        (1 - γ) * valueSlice κ θ ξ ρ γ r q.1 q.2 / q.2 0
        * (kimOmbergB κ θ ξ ρ γ q.1 + kimOmbergC κ ξ ρ γ q.1 * q.2 1))
      ({q : ℝ × (Fin 2 → ℝ) | 0 < q.2 0}) ∧
    ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) => valueSlice κ θ ξ ρ γ r q.1 q.2
        * (kimOmbergC κ ξ ρ γ q.1
          + (kimOmbergB κ θ ξ ρ γ q.1 + kimOmbergC κ ξ ρ γ q.1 * q.2 1) ^ 2))
      ({q : ℝ × (Fin 2 → ℝ) | 0 < q.2 0}) := by
  have hcoord0 : Continuous fun q : ℝ × (Fin 2 → ℝ) => q.2 0 :=
    (continuous_apply 0).comp continuous_snd
  have hne0 : ∀ q ∈ {q : ℝ × (Fin 2 → ℝ) | 0 < q.2 0}, q.2 0 ≠ 0 :=
    fun q hq => ne_of_gt hq
  have hVs := continuousOn_valueSlicePair (κ := κ) (θ := θ) (ξ := ξ) (ρ := ρ) (γ := γ) (r := r) hγ hξ hρ
  have haff := continuousOn_tauAffine (κ := κ) (θ := θ) (ξ := ξ) (ρ := ρ) (γ := γ) hγ hξ hρ
  have hCq : ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) => kimOmbergC κ ξ ρ γ q.1)
      ({q : ℝ × (Fin 2 → ℝ) | 0 < q.2 0}) :=
    ((continuous_kimOmbergC hγ hξ hρ).comp continuous_fst).continuousOn
  have hD1 : ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) =>
      (1 - γ) * valueSlice κ θ ξ ρ γ r q.1 q.2 / q.2 0)
      ({q : ℝ × (Fin 2 → ℝ) | 0 < q.2 0}) :=
    (hVs.const_mul (1 - γ)).div hcoord0.continuousOn
      (fun x (hx : x ∈ {q : ℝ × (Fin 2 → ℝ) | 0 < q.2 0}) => ne_of_gt hx)
  have hD3 : ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) =>
      -(γ * (1 - γ)) * valueSlice κ θ ξ ρ γ r q.1 q.2 / q.2 0 ^ 2)
      ({q : ℝ × (Fin 2 → ℝ) | 0 < q.2 0}) :=
    (hVs.const_mul (-(γ * (1 - γ)))).div (hcoord0.pow 2).continuousOn
      (fun x (hx : x ∈ {q : ℝ × (Fin 2 → ℝ) | 0 < q.2 0}) =>
        ne_of_gt (pow_pos hx 2))
  have hD5 : ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) => valueSlice κ θ ξ ρ γ r q.1 q.2
      * (kimOmbergC κ ξ ρ γ q.1
        + (kimOmbergB κ θ ξ ρ γ q.1 + kimOmbergC κ ξ ρ γ q.1 * q.2 1) ^ 2))
      ({q : ℝ × (Fin 2 → ℝ) | 0 < q.2 0}) :=
    hVs.mul (hCq.add (haff.pow 2))
  refine ⟨hD1, hVs.mul haff, hD3, hD1.mul haff, hD5⟩

/-- Composition with the `(T - t, state)` map keeps continuity on the state domain. -/
private theorem continuousOn_comp_pair {G : ℝ × (Fin 2 → ℝ) → ℝ}
    (hG : ContinuousOn G {q : ℝ × (Fin 2 → ℝ) | 0 < q.2 0}) (T : ℝ≥0) :
    ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) => G ((T : ℝ) - p.1, p.2))
      {p : ℝ × (Fin 2 → ℝ) | 0 < p.2 0} := by
  have hφ : Continuous fun p : ℝ × (Fin 2 → ℝ) => ((T : ℝ) - p.1, p.2) :=
    continuous_prodMk.2 ⟨continuous_const.sub continuous_fst, continuous_snd⟩
  have hsub : {p : ℝ × (Fin 2 → ℝ) | 0 < p.2 0} ⊆
      (fun p : ℝ × (Fin 2 → ℝ) => ((T : ℝ) - p.1, p.2)) ⁻¹'
        {q : ℝ × (Fin 2 → ℝ) | 0 < q.2 0} := by
    intro p hp
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    exact hp
  exact hG.comp hφ.continuousOn hsub

/-- The candidate value function is of class `C^{1,2}` on the interior domain. -/
private theorem hasC12On_value (hγ : 1 < γ) (hξ : ξ ≠ 0) (hρ : |ρ| ≤ 1) {T : ℝ≥0} :
    HasC12On (value κ θ ξ ρ γ r T) (valueT κ θ ξ ρ γ r T)
      ![valueW κ θ ξ ρ γ r T, valueX κ θ ξ ρ γ r T]
      ![![valueWW κ θ ξ ρ γ r T, valueWX κ θ ξ ρ γ r T],
        ![valueWX κ θ ξ ρ γ r T, valueXX κ θ ξ ρ γ r T]] (kimDomain T) := by
  have hvs := continuousOn_comp_pair (continuousOn_valueSlicePair (κ := κ) (θ := θ) (ξ := ξ) (ρ := ρ) (γ := γ) (r := r) hγ hξ hρ) T
  have hdt := continuousOn_comp_pair ((continuousOn_sliceDTPair (κ := κ) (θ := θ) (ξ := ξ) (ρ := ρ) (γ := γ) (r := r) hγ hξ hρ).const_mul (-1)) T
  obtain ⟨hW₀, hX₀, hWW₀, hWX₀, hXX₀⟩ := continuousOn_pair_bundle (κ := κ) (θ := θ)
    (ξ := ξ) (ρ := ρ) (γ := γ) (r := r) hγ hξ hρ
  have hW := continuousOn_comp_pair hW₀ T
  have hX := continuousOn_comp_pair hX₀ T
  have hWW := continuousOn_comp_pair hWW₀ T
  have hWX := continuousOn_comp_pair hWX₀ T
  have hXX := continuousOn_comp_pair hXX₀ T
  have hproj0 : ![valueW κ θ ξ ρ γ r T, valueX κ θ ξ ρ γ r T] 0
      = valueW κ θ ξ ρ γ r T := rfl
  have hproj1 : ![valueW κ θ ξ ρ γ r T, valueX κ θ ξ ρ γ r T] 1
      = valueX κ θ ξ ρ γ r T := rfl
  have hsubdk : kimDomain T ⊆ {p : ℝ × (Fin 2 → ℝ) | 0 < p.2 0} := by
    intro p hp
    exact hp.2
  refine ⟨fun p hp ↦ ?_, fun i p hp ↦ ?_, fun i k p hp ↦ ?_,
    (hvs.mono hsubdk).congr fun p _ ↦ rfl,
    (hdt.mono hsubdk).congr fun p _ ↦ (by simp only [valueT]; ring : valueT κ θ ξ ρ γ r T p
      = -1 * sliceDT κ θ ξ ρ γ r ((T : ℝ) - p.1) p.2), fun i ↦ ?_, fun i k ↦ ?_⟩
  · have hpm : p ∈ kimDomain T := (isOpen_kimDomain (T := T)).interior_eq ▸ hp
    exact hasLineDerivAt_value_time hγ hξ hρ p hpm.1 hpm.2
  · have hpm : p ∈ kimDomain T := (isOpen_kimDomain (T := T)).interior_eq ▸ hp
    fin_cases i
    · exact hasLineDerivAt_value_w hγ p hpm.2
    · exact hasLineDerivAt_value_x p
  · have hpm : p ∈ kimDomain T := (isOpen_kimDomain (T := T)).interior_eq ▸ hp
    fin_cases i <;> fin_cases k
    · exact hasLineDerivAt_value_ww hγ p hpm.1 hpm.2
    · exact hasLineDerivAt_value_wx p
    · exact hasLineDerivAt_value_xw hγ p hpm.2
    · exact hasLineDerivAt_value_xx p
  · fin_cases i
    · exact (hW.mono hsubdk).congr fun p _ ↦ rfl
    · exact (hX.mono hsubdk).congr fun p _ ↦ rfl
  · fin_cases i <;> fin_cases k
    · exact (hWW.mono hsubdk).congr fun p _ ↦ rfl
    · exact (hWX.mono hsubdk).congr fun p _ ↦ rfl
    · exact (hWX.mono hsubdk).congr fun p _ ↦ rfl
    · exact (hXX.mono hsubdk).congr fun p _ ↦ rfl

/-- The candidate slice is negative on positive wealths: CRRA utility with `γ > 1` is negative. -/
private theorem valueSlice_neg (hγ : 1 < γ) {τ : ℝ} (y : Fin 2 → ℝ) (hy0 : 0 < y 0) :
    valueSlice κ θ ξ ρ γ r τ y < 0 := by
  rw [valueSlice]
  have hz : 0 < y 0 * Real.exp (r * τ) := mul_pos hy0 (Real.exp_pos _)
  have hp : 0 < (y 0 * Real.exp (r * τ)) ^ (1 - γ) := Real.rpow_pos_of_pos hz _
  have hneg : (y 0 * Real.exp (r * τ)) ^ (1 - γ) / (1 - γ) < 0 :=
    div_neg_of_pos_of_neg hp (by linarith)
  exact mul_neg_of_neg_of_pos hneg (Real.exp_pos _)

/-! ### The Kim-Omberg problem and its Hamilton-Jacobi-Bellman gap -/

/-- The Kim-Omberg investment problem with a mean-reverting price of risk: the wealth holds `a`
dollars in the stock, whose excess return is `σ x`, and the price of risk `x` follows an
Ornstein-Uhlenbeck process. -/
def kimOmbergProblem (κ θ ξ ρ γ r σ : ℝ) (T : ℝ≥0) :
    ControlProblem (Fin 2) (Fin 2) ℝ where
  drift i _ y a := if i = 0 then r * y 0 + a * σ * y 1 else κ * (θ - y 1)
  noise i j _ y a :=
    if i = 0 then if j = 0 then a * σ else 0
    else if j = 0 then ξ * ρ else ξ * Real.sqrt (1 - ρ ^ 2)
  running _ _ _ := 0
  payoff _ y := crraUtility γ (y 0)
  domain := {y | 0 < y 0}
  states := {y | 0 < y 0}
  horizon := T
  isOpen_domain := isOpen_lt continuous_const (continuous_apply 0)
  domain_subset := subset_rfl
  measurable_drift i := by fun_prop
  measurable_noise i j := by fun_prop
  measurable_running := measurable_const
  measurable_payoff := (measurable_crraUtility γ).comp
    ((measurable_pi_apply 0).comp measurable_snd)

/-- The Hamilton-Jacobi-Bellman gap of the candidate is a completed square: it vanishes exactly
at the optimal dollar investment `a = wealth · (x + ρξ(B + C·x))/(γσ)`. -/
theorem kimOmberg_gap (hγ : 1 < γ) (hρ : |ρ| ≤ 1) (hσ : σ ≠ 0) {T : ℝ≥0}
    (t : ℝ≥0) (y : Fin 2 → ℝ) (hy : 0 < y 0) (a : ℝ) :
    (kimOmbergProblem κ θ ξ ρ γ r σ T).gap (valueT κ θ ξ ρ γ r T)
      ![valueW κ θ ξ ρ γ r T, valueX κ θ ξ ρ γ r T]
      ![![valueWW κ θ ξ ρ γ r T, valueWX κ θ ξ ρ γ r T],
        ![valueWX κ θ ξ ρ γ r T, valueXX κ θ ξ ρ γ r T]] t y a
    = valueSlice κ θ ξ ρ γ r ((T : ℝ) - t) y
      * ((1 - γ) * (γ * σ ^ 2 / 2)
        * (a - y 0 * (y 1 + ρ * ξ * (kimOmbergB κ θ ξ ρ γ ((T : ℝ) - t)
            + kimOmbergC κ ξ ρ γ ((T : ℝ) - t) * y 1)) / (γ * σ)) ^ 2) / y 0 ^ 2 := by
  have hsq0 : 0 ≤ 1 - ρ ^ 2 := by
    have := abs_le.1 hρ
    nlinarith
  have hsq2 : (ξ * Real.sqrt (1 - ρ ^ 2)) * (ξ * Real.sqrt (1 - ρ ^ 2))
      = ξ * ξ * (1 - ρ ^ 2) := by
    rw [mul_mul_mul_comm, Real.mul_self_sqrt hsq0]
  simp only [ControlProblem.gap, ControlProblem.hamiltonian, kimOmbergProblem, valueT, sliceDT,
    valueW, valueX, valueWW, valueWX, valueXX, valueSlice, kimOmbergRate, riccatiLin, riccatiQuad,
    riccatiConst, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, reduceIte,
    ite_eq_right (by decide : ¬((1 : Fin 2) = 0)), hsq2]
  generalize hV : crraUtility γ (y 0 * Real.exp (r * ((T : ℝ) - t))) * Real.exp
      (kimOmbergA κ θ ξ ρ γ ((T : ℝ) - t) + kimOmbergB κ θ ξ ρ γ ((T : ℝ) - t) * y 1
        + kimOmbergC κ ξ ρ γ ((T : ℝ) - t) * y 1 ^ 2 / 2) = V
  have hy0 : y 0 ≠ 0 := hy.ne'
  have hγ0 : γ ≠ 0 := by linarith
  have hγσ : γ * σ ≠ 0 := mul_ne_zero (by linarith) hσ
  set B := kimOmbergB κ θ ξ ρ γ ((T : ℝ) - t) with hBdef
  set C := kimOmbergC κ ξ ρ γ ((T : ℝ) - t) with hCdef
  field_simp
  ring

/-- The candidate value function is a classical supersolution of the Kim-Omberg problem: the
Hamilton-Jacobi-Bellman gap is the completed square of `kimOmberg_gap`, and negative value with
negative `1 - γ` makes it nonnegative. -/
theorem isSupersolution_value (hγ : 1 < γ) (hξ : ξ ≠ 0) (hρ : |ρ| ≤ 1) (hσ : σ ≠ 0) {T : ℝ≥0} :
    (kimOmbergProblem κ θ ξ ρ γ r σ T).IsSupersolution (value κ θ ξ ρ γ r T)
      (valueT κ θ ξ ρ γ r T)
      ![valueW κ θ ξ ρ γ r T, valueX κ θ ξ ρ γ r T]
      ![![valueWW κ θ ξ ρ γ r T, valueWX κ θ ξ ρ γ r T],
        ![valueWX κ θ ξ ρ γ r T, valueXX κ θ ξ ρ γ r T]] (kimDomain T) := by
  refine ⟨isOpen_kimDomain, fun t ht x hx ↦ ⟨ht, hx⟩, hasC12On_value hγ hξ hρ, ?_,
    fun t ht x hx a ↦ ?_, fun t ht x hx hcase ↦ ?_⟩
  · have hsubsi : Icc 0 ((T : ℝ)) ×ˢ {y : Fin 2 → ℝ | 0 < y 0} ⊆
        {p : ℝ × (Fin 2 → ℝ) | 0 < p.2 0} := by
      intro p hp
      exact hp.2
    exact ((continuousOn_comp_pair (continuousOn_valueSlicePair (κ := κ) (θ := θ) (ξ := ξ)
      (ρ := ρ) (γ := γ) (r := r) hγ hξ hρ) T).mono hsubsi).congr fun p _ ↦ rfl
  · have hg := kimOmberg_gap (κ := κ) (θ := θ) (ξ := ξ) (ρ := ρ) (γ := γ) (r := r)
      (T := T) hγ hρ hσ t x hx a
    rw [hg]
    have hVneg : valueSlice κ θ ξ ρ γ r ((T : ℝ) - t) x < 0 := valueSlice_neg hγ x hx
    have hgam : 0 ≤ γ * σ ^ 2 / 2 :=
      div_nonneg (mul_nonneg (le_of_lt (by linarith : (0:ℝ) < γ)) (sq_nonneg σ)) (by norm_num)
    have hk : (1 - γ) * (γ * σ ^ 2 / 2)
        * (a - x 0 * (x 1 + ρ * ξ * (kimOmbergB κ θ ξ ρ γ ((T : ℝ) - t)
            + kimOmbergC κ ξ ρ γ ((T : ℝ) - t) * x 1)) / (γ * σ)) ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) hgam) (sq_nonneg _)
    exact div_nonneg (mul_nonneg_of_nonpos_of_nonpos (le_of_lt hVneg) hk) (sq_nonneg _)
  · rcases hcase with htT | hnd
    · obtain ⟨hC0, hB0, hA0⟩ := kimOmbergBA_zero (κ := κ) (θ := θ) hγ hξ hρ
      simp only [kimOmbergProblem, htT, value, valueSlice, sub_self, hC0, hB0, hA0,
        mul_zero, zero_mul, add_zero, zero_div, Real.exp_zero, mul_one, le_refl]
    · exact absurd hx hnd

/-- A downward-opening quadratic in the exponential is bounded above: for `c < 0` the
exponent `c·x²/2 + b·x` is at most `-b²/(2c)`, the completed-square maximum. -/
private theorem exp_quad_le {c : ℝ} (hc : c < 0) (b x : ℝ) :
    Real.exp (c * x ^ 2 / 2 + b * x) ≤ Real.exp (-b ^ 2 / (2 * c)) := by
  have hne : c ≠ 0 := hc.ne
  have h : c * x ^ 2 / 2 + b * x = c / 2 * (x + b / c) ^ 2 - b ^ 2 / (2 * c) := by
    field_simp
    ring
  rw [h, show (-b ^ 2 / (2 * c) : ℝ) = -(b ^ 2 / (2 * c)) from by ring]
  refine Real.exp_le_exp.2 ?_
  have hp : c / 2 * (x + b / c) ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
  linarith [hp]

end MathFinLib.KimOmbergPortfolio
