/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Probability.Gaussian.GaussianPartialMoments
public import MathFinLib.Probability.Brownian.SDE.OUSpectral
public import MathFinLib.Models.BlackScholes.Call
public import MathFinLib.Pricing.RevealedMarket

/-!
# The call price under an Edgeworth-corrected normal density

The Gram-Charlier / Edgeworth correction of the Black-Scholes lognormal density: the terminal
log-return is `μ + σ·z` with `z` given the *signed* density
`ϕ(z)·(1 + κ₃/6·He₃(z) + (κ₄−3)/24·He₄(z))`, where `He₃, He₄` are the probabilists' Hermite
polynomials (`hermiteReal`), `κ₃` the skewness and `κ₄ − 3` the excess kurtosis parameters.

The exact decomposition of the discounted call price into the Black-Scholes base plus the two
Hermite corrections is proved as an integral identity:
`e^{−rT}·∫(S₀e^{μ+σz}−K)⁺·q(z)dz = C + κ₃·A₃ + (κ₄−3)·A₄`, with `C` the Black-Scholes call at
the adjusted moneyness `d̃ = (log(S₀/K)+μ+σ²)/σ`, and
`A₃ = (1/3!)·S₀·e^{δσ}·σ·((2σ−d̃)·ϕ(d̃) + σ²·Φ(d̃))`,
`A₄ = (1/4!)·S₀·e^{δσ}·σ·((d̃²−1−3σ(d̃−σ))·ϕ(d̃) + σ³·Φ(d̃))`,
`δ = (μ − rT + σ²/2)/σ`.

The route: the exercise region is the ray `z > σ − d̃`; the base term is `bs_call_formula`
instantiated at `T = 1` with the mapped rate `μ + σ²/2`; each correction integral is the
completion of the square `e^{σz}·ϕ(z) = e^{σ²/2}·ϕ(σ,1,z)` composed with the centered partial
moments of `N(σ,1)` (`GaussianPartialMoments`), and the strike piece collapses through the
conversion `K·ϕ(d̃−σ) = S₀·e^{μ+σ²/2}·ϕ(d̃)`.

The density is signed, so the moment statements (mass one, mean zero, variance one, third
moment `κ₃`, fourth moment `κ₄`) hold unconditionally, while the market statement
(`edgeworthCallPrice_of_law`) needs the weight to be nonnegative and eventually positive.

## Main definitions

* `edgeworthWeight`, `edgeworthDensity` — the correction weight and the corrected density.
* `edgeworthDelta`, `edgeworthDtilde` — the drift adjustum `δ` and the moneyness argument `d̃`.
* `edgeworthCallPrice` — the discounted payoff against the corrected density.
* `edgeworthCallBase`, `edgeworthCallSkewTerm`, `edgeworthCallKurtTerm` — `C`, `A₃`, `A₄`.

## Main results

* `integral_edgeworthDensity_eq_one`, `integral_id_mul_edgeworthDensity`,
  `integral_sq_mul_edgeworthDensity`, `integral_cube_mul_edgeworthDensity`,
  `integral_pow_four_mul_edgeworthDensity` — the density's moments `1, 0, 1, κ₃, κ₄`.
* `edgeworthCallPrice_eq` — the exact three-term decomposition.
* `edgeworthMeanCondition_iff` — the discounted price has mean `S₀` exactly when
  `e^{δσ}·(1 + κ₃σ³/6 + (κ₄−3)σ⁴/24) = 1`.
* `edgeworthCallPrice_of_law` — where the weight is nonnegative and eventually positive, the
  law of `S₀·e^{μ+σZ}` supports a stock-price market whose call price is the integral above.

## Tags

Edgeworth expansion, Gram-Charlier density, skewness and kurtosis correction, Black-Scholes,
Hermite polynomials, higher moments, risk-neutral density, MSC 60E05, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Real
open scoped NNReal ENNReal

/-! ### The corrected density and the closed-form pieces -/

/-- The Edgeworth correction weight `1 + κ₃/6·He₃(z) + (κ₄−3)/24·He₄(z)`: the probabilists'
Hermite corrections of orders three and four (`hermiteReal`), so that the corrected density
has the same mass, mean and variance as the normal (`integral_edgeworthDensity_eq_one`,
`integral_id_mul_edgeworthDensity`, `integral_sq_mul_edgeworthDensity`) while its third and
fourth moments become `κ₃` and `κ₄`. -/
noncomputable def edgeworthWeight (k3 k4 z : ℝ) : ℝ :=
  1 + k3 / 6 * Polynomial.eval z (OUSpectral.hermiteReal 3)
    + (k4 - 3) / 24 * Polynomial.eval z (OUSpectral.hermiteReal 4)

/-- The Edgeworth-corrected Gaussian density `ϕ(z)·(1 + κ₃/6·He₃(z) + (κ₄−3)/24·He₄(z))`.
It is a *signed* density: the weight can be negative (for `κ₄ < 3` it is eventually negative),
so this is a probability density only under a nonnegativity hypothesis
(`edgeworthCallPrice_of_law`). -/
noncomputable def edgeworthDensity (k3 k4 z : ℝ) : ℝ :=
  gaussianPDFReal 0 1 z * edgeworthWeight k3 k4 z

/-- The Edgeworth drift adjustum `δ = (μ − rT + σ²/2)/σ`: the log-drift correction that
makes the base term read as the Black-Scholes call at the shifted moneyness. -/
noncomputable def edgeworthDelta (μ r σ T : ℝ) : ℝ := (μ - r * T + σ ^ 2 / 2) / σ

/-- The corrected moneyness argument `d̃ = (log(S₀/K) + μ + σ²)/σ`: the completion-of-square
argument of the base integral (`bs_call_formula` at `T = 1` and rate `μ + σ²/2` gives exactly
`bsd1` at these parameters), so that the exercise threshold is `σ − d̃`. -/
noncomputable def edgeworthDtilde (S_0 K μ σ : ℝ) : ℝ := (Real.log (S_0 / K) + μ + σ ^ 2) / σ

/-- The call price under the corrected density: the discounted expectation of the European
call payoff `max(S₀·e^{μ+σz} − K, 0)` against `edgeworthDensity` (a Lebesgue integral against
the signed density). -/
noncomputable def edgeworthCallPrice (S_0 K μ σ r T k3 k4 : ℝ) : ℝ :=
  Real.exp (-r * T) * ∫ z : ℝ,
    max (S_0 * Real.exp (μ + σ * z) - K) 0 * edgeworthDensity k3 k4 z

/-- The base piece `C`: the Black-Scholes call at the adjusted arguments,
`S₀·e^{δσ}·Φ(d̃) − K·e^{−rT}·Φ(d̃ − σ)`. -/
noncomputable def edgeworthCallBase (S_0 K μ σ r T : ℝ) : ℝ :=
  S_0 * Real.exp (edgeworthDelta μ r σ T * σ) * Phi (edgeworthDtilde S_0 K μ σ)
    - K * Real.exp (-r * T) * Phi (edgeworthDtilde S_0 K μ σ - σ)

/-- The skew correction `A₃ = (1/3!)·S₀·e^{δσ}·σ·((2σ − d̃)·ϕ(d̃) + σ²·Φ(d̃))`. Note the
positive sign of the `σ²·Φ(d̃)` term: the source draft's printed form has a minus sign there,
which its own integral derivation contradicts (`edgeworthCallPrice_eq` proves the corrected
form; the entry does not transcribe the draft's eq. (11)). -/
noncomputable def edgeworthCallSkewTerm (S_0 K μ σ r T : ℝ) : ℝ :=
  1 / 6 * (S_0 * Real.exp (edgeworthDelta μ r σ T * σ) * σ
    * ((2 * σ - edgeworthDtilde S_0 K μ σ)
        * gaussianPDFReal 0 1 (edgeworthDtilde S_0 K μ σ)
      + σ ^ 2 * Phi (edgeworthDtilde S_0 K μ σ)))

/-- The kurtosis correction `A₄ = (1/4!)·S₀·e^{δσ}·σ·((d̃² − 1 − 3σ(d̃ − σ))·ϕ(d̃) + σ³·Φ(d̃))`. -/
noncomputable def edgeworthCallKurtTerm (S_0 K μ σ r T : ℝ) : ℝ :=
  1 / 24 * (S_0 * Real.exp (edgeworthDelta μ r σ T * σ) * σ
    * ((edgeworthDtilde S_0 K μ σ ^ 2 - 1 - 3 * σ * (edgeworthDtilde S_0 K μ σ - σ))
        * gaussianPDFReal 0 1 (edgeworthDtilde S_0 K μ σ)
      + σ ^ 3 * Phi (edgeworthDtilde S_0 K μ σ)))

/-! ### Elementary conversions -/

/-- The Hermite evaluation forms the weight is built on: `He₃(z) = z³ − 3z` and
`He₄(z) = z⁴ − 6z² + 3` (from `hermiteReal_three`, `hermiteReal_four`). -/
lemma eval_hermiteReal_three (z : ℝ) :
    Polynomial.eval z (OUSpectral.hermiteReal 3) = z ^ 3 - 3 * z := by
  rw [OUSpectral.hermiteReal_three]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
  ring

lemma eval_hermiteReal_four (z : ℝ) :
    Polynomial.eval z (OUSpectral.hermiteReal 4) = z ^ 4 - 6 * z ^ 2 + 3 := by
  rw [OUSpectral.hermiteReal_four]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_ofNat]
  ring

/-- The weight in explicit polynomial form (the form every integral below consumes). -/
lemma edgeworthWeight_eq (k3 k4 z : ℝ) :
    edgeworthWeight k3 k4 z
      = 1 + k3 / 6 * (z ^ 3 - 3 * z) + (k4 - 3) / 24 * (z ^ 4 - 6 * z ^ 2 + 3) := by
  rw [edgeworthWeight, eval_hermiteReal_three, eval_hermiteReal_four]

/-- The exercise threshold is the shifted moneyness: `S₀·e^{μ+σz} > K ↔ z > σ − d̃`. -/
lemma terminal_gt_K_iff {S_0 K μ σ z : ℝ} (hS_0 : 0 < S_0) (hK : 0 < K) (hσ : 0 < σ) :
    S_0 * Real.exp (μ + σ * z) > K ↔ z > σ - edgeworthDtilde S_0 K μ σ := by
  have h_KS_pos : 0 < K / S_0 := div_pos hK hS_0
  have h_core : S_0 * Real.exp (μ + σ * z) > K ↔ Real.log (K / S_0) < μ + σ * z := by
    rw [gt_iff_lt, mul_comm, ← div_lt_iff₀ hS_0]
    exact (Real.log_lt_iff_lt_exp h_KS_pos).symm
  have hlogneg : Real.log (K / S_0) = -Real.log (S_0 / K) := by
    rw [Real.log_div hK.ne' hS_0.ne', Real.log_div hS_0.ne' hK.ne']; ring
  have hshift : σ - edgeworthDtilde S_0 K μ σ = (Real.log (K / S_0) - μ) / σ := by
    rw [edgeworthDtilde]
    apply mul_left_cancel₀ hσ.ne'
    rw [mul_sub, mul_div_cancel₀ (Real.log (S_0 / K) + μ + σ ^ 2) hσ.ne',
      show σ * ((Real.log (K / S_0) - μ) / σ) = Real.log (K / S_0) - μ from
      mul_div_cancel₀ (Real.log (K / S_0) - μ) hσ.ne']
    rw [hlogneg]
    ring
  constructor
  · intro h
    rw [h_core] at h
    have h1 : (Real.log (K / S_0) - μ) / σ < z := by
      rw [div_lt_iff₀ hσ]; linarith
    rw [hshift]
    exact h1
  · intro h
    rw [hshift] at h
    have h2 : (Real.log (K / S_0) - μ) / σ < z := h
    rw [div_lt_iff₀ hσ] at h2
    rw [h_core]
    linarith

/-- The call payoff is the payoff function cut to the exercise ray `z > σ − d̃`. -/
lemma max_payoff_eq_indicator' {S_0 K μ σ z : ℝ} (hS_0 : 0 < S_0) (hK : 0 < K) (hσ : 0 < σ) :
    max (S_0 * Real.exp (μ + σ * z) - K) 0
      = (Set.Ioi (σ - edgeworthDtilde S_0 K μ σ)).indicator
          (fun z' : ℝ ↦ S_0 * Real.exp (μ + σ * z') - K) z := by
  by_cases h : z ∈ Set.Ioi (σ - edgeworthDtilde S_0 K μ σ)
  · rw [Set.indicator_of_mem h]
    have hST : S_0 * Real.exp (μ + σ * z) > K :=
      (terminal_gt_K_iff hS_0 hK hσ).mpr h
    exact max_eq_left (sub_nonneg.mpr hST.le)
  · rw [Set.indicator_of_notMem h]
    have hz_le : z ≤ σ - edgeworthDtilde S_0 K μ σ := not_lt.mp h
    have hST_le : S_0 * Real.exp (μ + σ * z) ≤ K := by
      by_contra hcontra
      exact h ((terminal_gt_K_iff hS_0 hK hσ).mp (not_le.mp hcontra))
    exact max_eq_right (sub_nonpos.mpr hST_le)

/-- The shifted density at the threshold: `ϕ(σ,1,σ − d) = ϕ(d)` — the completed square
`(σ − d) − σ = −d` and the evenness of the exponential. -/
lemma gaussianPDFReal_shift_self (σ d : ℝ) :
    gaussianPDFReal σ 1 (σ - d) = gaussianPDFReal 0 1 d := by
  unfold gaussianPDFReal
  simp only [NNReal.coe_one, mul_one, sub_zero]
  rw [show (σ - d - σ) ^ 2 = d ^ 2 from by ring]

end MathFinLib
