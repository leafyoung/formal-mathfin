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
public import MathFinLib.Probability.Brownian.SDE.OUHermiteBasis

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
(`exists_isStockPriceModel_price_eq_edgeworthCallPrice`) needs the weight to be nonnegative and
the discounted price to have mean `S₀`.

## Main definitions

* `edgeworthWeight`, `edgeworthDensity` — the correction weight and the corrected density.
* `edgeworthDelta`, `edgeworthDtilde` — the drift correction `δ` and the moneyness argument `d̃`.
* `edgeworthCallPrice` — the discounted payoff against the corrected density.
* `edgeworthCallBase`, `edgeworthCallSkewTerm`, `edgeworthCallKurtTerm` — `C`, `A₃`, `A₄`.

## Main results

* `integral_edgeworthDensity_eq_one`, `integral_id_mul_edgeworthDensity`,
  `integral_sq_mul_edgeworthDensity`, `integral_cube_mul_edgeworthDensity`,
  `integral_pow_four_mul_edgeworthDensity` — the density's moments `1, 0, 1, κ₃, κ₄`.
* `edgeworthCallPrice_eq` — the exact three-term decomposition.
* `edgeworthMeanCondition_iff` — the discounted price has mean `S₀` exactly when
  `e^{δσ}·(1 + κ₃σ³/6 + (κ₄−3)σ⁴/24) = 1`.
* `exists_isStockPriceModel_price_eq_edgeworthCallPrice` — where the weight is nonnegative and the
  mean condition holds, a stock-price market whose call price is the integral above.

## References

* [Duan, Gauthier, Sasseville and Simonato (2006)][DuanGauthierSassevilleSimonato2006]: the
  three-term formula. The statements here were read from the 3 February 2004 working-paper
  version, §2.2, equations (9) to (15); the published version was not consulted. That version
  prints `−σ²Φ(d̃)` in equation (11). The integral gives `+σ²Φ(d̃)`, which is what is proved here.
  Nothing is proved about the distance from these prices to those of a GARCH model.

## Tags

Edgeworth expansion, Gram-Charlier density, skewness and kurtosis correction, Black-Scholes,
Hermite polynomials, higher moments, risk-neutral density, MSC 60E05, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Real
open scoped NNReal ENNReal

variable {S_0 K σ : ℝ}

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
(`exists_isStockPriceModel_price_eq_edgeworthCallPrice`). -/
noncomputable def edgeworthDensity (k3 k4 z : ℝ) : ℝ :=
  gaussianPDFReal 0 1 z * edgeworthWeight k3 k4 z

/-- The Edgeworth drift correction `δ = (μ − rT + σ²/2)/σ`: the log-drift correction that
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

/-- The skew correction `A₃ = (1/3!)·S₀·e^{δσ}·σ·((2σ − d̃)·ϕ(d̃) + σ²·Φ(d̃))`. The sign of the
`σ²·Φ(d̃)` term is the one the integral gives (`edgeworthCallPrice_eq`). -/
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
private lemma eval_hermiteReal_three (z : ℝ) :
    Polynomial.eval z (OUSpectral.hermiteReal 3) = z ^ 3 - 3 * z := by
  rw [OUSpectral.hermiteReal_three]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
  ring

private lemma eval_hermiteReal_four (z : ℝ) :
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
private lemma terminal_gt_K_iff {S_0 K μ σ z : ℝ} (hS_0 : 0 < S_0) (hK : 0 < K) (hσ : 0 < σ) :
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
private lemma max_payoff_eq_indicator' {S_0 K μ σ z : ℝ} (hS_0 : 0 < S_0) (hK : 0 < K)
    (hσ : 0 < σ) :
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
private lemma gaussianPDFReal_shift_self (σ d : ℝ) :
    gaussianPDFReal σ 1 (σ - d) = gaussianPDFReal 0 1 d := by
  unfold gaussianPDFReal
  simp only [NNReal.coe_one, mul_one, sub_zero]
  rw [show (σ - d - σ) ^ 2 = d ^ 2 from by ring]

/-! ### Integrability and the base integral -/

/-- A quartic polynomial times a Gaussian density is integrable on `ℝ`: linearity over the
power moments (`integrable_pow_mul_gaussianPDFReal_m_volume`). -/
private lemma integrable_quartic_gaussianPDFReal_m (m c4 c3 c2 c1 c0 : ℝ) :
    Integrable (fun z : ℝ ↦ (c4 * z ^ 4 + c3 * z ^ 3 + c2 * z ^ 2 + c1 * z + c0)
        * gaussianPDFReal m 1 z) volume := by
  have hexp : (fun z : ℝ ↦ (c4 * z ^ 4 + c3 * z ^ 3 + c2 * z ^ 2 + c1 * z + c0)
        * gaussianPDFReal m 1 z)
      = fun z : ℝ ↦ c4 * (z ^ 4 * gaussianPDFReal m 1 z)
        + c3 * (z ^ 3 * gaussianPDFReal m 1 z) + c2 * (z ^ 2 * gaussianPDFReal m 1 z)
        + c1 * (z * gaussianPDFReal m 1 z) + c0 * gaussianPDFReal m 1 z := by
    funext z; ring
  have h := (((((integrable_pow_mul_gaussianPDFReal_m_volume m 4).const_mul c4).add
    ((integrable_pow_mul_gaussianPDFReal_m_volume m 3).const_mul c3)).add
    ((integrable_pow_mul_gaussianPDFReal_m_volume m 2).const_mul c2)).add
    ((integrable_pow_mul_gaussianPDFReal_m_volume m 1).const_mul c1)).add
    ((integrable_gaussianPDFReal m 1).const_mul c0)
  have hcongr : ((((((fun x : ℝ ↦ c4 * (x ^ 4 * gaussianPDFReal m 1 x))
        + fun x : ℝ ↦ c3 * (x ^ 3 * gaussianPDFReal m 1 x))
      + fun x : ℝ ↦ c2 * (x ^ 2 * gaussianPDFReal m 1 x))
    + fun x : ℝ ↦ c1 * (x ^ 1 * gaussianPDFReal m 1 x))
  + fun x : ℝ ↦ c0 * gaussianPDFReal m 1 x))
      =ᵐ[volume] fun z : ℝ ↦ c4 * (z ^ 4 * gaussianPDFReal m 1 z)
        + c3 * (z ^ 3 * gaussianPDFReal m 1 z) + c2 * (z ^ 2 * gaussianPDFReal m 1 z)
        + c1 * (z * gaussianPDFReal m 1 z) + c0 * gaussianPDFReal m 1 z := by
    filter_upwards with z
    simp only [Pi.add_apply, pow_one]
  rw [hexp]
  exact h.congr hcongr

/-- The strike-weight conversion `K·ϕ(d̃ − σ) = S₀·e^{μ+σ²/2}·ϕ(d̃)`: the exponential factor
`e^{σ·d̃} = (S₀/K)·e^{μ+σ²}` from the definition of `d̃` absorbs the strike, and is what makes
the strike piece of every correction integral collapse into the asset piece. -/
private lemma strike_pdf_convert (hS_0 : 0 < S_0) (hK : 0 < K) (hσ : 0 < σ) (μ : ℝ) :
    K * gaussianPDFReal 0 1 (edgeworthDtilde S_0 K μ σ - σ)
      = S_0 * Real.exp (μ + σ ^ 2 / 2) * gaussianPDFReal 0 1 (edgeworthDtilde S_0 K μ σ) := by
  set d := edgeworthDtilde S_0 K μ σ with hd
  have hexp : Real.exp (σ * d) = S_0 / K * Real.exp (μ + σ ^ 2) := by
    rw [hd, edgeworthDtilde]
    rw [show σ * ((Real.log (S_0 / K) + μ + σ ^ 2) / σ)
        = Real.log (S_0 / K) + μ + σ ^ 2 from by
        rw [mul_div_cancel₀ (Real.log (S_0 / K) + μ + σ ^ 2) hσ.ne']]
    rw [Real.exp_add, Real.exp_add, Real.exp_log (div_pos hS_0 hK), Real.exp_add]
    ring
  have hsplit : Real.exp (-(d - σ) ^ 2 / 2)
      = Real.exp (-(d ^ 2) / 2) * Real.exp (σ * d - σ ^ 2 / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h1 : K * Real.exp (σ * d) = S_0 * Real.exp (μ + σ ^ 2) := by
    rw [hexp, ← mul_assoc, mul_div_cancel₀ S_0 hK.ne']
  have hKexp : K * Real.exp (σ * d - σ ^ 2 / 2) = S_0 * Real.exp (μ + σ ^ 2 / 2) := by
    rw [show (σ * d - σ ^ 2 / 2) = σ * d + -(σ ^ 2 / 2) from by ring, Real.exp_add,
      ← mul_assoc, h1, mul_assoc, ← Real.exp_add]
    congr 1
    ring_nf
  unfold gaussianPDFReal
  simp only [NNReal.coe_one, mul_one, sub_zero]
  calc K * ((Real.sqrt (2 * π))⁻¹ * rexp (-(d - σ) ^ 2 / 2))
      = (K * rexp (σ * d - σ ^ 2 / 2)) * ((Real.sqrt (2 * π))⁻¹ * rexp (-(d ^ 2) / 2)) := by
        rw [hsplit]; ring
    _ = S_0 * rexp (μ + σ ^ 2 / 2) * ((Real.sqrt (2 * π))⁻¹ * rexp (-(d ^ 2) / 2)) := by
        rw [hKexp]

/-- The base piece of the decomposition: the payoff integrated against the plain standard-normal
density is the Black-Scholes call at rate `μ + σ²/2` and maturity one — `bs_call_formula` at the
mapped parameters — i.e. `S₀·e^{μ+σ²/2}·Φ(d̃) − K·Φ(d̃−σ)`. -/
private lemma baseIntegral_eq (hS_0 : 0 < S_0) (hK : 0 < K) (hσ : 0 < σ) (μ : ℝ) :
    ∫ z : ℝ, max (S_0 * Real.exp (μ + σ * z) - K) 0 * gaussianPDFReal 0 1 z
      = S_0 * Real.exp (μ + σ ^ 2 / 2) * Phi (edgeworthDtilde S_0 K μ σ)
        - K * Phi (edgeworthDtilde S_0 K μ σ - σ) := by
  have hd1 : bsd1 S_0 K (μ + σ ^ 2 / 2) σ 1 = edgeworthDtilde S_0 K μ σ := by
    unfold bsd1 edgeworthDtilde
    rw [Real.sqrt_one, mul_one]
    ring
  have hd2 : bsd2 S_0 K (μ + σ ^ 2 / 2) σ 1 = edgeworthDtilde S_0 K μ σ - σ := by
    rw [bsd2, hd1]
    rw [show σ * Real.sqrt (1 : ℝ) = σ from by rw [Real.sqrt_one, mul_one]]
  have hterm : bsTerminal S_0 (μ + σ ^ 2 / 2) σ 1 = fun z : ℝ ↦ S_0 * Real.exp (μ + σ * z) := by
    funext z
    rw [bsTerminal, show ((μ + σ ^ 2 / 2 - σ ^ 2 / 2) * 1 + σ * Real.sqrt 1 * z)
        = μ + σ * z from by rw [Real.sqrt_one]; ring]
  have h := bs_call_formula (Q := gaussianReal 0 1) (S_0 := S_0) (K := K)
    (r := μ + σ ^ 2 / 2) (σ := σ) (T := 1) (Z := fun z : ℝ ↦ z)
    ⟨⟨hS_0, hσ, one_pos, HasLaw.id⟩, hK⟩
  rw [hterm] at h
  simp only [mul_one] at h
  rw [integral_gaussianReal_eq_integral_smul (μ := 0) (v := 1) one_ne_zero] at h
  simp only [smul_eq_mul] at h
  rw [hd1, hd2] at h
  have hfun : (fun z : ℝ ↦ gaussianPDFReal 0 1 z * (Real.exp (-(μ + σ ^ 2 / 2))
        * max (S_0 * Real.exp (μ + σ * z) - K) 0))
      = fun z : ℝ ↦ Real.exp (-(μ + σ ^ 2 / 2))
        * (max (S_0 * Real.exp (μ + σ * z) - K) 0 * gaussianPDFReal 0 1 z) := by
    funext z; ring
  rw [hfun, integral_const_mul] at h
  have hA0 : Real.exp (μ + σ ^ 2 / 2) * Real.exp (-(μ + σ ^ 2 / 2)) = 1 := by
    have h := Real.exp_add (μ + σ ^ 2 / 2) (-(μ + σ ^ 2 / 2))
    rw [show ((μ + σ ^ 2 / 2) + -(μ + σ ^ 2 / 2)) = 0 from by ring] at h
    rw [← h, Real.exp_zero]
  calc ∫ z : ℝ, max (S_0 * Real.exp (μ + σ * z) - K) 0 * gaussianPDFReal 0 1 z
      = Real.exp (μ + σ ^ 2 / 2) * (Real.exp (-(μ + σ ^ 2 / 2))
          * (∫ z : ℝ, max (S_0 * Real.exp (μ + σ * z) - K) 0 * gaussianPDFReal 0 1 z)) := by
        rw [← mul_assoc, hA0, one_mul]
    _ = Real.exp (μ + σ ^ 2 / 2) * (S_0 * Phi (edgeworthDtilde S_0 K μ σ)
          - K * Real.exp (-(μ + σ ^ 2 / 2)) * Phi (edgeworthDtilde S_0 K μ σ - σ)) := by
        rw [h]
    _ = S_0 * Real.exp (μ + σ ^ 2 / 2) * Phi (edgeworthDtilde S_0 K μ σ)
          - K * Phi (edgeworthDtilde S_0 K μ σ - σ) := by
        rw [mul_sub]
        simp only [mul_assoc, mul_left_comm, mul_comm, hA0, mul_one]

/-! ### Standard-normal partial moments of the Hermite polynomials -/

/-- `∫_(a,∞) z³·ϕ(z) dz = (a²+2)·ϕ(a)` — the centered third partial moment at mean zero. -/
private lemma integral_cube_mul_gaussianPDFReal_Ioi (a : ℝ) :
    ∫ z in Set.Ioi a, z ^ 3 * gaussianPDFReal 0 1 z
      = (a ^ 2 + 2) * gaussianPDFReal 0 1 a := by
  have heq : (fun z : ℝ ↦ (z - 0) ^ 3 * gaussianPDFReal 0 1 z)
      = fun z : ℝ ↦ z ^ 3 * gaussianPDFReal 0 1 z := by
    funext z; simp
  rw [← heq, integral_sub_id_cube_mul_gaussianPDFReal_m_Ioi 0 a]
  simp

/-- `∫_(a,∞) z⁴·ϕ(z) dz = (a³+3a)·ϕ(a) + 3·Φ(−a)` — the centered fourth partial moment at
mean zero. -/
private lemma integral_pow_four_mul_gaussianPDFReal_Ioi (a : ℝ) :
    ∫ z in Set.Ioi a, z ^ 4 * gaussianPDFReal 0 1 z
      = (a ^ 3 + 3 * a) * gaussianPDFReal 0 1 a + 3 * Phi (-a) := by
  have heq : (fun z : ℝ ↦ (z - 0) ^ 4 * gaussianPDFReal 0 1 z)
      = fun z : ℝ ↦ z ^ 4 * gaussianPDFReal 0 1 z := by
    funext z; simp
  rw [← heq, integral_sub_id_pow_four_mul_gaussianPDFReal_m_Ioi 0 a]
  simp

/-- `∫_(a,∞) z²·ϕ(z) dz = a·ϕ(a) + Φ(−a)` — the centered second partial moment at mean zero,
in the tail form. -/
private lemma integral_sq_mul_gaussianPDFReal_Ioi_tail (a : ℝ) :
    ∫ z in Set.Ioi a, z ^ 2 * gaussianPDFReal 0 1 z
      = a * gaussianPDFReal 0 1 a + Phi (-a) := by
  rw [integral_sq_mul_gaussianPDFReal_Ioi, Phi_neg]
  ring

/-- Partial moment of `He₃` against the standard normal: `∫_(a,∞) (z³−3z)·ϕ(z) dz = (a²−1)·ϕ(a)`
(the centered third partial moment at mean zero minus three times the first). -/
private lemma integral_he3_gaussianPDFReal_Ioi (a : ℝ) :
    ∫ z in Set.Ioi a, (z ^ 3 - 3 * z) * gaussianPDFReal 0 1 z
      = (a ^ 2 - 1) * gaussianPDFReal 0 1 a := by
  have hfun : (fun z : ℝ ↦ (z ^ 3 - 3 * z) * gaussianPDFReal 0 1 z)
      = fun z : ℝ ↦ z ^ 3 * gaussianPDFReal 0 1 z - 3 * (z * gaussianPDFReal 0 1 z) := by
    funext z; ring
  have hint2 : IntegrableOn (fun z : ℝ ↦ 3 * (z * gaussianPDFReal 0 1 z)) (Set.Ioi a) volume := by
    have h1 : (fun z : ℝ ↦ 3 * (z * gaussianPDFReal 0 1 z))
        = fun z : ℝ ↦ 3 * (z ^ 1 * gaussianPDFReal 0 1 z) := by
      funext z; rw [pow_one]
    rw [h1]
    exact ((integrable_pow_mul_gaussianPDFReal_m_volume 0 1).const_mul 3).integrableOn
  rw [hfun, integral_sub
    ((integrable_pow_mul_gaussianPDFReal_m_volume 0 3).integrableOn) hint2,
    integral_cube_mul_gaussianPDFReal_Ioi, integral_const_mul,
    integral_id_mul_gaussianPDFReal_Ioi]
  ring

/-- Partial moment of `He₄` against the standard normal: `∫_(a,∞) (z⁴−6z²+3)·ϕ(z) dz
= (a³−3a)·ϕ(a)` — the fourth partial moment at mean zero, with the `Φ(−a)` terms cancelling. -/
private lemma integral_he4_gaussianPDFReal_Ioi (a : ℝ) :
    ∫ z in Set.Ioi a, (z ^ 4 - 6 * z ^ 2 + 3) * gaussianPDFReal 0 1 z
      = (a ^ 3 - 3 * a) * gaussianPDFReal 0 1 a := by
  have hfun : (fun z : ℝ ↦ (z ^ 4 - 6 * z ^ 2 + 3) * gaussianPDFReal 0 1 z)
      = fun z : ℝ ↦ z ^ 4 * gaussianPDFReal 0 1 z
        - (6 * (z ^ 2 * gaussianPDFReal 0 1 z) - 3 * gaussianPDFReal 0 1 z) := by
    funext z; ring
  have hint1 : IntegrableOn (fun z : ℝ ↦ z ^ 4 * gaussianPDFReal 0 1 z) (Set.Ioi a) volume :=
    (integrable_pow_mul_gaussianPDFReal_m_volume 0 4).integrableOn
  have hintq : IntegrableOn (fun z : ℝ ↦ 6 * (z ^ 2 * gaussianPDFReal 0 1 z)
      - 3 * gaussianPDFReal 0 1 z) (Set.Ioi a) volume := by
    have h2 : (fun z : ℝ ↦ 6 * (z ^ 2 * gaussianPDFReal 0 1 z) - 3 * gaussianPDFReal 0 1 z)
        = fun z : ℝ ↦ (6 * z ^ 2 - 3) * gaussianPDFReal 0 1 z := by
      funext z; ring
    have h3 : (fun z : ℝ ↦ (6 * z ^ 2 - 3) * gaussianPDFReal 0 1 z)
        = fun z : ℝ ↦ (0 * z ^ 4 + 0 * z ^ 3 + 6 * z ^ 2 + 0 * z + -3)
            * gaussianPDFReal 0 1 z := by
      funext z; ring
    rw [h2, h3]
    exact (integrable_quartic_gaussianPDFReal_m 0 0 0 6 0 (-3)).integrableOn
  have hintsq : IntegrableOn (fun z : ℝ ↦ 6 * (z ^ 2 * gaussianPDFReal 0 1 z)) (Set.Ioi a) volume :=
    ((integrable_pow_mul_gaussianPDFReal_m_volume 0 2).const_mul 6).integrableOn
  have hintc : IntegrableOn (fun z : ℝ ↦ 3 * gaussianPDFReal 0 1 z) (Set.Ioi a) volume :=
    ((integrable_gaussianPDFReal 0 1).const_mul 3).integrableOn
  rw [hfun, integral_sub hint1 hintq, integral_sub hintsq hintc,
    integral_pow_four_mul_gaussianPDFReal_Ioi, integral_const_mul,
    integral_sq_mul_gaussianPDFReal_Ioi_tail, integral_const_mul,
    integral_gaussianPDFReal_m_Ioi]
  ring_nf

/-! ### Completion-of-square weighted partial moments -/

/-- The completion-of-square weighted partial moment of `He₃`: with the square completed
`e^{σz}·ϕ(z) = e^{σ²/2}·ϕ(σ,1,z)`, the integral over `(a, ∞)` is a sum of centered partial
moments of `N(σ,1)` (`GaussianPartialMoments`). -/
private lemma integral_exp_he3_gaussianPDFReal_Ioi (a σ : ℝ) :
    ∫ z in Set.Ioi a, Real.exp (σ * z) * ((z ^ 3 - 3 * z) * gaussianPDFReal 0 1 z)
      = Real.exp (σ ^ 2 / 2) * (((a - σ) ^ 2 + 3 * σ * (a - σ) + 3 * σ ^ 2 - 1)
          * gaussianPDFReal σ 1 a + σ ^ 3 * Phi (σ - a)) := by
  have hint1 : IntegrableOn (fun z : ℝ ↦ (z - σ) ^ 3 * gaussianPDFReal σ 1 z)
      (Set.Ioi a) volume := by
    have hq : (fun z : ℝ ↦ (z - σ) ^ 3 * gaussianPDFReal σ 1 z)
        = fun z : ℝ ↦ (0 * z ^ 4 + 1 * z ^ 3 + (-3 * σ) * z ^ 2 + (3 * σ ^ 2) * z + (-σ ^ 3))
            * gaussianPDFReal σ 1 z := by
      funext z; ring
    rw [hq]
    exact (integrable_quartic_gaussianPDFReal_m σ 0 1 (-3 * σ) (3 * σ ^ 2) (-σ ^ 3)).integrableOn
  have hint2 : IntegrableOn (fun z : ℝ ↦ 3 * σ * ((z - σ) ^ 2 * gaussianPDFReal σ 1 z))
      (Set.Ioi a) volume := by
    have hq : (fun z : ℝ ↦ 3 * σ * ((z - σ) ^ 2 * gaussianPDFReal σ 1 z))
        = fun z : ℝ ↦ (0 * z ^ 4 + 0 * z ^ 3 + (3 * σ) * z ^ 2 + (-6 * σ ^ 2) * z + (3 * σ ^ 3))
            * gaussianPDFReal σ 1 z := by
      funext z; ring
    rw [hq]
    exact (integrable_quartic_gaussianPDFReal_m σ 0 0 (3 * σ) (-6 * σ ^ 2) (3 * σ ^ 3)).integrableOn
  have hint3 : IntegrableOn (fun z : ℝ ↦ (3 * σ ^ 2 - 3) * ((z - σ) * gaussianPDFReal σ 1 z))
      (Set.Ioi a) volume := by
    have hq : (fun z : ℝ ↦ (3 * σ ^ 2 - 3) * ((z - σ) * gaussianPDFReal σ 1 z))
        = fun z : ℝ ↦ (0 * z ^ 4 + 0 * z ^ 3 + 0 * z ^ 2 + (3 * σ ^ 2 - 3) * z
            + (3 * σ - 3 * σ ^ 3))
            * gaussianPDFReal σ 1 z := by
      funext z; ring
    rw [hq]
    exact (integrable_quartic_gaussianPDFReal_m σ 0 0 0 (3 * σ ^ 2 - 3)
      (3 * σ - 3 * σ ^ 3)).integrableOn
  have hint4 : IntegrableOn (fun z : ℝ ↦ (σ ^ 3 - 3 * σ) * gaussianPDFReal σ 1 z)
      (Set.Ioi a) volume :=
    ((integrable_gaussianPDFReal σ 1).const_mul (σ ^ 3 - 3 * σ)).integrableOn
  have hint12 : IntegrableOn (fun z : ℝ ↦ (z - σ) ^ 3 * gaussianPDFReal σ 1 z
      + 3 * σ * ((z - σ) ^ 2 * gaussianPDFReal σ 1 z)) (Set.Ioi a) volume := hint1.add hint2
  have hint123 : IntegrableOn (fun z : ℝ ↦ ((z - σ) ^ 3 * gaussianPDFReal σ 1 z
      + 3 * σ * ((z - σ) ^ 2 * gaussianPDFReal σ 1 z))
      + (3 * σ ^ 2 - 3) * ((z - σ) * gaussianPDFReal σ 1 z)) (Set.Ioi a) volume := hint12.add hint3
  have hcs : (fun z : ℝ ↦ Real.exp (σ * z) * ((z ^ 3 - 3 * z) * gaussianPDFReal 0 1 z))
      = fun z : ℝ ↦ Real.exp (σ ^ 2 / 2) * ((z ^ 3 - 3 * z) * gaussianPDFReal σ 1 z) := by
    funext z
    rw [show Real.exp (σ * z) * ((z ^ 3 - 3 * z) * gaussianPDFReal 0 1 z)
        = (Real.exp (σ * z) * gaussianPDFReal 0 1 z) * (z ^ 3 - 3 * z) from by ring,
      exp_mul_gaussianPDFReal_zero_one σ z]
    ring
  have hexp : (fun z : ℝ ↦ (z ^ 3 - 3 * z) * gaussianPDFReal σ 1 z)
      = fun z : ℝ ↦ (z - σ) ^ 3 * gaussianPDFReal σ 1 z
        + 3 * σ * ((z - σ) ^ 2 * gaussianPDFReal σ 1 z)
        + (3 * σ ^ 2 - 3) * ((z - σ) * gaussianPDFReal σ 1 z)
        + (σ ^ 3 - 3 * σ) * gaussianPDFReal σ 1 z := by
    funext z; ring
  rw [hcs, integral_const_mul, hexp, integral_add hint123 hint4, integral_add hint12 hint3,
    integral_add hint1 hint2, integral_sub_id_cube_mul_gaussianPDFReal_m_Ioi,
    integral_const_mul, integral_sub_id_sq_mul_gaussianPDFReal_m_Ioi, integral_const_mul,
    integral_sub_id_mul_gaussianPDFReal_Ioi, integral_const_mul, integral_gaussianPDFReal_m_Ioi]
  ring

/-- The completion-of-square weighted partial moment of `He₄`: the same route as `He₃`, with
the centered expansion `He₄(z) = (z−σ)⁴ + 4σ(z−σ)³ + (6σ²−6)(z−σ)² + (4σ³−12σ)(z−σ)
+ σ⁴−6σ²+3`. -/
private lemma integral_exp_he4_gaussianPDFReal_Ioi (a σ : ℝ) :
    ∫ z in Set.Ioi a, Real.exp (σ * z) * ((z ^ 4 - 6 * z ^ 2 + 3) * gaussianPDFReal 0 1 z)
      = Real.exp (σ ^ 2 / 2) * (((a - σ) ^ 3 + 3 * (a - σ) + 4 * σ * ((a - σ) ^ 2 + 2)
          + (6 * σ ^ 2 - 6) * (a - σ) + 4 * σ ^ 3 - 12 * σ) * gaussianPDFReal σ 1 a
        + σ ^ 4 * Phi (σ - a)) := by
  have hint1 : IntegrableOn (fun z : ℝ ↦ (z - σ) ^ 4 * gaussianPDFReal σ 1 z)
      (Set.Ioi a) volume := by
    have hq : (fun z : ℝ ↦ (z - σ) ^ 4 * gaussianPDFReal σ 1 z)
        = fun z : ℝ ↦ (1 * z ^ 4 + (-4 * σ) * z ^ 3 + (6 * σ ^ 2) * z ^ 2
            + (-4 * σ ^ 3) * z + σ ^ 4)
            * gaussianPDFReal σ 1 z := by
      funext z; ring
    rw [hq]
    exact (integrable_quartic_gaussianPDFReal_m σ 1 (-4 * σ) (6 * σ ^ 2) (-4 * σ ^ 3)
      (σ ^ 4)).integrableOn
  have hint2 : IntegrableOn (fun z : ℝ ↦ 4 * σ * ((z - σ) ^ 3 * gaussianPDFReal σ 1 z))
      (Set.Ioi a) volume := by
    have hq : (fun z : ℝ ↦ 4 * σ * ((z - σ) ^ 3 * gaussianPDFReal σ 1 z))
        = fun z : ℝ ↦ (0 * z ^ 4 + (4 * σ) * z ^ 3 + (-12 * σ ^ 2) * z ^ 2 + (12 * σ ^ 3) * z
            + (-4 * σ ^ 4)) * gaussianPDFReal σ 1 z := by
      funext z; ring
    rw [hq]
    exact (integrable_quartic_gaussianPDFReal_m σ 0 (4 * σ) (-12 * σ ^ 2) (12 * σ ^ 3)
      (-4 * σ ^ 4)).integrableOn
  have hint3 : IntegrableOn (fun z : ℝ ↦ (6 * σ ^ 2 - 6)
      * ((z - σ) ^ 2 * gaussianPDFReal σ 1 z)) (Set.Ioi a) volume := by
    have hq : (fun z : ℝ ↦ (6 * σ ^ 2 - 6) * ((z - σ) ^ 2 * gaussianPDFReal σ 1 z))
        = fun z : ℝ ↦ (0 * z ^ 4 + 0 * z ^ 3 + (6 * σ ^ 2 - 6) * z ^ 2 + (-12 * σ ^ 3 + 12 * σ) * z
            + (6 * σ ^ 4 - 6 * σ ^ 2)) * gaussianPDFReal σ 1 z := by
      funext z; ring
    rw [hq]
    exact (integrable_quartic_gaussianPDFReal_m σ 0 0 (6 * σ ^ 2 - 6)
      (-12 * σ ^ 3 + 12 * σ) (6 * σ ^ 4 - 6 * σ ^ 2)).integrableOn
  have hint4 : IntegrableOn (fun z : ℝ ↦ (4 * σ ^ 3 - 12 * σ)
      * ((z - σ) * gaussianPDFReal σ 1 z)) (Set.Ioi a) volume := by
    have hq : (fun z : ℝ ↦ (4 * σ ^ 3 - 12 * σ) * ((z - σ) * gaussianPDFReal σ 1 z))
        = fun z : ℝ ↦ (0 * z ^ 4 + 0 * z ^ 3 + 0 * z ^ 2 + (4 * σ ^ 3 - 12 * σ) * z
            + (-4 * σ ^ 4 + 12 * σ ^ 2)) * gaussianPDFReal σ 1 z := by
      funext z; ring
    rw [hq]
    exact (integrable_quartic_gaussianPDFReal_m σ 0 0 0 (4 * σ ^ 3 - 12 * σ)
      (-4 * σ ^ 4 + 12 * σ ^ 2)).integrableOn
  have hint5 : IntegrableOn (fun z : ℝ ↦ (σ ^ 4 - 6 * σ ^ 2 + 3) * gaussianPDFReal σ 1 z)
      (Set.Ioi a) volume :=
    ((integrable_gaussianPDFReal σ 1).const_mul (σ ^ 4 - 6 * σ ^ 2 + 3)).integrableOn
  have hint12 : IntegrableOn (fun z : ℝ ↦ (z - σ) ^ 4 * gaussianPDFReal σ 1 z
      + 4 * σ * ((z - σ) ^ 3 * gaussianPDFReal σ 1 z)) (Set.Ioi a) volume := hint1.add hint2
  have hint123 : IntegrableOn (fun z : ℝ ↦ ((z - σ) ^ 4 * gaussianPDFReal σ 1 z
      + 4 * σ * ((z - σ) ^ 3 * gaussianPDFReal σ 1 z))
      + (6 * σ ^ 2 - 6) * ((z - σ) ^ 2 * gaussianPDFReal σ 1 z)) (Set.Ioi a) volume :=
    hint12.add hint3
  have hint1234 : IntegrableOn (fun z : ℝ ↦ (((z - σ) ^ 4 * gaussianPDFReal σ 1 z
      + 4 * σ * ((z - σ) ^ 3 * gaussianPDFReal σ 1 z))
      + (6 * σ ^ 2 - 6) * ((z - σ) ^ 2 * gaussianPDFReal σ 1 z))
      + (4 * σ ^ 3 - 12 * σ) * ((z - σ) * gaussianPDFReal σ 1 z)) (Set.Ioi a) volume :=
    hint123.add hint4
  have hcs : (fun z : ℝ ↦ Real.exp (σ * z) * ((z ^ 4 - 6 * z ^ 2 + 3) * gaussianPDFReal 0 1 z))
      = fun z : ℝ ↦ Real.exp (σ ^ 2 / 2) * ((z ^ 4 - 6 * z ^ 2 + 3) * gaussianPDFReal σ 1 z) := by
    funext z
    rw [show Real.exp (σ * z) * ((z ^ 4 - 6 * z ^ 2 + 3) * gaussianPDFReal 0 1 z)
        = (Real.exp (σ * z) * gaussianPDFReal 0 1 z) * (z ^ 4 - 6 * z ^ 2 + 3) from by ring,
      exp_mul_gaussianPDFReal_zero_one σ z]
    ring
  have hexp : (fun z : ℝ ↦ (z ^ 4 - 6 * z ^ 2 + 3) * gaussianPDFReal σ 1 z)
      = fun z : ℝ ↦ (z - σ) ^ 4 * gaussianPDFReal σ 1 z
        + 4 * σ * ((z - σ) ^ 3 * gaussianPDFReal σ 1 z)
        + (6 * σ ^ 2 - 6) * ((z - σ) ^ 2 * gaussianPDFReal σ 1 z)
        + (4 * σ ^ 3 - 12 * σ) * ((z - σ) * gaussianPDFReal σ 1 z)
        + (σ ^ 4 - 6 * σ ^ 2 + 3) * gaussianPDFReal σ 1 z := by
    funext z; ring
  rw [hcs, integral_const_mul, hexp, integral_add hint1234 hint5, integral_add hint123 hint4,
    integral_add hint12 hint3, integral_add hint1 hint2,
    integral_sub_id_pow_four_mul_gaussianPDFReal_m_Ioi, integral_const_mul,
    integral_sub_id_cube_mul_gaussianPDFReal_m_Ioi, integral_const_mul,
    integral_sub_id_sq_mul_gaussianPDFReal_m_Ioi, integral_const_mul,
    integral_sub_id_mul_gaussianPDFReal_Ioi, integral_const_mul, integral_gaussianPDFReal_m_Ioi]
  ring

/-! ### The correction-integral closed forms -/

/-- The skew-weighted payoff integral: the `κ₃`-piece of the decomposition integrates to
`S₀·e^{μ+σ²/2}·σ·((2σ−d̃)·ϕ(d̃) + σ²·Φ(d̃))` — the asset piece from the shifted partial
moments (`integral_exp_he3_gaussianPDFReal_Ioi`), the strike piece through
`strike_pdf_convert`, and the polynomial collapse `d̃²−3σd̃+3σ²−1−((σ−d̃)²−1) = σ(2σ−d̃)`. -/
private lemma skewIntegral_eq (hS_0 : 0 < S_0) (hK : 0 < K) (hσ : 0 < σ) (μ : ℝ) :
    ∫ z in Set.Ioi (σ - edgeworthDtilde S_0 K μ σ),
        (S_0 * Real.exp (μ + σ * z) - K) * ((z ^ 3 - 3 * z) * gaussianPDFReal 0 1 z)
      = S_0 * Real.exp (μ + σ ^ 2 / 2) * σ
          * ((2 * σ - edgeworthDtilde S_0 K μ σ)
              * gaussianPDFReal 0 1 (edgeworthDtilde S_0 K μ σ)
            + σ ^ 2 * Phi (edgeworthDtilde S_0 K μ σ)) := by
  set d := edgeworthDtilde S_0 K μ σ with hd
  have hcomb2 : Real.exp μ * Real.exp (σ ^ 2 / 2) = Real.exp (μ + σ ^ 2 / 2) := by
    rw [← Real.exp_add]
  have hintAfull : Integrable (fun z : ℝ ↦ Real.exp (σ * z)
      * ((z ^ 3 - 3 * z) * gaussianPDFReal 0 1 z)) volume := by
    have hcs : (fun z : ℝ ↦ Real.exp (σ * z) * ((z ^ 3 - 3 * z) * gaussianPDFReal 0 1 z))
        = fun z : ℝ ↦ Real.exp (σ ^ 2 / 2) * ((z ^ 3 - 3 * z) * gaussianPDFReal σ 1 z) := by
      funext z
      rw [show Real.exp (σ * z) * ((z ^ 3 - 3 * z) * gaussianPDFReal 0 1 z)
          = (Real.exp (σ * z) * gaussianPDFReal 0 1 z) * (z ^ 3 - 3 * z) from by ring,
        exp_mul_gaussianPDFReal_zero_one σ z]
      ring
    have hsq : (fun z : ℝ ↦ Real.exp (σ ^ 2 / 2) * ((z ^ 3 - 3 * z) * gaussianPDFReal σ 1 z))
        = fun z : ℝ ↦ Real.exp (σ ^ 2 / 2)
            * ((0 * z ^ 4 + 1 * z ^ 3 + 0 * z ^ 2 + (-3) * z + 0) * gaussianPDFReal σ 1 z) := by
      funext z; ring
    rw [hcs, hsq]
    exact ((integrable_quartic_gaussianPDFReal_m σ 0 1 0 (-3) 0).const_mul
      (Real.exp (σ ^ 2 / 2)))
  have hintAfull' : Integrable (fun z : ℝ ↦ S_0 * Real.exp μ * (Real.exp (σ * z)
      * ((z ^ 3 - 3 * z) * gaussianPDFReal 0 1 z))) volume :=
    (hintAfull.const_mul (S_0 * Real.exp μ))
  have hintA : IntegrableOn (fun z : ℝ ↦ Real.exp (σ * z)
      * ((z ^ 3 - 3 * z) * gaussianPDFReal 0 1 z)) (Set.Ioi (σ - d)) volume :=
    hintAfull.integrableOn
  have hintA' : IntegrableOn (fun z : ℝ ↦ S_0 * Real.exp μ * (Real.exp (σ * z)
      * ((z ^ 3 - 3 * z) * gaussianPDFReal 0 1 z))) (Set.Ioi (σ - d)) volume :=
    hintAfull'.integrableOn
  have hintK : IntegrableOn (fun z : ℝ ↦ (z ^ 3 - 3 * z) * gaussianPDFReal 0 1 z)
      (Set.Ioi (σ - d)) volume := by
    have h4 : (fun z : ℝ ↦ (z ^ 3 - 3 * z) * gaussianPDFReal 0 1 z)
        = fun z : ℝ ↦ (0 * z ^ 4 + 1 * z ^ 3 + 0 * z ^ 2 + (-3) * z + 0)
            * gaussianPDFReal 0 1 z := by
      funext z; ring
    rw [h4]
    exact (integrable_quartic_gaussianPDFReal_m 0 0 1 0 (-3) 0).integrableOn
  have hintK' : IntegrableOn (fun z : ℝ ↦ K * ((z ^ 3 - 3 * z) * gaussianPDFReal 0 1 z))
      (Set.Ioi (σ - d)) volume := by
    have h4 : (fun z : ℝ ↦ K * ((z ^ 3 - 3 * z) * gaussianPDFReal 0 1 z))
        = fun z : ℝ ↦ K * ((0 * z ^ 4 + 1 * z ^ 3 + 0 * z ^ 2 + (-3) * z + 0)
            * gaussianPDFReal 0 1 z) := by
      funext z; ring
    rw [h4]
    exact ((integrable_quartic_gaussianPDFReal_m 0 0 1 0 (-3) 0).const_mul K).integrableOn
  have hspl : ∫ z in Set.Ioi (σ - d), (S_0 * Real.exp (μ + σ * z) - K)
      * ((z ^ 3 - 3 * z) * gaussianPDFReal 0 1 z)
      = S_0 * Real.exp μ * (∫ z in Set.Ioi (σ - d), Real.exp (σ * z)
          * ((z ^ 3 - 3 * z) * gaussianPDFReal 0 1 z))
        - K * (∫ z in Set.Ioi (σ - d), (z ^ 3 - 3 * z) * gaussianPDFReal 0 1 z) := by
    have hfun : (fun z : ℝ ↦ (S_0 * Real.exp (μ + σ * z) - K)
          * ((z ^ 3 - 3 * z) * gaussianPDFReal 0 1 z))
        = fun z : ℝ ↦ S_0 * Real.exp μ * (Real.exp (σ * z)
          * ((z ^ 3 - 3 * z) * gaussianPDFReal 0 1 z))
          - K * ((z ^ 3 - 3 * z) * gaussianPDFReal 0 1 z) := by
      funext z
      rw [Real.exp_add]
      ring
    rw [hfun,
      integral_sub (f := fun z : ℝ ↦ S_0 * Real.exp μ * (Real.exp (σ * z)
          * ((z ^ 3 - 3 * z) * gaussianPDFReal 0 1 z)))
        (g := fun z : ℝ ↦ K * ((z ^ 3 - 3 * z) * gaussianPDFReal 0 1 z)) hintA' hintK',
      integral_const_mul (S_0 * Real.exp μ)
        (fun z : ℝ ↦ Real.exp (σ * z) * ((z ^ 3 - 3 * z) * gaussianPDFReal 0 1 z)),
      integral_const_mul K
        (fun z : ℝ ↦ (z ^ 3 - 3 * z) * gaussianPDFReal 0 1 z)]
  rw [hspl]
  rw [integral_exp_he3_gaussianPDFReal_Ioi (σ - d) σ, integral_he3_gaussianPDFReal_Ioi]
  rw [show (σ - d - σ) = -d from by ring]
  rw [gaussianPDFReal_shift_self σ d]
  rw [show (σ - (σ - d)) = d from by ring]
  have hphieven : gaussianPDFReal 0 1 (σ - d) = gaussianPDFReal 0 1 (d - σ) := by
    rw [show (σ - d) = -(d - σ) from by ring, gaussianPDFReal_zero_one_neg]
  have hKφ : K * gaussianPDFReal 0 1 (d - σ)
      = S_0 * Real.exp (μ + σ ^ 2 / 2) * gaussianPDFReal 0 1 d := by
    have hsp := strike_pdf_convert hS_0 hK hσ μ
    rwa [← hd] at hsp
  rw [← hcomb2] at hKφ ⊢
  rw [hphieven]
  linear_combination (-((σ - d) ^ 2 - 1)) * hKφ

/-- The kurtosis-weighted payoff integral: the `κ₄−3`-piece integrates to
`S₀·e^{μ+σ²/2}·σ·((d̃²−1−3σ(d̃−σ))·ϕ(d̃) + σ³·Φ(d̃))` — the same route as the skew piece. -/
private lemma kurtIntegral_eq (hS_0 : 0 < S_0) (hK : 0 < K) (hσ : 0 < σ) (μ : ℝ) :
    ∫ z in Set.Ioi (σ - edgeworthDtilde S_0 K μ σ),
        (S_0 * Real.exp (μ + σ * z) - K) * ((z ^ 4 - 6 * z ^ 2 + 3) * gaussianPDFReal 0 1 z)
      = S_0 * Real.exp (μ + σ ^ 2 / 2) * σ
          * ((edgeworthDtilde S_0 K μ σ ^ 2 - 1 - 3 * σ * (edgeworthDtilde S_0 K μ σ - σ))
              * gaussianPDFReal 0 1 (edgeworthDtilde S_0 K μ σ)
            + σ ^ 3 * Phi (edgeworthDtilde S_0 K μ σ)) := by
  set d := edgeworthDtilde S_0 K μ σ with hd
  have hcomb2 : Real.exp μ * Real.exp (σ ^ 2 / 2) = Real.exp (μ + σ ^ 2 / 2) := by
    rw [← Real.exp_add]
  have hintAfull : Integrable (fun z : ℝ ↦ Real.exp (σ * z)
      * ((z ^ 4 - 6 * z ^ 2 + 3) * gaussianPDFReal 0 1 z)) volume := by
    have hcs : (fun z : ℝ ↦ Real.exp (σ * z) * ((z ^ 4 - 6 * z ^ 2 + 3)
          * gaussianPDFReal 0 1 z))
        = fun z : ℝ ↦ Real.exp (σ ^ 2 / 2) * ((z ^ 4 - 6 * z ^ 2 + 3) * gaussianPDFReal σ 1 z) := by
      funext z
      rw [show Real.exp (σ * z) * ((z ^ 4 - 6 * z ^ 2 + 3) * gaussianPDFReal 0 1 z)
          = (Real.exp (σ * z) * gaussianPDFReal 0 1 z) * (z ^ 4 - 6 * z ^ 2 + 3) from by ring,
        exp_mul_gaussianPDFReal_zero_one σ z]
      ring
    have hsq : (fun z : ℝ ↦ Real.exp (σ ^ 2 / 2) * ((z ^ 4 - 6 * z ^ 2 + 3)
          * gaussianPDFReal σ 1 z))
        = fun z : ℝ ↦ Real.exp (σ ^ 2 / 2)
            * ((1 * z ^ 4 + 0 * z ^ 3 + (-6) * z ^ 2 + 0 * z + 3) * gaussianPDFReal σ 1 z) := by
      funext z; ring
    rw [hcs, hsq]
    exact ((integrable_quartic_gaussianPDFReal_m σ 1 0 (-6) 0 3).const_mul
      (Real.exp (σ ^ 2 / 2)))
  have hintAfull' : Integrable (fun z : ℝ ↦ S_0 * Real.exp μ * (Real.exp (σ * z)
      * ((z ^ 4 - 6 * z ^ 2 + 3) * gaussianPDFReal 0 1 z))) volume :=
    (hintAfull.const_mul (S_0 * Real.exp μ))
  have hintA : IntegrableOn (fun z : ℝ ↦ Real.exp (σ * z)
      * ((z ^ 4 - 6 * z ^ 2 + 3) * gaussianPDFReal 0 1 z)) (Set.Ioi (σ - d)) volume :=
    hintAfull.integrableOn
  have hintA' : IntegrableOn (fun z : ℝ ↦ S_0 * Real.exp μ * (Real.exp (σ * z)
      * ((z ^ 4 - 6 * z ^ 2 + 3) * gaussianPDFReal 0 1 z))) (Set.Ioi (σ - d)) volume :=
    hintAfull'.integrableOn
  have hintK : IntegrableOn (fun z : ℝ ↦ (z ^ 4 - 6 * z ^ 2 + 3) * gaussianPDFReal 0 1 z)
      (Set.Ioi (σ - d)) volume := by
    have h4 : (fun z : ℝ ↦ (z ^ 4 - 6 * z ^ 2 + 3) * gaussianPDFReal 0 1 z)
        = fun z : ℝ ↦ (1 * z ^ 4 + 0 * z ^ 3 + (-6) * z ^ 2 + 0 * z + 3)
            * gaussianPDFReal 0 1 z := by
      funext z; ring
    rw [h4]
    exact (integrable_quartic_gaussianPDFReal_m 0 1 0 (-6) 0 3).integrableOn
  have hintK' : IntegrableOn (fun z : ℝ ↦ K * ((z ^ 4 - 6 * z ^ 2 + 3) * gaussianPDFReal 0 1 z))
      (Set.Ioi (σ - d)) volume := by
    have h4 : (fun z : ℝ ↦ K * ((z ^ 4 - 6 * z ^ 2 + 3) * gaussianPDFReal 0 1 z))
        = fun z : ℝ ↦ K * ((1 * z ^ 4 + 0 * z ^ 3 + (-6) * z ^ 2 + 0 * z + 3)
            * gaussianPDFReal 0 1 z) := by
      funext z; ring
    rw [h4]
    exact ((integrable_quartic_gaussianPDFReal_m 0 1 0 (-6) 0 3).const_mul K).integrableOn
  have hspl : ∫ z in Set.Ioi (σ - d), (S_0 * Real.exp (μ + σ * z) - K)
      * ((z ^ 4 - 6 * z ^ 2 + 3) * gaussianPDFReal 0 1 z)
      = S_0 * Real.exp μ * (∫ z in Set.Ioi (σ - d), Real.exp (σ * z)
          * ((z ^ 4 - 6 * z ^ 2 + 3) * gaussianPDFReal 0 1 z))
        - K * (∫ z in Set.Ioi (σ - d), (z ^ 4 - 6 * z ^ 2 + 3) * gaussianPDFReal 0 1 z) := by
    have hfun : (fun z : ℝ ↦ (S_0 * Real.exp (μ + σ * z) - K)
          * ((z ^ 4 - 6 * z ^ 2 + 3) * gaussianPDFReal 0 1 z))
        = fun z : ℝ ↦ S_0 * Real.exp μ * (Real.exp (σ * z)
          * ((z ^ 4 - 6 * z ^ 2 + 3) * gaussianPDFReal 0 1 z))
          - K * ((z ^ 4 - 6 * z ^ 2 + 3) * gaussianPDFReal 0 1 z) := by
      funext z
      rw [Real.exp_add]
      ring
    rw [hfun,
      integral_sub (f := fun z : ℝ ↦ S_0 * Real.exp μ * (Real.exp (σ * z)
          * ((z ^ 4 - 6 * z ^ 2 + 3) * gaussianPDFReal 0 1 z)))
        (g := fun z : ℝ ↦ K * ((z ^ 4 - 6 * z ^ 2 + 3) * gaussianPDFReal 0 1 z)) hintA' hintK',
      integral_const_mul (S_0 * Real.exp μ)
        (fun z : ℝ ↦ Real.exp (σ * z) * ((z ^ 4 - 6 * z ^ 2 + 3) * gaussianPDFReal 0 1 z)),
      integral_const_mul K
        (fun z : ℝ ↦ (z ^ 4 - 6 * z ^ 2 + 3) * gaussianPDFReal 0 1 z)]
  rw [hspl]
  rw [integral_exp_he4_gaussianPDFReal_Ioi (σ - d) σ, integral_he4_gaussianPDFReal_Ioi]
  rw [show (σ - d - σ) = -d from by ring]
  rw [gaussianPDFReal_shift_self σ d]
  rw [show (σ - (σ - d)) = d from by ring]
  have hphieven : gaussianPDFReal 0 1 (σ - d) = gaussianPDFReal 0 1 (d - σ) := by
    rw [show (σ - d) = -(d - σ) from by ring, gaussianPDFReal_zero_one_neg]
  have hKφ : K * gaussianPDFReal 0 1 (d - σ)
      = S_0 * Real.exp (μ + σ ^ 2 / 2) * gaussianPDFReal 0 1 d := by
    have hsp := strike_pdf_convert hS_0 hK hσ μ
    rwa [← hd] at hsp
  rw [← hcomb2] at hKφ ⊢
  rw [hphieven]
  linear_combination (-((σ - d) ^ 3 - 3 * (σ - d))) * hKφ

/-! ### Gaussian integrals of the weighted polynomials -/

/-- The weight as a polynomial. -/
private noncomputable def weightPoly (k3 k4 : ℝ) : Polynomial ℝ :=
  OUSpectral.hermiteReal 0 + Polynomial.C (k3 / 6) * OUSpectral.hermiteReal 3
    + Polynomial.C ((k4 - 3) / 24) * OUSpectral.hermiteReal 4

private lemma eval_weightPoly (k3 k4 z : ℝ)
    : (weightPoly k3 k4).eval z = edgeworthWeight k3 k4 z := by
  simp [weightPoly, edgeworthWeight, OUSpectral.hermiteReal_zero]

private lemma measurable_edgeworthWeight (k3 k4 : ℝ) : Measurable (edgeworthWeight k3 k4) := by
  rw [← funext (eval_weightPoly k3 k4)]
  exact (weightPoly k3 k4).continuous.measurable

private lemma integrable_eval_mul_gaussianPDFReal (p : Polynomial ℝ) (m : ℝ) :
    Integrable (fun z : ℝ ↦ p.eval z * gaussianPDFReal m 1 z) volume := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => exact (hp.add hq).congr (ae_of_all _ fun z ↦ by simp [add_mul])
  | monomial n a =>
    exact ((integrable_pow_mul_gaussianPDFReal_m_volume m n).const_mul a).congr
      (ae_of_all _ fun z ↦ by simp [mul_assoc])

private lemma integrable_exp_mul_eval_mul_gaussianPDFReal (p : Polynomial ℝ) (σ : ℝ) :
    Integrable (fun z : ℝ ↦ Real.exp (σ * z) * (p.eval z * gaussianPDFReal 0 1 z)) volume :=
  ((integrable_eval_mul_gaussianPDFReal p σ).const_mul (Real.exp (σ ^ 2 / 2))).congr
    (ae_of_all _ fun z ↦ by
      linear_combination -(p.eval z) * exp_mul_gaussianPDFReal_zero_one σ z)

private lemma integral_mul_edgeworthDensity (g : ℝ → ℝ) (k3 k4 : ℝ) :
    ∫ z, g z * edgeworthDensity k3 k4 z
      = ∫ z, g z * edgeworthWeight k3 k4 z ∂gaussianReal 0 1 := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  simp only [edgeworthDensity, smul_eq_mul]
  ring

/-- Orthogonality reads off the Hermite coefficients of the weight. -/
private lemma integral_hermiteReal_mul_edgeworthWeight (n : ℕ) (k3 k4 : ℝ) :
    ∫ z, (OUSpectral.hermiteReal n).eval z * edgeworthWeight k3 k4 z ∂gaussianReal 0 1
      = (if n = 0 then 1 else 0) + (if n = 3 then k3 else 0) + (if n = 4 then k4 - 3 else 0) := by
  have hi (j : ℕ) (c : ℝ) : Integrable (fun z ↦ c *
      ((OUSpectral.hermiteReal n).eval z * (OUSpectral.hermiteReal j).eval z))
      (gaussianReal 0 1) :=
    ((integrable_eval_gaussianReal (OUSpectral.hermiteReal n * OUSpectral.hermiteReal j) 0 1).congr
      (ae_of_all _ fun z ↦ by simp)).const_mul c
  have hfun : (fun z ↦ (OUSpectral.hermiteReal n).eval z * edgeworthWeight k3 k4 z)
      = fun z ↦ 1 * ((OUSpectral.hermiteReal n).eval z * (OUSpectral.hermiteReal 0).eval z)
        + k3 / 6 * ((OUSpectral.hermiteReal n).eval z * (OUSpectral.hermiteReal 3).eval z)
        + (k4 - 3) / 24
          * ((OUSpectral.hermiteReal n).eval z * (OUSpectral.hermiteReal 4).eval z) := by
    funext z
    simp only [edgeworthWeight, OUSpectral.hermiteReal_zero, Polynomial.eval_one]
    ring
  rw [hfun, integral_add, integral_add (hi _ _) (hi _ _), integral_const_mul, integral_const_mul,
    integral_const_mul]
  · simp only [OUSpectral.integral_hermiteReal_mul_hermiteReal]
    split_ifs <;> subst_vars <;> first | omega | norm_num [Nat.factorial]
  · exact (hi _ _).add (hi _ _)
  · exact hi _ _

private lemma integrable_hermiteReal_mul_edgeworthWeight (n : ℕ) (k3 k4 : ℝ) :
    Integrable (fun z ↦ (OUSpectral.hermiteReal n).eval z * edgeworthWeight k3 k4 z)
      (gaussianReal 0 1) :=
  (integrable_eval_gaussianReal (OUSpectral.hermiteReal n * weightPoly k3 k4) 0 1).congr
    (ae_of_all _ fun z ↦ by simp [eval_weightPoly])

private lemma eval_hermiteReal_one (z : ℝ) : (OUSpectral.hermiteReal 1).eval z = z := by
  simp [OUSpectral.hermiteReal_succ, OUSpectral.hermiteReal_zero]

/-! ### The moments of the corrected density -/

/-- The corrected density has total mass one. -/
theorem integral_edgeworthDensity_eq_one (k3 k4 : ℝ) : ∫ z, edgeworthDensity k3 k4 z = 1 := by
  have h := integral_mul_edgeworthDensity (fun _ ↦ 1) k3 k4
  simp only [one_mul] at h
  rw [h]
  simpa [OUSpectral.hermiteReal_zero] using integral_hermiteReal_mul_edgeworthWeight 0 k3 k4

/-- The corrected density has mean zero. -/
theorem integral_id_mul_edgeworthDensity (k3 k4 : ℝ) :
    ∫ z, z * edgeworthDensity k3 k4 z = 0 := by
  rw [integral_mul_edgeworthDensity (fun z ↦ z)]
  simpa [eval_hermiteReal_one] using integral_hermiteReal_mul_edgeworthWeight 1 k3 k4

/-- The corrected density has second moment one, hence variance one. -/
theorem integral_sq_mul_edgeworthDensity (k3 k4 : ℝ) :
    ∫ z, z ^ 2 * edgeworthDensity k3 k4 z = 1 := by
  have hfun : (fun z ↦ z ^ 2 * edgeworthWeight k3 k4 z)
      = fun z ↦ (OUSpectral.hermiteReal 2).eval z * edgeworthWeight k3 k4 z
        + (OUSpectral.hermiteReal 0).eval z * edgeworthWeight k3 k4 z := by
    funext z
    simp only [OUSpectral.hermiteReal_two, OUSpectral.hermiteReal_zero, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one]
    ring
  rw [integral_mul_edgeworthDensity (fun z ↦ z ^ 2), hfun,
    integral_add (integrable_hermiteReal_mul_edgeworthWeight _ _ _)
      (integrable_hermiteReal_mul_edgeworthWeight _ _ _),
    integral_hermiteReal_mul_edgeworthWeight, integral_hermiteReal_mul_edgeworthWeight]
  norm_num

/-- The third moment of the corrected density is `κ₃`. -/
theorem integral_cube_mul_edgeworthDensity (k3 k4 : ℝ) :
    ∫ z, z ^ 3 * edgeworthDensity k3 k4 z = k3 := by
  have hfun : (fun z ↦ z ^ 3 * edgeworthWeight k3 k4 z)
      = fun z ↦ (OUSpectral.hermiteReal 3).eval z * edgeworthWeight k3 k4 z
        + 3 * ((OUSpectral.hermiteReal 1).eval z * edgeworthWeight k3 k4 z) := by
    funext z
    rw [eval_hermiteReal_three, eval_hermiteReal_one]
    ring
  rw [integral_mul_edgeworthDensity (fun z ↦ z ^ 3), hfun,
    integral_add (integrable_hermiteReal_mul_edgeworthWeight _ _ _)
      ((integrable_hermiteReal_mul_edgeworthWeight _ _ _).const_mul _), integral_const_mul,
    integral_hermiteReal_mul_edgeworthWeight, integral_hermiteReal_mul_edgeworthWeight]
  norm_num

/-- The fourth moment of the corrected density is `κ₄`. -/
theorem integral_pow_four_mul_edgeworthDensity (k3 k4 : ℝ) :
    ∫ z, z ^ 4 * edgeworthDensity k3 k4 z = k4 := by
  have hfun : (fun z ↦ z ^ 4 * edgeworthWeight k3 k4 z)
      = fun z ↦ (OUSpectral.hermiteReal 4).eval z * edgeworthWeight k3 k4 z
        + 6 * ((OUSpectral.hermiteReal 2).eval z * edgeworthWeight k3 k4 z)
        + 3 * ((OUSpectral.hermiteReal 0).eval z * edgeworthWeight k3 k4 z) := by
    funext z
    simp only [eval_hermiteReal_four, OUSpectral.hermiteReal_two, OUSpectral.hermiteReal_zero,
      Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one]
    ring
  have h2 := (integrable_hermiteReal_mul_edgeworthWeight 2 k3 k4).const_mul 6
  have h0 := (integrable_hermiteReal_mul_edgeworthWeight 0 k3 k4).const_mul 3
  have h4 := integrable_hermiteReal_mul_edgeworthWeight 4 k3 k4
  rw [integral_mul_edgeworthDensity (fun z ↦ z ^ 4), hfun, integral_add (h4.fun_add h2) h0,
    integral_add h4 h2, integral_const_mul, integral_const_mul,
    integral_hermiteReal_mul_edgeworthWeight, integral_hermiteReal_mul_edgeworthWeight,
    integral_hermiteReal_mul_edgeworthWeight]
  norm_num

/-! ### The three-term decomposition -/

private lemma integrable_payoff_mul (p : Polynomial ℝ) (hS_0 : 0 < S_0) (hK : 0 < K) (hσ : 0 < σ)
    (μ : ℝ) :
    Integrable (fun z ↦ max (S_0 * Real.exp (μ + σ * z) - K) 0
      * (p.eval z * gaussianPDFReal 0 1 z)) volume := by
  have h : Integrable (fun z ↦ (S_0 * Real.exp (μ + σ * z) - K)
      * (p.eval z * gaussianPDFReal 0 1 z)) volume :=
    (((integrable_exp_mul_eval_mul_gaussianPDFReal p σ).const_mul (S_0 * Real.exp μ)).sub
      ((integrable_eval_mul_gaussianPDFReal p 0).const_mul K)).congr
      (ae_of_all _ fun z ↦ by simp only [Pi.sub_apply, Real.exp_add]; ring)
  refine (h.indicator (s := Set.Ioi (σ - edgeworthDtilde S_0 K μ σ)) measurableSet_Ioi).congr
    (ae_of_all _ fun z ↦ ?_)
  simp only [max_payoff_eq_indicator' hS_0 hK hσ]
  exact Set.indicator_mul_left _ _ _

private lemma integral_payoff_mul (f : ℝ → ℝ) (hS_0 : 0 < S_0) (hK : 0 < K) (hσ : 0 < σ) (μ : ℝ) :
    ∫ z, max (S_0 * Real.exp (μ + σ * z) - K) 0 * f z
      = ∫ z in Set.Ioi (σ - edgeworthDtilde S_0 K μ σ), (S_0 * Real.exp (μ + σ * z) - K) * f z := by
  rw [← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  simp only [max_payoff_eq_indicator' hS_0 hK hσ]
  exact (Set.indicator_mul_left (Set.Ioi (σ - edgeworthDtilde S_0 K μ σ))
    (fun z ↦ S_0 * Real.exp (μ + σ * z) - K) f).symm

private lemma exp_discount_mul {μ r σ T : ℝ} (hσ : σ ≠ 0) :
    Real.exp (-r * T) * Real.exp (μ + σ ^ 2 / 2) = Real.exp (edgeworthDelta μ r σ T * σ) := by
  rw [← Real.exp_add, edgeworthDelta, div_mul_cancel₀ _ hσ]
  ring_nf

/-- **The call price under the corrected density** is the Black-Scholes call at the adjusted
moneyness plus a skewness and a kurtosis term, exactly:
`e^{−rT}·∫(S₀e^{μ+σz} − K)⁺ q(z) dz = C + κ₃·A₃ + (κ₄ − 3)·A₄`. The density `q` is signed; no
positivity of the weight is assumed. -/
theorem edgeworthCallPrice_eq (hS_0 : 0 < S_0) (hK : 0 < K) (hσ : 0 < σ) (μ r T k3 k4 : ℝ) :
    edgeworthCallPrice S_0 K μ σ r T k3 k4
      = edgeworthCallBase S_0 K μ σ r T + k3 * edgeworthCallSkewTerm S_0 K μ σ r T
        + (k4 - 3) * edgeworthCallKurtTerm S_0 K μ σ r T := by
  have h0 := integrable_payoff_mul 1 hS_0 hK hσ μ
  have h3 := integrable_payoff_mul (OUSpectral.hermiteReal 3) hS_0 hK hσ μ
  have h4 := integrable_payoff_mul (OUSpectral.hermiteReal 4) hS_0 hK hσ μ
  simp only [Polynomial.eval_one, one_mul, eval_hermiteReal_three, eval_hermiteReal_four]
    at h0 h3 h4
  have hfun : (fun z ↦ max (S_0 * Real.exp (μ + σ * z) - K) 0 * edgeworthDensity k3 k4 z)
      = fun z ↦ max (S_0 * Real.exp (μ + σ * z) - K) 0 * gaussianPDFReal 0 1 z
        + k3 / 6 * (max (S_0 * Real.exp (μ + σ * z) - K) 0
          * ((z ^ 3 - 3 * z) * gaussianPDFReal 0 1 z))
        + (k4 - 3) / 24 * (max (S_0 * Real.exp (μ + σ * z) - K) 0
          * ((z ^ 4 - 6 * z ^ 2 + 3) * gaussianPDFReal 0 1 z)) := by
    funext z
    rw [edgeworthDensity, edgeworthWeight_eq]
    ring
  rw [edgeworthCallPrice, hfun, integral_add (h0.fun_add (h3.const_mul _)) (h4.const_mul _),
    integral_add h0 (h3.const_mul _), integral_const_mul, integral_const_mul,
    baseIntegral_eq hS_0 hK hσ, integral_payoff_mul _ hS_0 hK hσ,
    integral_payoff_mul _ hS_0 hK hσ, skewIntegral_eq hS_0 hK hσ, kurtIntegral_eq hS_0 hK hσ,
    edgeworthCallBase, edgeworthCallSkewTerm, edgeworthCallKurtTerm,
    ← exp_discount_mul (μ := μ) (r := r) (T := T) hσ.ne']
  ring

/-! ### The mean of the discounted price -/

private lemma integral_hermiteReal_const_add (σ : ℝ) (n : ℕ) :
    ∫ y, (OUSpectral.hermiteReal n).eval (σ + y) ∂gaussianReal 0 1 = σ ^ n := by
  induction n with
  | zero => simp [OUSpectral.hermiteReal_zero]
  | succ n ih =>
    have h := OUSpectral.integral_hermiteReal_succ σ 1 1 n
    simp only [one_mul, NNReal.coe_one, one_pow, mul_one, sub_self, zero_mul, add_zero] at h
    rw [h, ih, pow_succ']

private lemma integral_exp_mul_edgeworthDensity (σ k3 k4 : ℝ) :
    ∫ z, Real.exp (σ * z) * edgeworthDensity k3 k4 z
      = Real.exp (σ ^ 2 / 2) * (1 + k3 / 6 * σ ^ 3 + (k4 - 3) / 24 * σ ^ 4) := by
  have hshift : ∫ z, Real.exp (σ * z) * edgeworthDensity k3 k4 z
      = Real.exp (σ ^ 2 / 2) * ∫ z, edgeworthWeight k3 k4 z ∂gaussianReal σ 1 := by
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    simp only [edgeworthDensity, smul_eq_mul]
    linear_combination edgeworthWeight k3 k4 z * exp_mul_gaussianPDFReal_zero_one σ z
  have hmap : gaussianReal σ 1 = (gaussianReal 0 1).map (σ + ·) := by
    rw [gaussianReal_map_const_add, zero_add]
  have hi (n : ℕ) : Integrable (fun y ↦ (OUSpectral.hermiteReal n).eval (σ + y))
      (gaussianReal 0 1) :=
    (integrable_eval_gaussianReal ((OUSpectral.hermiteReal n).comp
      (Polynomial.C σ + Polynomial.X)) 0 1).congr (ae_of_all _ fun z ↦ by simp)
  have hfun : (fun y ↦ edgeworthWeight k3 k4 (σ + y))
      = fun y ↦ (OUSpectral.hermiteReal 0).eval (σ + y)
        + k3 / 6 * (OUSpectral.hermiteReal 3).eval (σ + y)
        + (k4 - 3) / 24 * (OUSpectral.hermiteReal 4).eval (σ + y) := by
    funext y
    simp only [edgeworthWeight, OUSpectral.hermiteReal_zero, Polynomial.eval_one]
  rw [hshift, hmap, integral_map (by fun_prop)
      (measurable_edgeworthWeight k3 k4).aestronglyMeasurable,
    hfun, integral_add ((hi 0).fun_add ((hi 3).const_mul _)) ((hi 4).const_mul _),
    integral_add (hi 0) ((hi 3).const_mul _), integral_const_mul, integral_const_mul,
    integral_hermiteReal_const_add, integral_hermiteReal_const_add,
    integral_hermiteReal_const_add, pow_zero]

/-- **The mean of the discounted terminal price** under the corrected density. -/
theorem integral_discounted_edgeworthTerminal (hσ : σ ≠ 0) (μ r T k3 k4 : ℝ) :
    Real.exp (-r * T) * ∫ z, S_0 * Real.exp (μ + σ * z) * edgeworthDensity k3 k4 z
      = S_0 * (Real.exp (edgeworthDelta μ r σ T * σ)
        * (1 + k3 * σ ^ 3 / 6 + (k4 - 3) * σ ^ 4 / 24)) := by
  have hfun : (fun z ↦ S_0 * Real.exp (μ + σ * z) * edgeworthDensity k3 k4 z)
      = fun z ↦ S_0 * Real.exp μ * (Real.exp (σ * z) * edgeworthDensity k3 k4 z) := by
    funext z
    rw [Real.exp_add]
    ring
  rw [hfun, integral_const_mul, integral_exp_mul_edgeworthDensity,
    ← exp_discount_mul (μ := μ) (r := r) (T := T) hσ, Real.exp_add μ]
  ring

/-- **The mean condition**: the discounted price has mean `S₀` exactly when
`e^{δσ}·(1 + κ₃σ³/6 + (κ₄ − 3)σ⁴/24) = 1`. -/
theorem edgeworthMeanCondition_iff (hS_0 : S_0 ≠ 0) (hσ : σ ≠ 0) (μ r T k3 k4 : ℝ) :
    Real.exp (-r * T) * ∫ z, S_0 * Real.exp (μ + σ * z) * edgeworthDensity k3 k4 z = S_0
      ↔ Real.exp (edgeworthDelta μ r σ T * σ)
          * (1 + k3 * σ ^ 3 / 6 + (k4 - 3) * σ ^ 4 / 24) = 1 := by
  rw [integral_discounted_edgeworthTerminal hσ]
  exact mul_eq_left₀ hS_0

/-! ### The market -/

/-- **The corrected integral is a call price.** Where the weight is nonnegative and the mean
condition holds, there is a stock-price model at the rate `r` starting at `S₀`, whose time-`T`
asset has the law of `S₀·e^{μ+σZ}` for `Z` with the corrected density, and in which the price of
the call struck at `K` is `edgeworthCallPrice`. -/
theorem exists_isStockPriceModel_price_eq_edgeworthCallPrice (hS_0 : 0 < S_0) (hσ : 0 < σ)
    {μ r k3 k4 : ℝ} {T : ℝ≥0} (hT : 0 < T) (hw : ∀ z, 0 ≤ edgeworthWeight k3 k4 z)
    (hmean : Real.exp (edgeworthDelta μ r σ T * σ)
      * (1 + k3 * σ ^ 3 / 6 + (k4 - 3) * σ ^ 4 / 24) = 1) (K : ℝ) :
    ∃ (M : Market Unit (ℝ × ℝ)) (Q : Measure (ℝ × ℝ)),
      M.IsStockPriceModel Q r S_0 ∧
      Q.map (M.asset () T) = ((gaussianReal 0 1).withDensity
        fun z ↦ ENNReal.ofReal (edgeworthWeight k3 k4 z)).map
          (fun z ↦ S_0 * Real.exp (μ + σ * z)) ∧
      M.price Q (Contracts.europeanCall K T) = edgeworthCallPrice S_0 K μ σ r T k3 k4 := by
  set ν := (gaussianReal 0 1).withDensity
    fun z ↦ ENNReal.ofReal (edgeworthWeight k3 k4 z) with hν
  set f : ℝ → ℝ := fun z ↦ S_0 * Real.exp (μ + σ * z) with hf
  have hfm : Measurable f := by fun_prop
  have hwm := measurable_edgeworthWeight k3 k4
  -- integrals against the law of the terminal price are integrals against the signed density
  have hint (g : ℝ → ℝ) (hg : Measurable g) :
      ∫ x, g x ∂ν.map f = ∫ z, g (f z) * edgeworthDensity k3 k4 z := by
    rw [integral_map hfm.aemeasurable hg.aestronglyMeasurable, hν,
      integral_withDensity_eq_integral_toReal_smul hwm.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
      integral_mul_edgeworthDensity (fun z ↦ g (f z))]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    simp only [ENNReal.toReal_ofReal (hw z), smul_eq_mul, mul_comm]
  have hone : ∫ z, edgeworthWeight k3 k4 z ∂gaussianReal 0 1 = 1 := by
    simpa [OUSpectral.hermiteReal_zero] using integral_hermiteReal_mul_edgeworthWeight 0 k3 k4
  have hνprob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    rw [hν, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal _ (ae_of_all _ hw), hone, ENNReal.ofReal_one]
    exact (integrable_eval_gaussianReal (weightPoly k3 k4) 0 1).congr
      (ae_of_all _ (eval_weightPoly k3 k4))
  have : IsProbabilityMeasure (ν.map f) :=
    ⟨by rw [Measure.map_apply hfm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hfint : Integrable (fun x : ℝ ↦ x) (ν.map f) := by
    change Integrable id (ν.map f)
    rw [integrable_map_measure aestronglyMeasurable_id hfm.aemeasurable, hν,
      integrable_withDensity_iff_integrable_smul' hwm.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
      gaussianReal_of_var_ne_zero 0 one_ne_zero,
      integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
        (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)]
    refine ((integrable_exp_mul_eval_mul_gaussianPDFReal (weightPoly k3 k4) σ).const_mul
      (S_0 * Real.exp μ)).congr (ae_of_all _ fun z ↦ ?_)
    simp only [toReal_gaussianPDF, ENNReal.toReal_ofReal (hw z), smul_eq_mul, Function.comp_apply,
      id_eq, eval_weightPoly, hf, Real.exp_add]
    ring
  have hnn : ∀ᵐ x ∂ν.map f, 0 ≤ x :=
    (ae_map_iff hfm.aemeasurable (measurableSet_le measurable_const measurable_id)).2
      (ae_of_all _ fun z ↦ mul_nonneg hS_0.le (Real.exp_pos _).le)
  -- the weight is a nonzero polynomial, so every right tail has positive mass
  have hsupp (L : ℝ) : ν.map f (Set.Ioi L) ≠ 0 := by
    have hp : weightPoly k3 k4 ≠ 0 := fun h ↦ by
      simp [← eval_weightPoly, h] at hone
    have hnull : gaussianReal 0 1 {z | (weightPoly k3 k4).IsRoot z} = 0 := by
      have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
      exact (Polynomial.finite_setOfPred_isRoot hp).measure_zero _
    have htend : Filter.Tendsto f Filter.atTop Filter.atTop := by
      refine Filter.Tendsto.const_mul_atTop hS_0 (Real.tendsto_exp_atTop.comp ?_)
      exact Filter.tendsto_atTop_add_const_left _ _ (Filter.tendsto_id.const_mul_atTop hσ)
    obtain ⟨b, hb⟩ := Filter.eventually_atTop.1 (htend.eventually_gt_atTop L)
    intro h0
    rw [Measure.map_apply hfm measurableSet_Ioi] at h0
    have h1 : ν (Set.Ioi b) = 0 := measure_mono_null (fun z hz ↦ hb z (le_of_lt hz)) h0
    rw [hν, withDensity_apply _ measurableSet_Ioi,
      setLIntegral_eq_zero_iff measurableSet_Ioi hwm.ennreal_ofReal] at h1
    have h2 : gaussianReal 0 1 (Set.Ioi b) = 0 := by
      refine measure_mono_null_ae ?_ hnull
      filter_upwards [h1] with z hz hzb
      have := ENNReal.ofReal_eq_zero.1 (hz hzb)
      exact (eval_weightPoly k3 k4 z).trans (le_antisymm this (hw z))
    have h3 := gaussianReal_absolutelyContinuous' 0 one_ne_zero h2
    simp at h3
  obtain ⟨M, Q, x₀, hM, h0, hlaw⟩ :=
    Market.exists_isStockPriceModel_map_asset_eq (ν.map f) hfint hnn hsupp r hT
  have hx₀ : x₀ = S_0 := by
    have hQ := (hM.isPricingMeasure 0).isProb
    have h1 := hM.price_pay_obs T
    rw [Market.price_pay_obs_eq_integral_map hM.isMoneyMarket, hlaw,
      hint (fun x ↦ x) measurable_id] at h1
    rw [← h1]
    exact (edgeworthMeanCondition_iff hS_0.ne' hσ.ne' μ r T k3 k4).2 hmean
  refine ⟨M, Q, hx₀ ▸ hM, hlaw, ?_⟩
  rw [Market.price_europeanCall_eq_integral_map hM.isMoneyMarket, hlaw,
    hint (fun x ↦ max (x - K) 0) (by fun_prop), edgeworthCallPrice]

end MathFinLib
