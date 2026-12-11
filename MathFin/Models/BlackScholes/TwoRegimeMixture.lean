/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFin.Models.BlackScholes.DividendsGreeks
public import MathFin.Models.BlackScholes.Forward
public import MathFin.Models.BlackScholes.ImpliedVolatility
public import MathFin.Models.BlackScholes.StrikeConvexity
public import MathFin.Models.ModelFree.PriceBounds

/-!
# European put under two conditional lognormal volatility regimes

The put engine of QuantLib pull request 3149 (`VolatilitySignalPutEngine`) prices a European put
whose terminal price is lognormal with one of two volatilities. The high-volatility regime has
conditional risk-neutral probability `p`, fixed at the valuation date. Both regimes share the spot
`S`, the discount factor `e^{-rτ}` and the dividend factor `e^{-qτ}`, so both have the forward
`S e^{(r-q)τ}`. The engine computes `(1 - p) · P_low + p · P_high`, each term a Black put.

## Main definitions

* `twoRegimePut K r q σL σH p S τ`: `(1 - p) · bsPDiv K r q σL S τ + p · bsPDiv K r q σH S τ`.
* `twoRegimeCall`: the same weights on `bsVDiv`.

## Main results

* `twoRegimePut_eq_integral`: the price is `e^{-rτ}` times the mixture of the two regime
  expectations of `(K − S_τ)⁺`, each under its own drift `r − q − σ²/2`.
* `twoRegime_expected_terminal`: under those drifts the mixture mean of `S_τ` is the single
  forward `S e^{(r-q)τ}`, for every `p`.
* `twoRegimePut_parity`: `P = C − S e^{-qτ} + K e^{-rτ}` for the mixture call `C`.
* `twoRegimePut_strike_convexOn`: convex in the strike on `(0, ∞)` for `p ∈ [0, 1]`.
* `twoRegimePut_affine_p`, `twoRegimePut_monotone_p`: affine in `p`, nondecreasing in `p` when
  `σL ≤ σH`.
* `twoRegimePut_between`, `twoRegimePut_nonneg`, `twoRegimePut_le_strikeDisc`,
  `le_twoRegimePut`: the price lies between the two regime puts and in the no-arbitrage band
  `max(K e^{-rτ} − S e^{-qτ}, 0) ≤ P ≤ K e^{-rτ}`.
* `twoRegimePut_zero`, `twoRegimePut_one`, `twoRegimePut_equal_vols`: the limiting cases.

Each statement is a composition of the existing single-regime results (`bsP_strike_convexOn`,
`bsV_strictMonoOn_sigma`, `bsPDiv_eq_bsVDiv`, `integral_bsTerminal_eq_forward`, `bs_put_formula`,
the `PriceBounds` bounds). The file records the specification the engine implements; it makes no
claim about the engine's code.

## References

* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], 11.4 (dividend-yield forward),
  16.6 (put-call parity)
* QuantLib pull request 3149, `ql/experimental/volatility/volatilitysignalputengine.cpp`

## Tags

two-regime mixture, volatility regimes, Black put, put-call parity, strike convexity,
MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFin

open MeasureTheory ProbabilityTheory Real

/-- The engine's put value: with probability `1 - p` the low-volatility Black put, with
probability `p` the high-volatility one, both on the spot `S`, strike `K`, rate `r`, dividend
yield `q` and maturity `τ`. -/
noncomputable def twoRegimePut (K r q σL σH p S τ : ℝ) : ℝ :=
  (1 - p) * bsPDiv K r q σL S τ + p * bsPDiv K r q σH S τ

/-- The call with the same two-regime weights. -/
noncomputable def twoRegimeCall (K r q σL σH p S τ : ℝ) : ℝ :=
  (1 - p) * bsVDiv K r q σL S τ + p * bsVDiv K r q σH S τ

/-! ### Regime puts: discount factor identity and bounds -/

private lemma exp_dividend_mul_carry (r q τ : ℝ) :
    Real.exp (-(q * τ)) * Real.exp (-((r - q) * τ)) = Real.exp (-(r * τ)) := by
  rw [← Real.exp_add]; congr 1; ring

/-- A regime put is nonnegative. -/
lemma bsPDiv_nonneg_of_pos {S K r q σ τ : ℝ} (hS : 0 < S) (hK : 0 < K) (hσ : 0 < σ)
    (hτ : 0 < τ) : 0 ≤ bsPDiv K r q σ S τ :=
  mul_nonneg (Real.exp_pos _).le
    (bsP_nonneg (Q := gaussianReal 0 1) (Z := id) ⟨hS, hK, hσ, hτ, HasLaw.id⟩)

/-- A regime put is at most the discounted strike. -/
lemma bsPDiv_le_strikeDisc {S K r q σ τ : ℝ} (hS : 0 ≤ S) (hK : 0 ≤ K) :
    bsPDiv K r q σ S τ ≤ K * Real.exp (-(r * τ)) := by
  have h := mul_le_mul_of_nonneg_left (bsP_le_K_disc K (r - q) σ S τ hS hK)
    (Real.exp_pos (-(q * τ))).le
  calc bsPDiv K r q σ S τ ≤ _ := h
    _ = K * Real.exp (-(r * τ)) := by rw [← exp_dividend_mul_carry r q τ]; ring

/-- A regime put is at least the discounted forward intrinsic value. -/
lemma bsPDiv_ge_intrinsic {S K r q σ τ : ℝ} (hS : 0 < S) (hK : 0 < K) (hσ : 0 < σ)
    (hτ : 0 < τ) : K * Real.exp (-(r * τ)) - S * Real.exp (-(q * τ)) ≤ bsPDiv K r q σ S τ := by
  have h := mul_le_mul_of_nonneg_left
    (bsP_ge_intrinsic_no_arb (Q := gaussianReal 0 1) (Z := id)
      (S_0 := S) (K := K) (r := r - q) (σ := σ) (T := τ) ⟨hS, hK, hσ, hτ, HasLaw.id⟩)
    (Real.exp_pos (-(q * τ))).le
  calc K * Real.exp (-(r * τ)) - S * Real.exp (-(q * τ))
      = Real.exp (-(q * τ)) * (K * Real.exp (-((r - q) * τ)) - S) := by
        rw [mul_sub, ← exp_dividend_mul_carry r q τ]; ring
    _ ≤ bsPDiv K r q σ S τ := h

/-- A regime put is nondecreasing in the volatility (positive vega). -/
lemma bsPDiv_monotoneOn_sigma {S K r q τ : ℝ} (hS : 0 < S) (hK : 0 < K) (hτ : 0 < τ)
    {σ₁ σ₂ : ℝ} (h₁ : 0 < σ₁) (h : σ₁ ≤ σ₂) :
    bsPDiv K r q σ₁ S τ ≤ bsPDiv K r q σ₂ S τ := by
  have hV := (bsV_strictMonoOn_sigma (K := K) (r := r - q) (T := τ) hK hτ hS).monotoneOn
    (Set.mem_Ioi.2 h₁) (Set.mem_Ioi.2 (h₁.trans_le h)) h
  unfold bsPDiv
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  rw [bsP_eq_bsV, bsP_eq_bsV]
  linarith

/-- A regime put is convex in the strike on `(0, ∞)`. -/
lemma bsPDiv_strike_convexOn {S r q σ τ : ℝ} (hS : 0 < S) (hσ : 0 < σ) (hτ : 0 < τ) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun K ↦ bsPDiv K r q σ S τ) :=
  ((bsP_strike_convexOn (r := r - q) hS hσ hτ).smul (Real.exp_pos (-(q * τ))).le).congr
    fun K _ ↦ by simp only [smul_eq_mul, bsPDiv]

/-! ### Convex-combination arithmetic -/

private lemma combo_le {a b c p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (ha : a ≤ c) (hb : b ≤ c) :
    (1 - p) * a + p * b ≤ c := by
  nlinarith [mul_nonneg (sub_nonneg.2 hp₁) (sub_nonneg.2 ha), mul_nonneg hp₀ (sub_nonneg.2 hb)]

private lemma le_combo {a b c p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (ha : c ≤ a) (hb : c ≤ b) :
    c ≤ (1 - p) * a + p * b := by
  nlinarith [mul_nonneg (sub_nonneg.2 hp₁) (sub_nonneg.2 ha), mul_nonneg hp₀ (sub_nonneg.2 hb)]

/-! ### The two-regime put -/

/-- **Non-negativity.** -/
theorem twoRegimePut_nonneg {S K r q σL σH p τ : ℝ} (hS : 0 < S) (hK : 0 < K) (hσL : 0 < σL)
    (hσH : 0 < σH) (hτ : 0 < τ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    0 ≤ twoRegimePut K r q σL σH p S τ :=
  le_combo hp₀ hp₁ (bsPDiv_nonneg_of_pos hS hK hσL hτ) (bsPDiv_nonneg_of_pos hS hK hσH hτ)

/-- **Upper bound** `P ≤ K e^{-rτ}`. -/
theorem twoRegimePut_le_strikeDisc {S K r q σL σH p τ : ℝ} (hS : 0 ≤ S) (hK : 0 ≤ K)
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    twoRegimePut K r q σL σH p S τ ≤ K * Real.exp (-(r * τ)) :=
  combo_le hp₀ hp₁ (bsPDiv_le_strikeDisc hS hK) (bsPDiv_le_strikeDisc hS hK)

/-- **Lower bound** `K e^{-rτ} − S e^{-qτ} ≤ P`. -/
theorem le_twoRegimePut {S K r q σL σH p τ : ℝ} (hS : 0 < S) (hK : 0 < K) (hσL : 0 < σL)
    (hσH : 0 < σH) (hτ : 0 < τ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    K * Real.exp (-(r * τ)) - S * Real.exp (-(q * τ)) ≤ twoRegimePut K r q σL σH p S τ :=
  le_combo hp₀ hp₁ (bsPDiv_ge_intrinsic hS hK hσL hτ) (bsPDiv_ge_intrinsic hS hK hσH hτ)

/-- **The price lies between the two regime puts**: with `σL ≤ σH`,
`P_low ≤ P ≤ P_high`. -/
theorem twoRegimePut_between {S K r q σL σH p τ : ℝ} (hS : 0 < S) (hK : 0 < K) (hτ : 0 < τ)
    (hσL : 0 < σL) (hσ : σL ≤ σH) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    bsPDiv K r q σL S τ ≤ twoRegimePut K r q σL σH p S τ ∧
      twoRegimePut K r q σL σH p S τ ≤ bsPDiv K r q σH S τ := by
  have h := sub_nonneg.2 (bsPDiv_monotoneOn_sigma (r := r) (q := q) hS hK hτ hσL hσ)
  unfold twoRegimePut
  constructor <;>
    nlinarith [mul_nonneg hp₀ h, mul_nonneg (sub_nonneg.2 hp₁) h]

/-- **Affine in the mixing probability.** -/
theorem twoRegimePut_affine_p (K r q σL σH S τ p₁ p₂ t : ℝ) :
    twoRegimePut K r q σL σH (t * p₁ + (1 - t) * p₂) S τ =
      t * twoRegimePut K r q σL σH p₁ S τ + (1 - t) * twoRegimePut K r q σL σH p₂ S τ := by
  unfold twoRegimePut; ring

/-- **Nondecreasing in the mixing probability** when `σL ≤ σH`. -/
theorem twoRegimePut_monotone_p {S K r q σL σH τ p₁ p₂ : ℝ} (hS : 0 < S) (hK : 0 < K)
    (hτ : 0 < τ) (hσL : 0 < σL) (hσ : σL ≤ σH) (hp : p₁ ≤ p₂) :
    twoRegimePut K r q σL σH p₁ S τ ≤ twoRegimePut K r q σL σH p₂ S τ := by
  have h := sub_nonneg.2 (bsPDiv_monotoneOn_sigma (r := r) (q := q) hS hK hτ hσL hσ)
  unfold twoRegimePut
  nlinarith [mul_nonneg (sub_nonneg.2 hp) h]

/-- **Convex in the strike** on `(0, ∞)`. -/
theorem twoRegimePut_strike_convexOn {S r q σL σH p τ : ℝ} (hS : 0 < S) (hσL : 0 < σL)
    (hσH : 0 < σH) (hτ : 0 < τ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun K ↦ twoRegimePut K r q σL σH p S τ) :=
  (((bsPDiv_strike_convexOn (r := r) (q := q) hS hσL hτ).smul (sub_nonneg.2 hp₁)).add
    ((bsPDiv_strike_convexOn (r := r) (q := q) hS hσH hτ).smul hp₀)).congr
    fun K _ ↦ by simp only [Pi.add_apply, smul_eq_mul, twoRegimePut]

/-- **Put-call parity for the mixture**: `P = C − S e^{-qτ} + K e^{-rτ}`. -/
theorem twoRegimePut_parity (K r q σL σH p S τ : ℝ) :
    twoRegimePut K r q σL σH p S τ =
      twoRegimeCall K r q σL σH p S τ - S * Real.exp (-(q * τ)) + K * Real.exp (-(r * τ)) := by
  unfold twoRegimePut twoRegimeCall
  rw [bsPDiv_eq_bsVDiv, bsPDiv_eq_bsVDiv]
  ring

/-! ### Limiting cases -/

/-- `p = 0`: the low-volatility Black put. -/
theorem twoRegimePut_zero (K r q σL σH S τ : ℝ) :
    twoRegimePut K r q σL σH 0 S τ = bsPDiv K r q σL S τ := by
  simp [twoRegimePut]

/-- `p = 1`: the high-volatility Black put. -/
theorem twoRegimePut_one (K r q σL σH S τ : ℝ) :
    twoRegimePut K r q σL σH 1 S τ = bsPDiv K r q σH S τ := by
  simp [twoRegimePut]

/-- Equal volatilities: the Black put, for every `p`. -/
theorem twoRegimePut_equal_vols (K r q σ p S τ : ℝ) :
    twoRegimePut K r q σ σ p S τ = bsPDiv K r q σ S τ := by
  unfold twoRegimePut; ring

/-! ### Model level: the price is a discounted mixture expectation, and the forward is shared -/

/-- A regime put is the discounted expectation of `(K − S_τ)⁺` for the lognormal terminal price
with drift `r − q − σ²/2`. -/
lemma bsPDiv_eq_integral {S K r q σ τ : ℝ} (hS : 0 < S) (hK : 0 < K) (hσ : 0 < σ)
    (hτ : 0 < τ) :
    bsPDiv K r q σ S τ = Real.exp (-(r * τ)) *
      ∫ z, max (K - bsTerminal S (r - q) σ τ z) 0 ∂(gaussianReal 0 1) := by
  have h := bs_put_formula (Q := gaussianReal 0 1) (Z := id)
    (S_0 := S) (K := K) (r := r - q) (σ := σ) (T := τ) ⟨hS, hK, hσ, hτ, HasLaw.id⟩
  simp only [id] at h
  rw [integral_const_mul] at h
  have hb : bsP K (r - q) σ S τ = Real.exp (-((r - q) * τ)) *
      ∫ z, max (K - bsTerminal S (r - q) σ τ z) 0 ∂(gaussianReal 0 1) := by
    unfold bsP
    rw [neg_mul] at h
    rw [h]
  unfold bsPDiv
  rw [hb, ← mul_assoc, exp_dividend_mul_carry]

/-- **The engine's formula as a mixture expectation**: the two-regime put is `e^{-rτ}` times
`(1 − p)` of the expected put payoff under the low-volatility lognormal terminal price plus
`p` of the expected put payoff under the high-volatility one. -/
theorem twoRegimePut_eq_integral {S K r q σL σH p τ : ℝ} (hS : 0 < S) (hK : 0 < K)
    (hσL : 0 < σL) (hσH : 0 < σH) (hτ : 0 < τ) :
    twoRegimePut K r q σL σH p S τ = Real.exp (-(r * τ)) *
      ((1 - p) * ∫ z, max (K - bsTerminal S (r - q) σL τ z) 0 ∂(gaussianReal 0 1) +
        p * ∫ z, max (K - bsTerminal S (r - q) σH τ z) 0 ∂(gaussianReal 0 1)) := by
  unfold twoRegimePut
  rw [bsPDiv_eq_integral hS hK hσL hτ, bsPDiv_eq_integral hS hK hσH hτ]
  ring

/-- **Forward consistency.** Each regime has the drift `r − q − σ²/2` of its own volatility, so
the mixture mean of the terminal price is the single forward `S e^{(r-q)τ}` for every
`p`; equivalently the discounted mixture mean is `S e^{-qτ}`. -/
theorem twoRegime_expected_terminal (S r q σL σH p τ : ℝ) (hτ : 0 ≤ τ) :
    (1 - p) * ∫ z, bsTerminal S (r - q) σL τ z ∂(gaussianReal 0 1) +
        p * ∫ z, bsTerminal S (r - q) σH τ z ∂(gaussianReal 0 1) = S * Real.exp ((r - q) * τ) := by
  have hL := integral_bsTerminal_eq_forward S (r - q) σL τ hτ
  have hH := integral_bsTerminal_eq_forward S (r - q) σH τ hτ
  simp only [bsTerminal]
  rw [hL, hH]
  ring

/-- The discounted form of `twoRegime_expected_terminal`. -/
theorem twoRegime_discounted_expected_terminal (S r q σL σH p τ : ℝ) (hτ : 0 ≤ τ) :
    Real.exp (-(r * τ)) * ((1 - p) * ∫ z, bsTerminal S (r - q) σL τ z ∂(gaussianReal 0 1) +
        p * ∫ z, bsTerminal S (r - q) σH τ z ∂(gaussianReal 0 1)) = S * Real.exp (-(q * τ)) := by
  have h : Real.exp (-(r * τ)) * Real.exp ((r - q) * τ) = Real.exp (-(q * τ)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [twoRegime_expected_terminal S r q σL σH p τ hτ]
  linear_combination S * h

end MathFin
