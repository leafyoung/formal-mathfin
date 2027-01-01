/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Models.BlackScholes.Market
public import MathFinLib.Models.BlackScholes.PDE
public import MathFinLib.Probability.Gaussian.NormalTail

/-!
# The floating-strike lookback closed form dominates the vanilla call

A floating-strike lookback pays `S_T − m` (the call, `m` the running minimum on `[0, T]`) or
`M − S_T` (the put, `M` the running maximum). With the cost of carry `b = r − q`,
`a₁ = bsd1 S m b σ T` and `a₂ = bsd2 S m b σ T`, the closed form of Goldman, Sosin and Gatto, in the
form given by Haug, is

  `η·[S·e^{−qT}·Φ(ηa₁) − m·e^{−rT}·Φ(ηa₂)
      + S·e^{−rT}·(σ²/2b)·((S/m)^{−2b/σ²}·Φ(η(−a₁ + 2b√T/σ)) − e^{bT}·Φ(−ηa₁))]`,

with `η = 1` for the call and `η = −1` for the put. This file defines it and compares the call with
the vanilla Black–Scholes call struck at the running minimum.

For the call, `b ≠ 0`, `σ, T > 0` and `0 < m ≤ S`, `FloatingLookbackPrice.lean` proves that the
formula is the value of the claim, from the law of the running minimum, and its market price under
every pricing measure when the paths are continuous. For the put it is only a definition here. At
zero carry the formula has a removable singularity, whose limit is not computed.

The formula was transcribed from QuantLib's `AnalyticContinuousFloatingLookbackEngine::A`
(`ql/pricingengines/lookback/analyticcontinuousfloatinglookback.cpp`, commit `c547e0ae6`), which
treats the zero carry separately. The fixed-strike and the partial-time lookbacks have other closed
forms and are not in this file.

## Main definitions

* `lookbackFloatingFormula`: the closed form (`η = 1` call, `η = -1` put).
* `lookbackTiltGap k d`: the function `e^{k²/2 − kd}·Φ(k − d) − Φ(−d)`. With `k = 2b√T/σ` and
  `d = a₁`, the bracket `(S/m)^{−2b/σ²}·Φ(−a₁ + 2b√T/σ) − e^{bT}·Φ(−a₁)` of the formula is `e^{bT}`
  times it. It vanishes at `k = 0` and has the sign of `k`.

## Main results

* `lookbackFloatingCall_ge_bsCallFormula`: without a dividend, for `r ≠ 0`, the closed form of the
  call is at least the Black–Scholes call struck at the running minimum. The comparison is of the
  two formulas: the only term that could break it has the sign of `r`, by the bound
  `neg_mul_Phi_le_gaussianPDFReal` on the normal tail. The payoff comparison
  `lookback_payoff_ge_vanilla` (`Models/BlackScholes/Lookback.lean`) is about a fixed strike and the
  running maximum.
* `lookbackFloatingCall_ge_marketPrice`: the same bound on the market price of that vanilla call
  (`price_europeanCall_eq_bsCallFormula`).

## References

* [M. B. Goldman, H. B. Sosin and M. A. Gatto, *Path dependent options: 'Buy at the low,
  sell at the high'*][GoldmanSosinGatto1979]
* [E. G. Haug, *The Complete Guide to Option Pricing Formulas*][Haug2007], ch. 4,
  'Floating-Strike Lookback Options'

## Tags

lookback option, floating strike, running minimum, running maximum, closed form,
Black–Scholes call, comparison of prices, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib

open Real Filter Topology ProbabilityTheory MeasureTheory
open scoped NNReal

/-- **Floating-strike lookback price**, Haug's cost-of-carry closed form (`b = r − q`),
transcribed from QuantLib's `AnalyticContinuousFloatingLookbackEngine::A`. `η = 1` is the call
(`m` the running minimum), `η = -1` the put (`m` the running maximum). Defined for every `b`; at
`b = 0` the `σ²/(2b)` factor is `0` by Lean's convention (a different value from the true
removable-singularity limit, which this file does not compute). -/
noncomputable def lookbackFloatingFormula (η S m r q σ T : ℝ) : ℝ :=
  η * (S * Real.exp (-q * T) * Phi (η * bsd1 S m (r - q) σ T) -
    m * Real.exp (-r * T) * Phi (η * bsd2 S m (r - q) σ T) +
    S * Real.exp (-r * T) * (σ ^ 2 / (2 * (r - q))) *
      ((S / m) ^ (-(2 * (r - q) / σ ^ 2)) *
          Phi (η * (-bsd1 S m (r - q) σ T + 2 * (r - q) * Real.sqrt T / σ)) -
        Real.exp ((r - q) * T) * Phi (-η * bsd1 S m (r - q) σ T)))

/-! ### The sign of the carry term -/

/-- **The exponential-tilt gap** `h(k, d) = e^{k²/2 − kd}·Φ(k − d) − Φ(−d)`. With `k = 2b√T/σ`
and `d = a₁`, the bracket of the carry term of `lookbackFloatingFormula` is `e^{bT} h(k, d)`. -/
noncomputable def lookbackTiltGap (k d : ℝ) : ℝ :=
  Real.exp (k ^ 2 / 2 - k * d) * Phi (k - d) - Phi (-d)

@[simp] theorem lookbackTiltGap_zero (d : ℝ) : lookbackTiltGap 0 d = 0 := by
  simp [lookbackTiltGap]

/-- `∂/∂k h(k, d) = e^{k²/2−kd}·[(k−d)·Φ(k−d) + φ(k−d)]`. -/
theorem hasDerivAt_lookbackTiltGap (d k : ℝ) :
    HasDerivAt (lookbackTiltGap · d)
      (Real.exp (k ^ 2 / 2 - k * d) * ((k - d) * Phi (k - d) + gaussianPDFReal 0 1 (k - d))) k := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2 - x * d) (k - d) k := by
    exact (((hasDerivAt_pow 2 k).div_const 2).sub ((hasDerivAt_id k).mul_const d)).congr_deriv
      (by simp)
  have hPhi : HasDerivAt (fun x : ℝ ↦ Phi (x - d)) (gaussianPDFReal 0 1 (k - d)) k := by
    exact ((hasDerivAt_Phi (k - d)).comp k ((hasDerivAt_id k).sub_const d)).congr_deriv (mul_one _)
  exact ((h1.exp.mul hPhi).sub_const (Phi (-d))).congr_deriv (by ring)

/-- **`h(·, d)` is monotone**: its derivative `e^{k²/2−kd}·[(k−d)Φ(k−d) + φ(k−d)]` is nonnegative
everywhere, since `xΦ(x) + φ(x) ≥ 0` for every `x`
(`neg_mul_Phi_le_gaussianPDFReal`, rearranged). -/
theorem monotone_lookbackTiltGap (d : ℝ) : Monotone (lookbackTiltGap · d) :=
  monotone_of_deriv_nonneg (fun k ↦ (hasDerivAt_lookbackTiltGap d k).differentiableAt) fun k ↦ by
    rw [(hasDerivAt_lookbackTiltGap d k).deriv]
    exact mul_nonneg (Real.exp_pos _).le (by linarith [neg_mul_Phi_le_gaussianPDFReal (k - d)])

/-- **`h(k, d)` has the same sign as `k`**, for any positive rescaling: if `k = x·r` with `0 < x`,
then `0 ≤ r·h(k, d)`. The comparison uses it with `x = 2√T/σ` and `r` the risk-free rate. -/
theorem lookbackTiltGap_mul_self_sign {x r k d : ℝ} (hx : 0 < x) (hk : k = x * r) :
    0 ≤ r * lookbackTiltGap k d := by
  rcases le_or_gt 0 r with hr | hr
  · have hk0 : 0 ≤ k := hk ▸ mul_nonneg hx.le hr
    have hmono := monotone_lookbackTiltGap d hk0
    simp only [lookbackTiltGap_zero] at hmono
    exact mul_nonneg hr hmono
  · have hk0 : k ≤ 0 := hk ▸ mul_nonpos_of_nonneg_of_nonpos hx.le hr.le
    have hmono := monotone_lookbackTiltGap d hk0
    simp only [lookbackTiltGap_zero] at hmono
    have h1 : 0 ≤ -r := by linarith
    have h2 : 0 ≤ -lookbackTiltGap k d := by linarith
    nlinarith [mul_nonneg h1 h2]

/-! ### The comparison with the vanilla call -/

/-- **The floating-strike lookback call closed form dominates the vanilla call struck at the
running minimum**, with no dividend (`q = 0`, so `b = r`) and a nonzero rate: the closed form
divides by the carry. The proof compares the two formulas and does not use the payoffs. -/
theorem lookbackFloatingCall_ge_bsCallFormula {S m r σ T : ℝ} (hm : 0 < m) (hS : 0 < S) (hr : r ≠ 0)
    (hσ : 0 < σ) (hT : 0 < T) :
    bsCallFormula m r σ S T ≤ lookbackFloatingFormula 1 S m r 0 σ T := by
  obtain ⟨t, ht, rfl⟩ : ∃ t, 0 < t ∧ T = t ^ 2 :=
    ⟨Real.sqrt T, Real.sqrt_pos.mpr hT, (Real.sq_sqrt hT.le).symm⟩
  set a1 : ℝ := bsd1 S m r σ (t ^ 2) with ha1_def
  set k : ℝ := 2 * r * t / σ with hk_def
  have hden : σ * t ≠ 0 := (mul_pos hσ ht).ne'
  have hlog : Real.log (S / m) = a1 * (σ * t) - (r + σ ^ 2 / 2) * t ^ 2 := by
    rw [ha1_def, bsd1, Real.sqrt_sq ht.le]
    field_simp
    ring
  have hSm : 0 < S / m := div_pos hS hm
  have hpow : (S / m) ^ (-(2 * r / σ ^ 2)) =
      Real.exp (r * t ^ 2) * Real.exp (k ^ 2 / 2 - k * a1) := by
    rw [Real.rpow_def_of_pos hSm, hlog, ← Real.exp_add]
    congr 1
    rw [hk_def]
    field_simp
    ring
  have hcarry : (lookbackFloatingFormula 1 S m r 0 σ (t ^ 2)) - bsCallFormula m r σ S (t ^ 2) =
      S * (σ ^ 2 / (2 * r)) * lookbackTiltGap k a1 := by
    have hexpne : Real.exp (r * t ^ 2) ≠ 0 := (Real.exp_pos _).ne'
    simp only [lookbackFloatingFormula, bsCallFormula, sub_zero, Real.exp_zero, mul_one, neg_zero,
      zero_mul,
      one_mul, Real.sqrt_sq ht.le, neg_mul, Real.exp_neg, ← hk_def, ← ha1_def, lookbackTiltGap]
    rw [show (-a1 + k : ℝ) = k - a1 from by ring, hpow]
    field_simp
    ring
  have hsign : 0 ≤ r * lookbackTiltGap k a1 :=
    lookbackTiltGap_mul_self_sign (x := 2 * t / σ) (by positivity) (by rw [hk_def]; ring)
  have hr2 : 0 < r ^ 2 := by positivity
  have hcoeff : S * (σ ^ 2 / (2 * r)) * lookbackTiltGap k a1 =
      S * (σ ^ 2 / (2 * r ^ 2)) * (r * lookbackTiltGap k a1) := by
    field_simp
  have hnn : 0 ≤ S * (σ ^ 2 / (2 * r)) * lookbackTiltGap k a1 := by
    rw [hcoeff]
    exact mul_nonneg (by positivity) hsign
  linarith [hcarry]

/-- **The closed form of the lookback call is at least the market price of the vanilla call** struck
at the running minimum, in the Black–Scholes market without dividends and for a nonzero rate. The
market price of that call is `bsCallFormula` (`price_europeanCall_eq_bsCallFormula`). -/
theorem lookbackFloatingCall_ge_marketPrice
    {Ω : Type*} [MeasurableSpace Ω] {W : ℝ≥0 → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hW : IsMeasurablePathPreBrownian W μ)
    {m r σ S : ℝ} {T H : ℝ≥0} (hTH : T ≤ H) (hT : 0 < (T : ℝ))
    (hm : 0 < m) (hS : 0 < S) (hr : r ≠ 0) (hσ : 0 < σ) :
    (Contracts.BlackScholes.market μ hW.measurable S r r σ).price
        (Contracts.BlackScholes.constGirsanovMeasure hW 0 H)
        (Contracts.europeanCall m T)
      ≤ lookbackFloatingFormula 1 S m r 0 σ (T : ℝ) := by
  have key := Contracts.BlackScholes.price_europeanCall_eq_bsCallFormula
    (S_0 := S) (m := r) (r := r) (σ := σ) (K := m) hW hTH hS hm hσ hT
  rw [sub_self, zero_div] at key
  exact key.trans_le (lookbackFloatingCall_ge_bsCallFormula hm hS hr hσ hT)

end MathFinLib
