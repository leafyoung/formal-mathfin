/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import Mathlib
public import MathFin.Foundations.GaussianCDFDeriv
public import MathFin.BlackScholes.Call

/-!
# Continuous lookback closed forms at zero carry

The continuous-monitoring lookback closed forms, floating strike (Goldman, Sosin and
Gatto, "Path Dependent Options: 'Buy at the Low, Sell at the High'", *J. Finance* 34(5)
(1979), 1111–1127) and fixed strike (Conze and Viswanathan, "Path Dependent Options: The Case
of Lookback Options", *J. Finance* 46(5) (1991), 1893–1907), in the cost-of-carry form of
E. G. Haug, *The Complete Guide to Option Pricing Formulas*, McGraw-Hill (1998), pp. 61–64, each
carry a term `σ²/(2b)·(…)` that is undefined at zero carry `b = r − q = 0`. This file shows the
term is a removable singularity and identifies its value, so a zero-carry branch (QuantLib's
`AnalyticContinuousFloatingLookbackEngine` / `…FixedLookbackEngine`) is the continuous
extension of the general formula, not a separate model.

In the dimensionless carry `x = 2b/σ²`, with `a = σ√T` and the zero-carry `d₀ = bsd1 S X 0 σ T`
(so `a d₀ − a²/2 = log(S/X)` and the general `d₁ = d₀ + xa/2`), the singular term is
`g_η(x)/x` (`lookbackCarryRatio`) with

  `g_η(x) = e^{−x(a d₀ − a²/2)}Φ(η(d₀ − xa/2)) − e^{xa²/2}Φ(η(d₀ + xa/2))`, `g_η(0) = 0`.

So `g_η(x)/x → g_η'(0) = −a(d₀Φ(ηd₀) + ηφ(d₀))` (the fixed-strike ratio), and the
floating-strike ratio is the same function at `−η`, with limit `a(ηφ(d₀) − d₀Φ(−ηd₀))`. Both
are QuantLib's zero-carry expressions. The limit is two-sided (`𝓝[≠] 0`): `q > r` is allowed.

## Scope (disclosed)

* The general closed forms are **transcribed, not derived**: that they equal the discounted
  expected lookback payoff needs the joint law of a drifted Brownian motion and its running
  extremum (reflection principle), which the library does not have. `Lookback.lean` proves only
  the static bound lookback ≥ vanilla.
* What is proved is that QuantLib's zero-carry closed forms are the limits of the transcribed
  general forms as `b → 0`. That this limit is also the zero-carry *price* would further need the
  pricing identity and continuity of the expectation in `b`; neither is claimed.
* Lean's `x / 0 = 0` makes the general formula total at `b = 0`, where it silently drops the
  carry term; that value is not the limit, and nothing here uses it.

## Main results

* `lookbackCarryNumer_zero`, `hasDerivAt_lookbackCarryNumer`: `g_η(0) = 0` and `g_η'(0)`.
* `tendsto_lookbackCarryRatio_zero`, `tendsto_lookbackCarryRatio_zero_floating`: the two ratios.
* `lookbackFloatingPrice_eq_carryRatio`, `lookbackFixedCore_eq_carryRatio`: the transcribed
  formulas on the `(a, d₀, x)` coordinates.
* `tendsto_lookbackFloatingPrice_zeroCarry`, `tendsto_lookbackFixedPrice_zeroCarry`: the
  transcribed prices tend to `lookbackFloatingPriceZeroCarry`, `lookbackFixedPriceZeroCarry`.
-/

@[expose] public section

namespace MathFin

open Real Filter Topology ProbabilityTheory

/-- **The 0/0 numerator of the lookback carry term**, in the dimensionless carry `x = 2b/σ²`,
total standard deviation `a = σ√T` and zero-carry `d₀ = log s / a + a/2`:
`g(x) = e^{−x(a d₀ − a²/2)}·Φ(η(d₀ − xa/2)) − e^{xa²/2}·Φ(η(d₀ + xa/2))`.
Since `a d₀ − a²/2 = log s`, the first factor is `s^{−x}`. -/
noncomputable def lookbackCarryNumer (η a d0 x : ℝ) : ℝ :=
  Real.exp (-(x * (a * d0 - a ^ 2 / 2))) * Phi (η * (d0 - x * a / 2)) -
    Real.exp (x * a ^ 2 / 2) * Phi (η * (d0 + x * a / 2))

/-- **The lookback carry ratio** `g(x)/x`: the term of the transcribed closed forms that carries
the factor `σ²/(2b) = 1/x`. -/
noncomputable def lookbackCarryRatio (η a d0 x : ℝ) : ℝ :=
  lookbackCarryNumer η a d0 x / x

/-- The numerator vanishes at zero carry, so the ratio is a genuine `0/0` form there. -/
@[simp]
theorem lookbackCarryNumer_zero (η a d0 : ℝ) : lookbackCarryNumer η a d0 0 = 0 := by
  simp [lookbackCarryNumer]

/-- **The derivative of the numerator at zero carry**:
`g'(0) = −a·(d₀·Φ(η d₀) + η·φ(d₀))` for `η = ±1`. -/
theorem hasDerivAt_lookbackCarryNumer {η : ℝ} (hη : η = 1 ∨ η = -1) (a d0 : ℝ) :
    HasDerivAt (lookbackCarryNumer η a d0)
      (-(a * (d0 * Phi (η * d0) + η * gaussianPDFReal 0 1 d0))) 0 := by
  have hφ : gaussianPDFReal 0 1 (η * d0) = gaussianPDFReal 0 1 d0 := by
    rcases hη with rfl | rfl <;> simp [gaussianPDFReal_zero_one_neg]
  have hlin : ∀ c : ℝ, HasDerivAt (fun x : ℝ ↦ η * (d0 + x * c)) (η * c) 0 := fun c ↦ by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const c).const_add d0).const_mul η
  have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp (-(x * (a * d0 - a ^ 2 / 2))))
      (Real.exp (-(0 * (a * d0 - a ^ 2 / 2))) * -(1 * (a * d0 - a ^ 2 / 2))) 0 :=
    ((hasDerivAt_id (0 : ℝ)).mul_const _).neg.exp
  have h2 : HasDerivAt (fun x : ℝ ↦ Phi (η * (d0 + x * (-(a / 2)))))
      (gaussianPDFReal 0 1 (η * (d0 + 0 * (-(a / 2)))) * (η * (-(a / 2)))) 0 :=
    (hasDerivAt_Phi _).comp 0 (hlin _)
  have h3 : HasDerivAt (fun x : ℝ ↦ Real.exp (x * a ^ 2 / 2))
      (Real.exp (0 * a ^ 2 / 2) * (1 * a ^ 2 / 2)) 0 :=
    (((hasDerivAt_id (0 : ℝ)).mul_const _).div_const 2).exp
  have h4 : HasDerivAt (fun x : ℝ ↦ Phi (η * (d0 + x * (a / 2))))
      (gaussianPDFReal 0 1 (η * (d0 + 0 * (a / 2))) * (η * (a / 2))) 0 :=
    (hasDerivAt_Phi _).comp 0 (hlin _)
  have h := (h1.mul h2).sub (h3.mul h4)
  have hfun : lookbackCarryNumer η a d0 = fun x ↦
      Real.exp (-(x * (a * d0 - a ^ 2 / 2))) * Phi (η * (d0 + x * (-(a / 2)))) -
        Real.exp (x * a ^ 2 / 2) * Phi (η * (d0 + x * (a / 2))) := by
    funext x; simp only [lookbackCarryNumer]; ring_nf
  rw [hfun]
  refine h.congr_deriv ?_
  simp only [zero_mul, add_zero, neg_zero, Real.exp_zero, zero_div, hφ]
  ring

/-- **The fixed-strike zero-carry limit**: `g(x)/x → −a·(d₀·Φ(η d₀) + η·φ(d₀))` as `x → 0`
from either side (the carry `b = r − q` may have either sign). -/
theorem tendsto_lookbackCarryRatio_zero {η : ℝ} (hη : η = 1 ∨ η = -1) (a d0 : ℝ) :
    Tendsto (lookbackCarryRatio η a d0) (𝓝[≠] 0)
      (𝓝 (-(a * (d0 * Phi (η * d0) + η * gaussianPDFReal 0 1 d0)))) := by
  have h := (hasDerivAt_lookbackCarryNumer hη a d0).tendsto_slope_zero
  refine h.congr fun x ↦ ?_
  simp [lookbackCarryRatio, div_eq_inv_mul]

/-- **The floating-strike zero-carry limit**: the floating ratio is the fixed one at `−η`, so
`g_{−η}(x)/x → a·(η·φ(d₀) − d₀·Φ(−η d₀))`. -/
theorem tendsto_lookbackCarryRatio_zero_floating {η : ℝ} (hη : η = 1 ∨ η = -1) (a d0 : ℝ) :
    Tendsto (lookbackCarryRatio (-η) a d0) (𝓝[≠] 0)
      (𝓝 (a * (η * gaussianPDFReal 0 1 d0 - d0 * Phi (-η * d0)))) := by
  have hη' : -η = 1 ∨ -η = -1 := by rcases hη with rfl | rfl <;> norm_num
  convert tendsto_lookbackCarryRatio_zero hη' a d0 using 2
  ring

/-! ## The transcribed closed forms -/

/-- **Floating-strike lookback, general carry** (Goldman, Sosin & Gatto 1979, in the
cost-of-carry form of Haug 1998, pp. 61–62), transcribed, not derived. For `b ≠ 0` only.
`η = 1` call (`m` the running minimum), `η = -1` put (`m` the running maximum), carry
`b = r − q`, Haug's `a₁ = bsd1 S m b σ T`, `a₂ = bsd2 S m b σ T`:
`η[S e^{−qT}Φ(ηa₁) − m e^{−rT}Φ(ηa₂)
  + S e^{−rT}·σ²/(2b)·((S/m)^{−2b/σ²}Φ(η(−a₁ + 2b√T/σ)) − e^{bT}Φ(−ηa₁))]`. -/
noncomputable def lookbackFloatingPrice (η S m r q σ T : ℝ) : ℝ :=
  η * (S * Real.exp (-q * T) * Phi (η * bsd1 S m (r - q) σ T) -
    m * Real.exp (-r * T) * Phi (η * bsd2 S m (r - q) σ T) +
    S * Real.exp (-r * T) * (σ ^ 2 / (2 * (r - q))) *
      ((S / m) ^ (-(2 * (r - q) / σ ^ 2)) *
          Phi (η * (-bsd1 S m (r - q) σ T + 2 * (r - q) * Real.sqrt T / σ)) -
        Real.exp ((r - q) * T) * Phi (-η * bsd1 S m (r - q) σ T)))

/-- **The fixed-strike lookback kernel, general carry** (Conze & Viswanathan 1991, in the form
of Haug 1998, pp. 63–64), transcribed, not derived. For `b ≠ 0` only.
With reference level `X` (the strike `K`, or the running
extremum `m` once it is past the strike), `d₁ = bsd1 S X b σ T`, `d₂ = bsd2 S X b σ T`:
`η[S e^{−qT}Φ(ηd₁) − X e^{−rT}Φ(ηd₂)
  − S e^{−rT}·σ²/(2b)·((S/X)^{−2b/σ²}Φ(η(d₁ − 2b√T/σ)) − e^{bT}Φ(ηd₁))]`. -/
noncomputable def lookbackFixedCore (η S X r q σ T : ℝ) : ℝ :=
  η * (S * Real.exp (-q * T) * Phi (η * bsd1 S X (r - q) σ T) -
    X * Real.exp (-r * T) * Phi (η * bsd2 S X (r - q) σ T) -
    S * Real.exp (-r * T) * (σ ^ 2 / (2 * (r - q))) *
      ((S / X) ^ (-(2 * (r - q) / σ ^ 2)) *
          Phi (η * (bsd1 S X (r - q) σ T - 2 * (r - q) * Real.sqrt T / σ)) -
        Real.exp ((r - q) * T) * Phi (η * bsd1 S X (r - q) σ T)))

/-- **Fixed-strike lookback, general carry**: `η = 1` call on the maximum (`m` the running
maximum), `η = -1` put on the minimum. If the strike is not yet reached (`ηm < ηK`) the price is
the kernel at `X = K`; otherwise it is the kernel at `X = m` plus the locked-in
`η e^{−rT}(m − K)`. -/
noncomputable def lookbackFixedPrice (η S m K r q σ T : ℝ) : ℝ :=
  if η * m < η * K then lookbackFixedCore η S K r q σ T
  else lookbackFixedCore η S m r q σ T + η * Real.exp (-r * T) * (m - K)

/-- **QuantLib's zero-carry floating-strike closed form**: with `d₁ = bsd1 S m 0 σ T`,
`η[S e^{−rT}Φ(ηd₁) − m e^{−rT}Φ(η(d₁ − σ√T)) + S e^{−rT}·σ√T(η φ(d₁) − d₁Φ(−ηd₁))]`. -/
noncomputable def lookbackFloatingPriceZeroCarry (η S m r σ T : ℝ) : ℝ :=
  η * (S * Real.exp (-r * T) * Phi (η * bsd1 S m 0 σ T) -
    m * Real.exp (-r * T) * Phi (η * bsd2 S m 0 σ T) +
    S * Real.exp (-r * T) * (σ * Real.sqrt T *
      (η * gaussianPDFReal 0 1 (bsd1 S m 0 σ T) - bsd1 S m 0 σ T * Phi (-η * bsd1 S m 0 σ T))))

/-- **QuantLib's zero-carry fixed-strike kernel**: with `d₁ = bsd1 S X 0 σ T`, the carry ratio
`−σ√T(d₁Φ(ηd₁) + η φ(d₁))` replaces `σ²/(2b)·(…)`. -/
noncomputable def lookbackFixedCoreZeroCarry (η S X r σ T : ℝ) : ℝ :=
  η * (S * Real.exp (-r * T) * Phi (η * bsd1 S X 0 σ T) -
    X * Real.exp (-r * T) * Phi (η * bsd2 S X 0 σ T) -
    S * Real.exp (-r * T) * -(σ * Real.sqrt T *
      (bsd1 S X 0 σ T * Phi (η * bsd1 S X 0 σ T) + η * gaussianPDFReal 0 1 (bsd1 S X 0 σ T))))

/-- **QuantLib's zero-carry fixed-strike price**, case-split as `lookbackFixedPrice`. -/
noncomputable def lookbackFixedPriceZeroCarry (η S m K r σ T : ℝ) : ℝ :=
  if η * m < η * K then lookbackFixedCoreZeroCarry η S K r σ T
  else lookbackFixedCoreZeroCarry η S m r σ T + η * Real.exp (-r * T) * (m - K)

/-- The three identities that put the transcribed formulas on the `(a, d₀, x)` coordinates:
`d₁ = d₀ + xa/2`, `(S/X)^{−x} = e^{−x(a d₀ − a²/2)}`, `2b√T/σ = xa`, `bT = xa²/2`. -/
private lemma lookbackCarry_coords {S X σ T : ℝ} (b : ℝ) (hS : 0 < S) (hX : 0 < X) (hσ : 0 < σ)
    (hT : 0 < T) :
    bsd1 S X b σ T = bsd1 S X 0 σ T + 2 * b / σ ^ 2 * (σ * √T) / 2 ∧
    (S / X) ^ (-(2 * b / σ ^ 2)) = Real.exp (-(2 * b / σ ^ 2 *
      (σ * √T * bsd1 S X 0 σ T - (σ * √T) ^ 2 / 2))) ∧
    2 * b * √T / σ = 2 * b / σ ^ 2 * (σ * √T) ∧
    b * T = 2 * b / σ ^ 2 * (σ * √T) ^ 2 / 2 := by
  obtain ⟨t, ht, rfl⟩ : ∃ t, 0 < t ∧ T = t ^ 2 :=
    ⟨√T, Real.sqrt_pos.2 hT, (Real.sq_sqrt hT.le).symm⟩
  rw [Real.sqrt_sq ht.le]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [bsd1, Real.sqrt_sq ht.le]; field_simp; ring
  · rw [Real.rpow_def_of_pos (div_pos hS hX)]
    congr 1
    simp only [bsd1, Real.sqrt_sq ht.le]; field_simp; ring
  · field_simp
  · field_simp

/-- **The floating price on the `(a, d₀, x)` coordinates**: for `q = r − b`, the transcribed
formula is a regular part plus `S e^{−rT}·g_{−η}(x)/x`, with `a = σ√T`, `d₀ = bsd1 S m 0 σ T`,
`x = 2b/σ²`. Holds for every `b`, including `b = 0` (where both sides divide by zero). -/
theorem lookbackFloatingPrice_eq_carryRatio (η : ℝ) {S m σ T : ℝ} (r b : ℝ) (hS : 0 < S)
    (hm : 0 < m) (hσ : 0 < σ) (hT : 0 < T) :
    lookbackFloatingPrice η S m r (r - b) σ T =
      η * (S * Real.exp (-(r - b) * T) *
          Phi (η * (bsd1 S m 0 σ T + 2 * b / σ ^ 2 * (σ * √T) / 2)) -
        m * Real.exp (-r * T) *
          Phi (η * (bsd1 S m 0 σ T + 2 * b / σ ^ 2 * (σ * √T) / 2 - σ * √T)) +
        S * Real.exp (-r * T) * lookbackCarryRatio (-η) (σ * √T) (bsd1 S m 0 σ T) (2 * b / σ ^ 2))
    := by
  obtain ⟨h1, h2, h3, h4⟩ := lookbackCarry_coords b hS hm hσ hT
  simp only [lookbackFloatingPrice, sub_sub_cancel, bsd2, h1, h2, h3, h4, lookbackCarryRatio,
    lookbackCarryNumer]
  have hΦ : ∀ d u : ℝ, η * (-(d + u / 2) + u) = -η * (d - u / 2) := fun _ _ ↦ by ring
  rw [hΦ, div_eq_mul_inv _ (2 * b / σ ^ 2), inv_div]
  ring

/-- **The fixed-strike kernel on the `(a, d₀, x)` coordinates**: for `q = r − b`, a regular part
minus `S e^{−rT}·g_η(x)/x`, with `a = σ√T`, `d₀ = bsd1 S X 0 σ T`, `x = 2b/σ²`. -/
theorem lookbackFixedCore_eq_carryRatio (η : ℝ) {S X σ T : ℝ} (r b : ℝ) (hS : 0 < S)
    (hX : 0 < X) (hσ : 0 < σ) (hT : 0 < T) :
    lookbackFixedCore η S X r (r - b) σ T =
      η * (S * Real.exp (-(r - b) * T) *
          Phi (η * (bsd1 S X 0 σ T + 2 * b / σ ^ 2 * (σ * √T) / 2)) -
        X * Real.exp (-r * T) *
          Phi (η * (bsd1 S X 0 σ T + 2 * b / σ ^ 2 * (σ * √T) / 2 - σ * √T)) -
        S * Real.exp (-r * T) * lookbackCarryRatio η (σ * √T) (bsd1 S X 0 σ T) (2 * b / σ ^ 2))
    := by
  obtain ⟨h1, h2, h3, h4⟩ := lookbackCarry_coords b hS hX hσ hT
  simp only [lookbackFixedCore, sub_sub_cancel, bsd2, h1, h2, h3, h4, lookbackCarryRatio,
    lookbackCarryNumer]
  have hΦ : ∀ d u : ℝ, d + u / 2 - u = d - u / 2 := fun _ _ ↦ by ring
  rw [hΦ, div_eq_mul_inv _ (2 * b / σ ^ 2), inv_div]
  ring

/-! ## The zero-carry limits -/

/-- `x = 2b/σ²` maps the punctured neighbourhood of `b = 0` into that of `x = 0`. -/
private lemma tendsto_carry_punctured {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun b : ℝ ↦ 2 * b / σ ^ 2) (𝓝[≠] 0) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have : Continuous fun b : ℝ ↦ 2 * b / σ ^ 2 := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with b hb
    exact div_ne_zero (mul_ne_zero two_ne_zero hb) (pow_ne_zero 2 hσ.ne')

/-- The regular part `b ↦ c·e^{−(r−b)T}·Φ(η(d + xa/2 + e))` of either closed form is continuous
in the carry, with value `c·e^{−rT}·Φ(η(d + e))` at `b = 0`. -/
private lemma tendsto_carry_regular (η c r d a e σ T : ℝ) (k : ℝ) :
    Tendsto (fun b : ℝ ↦ c * Real.exp (-(r - k * b) * T) *
        Phi (η * (d + 2 * b / σ ^ 2 * a / 2 + e))) (𝓝[≠] 0)
      (𝓝 (c * Real.exp (-r * T) * Phi (η * (d + e)))) := by
  have hΦ : Continuous Phi := continuous_iff_continuousAt.2 fun x ↦ (hasDerivAt_Phi x).continuousAt
  have : Continuous fun b : ℝ ↦ c * Real.exp (-(r - k * b) * T) *
      Phi (η * (d + 2 * b / σ ^ 2 * a / 2 + e)) := by fun_prop
  simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds

/-- **Floating-strike lookback at zero carry (headline)**: as the carry `b = r − q → 0` from
either side, the transcribed Goldman–Sosin–Gatto price tends to QuantLib's zero-carry closed
form `lookbackFloatingPriceZeroCarry`. -/
theorem tendsto_lookbackFloatingPrice_zeroCarry {η : ℝ} (hη : η = 1 ∨ η = -1) {S m σ T : ℝ}
    (r : ℝ) (hS : 0 < S) (hm : 0 < m) (hσ : 0 < σ) (hT : 0 < T) :
    Tendsto (fun b ↦ lookbackFloatingPrice η S m r (r - b) σ T) (𝓝[≠] 0)
      (𝓝 (lookbackFloatingPriceZeroCarry η S m r σ T)) := by
  have hR := (tendsto_lookbackCarryRatio_zero_floating hη (σ * √T) (bsd1 S m 0 σ T)).comp
    (tendsto_carry_punctured hσ)
  have hA := tendsto_carry_regular η S r (bsd1 S m 0 σ T) (σ * √T) 0 σ T 1
  have hB := tendsto_carry_regular η m r (bsd1 S m 0 σ T) (σ * √T) (-(σ * √T)) σ T 0
  have h := ((hA.sub hB).add
    ((tendsto_const_nhds (x := S * Real.exp (-r * T))).mul hR)).const_mul η
  have hv : lookbackFloatingPriceZeroCarry η S m r σ T = η * (S * Real.exp (-r * T) *
      Phi (η * (bsd1 S m 0 σ T + 0)) - m * Real.exp (-r * T) *
      Phi (η * (bsd1 S m 0 σ T + -(σ * √T))) + S * Real.exp (-r * T) * (σ * √T *
        (η * gaussianPDFReal 0 1 (bsd1 S m 0 σ T) - bsd1 S m 0 σ T * Phi (-η * bsd1 S m 0 σ T))))
    := by
    simp [lookbackFloatingPriceZeroCarry, bsd2, sub_eq_add_neg]
  rw [hv]
  refine h.congr fun b ↦ ?_
  rw [lookbackFloatingPrice_eq_carryRatio η r b hS hm hσ hT]
  simp [sub_eq_add_neg, add_assoc]

/-- **The fixed-strike kernel at zero carry**: the transcribed Conze–Viswanathan kernel tends to
QuantLib's zero-carry kernel as `b = r − q → 0` from either side. -/
theorem tendsto_lookbackFixedCore_zeroCarry {η : ℝ} (hη : η = 1 ∨ η = -1) {S X σ T : ℝ}
    (r : ℝ) (hS : 0 < S) (hX : 0 < X) (hσ : 0 < σ) (hT : 0 < T) :
    Tendsto (fun b ↦ lookbackFixedCore η S X r (r - b) σ T) (𝓝[≠] 0)
      (𝓝 (lookbackFixedCoreZeroCarry η S X r σ T)) := by
  have hR := (tendsto_lookbackCarryRatio_zero hη (σ * √T) (bsd1 S X 0 σ T)).comp
    (tendsto_carry_punctured hσ)
  have hA := tendsto_carry_regular η S r (bsd1 S X 0 σ T) (σ * √T) 0 σ T 1
  have hB := tendsto_carry_regular η X r (bsd1 S X 0 σ T) (σ * √T) (-(σ * √T)) σ T 0
  have h := ((hA.sub hB).sub
    ((tendsto_const_nhds (x := S * Real.exp (-r * T))).mul hR)).const_mul η
  have hv : lookbackFixedCoreZeroCarry η S X r σ T = η * (S * Real.exp (-r * T) *
      Phi (η * (bsd1 S X 0 σ T + 0)) - X * Real.exp (-r * T) *
      Phi (η * (bsd1 S X 0 σ T + -(σ * √T))) - S * Real.exp (-r * T) * -(σ * √T *
        (bsd1 S X 0 σ T * Phi (η * bsd1 S X 0 σ T) + η * gaussianPDFReal 0 1 (bsd1 S X 0 σ T))))
    := by
    simp [lookbackFixedCoreZeroCarry, bsd2, sub_eq_add_neg]
  rw [hv]
  refine h.congr fun b ↦ ?_
  rw [lookbackFixedCore_eq_carryRatio η r b hS hX hσ hT]
  simp [sub_eq_add_neg, add_assoc]

/-- **Fixed-strike lookback at zero carry (headline)**: in both cases of the strike/extremum
split, the transcribed price tends to QuantLib's zero-carry closed form as `b = r − q → 0`. -/
theorem tendsto_lookbackFixedPrice_zeroCarry {η : ℝ} (hη : η = 1 ∨ η = -1) {S m K σ T : ℝ}
    (r : ℝ) (hS : 0 < S) (hm : 0 < m) (hK : 0 < K) (hσ : 0 < σ) (hT : 0 < T) :
    Tendsto (fun b ↦ lookbackFixedPrice η S m K r (r - b) σ T) (𝓝[≠] 0)
      (𝓝 (lookbackFixedPriceZeroCarry η S m K r σ T)) := by
  unfold lookbackFixedPrice lookbackFixedPriceZeroCarry
  split_ifs
  · exact tendsto_lookbackFixedCore_zeroCarry hη r hS hK hσ hT
  · exact (tendsto_lookbackFixedCore_zeroCarry hη r hS hm hσ hT).add_const _

end MathFin
