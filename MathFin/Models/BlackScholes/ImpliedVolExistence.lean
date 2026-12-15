/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye, Raphael Coelho
-/
module

public import MathFin.Models.BlackScholes.ImpliedVolatility
public import MathFin.Models.BlackScholes.Market
public import MathFin.Models.ModelFree.PriceBounds
public import MathFin.Probability.Analysis.BisectionStraddle
public import Mathlib.Topology.Order.LeftRightNhds

/-!
# Implied volatility for every arbitrage-free price

`ImpliedVolatility.lean` proves uniqueness of the implied volatility and
existence above a reference volatility; its missing piece was the
`σ → 0⁺` behaviour. This file completes the picture through the time-value
bound `bsV − (S − K·e^{−rT})⁺ ≤ Sσ√T` (`bsV_sub_intrinsic_le`): the call sits
between the intrinsic value and the intrinsic value plus `Sσ√T`, so as the
total volatility vanishes the price tends to

  `(S − K·e^{−rT})⁺`,

whether the spot is above, at, or below the discounted strike. So a call price
`C` strictly inside the no-arbitrage range
`((S − K·e^{−rT})⁺, S)` straddles the price curve between small and large
volatilities, and `exists_impliedVol_gt_of_bsV_lt` applies: every arbitrage-free
price has a unique positive implied volatility (`exists_impliedVol_of_lt`),
packaged as the function `impliedVol` with its defining equation
(`impliedVol_defining_eq`) and its junk disclosure (`impliedVol_eq_zero_iff`,
`impliedVol_eq_zero_iff_not_mem_Ioo`).

The threshold bisection of `BisectionStraddle.lean` specializes to the
Black–Scholes price: at a threshold volatility inside the bracket, the
estimates converge to it and it prices the option (`bsV_bisect_threshold_root`).
`BisectionIV.lean`'s `impliedVol_bisection_converges` already converges the
estimates on a straddled bracket with `C < bsV K r σ_hi S T` through strict
monotonicity; the threshold form adds the endpoint case `σ = σ_hi` and the
equation `bsV K r σ S T = C` at the named threshold, which the plain threshold
theorem does not give.

## Main definitions

* `impliedVol`: the implied volatility of a call price; junk value `0` outside
  the no-arbitrage range.

## Main results

* `bsV_sub_intrinsic_le`: the time value is at most spot times total volatility,
  `bsV − (S − K·e^{−rT})⁺ ≤ Sσ√T`.
* `tendsto_bsV_sigma_zero`: the call price tends to `(S − K·e^{−rT})⁺` as
  `σ → 0⁺`, through `bsV_sub_intrinsic_le`.
* `existsUnique_bsV_eq_of_lt`: a price strictly inside the no-arbitrage range is
  the Black–Scholes price at exactly one positive volatility.
* `bsV_gt_intrinsic`: the price sits strictly above `(S − K·e^{−rT})⁺` for `σ > 0`.
* `bsV_lt_S`: the price sits strictly below the spot, for `K, S > 0` and any `σ, r, T`.
* `exists_impliedVol_of_lt`: every price in the no-arbitrage range has a unique
  positive implied volatility.
* `impliedVol_defining_eq`: the defining equation of `impliedVol`.
* `impliedVol_eq_zero_iff`: `impliedVol` vanishes exactly when no positive
  volatility both prices to `C` and is the only one.
* `impliedVol_eq_zero_iff_not_mem_Ioo`: `impliedVol` vanishes exactly outside the
  no-arbitrage range.
* `impliedVol_eq_of_existsUnique`: a positive volatility that prices to `C` and is the
  only one is `impliedVol`.
* `bsV_bisect_threshold_root`: bisection on the Black–Scholes price converges
  to an interior threshold and the threshold prices the option.
* `tendsto_marketCallPrice_sigma_zero`, `impliedVol_eq_model_vol`,
  `marketCallPrice_bisect_threshold_root`: the same three facts for the price the
  Black–Scholes market's Girsanov measure assigns the call, through
  `price_europeanCall_constGirsanovMeasure`.

## References

* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull],
  §15.8 (Black-Scholes-Merton Pricing Formulas), §15.11 (Implied Volatilities) (11th ed.)
* [J. Gatheral, *The Volatility Surface: A Practitioner's Guide*][Gatheral2006]
* [R. L. Burden and J. D. Faires, *Numerical Analysis*][BurdenFaires2011], §2.1
* [S. E. Shreve, *Stochastic Calculus for Finance II*][ShreveSCFII],
  §4.5 (Black-Scholes-Merton Equation)

## Tags

implied volatility, no-arbitrage price range, volatility limit, bisection method,
root finding, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFin

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Topology

/-! ### The price at vanishing volatility -/

/-- **The time value is at most spot times total volatility**: for `S, K, σ, T > 0`,
`bsV − (S − K·e^{−rT})⁺ ≤ Sσ√T`. Writing the price as
`S(Φ(d₁) − Φ(d₂)) + (S − K·e^{−rT})Φ(d₂)`, the second term drops against
the intrinsic value above or below the discounted strike, and the first is at most `Sσ√T` by
`Φ(d₁) − Φ(d₂) ≤ d₁ − d₂ = σ√T` (`Phi_sub_le`). -/
theorem bsV_sub_intrinsic_le {K r σ S T : ℝ} (hS : 0 < S) (hσ : 0 < σ) :
    bsV K r σ S T - max (S - K * Real.exp (-(r * T))) 0 ≤ S * σ * Real.sqrt T := by
  have hd2le : bsd2 S K r σ T ≤ bsd1 S K r σ T := by
    rw [bsd2]
    linarith [mul_nonneg hσ.le (Real.sqrt_nonneg T)]
  have hdecomp : bsV K r σ S T =
      S * (Phi (bsd1 S K r σ T) - Phi (bsd2 S K r σ T))
        + (S - K * Real.exp (-(r * T))) * Phi (bsd2 S K r σ T) := by
    unfold bsV
    ring
  have h1 : bsV K r σ S T - max (S - K * Real.exp (-(r * T))) 0
      ≤ S * (Phi (bsd1 S K r σ T) - Phi (bsd2 S K r σ T)) := by
    rcases le_or_gt (K * Real.exp (-(r * T))) S with hF | hF
    · have hp : (0:ℝ) ≤ S - K * Real.exp (-(r * T)) := by
        linarith [(Real.exp_pos (r * T)).le, hF]
      have hq : Phi (bsd2 S K r σ T) ≤ 1 := Phi_le_one _
      have hmul : (S - K * Real.exp (-(r * T))) * Phi (bsd2 S K r σ T)
          ≤ (S - K * Real.exp (-(r * T))) * 1 :=
        mul_le_mul_of_nonneg_left hq hp
      rw [max_eq_left hp, hdecomp]
      linarith
    · have hp : (S - K * Real.exp (-(r * T))) * Phi (bsd2 S K r σ T) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith [(Real.exp_pos (r * T)).le, hF])
          (Phi_nonneg _)
      rw [max_eq_right (by linarith [(Real.exp_pos (r * T)).le, hF]), hdecomp]
      linarith
  have h2 : S * (Phi (bsd1 S K r σ T) - Phi (bsd2 S K r σ T)) ≤ S * σ * Real.sqrt T := by
    have hd := Phi_sub_le hd2le
    have hdd : bsd1 S K r σ T - bsd2 S K r σ T = σ * Real.sqrt T := by
      rw [bsd2]
      ring
    have h3 : Phi (bsd1 S K r σ T) - Phi (bsd2 S K r σ T) ≤ σ * Real.sqrt T := by
      linarith
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h3 hS.le
  linarith

/-- **The Black–Scholes call price at vanishing volatility**: as the volatility `σ → 0⁺`,
the total volatility `Sσ√T` vanishes and the price, squeezed between the intrinsic value
and the intrinsic value plus `Sσ√T` (`bsV_sub_intrinsic_le`,
`bsV_ge_forward_lower_bound`, `bsV_nonneg`), tends to
`(S − K·e^{−rT})⁺`. -/
theorem tendsto_bsV_sigma_zero {S K r : ℝ} (hS : 0 < S) (hK : 0 < K) {T : ℝ} (hT : 0 < T) :
    Tendsto (fun σ ↦ bsV K r σ S T) (𝓝[>] 0)
      (𝓝 (max (S - K * Real.exp (-(r * T))) 0)) := by
  have hge : ∀ᶠ σ in 𝓝[>] 0, 0 ≤ bsV K r σ S T - max (S - K * Real.exp (-(r * T))) 0 := by
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    have h1 : max (S - K * Real.exp (-(r * T))) 0 ≤ bsV K r σ S T :=
      max_le (bsV_ge_forward_lower_bound (Q := gaussianReal 0 1) (Z := id)
        ⟨⟨hS, hσ, hT, HasLaw.id⟩, hK⟩) (bsV_nonneg_of_pos hS hK hσ hT)
    linarith
  have hle : ∀ᶠ σ in 𝓝[>] 0, bsV K r σ S T - max (S - K * Real.exp (-(r * T))) 0
      ≤ S * σ * Real.sqrt T := by
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    exact bsV_sub_intrinsic_le hS hσ
  have hsq : Tendsto (fun σ : ℝ ↦ S * σ * Real.sqrt T) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun σ : ℝ ↦ S * σ * Real.sqrt T :=
      (continuous_const.mul continuous_id).mul continuous_const
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hzero := squeeze_zero' (g := fun σ : ℝ ↦ S * σ * Real.sqrt T) hge hle hsq
  have hadd := hzero.add (tendsto_const_nhds (x := max (S - K * Real.exp (-(r * T))) 0))
  rw [zero_add] at hadd
  refine hadd.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ _
  ring

/-- **The call price sits strictly above the discounted intrinsic value**: for `K, S, T > 0`
and `σ > 0`, `(S − K·e^{−rT})⁺ < bsV K r σ S T`. The price is strictly increasing in `σ`
(`strictMonoOn_bsV_sigma`) and tends to `(S − K·e^{−rT})⁺` as `σ → 0⁺`
(`tendsto_bsV_sigma_zero`), so it exceeds its value at `σ/2`, which is at least the limit. -/
theorem bsV_gt_intrinsic {K r T S σ : ℝ} (hK : 0 < K) (hT : 0 < T) (hS : 0 < S)
    (hσ : 0 < σ) :
    max (S - K * Real.exp (-(r * T))) 0 < bsV K r σ S T := by
  have hm := strictMonoOn_bsV_sigma (K := K) (r := r) hK hT hS
  have h1 : bsV K r (σ / 2) S T < bsV K r σ S T :=
    hm (Set.mem_Ioi.2 (half_pos hσ)) (Set.mem_Ioi.2 hσ) (half_lt_self hσ)
  have h2 : max (S - K * Real.exp (-(r * T))) 0 ≤ bsV K r (σ / 2) S T :=
    le_of_tendsto (tendsto_bsV_sigma_zero hS hK hT) (by
      filter_upwards [Ioo_mem_nhdsGT (half_pos hσ)] with s hs
      exact (hm hs.1 (half_pos hσ) hs.2).le)
  exact h2.trans_lt h1

/-- **The call price sits strictly below the spot**: the strict form of `bsV_le_S`,
through `Φ(d₂) > 0` and `Φ(d₁) < 1`. -/
theorem bsV_lt_S (K r σ S T : ℝ) (hK : 0 < K) (hS : 0 < S) :
    bsV K r σ S T < S := by
  have h1 : 0 < K * Real.exp (-(r * T)) * Phi (bsd2 S K r σ T) :=
    mul_pos (mul_pos hK (Real.exp_pos _)) (Phi_pos _)
  have h2 : Phi (bsd1 S K r σ T) < 1 := (Phi_mem_Ioo _).2
  have key : S * Phi (bsd1 S K r σ T) < S := by
    have := mul_lt_mul_of_pos_left h2 hS
    linarith
  unfold bsV
  linarith

/-! ### Existence on the whole no-arbitrage range -/

/-- **Implied volatility for every arbitrage-free price**: for `S, K, T > 0`, a call price
`C` in the no-arbitrage range `C ∈ ((S − K·e^{−rT})⁺, S)` has an implied volatility
`σ > 0` with `bsV K r σ S T = C`, and no other positive volatility prices to `C`. The
`σ → 0⁺` limit (`tendsto_bsV_sigma_zero`) supplies a volatility below which the price
sits under `C`; existence above it is `exists_impliedVol_gt_of_bsV_lt`. -/
theorem exists_impliedVol_of_lt {K r T S C : ℝ} (hK : 0 < K) (hT : 0 < T) (hS : 0 < S)
    (hC : C ∈ Ioo (max (S - K * Real.exp (-(r * T))) 0) S) :
    ∃ σ, 0 < σ ∧ bsV K r σ S T = C ∧ ∀ σ' > 0, bsV K r σ' S T = C → σ' = σ := by
  obtain ⟨hlo, hhi⟩ := hC
  have hlt : max (S - K * Real.exp (-(r * T))) 0 < C := hlo
  have hev : ∀ᶠ σ in 𝓝[>] 0, bsV K r σ S T ∈ Iio C :=
    (tendsto_bsV_sigma_zero hS hK hT).eventually (Iio_mem_nhds hlt)
  obtain ⟨δ, hδ, hball⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.1 hev
  obtain ⟨σ₀, hσ₀big, hσ₀C, huniq⟩ :=
    exists_impliedVol_gt_of_bsV_lt hK hT hS (by linarith : 0 < δ / 2)
      (hball (show δ / 2 ∈ Ioo (0 : ℝ) δ by constructor <;> linarith)) hhi
  exact ⟨σ₀, lt_of_lt_of_le (by linarith : (0 : ℝ) < δ / 2) (le_of_lt hσ₀big), hσ₀C, huniq⟩

/-- **The no-arbitrage bracket**: a price strictly inside `(S − K·e^{−rT})⁺ < C < S`
is the Black–Scholes price at exactly one positive volatility — the bracket of
`exists_impliedVol_of_lt`, packaged as `∃!`. -/
theorem existsUnique_bsV_eq_of_lt {K r T S C : ℝ} (hK : 0 < K) (hT : 0 < T)
    (hS : 0 < S) (hlo : max (S - K * Real.exp (-(r * T))) 0 < C) (hhi : C < S) :
    ∃! σ, 0 < σ ∧ bsV K r σ S T = C := by
  obtain ⟨σ, hσ, hC, hu⟩ := exists_impliedVol_of_lt hK hT hS ⟨hlo, hhi⟩
  exact ⟨σ, ⟨hσ, hC⟩, fun σ' h' ↦ hu σ' h'.1 h'.2⟩

/-! ### The implied volatility function -/

open scoped Classical in
/-- The **implied volatility** of a call price `C` at spot `S`, strike `K`, rate `r` and
maturity `T`: a positive volatility whose Black–Scholes price is `C`, chosen when exactly one
exists. On the no-arbitrage range `C ∈ ((S − K·e^{−rT})⁺, S)` it exists and is unique
(`impliedVol_defining_eq`); where no positive volatility prices to `C` the value is the
junk `0` (`impliedVol_eq_zero_iff`). -/
noncomputable def impliedVol (K r : ℝ) (S T C : ℝ) : ℝ :=
  if h : ∃ σ, 0 < σ ∧ bsV K r σ S T = C ∧ ∀ σ' > 0, bsV K r σ' S T = C → σ' = σ then
    h.choose
  else 0

/-- `impliedVol` is the junk `0` exactly where no positive volatility both prices to `C` and
is the only one: the iff quantifies over the function's whole domain, including degenerate
inputs (with a strike of `0` and a positive rate the price is non-injective in `σ`), so the
uniqueness clause is part of what is characterized. -/
lemma impliedVol_eq_zero_iff (K r : ℝ) (S T C : ℝ) :
    impliedVol K r S T C = 0 ↔
      ¬∃ σ, 0 < σ ∧ bsV K r σ S T = C ∧ ∀ σ' > 0, bsV K r σ' S T = C → σ' = σ := by
  by_cases h : ∃ σ, 0 < σ ∧ bsV K r σ S T = C ∧ ∀ σ' > 0, bsV K r σ' S T = C → σ' = σ
  · rw [impliedVol, dite_eq_left h]
    have h1 : 0 < h.choose := h.choose_spec.1
    exact ⟨fun hz ↦ absurd hz (ne_of_gt h1), fun hz ↦ absurd h hz⟩
  · rw [impliedVol, dite_eq_right h]
    exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩

/-- A positive volatility that prices to `C` and is the only positive one is `impliedVol`. -/
lemma impliedVol_eq_of_existsUnique {K r T S C σ : ℝ} (hσ : 0 < σ) (h : bsV K r σ S T = C)
    (huniq : ∀ σ' > 0, bsV K r σ' S T = C → σ' = σ) : impliedVol K r S T C = σ := by
  have h' : ∃ σ, 0 < σ ∧ bsV K r σ S T = C ∧ ∀ σ' > 0, bsV K r σ' S T = C → σ' = σ :=
    ⟨σ, hσ, h, huniq⟩
  unfold impliedVol
  split_ifs
  exact huniq _ h'.choose_spec.1 h'.choose_spec.2.1

/-- **The defining equation of the implied volatility.** For `S, K, T > 0` and a price
`C` in the no-arbitrage range, `impliedVol K r S T C` is positive, prices the call, and
is the only positive volatility that does. -/
theorem impliedVol_defining_eq {K r T S C : ℝ} (hK : 0 < K) (hT : 0 < T) (hS : 0 < S)
    (hC : C ∈ Ioo (max (S - K * Real.exp (-(r * T))) 0) S) :
    0 < impliedVol K r S T C ∧ bsV K r (impliedVol K r S T C) S T = C ∧
      ∀ σ' > 0, bsV K r σ' S T = C → σ' = impliedVol K r S T C := by
  have hex := exists_impliedVol_of_lt hK hT hS hC
  rw [impliedVol, dite_eq_left hex]
  exact hex.choose_spec

/-- **`impliedVol` is `0` exactly outside the no-arbitrage range.** For `S, K, T > 0`, a price
`C` has a positive implied volatility iff `C ∈ ((S − K·e^{−rT})⁺, S)`: inside the range
`impliedVol_defining_eq` gives a positive value, and a positive volatility `σ` that prices to
`C` forces `C` into the range by `bsV_gt_intrinsic` and `bsV_lt_S`. -/
theorem impliedVol_eq_zero_iff_not_mem_Ioo {K r T S C : ℝ} (hK : 0 < K) (hT : 0 < T)
    (hS : 0 < S) :
    impliedVol K r S T C = 0 ↔ C ∉ Ioo (max (S - K * Real.exp (-(r * T))) 0) S := by
  constructor
  · intro h hC
    exact (impliedVol_defining_eq hK hT hS hC).1.ne' h
  · intro hC
    rw [impliedVol_eq_zero_iff]
    rintro ⟨σ, hσ, hσC, -⟩
    exact hC ⟨by rw [← hσC]; exact bsV_gt_intrinsic hK hT hS hσ,
      by rw [← hσC]; exact bsV_lt_S K r σ S T hK hS⟩

/-! ### Bisection at a Black–Scholes threshold -/

/-- **Bisection on the Black–Scholes price at a threshold**: for `S, K, T > 0`, if some
`σ` with `σ_lo < σ ≤ σ_hi` is the threshold of the price against `C` on the bracket
(`bsV K r x S T < C ↔ x < σ` on `[σ_lo, σ_hi]` — via
`strictMonoOn_bsV_sigma`, in particular when the prices at the bracket ends
straddle `C`), then the bisection estimates converge to `σ` and `σ` prices
the option: `bsV K r σ S T = C`. Specializes `bisect_threshold_root` to
`bsV_continuousOn_sigma`. -/
theorem bsV_bisect_threshold_root {K r T S σ_lo σ_hi σ C : ℝ} (hK : 0 < K) (hT : 0 < T)
    (hS : 0 < S) (hσlo : 0 < σ_lo) (hloσ : σ_lo < σ) (hσhi : σ ≤ σ_hi)
    (hC : ∀ x ∈ Icc σ_lo σ_hi, bsV K r x S T < C ↔ x < σ) :
    bsV K r σ S T = C ∧ Tendsto (bisectMid (fun v ↦ bsV K r v S T) C σ_lo σ_hi) atTop (𝓝 σ) :=
  bisect_threshold_root hloσ hσhi hC
    ((bsV_continuousOn_sigma hK hT hS).mono fun _ hv ↦ hσlo.trans_le hv.1)

/-! ### The market's call price

Through `price_europeanCall_constGirsanovMeasure` the Girsanov pricing measure of the
Black–Scholes market prices the call at the formula value, so the three volatility facts
above price the market's own call. -/

/-- **The market's call price at vanishing model volatility**: as the Black–Scholes market's
volatility `σ → 0⁺`, the Girsanov price of the European call tends to the positive part of
the discounted intrinsic value, through `price_europeanCall_constGirsanovMeasure`. -/
theorem tendsto_marketCallPrice_sigma_zero {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {W : ℝ≥0 → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hW : IsPreBrownianReal W μ) (hWmeas : ∀ t, Measurable (W t)) (S_0 m r K : ℝ)
    {T H : ℝ≥0} (hTH : T ≤ H) (hS₀ : 0 < S_0) (hK : 0 < K) (hT : 0 < (T : ℝ)) :
    Tendsto (fun σ : ℝ ↦ (Contracts.BlackScholes.market μ hWmeas S_0 m r σ).price
        (Contracts.BlackScholes.constGirsanovMeasure hW hWmeas ((m - r) / σ) H)
        (Contracts.europeanCall K T))
      (𝓝[>] 0) (𝓝 (max (S_0 - K * Real.exp (-(r * (T : ℝ)))) 0)) := by
  refine (tendsto_bsV_sigma_zero hS₀ hK hT).congr' ?_
  filter_upwards [(self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)] with σ hσ
  exact (Contracts.BlackScholes.price_europeanCall_eq_bsV (S_0 := S_0) (m := m) (r := r)
    hW hWmeas hTH hS₀ hK hσ hT).symm

/-- **The implied volatility of the market's call price is the model's volatility.** The
Girsanov pricing measure prices the European call at the formula value
(`price_europeanCall_constGirsanovMeasure`), and `σ > 0` is then the only positive volatility
pricing to `C` (`implied_volatility_unique`), so the price's implied volatility is the model's
own `σ`. -/
theorem impliedVol_eq_model_vol {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {W : ℝ≥0 → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hW : IsPreBrownianReal W μ) (hWmeas : ∀ t, Measurable (W t)) (S_0 m r σ K : ℝ)
    {T H : ℝ≥0} (hTH : T ≤ H) (hS₀ : 0 < S_0) (hK : 0 < K) (hσ : 0 < σ) (hT : 0 < (T : ℝ))
    {C : ℝ}
    (hCprice : (Contracts.BlackScholes.market μ hWmeas S_0 m r σ).price
        (Contracts.BlackScholes.constGirsanovMeasure hW hWmeas ((m - r) / σ) H)
        (Contracts.europeanCall K T) = C) :
    impliedVol K r S_0 (T : ℝ) C = σ := by
  have hσC : bsV K r σ S_0 (T : ℝ) = C :=
    (Contracts.BlackScholes.price_europeanCall_eq_bsV (S_0 := S_0) (m := m) (r := r)
      hW hWmeas hTH hS₀ hK hσ hT).symm.trans hCprice
  exact impliedVol_eq_of_existsUnique hσ hσC fun σ' hσ' h ↦
    implied_volatility_unique hK hT hS₀ hσ' hσ (h.trans hσC.symm)

/-- **Bisection on the market's call price at a threshold**: at an interior threshold
volatility the estimates of the Girsanov price converge to it, and it prices the option.
The Girsanov price agrees with the formula on the bracket
(`price_europeanCall_constGirsanovMeasure`), so the threshold theorem transfers. -/
theorem marketCallPrice_bisect_threshold_root {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {W : ℝ≥0 → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hW : IsPreBrownianReal W μ) (hWmeas : ∀ t, Measurable (W t)) (S_0 m r K : ℝ)
    {T H : ℝ≥0} (hTH : T ≤ H) (hS₀ : 0 < S_0) (hK : 0 < K) (hT : 0 < (T : ℝ))
    {σ_lo σ_hi σ C : ℝ} (hσlo : 0 < σ_lo) (hloσ : σ_lo < σ) (hσhi : σ ≤ σ_hi)
    (hC : ∀ x ∈ Icc σ_lo σ_hi, (Contracts.BlackScholes.market μ hWmeas S_0 m r x).price
        (Contracts.BlackScholes.constGirsanovMeasure hW hWmeas ((m - r) / x) H)
        (Contracts.europeanCall K T) < C ↔ x < σ) :
    (Contracts.BlackScholes.market μ hWmeas S_0 m r σ).price
        (Contracts.BlackScholes.constGirsanovMeasure hW hWmeas ((m - r) / σ) H)
        (Contracts.europeanCall K T) = C ∧
      Tendsto (bisectMid (fun v : ℝ ↦ (Contracts.BlackScholes.market μ hWmeas S_0 m r v).price
          (Contracts.BlackScholes.constGirsanovMeasure hW hWmeas ((m - r) / v) H)
          (Contracts.europeanCall K T)) C σ_lo σ_hi) atTop (𝓝 σ) := by
  set mp : ℝ → ℝ := fun v : ℝ ↦ (Contracts.BlackScholes.market μ hWmeas S_0 m r v).price
      (Contracts.BlackScholes.constGirsanovMeasure hW hWmeas ((m - r) / v) H)
      (Contracts.europeanCall K T) with hmp
  have hkey : ∀ v ∈ Icc σ_lo σ_hi, mp v = bsV K r v S_0 (T : ℝ) := fun v hv ↦
    Contracts.BlackScholes.price_europeanCall_eq_bsV (S_0 := S_0) (m := m) (r := r)
      hW hWmeas hTH hS₀ hK (hσlo.trans_le hv.1) hT
  have hcont : ContinuousOn (fun v ↦ bsV K r v S_0 (T : ℝ)) (Icc σ_lo σ_hi) :=
    (bsV_continuousOn_sigma hK hT hS₀).mono fun _ hv ↦ hσlo.trans_le hv.1
  exact bisect_threshold_root hloσ hσhi hC (hcont.congr hkey)

end MathFin
