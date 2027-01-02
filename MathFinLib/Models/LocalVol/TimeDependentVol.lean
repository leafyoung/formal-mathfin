/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, Yang Ye
-/
module

public import MathFinLib.Models.BlackScholes.Completeness
public import MathFinLib.Models.BlackScholes.Market
public import MathFinLib.Pricing.Market
public import MathFinLib.Probability.Martingales.TimeChange

/-!
# The Black–Scholes market with a deterministic volatility clock

The simplest local-volatility market, `σ(t, S) = σ(t)`: a deterministic term structure of
volatility, written through its **total variance** `v(t) = ∫₀ᵗ σ²` as a time change of the
Black–Scholes market of `Models/BlackScholes/Market.lean`. For a pre-Brownian motion `W` under the
physical measure `μ` and a monotone clock `v : ℝ≥0 → ℝ≥0`, the market (`TimeDepVol.market`) has the
information `𝓕 (v t)` that `W` generates up to the clock time `v t`
(`Filtration.indexComap`), the money market `e^{rt}` as numéraire, and the traded asset

  `S_t = e^{rt} · S₀ exp((θ − 1/2) v(t) + W_{v(t)})`.

When `v` has the derivative `σ²`, this is the diffusion `dS = S ((r + θ σ²) dt + σ dB)` with
`B = ∫ σ⁻¹ dW_v`, a market price of risk `θ σ(t)` proportional to the volatility, and the
Black–Scholes market is the clock `v(t) = σ² t`. That `S` solves this equation is not proved or
used: the market is *defined* as the clocked exponential above, and `v` is only asked to be
monotone (no differentiability, no `v 0 = 0`; with `v 0 = 0` the spot is `S₀`), except for
uniqueness below.

The Girsanov measure of the constant price of risk `θ` of `W` at a horizon `H`
(`BlackScholes.constGirsanovMeasure`) is a pricing measure at every horizon `T` with `v T ≤ H`
(`isPricingMeasure_constGirsanovMeasure`): it is the Black–Scholes socket at the clock times, read
along the monotone time change (`Martingale.indexComap`), and the equivalence with `μ` on
`𝓕 (v T)` is the Black–Scholes one. Under it the European call is worth the Black–Scholes
formula with the total
variance `v(T)` in the place of `σ² T` (`price_europeanCall_constGirsanovMeasure`), the
term-structure-of-volatility call price, at the strike `K e^{−rT}` of the deflated asset.

The pricing measure is unique on `𝓕 (v T)` when `W` has continuous paths, `S₀ ≠ 0` and `v` is
continuous on `[0, T]` with `v 0 = 0` (`trim_eq_of_isPricingMeasure`). Such a clock reaches every
time of `[0, v T]`, so a pricing measure of the clocked market is one of the Black–Scholes market in
clock time, where uniqueness holds. The clock may stand still: a period of zero volatility in which
no information arrives. A clock that jumps hides the times it skips, and uniqueness is not claimed
for it.

Not covered: a general `σ(t, S)`, whose asset needs the existence of the SDE's solution, and a
non-constant price of risk in the clock.

## Main definitions

* `MathFinLib.Contracts.TimeDepVol.market`: the Black–Scholes market of the clock `v`, spot `S₀`,
  rate
  `r` and price of risk `θ`.

## Main results

* `MathFinLib.Contracts.TimeDepVol.isMoneyMarket`: the market is the money market at the rate `r`.
* `MathFinLib.Contracts.TimeDepVol.deflated_market`: the deflated asset is the Black–Scholes asset
  `S₀ exp((θ − 1/2) u + W_u)` at the clock time `u = v t`.
* `MathFinLib.Contracts.TimeDepVol.isPricingMeasure_constGirsanovMeasure`: the Girsanov measure
  of `θ`
  at a horizon `H` is a pricing measure of the market at every `T` with `v T ≤ H`.
* `MathFinLib.Contracts.TimeDepVol.price_europeanCall_constGirsanovMeasure`: under it the European
  call at `T` is worth `S₀ Φ(d₁) − K e^{−rT} Φ(d₂)` with `d₁, d₂` of the total variance `v(T)`.
* `MathFinLib.Contracts.TimeDepVol.isPricingMeasure_blackScholes`: for a clock continuous on
  `[0, T]` from `0`, a pricing measure of the market up to `T` is one of the Black–Scholes market
  with `σ = 1`, rate `0` and drift `θ` up to `v T`.
* `MathFinLib.Contracts.TimeDepVol.trim_eq_of_isPricingMeasure`: for such a clock, continuous paths
  of `W` and `S₀ ≠ 0`, every pricing measure agrees on the information at `T` with the Girsanov
  measure of `θ`.
* `MathFinLib.Contracts.TimeDepVol.price_eq_of_isPricingMeasure`,
  `price_europeanCall_of_isPricingMeasure`: so every pricing measure gives a fixed-dated contract
  observed and paid by `T` one value, and, for `S₀, K, v(T) > 0`, the European call the formula
  above.

## References

* [F. Black and M. Scholes, *The pricing of options and corporate liabilities*][BlackScholes1973]
* [S. E. Shreve, *Stochastic Calculus for Finance II: Continuous-Time Models*][ShreveSCFII],
  §5.2, Exercise 5.4 (the call price), §5.4.4, Theorem 5.4.9 (uniqueness)
* [J. Gatheral, *The Volatility Surface: A Practitioner's Guide*][Gatheral2006]

## Tags

time-dependent volatility, term structure of volatility, total variance, time change, pricing
measure, Girsanov theorem, local volatility, MSC 91G20, MSC 60G44, JEL G13
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped NNReal
open MathFinLib ItoIntegralL2

namespace MathFinLib.Contracts.TimeDepVol

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {W : ℝ≥0 → Ω → ℝ}

/-- **The Black–Scholes market with the deterministic volatility clock `v`** under the physical
measure `μ`: the information of `W` up to the clock time `v t`, the asset
`e^{rt} S₀ exp((θ − 1/2) v(t) + W_{v(t)})` and the money market `e^{rt}` as numéraire. -/
noncomputable def market (μ : Measure Ω) (hWmeas : ∀ t, Measurable (W t)) (S_0 r θ : ℝ)
    {v : ℝ≥0 → ℝ≥0} (hv : Monotone v) : Market Unit Ω where
  P := μ
  𝓕 := (natFiltration hWmeas).indexComap hv
  asset i t ω := Real.exp (r * t) * BlackScholes.pathAssets S_0 θ 1 W i (v t) ω
  numeraire t _ := Real.exp (r * t)
  numeraire_pos _ _ := Real.exp_pos _
  asset_adapted i t :=
    ((BlackScholes.market μ hWmeas S_0 θ 0 1).asset_adapted i (v t)).const_mul (Real.exp (r * t))
  numeraire_adapted _ := stronglyMeasurable_const

section Market

variable (μ : Measure Ω) (hWmeas : ∀ t, Measurable (W t)) (S_0 r θ : ℝ)
  {v : ℝ≥0 → ℝ≥0} (hv : Monotone v)

/-- The clocked-volatility market is the money market at the rate `r`: the numéraire is the bank
account `e^{rt}`. -/
theorem isMoneyMarket : (market μ hWmeas S_0 r θ hv).IsMoneyMarket r :=
  ⟨fun _ _ ↦ rfl⟩

/-- The deflator of the clocked market is the discount `e^{−rt}`. -/
theorem deflator_market (t : ℝ≥0) (ω : Ω) :
    (market μ hWmeas S_0 r θ hv).deflator t ω = Real.exp (-r * t) :=
  Market.deflator_of_numeraire_exp (isMoneyMarket μ hWmeas S_0 r θ hv) t ω

/-- The deflated asset of the clocked market is the Black–Scholes asset
`S₀ exp((θ − 1/2) u + W_u)` at the clock time `u = v t`. -/
theorem deflated_market (t : ℝ≥0) (ω : Ω) :
    (market μ hWmeas S_0 r θ hv).deflated () t ω
      = BlackScholes.pathAssets S_0 θ 1 W () (v t) ω :=
  mul_div_cancel_left₀ _ (Real.exp_ne_zero _)

/-- The deflated asset of the clocked market at `t` is that of the Black–Scholes market with
`σ = 1`, rate `0` and drift `θ` at `v t`. -/
private lemma deflated_market_eq_blackScholes (t : ℝ≥0) :
    (market μ hWmeas S_0 r θ hv).deflated () t
      = (BlackScholes.market μ hWmeas S_0 θ 0 1).deflated () (v t) := by
  funext ω
  rw [deflated_market, BlackScholes.deflated_market]
  simp only [BlackScholes.pathAssets, sub_zero]

variable {μ hWmeas S_0 r θ hv} in
/-- **A pricing measure of the clocked market is one of the Black–Scholes market in clock time.**
When `v` is continuous on `[0, T]` and starts at `0`, it reaches every time of `[0, v T]`, so a
measure that prices the clocked market up to `T` prices up to `v T` the Black–Scholes market with
`σ = 1`, rate `0` and drift `θ`, whose asset is the deflated asset of the clocked market
(`Martingale.of_indexComap_min`). The clock may be constant on intervals, and `W` need not be a
Brownian motion. -/
theorem isPricingMeasure_blackScholes {T : ℝ≥0} {Q : Measure Ω} (hv₀ : v 0 = 0)
    (hvc : ContinuousOn v (Set.Icc 0 T)) (hQ : (market μ hWmeas S_0 r θ hv).IsPricingMeasure T Q) :
    (BlackScholes.market μ hWmeas S_0 θ 0 1).IsPricingMeasure (v T) Q := by
  have := hQ.isProb
  refine ⟨hQ.isProb, hQ.ac, hQ.ac', fun _ ↦ Martingale.of_indexComap_min hv (fun u hu ↦ ?_) ?_⟩
  · obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc zero_le hvc ⟨hv₀.trans_le zero_le, hu⟩
    exact ⟨t, ht.2, rfl⟩
  · have h := hQ.martingale ()
    simp only [deflated_market_eq_blackScholes] at h
    exact h

end Market

variable {μ : Measure Ω} [IsProbabilityMeasure μ] (hW : IsMeasurablePathPreBrownian W μ)
  {S_0 r θ : ℝ} {v : ℝ≥0 → ℝ≥0} (hv : Monotone v)

/-- **The Girsanov measure of the constant price of risk is a pricing measure of the clocked
market.** At a horizon `H` it prices the market at every `T` with `v T ≤ H`: it is a pricing
measure of the Black–Scholes market with `σ = 1`, rate `0` and drift `θ` at the horizon `v T`
(`BlackScholes.isPricingMeasure_constGirsanovMeasure`), whose deflated asset frozen at `v T`, read
along the monotone clock `v` (`Martingale.indexComap`), is the deflated asset of the clocked market
frozen at `T`. -/
theorem isPricingMeasure_constGirsanovMeasure {T H : ℝ≥0} (hTH : v T ≤ H) :
    (market μ hW.measurable S_0 r θ hv).IsPricingMeasure T
      (BlackScholes.constGirsanovMeasure hW θ H) := by
  have h := BlackScholes.isPricingMeasure_constGirsanovMeasure hW (S_0 := S_0) (m := θ)
    (r := 0) one_ne_zero hTH
  rw [sub_zero, div_one] at h
  refine ⟨h.isProb, h.ac, h.ac', fun _ ↦ ?_⟩
  have hf : (fun t ↦ (market μ hW.measurable S_0 r θ hv).deflated () (min t T)) =
      fun t ↦ (BlackScholes.market μ hW.measurable S_0 θ 0 1).deflated () (min (v t) (v T)) := by
    funext t
    rw [deflated_market_eq_blackScholes, hv.map_min]
  rw [hf]
  exact (h.martingale ()).indexComap hv

/-- **The European call in the clocked market** is worth the Black–Scholes formula of the total
variance `v(T)`: `S₀ Φ(d₁) − K' Φ(d₂)` for the deflated strike `K' = K e^{−rT}`, with `σ = 1`,
rate `0` and maturity `v(T)`, under the Girsanov pricing measure of `θ` at a horizon `H ≥ v(T)`
(`isPricingMeasure_constGirsanovMeasure`), whatever `θ`. The call pays `(S_T − K)⁺` with
`S_T = e^{rT} S₀ exp((θ − 1/2) v(T) + W_{v(T)})` and is discounted by `e^{−rT}`, so its price is
that of the Black–Scholes call on the deflated asset, `value_europeanCall_physical`. -/
theorem price_europeanCall_constGirsanovMeasure {K : ℝ} {T H : ℝ≥0} (hTH : v T ≤ H)
    (hS₀ : 0 < S_0) (hK : 0 < K) (hT : 0 < (v T : ℝ)) :
    (market μ hW.measurable S_0 r θ hv).price (BlackScholes.constGirsanovMeasure hW θ H)
        (europeanCall K T)
      = S_0 * Phi (bsd1 S_0 (K * Real.exp (-r * T)) 0 1 (v T))
        - K * Real.exp (-r * T) * Phi (bsd2 S_0 (K * Real.exp (-r * T)) 0 1 (v T)) := by
  have hBS := BlackScholes.value_europeanCall_physical hW (S_0 := S_0) (m := θ) (r := 0)
    (σ := 1) (K := K * Real.exp (-r * T)) hTH hS₀ (mul_pos hK (Real.exp_pos _)) one_pos hT
  rw [sub_zero, div_one, europeanCall, Contract.value_pay] at hBS
  have hmax (x : ℝ) : Real.exp (-r * T) * max (Real.exp (r * T) * x - K) 0
      = max (x - K * Real.exp (-r * T)) 0 := by
    have h : Real.exp (-r * T) * Real.exp (r * T) = 1 := by
      rw [← Real.exp_add]; simp
    rw [mul_max_of_nonneg _ _ (Real.exp_pos _).le, mul_zero]
    congr 1
    linear_combination x * h
  have hint : ∫ ω, (market μ hW.measurable S_0 r θ hv).deflator T ω *
        (europeanCallPayoff K T).eval (scenarioAt (market μ hW.measurable S_0 r θ hv).asset ω)
          ∂BlackScholes.constGirsanovMeasure hW θ H
      = ∫ ω, Real.exp (-(0 : ℝ) * (v T : ℝ)) *
        (europeanCallPayoff (K * Real.exp (-r * T)) (v T)).eval
          (scenarioAt (BlackScholes.pathAssets S_0 θ 1 W) ω)
          ∂BlackScholes.constGirsanovMeasure hW θ H := by
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    simp only [deflator_market]
    simp only [europeanCallPayoff, Payoff.eval, scenarioAt, market]
    rw [hmax]
    simp
  rw [Market.price_contract, europeanCall, Contract.value_pay]
  refine hint.trans (hBS.trans ?_)
  simp

section Uniqueness

variable (hWcont : ∀ ω, Continuous fun t ↦ W t ω) {T : ℝ≥0} {Q : Measure Ω}

include hWcont

/-- **The pricing measure of the clocked market is unique on the information at `T`.** For a
Brownian motion with continuous paths, `S₀ ≠ 0` and a clock that is continuous on `[0, T]` and
starts at `0`, every pricing measure agrees on `𝓕 T` with the Girsanov measure of `θ` at any
horizon `H ≥ v T`. Nothing is asked of its density. In clock time it is a pricing measure of a
Black–Scholes market (`isPricingMeasure_blackScholes`), where
`BlackScholes.trim_eq_of_isPricingMeasure` applies. -/
theorem trim_eq_of_isPricingMeasure (hS₀ : S_0 ≠ 0) (hv₀ : v 0 = 0)
    (hvc : ContinuousOn v (Set.Icc 0 T)) {H : ℝ≥0} (hTH : v T ≤ H)
    (hQ : (market μ hW.measurable S_0 r θ hv).IsPricingMeasure T Q) :
    Q.trim ((market μ hW.measurable S_0 r θ hv).𝓕.le T) =
      (BlackScholes.constGirsanovMeasure hW θ H).trim
        ((market μ hW.measurable S_0 r θ hv).𝓕.le T) := by
  have h := BlackScholes.trim_eq_of_isPricingMeasure hW hWcont hS₀ one_ne_zero hTH
    (isPricingMeasure_blackScholes hv₀ hvc hQ)
  rwa [sub_zero, div_one] at h

/-- For `W` with continuous paths, `S₀ ≠ 0` and a clock continuous on `[0, T]` from `0`, every
pricing measure of the clocked market gives the same value to a fixed-dated contract whose
observations and payments are known at `T`: its value under the Girsanov measure of `θ` at any
horizon `H ≥ v T`. The value is a price for integrable discounted cash flows. -/
theorem price_eq_of_isPricingMeasure (hS₀ : S_0 ≠ 0) (hv₀ : v 0 = 0)
    (hvc : ContinuousOn v (Set.Icc 0 T)) {H : ℝ≥0} (hTH : v T ≤ H)
    (hQ : (market μ hW.measurable S_0 r θ hv).IsPricingMeasure T Q)
    {c : Contract Unit} (hfix : c.FixedDated) (hobs : ∀ p ∈ c.obsList, p.2 ≤ T)
    (hdates : ∀ t ∈ c.dates, t ≤ T) :
    (market μ hW.measurable S_0 r θ hv).price Q c =
      (market μ hW.measurable S_0 r θ hv).price (BlackScholes.constGirsanovMeasure hW θ H) c :=
  Market.price_contract_eq_of_trim_eq hfix hobs hdates _
    (trim_eq_of_isPricingMeasure hW hv hWcont hS₀ hv₀ hvc hTH hQ)

/-- **The European call under any pricing measure of the clocked market** is worth the
Black–Scholes formula of the total variance `v(T)` at the deflated strike `K e^{−rT}`, for
`S₀, K, v(T) > 0`, when `W` has continuous paths and the clock is continuous on `[0, T]` from `0`.
Under the Girsanov measure `price_europeanCall_constGirsanovMeasure` gives this value without the
conditions on the paths and on the clock. -/
theorem price_europeanCall_of_isPricingMeasure {K : ℝ} (hS₀ : 0 < S_0) (hK : 0 < K)
    (hv₀ : v 0 = 0) (hvc : ContinuousOn v (Set.Icc 0 T)) (hT : 0 < (v T : ℝ))
    (hQ : (market μ hW.measurable S_0 r θ hv).IsPricingMeasure T Q) :
    (market μ hW.measurable S_0 r θ hv).price Q (europeanCall K T)
      = S_0 * Phi (bsd1 S_0 (K * Real.exp (-r * T)) 0 1 (v T))
        - K * Real.exp (-r * T) * Phi (bsd2 S_0 (K * Real.exp (-r * T)) 0 1 (v T)) := by
  refine (price_eq_of_isPricingMeasure hW hv hWcont hS₀.ne' hv₀ hvc le_rfl hQ
    (c := europeanCall K T) ?_ ?_ ?_).trans
      (price_europeanCall_constGirsanovMeasure hW hv le_rfl hS₀ hK hT)
  · simp [europeanCall, Contract.FixedDated]
  · simp [BlackScholes.obsList_europeanCall]
  · simp [europeanCall, Contract.dates]

end Uniqueness

end MathFinLib.Contracts.TimeDepVol
