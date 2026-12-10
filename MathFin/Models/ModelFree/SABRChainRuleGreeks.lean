/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye, Raphael Coelho
-/
module

public import MathFin.Models.BlackScholes.VolChainRule
public import MathFin.Models.BlackScholes.Market
public import MathFin.Models.StochVol.SABRImpliedVol

/-!
# SABR chain-rule Greeks: at-the-money and fixed-strike

Hagan, Kumar, Lesniewski & Woodward, "Managing Smile Risk," *Wilmott Magazine*,
September 2002, pp. 84-108, §3.2: a European option `V = BS(f, K, σ_B(K, f), t_ex)` (eq. 3.5)
has price sensitivities that combine the ordinary Black-Scholes sensitivity with the vol smile's
own movement, `Δ_SABR = Δ_BS + Λ_BS · ∂σ_B/∂f` (eq. 3.9) and `Λ_SABR^α = Λ_BS · ∂σ_B/∂α`
(eq. 3.6). This file proves the backbone-convention chain rule: the Black call with strike held
fixed at `K = f` and the spot `s` moving, priced at the ATM-vol curve evaluated at the spot,
`σ_ATM(s) = sabrATMVol s α β ρ ν tex` (eq. 2.18 read as a function of the forward alone, the
"backbone" of `SABRImpliedVol.lean`), and the same for `α` moving. The Delta is the Delta under a
"vol re-marks along the backbone" convention.

## Main results

* The general chain rules `hasDerivAt_bsV_S_chainRule` and `hasDerivAt_bsV_param_chainRule`
  (vol a differentiable function of the spot, resp. of a parameter) are in
  `BlackScholes/VolChainRule.lean`; this file instantiates them at `sabrATMVol`.
* `differentiableAt_sabrATMVol_F`, `differentiableAt_sabrATMVol_alpha` — the closed form
  `sabrATMVol` is differentiable in `f` (for `f > 0`) and in `α`.
* `sabrATMVol_bsV_delta_chainRule`, `sabrATMVol_bsV_vega_chainRule` — the two combined, with the
  vol's slope written `deriv`: the derivative at `s = f` of
  `s ↦ bsV f 0 (sabrATMVol s α β ρ ν tex) s tex` and of
  `a ↦ bsV f 0 (sabrATMVol f a β ρ ν tex) f tex`.
* `sabrATMVol_marketPrice_delta_chainRule`, `sabrATMVol_marketPrice_vega_chainRule` — the same
  two derivatives for the Black-Scholes market's call price at rate `0`.
* `sabrImpliedVol_bsV_delta_chainRule`, `sabrImpliedVol_bsV_vega_chainRule` — the **fixed-strike**
  chain rules (eq. 3.9 and eq. 3.6 at general `K`): the same two identities for the vol read as
  the smile `s ↦ σ_B(K, s)` with the strike `K` held fixed, at a spot `S ≠ K`. They rest on
  `differentiableAt_sabrImpliedVol_F` / `differentiableAt_sabrImpliedVol_alpha`
  (`StochVol/SABRImpliedVol.lean`), the differentiability of the smile away from the diagonal;
  that differentiability in turn rests on the slope `hasDerivAt_sabrX` of Hagan's `x(z)` and
  its sign fact `sabrX_ne_zero`. The second derivative `hasDerivAt_deriv_sabrX` is proved in
  the same file as auxiliary machinery (no proof here consumes it; it is where a second-order
  fixed-strike calculus would start).
* `sabrImpliedVol_marketPrice_delta_chainRule`, `sabrImpliedVol_marketPrice_vega_chainRule` — the
  same two fixed-strike derivatives for the Black-Scholes market's call price at rate `0`.
* `sabrImpliedVol_bsV_price_tendsto_atm` — the diagonal reduction: as the strike `K` tends to
  the spot `S`, the fixed-strike price family tends to the ATM price family of
  `sabrATMVol_bsV_delta_chainRule`.

## Scope

The ATM Delta is not eq. 3.9 at `K = f`: eq. 3.9 differentiates the fixed-strike smile
`f ↦ σ_B(K, f)`, the ATM Delta differentiates the ATM curve `f ↦ σ_B(f, f)`; the two agree at
`f = K` but their slopes differ by the smile's ATM strike-slope. The fixed-strike chain rules
proved below are eq. 3.9 and eq. 3.6 at general `K ≠ S`. What remains open here: eq. 3.10
(the `σ_ATM, β, ρ, ν` parametrization, where `α` re-marks to hold `σ_ATM` fixed as `f` moves);
and the *slope-level* reduction at the diagonal — the fixed-strike smile's value reduces to
eq. 2.18 as `K → S` (`sabrImpliedVol_bsV_price_tendsto_atm`), and the Vega's vol-slope reduces
with it, but the Delta's does not: the limit of `∂σ_B/∂f` as `K → S` differs from the ATM
curve's slope by the smile's strike-slope `∂σ_B/∂K` (this difference is disclosed, not
formalized as a theorem). The smile is differentiable only off the diagonal
(`differentiableAt_sabrImpliedVol_F`); at `S = K` its `z / x(z)` factor is `0/0`.

## References

* [P. S. Hagan, D. Kumar, A. S. Lesniewski and D. E. Woodward,
  *Managing smile risk*][HaganKumarLesniewskiWoodward2002], §3.2, eqs. 3.5, 3.6, 3.9

## Tags

SABR, chain rule, Greeks, delta, vega, at-the-money, Frechet derivative, implied volatility,
MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFin

open MeasureTheory ProbabilityTheory Real Filter Topology

/-! ### The ATM-vol curve is differentiable -/

/-- `sabrATMVol` (eq. 2.18) is differentiable in the forward, for `f > 0`. -/
theorem differentiableAt_sabrATMVol_F {f α β ρ ν tex : ℝ} (hf : 0 < f) :
    DifferentiableAt ℝ (fun x ↦ sabrATMVol x α β ρ ν tex) f := by
  have h1 : f ^ (1 - β) ≠ 0 := (Real.rpow_pos_of_pos hf _).ne'
  have h2 : f ^ (2 - 2 * β) ≠ 0 := (Real.rpow_pos_of_pos hf _).ne'
  unfold sabrATMVol sabrBackbone
  fun_prop (disch := first | assumption | exact Or.inl hf.ne')

/-- `sabrATMVol` (eq. 2.18) is differentiable in `α` (a polynomial in `α`, with no `α`-dependent
rpow base). -/
theorem differentiableAt_sabrATMVol_alpha {f β ρ ν tex : ℝ} (α : ℝ) :
    DifferentiableAt ℝ (fun a ↦ sabrATMVol f a β ρ ν tex) α := by
  unfold sabrATMVol sabrBackbone
  fun_prop

/-! ### The combined chain-rule Greeks -/

/-- **The SABR ATM chain-rule Delta**: the derivative at spot `s = f` of the Black call
with strike held fixed at `K = f`, priced at spot `s` with the ATM vol curve evaluated at
that spot, `σ_ATM(s) = sabrATMVol s α β ρ ν tex` — spot and the vol's own forward-dependence
moving together, strike fixed — equals `Δ_BS + Λ_BS · ∂σ_ATM/∂f`. See the file docstring
for exactly what this is (and is not) relative to Hagan's eq. 3.9. `hσ` is the
positivity of the vol at `f`, needed for the Black-Scholes sensitivities. -/
theorem sabrATMVol_bsV_delta_chainRule {f α β ρ ν tex : ℝ} (hf : 0 < f)
    (hσ : 0 < sabrATMVol f α β ρ ν tex) (htex : 0 < tex) :
    HasDerivAt (fun s ↦ bsV f 0 (sabrATMVol s α β ρ ν tex) s tex)
      (Phi (bsd1 f f 0 (sabrATMVol f α β ρ ν tex) tex)
        + f * gaussianPDFReal 0 1 (bsd1 f f 0 (sabrATMVol f α β ρ ν tex) tex) * Real.sqrt tex *
          deriv (fun x ↦ sabrATMVol x α β ρ ν tex) f)
      f :=
  hasDerivAt_bsV_S_chainRule hf hf hσ htex (differentiableAt_sabrATMVol_F hf)

/-- **The SABR ATM chain-rule Vega**: the derivative, in `α`, of the Black call priced at
the ATM strike `K = f` (spot and strike both fixed at `f`, only `α` moving through the
vol) with vol `σ_ATM = sabrATMVol f α β ρ ν tex`, equals `Λ_BS · ∂σ_ATM/∂α`. This is
Hagan et al.'s eq. 3.6 at `K = f`. -/
theorem sabrATMVol_bsV_vega_chainRule {f α β ρ ν tex : ℝ} (hf : 0 < f)
    (hσ : 0 < sabrATMVol f α β ρ ν tex) (htex : 0 < tex) :
    HasDerivAt (fun a ↦ bsV f 0 (sabrATMVol f a β ρ ν tex) f tex)
      (f * gaussianPDFReal 0 1 (bsd1 f f 0 (sabrATMVol f α β ρ ν tex) tex) * Real.sqrt tex *
        deriv (fun a ↦ sabrATMVol f a β ρ ν tex) α)
      α :=
  hasDerivAt_bsV_param_chainRule hf hf (v := fun a ↦ sabrATMVol f a β ρ ν tex) hσ htex
    (differentiableAt_sabrATMVol_alpha α)

/-! ### The fixed-strike chain rules (eq. 3.9 and eq. 3.6 at general `K`) -/

/-- **The SABR fixed-strike chain-rule Delta** (Hagan-Kumar-Lesniewski-Woodward eq. 3.9):
the derivative at spot `S` of the Black call with strike held fixed at `K`, the spot moving,
and the vol the fixed-strike smile `s ↦ sabrImpliedVol K s α β ρ ν tex` evaluated at the
spot, equals `Δ_BS + Λ_BS · ∂σ_B/∂f` — the ordinary Black-Scholes delta plus the Black vega
times the fixed-strike smile's own slope, which is exactly the identity eq. 3.9 states (its
`∂σ_B(K, f)/∂f` differentiates the forward with the strike fixed). Requires the spot off the
diagonal, `S ≠ K`: the smile is differentiable there
(`differentiableAt_sabrImpliedVol_F`); at `S = K` its `z / x(z)` factor is not even
continuous. Vol positivity at `S` is a hypothesis (`hσ`), as in the ATM statements. -/
theorem sabrImpliedVol_bsV_delta_chainRule {K S α β ρ ν tex : ℝ} (hK : 0 < K) (hS : 0 < S)
    (hKS : S ≠ K) (hρ1 : |ρ| < 1) (hσ : 0 < sabrImpliedVol K S α β ρ ν tex) (htex : 0 < tex) :
    HasDerivAt (fun s ↦ bsV K 0 (sabrImpliedVol K s α β ρ ν tex) s tex)
      (Phi (bsd1 S K 0 (sabrImpliedVol K S α β ρ ν tex) tex)
        + S * gaussianPDFReal 0 1 (bsd1 S K 0 (sabrImpliedVol K S α β ρ ν tex) tex)
          * Real.sqrt tex * deriv (fun s ↦ sabrImpliedVol K s α β ρ ν tex) S) S :=
  hasDerivAt_bsV_S_chainRule hK hS hσ htex (differentiableAt_sabrImpliedVol_F hK hS hKS hρ1)

/-- **The SABR fixed-strike chain-rule Vega** (eq. 3.6 at general `K`): the derivative, in
`α`, of the Black call struck at `K` at spot `S ≠ K`, priced at the fixed-strike smile
value `sabrImpliedVol K S α β ρ ν tex`, equals `Λ_BS · ∂σ_B/∂α`. Eq. 3.6 differentiates
`α` with the strike and forward fixed, which is exactly this statement's `a` moving while
`K` and `S` stay put. -/
theorem sabrImpliedVol_bsV_vega_chainRule {K S α β ρ ν tex : ℝ} (hK : 0 < K) (hS : 0 < S)
    (hKS : S ≠ K) (hρ1 : |ρ| < 1) (hα : α ≠ 0)
    (hσ : 0 < sabrImpliedVol K S α β ρ ν tex) (htex : 0 < tex) :
    HasDerivAt (fun a ↦ bsV K 0 (sabrImpliedVol K S a β ρ ν tex) S tex)
      (S * gaussianPDFReal 0 1 (bsd1 S K 0 (sabrImpliedVol K S α β ρ ν tex) tex)
        * Real.sqrt tex * deriv (fun a ↦ sabrImpliedVol K S a β ρ ν tex) α) α :=
  hasDerivAt_bsV_param_chainRule hK hS hσ htex
    (differentiableAt_sabrImpliedVol_alpha hK hS hKS hρ1 hα)

/-! ### The same Greeks as derivatives of the market price -/

section MarketPrice

open scoped NNReal
open Contracts Contracts.BlackScholes

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {W : ℝ≥0 → Ω → ℝ} {μ : Measure Ω}
  [IsProbabilityMeasure μ] (hW : IsPreBrownianReal W μ) (hWmeas : ∀ t, Measurable (W t))

/-- **The SABR ATM chain-rule Delta is the derivative of the market price.** In the
Black-Scholes market with spot `s`, rate `0` and the SABR ATM vol `σ_ATM(s)` as its volatility,
the price of the European call struck at `f` under the Girsanov pricing measure of the constant
price of risk `m / σ_ATM(s)` (the measure moves with `s`) has, at `s = f`, the derivative
`Δ_BS + Λ_BS · ∂σ_ATM/∂f` of `sabrATMVol_bsV_delta_chainRule`. The price is undiscounted
(`r = 0`) and the horizon `H ≥ T` is the Girsanov horizon. -/
theorem sabrATMVol_marketPrice_delta_chainRule {f α β ρ ν m : ℝ} {T H : ℝ≥0} (hTH : T ≤ H)
    (hf : 0 < f) (hσ : 0 < sabrATMVol f α β ρ ν T) (hT : 0 < (T : ℝ)) :
    HasDerivAt (fun s ↦ (market μ hWmeas s m 0 (sabrATMVol s α β ρ ν T)).price
        (constGirsanovMeasure hW hWmeas ((m - 0) / sabrATMVol s α β ρ ν T) H) (europeanCall f T))
      (Phi (bsd1 f f 0 (sabrATMVol f α β ρ ν T) T)
        + f * gaussianPDFReal 0 1 (bsd1 f f 0 (sabrATMVol f α β ρ ν T) T) * Real.sqrt T *
          deriv (fun x ↦ sabrATMVol x α β ρ ν T) f)
      f := by
  refine (sabrATMVol_bsV_delta_chainRule hf hσ hT).congr_of_eventuallyEq ?_
  have hc : ContinuousAt (fun x ↦ sabrATMVol x α β ρ ν T) f :=
    (differentiableAt_sabrATMVol_F hf).continuousAt
  filter_upwards [hc.eventually (lt_mem_nhds hσ), lt_mem_nhds hf] with s hs hsf
  exact price_europeanCall_eq_bsV hW hWmeas hTH (by linarith) hf hs hT

/-- **The SABR ATM chain-rule Vega is the derivative of the market price.** In the
Black-Scholes market with spot `f`, rate `0` and volatility `σ_ATM(a) = sabrATMVol f a ⋯`, the
price of the European call struck at `f` under the Girsanov pricing measure of the constant price
of risk `m / σ_ATM(a)` has, at `a = α`, the derivative `Λ_BS · ∂σ_ATM/∂α` of
`sabrATMVol_bsV_vega_chainRule`. The price is undiscounted (`r = 0`). -/
theorem sabrATMVol_marketPrice_vega_chainRule {f α β ρ ν m : ℝ} {T H : ℝ≥0} (hTH : T ≤ H)
    (hf : 0 < f) (hσ : 0 < sabrATMVol f α β ρ ν T) (hT : 0 < (T : ℝ)) :
    HasDerivAt (fun a ↦ (market μ hWmeas f m 0 (sabrATMVol f a β ρ ν T)).price
        (constGirsanovMeasure hW hWmeas ((m - 0) / sabrATMVol f a β ρ ν T) H) (europeanCall f T))
      (f * gaussianPDFReal 0 1 (bsd1 f f 0 (sabrATMVol f α β ρ ν T) T) * Real.sqrt T *
        deriv (fun a ↦ sabrATMVol f a β ρ ν T) α)
      α := by
  refine (sabrATMVol_bsV_vega_chainRule hf hσ hT).congr_of_eventuallyEq ?_
  have hc : ContinuousAt (fun a ↦ sabrATMVol f a β ρ ν T) α :=
    (differentiableAt_sabrATMVol_alpha α).continuousAt
  filter_upwards [hc.eventually (lt_mem_nhds hσ)] with a ha
  exact price_europeanCall_eq_bsV hW hWmeas hTH hf hf ha hT

/-- **The fixed-strike chain-rule Delta is the derivative of the market price.** In the
Black-Scholes market with spot `s`, rate `0` and the fixed-strike smile
`sabrImpliedVol K s α β ρ ν T` as its volatility (strike `K` held fixed, `s ≠ K`), the price
of the European call struck at `K` under the Girsanov pricing measure of the constant price
of risk `m / sabrImpliedVol K s α β ρ ν T` (the measure moves with `s`) has, at `s = f`, the
derivative of `sabrImpliedVol_bsV_delta_chainRule`. Undiscounted (`r = 0`), Girsanov horizon
`H ≥ T`. -/
theorem sabrImpliedVol_marketPrice_delta_chainRule {K f α β ρ ν m : ℝ} {T H : ℝ≥0}
    (hTH : T ≤ H) (hK : 0 < K) (hf : 0 < f) (hKS : f ≠ K) (hρ1 : |ρ| < 1)
    (hσ : 0 < sabrImpliedVol K f α β ρ ν T) (hT : 0 < (T : ℝ)) :
    HasDerivAt (fun s ↦ (market μ hWmeas s m 0 (sabrImpliedVol K s α β ρ ν T)).price
        (constGirsanovMeasure hW hWmeas ((m - 0) / sabrImpliedVol K s α β ρ ν T) H)
        (europeanCall K T))
      (Phi (bsd1 f K 0 (sabrImpliedVol K f α β ρ ν T) T)
        + f * gaussianPDFReal 0 1 (bsd1 f K 0 (sabrImpliedVol K f α β ρ ν T) T) * Real.sqrt T *
          deriv (fun s ↦ sabrImpliedVol K s α β ρ ν T) f)
      f := by
  refine (sabrImpliedVol_bsV_delta_chainRule hK hf hKS hρ1 hσ hT).congr_of_eventuallyEq ?_
  have hc : ContinuousAt (fun x ↦ sabrImpliedVol K x α β ρ ν T) f :=
    (differentiableAt_sabrImpliedVol_F hK hf hKS hρ1).continuousAt
  filter_upwards [hc.eventually (lt_mem_nhds hσ), lt_mem_nhds hf] with s hs hsf
  exact price_europeanCall_eq_bsV hW hWmeas hTH hsf hK hs hT

/-- **The fixed-strike chain-rule Vega is the derivative of the market price.** In the
Black-Scholes market with spot `f`, rate `0` and volatility `sabrImpliedVol K f a β ρ ν T`
(smile struck at `K ≠ f`, `α` moving), the price of the European call struck at `K` under
the Girsanov pricing measure of the constant price of risk `m / sabrImpliedVol K f a β ρ ν T`
has, at `a = α`, the derivative of `sabrImpliedVol_bsV_vega_chainRule`. Undiscounted. -/
theorem sabrImpliedVol_marketPrice_vega_chainRule {K f α β ρ ν m : ℝ} {T H : ℝ≥0}
    (hTH : T ≤ H) (hK : 0 < K) (hf : 0 < f) (hKS : f ≠ K) (hρ1 : |ρ| < 1) (hα : α ≠ 0)
    (hσ : 0 < sabrImpliedVol K f α β ρ ν T) (hT : 0 < (T : ℝ)) :
    HasDerivAt (fun a ↦ (market μ hWmeas f m 0 (sabrImpliedVol K f a β ρ ν T)).price
        (constGirsanovMeasure hW hWmeas ((m - 0) / sabrImpliedVol K f a β ρ ν T) H)
        (europeanCall K T))
      (f * gaussianPDFReal 0 1 (bsd1 f K 0 (sabrImpliedVol K f α β ρ ν T) T) * Real.sqrt T *
        deriv (fun a ↦ sabrImpliedVol K f a β ρ ν T) α)
      α := by
  refine (sabrImpliedVol_bsV_vega_chainRule hK hf hKS hρ1 hα hσ hT).congr_of_eventuallyEq ?_
  have hc : ContinuousAt (fun a ↦ sabrImpliedVol K f a β ρ ν T) α :=
    (differentiableAt_sabrImpliedVol_alpha hK hf hKS hρ1 hα).continuousAt
  filter_upwards [hc.eventually (lt_mem_nhds hσ)] with a ha
  exact price_europeanCall_eq_bsV hW hWmeas hTH hf hK ha hT

end MarketPrice

/-! ### The diagonal reduction to the ATM chain rules -/

/-- **At the diagonal the fixed-strike price family reduces to the ATM one**: as the strike
`K` tends to the spot `S` (through `K ≠ S`), the fixed-strike price
`bsV K 0 (sabrImpliedVol K S ⋯) S tex` tends to the ATM price
`bsV S 0 (sabrATMVol S ⋯) S tex` — the price function whose derivative is
`sabrATMVol_bsV_delta_chainRule`. This is the bridge showing the fixed-strike family
generalizes the landed ATM chain rules rather than paralleling them: on the diagonal the
smile's value is eq. 2.18 (`tendsto_sabrImpliedVol_atm`). The slope-level reduction holds for
the Vega's vol-slope but not the Delta's (see the file docstring's Scope section). ATM vol
positivity at `S` is a hypothesis (`hσatm`), as elsewhere in the module. -/
theorem sabrImpliedVol_bsV_price_tendsto_atm {S α β ρ ν tex : ℝ} (hS : 0 < S) (hα : α ≠ 0)
    (hν : ν ≠ 0) (hρ : ρ ≠ 1) (hσatm : 0 < sabrATMVol S α β ρ ν tex) (htex : 0 < tex) :
    Tendsto (fun K ↦ bsV K 0 (sabrImpliedVol K S α β ρ ν tex) S tex) (𝓝[≠] S)
      (𝓝 (bsV S 0 (sabrATMVol S α β ρ ν tex) S tex)) := by
  have hσ := tendsto_sabrImpliedVol_atm (f := S) (α := α) (β := β) (ρ := ρ) (ν := ν)
    (tex := tex) hS hα hν hρ
  have hK : Tendsto (fun K ↦ K) (𝓝[≠] S) (𝓝 S) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hpair : Tendsto (fun K ↦ (K, sabrImpliedVol K S α β ρ ν tex)) (𝓝[≠] S)
      (𝓝 (S, sabrATMVol S α β ρ ν tex)) := by
    rw [nhds_prod_eq]
    exact hK.prodMk hσ
  have hcont : ContinuousAt (fun p : ℝ × ℝ ↦ bsV p.1 0 p.2 S tex)
      (S, sabrATMVol S α β ρ ν tex) := by
    have hp1 : (S, sabrATMVol S α β ρ ν tex).1 ≠ 0 := hS.ne'
    have hSS : S / (S, sabrATMVol S α β ρ ν tex).1 ≠ 0 := div_ne_zero hS.ne' hS.ne'
    have hσ0 : sabrATMVol S α β ρ ν tex ≠ 0 := ne_of_gt hσatm
    have hsqtex : Real.sqrt tex ≠ 0 := (Real.sqrt_pos.mpr htex).ne'
    have hprod : (S, sabrATMVol S α β ρ ν tex).2 * Real.sqrt tex ≠ 0 := mul_ne_zero hσ0 hsqtex
    have hbsd1 : ContinuousAt (fun p : ℝ × ℝ ↦ bsd1 S p.1 0 p.2 tex)
        (S, sabrATMVol S α β ρ ν tex) := by
      unfold bsd1
      fun_prop (disch := first | assumption | exact Or.inl hS.ne')
    have hbsd2 : ContinuousAt (fun p : ℝ × ℝ ↦ bsd2 S p.1 0 p.2 tex)
        (S, sabrATMVol S α β ρ ν tex) := by
      unfold bsd2 bsd1
      fun_prop (disch := first | assumption | exact Or.inl hS.ne')
    have hP1 : ContinuousAt (fun p : ℝ × ℝ ↦ Phi (bsd1 S p.1 0 p.2 tex))
        (S, sabrATMVol S α β ρ ν tex) :=
      ContinuousAt.comp (g := Phi) (f := fun p : ℝ × ℝ ↦ bsd1 S p.1 0 p.2 tex)
        (x := (S, sabrATMVol S α β ρ ν tex))
        (hasDerivAt_Phi (bsd1 S S 0 (sabrATMVol S α β ρ ν tex) tex)).continuousAt hbsd1
    have hP2 : ContinuousAt (fun p : ℝ × ℝ ↦ Phi (bsd2 S p.1 0 p.2 tex))
        (S, sabrATMVol S α β ρ ν tex) :=
      ContinuousAt.comp (g := Phi) (f := fun p : ℝ × ℝ ↦ bsd2 S p.1 0 p.2 tex)
        (x := (S, sabrATMVol S α β ρ ν tex))
        (hasDerivAt_Phi (bsd2 S S 0 (sabrATMVol S α β ρ ν tex) tex)).continuousAt hbsd2
    unfold bsV
    fun_prop (disch := first | assumption | exact Or.inl hS.ne')
  refine Filter.Tendsto.congr' ?_ (hcont.tendsto.comp hpair)
  filter_upwards [self_mem_nhdsWithin] with K _
  rfl

end MathFin
