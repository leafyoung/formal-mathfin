/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import Mathlib
public import MathFin.Futures.Black76Greeks
public import MathFin.BlackScholes.BachelierGreeks
public import MathFin.Foundations.NormalQuantile

/-!
# At-the-money vega at zero volatility (Black-76 and Bachelier)

The vega formulas `hasDerivAt_blackV_sigma` and `hasDerivAt_bachelierV_sigma` hold for `σ > 0`.
At the money they extend to every `σ`, including `σ = 0`, and the zero-volatility vega is not `0`:

* **Black-76**: at strike `K = F`, `d₁ = σ√T/2` for every `σ` (`bsd1_atm`), so the price is
  `e^{-rT} · F · (2Φ(σ√T/2) − 1)` (`blackV_atm`), differentiable in `σ` everywhere with
  derivative `e^{-rT} · F · ϕ(σ√T/2) · √T` (`hasDerivAt_blackV_sigma_atm`). At `σ = 0` the price
  is the zero-volatility value `0` (`blackV_atm_zero_vol`), its right derivative there is
  `e^{-rT} · F · ϕ(0) · √T` (`hasDerivWithinAt_blackV_sigma_atm_zero`), which is positive
  (`blackVega_atm_zero_vol_pos`), and the vega for `σ > 0` tends to that value as `σ ↓ 0`
  (`tendsto_deriv_blackV_sigma_atm_zero`).
* **Bachelier**: at strike `K = S` the undiscounted price is `σ · √T · ϕ(0)` for every `σ`
  (`bachelierV_atm`), so the vega is the constant `√T · ϕ(0)` (`hasDerivAt_bachelierV_sigma_atm`).

A vega routine that returns `0` whenever the standard deviation is `0` therefore returns the wrong
value at the money. (Off the money the zero-volatility vega is `0`; that case is not stated here.)
In the standard-deviation parametrization `s = σ√T` used by pricing libraries (take `T = 1`
above), the at-the-money values are `D · F · ϕ(0)` and, after discounting the Bachelier price by
`D`, `D · ϕ(0)`, where `ϕ(0) = 1/√(2π)`.
-/

@[expose] public section

namespace MathFin

open ProbabilityTheory Real Filter Set
open scoped Topology

/-! ### Black-76 -/

/-- At the money, `d₁ = σ√T/2` for every `σ`. At `σ = 0` both sides are `0`. -/
theorem bsd1_atm {F T : ℝ} (hF : 0 < F) (hT : 0 < T) (σ : ℝ) :
    bsd1 F F 0 σ T = σ * √T / 2 := by
  rcases eq_or_ne σ 0 with rfl | hσ
  · simp [bsd1]
  · have hs : √T ≠ 0 := (Real.sqrt_pos.mpr hT).ne'
    rw [bsd1, div_self hF.ne', Real.log_one, div_eq_iff (mul_ne_zero hσ hs)]
    linear_combination (-(σ ^ 2) / 2) * Real.mul_self_sqrt hT.le

/-- **The at-the-money Black-76 price**, for every `σ`: `e^{-rT} · F · (2Φ(σ√T/2) − 1)`. -/
theorem blackV_atm {F T : ℝ} (hF : 0 < F) (hT : 0 < T) (r σ : ℝ) :
    blackV F σ r F T = Real.exp (-(r * T)) * F * (2 * Phi (σ * √T / 2) - 1) := by
  have h2 : bsd2 F F 0 σ T = -(σ * √T / 2) := by rw [bsd2, bsd1_atm hF hT]; ring
  rw [blackV, bsV, bsd1_atm hF hT, h2, zero_mul, neg_zero, Real.exp_zero, mul_one]
  linear_combination (-(Real.exp (-(r * T)) * F)) * Phi_add_Phi_neg (σ * √T / 2)

/-- At zero volatility the at-the-money Black-76 price is the discounted payoff
`e^{-rT} · max (F − F) 0 = 0`. -/
theorem blackV_atm_zero_vol {F T : ℝ} (hF : 0 < F) (hT : 0 < T) (r : ℝ) :
    blackV F 0 r F T = 0 := by
  rw [blackV_atm hF hT]; simp [Phi_zero]

/-- **At-the-money Black-76 vega, for every `σ`**: `∂_σ V_B = e^{-rT} · F · ϕ(σ√T/2) · √T`.
For `σ > 0` this is `hasDerivAt_blackV_sigma` at `K = F`; the point is that it also holds at
`σ = 0`. -/
theorem hasDerivAt_blackV_sigma_atm {F T : ℝ} (hF : 0 < F) (hT : 0 < T) (r σ : ℝ) :
    HasDerivAt (fun s ↦ blackV F s r F T)
      (Real.exp (-(r * T)) * F * gaussianPDFReal 0 1 (σ * √T / 2) * √T) σ := by
  have hd : HasDerivAt (fun s : ℝ ↦ s * √T / 2) (√T / 2) σ := by
    simpa using ((hasDerivAt_id σ).mul_const √T).div_const 2
  have h := (((hasDerivAt_Phi (σ * √T / 2)).comp σ hd).const_mul 2).sub_const 1
    |>.const_mul (Real.exp (-(r * T)) * F)
  rw [funext fun s ↦ blackV_atm hF hT r s]
  exact h.congr_deriv (by ring)

/-- **The zero-volatility at-the-money Black-76 vega**: the right derivative of the price at
`σ = 0` is `e^{-rT} · F · ϕ(0) · √T`, which is positive. -/
theorem hasDerivWithinAt_blackV_sigma_atm_zero {F T : ℝ} (hF : 0 < F) (hT : 0 < T) (r : ℝ) :
    HasDerivWithinAt (fun s ↦ blackV F s r F T)
      (Real.exp (-(r * T)) * F * gaussianPDFReal 0 1 0 * √T) (Ici 0) 0 := by
  simpa using (hasDerivAt_blackV_sigma_atm hF hT r 0).hasDerivWithinAt (s := Ici 0)

/-- **Vega is right-continuous at zero volatility, at the money**: as `σ ↓ 0` the Black-76 vega
tends to `e^{-rT} · F · ϕ(0) · √T`, not to `0`. -/
theorem tendsto_deriv_blackV_sigma_atm_zero {F T : ℝ} (hF : 0 < F) (hT : 0 < T) (r : ℝ) :
    Tendsto (deriv fun s ↦ blackV F s r F T) (𝓝[>] 0)
      (𝓝 (Real.exp (-(r * T)) * F * gaussianPDFReal 0 1 0 * √T)) := by
  rw [funext fun σ ↦ (hasDerivAt_blackV_sigma_atm hF hT r σ).deriv]
  have hc : Continuous fun σ : ℝ ↦
      Real.exp (-(r * T)) * F * gaussianPDFReal 0 1 (σ * √T / 2) * √T := by
    have : Continuous (gaussianPDFReal 0 1) :=
      continuous_iff_continuousAt.2 fun x ↦ (hasDerivAt_gaussianPDFReal_zero_one x).continuousAt
    fun_prop
  simpa using hc.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)))

/-- The zero-volatility at-the-money Black-76 vega is positive. -/
theorem blackVega_atm_zero_vol_pos {F T : ℝ} (hF : 0 < F) (hT : 0 < T) (r : ℝ) :
    0 < Real.exp (-(r * T)) * F * gaussianPDFReal 0 1 0 * √T := by
  have := gaussianPDFReal_pos 0 1 0 one_ne_zero
  have := Real.sqrt_pos.mpr hT
  positivity

/-! ### Bachelier -/

/-- **The at-the-money Bachelier price**, for every `σ`: `σ · √T · ϕ(0)`. At `σ = 0` it is the
zero-volatility payoff `0`. -/
theorem bachelierV_atm (K σ T : ℝ) :
    bachelierV K σ T K = σ * √T * gaussianPDFReal 0 1 0 := by
  simp [bachelierV, bachelierD]

/-- **At-the-money Bachelier vega**: the at-the-money price is linear in `σ`, so its derivative
is the constant `√T · ϕ(0)` at every `σ`, including the zero-volatility point `σ = 0`. -/
theorem hasDerivAt_bachelierV_sigma_atm (K T σ : ℝ) :
    HasDerivAt (fun s ↦ bachelierV K s T K) (√T * gaussianPDFReal 0 1 0) σ := by
  simp_rw [bachelierV_atm]
  simpa using ((hasDerivAt_id σ).mul_const √T).mul_const (gaussianPDFReal 0 1 0)

end MathFin
