/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla, Raphael Coelho, Yang Ye
-/
module

public import MathFinLib.Models.Rates.AffineShortRate
public import MathFinLib.Models.Rates.CIRRiccati
public import MathFinLib.Models.Rates.ShortRateMarket
public import MathFinLib.Probability.Analysis.CondExpAgree
public import MathFinLib.Probability.Brownian.SDE.SquareRootDiffusion

/-!
# The bond price of the Cox–Ingersoll–Ross short rate

The Cox–Ingersoll–Ross short rate is the square-root diffusion `dV = κ(θ − V) dt + ξ √V dB`
(`IsSquareRootDiffusion`). With `κθ ≥ 0`, a start `v₀ ≥ 0` and `ξ ≠ 0`, the affine formula of
`Models/Rates/CIRRiccati.lean` is the bond price:

`𝔼[exp(−∫₀ᵀ V_s ds)] = exp(A(T) − B(T) v₀)`   (`cirBondPrice_eq`),

and at a later time, for the information `ℱ_t`,

`𝔼[exp(−∫₀ᵀ V_s ds) | ℱ_t] = exp(−∫₀ᵗ V_s ds) · exp(A(T − t) − B(T − t) V_t)`
(`cirBondPrice_condExp`).

The filtration is any one for which the driving processes are independent Brownian motions. The rate
may be driven by several of them, as `√V ∑ⱼ βⱼ dBʲ`; the price depends on `ξ² = ∑ⱼ βⱼ²` only.

The model is the affine short rate `AffineShortRate.cir` (`Models/Rates/AffineShortRate.lean`), and
the price is its general bond price for a nonnegative rate, with the loadings `A(T − t)` and
`B(T − t)`, whose Riccati equations are `hasDerivAt_cirBond_riccati`.

## The boundary at zero

The Feller condition `ξ² ≤ 2κθ` is not assumed: `V` may reach `0`, and with `θ = 0` it stays there.
The bond function is smooth on the whole line, so Itô's formula holds for it through every visit of
`V` to `0`. The sign of `V` matters in two places: `(ξ√v)² = ξ² v` holds for `v ≥ 0` only, and
`exp(A − B v)` is bounded for `v ≥ 0` only.

## Where the hypotheses are used

`κθ ≥ 0` and a nonnegative start give `V ≥ 0`. `ξ ≠ 0` is needed for the formula: `A(T)` has `ξ²`
in the denominator. At `ξ = 0` the rate is deterministic, and with Mathlib's `x / 0 = 0` the
formula gives `1` for `v₀ = 0`, `κ, θ > 0`, where the bond is worth less than `1`
(`cirBondFormula_junk_at_zero_vol`).

## Main results

* `isBondLoading_cir`, `isSolution_cir`: the closed form and the square-root diffusion as the bond
  loadings and a short rate of the affine model.
* `cirBondPrice_condExp`, `cirBondPrice_eq`: the formula given `ℱ_t` and at time `0`.
* `price_fixedFlows_cir`, `price_zeroCouponBond_cir`: the coupon bond and the zero-coupon bond as
  market prices in the market of the CIR short rate.
* `cirMarket_asset_ae_eq`: the closed form of the traded bond.

The rate has to solve its equation on every horizon for a market with bonds of all maturities;
`exists_isSquareRootDiffusion` gives such a process. The pricing measure is the reference measure
(`Market.isPricingMeasure_ofShortRate`).

## References

* [J. C. Cox, J. E. Ingersoll and S. A. Ross, *A theory of the term structure of interest
  rates*][CoxIngersollRoss1985]
* [D. Brigo and F. Mercurio, *Interest Rate Models --- Theory and Practice*][BrigoMercurio2006]
* [S. Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], §12.3, Theorem 12.10 (the
  affine model)

## Tags

Cox–Ingersoll–Ross, CIR model, zero-coupon bond, affine term structure, square-root diffusion,
Feller condition, Feynman–Kac formula, MSC 91G30, MSC 60H30, MSC 60J60, JEL E43, JEL G12
-/

@[expose] public section

namespace MathFinLib.Rates

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathFinLib.AdaptedDrift MathFinLib.Contracts
open MathFinLib.FilteredIto
open scoped NNReal

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [Fintype J] {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ} {hB : IsBrownianFamily B ℱ μ}
  {κ θ ξ : ℝ} {β : J → ℝ} {V : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
  (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hβ : ∑ j, β j ^ 2 = ξ ^ 2) (hξ : ξ ≠ 0)
  (hκθ : 0 ≤ κ * θ)

/-! ### The affine model -/

/-- **The bond loadings of the CIR model**: for `ξ ≠ 0`, the closed forms `A(T − t)` and `B(T − t)`
of `Models/Rates/CIRRiccati.lean` are the bond loadings of maturity `T` of
`dr = κ(θ − r) dt + ξ √r dW`. -/
theorem isBondLoading_cir (κ θ : ℝ) {ξ : ℝ} (hξ : ξ ≠ 0) (T : ℝ) :
    (AffineShortRate.cir κ θ ξ).IsBondLoading T (fun s ↦ cirBondA κ θ ξ (T - s))
      fun s ↦ cirBondB κ ξ (T - s) where
  level s _ := ((hasDerivAt_cirBond_riccati κ θ hξ (T - s)).2.comp_const_sub T s).hasDerivWithinAt
    |>.congr_deriv (by simp only [AffineShortRate.cir]; ring)
  slope s _ := ((hasDerivAt_cirBond_riccati κ θ hξ (T - s)).1.comp_const_sub T s).hasDerivWithinAt
    |>.congr_deriv (by simp only [AffineShortRate.cir]; ring)
  level_end := by rw [sub_self, cirBondA_zero]
  slope_end := by rw [sub_self, cirBondB_zero]

include hBc hβ in
/-- **The square-root diffusion is an affine short rate**: a solution of
`dV = κ(θ − V) dt + √V ∑ⱼ βⱼ dBʲ` on `[0, T]`, for Brownian motions with continuous paths, that is
nonnegative there, almost surely, is a short rate of the CIR model with `ξ² = ∑ⱼ βⱼ²`. -/
theorem isSolution_cir {y : Ω → ℝ} (hV : IsSquareRootDiffusion hB κ θ β T y V)
    (h0 : ∀ᵐ ω ∂μ, ∀ t ≤ T, 0 ≤ V t ω) :
    (AffineShortRate.cir κ θ ξ).IsSolution hB T V fun j s ω ↦ β j * √(V s ω) where
  adapted := hV.adapted
  continuous := hV.continuous
  hasItoDifferential := (hV.hasItoDifferential hBc).congr (ae_of_all _ fun _ _ _ ↦ rfl)
    (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ by
      simp only [AffineShortRate.drift, AffineShortRate.cir]; ring)
    fun _ ↦ ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl
  sum_sq := h0.mono fun ω h t ht ↦ by
    simp only [mul_pow, Real.sq_sqrt (h t ht), ← Finset.sum_mul, hβ, AffineShortRate.rateVariance,
      AffineShortRate.cir, zero_add]

include hBc hβ hξ hκθ

/-! ### The bond price -/

/-- **The CIR bond price at time `t`.** Let `V` solve `dV = κ(θ − V) dt + √V ∑ⱼ βⱼ dBʲ` on `[0, T]`
from a start that is almost surely nonnegative, with `κθ ≥ 0` and `∑ⱼ βⱼ² = ξ² ≠ 0`. For `t ≤ T`,
`𝔼[exp(−∫₀ᵀ V) | ℱ_t] = exp(−∫₀ᵗ V) · exp(A(T − t) − B(T − t) V_t)` almost surely: the price at `t`
of one unit paid at `T` is `cirBondFormula κ θ ξ V_t (T − t)`. The Feller condition is not needed.
The measure is read as the pricing measure. -/
theorem cirBondPrice_condExp {y : Ω → ℝ} (hV : IsSquareRootDiffusion hB κ θ β T y V)
    (hy : ∀ᵐ ω ∂μ, 0 ≤ y ω) {t : ℝ≥0} (ht : t ≤ T) :
    μ[fun ω ↦ Real.exp (-driftPath V T ω) | ℱ t] =ᵐ[μ] fun ω ↦
      Real.exp (-driftPath V t ω) * cirBondFormula κ θ ξ (V t ω) (T - t : ℝ≥0) := by
  have h0 := hV.ae_forall_nonneg hBc hκθ hy
  have h := (isSolution_cir hBc hβ hV h0).condExp_discount_of_le (c := 0) hBc
    (isBondLoading_cir κ θ hξ T) continuousOn_const continuousOn_const h0
    (fun s hs ↦ cirBondB_nonneg _ _ (sub_nonneg.2 hs.2)) ht
  simpa only [cirBondFormula, NNReal.coe_sub ht] using h

variable {v₀ : ℝ} (hv₀ : 0 ≤ v₀)
include hv₀

/-- **The CIR bond price**: `𝔼[exp(−∫₀ᵀ V_s ds)] = exp(A(T) − B(T) v₀)` for the solution `V` on
`[0, T]` of `dV = κ(θ − V) dt + √V ∑ⱼ βⱼ dBʲ`, `V₀ = v₀`, with `κθ, v₀ ≥ 0` and `∑ⱼ βⱼ² = ξ² ≠ 0`.
The Feller condition is not needed. The measure is read as the pricing measure. -/
theorem cirBondPrice_eq (hV : IsSquareRootDiffusion hB κ θ β T (fun _ ↦ v₀) V) :
    ∫ ω, Real.exp (-driftPath V T ω) ∂μ = cirBondFormula κ θ ξ v₀ T := by
  have h : μ[fun ω ↦ Real.exp (-driftPath V T ω) | ℱ 0]
      =ᵐ[μ] fun _ ↦ cirBondFormula κ θ ξ v₀ T := by
    filter_upwards [cirBondPrice_condExp hBc hβ hξ hκθ hV (ae_of_all _ fun _ ↦ hv₀)
      (zero_le : (0 : ℝ≥0) ≤ T), hV.zero_ae hBc] with ω h1 h2
    rw [h1, driftPath_zero, neg_zero, Real.exp_zero, one_mul, h2, tsub_zero]
  exact integral_eq_of_condExp_ae_eq_const (ℱ.le 0) h

/-! ### The market of the CIR short rate -/

section Market

variable {ι : Type*} (τ : ι → ℝ≥0)
  (hV : ∀ T, IsSquareRootDiffusion hB κ θ β T (fun _ ↦ v₀) V)
include hV

/-- **A coupon bond in the CIR model is a market price**: in the market of the CIR short rate, whose
numéraire is the bank account `exp ∫₀ᵗ V` and whose assets are zero-coupon bonds of maturities `τ`,
the schedule paying `cᵢ` at `tᵢ` is worth `∑ exp(A(tᵢ) − B(tᵢ) v₀) cᵢ`. `V` solves the equation on
every horizon (`exists_isSquareRootDiffusion`), and the reference measure is the pricing measure
(`Market.isPricingMeasure_ofShortRate`). -/
theorem price_fixedFlows_cir (t : ℕ → ℝ≥0) (c : ℕ → ℝ) (n : ℕ) :
    (Market.ofShortRate μ ℱ (driftPath V) τ).price μ (fixedFlows t c n)
      = ∑ i ∈ Finset.range n, cirBondFormula κ θ ξ v₀ (t i) * c i :=
  Market.price_fixedFlows_ofShortRate μ ℱ _ τ
    (fun s ↦ (stronglyAdapted_driftPath_of_isStronglyProgressive
      (hV s).isStronglyPredictable.isStronglyProgressive s).aestronglyMeasurable)
    (fun s ↦ (hV s).integrable_driftPath hBc (memLp_const v₀) le_rfl)
    (ae_of_all _ fun ω ↦ driftPath_zero V ω) t c n (P := fun s ↦ cirBondFormula κ θ ξ v₀ s)
    (fun i _ ↦ cirBondPrice_eq hBc hβ hξ hκθ hv₀ (hV (t i))) fun _ _ ↦ (Real.exp_pos _).ne'

/-- **The market price of one unit paid at `T` is the CIR bond price** `exp(A(T) − B(T) v₀)`, in the
market of the CIR short rate and under its pricing measure. -/
theorem price_zeroCouponBond_cir (T : ℝ≥0) :
    (Market.ofShortRate μ ℱ (driftPath V) τ).price μ (zeroCouponBond T)
      = cirBondFormula κ θ ξ v₀ T := by
  rw [← cirBondPrice_eq hBc hβ hξ hκθ hv₀ (hV T), Market.price_contract, Contract.value_pay]
  simp [Payoff.eval, Market.deflator, Market.ofShortRate, driftPath_zero,
    (hV 0).condExp_driftPath hBc (memLp_const v₀) le_rfl,
    (hV T).condExp_driftPath hBc (memLp_const v₀) le_rfl, Real.exp_neg]

/-- **The closed form of the traded bond**: in the market of the CIR short rate the bond of maturity
`τᵢ` is worth `exp(A(τᵢ − t) − B(τᵢ − t) V_t)` at `t ≤ τᵢ`, and afterwards its proceeds are held in
the bank account: with `s = t ∧ τᵢ`, almost surely the asset at `t` is
`exp(∫ₛᵗ V) · exp(A(τᵢ − s) − B(τᵢ − s) Vₛ)`. -/
theorem cirMarket_asset_ae_eq (i : ι) (t : ℝ≥0) :
    (Market.ofShortRate μ ℱ (driftPath V) τ).asset i t =ᵐ[μ] fun ω ↦
      Real.exp (driftPath V t ω - driftPath V (min t (τ i)) ω)
        * cirBondFormula κ θ ξ (V (min t (τ i)) ω) (τ i - min t (τ i) : ℝ≥0) := by
  filter_upwards [cirBondPrice_condExp hBc hβ hξ hκθ (hV (τ i)) (ae_of_all _ fun _ ↦ hv₀)
    (min_le_right t (τ i))] with ω h
  change Real.exp (μ[driftPath V t | ℱ t] ω)
    * (μ[fun ω ↦ Real.exp (-driftPath V (τ i) ω) | ℱ (min t (τ i))]) ω = _
  rw [(hV t).condExp_driftPath hBc (memLp_const v₀) le_rfl, h, sub_eq_add_neg, Real.exp_add,
    mul_assoc]

end Market

end MathFinLib.Rates
