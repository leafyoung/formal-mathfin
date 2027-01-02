/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, Yang Ye
-/
module

public import MathFinLib.Models.BlackScholes.Dividends
public import MathFinLib.Models.BlackScholes.PathAssets
public import MathFinLib.Pricing.Market
public import MathFinLib.Probability.Brownian.BrownianMartingale
public import MathFinLib.Probability.Brownian.Girsanov.FamilyConstantTheta

/-!
# The quanto correction, derived from a joint-Gaussian FX model and from a market

`Models/BlackScholes/Dividends.quantoForward` *posits* the quanto-adjusted forward
`Ŝ = S₀·exp((r_dom − ρ σ_S σ_FX)·T)` — the drift adjustment `−ρ σ_S σ_FX` is baked into the
definition. This file **derives** it: under the domestic risk-neutral measure the foreign
asset's forward picks up exactly the log-covariance term `−ρ σ_S σ_FX` from the change of
measure that converts the foreign numéraire to the domestic one.

The domestic-measure expectation is the foreign-measure expectation weighted by the FX
Radon–Nikodym density `exp(−σ_FX√T·Z_FX − ½σ_FX²T)` (a Girsanov/Esscher tilt in the FX
driver). With the standard decomposition of the correlated FX driver into the asset driver
plus an independent component, `Z_FX = ρ Z_S + √(1−ρ²) Z_⊥`, the density-weighted expectation
factors through two independent Gaussian MGFs, and the cross-term `ρ σ_S σ_FX` emerges:

  `𝔼[S_T · exp(−σ_FX√T Z_FX − ½σ_FX²T)] = S₀·exp((r_dom − ρ σ_S σ_FX)·T) = quantoForward`.

This is the multi-asset analogue of `MargrabeGrounding` — the correction is *earned* from the
correlation, not assumed. It consumes only the standard-normal MGF and the independence
factorisation of the expectation.

The second half of the file derives the same correction in a market. Two independent Brownian
motions drive a foreign stock `S`, with physical drift `mS`, and an exchange rate `X` (domestic per
foreign), with physical drift `mX`; their noises have correlation `ρ`. The foreign and the domestic
account grow at the rates `rf` and `rd`. A domestic investor trades the foreign account and the
foreign stock at their domestic prices `X e^{rf t}` and `X S` (`QuantoParameters.market`). With the
market price of risk `QuantoParameters.priceOfRisk`, the Girsanov measure `Q` is a pricing measure.
Under `Q` the exchange rate has the drift `rd − rf`, and the stock, in
its own currency, has the drift `rf − ρ σS σX`. So the forward `𝔼_Q[S_T]` is
`quantoForward S₀ rf ρ σS σX T`: the rate in that formula is the foreign one, which the
single-rate model above does not distinguish from the domestic one.

`Q` is one pricing measure of this market; that it is the only one is not proved here. Brownian
motion under `Q` is meant in the sense of `IsBrownianOn`, without path continuity. The
coefficients are constants, both volatilities are nonzero and `ρ² < 1`.

## Main definitions

* `QuantoParameters`: the constants of the two-currency market.
* `QuantoParameters.market`: the market.
* `QuantoParameters.priceOfRisk`: the market price of risk of the two drivers.
* `QuantoParameters.pricingMeasure`: its Girsanov measure.

## Main results

* `quantoOrthogonalLoading_sq` — the squared loading of the density on the independent driver,
  shared with `QuantoOption.lean`.
* `quantoForward_of_gaussian` — the density-weighted foreign expectation of the foreign
  terminal equals `quantoForward`, deriving the `−ρ σ_S σ_FX` drift adjustment.
* `QuantoParameters.isPricingMeasure_pricingMeasure` — the Girsanov measure prices the market.
* `QuantoParameters.foreignAsset_eq`, `QuantoParameters.exchangeRate_eq` — the two drifts under it.
* `QuantoParameters.integral_foreignAsset_eq_quantoForward` — the mean of the foreign stock under
  the domestic pricing measure is `quantoForward` at the foreign rate.

## References

* [Reiner (1992)][Reiner1992]
* [S. Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], ch. 17 §17.2, Theorem 17.4

## Tags

quanto option, quanto adjustment, foreign exchange correlation, change of measure, drift adjustment,
two-currency market, market price of risk, Girsanov theorem,
MSC 91G20, JEL G13, JEL F31
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **The orthogonal FX loading**: with the FX log-driver `Z_FX = ρ Z_S + √(1−ρ²) Z_⊥`, the
coefficient `−σ_FX √(1−ρ²) √T` of the independent driver `Z_⊥` in the exponent of the FX density
squares to `σ_FX² (1−ρ²) T`. It makes the `Z_⊥` factor of the density mean one
(`quantoForward_of_gaussian`, `quantoOption_of_gaussian`). -/
theorem quantoOrthogonalLoading_sq {ρ T : ℝ} (hρ : ρ ^ 2 ≤ 1) (hT : 0 ≤ T) (σ_FX : ℝ) :
    (-(σ_FX * Real.sqrt (1 - ρ ^ 2)) * Real.sqrt T) ^ 2 = σ_FX ^ 2 * (1 - ρ ^ 2) * T := by
  rw [show (-(σ_FX * Real.sqrt (1 - ρ ^ 2)) * Real.sqrt T) ^ 2
      = σ_FX ^ 2 * (Real.sqrt (1 - ρ ^ 2)) ^ 2 * (Real.sqrt T) ^ 2 from by ring,
    Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 1 - ρ ^ 2), Real.sq_sqrt hT]

omit [IsProbabilityMeasure μ] in
/-- **The quanto forward, derived from a joint-Gaussian FX model.** With the foreign terminal
`S_T = S₀·exp((r_dom − σ_S²/2)T + σ_S√T·Z_S)` and the correlated FX log-driver
`Z_FX = ρ Z_S + √(1−ρ²) Z_⊥` (`Z_S`, `Z_⊥` independent `N(0,1)`), the FX-density-weighted
foreign expectation equals the quanto-adjusted forward — the `−ρ σ_S σ_FX` drift adjustment is
the log-covariance produced by the change of measure, not an assumption. -/
theorem quantoForward_of_gaussian
    (S₀ r_dom σ_S σ_FX ρ T : ℝ) (hT : 0 ≤ T) (hρ : ρ ^ 2 ≤ 1)
    {Z_S Z_perp : Ω → ℝ}
    (hZS : HasLaw Z_S (gaussianReal 0 1) μ) (hZperp : HasLaw Z_perp (gaussianReal 0 1) μ)
    (hZSm : Measurable Z_S) (hZperpm : Measurable Z_perp)
    (hindep : IndepFun Z_S Z_perp μ) :
    ∫ ω, (S₀ * Real.exp ((r_dom - σ_S ^ 2 / 2) * T + σ_S * Real.sqrt T * Z_S ω))
        * Real.exp (-(σ_FX * Real.sqrt T)
            * (ρ * Z_S ω + Real.sqrt (1 - ρ ^ 2) * Z_perp ω) - σ_FX ^ 2 * T / 2) ∂μ
      = quantoForward S₀ r_dom ρ σ_S σ_FX T := by
  set E : ℝ := (r_dom - σ_S ^ 2 / 2) * T - σ_FX ^ 2 * T / 2 with hE
  set a : ℝ := (σ_S - ρ * σ_FX) * Real.sqrt T with ha
  set b : ℝ := -(σ_FX * Real.sqrt (1 - ρ ^ 2)) * Real.sqrt T with hb
  -- Pointwise: the integrand is `S₀·exp(E + a·Z_S + b·Z_⊥)`, an exponential affine in the drivers.
  have hpt : (fun ω ↦ (S₀ * Real.exp ((r_dom - σ_S ^ 2 / 2) * T + σ_S * Real.sqrt T * Z_S ω))
        * Real.exp (-(σ_FX * Real.sqrt T)
            * (ρ * Z_S ω + Real.sqrt (1 - ρ ^ 2) * Z_perp ω) - σ_FX ^ 2 * T / 2))
      = fun ω ↦ S₀ * Real.exp (E + a * Z_S ω + b * Z_perp ω) := by
    funext ω
    rw [hE, ha, hb, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  -- Factor the affine form in the two independent drivers via the shared MGF lemma.
  rw [hpt, integral_const_mul, integral_exp_affine_indep hZS hZperp hZSm hZperpm hindep]
  -- Final algebra: the cross-term `−ρ σ_S σ_FX` emerges from `a²`.
  have ha2 : a ^ 2 = (σ_S - ρ * σ_FX) ^ 2 * T := by rw [ha, mul_pow, Real.sq_sqrt hT]
  have hb2 : b ^ 2 = σ_FX ^ 2 * (1 - ρ ^ 2) * T := quantoOrthogonalLoading_sq hρ hT σ_FX
  rw [quantoForward, ha2, hb2, hE,
    show (r_dom - ρ * σ_S * σ_FX) * T
      = ((r_dom - σ_S ^ 2 / 2) * T - σ_FX ^ 2 * T / 2)
        + (σ_S - ρ * σ_FX) ^ 2 * T / 2 + σ_FX ^ 2 * (1 - ρ ^ 2) * T / 2 from by ring]

/-! ### The two-currency market -/

open MathFinLib.Contracts.BlackScholes (pathAssets)
open MathFinLib.FilteredIto (IsBrownianFamily correlatedNoise orthogonalWeight)

/-- **The constants of a two-currency Black–Scholes market.** The foreign stock has spot `S₀`,
physical drift `mS` and volatility `σS`, in foreign currency. The exchange rate, in units of
domestic currency for one unit of foreign currency, has spot `X₀`, physical drift `mX` and
volatility `σX`. The correlation of their noises is `ρ`, and `rd`, `rf` are the domestic and the
foreign interest rate. -/
structure QuantoParameters where
  /-- The spot of the foreign stock, in foreign currency. -/
  S₀ : ℝ
  /-- The spot of the exchange rate, domestic per foreign. -/
  X₀ : ℝ
  /-- The physical drift of the foreign stock. -/
  mS : ℝ
  /-- The physical drift of the exchange rate. -/
  mX : ℝ
  /-- The domestic interest rate. -/
  rd : ℝ
  /-- The foreign interest rate. -/
  rf : ℝ
  /-- The volatility of the foreign stock. -/
  σS : ℝ
  /-- The volatility of the exchange rate. -/
  σX : ℝ
  /-- The correlation of the stock and the exchange rate. -/
  ρ : ℝ

namespace QuantoParameters

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {W : Fin 2 → ℝ≥0 → Ω → ℝ} (p : QuantoParameters)

/-- The foreign stock in foreign currency, `S₀ exp((mS − σS²/2)t + σS W⁰_t)`. -/
noncomputable def foreignAsset (W : Fin 2 → ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ :=
  pathAssets p.S₀ p.mS p.σS (W 0) ()

/-- The exchange rate `X₀ exp((mX − σX²/2)t + σX (ρ W⁰_t + √(1−ρ²) W¹_t))`. -/
noncomputable def exchangeRate (W : Fin 2 → ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ :=
  pathAssets p.X₀ p.mX p.σX (correlatedNoise p.ρ (W 0) (W 1)) ()

/-- **The two-currency market of a domestic investor**: the traded assets are the foreign account
(asset `0`) and the foreign stock (asset `1`), both converted into domestic currency at the exchange
rate, and the numéraire is the domestic account `e^{rd t}`. The exchange rate and the stock in
foreign currency are not themselves domestic assets. -/
noncomputable def market (P : Measure Ω) (hW : ∀ j, StronglyAdapted 𝓕 (W j)) :
    Market (Fin 2) Ω where
  P := P
  𝓕 := 𝓕
  asset := ![fun t ω ↦ p.exchangeRate W t ω * Real.exp (p.rf * t),
    fun t ω ↦ p.exchangeRate W t ω * p.foreignAsset W t ω]
  numeraire t _ := Real.exp (p.rd * t)
  numeraire_pos _ _ := Real.exp_pos _
  asset_adapted i t := by
    have h (j : Fin 2) : Measurable[𝓕 t] (W j t) := (hW j t).measurable
    have h0 := h 0
    have h1 := h 1
    refine Measurable.stronglyMeasurable ?_
    fin_cases i <;>
      simp only [exchangeRate, foreignAsset, pathAssets, correlatedNoise, FilteredIto.linearNoise,
        Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one] <;> fun_prop
  numeraire_adapted _ := stronglyMeasurable_const

/-- The numéraire of the two-currency market is the domestic account. -/
theorem isMoneyMarket_market (hW : ∀ j, StronglyAdapted 𝓕 (W j)) :
    (p.market P hW).IsMoneyMarket p.rd := ⟨fun _ _ ↦ rfl⟩

/-- **The market price of risk of the two drivers.** The first component makes the drift of the
stock `rf − ρ σS σX` and the second makes the drift of the exchange rate `rd − rf`; both traded
assets then have the drift `rd`. This needs `σS ≠ 0`, `σX ≠ 0` and `ρ² < 1`; otherwise a divisor is
zero and the value has no meaning. -/
noncomputable def priceOfRisk : Fin 2 → ℝ :=
  let θ := (p.mS - (p.rf - p.ρ * p.σS * p.σX)) / p.σS
  ![θ, ((p.mX - (p.rd - p.rf)) / p.σX - p.ρ * θ) / orthogonalWeight p.ρ]

/-- The drivers corrected by the market price of risk, `W_t + θ t`. -/
noncomputable def driver (W : Fin 2 → ℝ≥0 → Ω → ℝ) (j : Fin 2) (t : ℝ≥0) (ω : Ω) : ℝ :=
  W j t ω + p.priceOfRisk j * t

/-- **The domestic pricing measure** with horizon `H`: the Girsanov measure of the market price of
risk. -/
noncomputable def pricingMeasure (P : Measure Ω) (W : Fin 2 → ℝ≥0 → Ω → ℝ) (H : ℝ≥0) :
    Measure Ω :=
  familyGirsanovMeasure P W p.priceOfRisk H

/-- The measure `p.pricingMeasure P W H` is a probability measure with the null events of `P`. -/
theorem isEquivProbMeasure_pricingMeasure (h : IsBrownianFamily W 𝓕 P) (H : ℝ≥0) :
    IsEquivProbMeasure P (p.pricingMeasure P W H) :=
  h.isEquivProbMeasure_familyGirsanovMeasure _ H

/-- **The corrected drivers are Brownian motions** on `[0, H]` under the domestic pricing
measure. -/
theorem isBrownianOn_driver (h : IsBrownianFamily W 𝓕 P) (j : Fin 2) (H : ℝ≥0) :
    IsBrownianOn (p.pricingMeasure P W H) H (p.driver W j) := by
  have := h.isBrownianOn_familyGirsanovMeasure p.priceOfRisk (c := Pi.single j 1)
    (by simp [Pi.single_apply, ite_pow]) H
  simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] at this
  exact this

omit mΩ in
/-- **The quanto adjustment.** In terms of the corrected driver, a Brownian motion under the
domestic pricing measure (`isBrownianOn_driver`), the foreign stock is a geometric Brownian motion
with the drift `rf − ρ σS σX`, on every path. -/
theorem foreignAsset_eq (hS : p.σS ≠ 0) :
    p.foreignAsset W
      = pathAssets p.S₀ (p.rf - p.ρ * p.σS * p.σX) p.σS (p.driver W 0) () := by
  funext t ω
  simp only [foreignAsset, pathAssets, driver, priceOfRisk, Matrix.cons_val_zero]
  congr 2
  field_simp
  ring

omit mΩ in
/-- In terms of the corrected drivers the exchange rate is a geometric Brownian motion with the
drift `rd − rf`, on every path. -/
theorem exchangeRate_eq (hX : p.σX ≠ 0) (hρ : p.ρ ^ 2 < 1) :
    p.exchangeRate W = pathAssets p.X₀ (p.rd - p.rf) p.σX
      (correlatedNoise p.ρ (p.driver W 0) (p.driver W 1)) () := by
  have hw : orthogonalWeight p.ρ ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
  funext t ω
  simp only [exchangeRate, pathAssets, correlatedNoise, FilteredIto.linearNoise, driver,
    priceOfRisk, Matrix.cons_val_zero, Matrix.cons_val_one]
  generalize (p.mS - (p.rf - p.ρ * p.σS * p.σX)) / p.σS = θ
  congr 2
  field_simp
  ring

/-- **The Girsanov measure prices the two-currency market** up to its horizon: under it the foreign
account and the foreign stock, in domestic currency and discounted at `rd`, are martingales. -/
theorem isPricingMeasure_pricingMeasure (h : IsBrownianFamily W 𝓕 P) (hS : p.σS ≠ 0)
    (hX : p.σX ≠ 0) (hρ : p.ρ ^ 2 < 1) {T H : ℝ≥0} (hTH : T ≤ H) :
    (p.market P h.adapted).IsPricingMeasure T (p.pricingMeasure P W H) := by
  refine Market.IsPricingMeasure.mono ?_ hTH
  have hw : orthogonalWeight p.ρ ^ 2 = 1 - p.ρ ^ 2 := Real.sq_sqrt (by linarith)
  have hM (a : Fin 2 → ℝ) := h.martingale_exp_familyGirsanovMeasure p.priceOfRisk a H
  refine .of_isEquivProbMeasure (p.isEquivProbMeasure_pricingMeasure h H) fun i ↦ ?_
  fin_cases i
  · refine (congrArg (Martingale · 𝓕 (p.pricingMeasure P W H)) (funext₂ fun t ω ↦ ?_)).mpr
      ((hM ![p.σX * p.ρ, p.σX * orthogonalWeight p.ρ]).smul p.X₀)
    simp only [Market.deflated, market, p.exchangeRate_eq hX hρ, pathAssets, correlatedNoise,
      FilteredIto.linearNoise, driver, Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, mul_pow, hw]
    rw [mul_assoc, mul_div_assoc, ← Real.exp_add, ← Real.exp_sub]
    congr 2
    ring
  · refine (congrArg (Martingale · 𝓕 (p.pricingMeasure P W H)) (funext₂ fun t ω ↦ ?_)).mpr
      ((hM ![p.σS + p.σX * p.ρ, p.σX * orthogonalWeight p.ρ]).smul (p.X₀ * p.S₀))
    simp only [Market.deflated, market, p.exchangeRate_eq hX hρ, p.foreignAsset_eq hS, pathAssets,
      correlatedNoise, FilteredIto.linearNoise, driver, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, mul_pow, hw]
    rw [mul_mul_mul_comm, mul_div_assoc, ← Real.exp_add, ← Real.exp_sub]
    congr 2
    ring

/-- At a date `0 < T ≤ H` the corrected driver over `√T` is standard normal under the domestic
pricing measure. -/
theorem hasLaw_driver_div_sqrt (h : IsBrownianFamily W 𝓕 P) (j : Fin 2) {T H : ℝ≥0} (hT : 0 < T)
    (hTH : T ≤ H) :
    HasLaw (fun ω ↦ p.driver W j T ω / Real.sqrt T) (gaussianReal 0 1)
      (p.pricingMeasure P W H) := by
  have hm : Measurable (p.driver W j T) :=
    (((h.adapted j T).mono (𝓕.le T)).measurable).add_const _
  have hlaw : HasLaw (p.driver W j T) (gaussianReal 0 T) (p.pricingMeasure P W H) :=
    ⟨hm.aemeasurable, (p.isBrownianOn_driver h j H).map_eq_gaussianReal hTH⟩
  simpa only [sub_zero] using hasLaw_sub_div_of_gaussianReal hlaw
    (Real.sqrt_pos.2 (NNReal.coe_pos.2 hT)) (Real.sq_sqrt T.coe_nonneg).symm

/-- **The quanto forward.** The mean of the foreign stock under the domestic pricing measure is
`quantoForward` at the foreign rate, `S₀ e^{(rf − ρ σS σX) T}`. That the measure prices the market
is `isPricingMeasure_pricingMeasure`, under `σX ≠ 0` and `ρ² < 1`; the mean does not use these two
conditions. -/
theorem integral_foreignAsset_eq_quantoForward (h : IsBrownianFamily W 𝓕 P) (hS : p.σS ≠ 0)
    {T H : ℝ≥0} (hTH : T ≤ H) :
    ∫ ω, p.foreignAsset W T ω ∂p.pricingMeasure P W H
      = quantoForward p.S₀ p.rf p.ρ p.σS p.σX T := by
  have := (p.isEquivProbMeasure_pricingMeasure h H).isProb
  rcases eq_zero_or_pos T with rfl | hT
  · refine (integral_congr_ae (g := fun _ ↦ p.S₀) ((p.isBrownianOn_driver h 0 H).1.mono
      fun ω hω ↦ ?_)).trans (by simp [quantoForward])
    simp [p.foreignAsset_eq hS, pathAssets, hω]
  have hZ := p.hasLaw_driver_div_sqrt h 0 hT hTH
  simp only [p.foreignAsset_eq hS, Contracts.BlackScholes.pathAssets_eq_bsTerminal _ hT]
  refine (hZ.integral_comp (f := bsTerminal p.S₀ (p.rf - p.ρ * p.σS * p.σX) p.σS T)
    (integrable_bsTerminal_gaussianReal _ _ _ _).aestronglyMeasurable).trans ?_
  exact integral_bsTerminal_eq_forward _ _ _ _ T.coe_nonneg

end QuantoParameters

end MathFinLib
