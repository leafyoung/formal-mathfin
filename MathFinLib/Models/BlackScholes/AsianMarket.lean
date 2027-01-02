/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, Yang Ye
-/
module

public import MathFinLib.Contracts.Instruments.Asian
public import MathFinLib.Models.BlackScholes.AsianConditionalVariance
public import MathFinLib.Models.BlackScholes.AsianInequality
public import MathFinLib.Pricing.FTAP.ContinuousFTAP

/-!
# Bounds on arithmetic Asian market prices

The physical drift here is the short rate. The original measure prices the market,
since the driver is a Brownian motion under it. For fixed strike, AM–GM gives a lower
bound. For floating strike, Yang Ye's discrete Gaussian regression gives the lower
bound. The regression preserves the mean. Thus twice the gap is bounded by the
discounted mean absolute error, by the reverse triangle inequality. This estimate need not be small.

## Main results

* `isPricingMeasure_riskNeutral` prices the Black–Scholes market at drift `r`.
* `geomAsian_le_arithAsian_price` compares the geometric formula to a fixed-strike claim.
* `averageStrike_price_one_fixing` identifies the single-fixing price with the bound.
* `averageStrike_price_bounds` encloses the price of the floating-strike claim.
* `averageStrike_price_condVar_bound` bounds twice the gap by the discounted root of the
  expected conditional variance of `S_T − A` given the contrast, a finite double sum in the
  forwards and the conditional rates. It is weaker than the L¹ estimate.

## References

* [A. G. Z. Kemna and A. C. F. Vorst, *A pricing method for options based on average asset
  values*][KemnaVorst1990]
* [M. Rubinstein, *Pay now, choose later*][Rubinstein1991PayNow]
* [G. W. P. Thompson, *Fast narrow bounds on the value of Asian options*][ThompsonAsianBounds], §3
* [L. C. G. Rogers and Z. Shi, *The value of an Asian option*][RogersShi1995]

## Tags

arithmetic Asian, average strike, conditional expectation, option bounds, MSC 91G20, JEL G13
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace MathFinLib

namespace Contracts.BlackScholes

open AsianAverageStrike ItoIntegralL2

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : ℝ≥0 → Ω → ℝ} (hW : IsMeasurablePathPreBrownian W μ)

include hW

/-- The original probability prices the market when the asset grows at the short rate. -/
theorem isPricingMeasure_riskNeutral (S r σ : ℝ) (T : ℝ≥0) :
    (market μ hW.measurable S r r σ).IsPricingMeasure T μ :=
  isPricingMeasure_of_isFilteredPreBrownian ⟨inferInstance, .rfl, .rfl⟩
    hW.isFilteredPreBrownian_natural (isMoneyMarket μ hW.measurable S r r σ)
    fun _ _ ↦ .of_forall fun _ ↦ rfl

/-- AM–GM lower bound in the pricing measure, with the same maturity in both prices. -/
theorem geomAsian_le_arithAsian_price {T : ℝ≥0} {n : ℕ} (hn : 0 < n) (τ : Fin n → ℝ≥0)
    (hτ : ∀ i, τ i ≤ T) {S K r σ : ℝ} (hS : 0 < S) (hK : 0 < K) (hσ : 0 < σ)
    (hT : 0 < (T : ℝ)) (hV : 0 < geomAsianVar τ) :
    bsCallPrice K r (geomAsianEffVol σ T τ) (geomAsianEffSpot S r σ T τ) T ≤
      (market μ hW.measurable S r r σ).price μ (arithAsianCall K T τ) := by
  rw [price_market, arithAsianCall, Contract.value_pay]
  simp only [Payoff.eval, Payoff.eval_arithmeticMean, scenarioAt, pathAssets, one_div,
    inv_mul_eq_div]
  exact geomAsianN_bsCallPrice_le_arith hW.toIsPreBrownianReal T hn τ hτ S K r σ T hS hK hσ hT hV

/-- For at least one strictly earlier fixing, the price lies above the conditioning
bound and twice the gap is at most the discounted L¹ error of the Gaussian regression. -/
theorem averageStrike_price_bounds {S σ : ℝ} (r : ℝ) (hS : 0 < S) (hσ : 0 < σ)
    {n : ℕ} (ts : Fin (n + 1) → ℝ≥0) (hle : ∀ i : Fin n, ts i.castSucc ≤ ts (Fin.last n))
    (hlt : ∃ i : Fin n, ts i.castSucc < ts (Fin.last n)) :
    let T := ts (Fin.last n)
    let u := avgStrikeWeight n
    let c := condRate σ (fun j ↦ (ts j : ℝ)) u
    let d := condShift (fun k ↦ S * Real.exp (r * ts k)) c
    let D := Real.exp (-r * T)
    let sd := Real.sqrt (∑ i, ∑ j, u i * u j * (σ ^ 2 * min (ts i : ℝ) (ts j)))
    let Z := fun ω ↦ σ / sd * ∑ j, u j * W (ts j) ω
    let X := fun ω ↦ ∑ j, u j * pathAssets S r σ W () (ts j) ω
    let V := (market μ hW.measurable S r r σ).price μ
      (averageStrikeCall T fun i : Fin n ↦ ts i.castSucc)
    ∃ z, (∀ y, 0 < expSum u d c y ↔ z < y) ∧ condBoundCall D u d c z ≤ V ∧
      2 * (V - condBoundCall D u d c z) ≤ D * ∫ ω, |X ω - expSum u d c (Z ω)| ∂μ := by
  intro T u c d D sd Z X V
  have hD : 0 ≤ D := (Real.exp_pos _).le
  have hV : V = D * ∫ ω, max (X ω) 0 ∂μ := by
    unfold V
    rw [averageStrikeCall, Market.price_pay_of_numeraire_exp
      (isMoneyMarket μ hW.measurable S r r σ)]
    congr 1
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    simp only [Payoff.eval, Payoff.eval_arithmeticMean, scenarioAt, X, u, sum_avgStrikeWeight_mul]
    rfl
  obtain ⟨z, hz, hb⟩ := condBoundCall_le_avgStrike_call hW S r σ hS hσ n ts hle hlt D hD
  refine ⟨z, hz, ?_, ?_⟩
  · rw [hV]
    simp only [X, u, sum_avgStrikeWeight_mul]
    exact hb
  · have hlaw : HasLaw Z (gaussianReal 0 1) μ :=
      (brownian_regression hW ts u σ (avgStrike_var_pos n ts σ hσ hle hlt)).1
    have hX : Integrable X μ := integrable_finsetSum _ fun i _ ↦
      ((isPricingMeasure_riskNeutral hW S r σ (ts i)).integrable_asset_of_numeraire_exp
        (isMoneyMarket μ hW.measurable S r r σ)).const_mul (u i)
    have hmean : (∫ ω, expSum u d c (Z ω) ∂μ) = ∫ ω, X ω ∂μ := by
      simpa only [setIntegral_univ] using! setIntegral_expSum_eq_of_preBrownian
        hW S r σ hS ts u (avgStrike_var_pos n ts σ hσ hle hlt) Set.univ MeasurableSet.univ
    rw [hV, condBoundCall, ← integral_max_expSum_hasLaw hlaw u d c z hz, ← mul_sub,
      mul_left_comm (2 : ℝ) D]
    exact mul_le_mul_of_nonneg_left
      (two_mul_integral_max_sub_le hX (integrable_expSum hlaw u d c) hmean.symm) hD

/-- Twice the conditioning gap is at most the discounted root of an expected conditional
variance: with `X = S_T − A`, `Z` the standardized Brownian contrast, `Fₖ = S e^{r tₖ}` and
`cₖ` the conditional rates, `2 (V − condBoundCall) ≤ D √E[Var(X | Z)]`, where
`E[Var(X | Z)] = ∑ᵢ∑ⱼ uᵢuⱼ FᵢFⱼ (exp(σ² min(tᵢ, tⱼ)) − exp(cᵢcⱼ))`
(`AsianAverageStrike.integral_condVarExpSum_eq`). By Cauchy-Schwarz this right-hand side is at
least the L¹ error of `averageStrike_price_bounds`. It also relaxes the Rogers–Shi form
`D E[√Var(X | Z)]`, which is not proved here. -/
theorem averageStrike_price_condVar_bound {S σ : ℝ} (r : ℝ) (hS : 0 < S) (hσ : 0 < σ)
    {n : ℕ} (ts : Fin (n + 1) → ℝ≥0) (hle : ∀ i : Fin n, ts i.castSucc ≤ ts (Fin.last n))
    (hlt : ∃ i : Fin n, ts i.castSucc < ts (Fin.last n)) :
    let T := ts (Fin.last n)
    let u := avgStrikeWeight n
    let c := condRate σ (fun j ↦ (ts j : ℝ)) u
    let F := fun k ↦ S * Real.exp (r * ts k)
    let d := condShift F c
    let D := Real.exp (-r * T)
    let V := (market μ hW.measurable S r r σ).price μ
      (averageStrikeCall T fun i : Fin n ↦ ts i.castSucc)
    ∃ z, (∀ y, 0 < expSum u d c y ↔ z < y) ∧ condBoundCall D u d c z ≤ V ∧
      2 * (V - condBoundCall D u d c z) ≤
        D * Real.sqrt (∑ i, ∑ j, u i * u j * F i * F j
          * (Real.exp (σ ^ 2 * min (ts i : ℝ) (ts j)) - Real.exp (c i * c j))) := by
  intro T u c F d D V
  set sd := Real.sqrt (∑ i, ∑ j, u i * u j * (σ ^ 2 * min (ts i : ℝ) (ts j)))
  set Z := fun ω ↦ σ / sd * ∑ j, u j * W (ts j) ω
  obtain ⟨z, hz, hb1, hb2⟩ := averageStrike_price_bounds hW r hS hσ ts hle hlt
  refine ⟨z, hz, hb1, ?_⟩
  have hD : 0 ≤ D := (Real.exp_pos _).le
  have hvar' := avgStrike_var_pos n ts σ hσ hle hlt
  have hY := memLp_residual_of_preBrownian hW S r σ ts u hvar'
  have hres := (integral_sq_residual_eq_condVarExpSum hW S r σ hS ts u hvar').trans
    (integral_condVarExpSum_eq hW S r σ ts u hvar')
  exact hb2.trans (mul_le_mul_of_nonneg_left
    ((integral_abs_le_sqrt_integral_sq hY).trans_eq (congrArg Real.sqrt hres)) hD)

/-- With a single fixing the bound is exact. The contract then has precisely
the payoff of a forward-start call with strike multiplier one. -/
theorem averageStrike_price_one_fixing {S σ : ℝ} (r : ℝ) {t T : ℝ≥0}
    (hS : 0 < S) (hσ : 0 < σ) (ht : 0 < (t : ℝ)) (htT : (t : ℝ) < T) :
    let ts : Fin 2 → ℝ := ![t, T]
    let u : Fin 2 → ℝ := ![-1, 1]
    let F : Fin 2 → ℝ := ![S * Real.exp (r * t), S * Real.exp (r * T)]
    let c := condRate σ ts u
    let d := condShift F c
    let z := σ * Real.sqrt (T - t) / 2 - r * (T - t) / (σ * Real.sqrt (T - t))
    condBoundCall (Real.exp (-(r * T))) u d c z =
      (market μ hW.measurable S r r σ).price μ (averageStrikeCall T ![t]) := by
  exact (condBoundCall_one_fixing S r σ t T hS hσ htT).2.trans (by
    rw [price_market, averageStrikeCall, Contract.value_pay]
    have hf := value_forwardStartCall hW.isFilteredPreBrownian_natural
      (r := r) hS zero_lt_one hσ ht htT
    simpa [forwardStartCall, Contract.value_pay, Payoff.eval_arithmeticMean, Payoff.eval,
      neg_mul] using hf.symm)

end Contracts.BlackScholes

end MathFinLib
