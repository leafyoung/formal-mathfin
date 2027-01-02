/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, Yang Ye
-/
module

public import MathFinLib.Probability.Brownian.GeometricBrownianMotion
public import MathFinLib.Models.BlackScholes.American.Stopping.UsualFiltration.UsualBrownianValue
public import MathFinLib.Models.BlackScholes.Market
public import MathFinLib.Pricing.AmericanPrice

/-!
# The no-arbitrage market for the canonical American dividend put

The traded stock reinvests dividends. The exercise payoff takes the ex-dividend spot by
multiplying that total-return asset by `exp (-q * t)`. The completed Wiener measure prices
the market, and the market's American price equals the usual-filtration stopping value.

## Main definitions

* `brownianUsualTotalReturnMarket`: the reinvested stock and money account on the usual filtration.
* `TotalReturnMarket.instPathMeasurableSpace`: the completed Wiener σ-algebra on paths.
* `dividendPutExercisePayoff`: the put payoff on the ex-dividend spot.

## Main results

* `isMoneyMarket_brownianUsualTotalReturnMarket`: the market is the money market at the rate `r`.
* `brownianUsualAmericanPut_market`: pricing-measure validity and identification of the price.

## References

* [I. Karatzas and S. E. Shreve, *Methods of Mathematical Finance*][KaratzasShreve1998], §2.5

## Tags

American put, total return, dividends, Black–Scholes, pricing measure, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Stopping

open MeasureTheory ProbabilityTheory MathFinLib.Contracts
open scoped NNReal

noncomputable section

namespace TotalReturnMarket

/-- The completed Wiener σ-algebra on the coordinate path space. -/
scoped instance instPathMeasurableSpace : MeasurableSpace (ℝ≥0 → ℝ) :=
  completedMeasurableSpace gaussianLimit

end TotalReturnMarket

open scoped TotalReturnMarket

local notation "Wiener" => @completedMeasure (ℝ≥0 → ℝ) MeasurableSpace.pi gaussianLimit

/-- The reinvested stock has risk-neutral drift `r` and the money account is `exp (r * t)`. -/
noncomputable def brownianUsualTotalReturnMarket (S r σ : ℝ) :
    Market Unit (ℝ≥0 → ℝ) where
  P := Wiener
  𝓕 := brownianUsualFiltration
  asset _ t ω := gbmValue S r σ t (brownian t ω)
  numeraire t _ := Real.exp (r * t)
  numeraire_pos _ _ := Real.exp_pos _
  asset_adapted _ t := by
    have h := (brownian_usual_filtered.stronglyAdapted t).measurable
    simpa [gbmValue, add_comm] using
      ((((h.const_mul σ).const_add ((r - σ ^ 2 / 2) * (t : ℝ))).exp.const_mul S).stronglyMeasurable)
  numeraire_adapted _ := stronglyMeasurable_const

/-- The reinvested-stock market is the money market at the rate `r`: the numéraire is the bank
account `e^{rt}`. -/
theorem isMoneyMarket_brownianUsualTotalReturnMarket (S r σ : ℝ) :
    (brownianUsualTotalReturnMarket S r σ).IsMoneyMarket r :=
  ⟨fun _ _ ↦ rfl⟩

/-- Exercise against the ex-dividend spot obtained from the reinvested stock at date `t`. -/
noncomputable def dividendPutExercisePayoff (K q : ℝ) (t : ℝ≥0) : Payoff Unit :=
  (Payoff.mul (.const (Real.exp (-q * t))) (.obs () t)).put K

/-- The usual Brownian stopping value is the American price under the market's pricing measure. -/
theorem brownianUsualAmericanPut_market (K r q σ S : ℝ) (T : ℝ≥0) :
    let M := brownianUsualTotalReturnMarket S r σ
    M.IsPricingMeasure T M.P ∧
      M.americanPrice M.P (dividendPutExercisePayoff K q) T =
        brownianUsualAmericanPut K r q σ S T := by
  let M := brownianUsualTotalReturnMarket S r σ
  change M.IsPricingMeasure T M.P ∧ _
  constructor
  · exact BlackScholes.isPricingMeasure_of_isFilteredPreBrownian
      (show IsEquivProbMeasure Wiener Wiener from ⟨inferInstance, .rfl, .rfl⟩)
      brownian_usual_filtered (isMoneyMarket_brownianUsualTotalReturnMarket S r σ)
      fun t _ ↦ .of_forall fun ω ↦ (BlackScholes.pathAssets_eq_gbmValue ..).symm
  · change M.americanPrice M.P (dividendPutExercisePayoff K q) T = _
    rw [Market.americanPrice_eq_stoppingValue, brownianUsualAmericanPut, americanPutValue]
    apply stoppingValue_congr
    intro t _ ω
    have hdef : M.deflator t ω = Real.exp (-r * t) :=
      Market.deflator_of_numeraire_exp (isMoneyMarket_brownianUsualTotalReturnMarket S r σ) t ω
    have hspot : Real.exp (-q * t) * gbmValue S r σ t (brownian t ω) =
        gbmValue S (r - q) σ t (brownian t ω) := by
      simp only [gbmValue]
      rw [mul_left_comm (Real.exp _) S, ← Real.exp_add]
      congr 2
      ring
    rw [Market.exerciseValue, hdef]
    simp only [dividendPutExercisePayoff, Payoff.put, Payoff.eval, scenarioAt, putRewardAt,
      putReward, M, brownianUsualTotalReturnMarket, hspot]

end
end MathFinLib.BlackScholes.AmericanPut.Stopping
