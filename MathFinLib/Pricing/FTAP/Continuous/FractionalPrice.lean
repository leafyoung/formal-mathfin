/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Pricing.FTAP.Continuous.IntegralGains
public import MathFinLib.Probability.Martingales.Semimartingale.FractionalBrownianMotion

/-!
# A fractional Brownian price admits a free lunch with vanishing risk

Let all prices of a market, in units of the numéraire, be continuous on `[0, T]`, `T > 0`, and let
one of them be a fractional Brownian motion with Hurst parameter `H ∈ (0, 1)`, `H ≠ 1/2`. Then the
market has a free lunch with vanishing risk on `[0, T]`. By the first fundamental theorem for
continuous prices it is enough that there is no equivalent local martingale law. Under such a law
the price gain would be an integrator for the law of the market as well, and its elementary
integrals would be bounded in probability. Those of fractional Brownian motion are not
(`IsFractionalBrownianMotion.exists_forall_le_measure_simpleInt`).

The gains are the library's `Market.continuousGains`: elementary trades in the prices stopped at
integer levels, and their admissible limits. The free lunch is not constructed. The price is the
fractional Brownian motion itself, which takes negative values; its exponential is not treated.

## Main results

* `Market.not_noFreeLunchVanishingRisk_of_isFractionalBrownianMotion`: the free lunch.
* `Market.exists_market_isFractionalBrownianMotion`: for each `H ∈ (0, 1)` there is a market with a
  fractional Brownian price. At `H = 1/2` no free lunch is claimed.

## References

* [L. C. G. Rogers, *Arbitrage with fractional Brownian motion*][Rogers1997]
* [G. Shevchenko, *Fractional Brownian motion in a nutshell*][Shevchenko2014], §2 and §4 for the
  process
* [F. Delbaen and W. Schachermayer, *A general version of the fundamental theorem of asset
  pricing*][DelbaenSchachermayer1994]

## Tags

fractional Brownian motion, free lunch with vanishing risk, fundamental theorem of asset pricing,
JEL G13, MSC 60G22, MSC 91G20
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace MathFinLib.Market

variable {ι Ω : Type*} {m : MeasurableSpace Ω} {M : Market ι Ω} {T : ℝ≥0} {H : ℝ}

/-- **A fractional Brownian price admits a free lunch with vanishing risk.** Let the deflated prices
be continuous on `[0, T]`, `T > 0`, and let one of them be a fractional Brownian motion with
`0 < H < 1` and `H ≠ 1/2` under the law of the market. Then the elementary gains in the stopped
prices do not satisfy no free lunch with vanishing risk on `[0, T]`. -/
theorem not_noFreeLunchVanishingRisk_of_isFractionalBrownianMotion
    (hc : ∀ i ω, ContinuousOn (fun t ↦ M.deflated i t ω) (Icc 0 T)) {i : ι}
    (hB : IsFractionalBrownianMotion H (M.deflated i) M.P) (hH : 0 < H) (hH' : H < 1)
    (hne : H ≠ 1 / 2) (hT : 0 < T) :
    ¬ NoFreeLunchVanishingRisk (M.intervalFiltration T) M.P (M.continuousGains T) := by
  intro h
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hI := (isIntegrator_priceGain_of_continuousOn hc
    ((localPricingLaws_nonempty_iff hc).2 h) i).isBoundedInProbability
  refine hB.not_isBoundedInProbability_of_simpleInt_eq hH hH' hne
    (M.stronglyAdapted_deflated i) hT (fun V ω ↦ ?_) hI
  rw [simpleInt_priceGain V le_rfl, simpleInt, simpleIntegral_apply]

/-- **There is a market with a fractional Brownian price** for each `H ∈ (0, 1)`: one asset, whose
price in units of the numéraire is a fractional Brownian motion with every path continuous. -/
theorem exists_market_isFractionalBrownianMotion (hH : 0 < H) (hH' : H < 1) :
    ∃ M : Market Unit (ℝ≥0 → ℝ), IsProbabilityMeasure M.P ∧
      IsFractionalBrownianMotion H (M.deflated ()) M.P ∧ ∀ ω, Continuous (M.deflated () · ω) := by
  obtain ⟨μ, B, hB, hm, hc⟩ := exists_isFractionalBrownianMotion hH hH'
  have e : (fun t ω ↦ B t ω / 1) = B := by simp
  refine ⟨⟨μ, Filtration.natural B fun t ↦ (hm t).stronglyMeasurable, fun _ ↦ B, fun _ _ ↦ 1,
    fun _ _ ↦ one_pos, fun _ ↦ Filtration.stronglyAdapted_natural _,
    fun _ ↦ stronglyMeasurable_const⟩, hB.isGaussianProcess.isProbabilityMeasure, ?_, ?_⟩
  · change IsFractionalBrownianMotion H (fun t ω ↦ B t ω / 1) μ
    rwa [e]
  · change ∀ ω, Continuous fun t ↦ B t ω / 1
    simpa using hc

end MathFinLib.Market
