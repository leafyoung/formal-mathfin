/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Pricing.FTAP.Continuous.BrownianPricing
public import MathFinLib.Pricing.FTAP.Continuous.PricingLaw
public import MathFinLib.Pricing.FTAP.Continuous.TerminalDuality

/-!
# One superhedging price in the Brownian market

The library superhedges a claim on a Brownian market in two ways. `superReplicationPrice` is the
least capital from which a square-integrable predictable integrand against the driver dominates
the claim. The duality of no free lunch with vanishing risk uses `Covered` instead: limits of
elementary trades in the localized price with a common lower bound on wealth. Its least capital
is a supremum over equivalent local martingale laws. This module proves that the two capitals agree
for a bounded claim known at maturity.

The market has one asset. Its deflated price has continuous paths on `[0, T]` and is, at each
date up to `T`, a version of `X₀ + ∫ σ dB`. Here `B` is a continuous Brownian motion under a
probability `μ` equivalent to the reference probability of the market, the information is that
of `B`, and `σ` is square-integrable for `dt ⊗ μ` and nonzero almost everywhere. The reference
probability may give the price a drift.

The two classes of strategies are not matched with each other. An equivalent local martingale law
with density at most two with respect to `μ` keeps the price a true martingale, so it agrees with
`μ` on the information at `T`. This is enough for all equivalent local martingale laws
(`IsPricingMeasure.existsUnique_localPricingLaw_of_bounded_changes`), and both capitals are the
mean of the claim. The laws need not agree on events outside the information at `T`.

## Main results

* `isPricingMeasure_of_pricePath`: the probability `μ` is a pricing measure.
* `trim_eq_of_mem_localPricingLaws_of_pricePath`: every equivalent local martingale law agrees with
  `μ` on the information at `T`.
* `isLeast_superhedge_superReplicationPrice`: the superreplication price is the least admissible
  superhedging capital, and the mean of the claim under every equivalent local martingale law.

The Black–Scholes market under its physical measure is the instance
`Contracts.BlackScholes.isLeast_superhedge_of_bounded`.

## References

* [F. Delbaen and W. Schachermayer, *A general version of the fundamental theorem of asset
  pricing*][DelbaenSchachermayer1994], for the admissible superhedging duality
* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  §3.4, for the representation of Brownian martingales

## Tags

superhedging duality, superreplication, market completeness, local martingale measure,
Brownian filtration, JEL G13, MSC 91G20, MSC 60H05
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
open MathFinLib.FilteredIto (trimMeasureT)
open MathFinLib.ItoIntegralL2 (natFiltration)

namespace MathFinLib.Market

open MarketCompletenessInPrice ItoIntegralAgainstMartingale

variable {Ω : Type*} {m : MeasurableSpace Ω} {M : Market Unit Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hμ : IsEquivProbMeasure M.P μ)
    {B : ℝ≥0 → Ω → ℝ} (hB : IsMeasurablePathPreBrownian B μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (h𝓕 : M.𝓕 = natFiltration hB.measurable)
    {T : ℝ≥0} (hc : ∀ ω, ContinuousOn (fun t ↦ M.deflated () t ω) (Icc 0 T))
    {X₀ : ℝ} (σ : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hB.measurable)))
    (hs : ∀ t ≤ T, M.deflated () t =ᵐ[μ] pricePath hB.isFilteredPreBrownian_natural T X₀ σ t)

include hμ h𝓕 hs in
/-- **The probability of the driver is a pricing measure.** Let `B` be a Brownian motion under a
probability `μ` equivalent to the reference probability, and let the market information be that
of `B`. If the deflated price is at each date up to `T` a version of `X₀ + ∫ σ dB` with `σ`
square-integrable, then `μ` is a pricing measure up to `T`. The volatility may vanish and the
paths need not be continuous. -/
theorem isPricingMeasure_of_pricePath : M.IsPricingMeasure T μ := by
  refine .of_isEquivProbMeasure hμ fun i ↦ ?_
  have ha : StronglyAdapted (natFiltration hB.measurable) fun t ↦ M.deflated i (min t T) := fun t ↦
    h𝓕 ▸ (M.stronglyAdapted_deflated i (min t T)).mono (M.𝓕.mono (min_le_left t T))
  rw [h𝓕]
  exact (martingale_min_of_martingale (pricePathCondExp_isMartingale
    hB.isFilteredPreBrownian_natural T X₀ σ) T).congr ha fun t ↦
      (pricePathCondExp_ae_eq hB.isFilteredPreBrownian_natural T X₀ σ _).trans
        (hs _ (min_le_right t T)).symm

variable [IsProbabilityMeasure M.P]
    (hσ : ∀ᵐ z ∂(trimMeasureT (μ := μ) T (natFiltration hB.measurable)), σ z ≠ 0)

include hμ hBc h𝓕 hc hs hσ

/-- **One local martingale law on the terminal information.** Let `B` be a continuous Brownian
motion under a probability `μ` equivalent to the reference probability, and let the market
information be that of `B`. Let the deflated price have continuous paths on `[0, T]` and be a
version of `X₀ + ∫ σ dB` with `σ` square-integrable and nonzero almost everywhere. Every
equivalent law under which the price is a local martingale up to `T` agrees with `μ` on the
information at `T`. -/
theorem trim_eq_of_mem_localPricingLaws_of_pricePath {Q : Measure Ω}
    (hQ : Q ∈ M.localPricingLaws T) : Q.trim (M.𝓕.le T) = μ.trim (M.𝓕.le T) := by
  have hP := isPricingMeasure_of_pricePath hμ hB h𝓕 σ hs
  refine (hP.existsUnique_localPricingLaw_of_bounded_changes (fun _ ↦ hc) hμ
    fun R hR hle ↦ ?_).unique ⟨Q, hQ, rfl⟩ ⟨μ, hP.mem_localPricingLaws (fun _ ↦ hc) hμ, rfl⟩
  have := hR.isProb
  have key (𝓖 : Filtration ℝ≥0 m) (h : 𝓖 = natFiltration hB.measurable)
      (hm : Martingale (fun t ↦ M.deflated () (min t T)) 𝓖 R) :
      R.trim (𝓖.le T) = μ.trim (𝓖.le T) := by
    subst h
    exact trim_eq_of_martingale_of_pricePath hB hBc σ hσ hs
      (Measure.absolutelyContinuous_of_le_smul hle) hm
  exact key M.𝓕 h𝓕 (hR.martingale ())

/-- **One superhedging duality for the Brownian market.** Let `B` be a continuous Brownian motion
under a probability `μ` equivalent to the reference probability, and let the market information
be that of `B`. Let the deflated price have continuous paths on `[0, T]` and be a version of
`X₀ + ∫ σ dB` with `σ` square-integrable and nonzero almost everywhere, and let the claim `f`, in
units of the numéraire, be bounded and known at `T`. The least capital from which a
square-integrable integrand against `B` dominates `f` is the least capital from which admissible
limits of trades in the price cover `f`. It is the mean of `f` under every equivalent local
martingale law. By `superReplicationPrice_eq_sInf_in_price` it is also the infimum over holdings
`φ / σ` in the price. -/
theorem isLeast_superhedge_superReplicationPrice {f : Ω → ℝ} (hm : Measurable[M.𝓕 T] f)
    (hf : MemLp f ∞ M.P) :
    IsLeast {b : ℝ | Covered (M.intervalFiltration T) M.P (M.continuousGains T)
      (fun ω ↦ f ω - b)} (superReplicationPrice hB T f) ∧
    ∀ Q ∈ M.localPricingLaws T, superReplicationPrice hB T f = ∫ ω, f ω ∂Q := by
  have hP := isPricingMeasure_of_pricePath hμ hB h𝓕 σ hs
  have hf2 : MemLp f 2 μ :=
    MemLp.of_bound (hf.aestronglyMeasurable.mono_ac hμ.ac) (lpNorm f ∞ M.P)
      (hμ.ac.ae_le (ae_le_lpNorm_exponent_top hf))
  have hprice : superReplicationPrice hB T f = ∫ ω, f ω ∂μ := by
    rw [superReplicationPrice_congr_ae hB T hf2.coeFn_toLp.symm,
      superReplication_eq_emm_price hB hBc T _
        ((h𝓕 ▸ hm).stronglyMeasurable.aestronglyMeasurable.congr hf2.coeFn_toLp.symm)]
    exact integral_congr_ae hf2.coeFn_toLp
  have hQ : ∀ Q ∈ M.localPricingLaws T, superReplicationPrice hB T f = ∫ ω, f ω ∂Q :=
    fun Q hQ ↦ hprice.trans (hm.stronglyMeasurable.integral_eq_of_trim_eq
      (trim_eq_of_mem_localPricingLaws_of_pricePath hμ hB hBc h𝓕 hc σ hs hσ hQ)).symm
  refine ⟨(isLeast_superhedge_iff_isLUB (M.stronglyAdapted_interval T)
    (fun _ ω ↦ continuousOn_iff_continuous_domRestrict.mp (hc ω))
    (hP.noFreeLunchVanishingRisk fun _ ↦ hc) hf).mpr ?_, hQ⟩
  have he : localMartingaleValues (M.intervalFiltration T) M.P (fun i t ↦ M.deflated i t) f =
      {superReplicationPrice hB T f} :=
    eq_singleton_iff_unique_mem.mpr ⟨⟨μ, hP.mem_localPricingLaws (fun _ ↦ hc) hμ, hprice.symm⟩,
      by rintro _ ⟨Q, h, rfl⟩; exact (hQ Q h).symm⟩
  rw [he]
  exact isLUB_singleton

end MathFinLib.Market
