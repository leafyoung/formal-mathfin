/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, Yang Ye
-/
module

public import MathFinLib.Models.BlackScholes.BlackScholesStockDelta
public import MathFinLib.Models.BlackScholes.Price
public import MathFinLib.Models.BlackScholes.Completeness
public import MathFinLib.Pricing.FTAP.Continuous.BrownianSuperhedging

/-!
# The Black–Scholes call price, superreplication, and the delta hedge

Under the Girsanov measure the Itô price agrees with the market's discounted
stock almost surely at each fixed date through maturity. Its volatility gives the
bracket measure for stock holdings. Under the same measure the superreplication
cost over these holdings is the price, and the terminal delta hedge realizes it.
All pricing measures agree on events known at maturity, so each gives the
same canonical call value. For a bounded claim known at maturity the admissible limits of
trades in the stock give the same least capital as the square-integrable integrands.

## Main results

* `price_europeanCall_eq_superReplication_and_deltaHedge`: the canonical call price
  is the common market price, the stock superreplication cost, and the initial
  capital of the stock's terminal delta hedge.
* `isLeast_superhedge_of_bounded`: for a bounded claim known at maturity the least admissible
  superhedging capital is the superreplication price over square-integrable integrands and the
  Girsanov mean.

## References

* [F. Black and M. Scholes, *The Pricing of Options and Corporate Liabilities*][BlackScholes1973]
* [S. E. Shreve, *Stochastic Calculus for Finance II*][ShreveSCFII], §§4.5, 5.4.

## Tags

Black–Scholes, arbitrage-free price, superreplication, delta hedge, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.Contracts.BlackScholes

open MeasureTheory ProbabilityTheory ItoIntegralAgainstMartingale MarketCompletenessInPrice
open MathFinLib.ItoIntegralL2 (natFiltration)
open scoped NNReal ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : ℝ≥0 → Ω → ℝ}

/-- The Black–Scholes call has one price under all pricing measures. Under the Girsanov
measure the Itô price agrees almost surely with the discounted market stock at each fixed
date through maturity. The canonical price is
the terminal superreplication cost and the capital of the unique terminal replicating holding
under that measure. Holdings are in bracket `L²`, and the replicating holding equals the delta
almost everywhere for the bracket measure. -/
theorem price_europeanCall_eq_superReplication_and_deltaHedge
    (hW : IsMeasurablePathPreBrownian W μ)
    (hWcont : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω)
    {S_0 K m r σ : ℝ} {T H : ℝ≥0} (hTH : T ≤ H)
    (hS₀ : 0 < S_0) (hK : 0 < K) (hσ : 0 < σ) (hT : 0 < (T : ℝ))
    {Q : Measure Ω} (hQ : (market μ hW.measurable S_0 m r σ).IsPricingMeasure T Q) :
    let θ := (m - r) / σ
    let Q₀ := constGirsanovMeasure hW θ H
    letI : IsProbabilityMeasure Q₀ := constGirsanovMeasure_isProbabilityMeasure hW θ H
    let hB := isMeasurablePathPreBrownian_girsanovDriver hW θ H
    let vol := stockVol hB (fun ω ↦ continuous_girsanovDriver (hWcont ω) θ H) T S_0 σ
    let M := market μ hW.measurable S_0 m r σ
    let call := europeanCall K T
    let claim := fun ω ↦ call.pathPV (fun t ↦ M.deflator t ω) (scenarioAt M.asset ω)
    let C := bsCallPrice K r σ S_0 T
    let replicates := fun ψ : Lp ℝ 2 (bracketMeasure T vol) ↦
      claim =ᵐ[Q₀] fun ω ↦ C + itoIntegralAgainstCLM hB.isFilteredPreBrownian_natural T vol ψ ω
    M.price Q call = C ∧
      (∀ t ≤ T, pricePath hB.isFilteredPreBrownian_natural T S_0 vol t =ᵐ[Q₀] M.deflated () t) ∧
      sInf {x | ∃ ψ : Lp ℝ 2 (bracketMeasure T vol),
        claim ≤ᵐ[Q₀] fun ω ↦ x + itoIntegralAgainstCLM
          hB.isFilteredPreBrownian_natural T vol ψ ω} = C ∧
      ∃ ψ, replicates ψ ∧
        (⇑ψ =ᵐ[bracketMeasure T vol]
          fun z ↦ hedgeDelta K r σ T (pathAssets S_0 r σ (girsanovDriver W θ H) ()) z.1 z.2) ∧
        ∀ ψ', replicates ψ' → ψ' = ψ := by
  intro θ Q₀ hB vol M call claim C replicates
  have : IsProbabilityMeasure Q₀ := constGirsanovMeasure_isProbabilityMeasure hW θ H
  have hBc (ω : Ω) := continuous_girsanovDriver (hWcont ω) θ H
  have hdeflated (t : ℝ≥0) (ht : t ≤ T) (ω : Ω) :
      M.deflated () t ω = pathAssets S_0 0 σ (girsanovDriver W θ H) () t ω := by
    simpa [M, θ, pathAssets] using
      (deflated_market_eq_girsanovDriver (μ := μ) (S_0 := S_0) (m := m) (r := r)
        hW.measurable hσ.ne' (ht.trans hTH) ω)
  have hasset (ω : Ω) : M.asset () T ω = pathAssets S_0 r σ (girsanovDriver W θ H) () T ω :=
    pathAssets_eq_girsanovDriver hσ.ne' hTH ω
  have hfix : call.FixedDated := by simp [call, europeanCall, Contract.FixedDated]
  have hobs : call.obsList = [((), T)] := obsList_europeanCall K T
  have hclaim : claim = fun ω ↦ call.pathPV (fun t ↦ Real.exp (-r * t))
      (scenarioAt (pathAssets S_0 r σ (girsanovDriver W θ H)) ω) := by
    funext ω
    refine call.pathPV_congr hfix (fun t _ ↦ deflator_market μ hW.measurable S_0 m r σ t ω) ?_
    intro p hp
    rw [hobs, List.mem_singleton] at hp
    subst p
    exact hasset ω
  have hmem : MemLp claim 2 Q₀ := by
    rw [hclaim]
    exact memLp_two_europeanCall_pathPV hB hT hS₀ hK hσ
  have hmeas : AEStronglyMeasurable[natFiltration hB.measurable T] claim Q₀ := by
    rw [hclaim]
    exact (Contract.measurable_pathPV_of_le (𝓕 := natFiltration hB.measurable) hfix
      (fun _ ↦ measurable_const) (measurable_pathAssets_natFiltration hB.measurable S_0 r σ)
      (by simp [hobs]) (by simp [call, europeanCall, Contract.dates])
      ).stronglyMeasurable.aestronglyMeasurable
  have hprice : M.price Q call = C :=
    price_europeanCall_eq_bsCallPrice_of_isPricingMeasure hW hWcont hS₀ hσ hT hQ
  have hprice₀ : M.price Q₀ call = C :=
    price_europeanCall_eq_bsCallPrice hW hTH hσ.ne' hT
  have hfil : M.𝓕 T = natFiltration hB.measurable T :=
    congrArg (fun F ↦ F T) (natFiltration_girsanovDriver hW.measurable θ H).symm
  have hdual := (Market.superReplicationPrice_eq_price hB hBc hfil
    (isPricingMeasure_constGirsanovMeasure hW hσ.ne' hTH) call hmem hmeas
    Measure.AbsolutelyContinuous.rfl (pricesGainsAtZero_self hB T)).2
  refine ⟨hprice, fun t ht ↦ ?_, ?_, ?_⟩
  · exact (pricePath_stockVol_ae_eq hB hBc T S_0 σ ht).trans
      (.of_forall fun ω ↦ (hdeflated t ht ω).symm)
  · exact (superReplicationPrice_eq_sInf_in_price hB T vol
      (stockVol_ne_zero hB hBc T hS₀ hσ.ne') claim).symm.trans (hdual.trans hprice₀)
  · dsimp only [replicates]
    rw [hclaim]
    obtain ⟨ψ, hψ, huniq⟩ := (europeanCall_hedge_in_stock hB hBc
      (K := K) (r := r) hT hS₀ hK hσ).2
    exact ⟨ψ, hψ, ae_eq_hedgeDelta_of_replicates hB hBc hT hS₀ hK hσ ψ hψ, huniq⟩

open Set MathFinLib.Market in
/-- **One superhedging price in the physical Black–Scholes market.** Let the physical Brownian
motion have continuous paths, `S_0 > 0` and `σ ≠ 0`, and let the claim `f`, in units of the bank
account, be bounded and known at `T`. The least capital from which admissible limits of trades in
the discounted stock cover `f` is the least capital from which a square-integrable integrand
against the Girsanov driver dominates `f`, and it is the mean of `f` under the Girsanov measure.
The drift `m` of the stock is arbitrary. For `σ > 0`, `boundedReplication_of_measurable` also
gives a bounded replication from the mean. -/
theorem isLeast_superhedge_of_bounded (hW : IsMeasurablePathPreBrownian W μ)
    (hWcont : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) {S_0 m r σ : ℝ} {T : ℝ≥0} (hS₀ : 0 < S_0)
    (hσ : σ ≠ 0) {f : Ω → ℝ} (hm : Measurable[natFiltration hW.measurable T] f) (hf : MemLp f ∞ μ) :
    let θ := (m - r) / σ
    let Q₀ := constGirsanovMeasure hW θ T
    letI : IsProbabilityMeasure Q₀ := constGirsanovMeasure_isProbabilityMeasure hW θ T
    let M := market μ hW.measurable S_0 m r σ
    let x := superReplicationPrice (isMeasurablePathPreBrownian_girsanovDriver hW θ T) T f
    IsLeast {b : ℝ | Covered (M.intervalFiltration T) μ (M.continuousGains T) (fun ω ↦ f ω - b)} x ∧
      x = ∫ ω, f ω ∂Q₀ := by
  intro θ Q₀ M x
  have : IsProbabilityMeasure Q₀ := constGirsanovMeasure_isProbabilityMeasure hW θ T
  have hB : IsMeasurablePathPreBrownian _ Q₀ := isMeasurablePathPreBrownian_girsanovDriver hW θ T
  have hBc (ω : Ω) := continuous_girsanovDriver (hWcont ω) θ T
  have : IsProbabilityMeasure M.P := inferInstanceAs (IsProbabilityMeasure μ)
  have hμ : IsEquivProbMeasure M.P Q₀ := isEquivProbMeasure_constGirsanovMeasure hW θ T
  have hs (t : ℝ≥0) (ht : t ≤ T) : M.deflated () t =ᵐ[Q₀]
      pricePath hB.isFilteredPreBrownian_natural T S_0 (stockVol hB hBc T S_0 σ) t := by
    filter_upwards [pricePath_stockVol_ae_eq hB hBc T S_0 σ ht] with ω h
    rw [h]
    simpa [M, θ, pathAssets] using deflated_market_eq_girsanovDriver (μ := μ) (S_0 := S_0)
      (m := m) (r := r) hW.measurable hσ ht ω
  have h𝓕 := (natFiltration_girsanovDriver hW.measurable θ T).symm
  have hc := continuousOn_deflated_market (μ := μ) (S_0 := S_0) (m := m) (r := r) (σ := σ) (T := T)
    hW.measurable hWcont ()
  have h := isLeast_superhedge_superReplicationPrice hμ hB hBc h𝓕 hc _ hs
    (stockVol_ne_zero hB hBc T hS₀ hσ) hm hf
  exact ⟨h.1, h.2 Q₀ ((isPricingMeasure_constGirsanovMeasure hW hσ le_rfl
    ).mem_localPricingLaws (fun _ ↦ hc) hμ)⟩

end MathFinLib.Contracts.BlackScholes
