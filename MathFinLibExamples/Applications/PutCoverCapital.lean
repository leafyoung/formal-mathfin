/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib

/-!
# How much capital covers a sold put

A bank sells a put with strike `K > 0` and maturity `T > 0` on a Black–Scholes stock with any drift
`m`. It starts with some capital, trades the stock, and accepts only strategies whose losses have
a common bound. What is the least capital from which it covers the payoff almost surely?

It is the Black–Scholes put formula. A put pays at most its strike, so the duality for bounded
claims (`isLeast_superhedge_of_bounded`) applies: the least capital with a common bound on losses is
the least capital for a hedge with a square-integrable integrand, and both are the mean of the
discounted payoff under the pricing measure.

The strategies are limits of elementary trades in the discounted stock (`Covered`). Trading is free
and the rate and the volatility are constant. A call is unbounded and is not treated here.

## Main results

* `isLeast_capital_put`: the least capital which covers the put is the Black–Scholes formula.

## References

* [F. Black and M. Scholes, *The Pricing of Options and Corporate Liabilities*][BlackScholes1973]
* [F. Delbaen and W. Schachermayer, *A general version of the fundamental theorem of asset
  pricing*][DelbaenSchachermayer1994]

## Tags

superhedging, European put, admissible strategy, Black–Scholes, JEL G13, MSC 91G20
-/

@[expose] public section

namespace MathFinLib.Examples.PutCoverCapital

open MeasureTheory ProbabilityTheory Set
open MathFinLib.Contracts MathFinLib.Contracts.BlackScholes MathFinLib.Market
open MathFinLib.ItoIntegralL2 (natFiltration)
open scoped NNReal ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : ℝ≥0 → Ω → ℝ}

/-- **The least capital which covers a sold put.** In the Black–Scholes market with a
continuous physical Brownian motion, spot `S_0 > 0`, drift `m`, rate `r` and volatility `σ > 0`,
the least capital from which admissible limits of trades in the discounted stock cover the
discounted payoff of a put with strike `K > 0` and maturity `T > 0` is the Black–Scholes put
formula. -/
theorem isLeast_capital_put (hW : IsMeasurablePathPreBrownian W μ)
    (hWcont : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) {S_0 K m r σ : ℝ} {T : ℝ≥0} (hS₀ : 0 < S_0)
    (hK : 0 < K) (hσ : 0 < σ) (hT : 0 < (T : ℝ)) :
    let M := market μ hW.measurable S_0 m r σ
    IsLeast {b : ℝ | Covered (M.intervalFiltration T) μ (M.continuousGains T)
      (fun ω ↦ Real.exp (-r * T) * max (K - M.asset () T ω) 0 - b)} (bsPutFormula K r σ S_0 T) := by
  intro M
  have hm : Measurable[natFiltration hW.measurable T]
      fun ω ↦ Real.exp (-r * T) * max (K - M.asset () T ω) 0 :=
    (((M.asset_adapted () T).measurable.const_sub K).max measurable_const).const_mul _
  have hf : MemLp (fun ω ↦ Real.exp (-r * T) * max (K - M.asset () T ω) 0) ∞ μ := by
    refine MemLp.of_bound (hm.mono ((natFiltration hW.measurable).le T) le_rfl).aestronglyMeasurable
      (Real.exp (-r * T) * K) (ae_of_all _ fun ω ↦ ?_)
    have hS : 0 < M.asset () T ω := mul_pos hS₀ (Real.exp_pos _)
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (max_le (by linarith) hK.le) (Real.exp_pos _).le
  obtain ⟨h, he⟩ :=
    isLeast_superhedge_of_bounded (m := m) (r := r) hW hWcont hS₀ hσ.ne' hm hf
  have hprice := price_europeanPut_of_isPricingMeasure (m := m) (r := r) hW hWcont hS₀ hK hσ
    hT (isPricingMeasure_constGirsanovMeasure hW hσ.ne' le_rfl)
  rw [← hprice, Market.price_eq_integral_cashflowPV]
  rw [he] at h
  convert h using 4 with ω
  simp [Market.cashflowPV, HasCashflows.pathPV_contract, europeanPut, europeanPutPayoff,
    Contract.pathPV, Contract.cashflows, Payoff.eval, scenarioAt, deflator_market, M]

end MathFinLib.Examples.PutCoverCapital
