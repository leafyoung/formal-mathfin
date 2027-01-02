/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib
public import MathFinLibExamples.Applications.FairCoin

/-!
# The Sharpe frontier in a market with an unspanned coin

Two independent fair coins are revealed at date one. The stock is quoted at four and pays eight
or two according to the first coin. The cash account has zero interest. The second coin's
digital payoff remains unspanned, even though the minimum-variance signed pricing kernel is
strictly positive and yields a pricing law.

## Main definitions

* `law` gives the joint law of the two coins.
* `market` makes the first coin's stock tradable.

## Main results

* `secondCoin_unspanned` identifies a payoff outside the stock and cash span.
* `optimalKernel` computes the two values of the minimum-variance kernel and the optimal Sharpe
  ratio.
* `tailCapitalLowerBound` uses that same kernel to bound expected shortfall after trading.

## References

* [L. P. Hansen and R. Jagannathan, *Implications of security market data for models of dynamic
  economies*][HansenJagannathan1991], section II.

## Tags

stochastic discount factor, incomplete market, Sharpe ratio, MSC 91G10, JEL G12
-/

@[expose] public section

namespace MathFinLib.Examples.MarketSharpeBound

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-- The two independent fair coins. -/
noncomputable def law : Measure (Bool × Bool) := FairCoin.law.prod FairCoin.law

instance : IsProbabilityMeasure law := by unfold law; infer_instance

/-- Only the first coin affects the traded payoff. -/
noncomputable def market : Market Unit (Bool × Bool) :=
  Market.oneDate law (X := fun ω ↦ FairCoin.stockValue ω.1) Measurable.of_discrete 4 0 1

private theorem market_probability : market.P = law := rfl

instance : IsProbabilityMeasure market.P := by
  rw [market_probability]
  infer_instance

private theorem integral_first (f : Bool → ℝ) :
    ∫ ω : Bool × Bool, f ω.1 ∂law = f true / 2 + f false / 2 := by
  rw [law, integral_fun_fst, probReal_univ, one_smul, FairCoin.integral_eq]

private theorem gross (ω : Bool × Bool) :
    market.grossReturn () 1 ω = FairCoin.stockValue ω.1 / 4 := by
  rw [Market.grossReturn]
  change (Market.oneDate law _ 4 0 1).asset () 1 ω /
    (Market.oneDate law _ 4 0 1).asset () 0 ω = _
  rw [Market.asset_oneDate_self]
  norm_num [Market.oneDate]

private theorem excess (w : Unit → ℝ) (ω : Bool × Bool) :
    market.portfolioExcessReturn 1 1 w ω = w () * (FairCoin.stockValue ω.1 / 4 - 1) := by
  simp [Market.portfolioExcessReturn, gross]

/-- The second coin's digital payoff is outside the traded terminal payoff span. -/
theorem secondCoin_unspanned :
    ¬ ∃ (cash : ℝ) (w : Unit → ℝ), ∀ ω : Bool × Bool,
      (if ω.2 then 1 else 0) = cash + market.portfolioExcessReturn 1 1 w ω := by
  rintro ⟨cash, w, h⟩
  have ht := h (true, true)
  have hf := h (true, false)
  norm_num [excess, FairCoin.stockValue] at ht hf
  linarith

/-- The least-variance signed kernel equals `2/3` on the up outcome and `4/3` on the down
outcome. The positive kernel prices the stock and reaches the maximum Sharpe ratio `1/3`. -/
theorem optimalKernel :
    ∃ (m : Bool × Bool → ℝ) (w : Unit → ℝ),
      (∀ ω, m ω = if ω.1 then 2 / 3 else 4 / 3) ∧
      market.IsSignedSDF 1 1 m ∧
      (∀ k, market.IsSignedSDF 1 1 k → Var[m; law] ≤ Var[k; law]) ∧
      sharpeRatio (∫ ω, market.portfolioExcessReturn 1 1 w ω ∂law) 0
        √(Var[market.portfolioExcessReturn 1 1 w; law]) = 1 / 3 ∧
      OnePeriodVector.IsCentringMeasure law
        (fun ω ↦ WithLp.toLp 2 (fun i ↦ market.grossReturn i 1 ω - 1))
        (law.withDensity fun ω ↦ ENNReal.ofReal (m ω)) := by
  let ref (ω : Bool × Bool) : ℝ := if ω.1 then 2 / 3 else 4 / 3
  have href : market.IsSignedSDF 1 1 ref := by
    constructor
    · intro i
      cases i
      exact ⟨4, by norm_num, fun _ ↦ by norm_num [market, Market.oneDate]⟩
    · change (∫ ω, ref ω ∂law) = _
      rw [integral_first (fun b ↦ if b then (2 : ℝ) / 3 else 4 / 3)]
      norm_num
    · intro i
      cases i
      change (∫ ω, ref ω * (market.grossReturn () 1 ω - 1) ∂law) = 0
      simp_rw [gross]
      change (∫ ω : Bool × Bool,
        (fun b ↦ (if b then (2 : ℝ) / 3 else 4 / 3) * (FairCoin.stockValue b / 4 - 1)) ω.1
        ∂law) = 0
      rw [integral_first (fun b ↦
        (if b then (2 : ℝ) / 3 else 4 / 3) * (FairCoin.stockValue b / 4 - 1))]
      norm_num [FairCoin.stockValue]
  have hprem : (∫ ω, (market.grossReturn () 1 ω - 1) ∂law) = 1 / 4 := by
    simp_rw [gross]
    change (∫ ω : Bool × Bool, (fun b ↦ FairCoin.stockValue b / 4 - 1) ω.1 ∂law) = _
    rw [integral_first (fun b ↦ FairCoin.stockValue b / 4 - 1)]
    norm_num [FairCoin.stockValue]
  obtain ⟨m, w, hm, hmin, hform, -, -, hS, -⟩ :=
    market.exists_hansenJagannathanFrontier href one_pos ⟨(), by
      rw [market_probability, hprem]
      norm_num⟩
  have hμ : (∫ ω, market.portfolioExcessReturn 1 1 w ω ∂law) = w () / 4 := by
    simp_rw [excess]
    change (∫ ω : Bool × Bool, (fun b ↦ w () * (FairCoin.stockValue b / 4 - 1)) ω.1 ∂law) = _
    rw [integral_first (fun b ↦ w () * (FairCoin.stockValue b / 4 - 1))]
    norm_num [FairCoin.stockValue]
    ring
  have hvals (ω : Bool × Bool) :
      m ω = if ω.1 then 1 - (3 / 4) * w () else 1 + (3 / 4) * w () := by
    rw [hform, excess, market_probability]
    rw [hμ]
    cases h : ω.1 <;> norm_num [h, FairCoin.stockValue] <;> ring
  have hweight : w () = 4 / 9 := by
    have h := hm.prices ()
    change (∫ ω, m ω * (market.grossReturn () 1 ω - 1) ∂law) = 0 at h
    simp_rw [hvals, gross] at h
    change (∫ ω : Bool × Bool, (fun b ↦ (if b then 1 - (3 / 4) * w () else 1 + (3 / 4) * w ())
      * (FairCoin.stockValue b / 4 - 1)) ω.1 ∂law) = 0 at h
    rw [integral_first (fun b ↦ (if b then 1 - (3 / 4) * w () else 1 + (3 / 4) * w ()) *
      (FairCoin.stockValue b / 4 - 1))] at h
    norm_num [FairCoin.stockValue] at h
    linarith
  have hmval (ω : Bool × Bool) : m ω = ref ω := by
    rw [hvals, hweight]
    cases h : ω.1 <;> norm_num [ref, h]
  have hVar : Var[m; law] = 1 / 9 := by
    have hmean : (∫ ω, m ω ∂law) = 1 := by
      simpa only [market_probability, div_one] using hm.mean
    rw [variance_eq_integral (measurable_of_finite m).aemeasurable, hmean]
    simp_rw [hmval]
    change (∫ ω : Bool × Bool, (fun b ↦ ((if b then (2 : ℝ) / 3 else 4 / 3) - 1) ^ 2) ω.1
      ∂law) = _
    rw [integral_first (fun b ↦ ((if b then (2 : ℝ) / 3 else 4 / 3) - 1) ^ 2)]
    norm_num
  refine ⟨m, w, hmval, hm, ?_, ?_, ?_⟩
  · simpa only [market_probability] using hmin
  · rw [market_probability] at hS
    change sharpeRatio (∫ ω, market.portfolioExcessReturn 1 1 w ω ∂law) 0
      √(Var[market.portfolioExcessReturn 1 1 w; law]) =
        √(Var[m; law]) / (1 / 1) at hS
    rw [hVar, show (1 / 9 : ℝ) = (1 / 3) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : 0 ≤ (1 / 3 : ℝ))] at hS
    simpa using hS
  · have hf (ω : Bool × Bool) : 0 < m ω := by
      rw [hmval]
      cases h : ω.1 <;> norm_num [ref, h]
    simpa only [market_probability, one_mul] using hm.isCentringMeasure_withDensity one_pos hf

/-- The optimal pricing kernel, with values `2/3` and `4/3`, meets the expected shortfall
density cap at level `1/4`. Its valuation of any loss is a lower bound on the market's
capital after trading. -/
theorem tailCapitalLowerBound (H : Bool × Bool → ℝ) :
    (∫ ω, (if ω.1 then (2 : ℝ) / 3 else 4 / 3) * H ω ∂law) ≤
      hedgedRisk (fun L ↦ expectedShortfall L law (1 / 4))
        (market.portfolioExcessReturnLinear 1 1).range H := by
  obtain ⟨m, -, hm, hmPrice, -, -, -⟩ := optimalKernel
  have h0 : ∀ᵐ ω ∂market.P, 0 ≤ m ω := .of_forall fun ω ↦ by
    rw [hm]
    cases h : ω.1 <;> norm_num [h]
  have hcap : ∀ᵐ ω ∂market.P, 1 * m ω ≤ (1 - (1 / 4 : ℝ))⁻¹ := .of_forall fun ω ↦ by
    rw [hm]
    cases h : ω.1 <;> norm_num [h]
  simpa only [market_probability, one_mul, hm] using hmPrice.integral_mul_le_hedgedExpectedShortfall
    one_pos (by norm_num [Set.mem_Ioo]) h0 hcap H

end MathFinLib.Examples.MarketSharpeBound
