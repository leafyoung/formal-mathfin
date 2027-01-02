/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib

/-!
# A forward-start call without a model

A forward-start call pays `(S₂ - S₁)⁺`: the strike is the price at the first date. Suppose only the
calls of the two dates are quoted, at all strikes, and rates are zero. They give the laws `μ 0` and
`μ 1` of the two prices, and no more.

* There is a cheapest and a dearest martingale model that fits the quotes, and their prices are
  the supremum and the infimum of the prices of hedges with cash, the asset, calls and one trade at
  the first date (`exists_models_forwardStart`).
* For every strike `K` the calendar spread `(S₂ - K)⁺ - (S₁ - K)⁺` is a subhedge, and the call
  at the second date with the put at the first, `(S₂ - K)⁺ + (K - S₁)⁺`, is a superhedge. So every
  fitting model has its price between the two quotes (`forwardStart_mem_Icc`). The same hedges
  bound the actual contract in a calibrated market, even if it has additional information
  (`forwardStart_price_mem_Icc`).

**Limits.** Prices are discounted and strikes are quoted without a gap. The two explicit hedges use
no trade at the first date and are in general not the best ones.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open MathFinLib MathFinLib.MartingaleTransport
open scoped NNReal

namespace MathFinLib.Examples.ForwardStartBounds

variable {μ : Fin 2 → ProbabilityMeasure ℝ}

/-- The payoff of the forward-start call on the path `s`. -/
noncomputable def payoff (s : Fin 2 → ℝ) : ℝ := max (s 1 - s 0) 0

private lemma continuous_payoff : Continuous payoff := by unfold payoff; fun_prop

private lemma abs_payoff_le (s : Fin 2 → ℝ) : |payoff s| ≤ 2 * (1 + ‖s‖) := by
  have h0 := abs_le.1 (norm_le_pi_norm s 0)
  have h1 := abs_le.1 (norm_le_pi_norm s 1)
  rw [payoff, abs_of_nonneg (le_max_right _ _)]
  exact max_le (by linarith) (by positivity)

/-- **The cheapest and the dearest model exist, and their prices are hedging prices.** -/
theorem exists_models_forwardStart (hμ : IsPeacock μ) :
    (∃ P ∈ ProcessLaw.martingaleLaws μ, erealIntegral P.toMeasure (fun s ↦ (payoff s : EReal)) =
      ⨆ p ∈ subhedgePrices callPortfolios μ fun s ↦ (payoff s : EReal), (p : EReal)) ∧
    ∃ P ∈ ProcessLaw.martingaleLaws μ, erealIntegral P.toMeasure (fun s ↦ (payoff s : EReal)) =
      ⨅ p ∈ superhedgePrices callPortfolios μ fun s ↦ (payoff s : EReal), (p : EReal) := by
  have hc : Continuous fun s ↦ (payoff s : EReal) :=
    continuous_coe_real_ereal.comp continuous_payoff
  exact ⟨(isLeast_erealIntegral_callPortfolios hμ hc.lowerSemicontinuous (C := 2) fun s ↦
      EReal.coe_le_coe_iff.2 (abs_le.1 (abs_payoff_le s)).1).1,
    (isGreatest_erealIntegral_callPortfolios hμ hc.upperSemicontinuous (C := 2) fun s ↦
      EReal.coe_le_coe_iff.2 (abs_le.1 (abs_payoff_le s)).2).1⟩

private theorem forwardStart_hedges (K : ℝ) :
    (∫ x, max (x - K) 0 ∂(μ 1 : Measure ℝ) - ∫ x, max (x - K) 0 ∂(μ 0 : Measure ℝ)) ∈
      subhedgePrices callPortfolios μ (fun s ↦ (payoff s : EReal)) ∧
    (∫ x, max (x - K) 0 ∂(μ 1 : Measure ℝ) + ∫ x, max (K - x) 0 ∂(μ 0 : Measure ℝ)) ∈
      superhedgePrices callPortfolios μ (fun s ↦ (payoff s : EReal)) := by
  have hput (x : ℝ) : (K • cashClaim - assetClaim + callClaim K).1 x = max (K - x) 0 := by
    change K * 1 - x + max (x - K) 0 = max (K - x) 0
    rcases le_total x K with h | h
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
  have hsum (f : Fin (1 + 1) → ℝ) : ∑ i, f i = f 0 + f 1 := Fin.sum_univ_two f
  have hgain (s : Fin (1 + 1) → ℝ) : gain (0 : Strategy 1 ℝ) s = 0 := by
    simp [gain, holdingsGain]
  have hlow : ∫ x, max (x - K) 0 ∂(μ 1 : Measure ℝ) - ∫ x, max (x - K) 0 ∂(μ 0 : Measure ℝ) ∈
      subhedgePrices callPortfolios μ fun s ↦ (payoff s : EReal) := by
    refine ⟨![-callClaim K, callClaim K], 0, fun i ↦ ?_, fun s ↦ EReal.coe_le_coe_iff.2 ?_, ?_⟩
    · fin_cases i
      exacts [callPortfolios.neg_mem (callClaim_mem K), callClaim_mem K]
    · rw [hsum, hgain, add_zero]
      change -max (s 0 - K) 0 + max (s 1 - K) 0 ≤ max (s 1 - s 0) 0
      grind
    · rw [hsum]
      change _ = ∫ x, -max (x - K) 0 ∂(μ 0 : Measure ℝ) + ∫ x, max (x - K) 0 ∂(μ 1 : Measure ℝ)
      rw [integral_neg]; ring
  have hup : ∫ x, max (x - K) 0 ∂(μ 1 : Measure ℝ) + ∫ x, max (K - x) 0 ∂(μ 0 : Measure ℝ) ∈
      superhedgePrices callPortfolios μ fun s ↦ (payoff s : EReal) := by
    refine ⟨![K • cashClaim - assetClaim + callClaim K, callClaim K], 0, fun i ↦ ?_,
      fun s ↦ EReal.coe_le_coe_iff.2 ?_, ?_⟩
    · fin_cases i
      exacts [callPortfolios.add_mem
        (callPortfolios.sub_mem (callPortfolios.smul_mem K cashClaim_mem) assetClaim_mem)
        (callClaim_mem K), callClaim_mem K]
    · rw [hsum, hgain, add_zero]
      change max (s 1 - s 0) 0 ≤
        (K • cashClaim - assetClaim + callClaim K).1 (s 0) + max (s 1 - K) 0
      rw [hput]
      grind
    · rw [hsum]
      change _ = ∫ x, (K • cashClaim - assetClaim + callClaim K).1 x ∂(μ 0 : Measure ℝ) +
        ∫ x, max (x - K) 0 ∂(μ 1 : Measure ℝ)
      simp only [hput]
      exact add_comm _ _
  exact ⟨hlow, hup⟩

/-- **Two hedges with one strike.** In every martingale model that fits the quotes, the
forward-start call costs at least the calendar spread at `K` and at most the later call plus the
earlier put. -/
theorem forwardStart_mem_Icc {P : ProcessLaw (Fin 2) ℝ}
    (hP : P ∈ ProcessLaw.martingaleLaws μ) (K : ℝ) :
    ∫ s, payoff s ∂P.toMeasure ∈ Set.Icc
      (∫ x, max (x - K) 0 ∂(μ 1 : Measure ℝ) - ∫ x, max (x - K) 0 ∂(μ 0 : Measure ℝ))
      (∫ x, max (x - K) 0 ∂(μ 1 : Measure ℝ) + ∫ x, max (K - x) 0 ∂(μ 0 : Measure ℝ)) := by
  have hi : Integrable payoff P.toMeasure :=
    ((hP.2.integrable 1).sub (hP.2.integrable 0)).pos_part
  have hμ (i : Fin 2) : Integrable id (μ i : Measure ℝ) := by
    have hm := congrArg (fun Q : ProbabilityMeasure ℝ ↦ (Q : Measure ℝ)) (hP.1 i)
    change Measure.map (fun s : Fin 2 → ℝ ↦ s i) P.toMeasure = (μ i : Measure ℝ) at hm
    rw [← hm]
    exact (integrable_map_measure aestronglyMeasurable_id
      (measurable_pi_apply i).aemeasurable).2 (hP.2.integrable i)
  obtain ⟨hlow, hup⟩ := forwardStart_hedges (μ := μ) K
  have h1 := le_erealIntegral_of_mem_subhedgePrices hμ hP hlow
  have h2 := erealIntegral_le_of_mem_superhedgePrices hμ hP hup
  rw [erealIntegral_coe hi, EReal.coe_le_coe_iff] at h1 h2
  exact ⟨h1, h2⟩

/-- The same finite call portfolios bound the price of the forward-start contract in a market
that fits the calls on the two dates. The market filtration need not be the stock filtration. -/
theorem forwardStart_price_mem_Icc {Ω : Type*} [MeasurableSpace Ω] {M : Market Unit Ω}
    {Q : Measure Ω} {T : ℝ≥0} (hQ : M.IsPricingMeasure T Q) (hN : M.IsMoneyMarket 0)
    {τ : Fin 2 → ℝ≥0} (hτ : Monotone τ) (hτT : ∀ i, τ i ≤ T)
    (hμ : ∀ i, Integrable id (μ i : Measure ℝ))
    (hcall : ∀ i K, M.price Q (Contracts.europeanCall K (τ i)) =
      ∫ x, max (x - K) 0 ∂(μ i : Measure ℝ)) (K : ℝ) :
    M.price Q (Contracts.forwardStartCall 1 (τ 0) (τ 1)) ∈ Set.Icc
      (∫ x, max (x - K) 0 ∂(μ 1 : Measure ℝ) - ∫ x, max (x - K) 0 ∂(μ 0 : Measure ℝ))
      (∫ x, max (x - K) 0 ∂(μ 1 : Measure ℝ) + ∫ x, max (K - x) 0 ∂(μ 0 : Measure ℝ)) := by
  let X : Ω → ℝ := fun ω ↦ payoff (fun i ↦ M.asset () (τ i) ω)
  have hm (i : Fin 2) : Integrable (M.asset () (τ i)) Q :=
    (hQ.mono (hτT i)).integrable_asset hN
  have hi : Integrable X Q := ((hm 1).sub (hm 0)).pos_part
  have hΦ : Measurable fun s ↦ (payoff s : EReal) :=
    (continuous_coe_real_ereal.comp continuous_payoff).measurable
  obtain ⟨hlow, hup⟩ := forwardStart_hedges (μ := μ) K
  obtain ⟨hlo, hhi⟩ := hQ.erealIntegral_mem_Icc_of_price_europeanCall hN hτ hτT hμ hcall hΦ
  have hleft := (le_iSup₂ (f := fun p (_ : p ∈ subhedgePrices callPortfolios μ
    (fun s ↦ (payoff s : EReal))) ↦ (p : EReal)) _ hlow).trans hlo
  have hright := hhi.trans (iInf₂_le (f := fun p (_ : p ∈ superhedgePrices callPortfolios μ
    (fun s ↦ (payoff s : EReal))) ↦ (p : EReal)) _ hup)
  change _ ≤ erealIntegral Q (fun ω ↦ (X ω : EReal)) at hleft
  change erealIntegral Q (fun ω ↦ (X ω : EReal)) ≤ _ at hright
  rw [erealIntegral_coe hi, EReal.coe_le_coe_iff] at hleft hright
  have he : M.price Q (Contracts.forwardStartCall 1 (τ 0) (τ 1)) = ∫ ω, X ω ∂Q := by
    rw [Contracts.forwardStartCall, Market.price_pay_of_numeraire_exp hN]
    simp [Contracts.Payoff.eval, Contracts.scenarioAt, X, payoff]
  rw [he]
  exact ⟨hleft, hright⟩

end MathFinLib.Examples.ForwardStartBounds
