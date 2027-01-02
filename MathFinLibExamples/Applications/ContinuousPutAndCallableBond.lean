/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# Continuous exercise in a deterministic bond market

The account is worth `1 + t` at time `t`. A traded bond pays one at time one and is worth
`(1 + t) / 2`, as the contract valuation formula confirms. Exercise is allowed at any time through
one half. A strike-one American put on the bond costs one half. The issuer's option to repurchase
the bond for one half costs one sixth. These are minimum hedge capitals. The two proofs use the
payoff at time zero for the put and at the exercise deadline for the issuer's option.

## What the library supplies

* `Market.priceAt_pay_one_of_numeraire` identifies the traded asset with the unit bond.
* `Rates.deterministicMarket` supplies the traded bond and bank account.
* `Market.americanPrice_isLeast_admissible_hedge` turns each stopping value into a minimum hedge.

## Source

An illustrative deterministic exercise market using Kramkov's American superhedging theorem.
-/

@[expose] public section

open MathFinLib MathFinLib.Contracts MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal

namespace MathFinLib.Examples.ContinuousPutAndCallableBond

private theorem account_pos (t : ℝ≥0) : 0 < (1 : ℝ) + t := by positivity

/-- A deterministic account and unit zero-coupon bond with maturity one. -/
noncomputable def market : Market Unit Unit :=
  Rates.deterministicMarket (Measure.dirac ()) (fun t ↦ 1 + (t : ℝ))
    (fun _ ↦ by positivity) fun _ ↦ 1

instance : IsProbabilityMeasure market.P :=
  inferInstanceAs (IsProbabilityMeasure (Measure.dirac ()))

instance : market.𝓕.IsComplete market.P where
  measurableSet_of_null {s} _ _ := by
    change MeasurableSet[(⊥ : MeasurableSpace Unit)] s
    rw [MeasurableSpace.measurableSet_bot_iff]
    by_cases h : () ∈ s
    · exact Or.inr (eq_univ_of_forall fun ω ↦ by cases ω; exact h)
    · exact Or.inl (eq_empty_iff_forall_notMem.2 fun ω ↦ by cases ω; exact h)

instance : market.𝓕.IsRightContinuous where
  RC t := by
    rw [Filtration.rightCont_eq]
    exact iInf₂_le_of_le (t + 1) (lt_add_one t) le_rfl

/-- The exercise deadline is before the bond matures. -/
noncomputable def exerciseHorizon : ℝ≥0 := 1 / 2

/-- The traded asset is the market value of the contract paying one at maturity. -/
theorem asset_eq_bondPrice (t : ℝ≥0) :
    market.asset () t = market.priceAt market.P t (zeroCouponBond 1) := by
  exact (Market.priceAt_pay_one_of_numeraire (M := market) (f := fun u ↦ 1 + (u : ℝ))
    (fun _ _ ↦ rfl) market.P t 1).symm

private theorem asset_eq (t : ℝ≥0) (ω : Unit) : market.asset () t ω = (1 + (t : ℝ)) / 2 := by
  norm_num [market, Rates.deterministicMarket]

private theorem deflated_eq (i : Unit) (t : ℝ≥0) (ω : Unit) :
    market.deflated i t ω = 1 / 2 := by
  cases i
  rw [Market.deflated, asset_eq]
  change ((1 + (t : ℝ)) / 2) / (1 + (t : ℝ)) = 1 / 2
  field_simp [show (1 + (t : ℝ)) ≠ 0 by positivity]

private theorem continuous_deflated (i : Unit) (ω : Unit) :
    Continuous (fun t ↦ market.deflated i t ω) := by
  simp only [deflated_eq, continuous_const]

private theorem localPricingLaw_mem : market.P ∈ market.localPricingLaws exerciseHorizon := by
  have h : market.IsPricingMeasure exerciseHorizon market.P :=
    Rates.isPricingMeasure_deterministicMarket market.P _ account_pos (fun _ ↦ 1) exerciseHorizon
  exact h.mem_localPricingLaws (fun i ω ↦ (continuous_deflated i ω).continuousOn)
    ⟨inferInstance, .rfl, .rfl⟩

private theorem deflator_eq (t : ℝ≥0) (ω : Unit) :
    market.deflator t ω = 1 / (1 + (t : ℝ)) := by
  norm_num [Market.deflator, market, Rates.deterministicMarket]

private theorem putReward_eq (t : ℝ≥0) (ω : Unit) :
    market.exerciseValue (europeanPutPayoff 1) t ω =
      (1 / (1 + (t : ℝ))) * max (1 - (1 + (t : ℝ)) / 2) 0 := by
  simp [Market.exerciseValue, deflator_eq, europeanPutPayoff, Payoff.eval, scenarioAt, asset_eq]

private theorem callReward_eq (t : ℝ≥0) (ω : Unit) :
    market.exerciseValue (europeanCallPayoff (1 / 2)) t ω =
      (t : ℝ) / (2 * (1 + (t : ℝ))) := by
  have ht : 0 ≤ (t : ℝ) := t.coe_nonneg
  simp only [Market.exerciseValue, deflator_eq, europeanCallPayoff, Payoff.call, Payoff.eval,
    scenarioAt, asset_eq]
  have he : (1 + (t : ℝ)) / 2 - 1 / 2 = (t : ℝ) / 2 := by ring
  rw [he, max_eq_left (by positivity)]
  field_simp [show (1 + (t : ℝ)) ≠ 0 by positivity]

private theorem putBound (t : ℝ≥0) (ω : Unit) :
    0 ≤ market.exerciseValue (europeanPutPayoff 1) t ω ∧
      market.exerciseValue (europeanPutPayoff 1) t ω ≤ 1 / 2 := by
  rw [putReward_eq]
  have ht : 0 ≤ (t : ℝ) := t.coe_nonneg
  refine ⟨mul_nonneg (by positivity) (le_max_right _ _), ?_⟩
  have hd : 1 / (1 + (t : ℝ)) ≤ 1 := (div_le_one₀ (by positivity)).2 (by linarith)
  exact (mul_le_of_le_one_left (le_max_right _ _) hd).trans
    (max_le (by linarith) (by norm_num))

private theorem callBound (t : ℝ≥0) (ht : t ≤ exerciseHorizon) (ω : Unit) :
    0 ≤ market.exerciseValue (europeanCallPayoff (1 / 2)) t ω ∧
      market.exerciseValue (europeanCallPayoff (1 / 2)) t ω ≤ 1 / 6 := by
  rw [callReward_eq]
  have ht' : (t : ℝ) ≤ 1 / 2 := by
    simpa [exerciseHorizon] using NNReal.coe_le_coe.2 ht
  exact ⟨by positivity, (div_le_iff₀ (by positivity)).2 (by linarith)⟩

private theorem minCapital_of_bound (g : ℝ≥0 → Payoff Unit)
    (hr : ∀ ω, IsRightContinuous (fun t ↦ market.exerciseValue g t ω)) {C : ℝ}
    (hb : ∀ t ≤ exerciseHorizon, ∀ ω, 0 ≤ market.exerciseValue g t ω ∧
      market.exerciseValue g t ω ≤ C)
    {u : ℝ≥0} (hu : u ≤ exerciseHorizon) (he : ∀ ω, market.exerciseValue g u ω = C) :
    IsLeast {x : ℝ | ∃ a Y, IsAdmissibleIntegral market.𝓕 market.P
      (market.priceGain exerciseHorizon) exerciseHorizon a Y ∧
      ∀ᵐ ω ∂market.P, ∀ t ≤ exerciseHorizon, market.exerciseValue g t ω ≤ x + Y t ω} C := by
  have hn : (market.localPricingLaws exerciseHorizon).Nonempty := ⟨_, localPricingLaw_mem⟩
  have h0 (f : Unit → ℝ) : f = fun _ ↦ f () :=
    funext fun ω ↦ congrArg f (Subsingleton.elim ω ())
  have hAd : StronglyAdapted market.𝓕 (market.exerciseValue g) := fun t ↦ by
    rw [h0 (market.exerciseValue g t)]
    exact stronglyMeasurable_const
  have hp (Q : Measure Unit) (hQ : Q ∈ market.localPricingLaws exerciseHorizon) :
      market.americanPrice Q g exerciseHorizon = C := by
    have := hQ.1.isProb
    have hcap (θ : StoppingRule market.𝓕 exerciseHorizon) :
        ∫ ω, market.exerciseValue g (θ.time ω) ω ∂Q ≤ C := by
      have hI := integrable_stoppingRule_reward (P := Q) hAd hr (C := C)
        (fun t ht ω ↦ by
          rw [Real.norm_of_nonneg (hb t ht ω).1]
          exact (hb t ht ω).2) θ
      simpa using integral_mono hI (integrable_const C) fun ω ↦ (hb _ (θ.le_horizon ω) ω).2
    apply le_antisymm (market.americanPrice_le hcap)
    have hh := market.integral_le_americanPrice hcap (.constant market.𝓕 exerciseHorizon u hu)
    simpa only [StoppingRule.constant, he, integral_const, probReal_univ, one_smul] using hh
  have heq : ((fun Q ↦ market.americanPrice Q g exerciseHorizon) ''
      market.localPricingLaws exerciseHorizon) = {C} := by
    ext p
    constructor
    · rintro ⟨Q, hQ, rfl⟩
      exact mem_singleton_iff.2 (hp Q hQ)
    · rintro hp'
      exact ⟨market.P, localPricingLaw_mem, (hp _ localPricingLaw_mem).trans
        (mem_singleton_iff.1 hp').symm⟩
  simpa only [heq, csSup_singleton] using market.americanPrice_isLeast_admissible_hedge
    (fun i ω ↦ (continuous_deflated i ω).continuousOn) hn
    (fun f _ ↦ ⟨f (), .of_forall (congrFun (h0 f))⟩) hAd hr hb

/-- The least predictable hedge capital for the strike-one American put is one half. -/
theorem americanPut_least_capital :
    IsLeast {x : ℝ | ∃ a Y, IsAdmissibleIntegral market.𝓕 market.P
      (market.priceGain exerciseHorizon) exerciseHorizon a Y ∧
      ∀ᵐ ω ∂market.P, ∀ t ≤ exerciseHorizon,
        market.exerciseValue (europeanPutPayoff 1) t ω ≤ x + Y t ω} (1 / 2) := by
  apply minCapital_of_bound (g := europeanPutPayoff 1) (u := 0) _ (fun t _ ↦ putBound t)
    zero_le (fun ω ↦ by norm_num [putReward_eq])
  intro ω
  have h : Continuous (fun t : ℝ≥0 ↦ (1 : ℝ) + t) := continuous_const.add NNReal.continuous_coe
  simp_rw [putReward_eq]
  exact ((continuous_const.div h (fun _ ↦ by positivity)).mul
    ((continuous_const.sub (h.div_const 2)).max continuous_const)).isRightContinuous

/-- The least capital covering every exercise date of the issuer's repurchase option is one
sixth. The callable bond's repurchase price is one half. -/
theorem callableBondOption_least_capital :
    IsLeast {x : ℝ | ∃ a Y, IsAdmissibleIntegral market.𝓕 market.P
      (market.priceGain exerciseHorizon) exerciseHorizon a Y ∧
      ∀ᵐ ω ∂market.P, ∀ t ≤ exerciseHorizon,
        market.exerciseValue (europeanCallPayoff (1 / 2)) t ω ≤ x + Y t ω} (1 / 6) := by
  apply minCapital_of_bound (g := europeanCallPayoff (1 / 2)) (u := exerciseHorizon)
    _ callBound le_rfl (fun ω ↦ by norm_num [callReward_eq, exerciseHorizon])
  intro ω
  have h : Continuous (fun t : ℝ≥0 ↦ (1 : ℝ) + t) := continuous_const.add NNReal.continuous_coe
  have hpos (t : ℝ≥0) : (2 : ℝ) * (1 + t) ≠ 0 :=
    (mul_pos (by norm_num) (account_pos t)).ne'
  simp_rw [callReward_eq]
  exact (NNReal.continuous_coe.div (continuous_const.mul h) hpos).isRightContinuous

end MathFinLib.Examples.ContinuousPutAndCallableBond
