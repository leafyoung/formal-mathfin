/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# Call calibration, American hedging and relative portfolio returns

A zero shadow on one atom suffices to fit a one-maturity sheet if positivity is relaxed.
A separate two-date quote has a sharp pathwise cash bound. At zero interest, the European put
price funds a continuous American hedge. The last examples give a two-stock entropy threshold.

## What the library supplies

* `FitsSheet`, `CellCertificate.fit` and `singleDate_no_positive_model`.
* Lee's terminal cash account and the two-stock entropy bound.

## Source

The two-date illustration uses Minhyeok Lee, arXiv:2607.27649, Theorem 3.2.
-/

@[expose] public section

namespace MathFinLib.Examples.QuotedCallsAndPortfolios

open MathFinLib MathFinLib.BidAskCalls MeasureTheory Set
open scoped NNReal

/-- Both observed call prices and the initial shadow fit on two equiprobable atoms,
if the lower atom may have zero stock value. -/
theorem zero_shadow_boundary :
    let x : Fin 2 → ℝ := ![1, 7]
    let y : Fin 2 → ℝ := ![0, 6]
    (∀ i, |x i - y i| ≤ 1) ∧ (∑ i, (1/2) * y i) = 3 ∧
      (∑ i, (1/2) * max (x i - 2) 0) = 5/2 ∧ (∑ i, (1/2) * max (x i - 3) 0) = 2 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num
  all_goals norm_num [Fin.sum_univ_two]

/-- A one-strike model. Its first state has mass one half and price one, the second has
mass one half and price five. The call struck at three costs one inside its bid and ask. -/
theorem one_call_fit :
    FitsSheet (fun _ : Unit ↦ 3) (fun _ ↦ 9/10) (fun _ ↦ 11/10) (1/2) (29/10) (31/10)
      (fun _ : Fin 2 ↦ 1/2) ![1, 5] ![1, 5] := by
  constructor
  · intro a
    norm_num
  · norm_num [Fin.sum_univ_two]
  · intro a ha
    fin_cases a <;> norm_num
  · norm_num [statePricePricing, Fin.sum_univ_two, Set.mem_Icc]
  · intro i
    norm_num [statePricePricing, Fin.sum_univ_two, Set.mem_Icc]

/-- The call sheet with strike three and positive shadow prices yields a finite certificate. -/
theorem one_call_certificate :
    ∃ p u v, CellCertificate (fun _ : Unit ↦ 3) (fun _ ↦ 9/10) (fun _ ↦ 11/10)
      (1/2) (29/10) (31/10) p u v := by
  apply finite_calibration_iff.mp
  exact ⟨Fin 2, inferInstance, _, _, _, one_call_fit⟩

/-- In this joint scenario the initial credit is retained and the hedge breaks even thereafter. -/
theorem stock_flip_tight :
    (2/3 : ℝ)*(601/100) - 499/100 + (201/100)/3 = -(47/150) ∧
      leeTerminalCash 1 4 3 5 6 = 0 := by
  norm_num [leeTerminalCash]

/-- The separate mean quotes 6, 5 and 2 are strictly inside the executable spreads. -/
theorem individual_prices_inside_spreads :
    (6 : ℝ) ∈ Ioo (599/100) (601/100) ∧ (5 : ℝ) ∈ Ioo (499/100) (501/100) ∧
    (2 : ℝ) ∈ Ioo (199/100) (201/100) := by
  norm_num [Set.mem_Ioo]

/-- With a zero rate, no dividends and a positive spot, the European put price suffices to
cover early exercise at any date. Every square-integrable stock hedge costs at least this price. -/
theorem zero_rate_american_put {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : ProbabilityTheory.IsPreBrownianReal B P)
    (hm : ∀ t, Measurable (B t)) (hc : ∀ ω, Continuous (B · ω))
    {K σ S : ℝ} (hK : 0 < K) (hσ : 0 < σ) (hS : 0 < S) (T : ℝ≥0) :
    IsLeast (BlackScholes.AmericanPut.Stopping.stockHedgeCapitals hB hm hc K 0 σ S T)
      (bsPutPrice K 0 σ S T) := by
  have he := BlackScholes.AmericanPut.Stopping.americanPutValue_eq_bsPutPrice_add_premium
    (hB.isFilteredPreBrownian hm) hc hK (le_refl 0) hσ hS T
  simp only [zero_mul, mul_zero, intervalIntegral.integral_zero, add_zero] at he
  rw [← he]
  exact BlackScholes.AmericanPut.Stopping.americanPut_isLeast_stock_hedge
    hB hm hc hK (le_refl 0) hσ hS T

/-- A zero-rate American put costs the European price even when every admissible predictable
stock gain is allowed. The minimum is attained. -/
theorem zero_rate_admissible_american_put {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] [P.IsComplete] {B : ℝ≥0 → Ω → ℝ}
    (hB : ProbabilityTheory.IsPreBrownianReal B P) (hm : ∀ t, Measurable (B t))
    (hc : ∀ ω, Continuous (B · ω)) {K σ S : ℝ} (hK : 0 < K) (hσ : 0 < σ) (hS : 0 < S)
    (T : ℝ≥0) :
    IsLeast (BlackScholes.AmericanPut.Stopping.admissibleStockHedgeCapitals P hm K 0 σ S T)
      (bsPutPrice K 0 σ S T) := by
  have he := BlackScholes.AmericanPut.Stopping.americanPutValue_eq_bsPutPrice_add_premium
    (hB.isFilteredPreBrownian hm) hc hK (le_refl 0) hσ hS T
  simp only [zero_mul, mul_zero, intervalIntegral.integral_zero, add_zero] at he
  rw [← he]
  exact BlackScholes.AmericanPut.Stopping.americanPut_isLeast_admissible_stock_hedge
    hB hm hc hK (le_refl 0) hσ hS T

/-- An entropy drift larger than log two exceeds initial entropy even for an unequal start. -/
theorem unequal_weight_threshold {g : ℝ} (hg : Real.log 2 < g) :
    weightEntropy ![(1/4 : ℝ), 3/4] < g := by
  convert (weightEntropy_pair_le (1/4)).trans_lt hg using 1
  norm_num

/-- With two equally weighted stocks at inception and variation accruing at least at rate η,
a unit investment stays nonnegative and beats the market at any horizon past log(2)/η. -/
theorem two_stock_horizon {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 m} [IsFiniteMeasure P] [𝓕.IsComplete P]
    {μ : Fin 2 → ℝ≥0 → Ω → ℝ} (hμ : ∀ i, IsSemimartingale 𝓕 P (μ i))
    (hc : ∀ i ω, Continuous (μ i · ω)) (hs : ∀ᵐ ω ∂P, ∀ t, ∑ i, μ i t ω = 1)
    (hp : ∀ t ω i, 0 < μ i t ω) (h0 : ∀ᵐ ω ∂P, ∀ i, μ i 0 ω = 1/2)
    {η : ℝ} (hη : 0 < η) (T : ℝ≥0) (hT : Real.log 2 / η < T)
    (hvar : ∀ᵐ ω ∂P, η * T ≤ entropyVariation 𝓕 P μ T ω) :
    ∃ φ Y, IsVectorIntegral 𝓕 P μ φ Y ∧ ∀ᵐ ω ∂P,
      (∀ t, ∑ i, μ i t ω * φ i (t, ω) = 1 + Y t ω ∧ 0 ≤ 1 + Y t ω) ∧ 1 < 1 + Y T ω := by
  have hi : ∀ᵐ ω ∂P, weightEntropy (μ · 0 ω) = Real.log 2 := by
    filter_upwards [h0] with ω h
    simpa only [h] using weightEntropy_equal_pair
  obtain ⟨φ, Y, hY, hw⟩ := entropy_relative_wealth hμ hc hs hp (Real.log_pos (by norm_num)) hi
  refine ⟨φ, Y, hY, ?_⟩
  filter_upwards [hw, hvar] with ω he hv
  refine ⟨fun t ↦ ⟨(he t).1, (he t).2.2.1⟩, (he T).2.2.2 ?_⟩
  exact ((div_lt_iff₀ hη).mp hT).trans_le ((mul_comm η (T : ℝ)) ▸ hv)

end MathFinLib.Examples.QuotedCallsAndPortfolios
