/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib
public import MathFinLibExamples.Applications.FairCoin

/-!
# Inflation quotes, base indexing and delayed settlement

Two equally likely CPI fixings, 120 and 80, are observed at date 1 and paid on at date 2.
The account doubles each year, so these payments are discounted by `1/4`. A 10% annual quote
for two years pays fixed growth `121/100`, independently of the base CPI. The swap's value
changes sign when the known base is changed from 100 to 80. With base 80, a par quote must
satisfy the same curve-ratio identity as in the forward-measure model, using a real discount
quote of `5/16` that is consistent with the discounted CPI observation.

In a separate year-on-year market the two gross growth observations are `1` and `4/5`. At a zero
inflation strike, the cap is worthless and the floor pays only in the deflating state. At a
−10% strike, unchanged CPI is enough for a cap payment. These are exact illustrative inputs:
no real CPI data, stochastic denominator model, or fitted Jarrow–Yildirim dynamics is assumed.

## Main results

* `InflationCashflows.two_year_swap_quotes`: the two bases give prices `-21/400` and `1/100`;
  using only one year of fixed growth instead gives `-1/40` at base 100.
* `InflationCashflows.two_year_breakeven_growth`: the fair two-year growth factor, not the annual
  rate itself, equals the real/nominal discount ratio.
* `InflationCashflows.zero_strike_cap_floor`: unchanged or declining CPI makes the cap worth zero;
  the floor is worth `1/40`.
* `InflationCashflows.negative_strike_cap_payment_lag`: with the same year-on-year fixing and
  strike, moving settlement from date 1 to date 2 halves the cap premium.
* `InflationCashflows.zero_strike_growth_spread_price`: a same-strike cap less floor is a signed
  exposure, here worth `-1/40`.

## References

* [R. Jarrow and Y. Yildirim, *Pricing Treasury Inflation Protected Securities and Related
  Derivatives using an HJM Model*][JarrowYildirim2003].

## Tags

inflation swap, CPI base, deflation floor, year-on-year growth, payment lag, MSC 91G30, JEL E31
-/

@[expose] public section

open MeasureTheory ProbabilityTheory MathFinLib.Contracts
open scoped NNReal BigOperators

namespace MathFinLib.Examples.InflationCashflows

/-- A two-state claim paying the revealed date-one quote on a funding curve doubling each year. -/
noncomputable def revealedQuote (v : Bool → ℝ) (q : ℝ) : Market Unit Bool :=
  Market.revealed FairCoin.law (D := fun ω ↦ v ω / 2) (θ := fun _ ↦ 1)
    Measurable.of_discrete measurable_const q (Real.log 2)

private theorem exp_log_two : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)

private theorem quote_fixing (v : Bool → ℝ) (q : ℝ) (ω : Bool) :
    (revealedQuote v q).asset () 1 ω = v ω := by
  unfold revealedQuote
  rw [Market.asset_revealed_of_le (θ := fun _ : Bool ↦ (1 : ℝ))
    (by norm_num : (1 : ℝ) ≤ ((1 : ℝ≥0) : ℝ))]
  norm_num [exp_log_two]
  ring

private theorem quote_numeraire_zero (v : Bool → ℝ) (q : ℝ) (ω : Bool) :
    (revealedQuote v q).numeraire 0 ω = 1 := by
  simp [revealedQuote, Market.revealed]

private theorem quote_numeraire_one (v : Bool → ℝ) (q : ℝ) (ω : Bool) :
    (revealedQuote v q).numeraire 1 ω = 2 := by
  simp [revealedQuote, Market.revealed, exp_log_two]

private theorem quote_numeraire_two (v : Bool → ℝ) (q : ℝ) (ω : Bool) :
    (revealedQuote v q).numeraire 2 ω = 4 := by
  change Real.exp (Real.log 2 * ((2 : ℝ≥0) : ℝ)) = 4
  have h : Real.log 2 * ((2 : ℝ≥0) : ℝ) = Real.log 2 + Real.log 2 := by
    push_cast
    ring
  rw [h, Real.exp_add, exp_log_two]
  norm_num

private theorem quote_deflator_one (v : Bool → ℝ) (q : ℝ) (ω : Bool) :
    (revealedQuote v q).deflator 1 ω = 1 / 2 := by
  rw [Market.deflator, quote_numeraire_zero, quote_numeraire_one]

private theorem quote_deflator_two (v : Bool → ℝ) (q : ℝ) (ω : Bool) :
    (revealedQuote v q).deflator 2 ω = 1 / 4 := by
  rw [Market.deflator, quote_numeraire_zero, quote_numeraire_two]

private theorem quote_pricing (v : Bool → ℝ) (q : ℝ) (h : v true / 4 + v false / 4 = q) :
    (revealedQuote v q).IsPricingMeasure 2 FairCoin.law := by
  unfold revealedQuote
  refine Market.isPricingMeasure_revealed .rfl .rfl Integrable.of_finite (fun t ↦ ?_) 2
  by_cases ht : (t : ℝ) < 1
  · rw [show {ω : Bool | (t : ℝ) < (1 : ℝ)} = Set.univ from by simp [ht], setIntegral_univ,
      FairCoin.integral_eq, probReal_univ, mul_one]
    linarith
  · simp [ht]

/-- The date-1 CPI level, not a gross return. -/
def cpiLevel (ω : Bool) : ℝ := if ω then 120 else 80

/-- The gross year-on-year growth reported at date 1 in the second market. -/
noncomputable def grossGrowth (ω : Bool) : ℝ := if ω then 1 else 4 / 5

/-- A traded claim that reveals its CPI-linked fixing value at date 1. Its earlier price is a
claim price, not the CPI base used to write the swap. -/
noncomputable def cpiMarket : Market Unit Bool := revealedQuote cpiLevel 50

/-- A separate market with a claim whose date-1 quote equals the year-on-year gross growth. -/
noncomputable def growthMarket : Market Unit Bool := revealedQuote grossGrowth (9 / 20)

/-- The fair coin prices the CPI market through its settlement date. -/
theorem cpiPricingLaw : cpiMarket.IsPricingMeasure 2 FairCoin.law :=
  quote_pricing cpiLevel 50 (by norm_num [cpiLevel])

/-- The fair coin also prices the year-on-year market through settlement. -/
theorem growthPricingLaw : growthMarket.IsPricingMeasure 2 FairCoin.law :=
  quote_pricing grossGrowth (9 / 20) (by norm_num [grossGrowth])

/-- Read the date-1 observation and settle one date later. -/
noncomputable def laggedFixing : InflationFixing Unit := ⟨(), 1, 2, by norm_num⟩

/-- The base CPI in the first quote. -/
def base100 : {b : ℝ // 0 < b} := ⟨100, by norm_num⟩

/-- The lower base CPI for the second quote and its synthetic real-curve comparison. -/
def base80 : {b : ℝ // 0 < b} := ⟨80, by norm_num⟩

private theorem price_lagged_swap (base : {b : ℝ // 0 < b}) (years : ℕ) (K : ℝ) :
    cpiMarket.price FairCoin.law (zeroCouponCPISwap laggedFixing base years K) =
      25 / (base : ℝ) - (1 + K) ^ years * (1 / 4) := by
  rw [cpiMarket.price_zeroCouponCPISwap FairCoin.law laggedFixing base years K
    Integrable.of_finite Integrable.of_finite, cpiMarket.price_zeroCouponBond]
  simp only [laggedFixing, cpiMarket, quote_fixing, quote_deflator_two, FairCoin.integral_eq]
  norm_num [cpiLevel]

/-- Changing the CPI base changes the floating side but not the compounded strike. The one-year
comparison keeps settlement fixed and shows the effect of using the wrong quoted tenor. -/
theorem two_year_swap_quotes :
    cpiMarket.price FairCoin.law (zeroCouponCPISwap laggedFixing base100 2 (1 / 10)) = -21 / 400 ∧
    cpiMarket.price FairCoin.law (zeroCouponCPISwap laggedFixing base80 2 (1 / 10)) = 1 / 100 ∧
    cpiMarket.price FairCoin.law (zeroCouponCPISwap laggedFixing base100 1 (1 / 10)) = -1 / 40 := by
  norm_num [price_lagged_swap, base100, base80]

/-- With base 80, the synthetic real-curve quote `5/16` satisfies the CPI identification
hypothesis. Fairness of the written swap implies the existing curve-ratio break-even formula;
the direct price calculation gives the converse. -/
theorem two_year_breakeven_growth (K : ℝ) :
    cpiMarket.price FairCoin.law (zeroCouponCPISwap laggedFixing base80 2 K) = 0 ↔
      (1 + K) ^ 2 = (5 / 16 : ℝ) / (1 / 4) := by
  constructor
  · intro hp
    have hf := (cpiMarket.price_zeroCouponCPISwap_eq_zero_iff FairCoin.law laggedFixing base80 2 K
      cpiPricingLaw (quote_numeraire_zero cpiLevel 50) Integrable.of_finite Integrable.of_finite).mp hp
    refine Inflation.ZCSwap.breakeven_eq (Qn := FairCoin.law) (cpiMarket.numeraire laggedFixing.payment)
      (1 / 4) (5 / 16) (base80 : ℝ) K 2 (cpiMarket.asset laggedFixing.index laggedFixing.fixing)
      (cpiMarket.numeraire_pos _) (cpiMarket.measurable_numeraire _) (by norm_num)
      base80.property ?_ ?_ hf
    · change (1 / 4 : ℝ) = ∫ ω, 1 / (revealedQuote cpiLevel 50).numeraire 2 ω ∂FairCoin.law
      simp only [quote_numeraire_two, FairCoin.integral_eq]
      norm_num
    · simp only [laggedFixing, cpiMarket, quote_numeraire_two, quote_fixing, FairCoin.integral_eq]
      norm_num [cpiLevel, base80]
  · intro h
    rw [price_lagged_swap, h]
    norm_num [base80]

/-- The cap does not pay on unchanged or declining CPI at a zero inflation strike. The floor
pays `1/5` only in the deflating state, worth `1/40` after weighting and discounting. -/
theorem zero_strike_cap_floor :
    growthMarket.price FairCoin.law (yoyInflationCap (fun _ ↦ laggedFixing) 0 1) = 0 ∧
    growthMarket.price FairCoin.law (yoyInflationFloor (fun _ ↦ laggedFixing) 0 1) = 1 / 40 := by
  rw [growthMarket.price_yoyInflationCap FairCoin.law _ _ _ (fun _ _ ↦ Integrable.of_finite)
      (fun _ _ ↦ Integrable.of_finite),
    growthMarket.price_yoyInflationFloor FairCoin.law _ _ _ (fun _ _ ↦ Integrable.of_finite)
      (fun _ _ ↦ Integrable.of_finite)]
  norm_num [Finset.sum_range_one, laggedFixing, growthMarket, quote_deflator_two, quote_fixing,
    FairCoin.integral_eq, grossGrowth, max_def]

/-- A −10% strike gives a gross growth threshold of `9/10`, so in the flat state the cap pays
`1/10`. Deferring that same payoff from date 1 to 2 halves its price from `1/40` to `1/80`. -/
theorem negative_strike_cap_payment_lag :
    growthMarket.price FairCoin.law (yoyInflationCap (fun _ ↦ laggedFixing) (-1 / 10) 1) = 1 / 80 ∧
    growthMarket.price FairCoin.law (yoyInflationCap (fun _ ↦ ⟨(), 1, 1, le_rfl⟩) (-1 / 10) 1) =
      1 / 40 := by
  constructor <;>
    rw [growthMarket.price_yoyInflationCap FairCoin.law _ _ _ (fun _ _ ↦ Integrable.of_finite)
      (fun _ _ ↦ Integrable.of_finite)] <;>
    norm_num [Finset.sum_range_one, laggedFixing, growthMarket, quote_deflator_one,
      quote_deflator_two, quote_fixing, FairCoin.integral_eq, grossGrowth, max_def]

/-- At a zero inflation strike, the signed growth spread costs the cap premium less the floor
premium: it is negative, even though the cap has no value. -/
theorem zero_strike_growth_spread_price :
    growthMarket.price FairCoin.law (payFlows (fun _ ↦ laggedFixing.payment)
      (fun _ ↦ laggedFixing.observation.sub (.const 1)) 1) = -1 / 40 := by
  have h := growthMarket.price_yoyInflationCap_sub_floor FairCoin.law (fun _ ↦ laggedFixing) 0 1
    (fun _ _ ↦ Integrable.of_finite) (fun _ _ ↦ Integrable.of_finite)
  rw [zero_strike_cap_floor.1, zero_strike_cap_floor.2, zero_sub] at h
  simpa only [add_zero, neg_div] using h.symm

end MathFinLib.Examples.InflationCashflows
