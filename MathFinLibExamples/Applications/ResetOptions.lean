/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib
public import MathFinLibExamples.Applications.FairCoin

/-!
# Equal reset marginals, different cliquet prices

Two annual returns are each `+1/4` or `-1/4` with equal probability. In one market the signs
agree, in the other they are opposite. The local floor `-1/8` truncates losses; the local cap
`1/4` preserves the positive return. Both markets therefore give each clamped coupon a mean
of `1/16`. With the terminal deflator `1/3`, the unfloored price is `1/24` in both. A global
floor of zero costs another `1/24` in the same-sign market, but costs nothing in the other.
Settling each clamped coupon at its fixing, with the earlier deflator `1/2`, adds `1/96`
to either unfloored terminal price.

The levels whose returns drive the cliquet are not claimed to be traded. For an exact
canonical pricing example, the traded assets are two signed claims on the annual returns:
each starts at zero, has its deflated value revealed at date one, and has the return as its
quote at the corresponding fixing. The common law is a pricing measure for these claims
in both markets. No martingale-law assertion is made for the levels or for returns
viewed as spot price processes.

## Main results

* `pricingLaw`: the common fair-coin law prices the traded signed claims through maturity.
* `fixing_matches_simple_return`: the observed quotes match the level-to-level economic returns.
* `matched_return_marginals`, `marginals_do_not_determine_cliquet_price`: exactly equal
  one-period return laws and strictly different cliquet prices.
* `global_floor_put_prices`: the price difference comes from the aggregate put.
* `coupon_settlement_comparison`: the separate settlement premium is positive and exact.

## References

* [J. Hull, *Options, Futures, and Other Derivatives*][Hull], exotic options.

## Tags

cliquet, dependence, matched marginals, coupon settlement, MSC 91G20, JEL G13
-/

@[expose] public section

open MeasureTheory ProbabilityTheory MathFinLib.Contracts
open scoped NNReal BigOperators

namespace MathFinLib.Examples.ResetOptions

/-- The two return outcomes before applying any dependence choice. -/
noncomputable def quarter (up : Bool) : ℝ := if up then 1 / 4 else -(1 / 4)

/-- The first return uses the coin as is. The second either uses it as is or flips its sign. -/
noncomputable def realizedReturn (opposite second outcome : Bool) : ℝ :=
  quarter (if opposite && second then !outcome else outcome)

/-- The two annual fixing dates. -/
def fixDate (second : Bool) : ℝ≥0 := if second then 2 else 1

/-- The two-period schedule uses the first claim at its first reset. -/
def resetIndex (j : ℕ) : Bool := if j = 0 then false else true

/-- The first and second annual returns are observed on dates one and two. -/
def resets : ReturnResets Bool :=
  ⟨resetIndex, fun j ↦ fixDate (resetIndex j)⟩

/-- The first annual period starts at zero and the second at one. -/
def startDate (j : ℕ) : ℝ≥0 := if j = 0 then 0 else 1

/-- An index starting at one and growing by the two realized return factors. -/
noncomputable def level (opposite : Bool) (t : ℝ≥0) (ω : Bool) : ℝ :=
  if t < 1 then 1 else if t < 2 then 1 + realizedReturn opposite false ω else
    (1 + realizedReturn opposite false ω) * (1 + realizedReturn opposite true ω)

/-- The signed claim's pointwise payment in units of its fixing-date account. -/
noncomputable def discountedReturn (opposite second ω : Bool) : ℝ :=
  realizedReturn opposite second ω / (1 + (fixDate second : ℝ))

/-- A single signed claim in discounted units, revealing the coin at date one. -/
noncomputable def channel (opposite second : Bool) : Market Unit Bool :=
  Market.revealed FairCoin.law (D := discountedReturn opposite second) (θ := fun _ ↦ 1)
    Measurable.of_discrete measurable_const 0 0

/-- Trade the two signed claims with the common numéraire `1 + t`. Their discounted quotes
are zero before date one and the respective discounted returns after revelation. -/
noncomputable def market (opposite : Bool) : Market Bool Bool where
  P := FairCoin.law
  𝓕 := (channel opposite false).𝓕
  asset i t ω := (1 + (t : ℝ)) * (channel opposite i).asset () t ω
  numeraire t _ := 1 + (t : ℝ)
  numeraire_pos t _ := add_pos_of_pos_of_nonneg one_pos t.coe_nonneg
  asset_adapted i t := (((channel opposite i).asset_adapted () t).measurable.const_mul
    (1 + (t : ℝ))).stronglyMeasurable
  numeraire_adapted _ := stronglyMeasurable_const

private theorem channel_pricingLaw (opposite second : Bool) :
    (channel opposite second).IsPricingMeasure 2 FairCoin.law := by
  unfold channel
  refine Market.isPricingMeasure_revealed .rfl .rfl Integrable.of_finite (fun t ↦ ?_) 2
  by_cases ht : (t : ℝ) < 1
  · rw [show {ω : Bool | (t : ℝ) < (1 : ℝ)} = Set.univ from by simp [ht], setIntegral_univ,
      FairCoin.integral_eq, probReal_univ]
    cases opposite <;> cases second <;> norm_num [discountedReturn, fixDate, realizedReturn, quarter]
  · simp [ht]

private theorem deflated_asset (opposite i : Bool) (t : ℝ≥0) :
    (market opposite).deflated i t = (channel opposite i).deflated () t := by
  funext ω
  change (1 + (t : ℝ)) * (channel opposite i).asset () t ω / (1 + (t : ℝ)) =
    (channel opposite i).asset () t ω / (channel opposite i).numeraire t ω
  rw [show (channel opposite i).numeraire t ω = 1 by simp [channel, Market.revealed], div_one]
  exact mul_div_cancel_left₀ _ (add_pos_of_pos_of_nonneg one_pos t.coe_nonneg).ne'

/-- The common law prices both traded claims in either market through date two. -/
theorem pricingLaw (opposite : Bool) : (market opposite).IsPricingMeasure 2 FairCoin.law := by
  refine ⟨inferInstance, .rfl, .rfl, fun i ↦ ?_⟩
  have hF : (market opposite).𝓕 = (channel opposite i).𝓕 := rfl
  simpa only [deflated_asset, hF] using (channel_pricingLaw opposite i).martingale ()

private theorem deflator_eq (opposite : Bool) (t : ℝ≥0) (ω : Bool) :
    (market opposite).deflator t ω = 1 / (1 + (t : ℝ)) := by
  change (1 + ((0 : ℝ≥0) : ℝ)) / (1 + (t : ℝ)) = _
  simp

private theorem asset_at_fixing (opposite second : Bool) :
    (market opposite).asset second (fixDate second) = realizedReturn opposite second := by
  funext ω
  have h : (1 : ℝ) ≤ (fixDate second : ℝ) := by cases second <;> norm_num [fixDate]
  change (1 + (fixDate second : ℝ)) * (channel opposite second).asset () (fixDate second) ω = _
  unfold channel
  rw [Market.asset_revealed_of_le (θ := fun _ ↦ (1 : ℝ)) h, zero_mul, Real.exp_zero, one_mul]
  rw [discountedReturn]
  have hn : (1 + (fixDate second : ℝ)) ≠ 0 := by positivity
  field_simp [hn]

/-- The traded quotes at the two annual fixing dates equal the simple returns of the level
series, with strictly positive start levels. -/
theorem fixing_matches_simple_return (opposite : Bool) (j : ℕ) (hj : j < 2) (ω : Bool) :
    0 < level opposite (startDate j) ω ∧ (market opposite).asset (resets.index j) (resets.fixing j) ω =
      level opposite (resets.fixing j) ω / level opposite (startDate j) ω - 1 := by
  change 0 < level opposite (startDate j) ω ∧
    (market opposite).asset (resetIndex j) (fixDate (resetIndex j)) ω = _
  rw [asset_at_fixing]
  interval_cases j <;> cases opposite <;> cases ω <;>
    norm_num [level, startDate, resets, resetIndex, fixDate, realizedReturn, quarter]

private theorem return_law (second : Bool) :
    Measure.map (realizedReturn false second) FairCoin.law =
      Measure.map (realizedReturn true second) FairCoin.law := by
  cases second with
  | false => rfl
  | true =>
    rw [FairCoin.law, map_bernoulliMeasure, map_bernoulliMeasure]
    let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    change bernoulliMeasure (quarter true) (quarter false) half =
      bernoulliMeasure (quarter false) (quarter true) half
    have hhalf : unitInterval.symm half = half := by
      apply Subtype.ext
      norm_num [half, unitInterval.coe_symm_eq]
    rw [bernoulliMeasure_def, bernoulliMeasure_def, hhalf, add_comm]

/-- The entire marginal law at each fixing is identical in the two markets, not just the mean. -/
theorem matched_return_marginals (j : ℕ) :
    Measure.map ((market false).asset (resets.index j) (resets.fixing j)) FairCoin.law =
      Measure.map ((market true).asset (resets.index j) (resets.fixing j)) FairCoin.law := by
  change Measure.map ((market false).asset (resetIndex j) (fixDate (resetIndex j))) FairCoin.law =
    Measure.map ((market true).asset (resetIndex j) (fixDate (resetIndex j))) FairCoin.law
  simpa only [asset_at_fixing] using return_law (resetIndex j)

/-- The identical local clamps and global floor produce prices `1/12` and `1/24` under
same-sign and opposite-sign dependence, respectively. -/
theorem cliquet_price (opposite : Bool) :
    (market opposite).price FairCoin.law (cliquet resets (-1 / 8) (1 / 4) 0 2 2) =
      if opposite then 1 / 24 else 1 / 12 := by
  rw [(market opposite).price_cliquet_of_simple_returns FairCoin.law resets 0 2 startDate
    (level opposite) (ae_of_all _ fun ω j hj ↦ fixing_matches_simple_return opposite j hj ω),
    FairCoin.integral_eq]
  cases opposite <;> norm_num [deflator_eq, Finset.sum_range_succ, level, startDate, resets,
    resetIndex, fixDate, realizedReturn, quarter, min_def, max_def]

/-- The unfloored contract costs `1/24` independently of which of the two dependence laws is used. -/
theorem unfloored_price (opposite : Bool) :
    (market opposite).price FairCoin.law (cliquetUnfloored resets (-1 / 8) (1 / 4) 2 2) = 1 / 24 := by
  rw [Market.price_cliquetUnfloored, FairCoin.integral_eq]
  simp only [ReturnResets.eval_aggregate, ReturnResets.eval_coupon, scenarioAt, resets, asset_at_fixing]
  cases opposite <;> norm_num [deflator_eq, Finset.sum_range_succ, resetIndex, realizedReturn,
    quarter, min_def, max_def]

/-- Matching the full marginal law for each fixing does not identify the cliquet price. -/
theorem marginals_do_not_determine_cliquet_price :
    (∀ j < 2, Measure.map ((market false).asset (resets.index j) (resets.fixing j)) FairCoin.law =
      Measure.map ((market true).asset (resets.index j) (resets.fixing j)) FairCoin.law) ∧
    (market true).price FairCoin.law (cliquet resets (-1 / 8) (1 / 4) 0 2 2) <
      (market false).price FairCoin.law (cliquet resets (-1 / 8) (1 / 4) 0 2 2) := by
  refine ⟨fun j _ ↦ matched_return_marginals j, ?_⟩
  rw [cliquet_price true, cliquet_price false]
  norm_num

/-- Only the aggregate put can account for the price gap: it costs `1/24` when the returns
have the same sign and zero when the signs are opposite. -/
theorem global_floor_put_prices (opposite : Bool) :
    (market opposite).price FairCoin.law (Contract.pay 2 ((resets.aggregate (-1 / 8) (1 / 4) 2).put 0)) =
      if opposite then 0 else 1 / 24 := by
  have h := (market opposite).price_cliquet_eq_unfloored_add_put FairCoin.law resets
    (T := 2) (by norm_num : (-1 / 8 : ℝ) ≤ 1 / 4) 0 2 Integrable.of_finite
  rw [cliquet_price, unfloored_price] at h
  cases opposite <;> norm_num at h ⊢ <;> linarith only [h]

/-- Changing only settlement dates increases the price by `1/96`: only the first coupon
moves, from terminal deflator `1/3` to deflator `1/2`. This is not a global-floor premium. -/
theorem coupon_settlement_comparison (opposite : Bool) :
    (market opposite).price FairCoin.law (resetCouponStrip resets resets.fixing (-1 / 8) (1 / 4) 2) -
      (market opposite).price FairCoin.law (cliquetUnfloored resets (-1 / 8) (1 / 4) 2 2) = 1 / 96 := by
  rw [(market opposite).price_resetCouponStrip_sub_unfloored FairCoin.law resets resets.fixing
    (by norm_num) 2 (fun _ _ ↦ Integrable.of_finite) Integrable.of_finite]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, FairCoin.integral_eq,
    ReturnResets.eval_coupon, scenarioAt, resets, asset_at_fixing]
  cases opposite <;> norm_num [deflator_eq, resetIndex, fixDate, realizedReturn, quarter,
    min_def, max_def]

end MathFinLib.Examples.ResetOptions
