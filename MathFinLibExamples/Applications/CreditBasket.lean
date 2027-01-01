/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib
public import MathFinLibExamples.Applications.FairCoin

/-!
# Equal name marginals, different second-default prices

At date two each credit-sensitive asset reveals either `5/4` (default signal) or `1/4`
(survival signal), and stays there. Before revelation it trades at `3/4`; the numéraire is
one. Under the same two-state pricing law, each name has default probability one half from
revelation onward in both markets. In the common-default market both names reveal default
in the same state. In the exclusive-default market one name defaults in each state, so that
the second default never occurs. Neither construction assumes independent name defaults.

The swap pays `10` on the second default and charges `2` per surviving year on dates `1, 2, 3`.
It is worth `1` in the common-default market but `−6` in the exclusive-default market. A unit
maturity digital on the same cutoff is worth `1/2` and `0`, respectively. The first coupon
is paid even in the common default state, which receives exactly one protection payment.

## Main definitions

* `market`: the two credit-sensitive traded assets under the common or exclusive coupling.
* `terms`: the second-to-default term sheet.

## Main results

* `priceLaw`, `name_default_probability`: a pricing measure and identical marginal default laws.
* `simultaneous_default_cashflows`, `swap_price`, `digital_price`: the worked comparison.

## References

* [D. Lando, *Credit Risk Modeling*][Lando2004], ch. 5.

## Tags

credit basket, default dependence, second default, finite market, MSC 91G40, JEL G33
-/

@[expose] public section

open MeasureTheory ProbabilityTheory MathFinLib.Contracts
open scoped NNReal BigOperators

namespace MathFinLib.Examples.CreditBasket

/-- In the exclusive coupling the second name defaults in the opposite coin state. -/
def early (common : Bool) (i : Fin 2) (ω : Bool) : Bool :=
  if i = 0 ∨ common = true then ω else !ω

/-- The credit-sensitive traded asset crosses the reference threshold precisely on default. -/
noncomputable def quote (common : Bool) (i : Fin 2) (ω : Bool) : ℝ :=
  if early common i ω then 5 / 4 else 1 / 4

/-- An individual credit-sensitive asset whose state is revealed at date two. -/
noncomputable def nameMarket (common : Bool) (i : Fin 2) : Market Unit Bool :=
  Market.revealed FairCoin.law (D := quote common i) (θ := fun _ ↦ 2)
    Measurable.of_discrete measurable_const (3 / 4) 0

/-- Two revealed traded assets with the same revelation date and unit numéraire. -/
noncomputable def market (common : Bool) : Market (Fin 2) Bool where
  P := FairCoin.law
  𝓕 := (nameMarket common 0).𝓕
  asset i := (nameMarket common i).asset ()
  numeraire := (nameMarket common 0).numeraire
  numeraire_pos := (nameMarket common 0).numeraire_pos
  asset_adapted i := (nameMarket common i).asset_adapted ()
  numeraire_adapted := (nameMarket common 0).numeraire_adapted

private theorem mean_quote (common : Bool) (i : Fin 2) :
    (∫ ω, quote common i ω ∂FairCoin.law) = 3 / 4 := by
  cases common <;> fin_cases i <;> norm_num [FairCoin.integral_eq, quote, early]

/-- Each deflated traded asset is a martingale under the fair coin, and both states carry mass. -/
theorem priceLaw (common : Bool) (T : ℝ≥0) : (market common).IsPricingMeasure T FairCoin.law := by
  refine ⟨inferInstance, .rfl, .rfl, fun i ↦ ?_⟩
  have h : (nameMarket common i).IsPricingMeasure T FairCoin.law := by
    refine Market.isPricingMeasure_revealed .rfl .rfl Integrable.of_finite (fun t ↦ ?_) T
    by_cases ht : (t : ℝ) < 2
    · rw [show {ω : Bool | (t : ℝ) < (2 : ℝ)} = Set.univ from by simp [ht],
        setIntegral_univ, mean_quote, probReal_univ, mul_one]
    · simp [ht]
  exact h.martingale ()

private theorem deflator_eq (common : Bool) (u : ℝ≥0) (ω : Bool) :
    (market common).deflator u ω = 1 := by
  simp [Market.deflator, market, nameMarket, Market.revealed]

private theorem threshold (common : Bool) (i : Fin 2) (u : ℝ≥0) (ω : Bool) :
    1 ≤ (market common).asset i u ω ↔ (2 : ℝ) ≤ (u : ℝ) ∧ early common i ω = true := by
  change 1 ≤ (nameMarket common i).asset () u ω ↔ _
  by_cases hu : (2 : ℝ) ≤ (u : ℝ)
  · by_cases h : early common i ω = true <;>
      norm_num [nameMarket, Market.revealed, quote, hu, h]
  · norm_num [nameMarket, Market.revealed, hu]

/-- The observed name statuses on the contract horizon agree with the library's default
indicator for times `2` in the early state and `4` (after maturity) otherwise. -/
theorem defaultIndicator_matches (common : Bool) (i : Fin 2) (ω : Bool) {u : ℝ≥0}
    (hu : u ≤ 3) :
    defaultIndicator (fun v ↦ if early common i v then (2 : ℝ) else 4) () u ω =
      (if 1 ≤ (market common).asset i u ω then 1 else 0) := by
  have h3 : (u : ℝ) ≤ 3 := by exact_mod_cast hu
  have h4 : ¬ (4 : ℝ) ≤ (u : ℝ) := by linarith
  by_cases h : early common i ω = true <;>
    simp [defaultIndicator, Set.indicator_apply, threshold, h, h4]

/-- The default probability at every date for either individual name is independent of
which coupling is used. -/
theorem name_default_probability (common : Bool) (i : Fin 2) (u : ℝ≥0) :
    FairCoin.law.real {ω | 1 ≤ (market common).asset i u ω} =
      if (2 : ℝ) ≤ (u : ℝ) then 1 / 2 else 0 := by
  have hm : MeasurableSet {ω | 1 ≤ (market common).asset i u ω} :=
    measurableSet_le measurable_const ((market common).measurable_asset i u)
  rw [← integral_indicator_one hm, FairCoin.integral_eq]
  cases common <;> fin_cases i <;> by_cases hu : (2 : ℝ) ≤ (u : ℝ) <;>
    norm_num [Set.indicator_apply, threshold, early, hu]

/-- Three unit accrual periods and ten units of protection upon a second default. -/
noncomputable def terms : KthDefaultSwap (Fin 2) where
  names := Finset.univ
  rank := 2
  rank_pos := by decide
  rank_le_card := by simp
  date j := j
  date_mono := fun _ _ h ↦ Nat.cast_le.mpr h
  periods := 3
  spread := 2
  protection := 10

private theorem count_mono (common : Bool) (ω : Bool) :
    Monotone (Contracts.CreditBasket.defaultCount terms.names
      (scenarioAt (market common).asset ω)) := by
  refine Contracts.CreditBasket.defaultCount_mono _ _ (fun i _ u v huv h ↦ ?_)
  have he := (threshold common i u ω).mp h
  exact (threshold common i v ω).mpr ⟨he.1.trans (NNReal.coe_le_coe.mpr huv), he.2⟩

private theorem count_eq (common : Bool) (u : ℝ≥0) (ω : Bool) :
    Contracts.CreditBasket.defaultCount Finset.univ (scenarioAt (market common).asset ω) u =
      if (2 : ℝ) ≤ (u : ℝ) then (if common then (if ω then 2 else 0) else 1) else 0 := by
  change (∑ i : Fin 2, if 1 ≤ (market common).asset i u ω then (1 : ℕ) else 0) = _
  rw [Fin.sum_univ_two]
  cases common <;> cases ω <;> by_cases hu : (2 : ℝ) ≤ (u : ℝ) <;>
    norm_num [threshold, early, hu]

/-- Both names default together at the second date. The first premium remains due, and the
crossing pays protection once, not twice. -/
theorem simultaneous_default_cashflows :
    terms.buyer.cashflows (scenarioAt (market true).asset true) = [(1, -2), (2, 10), (3, 0)] := by
  rw [terms.cashflows_buyer _ (count_mono true true)]
  norm_num [terms, List.range_succ, count_eq]

/-- First-default terms with settlement at dates one and three. -/
noncomputable def offGridTerms : KthDefaultSwap (Fin 2) where
  __ := terms
  rank := 1
  rank_pos := by decide
  rank_le_card := by norm_num [terms]
  date j := ↑(2 * j - 1 : ℕ)
  date_mono := fun _ _ h ↦ Nat.cast_le.mpr (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 h) 1)
  periods := 2

/-- A jump over rank one at date two settles at the next grid date, three.
The date-one premium is still due. -/
theorem off_grid_jump_past_rank_cashflows :
    offGridTerms.buyer.cashflows (scenarioAt (market true).asset true) = [(1, -2), (3, 10)] := by
  have hm : Monotone (Contracts.CreditBasket.defaultCount offGridTerms.names
      (scenarioAt (market true).asset true)) := count_mono true true
  rw [offGridTerms.cashflows_buyer _ hm]
  norm_num [offGridTerms, terms, List.range_succ, count_eq]
  constructor
  · exact (tsub_eq_iff_eq_add_of_le (show (1 : ℝ≥0) ≤ 2 by norm_num)).2 (by norm_num)
  · exact (tsub_eq_iff_eq_add_of_le (show (1 : ℝ≥0) ≤ 4 by norm_num)).2 (by norm_num)

/-- Equal individual marginals do not determine the second-to-default swap price. -/
theorem swap_price (common : Bool) : (market common).price FairCoin.law terms.buyer =
    if common then 1 else -6 := by
  rw [(market common).price_kthDefaultSwap terms (fun _ _ ↦ Integrable.of_finite)
    (count_mono common)]
  have hU : FairCoin.law.real ({false, true} : Set Bool) = 1 := by
    rw [show ({false, true} : Set Bool) = Set.univ from by
      ext ω; cases ω <;> simp, probReal_univ]
  cases common <;>
    norm_num [terms, Finset.sum_range_succ, FairCoin.integral_eq, deflator_eq, count_eq, hU]

/-- The terminal digital removes the running coupons but still distinguishes the joint tails. -/
theorem digital_price (common : Bool) :
    (market common).price FairCoin.law (Contracts.CreditBasket.digital terms.names terms.rank 3) =
      if common then 1 / 2 else 0 := by
  rw [(market common).price_basketDefaultDigital,
    FairCoin.integral_eq]
  cases common <;> norm_num [terms, deflator_eq, count_eq]

end MathFinLib.Examples.CreditBasket
