/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib
public import MathFinLibExamples.Applications.FairCoin

/-!
# Settlement in the state where funding is expensive

At date one a fair coin reveals whether the stock is worth 8 or 2. The bank account starts at
one; between dates one and two it doubles in the high state and stays flat otherwise. The
stock earns the same return as the bank account over that second period. These are illustrative
rates chosen so that the settlement effect can be evaluated exactly.

* A call struck at 5 and fixed at one costs 3/2 if settled immediately and 3/4 if settled at two.
* Two coupons fixed at one on the range `(2, 8]`, paying respectively 2 at one and 4 at two,
  together cost 2. Only the high state qualifies and its second payment must be discounted.

## References

* [J. Hull, *Options, Futures, and Other Derivatives*][Hull], interest rates and option settlement.

## Tags

cash settlement, stochastic rates, range accrual, fixing, MSC 91G20
-/

@[expose] public section

namespace MathFinLib.Examples.SettlementLag

open MeasureTheory MathFinLib.Contracts
open scoped NNReal

/-- Rates over the second period depend on the state known at date one. -/
noncomputable def bank (t : ℝ≥0) (b : Bool) : ℝ :=
  if 2 ≤ t ∧ b = true then 2 else 1

/-- The bank account is positive in both funding states. -/
theorem bank_pos (t : ℝ≥0) (b : Bool) : 0 < bank t b := by
  unfold bank
  split_ifs <;> norm_num

/-- Before the stock's revelation date the bank account is still the constant one. -/
theorem bank_adapted : StronglyAdapted FairCoin.market.𝓕 bank := by
  intro t
  change StronglyMeasurable[Market.revealedSpace (fun _ : Bool ↦ 1) (t : ℝ)] (bank t)
  refine (Market.measurable_revealedSpace_of_const_on (c := 1) Measurable.of_discrete
    ?_).stronglyMeasurable
  intro b hb
  have hlt : t < (1 : ℝ≥0) := NNReal.coe_lt_coe.mp hb
  have ht : ¬ (2 : ℝ≥0) ≤ t := not_le.mpr (hlt.trans (by norm_num))
  simp [bank, ht]

/-- The stock's units of the bank account coincide with the fair-coin stock. -/
noncomputable def market : Market Unit Bool where
  P := FairCoin.market.P
  𝓕 := FairCoin.market.𝓕
  asset i t b := FairCoin.market.asset i t b * bank t b
  numeraire := bank
  numeraire_pos := bank_pos
  asset_adapted i t := (FairCoin.market.asset_adapted i t).mul (bank_adapted t)
  numeraire_adapted := bank_adapted

theorem isPricingMeasure : market.IsPricingMeasure 2 FairCoin.law := by
  have h := FairCoin.isPricingMeasure_law
  refine ⟨h.isProb, h.ac, h.ac', fun i ↦ ?_⟩
  have he : market.deflated i = FairCoin.market.deflated i := by
    funext t b
    change FairCoin.market.asset i t b * bank t b / bank t b =
      FairCoin.market.asset i t b / FairCoin.market.numeraire t b
    rw [mul_div_cancel_right₀ _ (bank_pos t b).ne', FairCoin.numeraire_eq, div_one]
  change Martingale (fun t ↦ market.deflated i (min t 2)) FairCoin.market.𝓕 FairCoin.law
  simpa only [he] using h.martingale i

private theorem asset_one (ω : Bool) : market.asset () 1 ω = FairCoin.stockValue ω := by
  change FairCoin.market.asset () 1 ω * bank 1 ω = _
  rw [FairCoin.asset_of_one_le le_rfl]
  norm_num [bank]

private theorem deflator_eq (t : ℝ≥0) (ω : Bool) : market.deflator t ω = 1 / bank t ω := by
  change bank 0 ω / bank t ω = _
  norm_num [bank]

private theorem bond_discount_at_one (T : ℝ≥0) (b : Bool) :
    market.deflator 1 b * market.priceAt FairCoin.law 1 (zeroCouponBond T) b =
      market.deflator T b := by
  have hm : StronglyMeasurable[market.𝓕 1] (market.deflator T) := by
    change StronglyMeasurable[Market.revealedSpace (fun _ : Bool ↦ 1) ((1 : ℝ≥0) : ℝ)] _
    exact (Market.measurable_revealedSpace_of_const_on (c := 0) Measurable.of_discrete
      (fun _ h ↦ (lt_irrefl (1 : ℝ) h).elim)).stronglyMeasurable
  rw [Market.deflator_mul_priceAt]
  simpa only [zeroCouponBond, Contract.pathPV_pay, Payoff.eval, mul_one] using
    congrFun (condExp_of_stronglyMeasurable (market.𝓕.le 1) hm Integrable.of_finite) b

/-- Discounting on the exercise event halves the premium. An unconditional discount factor
would instead average both funding states, even though the call never pays in one of them. -/
theorem call_settlement_quotes :
    market.price FairCoin.law (delayedCashCall 5 1 1) = 3 / 2 ∧
    market.price FairCoin.law (delayedCashCall 5 1 2) = 3 / 4 := by
  constructor <;>
    rw [Market.price_delayedCashCall _ Integrable.of_finite Integrable.of_finite,
      FairCoin.integral_eq, bond_discount_at_one, bond_discount_at_one] <;>
    norm_num [asset_one, deflator_eq, bank, FairCoin.stockValue]

/-- The fixing on the lower endpoint earns nothing; the fixing on the upper endpoint earns
both coupons. The second coupon is larger but discounted over the additional period. -/
theorem range_settlement_quote : market.price FairCoin.law
    (rangeAccrual () (fun _ ↦ 1) (fun i ↦ if i = 0 then 1 else 2) 2 8
      (fun i ↦ if i = 0 then 2 else 4) 2) = 2 := by
  rw [Market.price_rangeAccrual _ _ _ _ _ _ _ (fun _ _ ↦ Integrable.of_finite)]
  simp_rw [bond_discount_at_one]
  norm_num [Finset.sum_range_succ, FairCoin.integral_eq, asset_one, deflator_eq, bank, FairCoin.stockValue]

end MathFinLib.Examples.SettlementLag
