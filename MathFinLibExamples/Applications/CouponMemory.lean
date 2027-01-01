/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib
public import MathFinLibExamples.Applications.FairCoin

/-!
# A missed coupon, an autocall, and a maturity guarantee

The note observes on dates 0, 1, and 2, with coupons of 2, coupon barrier 6, and call barrier
7. A path starting at 5 and recovering to 6 pays 4 rather than 2 at date 1 (the same spot would
pay 2 if the first coupon had already been paid). It then pays only par and the current coupon
at maturity, since the catch-up payment clears the arrears.

In the library's fair-coin stock market, the up path reaches 8 at date 1, so it pays par and two
coupons and exits. Its date-2 spot would still be eligible, but it receives nothing. The down
path never becomes eligible and reaches maturity, where it pays 1 under expiry and 7 under the
guarantee. With half the mass on each path and zero rates, the guarantee costs 3 more at issue.
The barriers and coupon amounts are illustrative inputs, not quoted terms.

## Main results

* `coupon_catches_up_once`: identical current spots need not give identical payments.
* `up_path_exits_after_catch_up`: the only nonzero payment is 5 at date 1 under either rule.
* `down_path_maturity_settlements`, `maturity_guarantee_price_spread`: the terminal settlement
  differs by 6 on the down path and the price differs by 3.

## References

* [S. E. Shreve, *Stochastic Calculus for Finance I*][ShreveSCFI], §1.1, for the binomial model.

## Tags

coupon memory, autocallable, maturity settlement, two-state market, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.Examples.CouponMemory

open MeasureTheory MathFinLib.Contracts
open scoped NNReal Classical

/-- Per-unit example terms: three coupons of 2, with early redemption possible at dates 0 and 1. -/
noncomputable def terms : Contracts.CouponMemory Unit where
  underlying := ()
  date := fun j ↦ (j : ℝ≥0)
  earlyCount := 2
  couponBarrier := 6
  callBarrier := 7
  coupon := fun _ ↦ 2

/-- A first miss followed by eligible fixings exactly at the coupon barrier. -/
noncomputable def recovering : Scenario Unit := fun _ t ↦ if t = 0 then 5 else 6

private theorem survives_one (s : Scenario Unit) (h₀ : s () 0 < 7) :
    ∀ j < 1, s terms.underlying (terms.date j) < terms.callBarrier := by
  intro j hj
  obtain rfl : j = 0 := by omega
  simpa [terms] using h₀

private theorem survives_two (s : Scenario Unit) (h₀ : s () 0 < 7) (h₁ : s () 1 < 7) :
    ∀ j < terms.earlyCount, s terms.underlying (terms.date j) < terms.callBarrier := by
  intro j hj
  change j < 2 at hj
  interval_cases j
  · simpa [terms] using h₀
  · simpa [terms] using h₁

private theorem no_call_one (s : Scenario Unit) (h : s () 1 < 7) :
    ¬ s.FirstAbove terms.underlying terms.date terms.callBarrier 1 := by
  intro h'
  exact (not_lt_of_ge h'.1) (by simpa [terms] using h)

/-- The first coupon is missed; the next observed spot, 6, releases both coupons on the
recovering path, but only one on a path that has always been eligible. The final payoff of 3
shows that the previously missed coupon is not counted again. -/
theorem coupon_catches_up_once :
    (terms.earlyPayoff 0).eval recovering = 0 ∧ (terms.earlyPayoff 1).eval recovering = 4 ∧
      (terms.earlyPayoff 1).eval (fun _ _ ↦ 6) = 2 ∧
      terms.expiringMaturityPayoff.eval recovering = 3 := by
  have h₀ : recovering () 0 < 7 := by norm_num [recovering]
  have h₁ : recovering () 1 < 7 := by norm_num [recovering]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [terms.eval_earlyPayoff]
    norm_num [Scenario.FirstAbove, terms, recovering]
  · have h₆ : terms.couponBarrier ≤ recovering terms.underlying (terms.date 1) := by
      norm_num [terms, recovering]
    rw [terms.eval_earlyPayoff, ite_eq_right (no_call_one recovering h₁),
      ite_eq_left ⟨survives_one recovering h₀, h₆⟩]
    norm_num [terms, recovering, Contracts.CouponMemory.eval_duePayoff,
      Contracts.CouponMemory.eval_arrearsPayoff_succ]
  · rw [terms.eval_earlyPayoff, ite_eq_right (no_call_one (fun _ _ ↦ 6) (by norm_num)),
      ite_eq_left ⟨survives_one (fun _ _ ↦ 6) (by norm_num), le_rfl⟩]
    norm_num [terms, Contracts.CouponMemory.eval_duePayoff,
      Contracts.CouponMemory.eval_arrearsPayoff_succ]
  · rw [terms.eval_expiringMaturityPayoff, ite_eq_left (survives_two recovering h₀ h₁)]
    norm_num [terms, recovering, Contracts.CouponMemory.eval_duePayoff,
      Contracts.CouponMemory.eval_arrearsPayoff_succ]

private theorem fair_fixing_one (b : Bool) : FairCoin.market.asset () 1 b = FairCoin.stockValue b :=
  FairCoin.asset_of_one_le le_rfl b

private theorem fair_fixing_two (b : Bool) : FairCoin.market.asset () 2 b = FairCoin.stockValue b :=
  FairCoin.asset_of_one_le (by norm_num) b

private theorem up_calls :
    (scenarioAt FairCoin.market.asset true).FirstAbove terms.underlying terms.date terms.callBarrier 1 := by
  refine ⟨?_, survives_one _ ?_⟩
  · norm_num [terms, scenarioAt, fair_fixing_one, FairCoin.stockValue]
  · norm_num [scenarioAt, FairCoin.asset_zero]

private theorem no_up_survival :
    ¬ ∀ j < terms.earlyCount, FairCoin.market.asset terms.underlying (terms.date j) true < terms.callBarrier :=
  fun h ↦ (not_lt_of_ge up_calls.1) (h 1 (by decide))

private theorem down_survives :
    ∀ j < terms.earlyCount, FairCoin.market.asset terms.underlying (terms.date j) false < terms.callBarrier := by
  apply survives_two (scenarioAt FairCoin.market.asset false)
  · norm_num [scenarioAt, FairCoin.asset_zero]
  · norm_num [scenarioAt, fair_fixing_one, FairCoin.stockValue]

/-- The up state pays 5 at redemption: par plus the coupon due on that date and the one missed
at issue. The final fixing would qualify, but neither note has positive cashflow after calling. -/
theorem up_path_exits_after_catch_up :
    let s := scenarioAt FairCoin.market.asset true
    terms.expiringNote.cashflows s = [(0, 0), (1, 5), (2, 0)] ∧
      terms.guaranteedNote.cashflows s = [(0, 0), (1, 5), (2, 0)] ∧
      ∀ D : ℝ≥0 → ℝ, HasCashflows.remainingPV D s terms.expiringNote 1 = 0 ∧
        HasCashflows.remainingPV D s terms.guaranteedNote 1 = 0 := by
  dsimp only
  have h₀ : (terms.earlyPayoff 0).eval (scenarioAt FairCoin.market.asset true) = 0 := by
    rw [terms.eval_earlyPayoff]
    norm_num [Scenario.FirstAbove, terms, scenarioAt, FairCoin.asset_zero]
  have h₁ : (terms.earlyPayoff 1).eval (scenarioAt FairCoin.market.asset true) = 5 := by
    rw [terms.eval_earlyPayoff, ite_eq_left up_calls]
    norm_num [terms, scenarioAt, FairCoin.asset_zero, Contracts.CouponMemory.eval_duePayoff,
      Contracts.CouponMemory.eval_arrearsPayoff_succ]
  have hmE : terms.expiringMaturityPayoff.eval (scenarioAt FairCoin.market.asset true) = 0 :=
    (terms.eval_expiringMaturityPayoff _).trans (ite_eq_right no_up_survival)
  have hmG : terms.guaranteedMaturityPayoff.eval (scenarioAt FairCoin.market.asset true) = 0 :=
    (terms.eval_guaranteedMaturityPayoff _).trans (ite_eq_right no_up_survival)
  refine ⟨?_, ?_, ?_⟩
  · simp only [terms.cashflows_expiringNote, show terms.earlyCount = 2 from rfl, List.range_succ,
      List.range_zero, List.map_cons, List.map_nil, List.nil_append, List.cons_append,
      h₀, h₁, hmE]
    norm_num [terms]
  · simp only [terms.cashflows_guaranteedNote, show terms.earlyCount = 2 from rfl, List.range_succ,
      List.range_zero, List.map_cons, List.map_nil, List.nil_append, List.cons_append,
      h₀, h₁, hmG]
    norm_num [terms]
  · intro D
    have ht : Monotone terms.date := fun a b hab ↦ by
      change (a : ℝ≥0) ≤ (b : ℝ≥0)
      exact_mod_cast hab
    have hdate : terms.date 1 = 1 := by norm_num [terms]
    simpa only [hdate] using terms.remainingPV_eq_zero_of_firstAbove D ht up_calls (by decide)

/-- The down state misses every coupon; only the guarantee adds all three to par at maturity. -/
theorem down_path_maturity_settlements :
    terms.expiringMaturityPayoff.eval (scenarioAt FairCoin.market.asset false) = 1 ∧
      terms.guaranteedMaturityPayoff.eval (scenarioAt FairCoin.market.asset false) = 7 := by
  have hs : ∀ j < terms.earlyCount,
      scenarioAt FairCoin.market.asset false terms.underlying (terms.date j) < terms.callBarrier :=
    by simpa only [scenarioAt] using down_survives
  constructor
  · rw [terms.eval_expiringMaturityPayoff, ite_eq_left hs]
    norm_num [terms, scenarioAt, fair_fixing_two, FairCoin.stockValue]
  · rw [terms.eval_guaranteedMaturityPayoff, ite_eq_left hs]
    norm_num [terms, scenarioAt, FairCoin.asset_zero, fair_fixing_one, FairCoin.stockValue,
      Contracts.CouponMemory.eval_duePayoff, Contracts.CouponMemory.eval_arrearsPayoff_succ]

/-- The fair law prices the stock market through the last payment date, so the extra issue
price is the half-weighted maturity arrears, 3. -/
theorem maturity_guarantee_price_spread :
    FairCoin.market.IsPricingMeasure 2 FairCoin.law ∧
      FairCoin.market.price FairCoin.law terms.guaranteedNote -
        FairCoin.market.price FairCoin.law terms.expiringNote = 3 := by
  refine ⟨FairCoin.isPricingMeasure_law, ?_⟩
  have hspread := Market.price_guaranteedCouponMemory_sub_expiring (M := FairCoin.market)
    (Q := FairCoin.law) terms Integrable.of_finite Integrable.of_finite
  rw [FairCoin.integral_eq] at hspread
  have hdue : (terms.arrearsPayoff (terms.earlyCount + 1)).eval
      (scenarioAt FairCoin.market.asset false) = 6 := by
    norm_num [terms, scenarioAt, FairCoin.asset_zero, fair_fixing_one, fair_fixing_two,
      FairCoin.stockValue, Contracts.CouponMemory.eval_duePayoff,
      Contracts.CouponMemory.eval_arrearsPayoff_succ]
  rw [FairCoin.deflator_eq, FairCoin.deflator_eq, ite_eq_right no_up_survival,
    ite_eq_left down_survives, hdue]
    at hspread
  norm_num at hspread
  exact hspread

end MathFinLib.Examples.CouponMemory
