/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Contracts.Instruments.Credit

/-!
# Kth-to-default swaps and basket default digitals

A name is counted once when its contemporaneous credit observation is at least `1`.
The basket is a finite set, so different names defaulting at the same time each contribute
one to the count. The swap pays one fixed protection amount on crossing the count cutoff,
settled at the end of that grid period, not at the underlying credit event time. Coupons
are due only while strictly below the cutoff at their due dates; there is no accrued premium
on the trigger period. A basket already at the cutoff at the start activates no new
protection. A separate digital settles once at maturity if the count has reached the cutoff,
including when it was already reached at issue.

## Main definitions

* `CreditBasket.defaultCount`, `CreditBasket.hit`, `CreditBasket.digital`.
* `KthDefaultSwap.buyer`: the net grid cashflows of the protection buyer.

## Main results

* `KthDefaultSwap.cashflows_buyer`: exact dated amounts on absorbing credit paths.
* `KthDefaultSwap.pathPV_buyer_eq_cdsBuyer`: the grid swap interpreter on the basket hit signal.

## References

* [D. Lando, *Credit Risk Modeling*][Lando2004], ch. 5.

## Tags

basket credit, kth-to-default, premium leg, digital credit protection, MSC 91G40, JEL G33
-/

@[expose] public section

open scoped NNReal BigOperators

namespace MathFinLib.Contracts

variable {ι : Type*}

namespace CreditBasket

/-- The number of distinct names whose contemporaneous credit observation has reached `1`. -/
noncomputable def defaultCount (names : Finset ι) (s : Scenario ι) (u : ℝ≥0) : ℕ :=
  ∑ i ∈ names, if 1 ≤ s i u then 1 else 0

/-- An individual name contributes one upon default, including at the threshold. -/
def nameDefaulted (i : ι) (u : ℝ≥0) : Payoff ι :=
  .sub (.const 1) (.indicatorLt (.obs i u) (.const 1))

/-- Observe each name once and add its status. The execution order does not affect the count. -/
noncomputable def countPayoff (names : Finset ι) (u : ℝ≥0) : Payoff ι :=
  names.toList.foldr (fun i p ↦ .add (nameDefaulted i u) p) (.const 0)

/-- The basket observation is exactly the count, not the sum of raw credit observations. -/
theorem eval_countPayoff (names : Finset ι) (s : Scenario ι) (u : ℝ≥0) :
    (countPayoff names u).eval s = (defaultCount names s u : ℝ) := by
  have hsum (l : List ι) :
      (l.foldr (fun i p ↦ Payoff.add (nameDefaulted i u) p) (.const 0)).eval s =
        (l.map (fun i ↦ if 1 ≤ s i u then (1 : ℝ) else 0)).sum := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      simp only [List.foldr_cons, List.map_cons, List.sum_cons, Payoff.eval, ih]
      by_cases h : 1 ≤ s i u
      · simp [nameDefaulted, Payoff.eval, h, not_lt.mpr h]
      · simp [nameDefaulted, Payoff.eval, h, lt_of_not_ge h]
  rw [countPayoff, hsum, Finset.sum_map_toList, defaultCount, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> simp

/-- On absorbing credit paths the default count cannot decrease. -/
theorem defaultCount_mono (names : Finset ι) (s : Scenario ι)
    (hs : ∀ i ∈ names, ∀ ⦃u v⦄, u ≤ v → 1 ≤ s i u → 1 ≤ s i v) :
    Monotone (defaultCount names s) := by
  intro u v huv
  unfold defaultCount
  refine Finset.sum_le_sum fun i hi ↦ ?_
  by_cases h : 1 ≤ s i u
  · simp [h, hs i hi huv h]
  · simp [h]

/-- The absorbing cutoff signal on the intended paths. It tests **at least** `k`, so a jump
past `k` is treated in exactly the same way as a jump to `k`. -/
noncomputable def hit (names : Finset ι) (k : ℕ) (u : ℝ≥0) : Payoff ι :=
  .sub (.const 1) (.indicatorLt (countPayoff names u) (.const k))

@[simp] theorem eval_hit (names : Finset ι) (k : ℕ) (u : ℝ≥0) (s : Scenario ι) :
    (hit names k u).eval s = if k ≤ defaultCount names s u then 1 else 0 := by
  simp only [hit, Payoff.eval, eval_countPayoff, Nat.cast_lt]
  by_cases h : k ≤ defaultCount names s u
  · simp [h, not_lt.mpr h]
  · simp [h, lt_of_not_ge h]

/-- A unit cash payment at `T` on reaching the default count by `T`. -/
noncomputable def digital (names : Finset ι) (k : ℕ) (T : ℝ≥0) : Contract ι :=
  .pay T (hit names k T)

end CreditBasket

/-- A running-spread swap providing one fixed protection payment on the selected default rank. -/
structure KthDefaultSwap (ι : Type*) where
  /-- The reference names, without repetitions. -/
  names : Finset ι
  /-- The default rank at which protection is triggered. -/
  rank : ℕ
  rank_pos : 0 < rank
  rank_le_card : rank ≤ names.card
  /-- `date 0` is the opening observation; `date periods` is maturity. -/
  date : ℕ → ℝ≥0
  date_mono : Monotone date
  /-- The number of accrual periods, excluding the opening observation. -/
  periods : ℕ
  /-- The annualized premium, multiplied by the accrual fraction on each grid period. -/
  spread : ℝ
  /-- The fixed cash amount paid once upon triggering protection. -/
  protection : ℝ

namespace KthDefaultSwap

open CreditBasket

/-- The buyer receives the jump in the cutoff indicator and pays a coupon only on survival. -/
noncomputable def netAmount (c : KthDefaultSwap ι) (j : ℕ) : Payoff ι :=
  let next := hit c.names c.rank (c.date (j + 1))
  let prev := hit c.names c.rank (c.date j)
  .sub (creditProtectionAmount c.protection prev next)
    (creditPremiumAmount (c.spread * ((c.date (j + 1) : ℝ) - c.date j)) next)

/-- The net payment in each period settles on the right endpoint of that period. -/
noncomputable def buyer (c : KthDefaultSwap ι) : Contract ι :=
  payFlows (fun j ↦ c.date (j + 1)) c.netAmount c.periods

/-- A trigger period receives one protection amount even if the count jumps over the rank.
A coupon is cancelled only when its own payment date is at or after the cutoff is reached. -/
theorem eval_netAmount (c : KthDefaultSwap ι) (s : Scenario ι) (j : ℕ)
    (hs : Monotone (defaultCount c.names s)) :
    (c.netAmount j).eval s =
      (if defaultCount c.names s (c.date j) < c.rank ∧
          c.rank ≤ defaultCount c.names s (c.date (j + 1)) then c.protection else 0) -
      (if defaultCount c.names s (c.date (j + 1)) < c.rank then
        c.spread * ((c.date (j + 1) : ℝ) - c.date j) else 0) := by
  have hmono := hs (c.date_mono (Nat.le_succ j))
  by_cases hp : c.rank ≤ defaultCount c.names s (c.date j)
  · have hn := hp.trans hmono
    simp only [netAmount, creditProtectionAmount, creditPremiumAmount, Payoff.eval, eval_hit,
      hp, hn, not_lt.mpr hp, not_lt.mpr hn, ite_true, ite_false, false_and, sub_self, mul_zero]
  · by_cases hn : c.rank ≤ defaultCount c.names s (c.date (j + 1))
    · simp [netAmount, creditProtectionAmount, creditPremiumAmount, Payoff.eval, hp, hn,
        lt_of_not_ge hp, not_lt.mpr hn]
    · simp [netAmount, creditProtectionAmount, creditPremiumAmount, Payoff.eval, hp, hn,
        lt_of_not_ge hn]

/-- The exact protection receipts and premium outlays, retaining zero payment slots. -/
theorem cashflows_buyer (c : KthDefaultSwap ι) (s : Scenario ι)
    (hs : Monotone (defaultCount c.names s)) :
    c.buyer.cashflows s = (List.range c.periods).map fun j ↦ (c.date (j + 1),
      (if defaultCount c.names s (c.date j) < c.rank ∧
          c.rank ≤ defaultCount c.names s (c.date (j + 1)) then c.protection else 0) -
      (if defaultCount c.names s (c.date (j + 1)) < c.rank then
        c.spread * ((c.date (j + 1) : ℝ) - c.date j) else 0)) := by
  simp only [buyer, cashflows_payFlows, eval_netAmount, hs]

/-- Once the observed basket is compressed to its cutoff indicator, the existing CDS grid
interpreter gives the same path value. This reduction does not choose a law for the basket. -/
theorem pathPV_buyer_eq_cdsBuyer (c : KthDefaultSwap ι) (D : ℝ≥0 → ℝ) (s : Scenario ι) :
    c.buyer.pathPV D s = (cdsBuyer c.date c.spread (1 - c.protection) c.periods).pathPV D
      (fun _ u ↦ (hit c.names c.rank u).eval s) := by
  rw [buyer, pathPV_payFlows, cdsBuyer, Contract.pathPV_both, Contract.pathPV_scale,
    pathPV_cdsProtectionLeg, pathPV_cdsPremiumLeg, neg_one_mul, ← sub_eq_add_neg,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [netAmount, creditProtectionAmount, creditPremiumAmount, Payoff.eval]
  ring

end KthDefaultSwap

end MathFinLib.Contracts
