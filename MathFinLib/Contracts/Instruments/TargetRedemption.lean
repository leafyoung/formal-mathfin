/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Contracts.Instruments.FixedIncome

/-!
# Target redemption notes

On an outstanding note, a coupon is floored at zero and counted toward a positive target.
The clipped note pays at most the remaining target; the full-coupon note pays the whole
coupon, including on the hitting date. Both settle principal on first attainment (including
exact equality), or on the final coupon date if there is no earlier attainment. Coupon
formulas and dates are fixed at issue, and no coupon uses observations after its settlement.

## Main definitions

* `TargetRedemption`: common dated coupon, target and principal terms.
* `TargetRedemption.clippedNote`, `TargetRedemption.fullNote`: the two settlement rules.
* `TargetRedemption.overshootLeg`: the excess coupon at its original settlement date.

## Main results

* `TargetRedemption.clipped_coupon_budget`: clipped coupons plus the unspent target equal the
  coupon target, at every schedule prefix.
* `TargetRedemption.principal_conservation`: total undiscounted principal is exactly face.
* `TargetRedemption.pathPV_fullNote_eq_clippedNote_add`: same-date overshoot parity.

## References

* [P. Bilokon, *The Contract Is Not the Model*][Bilokon2026], for contract/valuation separation.

## Tags

target redemption, coupon cap, first attainment, principal, MSC 91G20, JEL G13
-/

@[expose] public section

open scoped NNReal Classical

namespace MathFinLib.Contracts

/-- Index `earlyCount` is the last coupon and maturity; indices below it can accelerate
principal. A coupon formula is floored at zero before applying either settlement rule. -/
structure TargetRedemption (ι : Type*) where
  /-- Coupon fixing/settlement schedule. -/
  date : ℕ → ℝ≥0
  /-- Number of coupons strictly before maturity. -/
  earlyCount : ℕ
  /-- Strictly increasing dates on the schedule. -/
  date_strict : StrictMono date
  /-- Coupon target in units of cash. -/
  target : ℝ
  target_pos : 0 < target
  /-- Principal in units of cash. -/
  face : ℝ≥0
  /-- Coupon formula before the zero floor and target test. -/
  coupon : ℕ → Payoff ι
  /-- Each coupon is known by its settlement date. -/
  coupon_obs : ∀ k, ∀ o ∈ (coupon k).obsList, o.2 ≤ date k

namespace TargetRedemption

variable {ι : Type*} (p : TargetRedemption ι)

/-- The nonnegative amount offered at this observation. -/
noncomputable def offeredCoupon (k : ℕ) : Payoff ι := .max (p.coupon k) (.const 0)

/-- Raw offered coupons before index `k`, counted even after redemption for the purpose of
computing the first attainment. Nonnegative offers make this accumulator nondecreasing. -/
noncomputable def accruedPayoff : ℕ → Payoff ι
  | 0 => .const 0
  | k + 1 => .add (accruedPayoff k) (p.offeredCoupon k)

/-- The amount of the coupon budget not yet spent before index `k`. -/
noncomputable def remainingPayoff (k : ℕ) : Payoff ι := (p.accruedPayoff k).put p.target

/-- The note is live at index `k` exactly if prior coupons have not attained the target. -/
noncomputable def livePayoff (k : ℕ) : Payoff ι :=
  .indicatorLt (p.accruedPayoff k) (.const p.target)

/-- The offered coupon is clipped to the remaining budget. After attainment this is zero. -/
noncomputable def clippedCoupon (k : ℕ) : Payoff ι :=
  .min (p.offeredCoupon k) (p.remainingPayoff k)

/-- The full coupon is paid only while the note is live, including the hitting date. -/
noncomputable def fullCoupon (k : ℕ) : Payoff ι :=
  .mul (p.livePayoff k) (p.offeredCoupon k)

/-- The positive excess at a live observation, excluding any later coupons. -/
noncomputable def overshootPayoff (k : ℕ) : Payoff ι :=
  .mul (p.livePayoff k) ((p.accruedPayoff (k + 1)).call p.target)

/-- Before maturity, principal is paid when the live indicator switches off. At maturity it
is paid if the note remains live entering the final observation. -/
noncomputable def principalPayoff (k : ℕ) : Payoff ι :=
  .mul (.const (p.face : ℝ)) (if k < p.earlyCount then
    .sub (p.livePayoff k) (p.livePayoff (k + 1)) else p.livePayoff k)

/-- Target redemption with the last coupon limited to the unspent target. -/
noncomputable def clippedNote : Contract ι :=
  payFlows p.date (fun k ↦ .add (p.clippedCoupon k) (p.principalPayoff k)) (p.earlyCount + 1)

/-- Target redemption paying the entire hitting coupon. -/
noncomputable def fullNote : Contract ι :=
  payFlows p.date (fun k ↦ .add (p.fullCoupon k) (p.principalPayoff k)) (p.earlyCount + 1)

/-- The extra coupon on the first attainment date, if it strictly overshoots the target. -/
noncomputable def overshootLeg : Contract ι :=
  payFlows p.date p.overshootPayoff (p.earlyCount + 1)

@[simp] theorem eval_accruedPayoff_zero (s : Scenario ι) : (p.accruedPayoff 0).eval s = 0 := rfl

@[simp] theorem eval_accruedPayoff_succ (s : Scenario ι) (k : ℕ) :
    (p.accruedPayoff (k + 1)).eval s =
      (p.accruedPayoff k).eval s + (p.offeredCoupon k).eval s := rfl

/-- Raw accrual never decreases, so reaching the target cannot be undone. -/
theorem accrued_monotone (s : Scenario ι) : Monotone (fun k ↦ (p.accruedPayoff k).eval s) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [eval_accruedPayoff_succ]
  exact le_add_of_nonneg_right (le_max_right _ _)

/-- A live index has no prior attainment, including by exact equality. -/
theorem live_iff_no_prior_attainment (s : Scenario ι) (k : ℕ) :
    (p.accruedPayoff k).eval s < p.target ↔
      ∀ j < k, (p.accruedPayoff (j + 1)).eval s < p.target := by
  constructor
  · intro h j hj
    exact (p.accrued_monotone s (Nat.succ_le_of_lt hj)).trans_lt h
  · intro h
    cases k with
    | zero => simpa only [eval_accruedPayoff_zero] using p.target_pos
    | succ k => exact h k (Nat.lt_succ_self k)

/-- A coupon uses only observations at or before its own settlement. -/
theorem offeredCoupon_obs_le (k : ℕ) {o : ι × ℝ≥0} (ho : o ∈ (p.offeredCoupon k).obsList) :
    o.2 ≤ p.date k :=
  p.coupon_obs k o (by simpa [offeredCoupon, Payoff.obsList] using ho)

/-- Accrual through index `k` uses no observations after that date. -/
theorem accruedPayoff_obs_le (k : ℕ) {o : ι × ℝ≥0}
    (ho : o ∈ (p.accruedPayoff (k + 1)).obsList) : o.2 ≤ p.date k := by
  induction k with
  | zero => exact p.offeredCoupon_obs_le 0 (by simpa [accruedPayoff, Payoff.obsList] using ho)
  | succ k ih =>
    change o ∈ (p.accruedPayoff (k + 1)).obsList ++ (p.offeredCoupon (k + 1)).obsList at ho
    rcases List.mem_append.mp ho with h | h
    · exact (ih h).trans (p.date_strict.monotone (Nat.le_succ k))
    · exact p.offeredCoupon_obs_le _ h

private theorem prior_obs_le (k : ℕ) {o : ι × ℝ≥0}
    (ho : o ∈ (p.accruedPayoff k).obsList) : o.2 ≤ p.date k := by
  cases k with
  | zero => simp [accruedPayoff, Payoff.obsList] at ho
  | succ k => exact (p.accruedPayoff_obs_le k ho).trans (p.date_strict.monotone (Nat.le_succ k))

/-- The overshoot rebate uses only observations made by its own payment date. -/
theorem overshootPayoff_obs_le (k : ℕ) (o : ι × ℝ≥0) (ho : o ∈ (p.overshootPayoff k).obsList) :
    o.2 ≤ p.date k := by
  simp only [overshootPayoff, livePayoff, Payoff.call, Payoff.obsList, List.append_nil,
    List.mem_append] at ho
  exact ho.elim (p.prior_obs_le k) (p.accruedPayoff_obs_le k)

theorem eval_livePayoff (s : Scenario ι) (k : ℕ) :
    (p.livePayoff k).eval s = if (p.accruedPayoff k).eval s < p.target then 1 else 0 := rfl

/-- At an early index, principal is paid precisely at the first attainment. -/
theorem eval_principalPayoff_early (s : Scenario ι) {k : ℕ} (hk : k < p.earlyCount) :
    (p.principalPayoff k).eval s =
      if (p.accruedPayoff k).eval s < p.target ∧ p.target ≤ (p.accruedPayoff (k + 1)).eval s
      then (p.face : ℝ) else 0 := by
  simp only [principalPayoff, ite_eq_left hk, Payoff.eval, eval_livePayoff]
  by_cases h : (p.accruedPayoff k).eval s < p.target
  · by_cases h' : (p.accruedPayoff (k + 1)).eval s < p.target <;>
      simp only [p.eval_accruedPayoff_succ] at h'
    · simp [h, h', not_le.mpr h']
    · simp [h, h', le_of_not_gt h']
  · have h' : ¬ (p.accruedPayoff (k + 1)).eval s < p.target :=
      not_lt_of_ge ((le_of_not_gt h).trans (p.accrued_monotone s (Nat.le_succ k)))
    simp only [p.eval_accruedPayoff_succ] at h'
    simp [h, h']

/-- Maturity repays principal whether or not the last coupon hits, unless there was an early
attainment. -/
theorem eval_principalPayoff_maturity (s : Scenario ι) :
    (p.principalPayoff p.earlyCount).eval s =
      if (p.accruedPayoff p.earlyCount).eval s < p.target then (p.face : ℝ) else 0 := by
  simp only [principalPayoff, ite_eq_right (lt_irrefl _), Payoff.eval, eval_livePayoff]
  split_ifs <;> simp

/-- An attainment at an early index leaves no later principal payment on the schedule. -/
theorem eval_principalPayoff_eq_zero_after_attainment (s : Scenario ι) {k j : ℕ}
    (h : p.target ≤ (p.accruedPayoff (k + 1)).eval s) (hkj : k < j) (hj : j ≤ p.earlyCount) :
    (p.principalPayoff j).eval s = 0 := by
  have hn : ¬ (p.accruedPayoff j).eval s < p.target :=
    not_lt_of_ge (h.trans (p.accrued_monotone s (Nat.succ_le_of_lt hkj)))
  rcases hj.lt_or_eq with hj' | rfl
  · simp [p.eval_principalPayoff_early s hj', hn]
  · simp [p.eval_principalPayoff_maturity, hn]

private theorem early_principal_sum (s : Scenario ι) (n : ℕ) (hn : n ≤ p.earlyCount) :
    ∑ k ∈ Finset.range n, (p.principalPayoff k).eval s =
      (p.face : ℝ) * (1 - (p.livePayoff n).eval s) := by
  induction n with
  | zero => simp [eval_livePayoff, p.target_pos]
  | succ n ih =>
    have h := (Nat.lt_succ_self n).trans_le hn
    rw [Finset.sum_range_succ, ih h.le]
    simp only [principalPayoff, ite_eq_left h, Payoff.eval]
    ring

/-- Exactly face is repaid in total. Both terms use this same principal schedule. -/
theorem principal_conservation (s : Scenario ι) :
    ∑ k ∈ Finset.range (p.earlyCount + 1), (p.principalPayoff k).eval s = p.face := by
  rw [Finset.sum_range_succ, p.early_principal_sum s p.earlyCount le_rfl]
  simp only [principalPayoff, ite_eq_right (lt_irrefl _), Payoff.eval]
  ring

/-- Clipped payments are the decreases of the remaining budget. -/
theorem eval_clippedCoupon_eq_remaining_sub (s : Scenario ι) (k : ℕ) :
    (p.clippedCoupon k).eval s =
      (p.remainingPayoff k).eval s - (p.remainingPayoff (k + 1)).eval s := by
  have hc : 0 ≤ (p.offeredCoupon k).eval s := le_max_right _ _
  simp only [clippedCoupon, remainingPayoff, Payoff.put, Payoff.eval, eval_accruedPayoff_succ]
  by_cases h : p.target ≤ (p.accruedPayoff k).eval s
  · rw [max_eq_right (by linarith), max_eq_right (by linarith), min_eq_right hc, sub_self]
  · have hb : 0 ≤ p.target - (p.accruedPayoff k).eval s := sub_nonneg.mpr (le_of_not_ge h)
    rw [max_eq_left hb]
    by_cases h' : p.target ≤ (p.accruedPayoff k).eval s + (p.offeredCoupon k).eval s
    · rw [max_eq_right (by linarith), sub_zero, min_eq_right (by linarith)]
    · rw [max_eq_left (by linarith), min_eq_left (by linarith)]
      ring

/-- Paid clipped coupons plus unused budget equal the target at every prefix. For the contract
itself take `n = earlyCount + 1`. -/
theorem clipped_coupon_budget (s : Scenario ι) (n : ℕ) :
    (∑ k ∈ Finset.range n, (p.clippedCoupon k).eval s) +
        (p.remainingPayoff n).eval s = p.target := by
  induction n with
  | zero => simp [remainingPayoff, Payoff.put, Payoff.eval, accruedPayoff,
      max_eq_left p.target_pos.le]
  | succ n ih =>
    rw [Finset.sum_range_succ, p.eval_clippedCoupon_eq_remaining_sub s n]
    linarith

/-- Up to each index the clipped coupons exhaust the smaller of the raw accrual and the target. -/
theorem clipped_coupon_total_eq_min (s : Scenario ι) (n : ℕ) :
    ∑ k ∈ Finset.range n, (p.clippedCoupon k).eval s =
      min p.target ((p.accruedPayoff n).eval s) := by
  have h := p.clipped_coupon_budget s n
  change (∑ k ∈ Finset.range n, (p.clippedCoupon k).eval s) +
    max (p.target - (p.accruedPayoff n).eval s) 0 = p.target at h
  by_cases hn : p.target ≤ (p.accruedPayoff n).eval s
  · rw [max_eq_right (sub_nonpos.mpr hn), add_zero] at h
    rwa [min_eq_left hn]
  · have hn' := le_of_not_ge hn
    rw [max_eq_left (sub_nonneg.mpr hn')] at h
    rw [min_eq_right hn']
    linarith

/-- The clipped note never spends more than the target on coupons, even when it hits. -/
theorem clipped_coupon_bound (s : Scenario ι) (n : ℕ) :
    ∑ k ∈ Finset.range n, (p.clippedCoupon k).eval s ≤ p.target := by
  rw [p.clipped_coupon_total_eq_min]
  exact min_le_left _ _

/-- A rebate is the strict overshoot only at the first crossing; an exact hit and all other
indices pay zero. -/
theorem eval_overshootPayoff (s : Scenario ι) (k : ℕ) :
    (p.overshootPayoff k).eval s =
      if (p.accruedPayoff k).eval s < p.target ∧ p.target < (p.accruedPayoff (k + 1)).eval s
      then (p.accruedPayoff (k + 1)).eval s - p.target else 0 := by
  simp only [overshootPayoff, Payoff.call, Payoff.eval, eval_livePayoff]
  by_cases h : (p.accruedPayoff k).eval s < p.target
  · by_cases h' : p.target < (p.accruedPayoff (k + 1)).eval s <;>
      simp only [p.eval_accruedPayoff_succ] at h'
    · simp [h, h', max_eq_left (sub_nonneg.mpr h'.le)]
    · simp [h, h', max_eq_right (sub_nonpos.mpr (le_of_not_gt h'))]
  · simp [h]

theorem eval_overshootPayoff_nonneg (s : Scenario ι) (k : ℕ) :
    0 ≤ (p.overshootPayoff k).eval s := by
  rw [p.eval_overshootPayoff]
  split_ifs with h
  · exact sub_nonneg.mpr h.2.le
  · exact le_rfl

/-- The full settlement exceeds the clipped coupon by exactly the rebate at this index. -/
theorem eval_fullCoupon_eq_clippedCoupon_add (s : Scenario ι) (k : ℕ) :
    (p.fullCoupon k).eval s = (p.clippedCoupon k).eval s + (p.overshootPayoff k).eval s := by
  have hc : 0 ≤ (p.offeredCoupon k).eval s := le_max_right _ _
  simp only [fullCoupon, clippedCoupon, overshootPayoff, remainingPayoff, Payoff.call, Payoff.put,
    Payoff.eval, eval_livePayoff, eval_accruedPayoff_succ]
  by_cases h : (p.accruedPayoff k).eval s < p.target
  · simp only [ite_eq_left h, one_mul, max_eq_left (sub_nonneg.mpr h.le)]
    by_cases hb : (p.offeredCoupon k).eval s ≤ p.target - (p.accruedPayoff k).eval s
    · rw [min_eq_left hb, max_eq_right (by linarith), add_zero]
    · rw [min_eq_right (le_of_not_ge hb), max_eq_left (by linarith)]
      ring
  · simp only [ite_eq_right h, zero_mul, add_zero, max_eq_right (sub_nonpos.mpr (le_of_not_gt h)),
      min_eq_right hc]

/-- The excess is discounted at the same date as the hitting coupon, not at maturity. -/
theorem pathPV_fullNote_eq_clippedNote_add (D : ℝ≥0 → ℝ) (s : Scenario ι) :
    p.fullNote.pathPV D s = p.clippedNote.pathPV D s + p.overshootLeg.pathPV D s := by
  simp only [fullNote, clippedNote, overshootLeg, pathPV_payFlows, Payoff.eval,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [p.eval_fullCoupon_eq_clippedCoupon_add]
  ring

end TargetRedemption
end MathFinLib.Contracts
