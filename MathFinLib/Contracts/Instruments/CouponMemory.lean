/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Contracts.Instruments.Autocall

/-!
# Autocallable notes with coupon memory

At each observation the current coupon joins any unpaid coupons. A fixing at or above the
coupon barrier pays the amount due and clears arrears; a miss pays nothing and carries it to the
next observation. The first pre-maturity fixing at or above the call barrier instead pays par
and the entire amount due (including the current coupon, once), even if the coupon barrier is
higher. All later scheduled payments on that path are zero.

At the final observation both notes repay par if still outstanding. The expiring note pays the
amount due only if the coupon barrier is met. The guaranteed note pays it regardless, including
the final coupon. There is no accrual of interest on arrears, barrier monitoring between dates,
or issuer credit risk. An economic term sheet uses increasing dates and nonnegative coupons;
the path formulas themselves are indexed by observation order and also work for signed amounts.

## Main definitions

* `CouponMemory` — dates, indexed coupon amounts, and the two barriers.
* `CouponMemory.arrearsPayoff`, `CouponMemory.duePayoff` — the unpaid balance and amount due.
* `CouponMemory.expiringNote`, `CouponMemory.guaranteedNote` — the two maturity settlements.

## Main results

* `CouponMemory.eval_arrearsPayoff_succ`, `CouponMemory.eval_earlyPayoff` — the state transition
  and payment before maturity.
* `CouponMemory.eval_earlyPayoff_add_arrearsPayoff` — before a call, the coupon due is split
  exactly between the payment and the next balance.
* `CouponMemory.eval_earlyPayoff_eq_zero_of_firstAbove` — later observations pay nothing.
* `CouponMemory.pathPV_guaranteedNote_eq_expiringNote_add` — the maturity guarantee adds only
  the unpaid balance on paths that reach maturity.
* `CouponMemory.pathPV_expiringNote_of_all_eligible` — on a surviving path without misses, the
  note pays the fixed coupon schedule and par.

## References

* [P. Bilokon, *The Contract Is Not the Model*][Bilokon2026], for separating contracts from models.
* [M. Bouzoubaa and A. Osseiran, *Exotic Options and Hybrids*][BouzoubaaOsseiran2010], ch. 12,
  for autocallable notes.

## Tags

coupon memory, arrears, autocallable, maturity guarantee, MSC 91G20, JEL G13
-/

@[expose] public section

open scoped NNReal Classical

namespace MathFinLib.Contracts

/-- Terms per unit of notional. Index `earlyCount` is the final coupon observation and maturity;
only indices strictly below it can trigger an early redemption. -/
structure CouponMemory (ι : Type*) where
  /-- The underlying observed at every fixing. -/
  underlying : ι
  /-- Fixing and settlement date for each coupon. -/
  date : ℕ → ℝ≥0
  /-- Number of observations strictly before maturity. -/
  earlyCount : ℕ
  /-- Inclusive barrier for an ordinary coupon payment. -/
  couponBarrier : ℝ
  /-- Inclusive barrier for early redemption. -/
  callBarrier : ℝ
  /-- Coupon amount earned at each live observation, before the eligibility check. -/
  coupon : ℕ → ℝ

namespace CouponMemory

variable {ι : Type*} (p : CouponMemory ι)

/-- Balance carried into observation `k` on a surviving path. After redemption its value is
irrelevant: all payment formulas that use it are multiplied by the survival indicator. -/
noncomputable def arrearsPayoff : ℕ → Payoff ι
  | 0 => .const 0
  | k + 1 => .mul (.indicatorLt (.obs p.underlying (p.date k)) (.const p.couponBarrier))
      (.add (arrearsPayoff k) (.const (p.coupon k)))

/-- The current coupon plus all arrears carried into this observation. -/
noncomputable def duePayoff (k : ℕ) : Payoff ι :=
  .add (p.arrearsPayoff k) (.const (p.coupon k))

@[simp] theorem eval_arrearsPayoff_zero (s : Scenario ι) : (p.arrearsPayoff 0).eval s = 0 := rfl

theorem eval_duePayoff (s : Scenario ι) (k : ℕ) :
    (p.duePayoff k).eval s = (p.arrearsPayoff k).eval s + p.coupon k := rfl

/-- A miss carries forward the entire amount due; an eligible fixing resets the balance. -/
theorem eval_arrearsPayoff_succ (s : Scenario ι) (k : ℕ) :
    (p.arrearsPayoff (k + 1)).eval s =
      if s p.underlying (p.date k) < p.couponBarrier then (p.duePayoff k).eval s else 0 := by
  change (if s p.underlying (p.date k) < p.couponBarrier then (1 : ℝ) else 0) *
    (p.duePayoff k).eval s = _
  split_ifs <;> simp

/-- With no earlier misses, the amount due is just the current coupon. -/
theorem eval_duePayoff_of_all_eligible (s : Scenario ι) (k : ℕ)
    (h : ∀ j < k, p.couponBarrier ≤ s p.underlying (p.date j)) :
    (p.duePayoff k).eval s = p.coupon k := by
  cases k with
  | zero => simp [eval_duePayoff]
  | succ k =>
    simp [eval_duePayoff, eval_arrearsPayoff_succ, not_lt_of_ge (h k (Nat.lt_succ_self k))]

/-- Nonnegative coupons cannot produce negative arrears. -/
theorem eval_arrearsPayoff_nonneg (s : Scenario ι) (k : ℕ) (h : ∀ j < k, 0 ≤ p.coupon j) :
    0 ≤ (p.arrearsPayoff k).eval s := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [eval_arrearsPayoff_succ]
    split_ifs
    · rw [eval_duePayoff]
      exact add_nonneg (ih fun j hj ↦ h j (hj.trans (Nat.lt_succ_self k)))
        (h k (Nat.lt_succ_self k))
    · exact le_rfl

/-- Par is paid at first passage of the call barrier. While outstanding, the coupon is paid if
at least one barrier is reached; there is no second coupon payment on the call date. -/
noncomputable def earlyPayoff (k : ℕ) : Payoff ι :=
  .add (redemptionPayoff p.underlying p.date p.callBarrier 0 k)
    (.mul (survivalPayoff p.underlying p.date p.callBarrier k)
      (.mul (.sub (.const 1)
        (.indicatorLt (.obs p.underlying (p.date k)) (.const (min p.couponBarrier p.callBarrier))))
        (p.duePayoff k)))

/-- Early payment is par plus coupons due on autocall, coupons due on an eligible non-call date,
and zero otherwise. -/
theorem eval_earlyPayoff (s : Scenario ι) (k : ℕ) :
    (p.earlyPayoff k).eval s =
      if s.FirstAbove p.underlying p.date p.callBarrier k then 1 + (p.duePayoff k).eval s
      else if (∀ j < k, s p.underlying (p.date j) < p.callBarrier) ∧
          p.couponBarrier ≤ s p.underlying (p.date k) then (p.duePayoff k).eval s else 0 := by
  simp only [earlyPayoff, Payoff.eval, eval_redemptionPayoff, eval_survivalPayoff, lt_min_iff]
  by_cases hs : ∀ j < k, s p.underlying (p.date j) < p.callBarrier
  · simp only [ite_eq_left hs, and_iff_right hs, one_mul]
    by_cases hb : p.callBarrier ≤ s p.underlying (p.date k)
    · have hfirst : s.FirstAbove p.underlying p.date p.callBarrier k := ⟨hb, hs⟩
      simp [hfirst, not_lt_of_ge hb]
    · have hfirst : ¬ s.FirstAbove p.underlying p.date p.callBarrier k := fun h ↦ hb h.1
      by_cases hc : p.couponBarrier ≤ s p.underlying (p.date k)
      · simp [hfirst, hc, not_lt_of_ge hc]
      · simp [hfirst, hc, lt_of_not_ge hb, lt_of_not_ge hc]
  · have hfirst : ¬ s.FirstAbove p.underlying p.date p.callBarrier k := fun h ↦ hs h.2
    have hn : ¬ ((∀ j < k, s p.underlying (p.date j) < p.callBarrier) ∧
        p.couponBarrier ≤ s p.underlying (p.date k)) := fun h ↦ hs h.1
    simp only [ite_eq_right hfirst, ite_eq_right hs, ite_eq_right hn, zero_mul, add_zero]

/-- If this observation does not call the note and there was no prior call, the payment and
the newly carried balance account for exactly the current coupon plus previous arrears. -/
theorem eval_earlyPayoff_add_arrearsPayoff (s : Scenario ι) (k : ℕ)
    (hs : ∀ j ≤ k, s p.underlying (p.date j) < p.callBarrier) :
    (p.earlyPayoff k).eval s + (p.arrearsPayoff (k + 1)).eval s = (p.duePayoff k).eval s := by
  have hfirst : ¬ s.FirstAbove p.underlying p.date p.callBarrier k :=
    fun h ↦ (not_lt_of_ge h.1) (hs k le_rfl)
  have hsurv : ∀ j < k, s p.underlying (p.date j) < p.callBarrier := fun j hj ↦ hs j hj.le
  rw [p.eval_earlyPayoff, ite_eq_right hfirst, p.eval_arrearsPayoff_succ]
  by_cases hm : s p.underlying (p.date k) < p.couponBarrier
  · rw [ite_eq_right (fun h ↦ (not_le.mpr hm) h.2), ite_eq_left hm, zero_add]
  · rw [ite_eq_left ⟨hsurv, le_of_not_gt hm⟩, ite_eq_right hm, add_zero]

/-- After first passage of the call barrier, no later observation pays. -/
theorem eval_earlyPayoff_eq_zero_of_firstAbove {s : Scenario ι} {j k : ℕ}
    (hk : s.FirstAbove p.underlying p.date p.callBarrier k) (hkj : k < j) :
    (p.earlyPayoff j).eval s = 0 := by
  have hs : ¬ ∀ l < j, s p.underlying (p.date l) < p.callBarrier :=
    fun h ↦ (not_lt_of_ge hk.1) (h k hkj)
  have hfirst : ¬ s.FirstAbove p.underlying p.date p.callBarrier j := fun h ↦ hs h.2
  simp [eval_earlyPayoff, hs, hfirst]

/-- Maturity pays par and pays the amount due only if the last fixing meets the coupon barrier. -/
noncomputable def expiringMaturityPayoff : Payoff ι :=
  .mul (survivalPayoff p.underlying p.date p.callBarrier p.earlyCount)
    (.add (.const 1) (.mul (.sub (.const 1)
      (.indicatorLt (.obs p.underlying (p.date p.earlyCount)) (.const p.couponBarrier)))
      (p.duePayoff p.earlyCount)))

/-- Maturity pays par and the amount due regardless of the last fixing, provided there was no
prior call. -/
noncomputable def guaranteedMaturityPayoff : Payoff ι :=
  .mul (survivalPayoff p.underlying p.date p.callBarrier p.earlyCount)
    (.add (.const 1) (p.duePayoff p.earlyCount))

theorem eval_expiringMaturityPayoff (s : Scenario ι) :
    p.expiringMaturityPayoff.eval s =
      if ∀ j < p.earlyCount, s p.underlying (p.date j) < p.callBarrier then
        1 + (if p.couponBarrier ≤ s p.underlying (p.date p.earlyCount)
          then (p.duePayoff p.earlyCount).eval s else 0) else 0 := by
  simp only [expiringMaturityPayoff, Payoff.eval, eval_survivalPayoff]
  by_cases hs : ∀ j < p.earlyCount, s p.underlying (p.date j) < p.callBarrier
  · simp only [ite_eq_left hs, one_mul]
    by_cases h : s p.underlying (p.date p.earlyCount) < p.couponBarrier
    · simp [h, not_le.mpr h]
    · simp [h, le_of_not_gt h]
  · simp only [ite_eq_right hs, zero_mul]

theorem eval_guaranteedMaturityPayoff (s : Scenario ι) :
    p.guaranteedMaturityPayoff.eval s =
      if ∀ j < p.earlyCount, s p.underlying (p.date j) < p.callBarrier
      then 1 + (p.duePayoff p.earlyCount).eval s else 0 := by
  simp only [guaranteedMaturityPayoff, Payoff.eval, eval_survivalPayoff]
  split_ifs <;> simp

/-- Remaining coupons expire if the live note's last fixing misses the coupon barrier. -/
noncomputable def expiringNote : Contract ι :=
  .both (payFlows p.date p.earlyPayoff p.earlyCount)
    (.pay (p.date p.earlyCount) p.expiringMaturityPayoff)

/-- If the note reaches maturity, it pays all remaining coupons regardless of the last fixing. -/
noncomputable def guaranteedNote : Contract ι :=
  .both (payFlows p.date p.earlyPayoff p.earlyCount)
    (.pay (p.date p.earlyCount) p.guaranteedMaturityPayoff)

theorem cashflows_expiringNote (s : Scenario ι) :
    p.expiringNote.cashflows s =
      (List.range p.earlyCount).map (fun j ↦ (p.date j, (p.earlyPayoff j).eval s)) ++
        [(p.date p.earlyCount, p.expiringMaturityPayoff.eval s)] := by
  simp only [expiringNote, Contract.cashflows, cashflows_payFlows]

theorem cashflows_guaranteedNote (s : Scenario ι) :
    p.guaranteedNote.cashflows s =
      (List.range p.earlyCount).map (fun j ↦ (p.date j, (p.earlyPayoff j).eval s)) ++
        [(p.date p.earlyCount, p.guaranteedMaturityPayoff.eval s)] := by
  simp only [guaranteedNote, Contract.cashflows, cashflows_payFlows]

/-- The guarantee changes only the last payment: the unpaid balance after processing the
final coupon test is paid at maturity if the note survived the early observations. -/
theorem pathPV_guaranteedNote_eq_expiringNote_add (D : ℝ≥0 → ℝ) (s : Scenario ι) :
    p.guaranteedNote.pathPV D s = p.expiringNote.pathPV D s + D (p.date p.earlyCount) *
      (if ∀ j < p.earlyCount, s p.underlying (p.date j) < p.callBarrier
        then (p.arrearsPayoff (p.earlyCount + 1)).eval s else 0) := by
  simp only [guaranteedNote, expiringNote, Contract.pathPV_both, Contract.pathPV_pay,
    eval_guaranteedMaturityPayoff, eval_expiringMaturityPayoff, eval_arrearsPayoff_succ]
  by_cases hs : ∀ j < p.earlyCount, s p.underlying (p.date j) < p.callBarrier
  · simp only [ite_eq_left hs]
    by_cases h : s p.underlying (p.date p.earlyCount) < p.couponBarrier
    · simp only [h, ite_true, ite_eq_right (not_le.mpr h), add_zero]
      ring
    · simp [h, le_of_not_gt h]
  · simp only [ite_eq_right hs, mul_zero, add_zero]

/-- With no early redemption and no misses, the coupons of the expiring note are the existing
fixed schedule, and its final principal is the zero-coupon bond payment. -/
theorem pathPV_expiringNote_of_all_eligible (D : ℝ≥0 → ℝ) (s : Scenario ι)
    (hs : ∀ j < p.earlyCount, s p.underlying (p.date j) < p.callBarrier)
    (h : ∀ j ≤ p.earlyCount, p.couponBarrier ≤ s p.underlying (p.date j)) :
    p.expiringNote.pathPV D s =
      ((fixedFlows p.date p.coupon (p.earlyCount + 1) : Contract ι).both
        (zeroCouponBond (p.date p.earlyCount))).pathPV D s := by
  have hdue (j : ℕ) (hj : j ≤ p.earlyCount) : (p.duePayoff j).eval s = p.coupon j :=
    p.eval_duePayoff_of_all_eligible s j fun l hl ↦ h l (hl.le.trans hj)
  have hearly (j : ℕ) (hj : j ∈ Finset.range p.earlyCount) :
      (p.earlyPayoff j).eval s = p.coupon j := by
    have hj' := Finset.mem_range.mp hj
    have hfirst : ¬ s.FirstAbove p.underlying p.date p.callBarrier j :=
      fun h' ↦ (not_le.mpr (hs j hj')) h'.1
    have hsurv : ∀ l < j, s p.underlying (p.date l) < p.callBarrier :=
      fun l hl ↦ hs l (hl.trans hj')
    rw [eval_earlyPayoff, ite_eq_right hfirst,
      ite_eq_left ⟨hsurv, h j hj'.le⟩, hdue j hj'.le]
  have hsum : (∑ j ∈ Finset.range p.earlyCount, D (p.date j) * (p.earlyPayoff j).eval s) =
      ∑ j ∈ Finset.range p.earlyCount, D (p.date j) * p.coupon j :=
    Finset.sum_congr rfl fun j hj ↦ congrArg (D (p.date j) * ·) (hearly j hj)
  simp only [expiringNote, Contract.pathPV_both, pathPV_payFlows, Contract.pathPV_pay,
    eval_expiringMaturityPayoff, ite_eq_left hs, ite_eq_left (h p.earlyCount le_rfl),
    hdue p.earlyCount le_rfl, pathPV_fixedFlows, Finset.sum_range_succ, hsum, Payoff.eval]
  ring

end CouponMemory
end MathFinLib.Contracts
