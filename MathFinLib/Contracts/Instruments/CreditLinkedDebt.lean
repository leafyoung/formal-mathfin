/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Contracts.Instruments.Credit

/-!
# Credit-linked notes with immediate or deferred recovery

The credit observation starts below `1` and, in the intended models, stays at or above `1`
from default onward. This includes the default indicator `1{τ ≤ t}`. On a scheduled date, a
coupon or the principal is paid only if the name has **strictly** survived that date. A
coincident default therefore cancels that coupon and, at maturity, cancels principal too.
There is no accrued coupon at default. The recovery amount is specified separately from face.

## Main definitions

* `CreditLinkedNote`: immediate recovery, interpreted through the existing `DefaultLossClaim`.
* `CreditLinkedNote.maturityRecoveryNote`: the same survival-contingent debt, but with recovery
  on default by maturity paid at maturity rather than at the hit.

## Main results

* `CreditLinkedNote.cashflows_of_defaultTime`: the scheduled payments and the one possible
  recovery payment, as an exact list (including zero slots for cancelled scheduled payments).
* `CreditLinkedNote.pathPV_maturityRecoveryNote` and `CreditLinkedNote.pathPV_recoveryTiming`:
  split the missing coupons, principal loss at maturity, and the recovery timing adjustment.

## References

* [D. Lando, *Credit Risk Modeling*][Lando2004], ch. 5.

## Tags

credit-linked note, defaultable debt, extinguished coupon, recovery timing, MSC 91G40, JEL G12
-/

@[expose] public section

open scoped NNReal

namespace MathFinLib.Contracts

/-- An investor's note: scheduled coupons and principal require survival, while a default by
maturity instead triggers a fixed recovery payment at default. The observation is interpreted as
an absorbing threshold indicator: values below `1` mean survival. -/
structure CreditLinkedNote where
  /-- Scheduled coupon dates, indexed from zero. -/
  couponDate : ℕ → ℝ≥0
  /-- Cash coupon for each scheduled date. -/
  coupon : ℕ → ℝ
  /-- Number of scheduled coupons. -/
  count : ℕ
  /-- Maturity of the note and last eligible default date. -/
  maturity : ℝ≥0
  /-- Each coupon is due no later than maturity. -/
  coupon_le_maturity : ∀ i < count, couponDate i ≤ maturity
  /-- Principal due once, on strict survival of maturity. -/
  face : ℝ
  /-- Cash recovery due on default (not a recovery fraction). -/
  recovery : ℝ

namespace CreditLinkedNote

/-- The indicator for an observation strictly below the default threshold. -/
def survives (t : ℝ≥0) : Payoff Unit := .indicatorLt (.obs () t) (.const 1)

/-- The complementary indicator, including an observation at the threshold. -/
def defaulted (t : ℝ≥0) : Payoff Unit := .sub (.const 1) (survives t)

/-- Coupons and principal that would be due in the absence of a credit event. -/
noncomputable def promisedBond (c : CreditLinkedNote) : Contract Unit :=
  (fixedFlows c.couponDate c.coupon c.count).both (.pay c.maturity (.const c.face))

/-- The coupons extinguished by default, each recorded at its original due date. -/
noncomputable def extinguishedCoupons (c : CreditLinkedNote) : Contract Unit :=
  payFlows c.couponDate (fun i ↦ .mul (.const (c.coupon i)) (defaulted (c.couponDate i))) c.count

/-- The reduction from face to recovery if default occurs by maturity, dated at maturity. -/
noncomputable def maturityPrincipalLoss (c : CreditLinkedNote) : Contract Unit :=
  .pay c.maturity (.mul (.const (c.face - c.recovery)) (defaulted c.maturity))

/-- Survival-contingent coupons and one separate survival-contingent principal payment. -/
noncomputable def survivalLeg (c : CreditLinkedNote) : Contract Unit :=
  (payFlows c.couponDate
    (fun i ↦ .mul (.const (c.coupon i)) (survives (c.couponDate i))) c.count).both
    (.pay c.maturity (.mul (.const c.face) (survives c.maturity)))

/-- Pay the stipulated recovery at an attained first hit by maturity. The payoff reads no
observation after the hit: the exposure in `DefaultLossClaim` is the constant one. -/
def recoveryAtDefault (c : CreditLinkedNote) : DefaultLossClaim Unit :=
  ⟨c.maturity, c.recovery, fun x ↦ x (), fun _ _ ↦ 1⟩

/-- Pay the stipulated recovery at maturity if the name has defaulted by maturity. -/
noncomputable def recoveryAtMaturity (c : CreditLinkedNote) : Contract Unit :=
  .pay c.maturity (.mul (.const c.recovery) (defaulted c.maturity))

/-- Deferred-recovery term sheet: default kills the same payments, but the recovery receivable
settles at maturity regardless of how early default occurs. -/
noncomputable def maturityRecoveryNote (c : CreditLinkedNote) : Contract Unit :=
  c.survivalLeg.both c.recoveryAtMaturity

noncomputable instance instHasCashflows : HasCashflows Unit CreditLinkedNote where
  cashflows c s := c.survivalLeg.cashflows s ++ HasCashflows.cashflows c.recoveryAtDefault s

/-- If the credit observation is below `1` exactly before `τ`, its first default hit is `τ`. -/
theorem hitTime_of_defaultTime (s : Scenario Unit) (τ : ℝ≥0)
    (h : ∀ t, s () t < 1 ↔ t < τ) : s.hitTime () (Set.Ici 1) = τ := by
  have hs : {t : ℝ≥0 | 0 ≤ t ∧ s () t ∈ Set.Ici (1 : ℝ)} = Set.Ici τ := by
    ext t
    simpa only [Set.mem_ofPred_eq, Set.mem_Ici, zero_le, true_and, not_lt] using not_congr (h t)
  have hex : ∃ t : ℝ≥0, 0 ≤ t ∧ s () t ∈ Set.Ici (1 : ℝ) := by
    refine ⟨τ, ?_⟩
    change τ ∈ {t : ℝ≥0 | 0 ≤ t ∧ s () t ∈ Set.Ici (1 : ℝ)}
    simpa only [hs] using (show τ ∈ Set.Ici τ from le_rfl)
  rw [Scenario.hitTime, MeasureTheory.hittingAfter_def]
  beta_reduce
  simp only [hex, ↓reduceIte]
  rw [hs, csInf_Ici]

/-- Exact cashflows on a first-passage path. Default on a coupon date cancels it, and default
at maturity cancels principal and pays recovery exactly once. A hit after maturity creates no
recovery entry. Scheduled slots with zero payment are retained by `payFlows`. -/
theorem cashflows_of_defaultTime (c : CreditLinkedNote) (s : Scenario Unit) (τ : ℝ≥0)
    (h : ∀ t, s () t < 1 ↔ t < τ) :
    HasCashflows.cashflows c s =
      ((List.range c.count).map (fun i ↦ (c.couponDate i,
        if c.couponDate i < τ then c.coupon i else 0)) ++
        [(c.maturity, if c.maturity < τ then c.face else 0)]) ++
        (if τ ≤ c.maturity then [(τ, c.recovery)] else []) := by
  have hlevel : 1 ≤ s () τ := le_of_not_gt (fun hlt ↦ (lt_irrefl τ) ((h τ).1 hlt))
  have hr : HasCashflows.cashflows c.recoveryAtDefault s =
      (if τ ≤ c.maturity then [(τ, c.recovery)] else []) := by
    change WithTop.recTopCoe (C := fun _ ↦ List (ℝ≥0 × ℝ)) []
      (fun t ↦ if t ≤ c.maturity ∧ 1 ≤ s () t then
        [(t, c.recovery * max (1 : ℝ) 0)] else []) (s.hitTime () (Set.Ici 1)) = _
    rw [hitTime_of_defaultTime s τ h]
    simp [WithTop.recTopCoe, hlevel]
  change c.survivalLeg.cashflows s ++ HasCashflows.cashflows c.recoveryAtDefault s = _
  simp only [hr, survivalLeg, Contract.cashflows, cashflows_payFlows, survives, Payoff.eval, h,
    mul_ite, mul_one, mul_zero]

/-- The immediate-recovery note adds its two legs in the common cashflow interpreter. -/
theorem pathPV_eq_legs (c : CreditLinkedNote) (D : ℝ≥0 → ℝ) (s : Scenario Unit) :
    HasCashflows.pathPV D s c = c.survivalLeg.pathPV D s +
      HasCashflows.pathPV D s c.recoveryAtDefault := by
  change (((c.survivalLeg.cashflows s ++ HasCashflows.cashflows c.recoveryAtDefault s).map
    fun p ↦ D p.1 * p.2).sum) =
      c.survivalLeg.pathPV D s + HasCashflows.pathPV D s c.recoveryAtDefault
  simp only [List.map_append, List.sum_append, Contract.pathPV, HasCashflows.pathPV]

/-- Each extinguished coupon contributes its own discounted amount, including a coupon
scheduled on the default date itself. -/
theorem pathPV_extinguishedCoupons_of_defaultTime (c : CreditLinkedNote) (D : ℝ≥0 → ℝ)
    (s : Scenario Unit) (τ : ℝ≥0) (h : ∀ t, s () t < 1 ↔ t < τ) :
    c.extinguishedCoupons.pathPV D s = ∑ i ∈ Finset.range c.count,
      D (c.couponDate i) * (if τ ≤ c.couponDate i then c.coupon i else 0) := by
  simp only [extinguishedCoupons, pathPV_payFlows, defaulted, survives, Payoff.eval, h]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : c.couponDate i < τ
  · simp [hi, hi.not_ge]
  · simp [hi, le_of_not_gt hi]

/-- The deferred-recovery note is the promised bond less the extinguished coupons and the
reduction of principal to recovery at maturity. This is an identity for every discount curve
and scenario, not a CDS spread relation. -/
theorem pathPV_maturityRecoveryNote (c : CreditLinkedNote) (D : ℝ≥0 → ℝ) (s : Scenario Unit) :
    c.maturityRecoveryNote.pathPV D s = c.promisedBond.pathPV D s -
      c.extinguishedCoupons.pathPV D s - c.maturityPrincipalLoss.pathPV D s := by
  simp only [maturityRecoveryNote, survivalLeg, recoveryAtMaturity, promisedBond,
    extinguishedCoupons, maturityPrincipalLoss, Contract.pathPV_both, Contract.pathPV_pay,
    pathPV_payFlows, pathPV_fixedFlows, defaulted, Payoff.eval]
  have hsum :
      (∑ i ∈ Finset.range c.count, D (c.couponDate i) *
        (c.coupon i * (survives (c.couponDate i)).eval s)) =
      (∑ i ∈ Finset.range c.count, D (c.couponDate i) * c.coupon i) -
      (∑ i ∈ Finset.range c.count, D (c.couponDate i) *
        (c.coupon i * (1 - (survives (c.couponDate i)).eval s))) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum]
  ring

/-- Moving recovery from maturity to default is the only change between the two notes. -/
theorem pathPV_recoveryTiming (c : CreditLinkedNote) (D : ℝ≥0 → ℝ) (s : Scenario Unit) :
    HasCashflows.pathPV D s c - c.maturityRecoveryNote.pathPV D s =
      HasCashflows.pathPV D s c.recoveryAtDefault - c.recoveryAtMaturity.pathPV D s := by
  rw [c.pathPV_eq_legs, maturityRecoveryNote, Contract.pathPV_both]
  ring

/-- The immediate note's value on a first-passage path. All scheduled observations are made at
settlement, and the recovery uses the discount at the hit, not at the maturity of the note. -/
theorem pathPV_of_defaultTime (c : CreditLinkedNote) (D : ℝ≥0 → ℝ) (s : Scenario Unit) (τ : ℝ≥0)
    (h : ∀ t, s () t < 1 ↔ t < τ) :
    HasCashflows.pathPV D s c =
      (∑ i ∈ Finset.range c.count,
        D (c.couponDate i) * (if c.couponDate i < τ then c.coupon i else 0)) +
      D c.maturity * (if c.maturity < τ then c.face else 0) +
      (if τ ≤ c.maturity then D τ * c.recovery else 0) := by
  have hlevel : 1 ≤ s () τ := le_of_not_gt (fun hlt ↦ (lt_irrefl τ) ((h τ).1 hlt))
  rw [c.pathPV_eq_legs, c.recoveryAtDefault.pathPV_of_hit D s (hitTime_of_defaultTime s τ h) hlevel]
  simp only [survivalLeg, Contract.pathPV_both, pathPV_payFlows, Contract.pathPV_pay, survives,
    Payoff.eval, h, recoveryAtDefault, max_eq_left (zero_le_one : (0 : ℝ) ≤ 1),
    mul_ite, mul_one, mul_zero]

/-- At or before maturity, bringing recovery forward changes the note's value by recovery
multiplied by the discount gap. After maturity there is no adjustment. -/
theorem pathPV_recoveryTiming_of_defaultTime (c : CreditLinkedNote) (D : ℝ≥0 → ℝ)
    (s : Scenario Unit) (τ : ℝ≥0) (h : ∀ t, s () t < 1 ↔ t < τ) :
    HasCashflows.pathPV D s c - c.maturityRecoveryNote.pathPV D s =
      if τ ≤ c.maturity then (D τ - D c.maturity) * c.recovery else 0 := by
  have hlevel : 1 ≤ s () τ := le_of_not_gt (fun hlt ↦ (lt_irrefl τ) ((h τ).1 hlt))
  rw [c.pathPV_recoveryTiming,
    c.recoveryAtDefault.pathPV_of_hit D s (hitTime_of_defaultTime s τ h) hlevel]
  by_cases hT : τ ≤ c.maturity
  · simp [recoveryAtDefault, recoveryAtMaturity, Contract.pathPV_pay, defaulted, survives,
      Payoff.eval, h, hT, not_lt_of_ge hT]
    ring
  · simp [recoveryAtDefault, recoveryAtMaturity, Contract.pathPV_pay, defaulted, survives,
      Payoff.eval, h, hT, lt_of_not_ge hT]

end CreditLinkedNote

end MathFinLib.Contracts
