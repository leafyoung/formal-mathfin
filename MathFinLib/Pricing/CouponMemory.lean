/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Contracts.Instruments.CouponMemory
public import MathFinLib.Pricing.DynamicValue

/-!
# Valuing an autocallable coupon-memory note

Both settlements are interpreted by the usual `HasCashflows` instance for contracts. The
maturity guarantee is priced as the market-deflated unpaid coupon balance on paths that have
not called. This is a difference of two integrals of integrable cashflow values; it is a price
difference when the measure prices the market through the payment dates. No particular asset
law or deterministic discount curve is assumed.

## Main results

* `CouponMemory.remainingPV_eq_zero_of_firstAbove`: once a note calls, neither maturity rule
  leaves a later dated payment.
* `Market.price_guaranteedCouponMemory_sub_expiring`: the price difference is the discounted
  arrears after the final coupon test, conditional on surviving in the sense that called paths
  contribute zero.
* `Market.price_expiringCouponMemory_le_guaranteed`: the guarantee cannot reduce value when
  coupons are nonnegative.
* `Market.price_expiringCouponMemory_of_ae_all_eligible`: if almost all paths survive with no
  misses, the price agrees with the fixed coupon schedule and par at maturity.

## References

* [P. Bilokon, *The Contract Is Not the Model*][Bilokon2026], for contract/valuation separation.

## Tags

coupon memory, arrears, autocallable, price difference, MSC 91G20, JEL G13
-/

@[expose] public section

open MeasureTheory
open scoped NNReal Classical

namespace MathFinLib.Contracts.CouponMemory

/-- In date order, no payment strictly after the redemption date has nonzero value under either
settlement. On-date payments, including the redemption, are excluded by `remainingPV`. -/
theorem remainingPV_eq_zero_of_firstAbove {ι : Type*} (p : CouponMemory ι)
    (D : ℝ≥0 → ℝ) {s : Scenario ι} {k : ℕ} (ht : Monotone p.date)
    (hk : s.FirstAbove p.underlying p.date p.callBarrier k) (hkn : k < p.earlyCount) :
    HasCashflows.remainingPV D s p.expiringNote (p.date k) = 0 ∧
      HasCashflows.remainingPV D s p.guaranteedNote (p.date k) = 0 := by
  let E : ℝ≥0 → ℝ := fun u ↦ if p.date k < u then D u else 0
  change p.expiringNote.pathPV E s = 0 ∧ p.guaranteedNote.pathPV E s = 0
  have hs : ¬ ∀ j < p.earlyCount, s p.underlying (p.date j) < p.callBarrier :=
    fun h ↦ (not_lt_of_ge hk.1) (h k hkn)
  have hear : (payFlows p.date p.earlyPayoff p.earlyCount).pathPV E s = 0 := by
    rw [pathPV_payFlows]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : j ≤ k
    · simp [E, not_lt_of_ge (ht hj)]
    · simp [p.eval_earlyPayoff_eq_zero_of_firstAbove hk (lt_of_not_ge hj)]
  constructor
  · simp [expiringNote, Contract.pathPV_both, Contract.pathPV_pay, hear,
      eval_expiringMaturityPayoff, hs]
  · simp [guaranteedNote, Contract.pathPV_both, Contract.pathPV_pay, hear,
      eval_guaranteedMaturityPayoff, hs]

end MathFinLib.Contracts.CouponMemory

namespace MathFinLib.Market

open Contracts

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {M : Market ι Ω} {Q : Measure Ω}

/-- The difference between the two prices is the expected deflated arrears after the final test,
paid only when the note survived the early observations. Integrability of both cashflow values
justifies subtracting the integrals. -/
theorem price_guaranteedCouponMemory_sub_expiring (p : CouponMemory ι)
    (hG : Integrable (M.cashflowPV p.guaranteedNote) Q)
    (hE : Integrable (M.cashflowPV p.expiringNote) Q) :
    M.price Q p.guaranteedNote - M.price Q p.expiringNote =
      ∫ ω, M.deflator (p.date p.earlyCount) ω *
        (if ∀ j < p.earlyCount, M.asset p.underlying (p.date j) ω < p.callBarrier then
          (p.arrearsPayoff (p.earlyCount + 1)).eval (scenarioAt M.asset ω) else 0) ∂Q := by
  simp only [price_eq_integral_cashflowPV, ← integral_sub hG hE]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp only [Market.cashflowPV, HasCashflows.pathPV_contract,
    p.pathPV_guaranteedNote_eq_expiringNote_add, add_sub_cancel_left]
  have he : (∀ j < p.earlyCount, scenarioAt M.asset ω p.underlying (p.date j) < p.callBarrier) ↔
      (∀ j < p.earlyCount, M.asset p.underlying (p.date j) ω < p.callBarrier) := by
    simp [scenarioAt]
  by_cases hs : ∀ j < p.earlyCount, M.asset p.underlying (p.date j) ω < p.callBarrier
  · simp only [ite_eq_left hs, ite_eq_left (he.mpr hs)]
  · simp only [ite_eq_right hs, ite_eq_right (mt he.mp hs)]

/-- For nonnegative coupons, paying otherwise expiring arrears cannot lower the note's price. -/
theorem price_expiringCouponMemory_le_guaranteed (p : CouponMemory ι)
    (hG : Integrable (M.cashflowPV p.guaranteedNote) Q)
    (hE : Integrable (M.cashflowPV p.expiringNote) Q)
    (hc : ∀ j ≤ p.earlyCount, 0 ≤ p.coupon j) :
    M.price Q p.expiringNote ≤ M.price Q p.guaranteedNote := by
  rw [← sub_nonneg, price_guaranteedCouponMemory_sub_expiring p hG hE]
  apply integral_nonneg
  intro ω
  refine mul_nonneg (M.deflator_pos _ ω).le ?_
  split_ifs
  · exact p.eval_arrearsPayoff_nonneg _ _ fun j hj ↦ hc j (Nat.lt_succ_iff.mp hj)
  · exact le_rfl

/-- Almost sure survival and coupon eligibility recover the fixed coupon schedule and par.
The equality is one of integrals even without a pricing measure or integrability. -/
theorem price_expiringCouponMemory_of_ae_all_eligible (p : CouponMemory ι)
    (h : ∀ᵐ ω ∂Q, (∀ j < p.earlyCount, M.asset p.underlying (p.date j) ω < p.callBarrier) ∧
      ∀ j ≤ p.earlyCount, p.couponBarrier ≤ M.asset p.underlying (p.date j) ω) :
    M.price Q p.expiringNote =
      M.price Q ((fixedFlows p.date p.coupon (p.earlyCount + 1) : Contract ι).both
        (zeroCouponBond (p.date p.earlyCount))) := by
  simp only [price_eq_integral_cashflowPV]
  apply integral_congr_ae
  filter_upwards [h] with ω hω
  simpa only [Market.cashflowPV, HasCashflows.pathPV_contract] using
    p.pathPV_expiringNote_of_all_eligible (fun t ↦ M.deflator t ω) (scenarioAt M.asset ω)
      (by simpa only [scenarioAt] using hω.1) (by simpa only [scenarioAt] using hω.2)

end MathFinLib.Market
