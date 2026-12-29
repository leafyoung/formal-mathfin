/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# Settlement of notes and strips

A note with face 100 absorbs the first ten points of loss. A range accrual checks both
endpoints with different discounts on its three payments. A secured claim and residual split
both a vault shortfall and a surplus.

## What the library supplies

* `pathPV_bufferedNote`, `pathPV_rangeAccrual` and static option parity.
* Secured redemption and the residual yield payoff.

## Source

Illustrative contracts, discount factors and scenarios.
-/

@[expose] public section

namespace MathFinLib.Examples.StructuredSettlement

open MathFinLib MathFinLib.Contracts MathFinLib.DeFi
open scoped NNReal

/-- The buffer pays 85 below its lower strike, par inside the buffer, and 115 above par. -/
theorem buffer_three_spots :
    (bufferedNote 100 90 100 1).pathPV (fun _ ↦ 1) (fun _ _ ↦ 75) = 85 ∧
    (bufferedNote 100 90 100 1).pathPV (fun _ ↦ 1) (fun _ _ ↦ 95) = 100 ∧
    (bufferedNote 100 90 100 1).pathPV (fun _ ↦ 1) (fun _ _ ↦ 115) = 115 := by
  norm_num [pathPV_bufferedNote (by norm_num : (90 : ℝ) ≤ 100)]

/-- The lower endpoint misses, the upper endpoint qualifies, and the third fixing is in the
interior. Discount factors 9/10 and 4/5 price the two eligible coupons at 17. -/
theorem range_calendar :
    (rangeAccrual () (fun j ↦ j) (fun j ↦ j+1) 90 110 (fun _ ↦ 10) 3).pathPV
      (fun t ↦ if t = 2 then 9/10 else 4/5)
      (fun _ t ↦ if t = 0 then 90 else if t = 1 then 110 else 100) = 17 := by
  norm_num [pathPV_rangeAccrual, Finset.sum_range_succ]

/-- A two-call participation note and a matching reverse convertible cover the two sides of
the strike. At spot 80 their total is 165, including a coupon of five. -/
theorem funded_pair :
    ((participationNote 100 2 100 1).both (reverseConvertible 100 5 2 100 1)).pathPV
      (fun _ ↦ 1) (fun _ _ ↦ 80) = 165 := by
  rw [participation_reverse_equiv 100 5 2 100 1 (fun _ ↦ 1) (fun _ _ ↦ 80)]
  norm_num [Contract.pathPV_both, Contract.pathPV_scale, Contract.pathPV_pay, forward, Payoff.eval]

/-- Principal takes all 80 in a shortfall. At 112 the residual receives 12. -/
theorem vault_strips :
    (securedRedemption (.obs () 1) 100 1).pathPV (fun _ ↦ 1) (fun _ _ ↦ 80) = 80 ∧
    (vaultYieldStrip (.obs () 1) 100 1).pathPV (fun _ ↦ 1) (fun _ _ ↦ 80) = 0 ∧
    (securedRedemption (.obs () 1) 100 1).pathPV (fun _ ↦ 1) (fun _ _ ↦ 112) = 100 ∧
    (vaultYieldStrip (.obs () 1) 100 1).pathPV (fun _ ↦ 1) (fun _ _ ↦ 112) = 12 := by
  norm_num [securedRedemption, vaultYieldStrip, Contract.pathPV_pay, Payoff.eval]

/-- Borrowing 100 against collateral worth 80 leaves the same 20 shortfall that a put settles. -/
theorem insured_collateral :
    ((securedRedemption (.obs () 1) 100 1).both (.pay 1 ((Payoff.obs () 1).put 100))).pathPV
      (fun _ ↦ 9/10) (fun _ _ ↦ 80) = 90 := by
  rw [securedRedemption_add_protection _ _ _ (fun _ ↦ 9/10) (fun _ _ ↦ 80)]
  norm_num [Contract.pathPV_pay, Payoff.eval]

end MathFinLib.Examples.StructuredSettlement
