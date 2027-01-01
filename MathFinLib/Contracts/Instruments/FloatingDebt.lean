/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Contracts.Instruments.FixedIncome

/-!
# Floating-rate debt

A note fixes its coupon at the start of each accrual period and pays it at the end. The coupon
uses the outstanding principal *before* the scheduled repayment. The principal paid at each
settlement is the decrease in balance: the last decrease takes the balance to zero and is the
redemption, not an additional payment alongside redemption. This schedule covers bullet and
amortizing notes, but not default, prepayment, or a fixing/payment lag beyond the accrual dates.

The plain note pays the observed rate plus a spread. The inverse floater pays a fixed rate less a
nonnegative multiple of the observed rate, floored at zero, and returns the same scheduled
principal. Its floor applies to the coupon, not to the total payment.

## Main definitions

* `FloatingDebtSchedule`: accrual dates, year fractions and contractual principal balances.
* `floatingRateNote`, `inverseFloatingRateNote`: the two coupon rules on the debt schedule.

## Main results

* `floatingRateNote_equiv_coupon_principal`: the note splits into its reset coupons and fixed
  paydowns.
* `FloatingDebtSchedule.last_principalPayment`: the final paydown is the remaining principal.

## References

* [D. Brigo and F. Mercurio, *Interest Rate Models — Theory and Practice*][BrigoMercurio2006],
  §1.5 for simply compounded rates.
* [F. Fabozzi, *Bond Markets, Analysis and Strategies*][FabozziBMAS], floating-rate securities.

## Tags

floating-rate note, inverse floater, coupon, amortization, principal, MSC 91G30, JEL G12
-/

@[expose] public section

open scoped NNReal

namespace MathFinLib.Contracts

/-- Deterministic terms of scheduled floating-rate debt. At `date i` the issuer has just paid
any principal due there, leaving `outstanding i` outstanding for the next accrual period. -/
structure FloatingDebtSchedule where
  /-- The number of accrual periods. -/
  periods : ℕ
  /-- The reset at `i` and its settlement at `i + 1`. -/
  date : ℕ → ℝ≥0
  /-- The contractual year fraction of each period. -/
  accrual : ℕ → ℝ
  /-- Principal outstanding just after each date. -/
  outstanding : ℕ → ℝ
  date_lt : ∀ i < periods, date i < date (i + 1)
  accrual_pos : ∀ i < periods, 0 < accrual i
  outstanding_le : ∀ i < periods, outstanding (i + 1) ≤ outstanding i
  outstanding_final : outstanding periods = 0

namespace FloatingDebtSchedule

/-- Dates are ordered across the active schedule, including the last settlement. -/
theorem date_mono (S : FloatingDebtSchedule) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ S.periods) :
    S.date i ≤ S.date j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih => exact (ih (by omega)).trans (S.date_lt j (by omega)).le

/-- The contractual principal repaid at the end of period `i`. -/
noncomputable def principalPayment (S : FloatingDebtSchedule) (i : ℕ) : ℝ :=
  S.outstanding i - S.outstanding (i + 1)

/-- The scheduled principal payment is nonnegative in each active period. -/
theorem principalPayment_nonneg (S : FloatingDebtSchedule) {i : ℕ} (hi : i < S.periods) :
    0 ≤ S.principalPayment i := sub_nonneg.mpr (S.outstanding_le i hi)

/-- The final principal payment is exactly the balance used for the last coupon. -/
theorem last_principalPayment (S : FloatingDebtSchedule) {i : ℕ} (hi : i + 1 = S.periods) :
    S.principalPayment i = S.outstanding i := by
  simp [principalPayment, hi, S.outstanding_final]

end FloatingDebtSchedule

variable {ι : Type*}

/-- Interest over one period: opening balance times year fraction times the rate plus spread. -/
noncomputable def floatingRateCoupon (S : FloatingDebtSchedule) (index : ℕ → ι)
    (spread : ℝ) (i : ℕ) : Payoff ι :=
  .mul (.const (S.outstanding i * S.accrual i)) (.add (.obs (index i) (S.date i)) (.const spread))

/-- The floating-rate note's payment combines the coupon with the scheduled principal decrease. -/
noncomputable def floatingRatePayment (S : FloatingDebtSchedule) (index : ℕ → ι)
    (spread : ℝ) (i : ℕ) : Payoff ι :=
  .add (floatingRateCoupon S index spread i) (.const (S.principalPayment i))

/-- A floating-rate note, with coupons set in advance and paid in arrears with the paydowns. -/
noncomputable def floatingRateNote (S : FloatingDebtSchedule) (index : ℕ → ι)
    (spread : ℝ) : Contract ι :=
  payFlows (fun i ↦ S.date (i + 1)) (floatingRatePayment S index spread) S.periods

/-- The coupon reads only the reset date; the scheduled repayment reads no observation. -/
@[simp] theorem obsList_floatingRatePayment (S : FloatingDebtSchedule) (index : ℕ → ι)
    (spread : ℝ) (i : ℕ) :
    (floatingRatePayment S index spread i).obsList = [(index i, S.date i)] := by
  simp [floatingRatePayment, floatingRateCoupon, Payoff.obsList]

/-- The coupon and scheduled principal legs separately recover the same pathwise value. -/
theorem floatingRateNote_equiv_coupon_principal (S : FloatingDebtSchedule) (index : ℕ → ι)
    (spread : ℝ) :
    floatingRateNote S index spread ≈
      (payFlows (fun i ↦ S.date (i + 1)) (floatingRateCoupon S index spread) S.periods).both
        (fixedFlows (fun i ↦ S.date (i + 1)) S.principalPayment S.periods) :=
  fun D s ↦ (payFlows_add_equiv _ _ _ _ D s).symm

/-- The inverse coupon has rate `max (fixedRate − gearing · fixing) 0`; principal is not floored. -/
noncomputable def inverseFloatingRatePayment (S : FloatingDebtSchedule) (index : ℕ → ι)
    (fixedRate : ℝ) (gearing : ℝ≥0) (i : ℕ) : Payoff ι :=
  .add (.mul (.const (S.outstanding i * S.accrual i))
    (.max (.sub (.const fixedRate) (.mul (.const gearing) (.obs (index i) (S.date i)))) (.const 0)))
    (.const (S.principalPayment i))

/-- A zero-floored inverse floater with the scheduled principal leg of a floating-rate note. -/
noncomputable def inverseFloatingRateNote (S : FloatingDebtSchedule) (index : ℕ → ι)
    (fixedRate : ℝ) (gearing : ℝ≥0) : Contract ι :=
  payFlows (fun i ↦ S.date (i + 1)) (inverseFloatingRatePayment S index fixedRate gearing) S.periods

/-- The inverse coupon reads the period's fixing, not the eventual payment-date rate. -/
@[simp] theorem obsList_inverseFloatingRatePayment (S : FloatingDebtSchedule) (index : ℕ → ι)
    (fixedRate : ℝ) (gearing : ℝ≥0) (i : ℕ) :
    (inverseFloatingRatePayment S index fixedRate gearing i).obsList = [(index i, S.date i)] := by
  simp [inverseFloatingRatePayment, Payoff.obsList]

end MathFinLib.Contracts
