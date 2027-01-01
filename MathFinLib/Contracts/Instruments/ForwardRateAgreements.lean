/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Contracts.Instruments.FixedIncome

/-!
# Forward rate agreements settled at reset or at period end

For unit notional, the arrears-settled agreement receives the observed simple rate minus the
strike, times the accrual fraction, at period end. The advance-settled agreement pays at reset:
its amount is one less the fixed gross repayment times the observed period-end bond price.
When that bond price is the reciprocal of the observed floating gross repayment, this is
exactly the amount payable in arrears discounted to reset. No interest rate model is built
into either contract.

## Main definitions

* `fraArrears`: a rate observation at reset, settled at period end.
* `fraAdvance`: a period-end bond observation at reset, settled at reset itself.

## Main results

* `eval_fraAdvancePayoff_eq_bond_mul`: the reset payment discounts the period-end payment
  when the fixing and bond quote satisfy the single-period funding identity.

## References

* [D. Brigo and F. Mercurio, *Interest Rate Models — Theory and Practice*][BrigoMercurio2006],
  §1.4, forward rate agreements.

## Tags

forward rate agreement, settlement, simple interest, zero-coupon bond, MSC 91G30
-/

@[expose] public section

open scoped NNReal

namespace MathFinLib.Contracts

variable {ι : Type*}

/-- Unit-notional floating minus fixed interest at the period end. The reset occurs at `fixing`. -/
noncomputable def fraArrearsPayoff (rate : ι) (fixing : ℝ≥0) (δ K : ℝ) : Payoff ι :=
  .mul (.const δ) (.sub (.obs rate fixing) (.const K))

/-- Unit-notional reset settlement obtained by offsetting a fixed repayment of `1 + δK`
with one unit of cash. The bond observation is for the zero-coupon bond maturing at period end. -/
noncomputable def fraAdvancePayoff (bond : ι) (fixing : ℝ≥0) (δ K : ℝ) : Payoff ι :=
  .sub (.const 1) (.mul (.const (1 + δ * K)) (.obs bond fixing))

/-- A forward rate agreement settled in arrears on `payment`. -/
noncomputable def fraArrears (rate : ι) (fixing payment : ℝ≥0) (δ K : ℝ) : Contract ι :=
  .pay payment (fraArrearsPayoff rate fixing δ K)

/-- A forward rate agreement settled in advance at reset. `bond` is the observation for the
bond maturing at the end of the interest period, not the bank account. -/
noncomputable def fraAdvance (bond : ι) (fixing : ℝ≥0) (δ K : ℝ) : Contract ι :=
  .pay fixing (fraAdvancePayoff bond fixing δ K)

/-- The two settlements agree after discounting to reset when the period's observed floating
gross repayment buys exactly one unit of cash there. This is an identity of cash amounts, not
an assumption about the probability law of the fixing. -/
theorem eval_fraAdvancePayoff_eq_bond_mul (s : Scenario ι) (rate bond : ι) (fixing : ℝ≥0)
    (δ K : ℝ) (h : s bond fixing * (1 + δ * s rate fixing) = 1) :
    (fraAdvancePayoff bond fixing δ K).eval s =
      s bond fixing * (fraArrearsPayoff rate fixing δ K).eval s := by
  simp only [fraAdvancePayoff, fraArrearsPayoff, Payoff.eval]
  linear_combination -h

end MathFinLib.Contracts
