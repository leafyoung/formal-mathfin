/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Contracts.Instruments.FixedIncome

/-!
# Physical exercise into a payment stream

On exercise the holder pays the strike on the election date and receives the underlying
contract's payments from that date onward. Lapse pays nothing. The exercise leg records the
strike and the underlying stream; the election interpreter supplies the date cutoff, so it
cannot assign a payment made before exercise to the buyer.

## Main definitions

* `buyCashflowsAt`: the exercise leg of a physically settled option on a contract.
* `buyCouponBondAt`: the exercise leg of a physically settled option on a fixed coupon schedule.

## References

* [D. Brigo and F. Mercurio, *Interest Rate Models --- Theory and Practice*][BrigoMercurio2006],
  section 3.3.

## Tags

cashflow purchase, physical settlement, coupon bond option, compound option, MSC 91G20
-/

@[expose] public section

open scoped NNReal

namespace MathFinLib.Contracts

variable {ι : Type*}

/-- The contract delivered on exercise, together with payment of strike `K` by the buyer
on the election date `t`. Use the cum-dividend cutoff when interpreting this exercise leg. -/
noncomputable def buyCashflowsAt (t : ℝ≥0) (K : ℝ) (underlying : Contract ι) : Contract ι :=
  underlying.both (.pay t (.const (-K)))

/-- The exercise leg of an option on coupons and redemption specified by a finite fixed schedule.
Coupons dated at exercise are delivered; earlier coupons are excluded by the election cutoff. -/
noncomputable def buyCouponBondAt (t : ℝ≥0) (K : ℝ) (dates : ℕ → ℝ≥0) (amounts : ℕ → ℝ)
    (n : ℕ) : Contract ι :=
  buyCashflowsAt t K (fixedFlows dates amounts n)

end MathFinLib.Contracts
