/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Contracts.Instruments.FixedIncome

/-!
# CPI swaps and year-on-year inflation options

The zero-coupon swap receives a known-base CPI ratio and pays the growth factor implied by an
annual fixed quote. Its quote tenor in whole years is separate from the fixing and cash settlement
dates. A year-on-year option instead reads the **gross year-on-year growth** as an observable at
each fixing. It does not divide by a second, possibly stochastic CPI observation. All cash flows
are per unit notional, with no calendar or publication-lag convention beyond the supplied dates.

## Main definitions

* `InflationFixing`: an observation and a payment date at or after it.
* `zeroCouponCPISwap`: receive indexed growth, pay fixed compounded growth in one net settlement.
* `yoyInflationCap`, `yoyInflationFloor`: strips of options on observed year-on-year gross growth.

## Main results

* `cashflows_zeroCouponCPISwap`, `cashflows_yoyInflationCap`, `cashflows_yoyInflationFloor`:
  the payment times and realized amounts.
* `mk_yoyInflationCap_sub_floor`: static cap–floor parity on the observed growth schedule.

## References

* [R. Jarrow and Y. Yildirim, *Pricing Treasury Inflation Protected Securities and Related
  Derivatives using an HJM Model*][JarrowYildirim2003].
* [H. Dam, A. Macrina, D. Skovmand and D. Sloth, *Rational Models for Inflation-Linked
  Derivatives*][DamMacrinaSkovmandSloth2020].

## Tags

CPI, zero-coupon inflation swap, year-on-year inflation, cap-floor parity, MSC 91G30, JEL E31
-/

@[expose] public section

open scoped NNReal

namespace MathFinLib.Contracts

variable {ι : Type*}

/-- An indexed fixing and its cash settlement. The quotation is available by settlement. -/
structure InflationFixing (ι : Type*) where
  /-- The index of the quoted observation in the scenario. -/
  index : ι
  /-- The date when that quotation is available. -/
  fixing : ℝ≥0
  /-- The payment date. -/
  payment : ℝ≥0
  /-- The payment does not anticipate the fixing. -/
  fixing_le_payment : fixing ≤ payment

/-- The quoted CPI level or gross growth, as assigned by the contract using this fixing. -/
def InflationFixing.observation (c : InflationFixing ι) : Payoff ι := .obs c.index c.fixing

/-- Receive the fixing's CPI level divided by the known positive base CPI, and pay the fixed
factor `(1 + K)^years` for an annual quote `K`. The subtraction of principal in each of the two
legs cancels, so only the difference of the growth factors is settled. -/
noncomputable def zeroCouponCPISwap (c : InflationFixing ι) (base : {b : ℝ // 0 < b})
    (years : ℕ) (K : ℝ) : Contract ι :=
  .pay c.payment (.sub (.mul c.observation (.const ((base : ℝ)⁻¹))) (.const ((1 + K) ^ years)))

/-- Each caplet receives the excess of the observed gross year-on-year growth over `1 + K`, if
positive. `K` is a net annual inflation strike, and the observed growth already includes one. -/
noncomputable def yoyInflationCap (c : ℕ → InflationFixing ι) (K : ℝ) (n : ℕ) : Contract ι :=
  payFlows (fun i ↦ (c i).payment) (fun i ↦ (c i).observation.call (1 + K)) n

/-- Each floorlet receives any shortfall in observed gross year-on-year growth relative to `1 + K`.
At strike zero it pays for deflation, not for an unchanged CPI. -/
noncomputable def yoyInflationFloor (c : ℕ → InflationFixing ι) (K : ℝ) (n : ℕ) : Contract ι :=
  payFlows (fun i ↦ (c i).payment) (fun i ↦ (c i).observation.put (1 + K)) n

/-- The swapped amount compares base-indexed CPI to the compounded annual quotation. -/
theorem cashflows_zeroCouponCPISwap (s : Scenario ι) (c : InflationFixing ι)
    (base : {b : ℝ // 0 < b}) (years : ℕ) (K : ℝ) :
    (zeroCouponCPISwap c base years K).cashflows s =
      [(c.payment, s c.index c.fixing / (base : ℝ) - (1 + K) ^ years)] := by
  simp only [zeroCouponCPISwap, Contract.cashflows, Payoff.eval, InflationFixing.observation,
    div_eq_mul_inv]

/-- The cap is a schedule of positive excess growth, with separate fixing and payment dates. -/
theorem cashflows_yoyInflationCap (s : Scenario ι) (c : ℕ → InflationFixing ι) (K : ℝ) (n : ℕ) :
    (yoyInflationCap c K n).cashflows s = (List.range n).map fun i ↦
      ((c i).payment, max (s (c i).index (c i).fixing - (1 + K)) 0) := by
  simp only [yoyInflationCap, cashflows_payFlows, Payoff.eval, InflationFixing.observation]

/-- The floor is a schedule of positive growth shortfalls at those same payment dates. -/
theorem cashflows_yoyInflationFloor (s : Scenario ι) (c : ℕ → InflationFixing ι) (K : ℝ) (n : ℕ) :
    (yoyInflationFloor c K n).cashflows s = (List.range n).map fun i ↦
      ((c i).payment, max ((1 + K) - s (c i).index (c i).fixing) 0) := by
  simp only [yoyInflationFloor, cashflows_payFlows, Payoff.eval, InflationFixing.observation]

/-- Cap less floor at a common strike is the schedule of signed growth spreads. -/
theorem mk_yoyInflationCap_sub_floor (c : ℕ → InflationFixing ι) (K : ℝ) (n : ℕ) :
    Contract.Static.mk (yoyInflationCap c K n) - Contract.Static.mk (yoyInflationFloor c K n) =
      Contract.Static.mk (payFlows (fun i ↦ (c i).payment)
        (fun i ↦ (c i).observation.sub (.const (1 + K))) n) := by
  rw [yoyInflationCap, yoyInflationFloor, ← mk_payFlows_sub]
  exact Contract.Static.mk_eq_mk.2 (payFlows_equiv_of_eval_eq _ n fun i _ s ↦
    Payoff.eval_call_sub_put s (c i).observation (1 + K))

end MathFinLib.Contracts
