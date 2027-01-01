/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Contracts.Claim
public import MathFinLib.Contracts.Instruments.Rates

/-!
# Overnight coupon accrual and settlement

A coupon uses a finite strip of dated fixings, each with its own daycount. Accrual boundaries,
fixing dates and the payment date are separate term-sheet data. The coupon amount is per unit
notional. The compounded amount is the product of the daily growth factors less one; the simple
average convention pays the daycount-weighted sum (the weighted average times the total daycount).
A spread can be paid once on the total daycount or included inside each daily growth factor.

## Main definitions

* `OvernightCoupon`, `OvernightConvention`: the dated term sheet and accrual rule.
* `overnightLeg`, `overnightCap`, `overnightFloor`: schedules of coupons, or of options on the
  whole compounded coupon, not sums of daily options.

## Main results

* `pathPV_overnightLeg`: discounted cash flows for all accrual rules.
* `pathPV_overnightLeg_of_rollover`: when the actual fixings reproduce the funding account's
  successive gross returns, the coupon uses the account ratio over its accrual period but is
  still discounted to its actual payment date.
* `pathPV_overnightLeg_eq_bond_difference`: for contiguous periods paid at their accrual ends,
  those discounted cash flows telescope to the start bond less the end bond.
* `mk_overnightCap_sub_floor`: cap–floor parity at a common rate strike.

Dates and daycounts are supplied as data; there is no calendar or automatic lookback rule.
In particular, a funding identity on ordinary observations is not a funding identity on shifted
observations with different weights or fixings. The model-side distributional reduction for
backward-looking caplets is in `Models/Rates/OvernightCompounding.lean`.

## References

* [A. Lyashenko and F. Mercurio, *Looking forward to backward-looking rates*][LyashenkoMercurio2019]
* [S. Willems, *SABR smiles for RFR caplets*][Willems2020], §3

## Tags

overnight rate, compounded coupon, payment lag, cap-floor parity, MSC 91G30, JEL G12
-/

@[expose] public section

open scoped NNReal BigOperators

namespace MathFinLib.Contracts

variable {ι : Type*}

/-- Dated overnight coupon terms. For `j < resets`, the rate `index j` observed at `fixing j`
receives weight `daycount j` for the subperiod from `accrualDate j` to `accrualDate (j + 1)`.
The coupon is settled once, at `payment`. -/
structure OvernightCoupon (ι : Type*) where
  /-- Number of accrual subperiods. -/
  resets : ℕ
  /-- The overnight rate read for each subperiod. -/
  index : ℕ → ι
  /-- Accrual boundaries, including the last boundary `accrualDate resets`. -/
  accrualDate : ℕ → ℝ≥0
  /-- Observation date for each subperiod's rate. -/
  fixing : ℕ → ℝ≥0
  /-- Year-fraction weight applied to each observation. -/
  daycount : ℕ → ℝ
  /-- The date at which the coupon amount is paid. -/
  payment : ℝ≥0

/-- How the strip of overnight fixings and any spread accrue into a single coupon. -/
inductive OvernightConvention where
  /-- Geometrically compound the overnight fixings. -/
  | compounded
  /-- Use the daycount-weighted arithmetic average rate, applied to the total daycount. -/
  | simpleAverage
  /-- Compound the rates only; add simple spread accrued on the total daycount. -/
  | spreadOnce (spread : ℝ)
  /-- Add the spread to each fixing before forming the daily growth factor. -/
  | spreadDaily (spread : ℝ)

/-- Total daycount for the coupon. -/
noncomputable def OvernightCoupon.accrual (c : OvernightCoupon ι) : ℝ :=
  ∑ j ∈ Finset.range c.resets, c.daycount j

/-- The gross growth payoff for a prefix of the coupon's resets, with spread inside each factor. -/
noncomputable def OvernightCoupon.growthPayoff (c : OvernightCoupon ι) (spread : ℝ) : ℕ → Payoff ι
  | 0 => .const 1
  | j + 1 => .mul (c.growthPayoff spread j)
      (.add (.const 1) (.mul (.const (c.daycount j)) (.add (.obs (c.index j) (c.fixing j))
        (.const spread))))

/-- The daycount-weighted sum payoff for a prefix of the coupon's resets. -/
noncomputable def OvernightCoupon.simplePayoff (c : OvernightCoupon ι) : ℕ → Payoff ι
  | 0 => .const 0
  | j + 1 => .add (c.simplePayoff j) (.mul (.const (c.daycount j)) (.obs (c.index j) (c.fixing j)))

/-- The coupon payoff before discounting, expressed in the contract language. -/
noncomputable def overnightPayoff (c : OvernightCoupon ι) : OvernightConvention → Payoff ι
  | .compounded => .sub (c.growthPayoff 0 c.resets) (.const 1)
  | .simpleAverage => c.simplePayoff c.resets
  | .spreadOnce spread => .add (.sub (c.growthPayoff 0 c.resets) (.const 1))
      (.const (c.accrual * spread))
  | .spreadDaily spread => .sub (c.growthPayoff spread c.resets) (.const 1)

/-- The realized, undiscounted coupon amount on the given scenario. -/
noncomputable def OvernightCoupon.amount (c : OvernightCoupon ι) (s : Scenario ι) :
    OvernightConvention → ℝ
  | .compounded =>
      (∏ j ∈ Finset.range c.resets, (1 + c.daycount j * s (c.index j) (c.fixing j))) - 1
  | .simpleAverage => ∑ j ∈ Finset.range c.resets, c.daycount j * s (c.index j) (c.fixing j)
  | .spreadOnce spread =>
      (∏ j ∈ Finset.range c.resets, (1 + c.daycount j * s (c.index j) (c.fixing j))) - 1 +
        c.accrual * spread
  | .spreadDaily spread =>
      (∏ j ∈ Finset.range c.resets, (1 + c.daycount j * (s (c.index j) (c.fixing j) + spread))) - 1

private theorem eval_growthPayoff (c : OvernightCoupon ι) (s : Scenario ι) (spread : ℝ)
    (n : ℕ) : (c.growthPayoff spread n).eval s =
      ∏ j ∈ Finset.range n, (1 + c.daycount j * (s (c.index j) (c.fixing j) + spread)) := by
  induction n with
  | zero => simp [OvernightCoupon.growthPayoff, Payoff.eval]
  | succ n ih => simp [OvernightCoupon.growthPayoff, Payoff.eval, Finset.prod_range_succ, ih]

private theorem eval_simplePayoff (c : OvernightCoupon ι) (s : Scenario ι) (n : ℕ) :
    (c.simplePayoff n).eval s =
      ∑ j ∈ Finset.range n, c.daycount j * s (c.index j) (c.fixing j) := by
  induction n with
  | zero => simp [OvernightCoupon.simplePayoff, Payoff.eval]
  | succ n ih => simp [OvernightCoupon.simplePayoff, Payoff.eval, Finset.sum_range_succ, ih]

/-- The payoff expression evaluates to the amount for the stated accrual rule. -/
@[simp] theorem eval_overnightPayoff (c : OvernightCoupon ι) (s : Scenario ι)
    (rule : OvernightConvention) : (overnightPayoff c rule).eval s = c.amount s rule := by
  cases rule <;> simp [overnightPayoff, OvernightCoupon.amount, Payoff.eval,
    eval_growthPayoff, eval_simplePayoff]

/-- Pays the first `n` overnight coupons, each at its own payment date. -/
noncomputable def overnightLeg (c : ℕ → OvernightCoupon ι) (rule : OvernightConvention)
    (n : ℕ) : Contract ι :=
  payFlows (fun i ↦ (c i).payment) (fun i ↦ overnightPayoff (c i) rule) n

/-- Receives each compounded coupon's excess over `accrual * K`, floored at zero. -/
noncomputable def overnightCap (c : ℕ → OvernightCoupon ι) (K : ℝ) (n : ℕ) : Contract ι :=
  payFlows (fun i ↦ (c i).payment)
    (fun i ↦ (overnightPayoff (c i) .compounded).call ((c i).accrual * K)) n

/-- Receives each compounded coupon's shortfall below `accrual * K`, floored at zero. -/
noncomputable def overnightFloor (c : ℕ → OvernightCoupon ι) (K : ℝ) (n : ℕ) : Contract ι :=
  payFlows (fun i ↦ (c i).payment)
    (fun i ↦ (overnightPayoff (c i) .compounded).put ((c i).accrual * K)) n

/-- One cash-flow interpretation for every overnight accrual convention. -/
theorem pathPV_overnightLeg (D : ℝ≥0 → ℝ) (s : Scenario ι) (c : ℕ → OvernightCoupon ι)
    (rule : OvernightConvention) (n : ℕ) :
    HasCashflows.pathPV D s (overnightLeg c rule n) =
      ∑ i ∈ Finset.range n, D (c i).payment * (c i).amount s rule := by
  simp [overnightLeg, pathPV_payFlows]

/-- Cap less floor on the same compounded coupon is the floating leg less a simple fixed
rate on each coupon's total daycount. This is static parity, independent of the model. -/
theorem mk_overnightCap_sub_floor (c : ℕ → OvernightCoupon ι) (K : ℝ) (n : ℕ) :
    Contract.Static.mk (overnightCap c K n) - Contract.Static.mk (overnightFloor c K n) =
      Contract.Static.mk (overnightLeg c (.spreadOnce (-K)) n) := by
  rw [overnightCap, overnightFloor, ← mk_payFlows_sub, overnightLeg]
  refine Contract.Static.mk_eq_mk.2 (payFlows_equiv_of_eval_eq _ n fun i _ s ↦ ?_)
  rw [Payoff.eval, Payoff.eval_call_sub_put, eval_overnightPayoff, eval_overnightPayoff]
  simp [OvernightCoupon.amount, mul_neg, sub_eq_add_neg]

/-- When each actual fixing gives the account return over its own accrual subperiod, the
compounded coupon is the funding-account growth over the whole period less principal. -/
theorem OvernightCoupon.amount_compounded_of_rollover (c : OvernightCoupon ι) (s : Scenario ι)
    (N : ℝ≥0 → ℝ) (hN : ∀ t, 0 < N t)
    (hroll : ∀ j < c.resets, 1 + c.daycount j * s (c.index j) (c.fixing j) =
      N (c.accrualDate (j + 1)) / N (c.accrualDate j)) :
    c.amount s .compounded = N (c.accrualDate c.resets) / N (c.accrualDate 0) - 1 := by
  have hprod (k : ℕ) (hk : k ≤ c.resets) :
      (∏ j ∈ Finset.range k, (1 + c.daycount j * s (c.index j) (c.fixing j))) =
        N (c.accrualDate k) / N (c.accrualDate 0) := by
    induction k with
    | zero => simp [(hN (c.accrualDate 0)).ne']
    | succ k ih =>
      have hlt : k < c.resets := Nat.lt_of_succ_le hk
      rw [Finset.prod_range_succ, ih hlt.le, hroll k hlt]
      field_simp [(hN (c.accrualDate k)).ne', (hN (c.accrualDate 0)).ne']
  simp only [OvernightCoupon.amount, hprod c.resets le_rfl]

/-- The funding match determines the coupon amount, not the timing of its discount factor. -/
theorem pathPV_overnightLeg_of_rollover (s : Scenario ι) (c : ℕ → OvernightCoupon ι) (n : ℕ)
    (N : ℝ≥0 → ℝ) (hN : ∀ t, 0 < N t)
    (hroll : ∀ i < n, ∀ j < (c i).resets,
      1 + (c i).daycount j * s ((c i).index j) ((c i).fixing j) =
        N ((c i).accrualDate (j + 1)) / N ((c i).accrualDate j)) :
    HasCashflows.pathPV (fun t ↦ N 0 / N t) s (overnightLeg c .compounded n) =
      ∑ i ∈ Finset.range n, N 0 / N (c i).payment *
        (N ((c i).accrualDate (c i).resets) / N ((c i).accrualDate 0) - 1) := by
  rw [pathPV_overnightLeg]
  exact Finset.sum_congr rfl fun i hi ↦ by
    rw [(c i).amount_compounded_of_rollover s N hN (hroll i (Finset.mem_range.1 hi))]

/-- For contiguous, end-paid, funding-matched coupons, the compounded floating leg has the
same discounted cash flows in total as a long start bond and a short end bond. -/
theorem pathPV_overnightLeg_eq_bond_difference (s : Scenario ι) (c : ℕ → OvernightCoupon ι)
    (T : ℕ → ℝ≥0) (n : ℕ) (N : ℝ≥0 → ℝ) (hN : ∀ t, 0 < N t)
    (hstart : ∀ i < n, (c i).accrualDate 0 = T i)
    (hend : ∀ i < n, (c i).accrualDate (c i).resets = T (i + 1))
    (hpay : ∀ i < n, (c i).payment = T (i + 1))
    (hroll : ∀ i < n, ∀ j < (c i).resets,
      1 + (c i).daycount j * s ((c i).index j) ((c i).fixing j) =
        N ((c i).accrualDate (j + 1)) / N ((c i).accrualDate j)) :
    HasCashflows.pathPV (fun t ↦ N 0 / N t) s (overnightLeg c .compounded n) =
      N 0 / N (T 0) - N 0 / N (T n) := by
  rw [pathPV_overnightLeg_of_rollover s c n N hN hroll,
    ← Finset.sum_range_sub' (fun i ↦ N 0 / N (T i)) n]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' := Finset.mem_range.1 hi
  rw [hstart i hi', hend i hi', hpay i hi']
  field_simp [(hN (T i)).ne', (hN (T (i + 1))).ne']

end MathFinLib.Contracts
