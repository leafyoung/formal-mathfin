/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Contracts.Instruments.OvernightAccrual
public import MathFinLib.Pricing.DynamicValue

/-!
# Valuation of overnight cashflow schedules

Discount each compounded or averaged coupon at its actual payment time. If each measured
fixing gives the growth rate of the funding account over its accrual subperiod, and contiguous
coupons pay at their accrual ends, the compounded floating leg equals the start bond less
the end bond. Changing the fixing window or paying later need not preserve that identity.

## Main results

* `Market.price_overnightLeg`: expected discounted cashflows of the stated accrual rule.
* `Market.price_overnightLeg_eq_bond_difference`: par rollover under matching conditions.
* `Market.price_overnightPayerSwap_eq_zero_iff`: par fixed rate using the actual payment dates.
* `Market.price_overnightCap_sub_floor`: value of compound cap–floor parity.

## References

* [A. Lyashenko and F. Mercurio, *Looking forward to backward-looking
  rates*][LyashenkoMercurio2019].

## Tags

overnight coupon, payment lag, funding, cap-floor parity, MSC 91G30, JEL G12
-/

@[expose] public section

open MeasureTheory ProbabilityTheory MathFinLib.Contracts
open scoped NNReal BigOperators

namespace MathFinLib.Market

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω} (M : Market ι Ω) (Q : Measure Ω)

/-- All overnight accrual rules use the market's actual payment-date deflator. -/
theorem price_overnightLeg (c : ℕ → OvernightCoupon ι) (rule : OvernightConvention) (n : ℕ) :
    M.price Q (overnightLeg c rule n) = ∫ ω, ∑ i ∈ Finset.range n,
      M.deflator (c i).payment ω * (c i).amount (scenarioAt M.asset ω) rule ∂Q := by
  simp only [Market.price_eq_integral_cashflowPV, Market.cashflowPV, pathPV_overnightLeg]

/-- The unlagged, funding-matched compounded leg is worth the start bond less the end bond.
The match is required on the observations actually read by the contract. The total deflated
cash flow is integrable by the path identity and the two endpoint integrability hypotheses.
As usual, this integral is a financial price when `Q` is a pricing measure. -/
theorem price_overnightLeg_eq_bond_difference (c : ℕ → OvernightCoupon ι) (T : ℕ → ℝ≥0) (n : ℕ)
    (hstart : ∀ i < n, (c i).accrualDate 0 = T i)
    (hend : ∀ i < n, (c i).accrualDate (c i).resets = T (i + 1))
    (hpay : ∀ i < n, (c i).payment = T (i + 1))
    (hroll : ∀ᵐ ω ∂Q, ∀ i < n, ∀ j < (c i).resets,
      1 + (c i).daycount j * M.asset ((c i).index j) ((c i).fixing j) ω =
        M.numeraire ((c i).accrualDate (j + 1)) ω / M.numeraire ((c i).accrualDate j) ω)
    (h0 : Integrable (M.deflator (T 0)) Q) (hn : Integrable (M.deflator (T n)) Q) :
    M.price Q (overnightLeg c .compounded n) =
      M.price Q (zeroCouponBond (T 0)) - M.price Q (zeroCouponBond (T n)) := by
  rw [Market.price_eq_integral_cashflowPV, M.price_zeroCouponBond, M.price_zeroCouponBond,
    ← integral_sub h0 hn]
  refine integral_congr_ae ?_
  filter_upwards [hroll] with ω hω
  exact pathPV_overnightLeg_eq_bond_difference (scenarioAt M.asset ω) c T n
    (fun t ↦ M.numeraire t ω) (fun t ↦ M.numeraire_pos t ω) hstart hend hpay hω

/-- Paying fixed and receiving compounded overnight at the same payment dates is worth the
floating leg less the fixed rate times the corresponding discounted annuity. -/
theorem price_overnightPayerSwap (c : ℕ → OvernightCoupon ι) (n : ℕ) (K : ℝ)
    (hfloat : Integrable (M.cashflowPV (overnightLeg c .compounded n)) Q)
    (hfixed : Integrable (M.cashflowPV (fixedFlows (fun i ↦ (c i).payment)
      (fun i ↦ (c i).accrual) n)) Q) :
    M.price Q (overnightLeg c (.spreadOnce (-K)) n) = M.price Q (overnightLeg c .compounded n) -
      K * M.price Q (fixedFlows (fun i ↦ (c i).payment) (fun i ↦ (c i).accrual) n) := by
  rw [Market.price_eq_integral_cashflowPV, Market.price_eq_integral_cashflowPV,
    Market.price_eq_integral_cashflowPV, ← integral_const_mul,
    ← integral_sub hfloat (hfixed.const_mul K)]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  simp only [Market.cashflowPV, pathPV_overnightLeg]
  rw [HasCashflows.pathPV_contract, pathPV_fixedFlows, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [OvernightCoupon.amount]
  ring

/-- For a positive fixed-leg annuity, the unique par fixed rate is the actual floating-leg
price divided by that annuity. Delayed settlements enter both legs at their payment dates. -/
theorem price_overnightPayerSwap_eq_zero_iff (c : ℕ → OvernightCoupon ι) (n : ℕ) (K : ℝ)
    (hfloat : Integrable (M.cashflowPV (overnightLeg c .compounded n)) Q)
    (hfixed : Integrable (M.cashflowPV (fixedFlows (fun i ↦ (c i).payment)
      (fun i ↦ (c i).accrual) n)) Q)
    (hA : 0 < M.price Q (fixedFlows (fun i ↦ (c i).payment) (fun i ↦ (c i).accrual) n)) :
    M.price Q (overnightLeg c (.spreadOnce (-K)) n) = 0 ↔
      K = M.price Q (overnightLeg c .compounded n) /
        M.price Q (fixedFlows (fun i ↦ (c i).payment) (fun i ↦ (c i).accrual) n) := by
  rw [M.price_overnightPayerSwap Q c n K hfloat hfixed, eq_div_iff hA.ne', sub_eq_zero, eq_comm]

/-- Under integrability, the price difference of a cap and floor on the same compounded rate
is the price of the compounded floating leg with the strike subtracted as a simple spread. -/
theorem price_overnightCap_sub_floor (c : ℕ → OvernightCoupon ι) (K : ℝ) (n : ℕ)
    (hcap : Integrable (M.cashflowPV (overnightCap c K n)) Q)
    (hfloor : Integrable (M.cashflowPV (overnightFloor c K n)) Q) :
    M.price Q (overnightCap c K n) - M.price Q (overnightFloor c K n) =
      M.price Q (overnightLeg c (.spreadOnce (-K)) n) :=
  (Contract.value_eq_sub_of_mk_eq Q M.deflator M.asset
    (mk_overnightCap_sub_floor c K n).symm hcap hfloor).symm

end MathFinLib.Market
