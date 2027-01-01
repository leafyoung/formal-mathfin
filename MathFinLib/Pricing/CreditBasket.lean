/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Contracts.Instruments.CreditBasket
public import MathFinLib.Pricing.DynamicValue

/-!
# Pricing basket cutoff digitals and kth-to-default swaps

Price a basket digital using the terminal basket tail, weighted state by state by the
maturity deflator. The swap uses a different strip: each grid period prices the event
that the basket crosses its cutoff during that period and subtracts the coupon on the
surviving paths. Both amounts use the deflator to the period end. This does not determine
a joint law from marginal default probabilities, nor does it replace a stochastic deflator
with an unconditional discount curve.

## Main results

* `Market.price_basketDefaultDigital`: discounted terminal basket-tail price.
* `Market.price_kthDefaultSwap`: the protection-minus-premium strip in `Market.price`,
  with the deflated grid amounts integrable under the stated assumptions.

## References

* [D. Lando, *Credit Risk Modeling*][Lando2004], ch. 5.

## Tags

credit baskets, default count, market pricing, credit digitals, MSC 91G40, JEL G33
-/

@[expose] public section

open MeasureTheory MathFinLib.Contracts
open scoped NNReal BigOperators

namespace MathFinLib.Market

variable {ι Ω : Type*} [MeasurableSpace Ω] (M : Market ι Ω) {Q : Measure Ω}

/-- The basket-tail event is measurable from the market observations. -/
theorem measurableSet_basketDefault (names : Finset ι) (k : ℕ) (u : ℝ≥0) :
    MeasurableSet {ω | k ≤ CreditBasket.defaultCount names (scenarioAt M.asset ω) u} := by
  have h := (CreditBasket.countPayoff names u).measurable_eval M.asset M.measurable_asset
  have he : MeasurableSet {ω | (k : ℝ) ≤ (CreditBasket.countPayoff names u).eval
      (scenarioAt M.asset ω)} := measurableSet_le measurable_const h
  simpa only [CreditBasket.eval_countPayoff, Nat.cast_le] using he

private theorem integrable_discountedBasketHit (names : Finset ι) (k : ℕ) (u v : ℝ≥0)
    (hD : Integrable (M.deflator v) Q) : Integrable (fun ω ↦
      M.deflator v ω * (CreditBasket.hit names k u).eval (scenarioAt M.asset ω)) Q := by
  refine (hD.indicator (M.measurableSet_basketDefault names k u)).congr (.of_forall fun ω ↦ ?_)
  by_cases h : k ≤ CreditBasket.defaultCount names (scenarioAt M.asset ω) u <;> simp [h]

/-- The terminal digital has an integrable deflated payment if the maturity deflator is
integrable. -/
theorem integrable_basketDefaultDigital (names : Finset ι) (k : ℕ) (T : ℝ≥0)
    (hD : Integrable (M.deflator T) Q) :
    Integrable (M.cashflowPV (CreditBasket.digital names k T)) Q := by
  change Integrable (fun ω ↦ (CreditBasket.digital names k T).pathPV
    (fun t ↦ M.deflator t ω) (scenarioAt M.asset ω)) Q
  simp only [CreditBasket.digital, Contract.pathPV_pay]
  exact M.integrable_discountedBasketHit names k T T hD

/-- Valuation of the terminal count event under the supplied law. Its interpretation as a
price uses a pricing measure and `integrable_basketDefaultDigital`. -/
theorem price_basketDefaultDigital (names : Finset ι) (k : ℕ) (T : ℝ≥0) :
    M.price Q (CreditBasket.digital names k T) = ∫ ω,
      (if k ≤ CreditBasket.defaultCount names (scenarioAt M.asset ω) T
        then M.deflator T ω else 0) ∂Q := by
  rw [CreditBasket.digital, price_contract, Contract.value_pay]
  simp only [CreditBasket.eval_hit, mul_ite, mul_one, mul_zero]

private theorem integrable_discountedBasketNetAmount (c : KthDefaultSwap ι) (j : ℕ)
    (hD : Integrable (M.deflator (c.date (j + 1))) Q) :
    Integrable (fun ω ↦ M.deflator (c.date (j + 1)) ω *
      (c.netAmount j).eval (scenarioAt M.asset ω)) Q := by
  have hnext := M.integrable_discountedBasketHit c.names c.rank (c.date (j + 1)) _ hD
  have hprev := M.integrable_discountedBasketHit c.names c.rank (c.date j) _ hD
  have hp := (hnext.sub hprev).const_mul c.protection
  have hc := (hD.sub hnext).const_mul (c.spread * ((c.date (j + 1) : ℝ) - c.date j))
  refine (hp.sub hc).congr (.of_forall fun ω ↦ ?_)
  simp only [Pi.sub_apply, KthDefaultSwap.netAmount, creditProtectionAmount, creditPremiumAmount,
    Payoff.eval]
  ring

/-- Integrability of the deflator at the scheduled settlement dates suffices for the swap. -/
theorem integrable_kthDefaultSwap (c : KthDefaultSwap ι)
    (hD : ∀ j < c.periods, Integrable (M.deflator (c.date (j + 1))) Q) :
    Integrable (M.cashflowPV c.buyer) Q := by
  change Integrable (fun ω ↦ c.buyer.pathPV
    (fun t ↦ M.deflator t ω) (scenarioAt M.asset ω)) Q
  exact Contract.integrable_pathPV_payFlows Q M.deflator M.asset (fun j ↦ c.date (j + 1))
      c.netAmount c.periods (fun j hj ↦ M.integrable_discountedBasketNetAmount c j (hD j hj))

/-- The price is a strip of discounted crossing receipts and survival coupon outlays. Each
crossing event is tested against both endpoints even if several names default in that period.
Only the deflator at the actual settlement date multiplies that period's net payment. -/
theorem price_kthDefaultSwap (c : KthDefaultSwap ι)
    (hD : ∀ j < c.periods, Integrable (M.deflator (c.date (j + 1))) Q)
    (hs : ∀ ω, Monotone (CreditBasket.defaultCount c.names (scenarioAt M.asset ω))) :
    M.price Q c.buyer = ∑ j ∈ Finset.range c.periods, ∫ ω,
      M.deflator (c.date (j + 1)) ω *
        ((if CreditBasket.defaultCount c.names (scenarioAt M.asset ω) (c.date j) < c.rank ∧
            c.rank ≤ CreditBasket.defaultCount c.names (scenarioAt M.asset ω) (c.date (j + 1))
          then c.protection else 0) -
        (if CreditBasket.defaultCount c.names (scenarioAt M.asset ω) (c.date (j + 1)) < c.rank
          then c.spread * ((c.date (j + 1) : ℝ) - c.date j) else 0)) ∂Q := by
  rw [KthDefaultSwap.buyer, price_contract, Contract.value_payFlows Q M.deflator M.asset _ _ _
    (fun j hj ↦ M.integrable_discountedBasketNetAmount c j (hD j hj))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Contract.value_pay]
  exact integral_congr_ae (.of_forall fun ω ↦ congrArg (M.deflator (c.date (j + 1)) ω * ·)
    (c.eval_netAmount (scenarioAt M.asset ω) j (hs ω)))

end MathFinLib.Market
