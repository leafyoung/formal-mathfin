/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Contracts.Core

/-!
# Minimum offtake and conversion tolling

The take-or-pay invoice pays for metered physical volume plus a mandatory cash shortfall. The
meter is not an exercise choice; the top-up grants no extra delivery and there is no make-up bank.
The conversion right can be declined after both commodity quotes are known.

## Main definitions

* `MinimumOfftake.contract`: the metered purchase and the shortfall top-up.
* `ConversionTolling.contract`: a cash-settled right to one unit of fuel conversion.

## Main results

* `MinimumOfftake.pathPV_contract`, `ConversionTolling.pathPV_contract`: discounted cashflows.

## References

* [P. Bilokon, *The Contract Is Not the Model*][Bilokon2026], contract/model separation.
* [E. Kirk, *Correlation in the energy markets*][Kirk1995], energy spread options.

## Tags

take-or-pay, delivery floor, fuel conversion, tolling, spread option, MSC 91G20, JEL G13
-/

@[expose] public section

open scoped NNReal

namespace MathFinLib.Contracts

variable {ι : Type*}

/-- One delivery period, invoiced after or at the meter reading. -/
structure MinimumOfftake (ι : Type*) where
  /-- The observation that records the delivered quantity. The meter need not be traded. -/
  meter : ι
  /-- The date on which delivered quantity is measured. -/
  fixing : ℝ≥0
  /-- The common settlement date of the metered purchase and the shortfall charge. -/
  payment : ℝ≥0
  fixing_le_payment : fixing ≤ payment
  /-- The minimum quantity the buyer must pay for. -/
  minimum : ℝ≥0
  /-- Cash charged per unit of delivered or untaken minimum quantity. -/
  unitPrice : ℝ≥0

/-- Cash received for the nonnegative volume physically delivered as recorded by the meter. -/
def MinimumOfftake.meteredPurchase (p : MinimumOfftake ι) : Contract ι :=
  .scale p.unitPrice (.pay p.payment (.obs p.meter p.fixing))

/-- Cash due for the untaken part of the floor, with no exercise or make-up right. -/
def MinimumOfftake.shortfallTopUp (p : MinimumOfftake ι) : Contract ι :=
  .scale p.unitPrice (.pay p.payment ((Payoff.obs p.meter p.fixing).put p.minimum))

/-- Seller's full invoice; both legs use the same fixed unit price and settlement date. -/
def MinimumOfftake.contract (p : MinimumOfftake ι) : Contract ι :=
  .both p.meteredPurchase p.shortfallTopUp

/-- The two cash legs charge for the greater of metered volume and the minimum. -/
theorem MinimumOfftake.pathPV_contract (p : MinimumOfftake ι) (D : ℝ≥0 → ℝ) (s : Scenario ι) :
    p.contract.pathPV D s =
      D p.payment * ((p.unitPrice : ℝ) * max (s p.meter p.fixing) p.minimum) := by
  simp only [MinimumOfftake.contract, MinimumOfftake.meteredPurchase, MinimumOfftake.shortfallTopUp,
    Contract.pathPV_both, Contract.pathPV_scale, Contract.pathPV_pay, Payoff.put, Payoff.eval]
  rcases le_total (s p.meter p.fixing) (p.minimum : ℝ) with h | h
  · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right h]
    ring
  · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left h]
    ring

/-- One unit of input fuel can be converted into `ratio` units of a distinct output commodity. -/
structure ConversionTolling (ι : Type*) where
  /-- The commodity supplying the feedstock. -/
  input : ι
  /-- The commodity produced by conversion. -/
  output : ι
  output_ne_input : output ≠ input
  /-- Units of output produced per unit of input. -/
  ratio : {x : ℝ // 0 < x}
  /-- The date on which both commodity quotes determine whether to convert. -/
  decision : ℝ≥0
  /-- The settlement date of the margin net of the exercise fee. -/
  payment : ℝ≥0
  decision_le_payment : decision ≤ payment

/-- The margin per unit of input fuel, before the conversion fee. -/
def ConversionTolling.grossMargin (p : ConversionTolling ι) : Payoff ι :=
  .sub (.mul (.const p.ratio) (.obs p.output p.decision)) (.obs p.input p.decision)

/-- Exercise is beneficial only when the observed gross margin exceeds the fee. -/
def ConversionTolling.contract (p : ConversionTolling ι) (fee : ℝ) : Contract ι :=
  .pay p.payment (p.grossMargin.call fee)

/-- The exercise-date margin, if positive net of fees, is discounted from settlement. -/
theorem ConversionTolling.pathPV_contract (p : ConversionTolling ι) (fee : ℝ)
    (D : ℝ≥0 → ℝ) (s : Scenario ι) : (p.contract fee).pathPV D s = D p.payment *
      max ((p.ratio : ℝ) * s p.output p.decision - s p.input p.decision - fee) 0 :=
  Contract.pathPV_pay D s p.payment (p.grossMargin.call fee)
end MathFinLib.Contracts
