/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Contracts.Instruments.ForwardRateAgreements
public import MathFinLib.Pricing.CashSettlement

/-!
# Pricing a forward rate agreement at either settlement date

The same market can price both contractual cash flows. If the observed reset bond value equals
its conditional market price and the observed rate is the bond-implied simple rate, the two
settlements have the same time-zero price. The reset-settled price is the difference of the two
zero-coupon values, with the period-end repayment scaled by the fixed gross rate. The equal
prices do not make the payment amounts or payment dates identical.

## Main results

* `Market.price_fraAdvance_eq_bond_difference`: value the reset-settled agreement from the
  two zero-coupon prices.
* `Market.price_fraArrears_eq_fraAdvance`: equal initial value under matched fixings and the
  actual conditional market discount between reset and payment.

## References

* [D. Brigo and F. Mercurio, *Interest Rate Models — Theory and Practice*][BrigoMercurio2006],
  §1.4, forward rate agreements.

## Tags

forward rates, settlement, bond parity, conditional discount, MSC 91G30
-/

@[expose] public section

open MeasureTheory MathFinLib.Contracts
open scoped NNReal

namespace MathFinLib.Market

variable {ι Ω : Type*} {m : MeasurableSpace Ω} {M : Market ι Ω} {Q : Measure Ω}
  [IsFiniteMeasure Q] {fixing payment : ℝ≥0}

/-- The observed reset bond is valued by the usual conditional cashflow price. With integrable
discounting to the reset, the time-zero valuation is the reset bond price minus the fixed
repayment times the period-end bond price. For financial use, require ordered dates, a pricing
law through settlement, and an integrable payment discount as well. -/
theorem price_fraAdvance_eq_bond_difference (bond : ι) (δ K : ℝ)
    (hB : ∀ᵐ ω ∂Q, M.asset bond fixing ω = M.priceAt Q fixing (zeroCouponBond payment) ω)
    (hD₀ : Integrable (M.deflator fixing) Q) :
    M.price Q (fraAdvance bond fixing δ K) =
      M.price Q (zeroCouponBond fixing) - (1 + δ * K) * M.price Q (zeroCouponBond payment) := by
  have he : (fun ω ↦ M.deflator fixing ω * M.asset bond fixing ω) =ᵐ[Q]
      (fun ω ↦ M.deflator fixing ω * M.priceAt Q fixing (zeroCouponBond payment) ω) :=
    hB.mono fun ω hw ↦ congrArg (M.deflator fixing ω * ·) hw
  have hi : Integrable (fun ω ↦ M.deflator fixing ω * M.asset bond fixing ω) Q := by
    have h : Integrable (fun ω ↦ M.deflator fixing ω *
        M.priceAt Q fixing (zeroCouponBond payment) ω) Q := by
      simpa only [deflator_mul_priceAt, pathPV_zeroCouponBond] using
        (integrable_condExp (m := M.𝓕 fixing) (μ := Q) (f := M.deflator payment))
    exact h.congr he.symm
  have hm : (∫ ω, M.deflator fixing ω * M.asset bond fixing ω ∂Q) =
      M.price Q (zeroCouponBond payment) :=
    (integral_congr_ae he).trans (M.integral_deflator_mul_priceAt Q fixing _)
  rw [price_contract, fraAdvance, Contract.value_pay]
  simp only [fraAdvancePayoff, Payoff.eval, scenarioAt]
  calc (∫ ω, M.deflator fixing ω * (1 - (1 + δ * K) * M.asset bond fixing ω) ∂Q) =
      ∫ ω, M.deflator fixing ω - (1 + δ * K) * (M.deflator fixing ω * M.asset bond fixing ω) ∂Q :=
        integral_congr_ae (.of_forall fun ω ↦ by ring)
    _ = _ := by
      rw [integral_sub hD₀ (hi.const_mul (1 + δ * K)), integral_const_mul, hm,
        M.price_zeroCouponBond Q fixing]

/-- The period-end amount known at fixing has the same initial value as the advance amount
when its conditional discount agrees with the reset bond quote and the rate matches that quote.
The integral identity does not use a martingale property of the observed rate. -/
theorem price_fraArrears_eq_fraAdvance (rate bond : ι) (δ K : ℝ)
    (hB : ∀ᵐ ω ∂Q, M.asset bond fixing ω = M.priceAt Q fixing (zeroCouponBond payment) ω)
    (hfix : ∀ᵐ ω ∂Q, M.asset bond fixing ω * (1 + δ * M.asset rate fixing ω) = 1)
    (hD : Integrable (M.deflator payment) Q)
    (hInt : Integrable (fun ω ↦ M.deflator payment ω *
      (fraArrearsPayoff rate fixing δ K).eval (scenarioAt M.asset ω)) Q) :
    M.price Q (fraArrears rate fixing payment δ K) = M.price Q (fraAdvance bond fixing δ K) := by
  have hobs : ∀ p ∈ (fraArrearsPayoff rate fixing δ K).obsList, p.2 ≤ fixing := by
    simp [fraArrearsPayoff, Payoff.obsList]
  rw [fraArrears, price_pay_atFixing hobs hD hInt, fraAdvance, price_contract, Contract.value_pay]
  refine integral_congr_ae ?_
  filter_upwards [hB, hfix] with ω hω hf
  have he : (scenarioAt M.asset ω) bond fixing *
      (1 + δ * (scenarioAt M.asset ω) rate fixing) = 1 := by simpa only [scenarioAt] using hf
  rw [← hω, eval_fraAdvancePayoff_eq_bond_mul _ rate bond _ _ _ he]
  simp only [scenarioAt]
  ring

end MathFinLib.Market
