/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# The same FRA price for different amounts on different dates

The synthetic account is worth `1 + t`. At reset `1`, the bond maturing at `2` is worth `2/3`,
so the unit-year bond-implied forward rate is `1/2`. The rate observable takes exactly this value
at the reset in the fixture. The other observation is the period-end bond.

For strike `1/4`, receiving the unadjusted `1/4` at reset would be wrong: the contract settles
`1/6` at reset or `1/4` at period end. Both are worth `1/12` initially. Strike `1/2` makes both
contracts worth zero. The account and observations are illustrative, not quoted market data.

## Main results

* `advance_and_arrears_prices`: two different dated amounts have the same time-zero price.
* `zero_price_at_forward_rate`: the observed one-period forward rate is the fair strike.

## References

* [D. Brigo and F. Mercurio, *Interest Rate Models — Theory and Practice*][BrigoMercurio2006],
  §1.4, forward rate agreements.

## Tags

FRA, settlement lag, discounting, forward strike, deterministic rates, MSC 91G30
-/

@[expose] public section

open MeasureTheory MathFinLib.Contracts
open scoped NNReal

namespace MathFinLib.Examples.ForwardRateAgreementSettlement

/-- The fixture has one outcome. -/
noncomputable def law : Measure Unit := Measure.dirac ()

instance : IsProbabilityMeasure law := by unfold law; infer_instance

/-- The deterministic positive funding account used in this example. -/
noncomputable def account (t : ℝ≥0) : ℝ := 1 + (t : ℝ)

/-- The `false` observation is the date-two grant of one unit of cash. The `true` observation
reads the date-three bond price as a rate proxy at date one, where its value equals the
bond-implied one-period rate exactly. No relation outside that reset is needed. -/
noncomputable def market : Market Bool Unit :=
  Rates.deterministicMarket law account (fun t ↦ by unfold account; positivity)
    (fun rate ↦ if rate then 3 else 2)

/-- The deterministic bond model's law prices the fixture through settlement. -/
theorem pricingLaw : market.IsPricingMeasure 2 law :=
  Rates.isPricingMeasure_deterministicMarket law account _ _ 2

private theorem observed_bond : ∀ᵐ ω ∂law,
    market.asset false 1 ω = market.priceAt law 1 (zeroCouponBond 2) ω := by
  rw [Market.priceAt_pay_one_of_numeraire (M := market) (f := account) (fun _ _ ↦ rfl)]
  exact .of_forall fun _ ↦ rfl

private theorem funding_match : ∀ᵐ ω ∂law,
    market.asset false 1 ω * (1 + (1 : ℝ) * market.asset true 1 ω) = 1 := by
  exact .of_forall fun ω ↦ by norm_num [market, Rates.deterministicMarket, account]

private theorem reset_bond_price : market.price law (zeroCouponBond 1) = 1 / 2 := by
  rw [Market.price_zeroCouponBond]
  norm_num [Market.deflator, market, Rates.deterministicMarket, account]

private theorem end_bond_price : market.price law (zeroCouponBond 2) = 1 / 3 := by
  rw [Market.price_zeroCouponBond]
  norm_num [Market.deflator, market, Rates.deterministicMarket, account]

private theorem settlement_equivalence (K : ℝ) :
    market.price law (fraArrears true 1 2 1 K) = market.price law (fraAdvance false 1 1 K) :=
  Market.price_fraArrears_eq_fraAdvance true false 1 K observed_bond funding_match
    Integrable.of_finite Integrable.of_finite

private theorem advance_quote (K : ℝ) :
    market.price law (fraAdvance false 1 1 K) = 1 / 6 - K / 3 := by
  rw [Market.price_fraAdvance_eq_bond_difference false 1 K observed_bond Integrable.of_finite,
    reset_bond_price, end_bond_price]
  ring

/-- Advance pays `1/6` at date one, arrears pays `1/4` at date two, and both cost `1/12`.
The market assumptions and fixing identities have been checked for the actual term sheet. -/
theorem advance_and_arrears_prices :
    (fraAdvance false 1 1 (1 / 4)).cashflows (scenarioAt market.asset ()) = [(1, 1 / 6)] ∧
    (fraArrears true 1 2 1 (1 / 4)).cashflows (scenarioAt market.asset ()) = [(2, 1 / 4)] ∧
    market.price law (fraAdvance false 1 1 (1 / 4)) = 1 / 12 ∧
    market.price law (fraArrears true 1 2 1 (1 / 4)) = 1 / 12 := by
  have h : market.price law (fraAdvance false 1 1 (1 / 4)) = 1 / 12 := by
    rw [advance_quote]
    norm_num
  refine ⟨?_, ?_, h, (settlement_equivalence _).trans h⟩
  · norm_num [fraAdvance, fraAdvancePayoff, Contract.cashflows, Payoff.eval, scenarioAt, market,
      Rates.deterministicMarket, account]
  · norm_num [fraArrears, fraArrearsPayoff, Contract.cashflows, Payoff.eval, scenarioAt, market,
      Rates.deterministicMarket, account]

/-- In this market the advance and arrears quotes have the same unique par strike. -/
theorem zero_price_at_forward_rate (K : ℝ) :
    (market.price law (fraAdvance false 1 1 K) = 0 ↔ K = 1 / 2) ∧
    (market.price law (fraArrears true 1 2 1 K) = 0 ↔ K = 1 / 2) := by
  have h : market.price law (fraAdvance false 1 1 K) = 0 ↔ K = 1 / 2 := by
    rw [advance_quote]
    constructor <;> intro hk <;> linarith only [hk]
  exact ⟨h, by simpa only [settlement_equivalence K] using h⟩

end MathFinLib.Examples.ForwardRateAgreementSettlement
