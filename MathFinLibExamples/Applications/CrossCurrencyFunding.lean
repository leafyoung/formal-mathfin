/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib
public import MathFinLibExamples.Applications.FairCoin

/-!
# Funding and settlement of a two-date cross-currency swap

The domestic account stays at one, while the foreign account starts at one and doubles at date 2.
At date 1 the domestic value of the foreign account moves from 2 to either 1 or 3. The same date
fixes a foreign coupon of 1 or 3 due at date 2. This is in addition to a signed foreign payment of
`−1` at date 1. The domestic leg calls for payments of 2 and `−1` at dates 1 and 2 respectively.

The coupon is converted at the date-2 spot, which is half the date-1 spot in each state. The
foreign-account numéraire gives weights `1/4` and `3/4`, rather than the domestic `1/2` and `1/2`.
The foreign leg is worth `1/4` in foreign units under the changed law. Its domestic value is
`2 · (1/4)`, so the swap is worth `−1/2`. Using the coupon fixing-date FX instead gives 2.

This example prices signed settled amounts in a frictionless two-account market. It does not
model collateralized basis, funding spreads or counterparty risk.

## Main results

* `CrossCurrencyFunding.foreignPricingLaw`: the foreign account's law prices the foreign market.
* `CrossCurrencyFunding.swap_price`: the two-currency valuation gives a net price of `−1/2`.
* `CrossCurrencyFunding.fixingSpot_price`: replacing settlement FX by fixing-date FX gives 2.

## References

* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], ch. 7.

## Tags

foreign exchange, cross-currency swap, settlement lag, funding, worked example, JEL F31
-/

@[expose] public section

open MeasureTheory ProbabilityTheory MathFinLib.Contracts
open scoped NNReal BigOperators

namespace MathFinLib.Examples.CrossCurrencyFunding

/-- The domestic value of the foreign account revealed on date 1. -/
def endValue (ω : Bool) : ℝ := if ω then 3 else 1

/-- The one-asset market for the domestic quote of the foreign account. -/
noncomputable def quotedAccount : Market Unit Bool :=
  Market.revealed FairCoin.law (D := endValue) (θ := fun _ ↦ 1) Measurable.of_discrete
    measurable_const 2 0

/-- The domestic currency market trades the two accounts: `true` for the domestic account
(constant one), `false` for the foreign account (quoted at 2 until date 1). -/
noncomputable def domestic : Market Bool Bool where
  P := FairCoin.law
  𝓕 := quotedAccount.𝓕
  asset i t ω := if i then 1 else quotedAccount.asset () t ω
  numeraire _ _ := 1
  numeraire_pos _ _ := one_pos
  asset_adapted i t := by
    cases i
    · exact quotedAccount.asset_adapted () t
    · exact stronglyMeasurable_const
  numeraire_adapted _ := stronglyMeasurable_const

/-- The foreign account in its own currency: one until date 2, then two. -/
noncomputable def foreignBalance (t : ℝ≥0) : ℝ := if t < 2 then 1 else 2

/-- The foreign account stays strictly positive. -/
theorem foreignBalance_pos (t : ℝ≥0) : 0 < foreignBalance t := by
  unfold foreignBalance
  split_ifs <;> norm_num

/-- The domestic price of one foreign currency unit, not the total-return account price. -/
noncomputable def spot (t : ℝ≥0) (ω : Bool) : ℝ := domestic.asset false t ω / foreignBalance t

/-- The spot is positive at every date in both states. -/
theorem spot_pos (t : ℝ≥0) (ω : Bool) : 0 < spot t ω := by
  refine div_pos ?_ (foreignBalance_pos t)
  change 0 < quotedAccount.asset () t ω
  simp only [quotedAccount, Market.revealed, zero_mul, Real.exp_zero, one_mul]
  split_ifs <;> cases ω <;> norm_num [endValue]

/-- The spot quote is known by the date at which it is observed. -/
theorem spot_adapted (t : ℝ≥0) : StronglyMeasurable[domestic.𝓕 t] (spot t) :=
  ((domestic.asset_adapted false t).measurable.div_const _).stronglyMeasurable

/-- At valuation the FX is 2 in both states. Both accounts start at one in their own units. -/
theorem spot_zero (ω : Bool) : spot 0 ω = 2 := by
  norm_num [spot, domestic, quotedAccount, Market.revealed, foreignBalance]

/-- The foreign currency market quotes the very same traded accounts in foreign units. -/
noncomputable def foreign : Market Bool Bool where
  P := domestic.P
  𝓕 := domestic.𝓕
  asset i t ω := domestic.asset i t ω / spot t ω
  numeraire t _ := foreignBalance t
  numeraire_pos t _ := foreignBalance_pos t
  asset_adapted i t :=
    ((domestic.asset_adapted i t).measurable.div (spot_adapted t).measurable).stronglyMeasurable
  numeraire_adapted _ := stronglyMeasurable_const

private theorem account_currency (t : ℝ≥0) (ω : Bool) :
    domestic.asset false t ω = spot t ω * foreign.numeraire t ω := by
  exact (div_mul_cancel₀ _ (foreignBalance_pos t).ne').symm

/-- The fair coin prices the domestic market. The foreign account's quote is the mean of its
revealed domestic value, and the domestic account has constant deflated price one. -/
theorem domesticPricingLaw : domestic.IsPricingMeasure 2 FairCoin.law := by
  have hq : quotedAccount.IsPricingMeasure 2 FairCoin.law := by
    refine Market.isPricingMeasure_revealed .rfl .rfl Integrable.of_finite (fun t ↦ ?_) 2
    by_cases ht : (t : ℝ) < 1
    · rw [show {ω : Bool | (t : ℝ) < (1 : ℝ)} = Set.univ from by simp [ht], setIntegral_univ,
        FairCoin.integral_eq, probReal_univ]
      norm_num [endValue]
    · simp [ht]
  refine ⟨hq.isProb, hq.ac, hq.ac', fun i ↦ ?_⟩
  cases i
  · have h : domestic.deflated false = quotedAccount.deflated () := by
      funext t ω
      change quotedAccount.asset () t ω / 1 =
        quotedAccount.asset () t ω / Real.exp (0 * (t : ℝ))
      simp
    rw [h]
    exact hq.martingale ()
  · have h : domestic.deflated true = fun _ _ ↦ 1 := by
      funext t ω
      change (1 : ℝ) / 1 = 1
      simp
    rw [h]
    exact martingale_const _ _ _

/-- The canonical change of law to the foreign account, valued in domestic currency. -/
noncomputable def foreignLaw : Measure Bool :=
  numeraireMeasure FairCoin.law (domestic.numeraire 2) (domestic.asset false 2) 1 2

/-- The changed law is a pricing measure for the foreign currency market. -/
theorem foreignPricingLaw : foreign.IsPricingMeasure 2 foreignLaw := by
  have h := domesticPricingLaw.inForeignCurrency (F := foreign) (k := false) rfl rfl spot_pos
    account_currency (fun i t _ ω ↦ by
      change domestic.asset i t ω = spot t ω * (domestic.asset i t ω / spot t ω)
      rw [mul_comm, div_mul_cancel₀ _ (spot_pos t ω).ne']) (b₀ := 1) (f₀ := 1)
    (fun _ ↦ rfl) (fun _ ↦ by norm_num [foreign, foreignBalance]) spot_zero
  simpa [foreignLaw] using h

/-- Under the foreign-account law the high state has probability `3/4`, and the low state `1/4`. -/
theorem integral_foreignLaw (f : Bool → ℝ) :
    ∫ ω, f ω ∂foreignLaw = 3 / 4 * f true + 1 / 4 * f false := by
  have hm : Measurable (numeraireDensity (domestic.numeraire 2) (domestic.asset false 2) 1 2) :=
    Measurable.of_discrete
  rw [foreignLaw, numeraireMeasure, integral_withDensity_eq_integral_toReal_smul hm
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top), FairCoin.integral_eq]
  norm_num [numeraireDensity, domestic, quotedAccount, Market.revealed, endValue, smul_eq_mul]
  ring

/-- The two settlement dates are 1 and 2. -/
noncomputable def dates (i : ℕ) : ℝ≥0 := if i = 0 then 1 else 2

/-- The FX observed for conversion: divide the traded foreign-account value at `t` by the balance
of that account in its own currency at `t`. -/
noncomputable def fx (t : ℝ≥0) : Payoff Bool := .mul (.const (foreignBalance t)⁻¹) (.obs false t)

private theorem fx_eval (t : ℝ≥0) (ω : Bool) :
    (fx t).eval (scenarioAt domestic.asset ω) = spot t ω := by
  simp only [fx, Payoff.eval, scenarioAt, spot, div_eq_mul_inv]
  exact mul_comm _ _

/-- Settlement FX at date 2 is strictly lower than the fixing-date spot in each state. -/
theorem settlementSpot_lt_fixingSpot (ω : Bool) : spot 2 ω < spot 1 ω := by
  cases ω <;> norm_num [spot, domestic, quotedAccount, Market.revealed, foreignBalance, endValue]

/-- The domestic payer owes 2 at date 1 and is owed 1 at date 2. -/
noncomputable def domesticAmount (i : ℕ) : Payoff Bool := .const (if i = 0 then 2 else -1)

/-- In the domestic view the foreign amounts are `−1` at date 1 and a coupon of 1 or 3 fixed
at date 1, depending on whether the foreign account's domestic value exceeds 2. -/
noncomputable def amountViaDomestic (i : ℕ) : Payoff Bool :=
  if i = 0 then .const (-1) else .add (.const 1) (.mul (.const 2) (.indicatorLt (.const 2) (.obs false 1)))

/-- In the foreign view the same date-1 fixing is read from the domestic account: its foreign
value falls below `1/2` exactly when the domestic price of one foreign unit exceeds 2. -/
noncomputable def foreignAmount (i : ℕ) : Payoff Bool :=
  if i = 0 then .const (-1) else .add (.const 1)
    (.mul (.const 2) (.indicatorLt (.obs true 1) (.const (1 / 2))))

private theorem amounts_agree (i : ℕ) (ω : Bool) :
    (amountViaDomestic i).eval (scenarioAt domestic.asset ω) =
      (foreignAmount i).eval (scenarioAt foreign.asset ω) := by
  by_cases hi : i = 0 <;> cases ω <;>
    norm_num [hi, amountViaDomestic, foreignAmount, Payoff.eval, scenarioAt, foreign, spot,
      domestic, quotedAccount, Market.revealed, foreignBalance, endValue]

/-- The domestic payer's swap with separate fixing and conversion dates. -/
noncomputable def swap : Contract Bool :=
  crossCurrencySwap fx dates domesticAmount 2 dates amountViaDomestic 2

/-- The otherwise identical trade that instead locks FX for both payments at date 1. -/
noncomputable def fixingSpotSwap : Contract Bool :=
  crossCurrencySwap (fun _ ↦ fx 1) dates domesticAmount 2 dates amountViaDomestic 2

private theorem domestic_leg_price : domestic.price FairCoin.law (payFlows dates domesticAmount 2) = 1 := by
  rw [Market.price_contract, Contract.value_eq_integral, FairCoin.integral_eq]
  norm_num [pathPV_payFlows, Finset.sum_range_succ, dates, domesticAmount, Market.deflator,
    domestic, Payoff.eval]

/-- The unconverted foreign leg prices at `1/4` under the foreign pricing law. Substituting the
original fair coin without changing measure would instead give zero. -/
theorem foreign_leg_prices : foreign.price foreignLaw (payFlows dates foreignAmount 2) = 1 / 4 ∧
    foreign.price FairCoin.law (payFlows dates foreignAmount 2) = 0 := by
  simp only [Market.price_contract, Contract.value_eq_integral, integral_foreignLaw, FairCoin.integral_eq]
  norm_num [pathPV_payFlows, Finset.sum_range_succ, dates, foreignAmount, Market.deflator,
    foreign, Payoff.eval, scenarioAt, spot, domestic, quotedAccount, Market.revealed, foreignBalance, endValue]

/-- Using valuation-date spot on the price in foreign units gives the price of the swap that
actually converts at settlement: `2 · (1/4) − 1 = −1/2`. -/
theorem swap_price : domestic.price FairCoin.law swap = -(1 / 2) := by
  have h := Market.price_crossCurrencySwap (F := foreign) (k := false)
    domesticPricingLaw spot_pos account_currency (b₀ := 1) (f₀ := 1)
    (fun _ ↦ rfl) (fun _ ↦ by norm_num [foreign, foreignBalance]) spot_zero
    fx dates domesticAmount 2 dates amountViaDomestic foreignAmount 2
    (fun i _ ↦ by by_cases hi : i = 0 <;> norm_num [dates, hi])
    (fun i _ ↦ by
      by_cases hi : i = 0 <;> simp [hi, fx, dates, amountViaDomestic, Payoff.obsList, List.mem_cons])
    (fun i _ ↦ fx_eval (dates i)) (fun i _ ↦ amounts_agree i)
    (fun _ _ ↦ Integrable.of_finite) (fun _ _ ↦ Integrable.of_finite)
  change domestic.price FairCoin.law swap = _ at h
  rw [h, mul_one, ← foreignLaw, domestic_leg_price, foreign_leg_prices.1]
  norm_num

/-- Directly discounting the settled amounts gives state values `1/2` and `−3/2`, whose
fair-coin average is `−1/2`, in agreement with `swap_price`. -/
theorem swap_state_values (ω : Bool) :
    swap.pathPV (fun t ↦ domestic.deflator t ω) (scenarioAt domestic.asset ω) =
      if ω then 1 / 2 else -(3 / 2) := by
  cases ω <;> norm_num [swap, crossCurrencySwap, currencyConvertedLeg, Contract.pathPV_both,
    Contract.pathPV_scale, pathPV_payFlows, Finset.sum_range_succ, dates, fx, domesticAmount,
    amountViaDomestic, Market.deflator, Payoff.eval, scenarioAt, domestic, quotedAccount,
    Market.revealed, foreignBalance, endValue]

/-- Locking FX at the date on which the foreign coupon was observed instead of using the FX at
its delivery raises the price to 2, even though the coupon amounts and their payment dates agree. -/
theorem fixingSpot_price : domestic.price FairCoin.law fixingSpotSwap = 2 := by
  rw [Market.price_contract, Contract.value_eq_integral, FairCoin.integral_eq]
  norm_num [fixingSpotSwap, crossCurrencySwap, currencyConvertedLeg, Contract.pathPV_both,
    Contract.pathPV_scale, pathPV_payFlows, Finset.sum_range_succ, dates, fx, domesticAmount,
    amountViaDomestic, Market.deflator, Payoff.eval, scenarioAt, domestic, quotedAccount,
    Market.revealed, foreignBalance, endValue]

/-- The two settlement conventions produce different canonical prices. -/
theorem settlement_price_lt_fixingSpot_price :
    domestic.price FairCoin.law swap < domestic.price FairCoin.law fixingSpotSwap := by
  rw [swap_price, fixingSpot_price]
  norm_num

end MathFinLib.Examples.CrossCurrencyFunding
