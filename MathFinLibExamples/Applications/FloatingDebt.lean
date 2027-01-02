/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# Issuing and repricing floating-rate debt

On an illustrative two-year curve the annual reset rates are 25% and 50%, and the discount
factors are `4/5` and `8/15`. At each reset, a selected traded bond quote in the deterministic
market equals the contractual index fixing. A note issued with 100 principal repays 40 and
then 60: the interest and principal legs pay `(25, 30)` and `(40, 60)`, respectively.
The matched note is worth 100 at issue, 60 immediately after the first payment, and zero after
redemption. A spread of five percentage points increases the issue price to `528/5`.

On the same principal schedule an inverse floater is struck at 75% with two-times gearing.
Its second coupon would be negative without its floor, so it pays only principal in year two.
It is worth 84, less than the matched floating-rate note. These prices assume no default or
prepayment. The existing deterministic `floatingLeg` is also recovered for the coupon leg
when principal is held constant until maturity.

## Main results

* `couponAndPrincipalCashflows`, `finalSettlement`: coupon and principal are counted separately
  and redemption is only counted once.
* `issueParAndFirstReset`, `spreadQuote`: par at issue and at the first reset, and the spread price.
* `bulletCoupons_match_floatingLeg`, `inverseFloorAndPrice`: the deterministic leg agrees with
  the observed bullet coupons, and the inverse note is priced on the same curve.

## References

* [D. Brigo and F. Mercurio, *Interest Rate Models — Theory and Practice*][BrigoMercurio2006], §1.5.

## Tags

floating-rate note, amortization, par, inverse floater, MSC 91G30, JEL G12
-/

@[expose] public section

namespace MathFinLib.Examples.FloatingDebt

open MeasureTheory MathFinLib.Contracts
open scoped NNReal

/-- The bank account realizes the year-one and year-two accruals. Its two subsequent values
supply traded bond quotes that equal the example's reset rates. -/
noncomputable def bank (t : ℝ≥0) : ℝ :=
  if t < 1 then 1 else if t < 2 then 5 / 4 else if t < 3 then 15 / 8
    else if t < 4 then 5 / 2 else 4

/-- The deterministic funding account is positive at every date. -/
theorem bank_pos (t : ℝ≥0) : 0 < bank t := by
  unfold bank
  split_ifs <;> norm_num

/-- The deterministic sample space has one outcome. -/
noncomputable def Q : Measure Unit := Measure.dirac ()

instance : IsProbabilityMeasure Q := Measure.dirac.isProbabilityMeasure

/-- Use the bond maturing at four years for the first fixing and the three-year bond
for the second fixing. On this curve their quotes at dates zero and one are `1/4` and `1/2`. -/
noncomputable def fixingBondMaturity (i : ℕ) : ℝ≥0 := if i = 0 then 4 else 3

/-- The illustrative market with a bank account and the bonds that supply the fixings. -/
noncomputable def market : Market ℕ Unit :=
  Rates.deterministicMarket Q bank bank_pos fixingBondMaturity

/-- The curve used by the existing deterministic `floatingLeg`. -/
noncomputable def curve (t : ℝ≥0) : ℝ := bank 0 / bank t

private theorem deflator_eq (t : ℝ≥0) (ω : Unit) : market.deflator t ω = curve t := rfl

private theorem settlementBond (t T : ℝ≥0) :
    market.priceAt Q t (zeroCouponBond T) = fun _ ↦ bank t / bank T :=
  Market.priceAt_pay_one_of_numeraire (M := market) (f := bank) (fun _ _ ↦ rfl) Q t T

/-- The two-year terms, with `mid` outstanding after the first payment. -/
noncomputable def terms (mid : ℝ) (hlo : 0 ≤ mid) (hhi : mid ≤ 100) : FloatingDebtSchedule where
  periods := 2
  date i := i
  accrual _ := 1
  outstanding i := if i = 0 then 100 else if i = 1 then mid else 0
  date_lt i _ := by exact_mod_cast Nat.lt_succ_self i
  accrual_pos _ _ := one_pos
  outstanding_le i hi := by
    have hi' : i = 0 ∨ i = 1 := by omega
    rcases hi' with rfl | rfl
    · simpa using hhi
    · simpa using hlo
  outstanding_final := by norm_num

/-- The contract repays 40 in year one and 60 at maturity. -/
noncomputable def amortizingTerms : FloatingDebtSchedule := terms 60 (by norm_num) (by norm_num)

private theorem funding (mid : ℝ) (hlo : 0 ≤ mid) (hhi : mid ≤ 100) :
    market.FloatingRateFunding Q (terms mid hlo hhi) id := by
  refine ⟨?_, fun _ _ ↦ Integrable.of_finite, fun _ _ ↦ Integrable.of_finite, ?_⟩
  · change (Rates.deterministicMarket Q bank bank_pos fixingBondMaturity).IsPricingMeasure 2 Q
    exact Rates.isPricingMeasure_deterministicMarket Q bank bank_pos fixingBondMaturity 2
  · intro i hi
    have hi' : i = 0 ∨ i = 1 := by change i < 2 at hi; omega
    refine ae_of_all _ fun ω ↦ ?_
    rcases hi' with rfl | rfl <;>
      simp only [settlementBond, terms, id_eq] <;>
      norm_num [market, Rates.deterministicMarket, fixingBondMaturity, bank]

/-- The path pays 25 and 30 as coupons, 40 and 60 as principal, and no other amounts. -/
theorem couponAndPrincipalCashflows :
    (payFlows (fun i ↦ amortizingTerms.date (i + 1)) (floatingRateCoupon amortizingTerms id 0)
      amortizingTerms.periods).cashflows (scenarioAt market.asset ()) = [(1, 25), (2, 30)] ∧
    (fixedFlows (fun i ↦ amortizingTerms.date (i + 1)) amortizingTerms.principalPayment
      amortizingTerms.periods : Contract ℕ).cashflows (scenarioAt market.asset ()) =
        [(1, 40), (2, 60)] ∧
    (floatingRateNote amortizingTerms id 0).cashflows (scenarioAt market.asset ()) =
      [(1, 65), (2, 90)] := by
  simp only [floatingRateNote, fixedFlows, cashflows_payFlows]
  norm_num [amortizingTerms, terms, List.range_succ, floatingRatePayment, floatingRateCoupon,
    FloatingDebtSchedule.principalPayment, Payoff.eval, scenarioAt, market,
    Rates.deterministicMarket, bank, fixingBondMaturity]

/-- At issue the note is worth 100; after year one only 60 remains outstanding and the note
trades at that balance. -/
theorem issueParAndFirstReset :
    market.price Q (floatingRateNote amortizingTerms id 0) = 100 ∧
      market.exDividendPriceAt Q 1 (floatingRateNote amortizingTerms id 0) =ᵐ[Q] fun _ ↦ 60 := by
  have h : market.FloatingRateFunding Q amortizingTerms id := funding 60 (by norm_num) (by norm_num)
  refine ⟨?_, ?_⟩
  · simpa [amortizingTerms, terms] using Market.price_floatingRateNote_par h
      (by norm_num [amortizingTerms, terms])
  · simpa [amortizingTerms, terms] using Market.exDividendPriceAt_floatingRateNote_par h
      (k := 1) (by norm_num [amortizingTerms, terms])

/-- At maturity the note pays exactly 90, including the last 60 principal once, and is worth
zero immediately afterwards. -/
theorem finalSettlement :
    market.paymentAt 2 (floatingRateNote amortizingTerms id 0) () = 90 ∧
      market.exDividendPriceAt Q 2 (floatingRateNote amortizingTerms id 0) =ᵐ[Q] fun _ ↦ 0 := by
  refine ⟨?_, ?_⟩
  · rw [Market.paymentAt, HasCashflows.pathPV_contract, Contract.pathPV,
      couponAndPrincipalCashflows.2.2]
    norm_num
  · have h : market.FloatingRateFunding Q amortizingTerms id := funding 60 (by norm_num) (by norm_num)
    simpa [amortizingTerms, terms] using Market.exDividendPriceAt_floatingRateNote_par h
      (k := 2) (by norm_num [amortizingTerms, terms])

/-- Adding a five-point spread raises the issue quote from 100 to `528/5`. -/
theorem spreadQuote : market.price Q (floatingRateNote amortizingTerms id (1 / 20)) = 528 / 5 := by
  rw [Market.price_floatingRateNote_spread (M := market) (Q := Q) (S := amortizingTerms)
    (index := id) (1 / 20) (fun _ _ ↦ Integrable.of_finite) (fun _ _ ↦ Integrable.of_finite),
    issueParAndFirstReset.1]
  simp only [zeroCurve, deflator_eq, integral_const, probReal_univ, one_smul]
  norm_num [Finset.sum_range_succ, amortizingTerms, terms, curve, bank]

/-- With principal kept at 100 until maturity, the observed coupon strip agrees with
100 units of the library's deterministic floating leg on this curve. -/
theorem bulletCoupons_match_floatingLeg :
    (payFlows (fun i ↦ ((i + 1 : ℕ) : ℝ≥0))
        (floatingRateCoupon (terms 100 (by norm_num) le_rfl) id 0) 2).cashflows
        (scenarioAt market.asset ()) =
      (Contract.scale 100 (floatingLeg curve (fun i ↦ i) 1 2)).cashflows
        (scenarioAt market.asset ()) := by
  simp only [floatingLeg, fixedFlows, Contract.cashflows, cashflows_payFlows]
  norm_num [terms, List.range_succ, floatingRateCoupon, Payoff.eval, scenarioAt,
    market, Rates.deterministicMarket, bank, curve, fraForwardRate, fixingBondMaturity]

/-- The floored inverse note pays 65 and 60. Its discounted price is 84, below the price
of the matched floating note on the same principal schedule. -/
theorem inverseFloorAndPrice :
    (inverseFloatingRateNote amortizingTerms id (3 / 4) 2).cashflows (scenarioAt market.asset ()) =
        [(1, 65), (2, 60)] ∧
      market.price Q (inverseFloatingRateNote amortizingTerms id (3 / 4) 2) = 84 ∧
      market.price Q (inverseFloatingRateNote amortizingTerms id (3 / 4) 2) <
        market.price Q (floatingRateNote amortizingTerms id 0) := by
  refine ⟨?_, ?_⟩
  · rw [inverseFloatingRateNote, cashflows_payFlows]
    norm_num [amortizingTerms, terms, List.range_succ, inverseFloatingRatePayment,
      FloatingDebtSchedule.principalPayment, Payoff.eval, scenarioAt, market,
      Rates.deterministicMarket, bank, fixingBondMaturity, max_def]
  have hp : market.price Q (inverseFloatingRateNote amortizingTerms id (3 / 4) 2) = 84 := by
    have h : market.FloatingRateFunding Q amortizingTerms id := funding 60 (by norm_num) (by norm_num)
    rw [Market.price_inverseFloatingRateNote _ _ h.pricing (fun _ _ ↦ Integrable.of_finite)
      (fun _ _ ↦ Integrable.of_finite)]
    simp only [settlementBond, deflator_eq]
    norm_num [amortizingTerms, terms, Finset.sum_range_succ, FloatingDebtSchedule.principalPayment,
      market, Rates.deterministicMarket, bank, fixingBondMaturity, curve, max_def]
  exact ⟨hp, by rw [hp, issueParAndFirstReset.1]; norm_num⟩

end MathFinLib.Examples.FloatingDebt
