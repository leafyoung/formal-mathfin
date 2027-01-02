/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# A two-state fixed-collateral currency basis swap

The cash accounts both stay at one. The domestic cash law gives each state weight `1/2`.
FX starts at one and is revealed on date 1 as `3/2` or `1/2`. The foreign cash-account law is
therefore `3/4, 1/4`. From date 1 to settlement at date 2, cash collateral in the domestic
currency pays zero in the high-FX state and `log 2` in the low-FX state. Thus the effective
settlement discounts are `1` and `1/2` in both currencies. The foreign reset is `1/10` or zero,
and the domestic coupon is `1/5`. The unit notionals exchange at inception and return with the
coupons at settlement. The projection incorporates both the FX density and collateral discount;
the received-leg spread for par is `-2/35`.

## Main results

* `CollateralBasisSwap.foreign_projection`: the foreign discount-weighted coupon forward is `3/35`.
* `CollateralBasisSwap.par_spread`: the actual settled swap is worth zero exactly at `-2/35`.
* `CollateralBasisSwap.par_spread_of_cash_gains`: the same par spread for any clean value
  process satisfying the cash-account discounted gains condition.
* `CollateralBasisSwap.same_currency_collateral`, `CollateralBasisSwap.zero_collateral_yield`:
  the reductions to collateral remuneration and cash-account discounting.

## References

* [H. Geman, N. El Karoui and J.-C. Rochet, *Changes of numéraire, changes of probability measure
  and option pricing*][GemanElKarouiRochet1995], Theorem 1.

## Tags

foreign exchange, cash collateral, basis swap, floating coupon, JEL F31
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set MathFinLib.Contracts
open scoped NNReal ENNReal BigOperators

namespace MathFinLib.Examples.CollateralBasisSwap

/-- The domestic law gives the two states equal weight. -/
noncomputable def domesticLaw : Measure Bool :=
  bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩

private instance : IsProbabilityMeasure domesticLaw := by
  unfold domesticLaw
  infer_instance

private theorem integral_domestic (f : Bool → ℝ) :
    (∫ ω, f ω ∂domesticLaw) = f true / 2 + f false / 2 := by
  rw [domesticLaw, integral_bernoulliMeasure]
  simp [smul_eq_mul]
  ring

/-- Domestic units per foreign unit after the date-1 revelation. -/
noncomputable def fxSettlement (ω : Bool) : ℝ := if ω then 3 / 2 else 1 / 2

/-- The traded FX quote in domestic units, since the foreign balance is one. -/
noncomputable def domestic : Market Unit Bool :=
  Market.revealed domesticLaw (D := fxSettlement) (θ := fun _ ↦ 1) Measurable.of_discrete
    measurable_const 1 0

private noncomputable def spot (t : ℝ≥0) (ω : Bool) : ℝ := domestic.asset () t ω

private theorem spot_pos (t : ℝ≥0) (ω : Bool) : 0 < spot t ω := by
  unfold spot domestic Market.revealed
  simp only [zero_mul, Real.exp_zero, one_mul]
  split_ifs <;> cases ω <;> norm_num [fxSettlement]

private theorem spot_zero (ω : Bool) : spot 0 ω = 1 := by
  norm_num [spot, domestic, Market.revealed]

private theorem domestic_pricing : domestic.IsPricingMeasure 2 domesticLaw := by
  refine Market.isPricingMeasure_revealed .rfl .rfl Integrable.of_finite (fun t ↦ ?_) 2
  by_cases ht : (t : ℝ) < 1
  · rw [show {ω : Bool | (t : ℝ) < 1} = univ from by simp [ht], setIntegral_univ,
      integral_domestic, probReal_univ]
    norm_num [fxSettlement]
  · simp [ht]

/-- The law from changing to the traded foreign cash account. -/
noncomputable def foreignLaw : Measure Bool :=
  numeraireMeasure domesticLaw (domestic.numeraire 2) (domestic.asset () 2) 1 1

private theorem integral_foreign (f : Bool → ℝ) :
    (∫ ω, f ω ∂foreignLaw) = 3 / 4 * f true + 1 / 4 * f false := by
  have hm : Measurable (numeraireDensity (domestic.numeraire 2) (domestic.asset () 2) 1 1) :=
    Measurable.of_discrete
  rw [foreignLaw, numeraireMeasure, integral_withDensity_eq_integral_toReal_smul hm
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top), integral_domestic]
  norm_num [numeraireDensity, domestic, Market.revealed, fxSettlement, smul_eq_mul]
  ring

private theorem equivalent_cash_laws : IsEquivProbMeasure domesticLaw foreignLaw := by
  unfold foreignLaw
  refine numeraireMeasure_isEquivProbMeasure (spot_pos 2) (domestic.numeraire_pos 2)
    one_pos one_pos Integrable.of_finite ?_
  rw [integral_domestic]
  norm_num [domestic, Market.revealed, fxSettlement]

private instance : IsProbabilityMeasure foreignLaw := equivalent_cash_laws.isProb

/-- Foreign floating reset, observed after the revelation. -/
noncomputable def floatingReset (ω : Bool) : ℝ := if ω then 1 / 10 else 0

/-- The foreign evaluator observes the reset in foreign terms, with a unit cash account. -/
noncomputable def foreign : Market Unit Bool :=
  Market.revealed domesticLaw (D := floatingReset) (θ := fun _ ↦ 1) Measurable.of_discrete
    measurable_const (3 / 40) 0

private theorem account_quote (t : ℝ≥0) (ω : Bool) :
    domestic.asset () t ω = spot t ω * foreign.numeraire t ω := by
  simp [spot, foreign, Market.revealed]

/-- The foreign index is revealed by fixing at date 1. The collateral funding yield is minus
its domestic-currency remuneration, since the collateral cash account earns zero. -/
noncomputable def fundingYield (t : ℝ≥0) (ω : Bool) : ℝ :=
  if 1 < t ∧ ω = false then -Real.log 2 else 0

/-- The collateral yield depends only on information already revealed. -/
theorem fundingYield_progressive : IsStronglyProgressive domestic.𝓕 fundingYield := by
  intro t
  change StronglyMeasurable[(Subtype.instMeasurableSpace.prod (Market.dateFiltration Bool 1 t))]
    fun p : Iic t × Bool ↦ fundingYield p.1 p.2
  by_cases ht : t < 1
  · rw [show (fun p : Iic t × Bool ↦ fundingYield p.1 p.2) = fun _ ↦ 0 by
      funext p
      have hp : (p.1 : ℝ≥0) ≤ t := p.1.property
      simp [fundingYield, not_lt.mpr (hp.trans ht.le)]]
    exact stronglyMeasurable_const
  · rw [Market.dateFiltration_of_not_lt ht]
    apply Measurable.stronglyMeasurable
    have ht' : MeasurableSet {p : Iic t × Bool | 1 < (p.1 : ℝ≥0)} :=
      measurableSet_lt measurable_const (measurable_subtype_coe.comp measurable_fst)
    have hw : MeasurableSet {p : Iic t × Bool | p.2 = false} :=
      measurable_snd (measurableSet_singleton false)
    let A : Set (Iic t × Bool) := {p | 1 < (p.1 : ℝ≥0)} ∩ {p | p.2 = false}
    rw [show (fun p : Iic t × Bool ↦ fundingYield p.1 p.2) =
        A.indicator (fun _ ↦ -Real.log 2) by
      funext p
      by_cases h : p ∈ A <;> simp_all [A, fundingYield, Set.indicator]]
    exact measurable_const.indicator (ht'.inter hw)

/-- Domestic evaluator using the agreed collateral factor. -/
noncomputable def E : Market Unit Bool :=
  domestic.withCashCollateral fundingYield fundingYield_progressive

/-- Foreign evaluator using the same agreed collateral factor. -/
noncomputable def EF : Market Unit Bool :=
  foreign.withCashCollateral fundingYield fundingYield_progressive

private theorem collateral_factor_settlement (ω : Bool) :
    collateralFactor fundingYield 2 ω = if ω then 1 else 1 / 2 := by
  cases ω
  · unfold collateralFactor
    have hwhen (u : ℝ) : (1 : ℝ≥0) < u.toNNReal ↔ (1 : ℝ) < u := by
      simpa only [not_le, NNReal.coe_one] using
        not_congr (Real.toNNReal_le_iff_le_coe (r := u) (p := (1 : ℝ≥0)))
    have he : (fun u : ℝ ↦ fundingYield u.toNNReal false) =
        (Ioi (1 : ℝ)).indicator (fun _ ↦ -Real.log 2) := by
      funext u
      simp [fundingYield, hwhen, Set.indicator]
    rw [he, show ((2 : ℝ≥0) : ℝ) = 2 by norm_num,
      intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2),
      integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      inter_comm, Ioc_inter_Ioi, sup_eq_right.mpr (by norm_num : (0 : ℝ) ≤ 1),
      setIntegral_const, Real.volume_real_Ioc_of_le (by norm_num : (1 : ℝ) ≤ 2),
      show (2 : ℝ) - 1 = 1 by norm_num, one_smul, Real.exp_neg,
      Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  · simp [collateralFactor, fundingYield]

private theorem domestic_discount (t : ℝ≥0) (ω : Bool) :
    E.deflator t ω = collateralFactor fundingYield t ω := by
  rw [E, Market.deflator_withCashCollateral]
  simp [Market.deflator, domestic, Market.revealed]

private theorem foreign_discount (t : ℝ≥0) (ω : Bool) :
    EF.deflator t ω = collateralFactor fundingYield t ω := by
  calc
    _ = collateralFactor fundingYield t ω * foreign.deflator t ω :=
      Market.deflator_withCashCollateral (M := foreign) fundingYield fundingYield_progressive t ω
    _ = _ := by simp [Market.deflator, foreign, Market.revealed]

/-- When the payment currency is itself the collateral currency, only cash remuneration
remains in the effective rate. -/
theorem same_currency_collateral (t : ℝ≥0) (ω : Bool) :
    E.deflator t ω = Real.exp (-(∫ u in (0 : ℝ)..t, -fundingYield u.toNNReal ω)) := by
  have hy : IsStronglyProgressive domestic.𝓕
      (fun t ω ↦ (0 : ℝ) - (-fundingYield t ω)) := by
    simpa only [zero_sub, neg_neg] using fundingYield_progressive
  have h : IntervalIntegrable (fun u : ℝ ↦ -fundingYield u.toNNReal ω) volume 0 t := by
    let A : Set ℝ := {u | 1 < u.toNNReal} ∩ {u | ω = false}
    have hm : MeasurableSet A := (measurableSet_lt measurable_const measurable_real_toNNReal).inter
      (by by_cases h : ω = false <;> simp [h])
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le t.coe_nonneg,
      show (fun u : ℝ ↦ -fundingYield u.toNNReal ω) = A.indicator (fun _ ↦ Real.log 2) by
        funext u
        simp only [A, fundingYield, Set.indicator, Set.mem_inter_iff, Set.mem_setOf_eq,
          neg_ite, neg_neg, neg_zero]]
    exact (integrable_const _).indicator hm
  simpa only [E, zero_sub, neg_neg] using
    Market.deflator_withCashCollateral_same_currency (M := domestic)
      (fun _ _ ↦ 0) (fun t ω ↦ -fundingYield t ω) hy
      (fun _ _ ↦ by simp [domestic, Market.revealed]) t ω
      (intervalIntegrable_const (c := (0 : ℝ))) h

/-- Equal cash and collateral rates give back the cash deflator, which here is one. -/
theorem zero_collateral_yield (t : ℝ≥0) (ω : Bool) :
    (domestic.withCashCollateral (fun _ _ ↦ 0) (isStronglyProgressive_const _ 0)).deflator t ω = 1 := by
  rw [Market.deflator_withCashCollateral_zero]
  simp [Market.deflator, domestic, Market.revealed]

/-- One unit accrual, with the full unit of principal redeemed at settlement. -/
noncomputable def schedule : FloatingDebtSchedule where
  periods := 1
  date i := if i = 0 then 1 else 2
  accrual _ := 1
  outstanding i := if i = 0 then 1 else 0
  date_lt i hi := by
    obtain rfl : i = 0 := by omega
    norm_num
  accrual_pos _ _ := one_pos
  outstanding_le i hi := by
    obtain rfl : i = 0 := by omega
    norm_num
  outstanding_final := by norm_num

/-- Dates of the inception exchange and final settlement. -/
noncomputable def settlement (i : ℕ) : ℝ≥0 := if i = 0 then 0 else 2

/-- FX observes the traded quote at the settlement date. -/
def fx (t : ℝ≥0) : Payoff Unit := .obs () t

/-- Domestic amount signed as a receipt of the domestic leg. -/
noncomputable def domesticAmount (i : ℕ) : Payoff Unit :=
  .const (if i = 0 then -1 else 6 / 5)

private noncomputable def foreignAmount (spread : ℝ) (i : ℕ) : Payoff Unit :=
  if i = 0 then .const (-1) else floatingRatePayment schedule (fun _ ↦ ()) spread (i - 1)

/-- Foreign coupon and principal read from the same observable state in the domestic view. -/
noncomputable def foreignViaDomestic (spread : ℝ) (i : ℕ) : Payoff Unit :=
  if i = 0 then .const (-1) else
    .add (.const (1 + spread)) (.mul (.const (1 / 10)) (.indicatorLt (.const 1) (.obs () 1)))

/-- Signed inception exchanges and both final full-notional repayments are in the contract. -/
noncomputable def swap (spread : ℝ) : Contract Unit :=
  crossCurrencySwap fx settlement domesticAmount 2 settlement (foreignViaDomestic spread) 2

private theorem valuation (spread : ℝ) : E.price domesticLaw (swap spread) =
    EF.price foreignLaw (payFlows settlement (foreignAmount spread) 2) -
      E.price domesticLaw (payFlows settlement domesticAmount 2) := by
  have h := Market.price_crossCurrencySwap_withCashCollateral (F := foreign) (k := ())
    domestic_pricing rfl fundingYield fundingYield_progressive spot_pos account_quote
    (b₀ := 1) (f₀ := 1) (x₀ := 1)
    (fun _ ↦ by simp [domestic, Market.revealed]) (fun _ ↦ by simp [foreign, Market.revealed]) spot_zero
    fx settlement domesticAmount 2 settlement (foreignViaDomestic spread) (foreignAmount spread) 2
    (fun i _ ↦ by by_cases hi : i = 0 <;> simp [settlement, hi])
    (fun i _ ↦ by by_cases hi : i = 0 <;>
      simp [fx, Payoff.obsList, foreignViaDomestic, settlement, hi])
    (fun _ _ _ ↦ rfl) (fun i hi ω ↦ by
      have hi' : i = 0 ∨ i = 1 := by omega
      rcases hi' with rfl | rfl <;> cases ω <;>
        norm_num [foreignViaDomestic, foreignAmount, floatingRatePayment, floatingRateCoupon,
          FloatingDebtSchedule.principalPayment, schedule, Payoff.eval, scenarioAt, domestic, foreign,
          Market.revealed, fxSettlement, floatingReset] <;> ring)
    (fun _ _ ↦ Integrable.of_finite) (fun _ _ ↦ Integrable.of_finite)
  simpa only [one_mul, E, EF, swap, foreignLaw] using h

private theorem domestic_leg : E.price domesticLaw (payFlows settlement domesticAmount 2) = -1 / 10 := by
  rw [Market.price_contract, Contract.value_eq_integral, integral_domestic]
  norm_num [pathPV_payFlows, Finset.sum_range_succ, settlement, domesticAmount,
    Payoff.eval, domestic_discount, collateral_factor_settlement]

private theorem foreign_exchange (spread : ℝ) :
    EF.price foreignLaw (payFlows settlement (foreignAmount spread) 2) =
      EF.price foreignLaw (floatingRateNote schedule (fun _ ↦ ()) spread) - 1 := by
  rw [Market.price_contract, Market.price_contract, Contract.value_eq_integral,
    Contract.value_eq_integral, integral_foreign, integral_foreign]
  norm_num [floatingRateNote, pathPV_payFlows, Finset.sum_range_succ, foreignAmount, settlement,
    schedule, Payoff.eval, foreign_discount, collateral_factor_settlement]
  ring

private theorem foreign_leg :
    EF.price foreignLaw (floatingRateNote schedule (fun _ ↦ ()) 0) = 19 / 20 := by
  have hfix (ω : Bool) : EF.asset () 1 ω = floatingReset ω := by
    change foreign.asset () 1 ω = floatingReset ω
    norm_num [foreign, Market.revealed]
  rw [Market.price_contract, Contract.value_eq_integral, integral_foreign]
  norm_num [floatingRateNote, pathPV_payFlows, Finset.sum_range_succ, floatingRatePayment,
    floatingRateCoupon, FloatingDebtSchedule.principalPayment, schedule, Payoff.eval, scenarioAt,
    foreign_discount, collateral_factor_settlement, hfix, floatingReset]

/-- The foreign-currency spread annuity, also its domestic value since inception spot is one. -/
theorem foreign_annuity : EF.floatingSpreadAnnuity foreignLaw schedule = 7 / 8 := by
  change (∑ i ∈ Finset.range 1, zeroCurve foreignLaw EF.deflator (schedule.date (i + 1)) *
    (schedule.outstanding i * schedule.accrual i)) = 7 / 8
  rw [Finset.sum_range_one]
  change zeroCurve foreignLaw EF.deflator 2 * (1 * 1) = 7 / 8
  norm_num [zeroCurve, integral_foreign, foreign_discount, collateral_factor_settlement]

/-- The projected foreign coupon uses the joint collateral discount and foreign-account law,
so its value per unit of annuity is `3/35`, not the unweighted expectation. -/
theorem foreign_projection :
    (∫ ω, EF.deflator 2 ω * foreign.asset () 1 ω ∂foreignLaw) /
      EF.floatingSpreadAnnuity foreignLaw schedule = 3 / 35 := by
  rw [integral_foreign, foreign_annuity]
  norm_num [foreign_discount, collateral_factor_settlement, foreign, Market.revealed, floatingReset]

/-- The actual swap, including the inception exchanges, has a unique par spread `-2/35`
on the received foreign leg. -/
theorem par_spread (spread : ℝ) : E.price domesticLaw (swap spread) = 0 ↔ spread = -2 / 35 := by
  rw [valuation, foreign_exchange, domestic_leg]
  have hp := Market.price_floatingRateBasis_eq_zero_iff (F := EF) (QF := foreignLaw)
    schedule (fun _ ↦ ()) (x := 1) one_pos (9 / 10) spread
    (fun _ _ ↦ Integrable.of_finite) (fun _ _ ↦ Integrable.of_finite)
    (j := 0) (by norm_num [schedule]) (by norm_num [schedule])
  rw [one_mul, one_mul, one_mul, foreign_leg, foreign_annuity] at hp
  rw [show -(19 / 20 - 9 / 10) / (7 / 8) = (-2 / 35 : ℝ) by norm_num] at hp
  refine Iff.trans ?_ hp
  constructor <;> intro h <;> linarith

/-- The event at final settlement, net of the domestic coupon and principal. The inception
exchanges offset since the initial spot is one. -/
noncomputable def netAtSettlement (spread : ℝ) : Payoff Unit :=
  ((fx 2).mul (foreignViaDomestic spread 1)).sub (domesticAmount 1)

private theorem remaining_eq_swap (spread : ℝ) :
    E.remainingPV 0 (payFlows (fun _ ↦ 2) (fun _ ↦ netAtSettlement spread) 1) =
      E.cashflowPV (swap spread) := by
  funext ω
  have h0 : E.asset () 0 ω = 1 := spot_zero ω
  simp only [Market.remainingPV, HasCashflows.remainingPV, Market.cashflowPV,
    HasCashflows.pathPV_contract, swap, crossCurrencySwap, currencyConvertedLeg,
    Contract.pathPV_both, Contract.pathPV_scale, pathPV_payFlows, Finset.sum_range_succ]
  norm_num [netAtSettlement, settlement, fx, foreignViaDomestic, domesticAmount,
    Payoff.eval, scenarioAt, h0] <;> ring

/-- An independent calculation in domestic cash units, using the domestic law and settlement
FX on each path, gives the same signed value as the foreign-law transport. -/
theorem direct_settlement_price (spread : ℝ) :
    E.price domesticLaw (swap spread) = 1 / 20 + (7 / 8 : ℝ) * spread := by
  have hasset (t : ℝ≥0) (ω : Bool) : E.asset () t ω = domestic.asset () t ω := rfl
  rw [Market.price_eq_integral_cashflowPV, ← remaining_eq_swap, integral_domestic]
  norm_num [Market.remainingPV, HasCashflows.remainingPV, HasCashflows.pathPV_contract,
    pathPV_payFlows, netAtSettlement, fx, foreignViaDomestic, domesticAmount, Payoff.eval,
    scenarioAt, domestic_discount, collateral_factor_settlement, hasset, domestic, Market.revealed,
    fxSettlement] <;> ring

/-- The par calculation applies to an actual clean ex-dividend value process, not just a
pricing functional. Inception is after the offsetting principal exchange; thereafter the
only contractual payment is net settlement. No formula for `V` is a hypothesis. -/
theorem par_spread_of_cash_gains (spread : ℝ) (V : ℝ≥0 → Bool → ℝ)
    (hV : StronglyAdapted domestic.𝓕 V) (hend : V 2 =ᵐ[domesticLaw] 0)
    (hpath : ∀ ω, IntervalIntegrable (fun u : ℝ ↦ fundingYield u.toNNReal ω *
      (domestic.deflator u.toNNReal ω * V u.toNNReal ω)) volume 0 2)
    (hGprod : Integrable
      (fun z : ℝ × Bool ↦ domestic.cashCollateralGains fundingYield V
        (payFlows (fun _ ↦ 2) (fun _ ↦ netAtSettlement spread) 1) z.1.toNNReal z.2)
      ((volume.restrict (Ioc (0 : ℝ) 2)).prod domesticLaw))
    (hG : Martingale (fun t ↦ domestic.cashCollateralGains fundingYield V
      (payFlows (fun _ ↦ 2) (fun _ ↦ netAtSettlement spread) 1) (min t 2))
      domestic.𝓕 domesticLaw) :
    ∀ᵐ ω ∂domesticLaw, V 0 ω = 0 ↔ spread = -2 / 35 := by
  have hb (t : ℝ≥0) (ω : Bool) : ‖fundingYield t ω‖ ≤ ‖Real.log 2‖ := by
    unfold fundingYield
    split_ifs <;> simp
  have ho : ∀ p ∈ (netAtSettlement spread).obsList, p.2 ≤ 2 := by
    intro p hp
    norm_num [netAtSettlement, fx, foreignViaDomestic, domesticAmount, Payoff.obsList] at hp
    rcases hp with rfl | rfl <;> norm_num
  have hvalue := Market.exDividendPriceAt_of_cashCollateralGains domestic_pricing fundingYield_progressive
    hb (fun _ ↦ 2) (fun _ ↦ netAtSettlement spread) 1 (fun _ _ ↦ le_rfl)
    (fun _ _ ↦ ho) (fun _ _ ↦ Integrable.of_finite) hV hend hpath hGprod hG
    (s := 0) zero_le
  have h𝓕 : E.𝓕 0 = ⊥ := Market.dateFiltration_of_lt (τ := 1) (by norm_num)
  have he : E.exDividendPriceAt domesticLaw 0 (payFlows (fun _ ↦ 2) (fun _ ↦ netAtSettlement spread) 1) =
      fun _ ↦ E.price domesticLaw (swap spread) := by
    funext ω
    rw [Market.exDividendPriceAt, remaining_eq_swap, h𝓕, condExp_bot, domestic_discount,
      collateralFactor_zero, div_one, Market.price_eq_integral_cashflowPV]
  filter_upwards [hvalue] with ω hω
  change V 0 ω = E.exDividendPriceAt domesticLaw 0
    (payFlows (fun _ ↦ 2) (fun _ ↦ netAtSettlement spread) 1) ω at hω
  rw [hω, he]
  exact par_spread spread

end MathFinLib.Examples.CollateralBasisSwap
