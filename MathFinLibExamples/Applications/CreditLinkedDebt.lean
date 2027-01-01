/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib
public import MathFinLibExamples.Applications.FairCoin

/-!
# Coupon forfeiture and recovery settlement in a two-state credit market

A note promises coupons of `6` on dates `1`, `3` and `5`, and principal of `100` at `5`.
Recovery is `40`. There are two equally weighted states: one survives the maturity (default
at `6`), the other defaults at date `a`. The funding asset is the numéraire and also a stylized
observable credit trigger: it equals `1/2` before default, `1` on default before maturity,
and `2` on default at or after maturity. This makes the deflated traded asset constant without
treating a raw default indicator as a traded martingale. The two states are indistinguishable
in the filtration before `min a 6`, so the funding asset uses no future state information.

For `a = 2` the first coupon is kept. Immediate recovery makes the note worth `72`, versus
`67` for recovery at maturity. For `a = 1` even the first coupon is lost. At `a = 5` both
notes are worth `70`: recovery timing makes no difference, but neither the final coupon nor
the principal is paid in the default state. The scenario prices are under the stated law;
this market does not assert uniqueness of that law or a calibrated credit/funding model.

## Main definitions

* `note`, `market`: the term sheet and the finite test market under `FairCoin.law`.

## Main results

* `survival_cashflows`, `interim_default_cashflows`, `coupon_date_default_cashflows`, and
  `maturity_default_cashflows`: exact date-by-date payments.
* `interim_default_prices`, `coupon_date_default_prices`, and `maturity_default_prices`:
  the value consequences of the settlement clause and of default exactly on a payment date.
* `principal_loss_alone_misses_coupons` and `interim_recovery_date_swap`: isolate the missing
  coupons and the pure value of exchanging the two recovery dates.

## References

* [D. Lando, *Credit Risk Modeling*][Lando2004], ch. 5.

## Tags

credit-linked note, recovery timing, finite market, coincident default, MSC 91G40, JEL G12
-/

@[expose] public section

open MeasureTheory ProbabilityTheory MathFinLib.Contracts
open scoped NNReal ENNReal

namespace MathFinLib.Examples.CreditLinkedDebt

/-- The common coupon, principal and recovery terms. -/
noncomputable def note : CreditLinkedNote where
  couponDate i := if i = 0 then 1 else if i = 1 then 3 else 5
  coupon _ := 6
  count := 3
  maturity := 5
  coupon_le_maturity i _ := by split_ifs <;> norm_num
  face := 100
  recovery := 40

/-- `false` is the surviving state; `true` defaults at the stipulated candidate date. -/
noncomputable def defaultTime (a : ℝ≥0) (ω : Bool) : ℝ≥0 := if ω then a else 6

/-- Before either state can default the information is trivial; from the first possible
trigger onward it reveals the state. -/
noncomputable def information (a : ℝ≥0) : Filtration ℝ≥0 (inferInstance : MeasurableSpace Bool) where
  seq t := if t < min a 6 then ⊥ else inferInstance
  mono' := by
    intro s t hst
    by_cases ht : t < min a 6
    · simp [ht, hst.trans_lt ht]
    · by_cases hs : s < min a 6 <;> simp [ht, hs]
  le' t := by by_cases ht : t < min a 6 <;> simp [ht]

/-- The funding balance is also the observed credit signal in this finite model. -/
noncomputable def account (a t : ℝ≥0) (ω : Bool) : ℝ :=
  if t < defaultTime a ω then 1 / 2 else if t < 5 then 1 else 2

/-- The account requires only the information available when it takes each value. -/
theorem account_adapted (a : ℝ≥0) : StronglyAdapted (information a) (account a) := by
  intro t
  by_cases ht : t < min a 6
  · have he : account a t = fun _ ↦ (1 / 2 : ℝ) := by
      funext ω
      rcases lt_min_iff.mp ht with ⟨ha, h6⟩
      cases ω <;> simp [account, defaultTime, ha, h6]
    rw [he]
    exact stronglyMeasurable_const
  · change StronglyMeasurable[if t < min a 6 then ⊥ else inferInstance] (account a t)
    rw [ite_eq_right ht]
    exact (measurable_of_finite _).stronglyMeasurable

/-- The sole traded asset is one unit of the funding account. -/
noncomputable def market (a : ℝ≥0) : Market Unit Bool where
  P := FairCoin.law
  𝓕 := information a
  asset _ := account a
  numeraire := account a
  numeraire_pos t ω := by unfold account; split_ifs <;> norm_num
  asset_adapted _ := account_adapted a
  numeraire_adapted := account_adapted a

/-- The scenario law is a pricing measure at every horizon: the deflated asset is one. -/
theorem pricingLaw (a T : ℝ≥0) : (market a).IsPricingMeasure T FairCoin.law := by
  refine ⟨inferInstance, .rfl, .rfl, fun i ↦ ?_⟩
  have h : (market a).deflated i = (fun _ _ ↦ 1) := by
    funext t ω
    exact div_self ((market a).numeraire_pos t ω).ne'
  rw [h]
  exact martingale_const _ _ _

private theorem threshold (a u : ℝ≥0) (ω : Bool) :
    (market a).asset () u ω < 1 ↔ u < defaultTime a ω := by
  change account a u ω < 1 ↔ _
  by_cases h : u < defaultTime a ω
  · norm_num [account, h]
  · by_cases h5 : u < 5 <;> norm_num [account, h, h5]

/-- Whether default has happened by `u` is known at `u`. -/
theorem stoppingDefault (a : ℝ≥0) :
    IsStoppingTime (market a).𝓕 (fun ω ↦ (defaultTime a ω : WithTop ℝ≥0)) :=
  (market a).isStoppingTime_creditDefault (defaultTime a) (threshold a)

/-- The surviving state earns all three coupons and one principal payment. -/
theorem survival_cashflows (a : ℝ≥0) :
    HasCashflows.cashflows note (scenarioAt (market a).asset false) =
      [(1, 6), (3, 6), (5, 6), (5, 100)] := by
  rw [note.cashflows_of_defaultTime _ (defaultTime a false) (fun u ↦ threshold a u false)]
  norm_num [note, defaultTime, List.range_succ]

/-- Default between the first two coupons keeps the first and pays recovery at date two. -/
theorem interim_default_cashflows :
    HasCashflows.cashflows note (scenarioAt (market 2).asset true) =
      [(1, 6), (3, 0), (5, 0), (5, 0), (2, 40)] := by
  rw [note.cashflows_of_defaultTime _ (defaultTime 2 true) (fun u ↦ threshold 2 u true)]
  norm_num [note, defaultTime, List.range_succ]

/-- Default exactly on the first coupon date cancels even that coupon. -/
theorem coupon_date_default_cashflows :
    HasCashflows.cashflows note (scenarioAt (market 1).asset true) =
      [(1, 0), (3, 0), (5, 0), (5, 0), (1, 40)] := by
  rw [note.cashflows_of_defaultTime _ (defaultTime 1 true) (fun u ↦ threshold 1 u true)]
  norm_num [note, defaultTime, List.range_succ]

/-- At maturity default the last coupon and principal are cancelled but recovery settles. -/
theorem maturity_default_cashflows :
    HasCashflows.cashflows note (scenarioAt (market 5).asset true) =
      [(1, 6), (3, 6), (5, 0), (5, 0), (5, 40)] := by
  rw [note.cashflows_of_defaultTime _ (defaultTime 5 true) (fun u ↦ threshold 5 u true)]
  norm_num [note, defaultTime, List.range_succ]

private theorem price_gap (a : ℝ≥0) :
    (market a).price FairCoin.law note - (market a).price FairCoin.law note.maturityRecoveryNote =
      (if a ≤ 5 then ((market a).deflator a true - (market a).deflator 5 true) * 40 else 0) / 2 := by
  rw [(market a).price_creditLinkedNote_sub_maturityRecovery_of_defaultTime FairCoin.law note
    (defaultTime a) (threshold a) Integrable.of_finite Integrable.of_finite, FairCoin.integral_eq]
  norm_num [note, defaultTime]

/-- There is a five-unit price gain from immediate recovery in the interim-default market.
Only the default state receives it, and the discounted recovery there rises from `10` to `20`. -/
theorem interim_default_prices : (market 2).price FairCoin.law note = 72 ∧
    (market 2).price FairCoin.law note.maturityRecoveryNote = 67 := by
  have hp : (market 2).price FairCoin.law note = 72 := by
    rw [(market 2).price_creditLinkedNote_of_defaultTime FairCoin.law note (defaultTime 2) (threshold 2),
      FairCoin.integral_eq]
    norm_num [note, defaultTime, market, account, Market.deflator, Finset.sum_range_succ]
  have hg : (market 2).price FairCoin.law note -
      (market 2).price FairCoin.law note.maturityRecoveryNote = 5 :=
    (price_gap 2).trans (by norm_num [market, account, defaultTime, Market.deflator])
  exact ⟨hp, by linarith only [hp, hg]⟩

/-- Moving default back exactly to the first coupon destroys three units of value in either
term sheet: a six-unit coupon is lost in one of two equally weighted states. -/
theorem coupon_date_default_prices : (market 1).price FairCoin.law note = 69 ∧
    (market 1).price FairCoin.law note.maturityRecoveryNote = 64 := by
  have hp : (market 1).price FairCoin.law note = 69 := by
    rw [(market 1).price_creditLinkedNote_of_defaultTime FairCoin.law note (defaultTime 1) (threshold 1),
      FairCoin.integral_eq]
    norm_num [note, defaultTime, market, account, Market.deflator, Finset.sum_range_succ]
  have hg : (market 1).price FairCoin.law note -
      (market 1).price FairCoin.law note.maturityRecoveryNote = 5 :=
    (price_gap 1).trans (by norm_num [market, account, defaultTime, Market.deflator])
  exact ⟨hp, by linarith only [hp, hg]⟩

/-- Default at maturity erases the final coupon and principal in the default state, but gives
no timing value to immediate recovery, since the two recovery dates coincide. -/
theorem maturity_default_prices : (market 5).price FairCoin.law note = 70 ∧
    (market 5).price FairCoin.law note.maturityRecoveryNote = 70 := by
  have hp : (market 5).price FairCoin.law note = 70 := by
    rw [(market 5).price_creditLinkedNote_of_defaultTime FairCoin.law note (defaultTime 5) (threshold 5),
      FairCoin.integral_eq]
    norm_num [note, defaultTime, market, account, Market.deflator, Finset.sum_range_succ]
  have hg : (market 5).price FairCoin.law note -
      (market 5).price FairCoin.law note.maturityRecoveryNote = 0 :=
    (price_gap 5).trans (by norm_num [market, account, defaultTime, Market.deflator])
  exact ⟨hp, by linarith only [hp, hg]⟩

/-- Deducting only the maturity principal loss overvalues the deferred-recovery note by
`9/4`: it omits the third- and fifth-date coupons forfeited in the default state. -/
theorem principal_loss_alone_misses_coupons :
    (market 2).price FairCoin.law note.promisedBond - (market 2).price FairCoin.law note.maturityPrincipalLoss -
      (market 2).price FairCoin.law note.maturityRecoveryNote = 9 / 4 := by
  rw [(market 2).price_creditLinkedNote_maturityRecovery FairCoin.law note Integrable.of_finite
    Integrable.of_finite Integrable.of_finite]
  have h : (market 2).price FairCoin.law note.extinguishedCoupons = 9 / 4 := by
    rw [Market.price_eq_integral_cashflowPV, FairCoin.integral_eq]
    simp only [Market.cashflowPV, HasCashflows.pathPV_contract]
    rw [note.pathPV_extinguishedCoupons_of_defaultTime _ _ (defaultTime 2 true)
        (fun u ↦ threshold 2 u true),
      note.pathPV_extinguishedCoupons_of_defaultTime _ _ (defaultTime 2 false)
        (fun u ↦ threshold 2 u false)]
    norm_num [note, defaultTime, market, account, Market.deflator, Finset.sum_range_succ]
  linarith

/-- An exchange paying recovery at default and taking back the same cash amount at maturity
is worth five in the interim-default market, even though its net undiscounted payment is zero. -/
theorem interim_recovery_date_swap :
    (market 2).price FairCoin.law note.recoveryAtDefault - (market 2).price FairCoin.law note.recoveryAtMaturity =
      5 := by
  have hi := (market 2).price_creditLinkedNote FairCoin.law note Integrable.of_finite Integrable.of_finite
    Integrable.of_finite Integrable.of_finite Integrable.of_finite
  have hd := (market 2).price_creditLinkedNote_maturityRecovery FairCoin.law note Integrable.of_finite
    Integrable.of_finite Integrable.of_finite
  obtain ⟨h1, h2⟩ := interim_default_prices
  linarith only [hi, hd, h1, h2]

end MathFinLib.Examples.CreditLinkedDebt
