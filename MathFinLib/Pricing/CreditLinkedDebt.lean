/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Contracts.Instruments.CreditLinkedDebt
public import MathFinLib.Pricing.DynamicValue

/-!
# Pricing credit-linked debt

For deferred recovery, subtract the extinguished coupons at their original due dates and the
maturity-dated principal loss from the promised bond. For immediate recovery, add the value of
receiving recovery at default instead of at maturity. The adjustment uses the market's **pathwise**
deflator at both dates, so no independence of credit and interest rates is required. A CDS with an
unmatched settlement date or premium leg cannot replace these adjustments.

## Main results

* `Market.price_creditLinkedNote_maturityRecovery` and `Market.price_creditLinkedNote`: parities
  in the canonical `Market.price`, with integrability of the constituent legs.
* `Market.isStoppingTime_creditDefault` and `Market.price_creditLinkedNote_of_defaultTime`:
  on first-passage paths the default is a stopping time and the price averages the exact
  discounted payments.
* `Market.price_creditLinkedNote_sub_maturityRecovery_of_defaultTime`: the price gap is the
  expected recovery discount gap, restricted to default by maturity.

## References

* [D. Lando, *Credit Risk Modeling*][Lando2004], ch. 5.

## Tags

credit-linked note, recovery timing, credit parity, stopping time, MSC 91G40, JEL G12
-/

@[expose] public section

open MeasureTheory MathFinLib.Contracts
open scoped NNReal

namespace MathFinLib.Market

variable {Ω : Type*} [MeasurableSpace Ω] (M : Market Unit Ω) (Q : Measure Ω)

/-- A first passage with an absorbing credit observation is a stopping time: the event of
having defaulted by `u` is the threshold event in the contemporaneous adapted observation. -/
theorem isStoppingTime_creditDefault (τ : Ω → ℝ≥0)
    (h : ∀ u ω, M.asset () u ω < 1 ↔ u < τ ω) :
    IsStoppingTime M.𝓕 (fun ω ↦ (τ ω : WithTop ℝ≥0)) := by
  intro u
  have he : {ω : Ω | (τ ω : WithTop ℝ≥0) ≤ u} = {ω | 1 ≤ M.asset () u ω} := by
    ext ω
    simpa only [Set.mem_ofPred_eq, WithTop.coe_le_coe, not_lt] using (not_congr (h u ω)).symm
  rw [he]
  exact measurableSet_le measurable_const (M.asset_adapted () u).measurable

/-- Deferred-recovery parity. The terms subtracted from the promised value are the missing
coupons and the loss on principal (both dated as in the original bond). As with `Market.price`,
the financial interpretation requires that `Q` be a pricing measure. -/
theorem price_creditLinkedNote_maturityRecovery (c : CreditLinkedNote)
    (hb : Integrable (M.cashflowPV c.promisedBond) Q)
    (hc : Integrable (M.cashflowPV c.extinguishedCoupons) Q)
    (hl : Integrable (M.cashflowPV c.maturityPrincipalLoss) Q) :
    M.price Q c.maturityRecoveryNote = M.price Q c.promisedBond -
      M.price Q c.extinguishedCoupons - M.price Q c.maturityPrincipalLoss := by
  have hp : M.cashflowPV c.maturityRecoveryNote = fun ω ↦
      M.cashflowPV c.promisedBond ω - M.cashflowPV c.extinguishedCoupons ω -
        M.cashflowPV c.maturityPrincipalLoss ω := by
    funext ω
    simpa only [cashflowPV, HasCashflows.pathPV_contract] using
      c.pathPV_maturityRecoveryNote (fun u ↦ M.deflator u ω) (scenarioAt M.asset ω)
  simp only [price_eq_integral_cashflowPV, hp]
  have hd : Integrable (fun ω ↦ M.cashflowPV c.promisedBond ω -
      M.cashflowPV c.extinguishedCoupons ω) Q := hb.sub hc
  rw [integral_sub hd hl, integral_sub hb hc]

/-- Immediate-recovery parity. Relative to deferred-recovery parity, add the price of recovery
at default and subtract the price of the same recovery at maturity. No claim is made that a
CDS with different cashflow dates or a running premium replicates this difference. -/
theorem price_creditLinkedNote (c : CreditLinkedNote)
    (hb : Integrable (M.cashflowPV c.promisedBond) Q)
    (hc : Integrable (M.cashflowPV c.extinguishedCoupons) Q)
    (hl : Integrable (M.cashflowPV c.maturityPrincipalLoss) Q)
    (hr : Integrable (M.cashflowPV c.recoveryAtDefault) Q)
    (hd : Integrable (M.cashflowPV c.recoveryAtMaturity) Q) :
    M.price Q c = M.price Q c.promisedBond - M.price Q c.extinguishedCoupons -
      M.price Q c.maturityPrincipalLoss +
        (M.price Q c.recoveryAtDefault - M.price Q c.recoveryAtMaturity) := by
  have hm : M.cashflowPV c.maturityRecoveryNote = fun ω ↦
      M.cashflowPV c.promisedBond ω - M.cashflowPV c.extinguishedCoupons ω -
        M.cashflowPV c.maturityPrincipalLoss ω := by
    funext ω
    simpa only [cashflowPV, HasCashflows.pathPV_contract] using
      c.pathPV_maturityRecoveryNote (fun u ↦ M.deflator u ω) (scenarioAt M.asset ω)
  have hp : M.cashflowPV c = fun ω ↦ M.cashflowPV c.maturityRecoveryNote ω +
      (M.cashflowPV c.recoveryAtDefault ω - M.cashflowPV c.recoveryAtMaturity ω) := by
    funext ω
    have ht : M.cashflowPV c ω - M.cashflowPV c.maturityRecoveryNote ω =
        M.cashflowPV c.recoveryAtDefault ω - M.cashflowPV c.recoveryAtMaturity ω := by
      simpa only [cashflowPV, HasCashflows.pathPV_contract] using
        c.pathPV_recoveryTiming (fun u ↦ M.deflator u ω) (scenarioAt M.asset ω)
    linarith only [ht]
  have hi : Integrable (M.cashflowPV c.maturityRecoveryNote) Q := by
    rw [hm]
    exact (hb.sub hc).sub hl
  rw [← M.price_creditLinkedNote_maturityRecovery Q c hb hc hl]
  simp only [price_eq_integral_cashflowPV, hp]
  have hd' : Integrable (fun ω ↦ M.cashflowPV c.recoveryAtDefault ω -
      M.cashflowPV c.recoveryAtMaturity ω) Q := hr.sub hd
  rw [integral_add hi hd', integral_sub hr hd]

/-- Price kernel on an absorbing first-passage model. The expression is an expectation when
integrable, and a price under a pricing measure. The numéraire can depend on the credit state. -/
theorem price_creditLinkedNote_of_defaultTime (c : CreditLinkedNote) (τ : Ω → ℝ≥0)
    (h : ∀ u ω, M.asset () u ω < 1 ↔ u < τ ω) :
    M.price Q c = ∫ ω,
      (∑ i ∈ Finset.range c.count,
        M.deflator (c.couponDate i) ω * (if c.couponDate i < τ ω then c.coupon i else 0)) +
      M.deflator c.maturity ω * (if c.maturity < τ ω then c.face else 0) +
      (if τ ω ≤ c.maturity then M.deflator (τ ω) ω * c.recovery else 0) ∂Q := by
  rw [price_eq_integral_cashflowPV]
  exact integral_congr_ae (ae_of_all _ fun ω ↦
    c.pathPV_of_defaultTime (fun u ↦ M.deflator u ω) (scenarioAt M.asset ω) (τ ω)
      (fun u ↦ h u ω))

/-- With integrable note values, the price difference between immediate and deferred recovery
is the mean discounted timing difference on default by maturity. In particular, default at
maturity contributes exactly zero to this difference. -/
theorem price_creditLinkedNote_sub_maturityRecovery_of_defaultTime (c : CreditLinkedNote)
    (τ : Ω → ℝ≥0) (h : ∀ u ω, M.asset () u ω < 1 ↔ u < τ ω)
    (hi : Integrable (M.cashflowPV c) Q)
    (hd : Integrable (M.cashflowPV c.maturityRecoveryNote) Q) :
    M.price Q c - M.price Q c.maturityRecoveryNote = ∫ ω,
      (if τ ω ≤ c.maturity then (M.deflator (τ ω) ω - M.deflator c.maturity ω) * c.recovery
        else 0) ∂Q := by
  simp only [price_eq_integral_cashflowPV]
  rw [← integral_sub hi hd]
  exact integral_congr_ae (ae_of_all _ fun ω ↦ by
    simpa only [cashflowPV, HasCashflows.pathPV_contract] using
      c.pathPV_recoveryTiming_of_defaultTime (fun u ↦ M.deflator u ω) (scenarioAt M.asset ω)
        (τ ω) (fun u ↦ h u ω))

end MathFinLib.Market
