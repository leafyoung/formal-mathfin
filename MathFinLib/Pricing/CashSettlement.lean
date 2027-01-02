/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Contracts.Instruments.DelayedSettlement
public import MathFinLib.Contracts.Instruments.StructuredNotes
public import MathFinLib.Pricing.Market
import MathFinLib.Probability.Analysis.CondExpAgree

/-!
# Pricing amounts fixed before settlement

A known amount is valued on its fixing date by multiplying it by the price of a bond paying one
at settlement. The date-zero price averages this product after deflation to zero. This works with
stochastic rates: the known amount need not be independent of the settlement bond, and neither
may its conditional bond price be replaced by an unconditional average. Signed cashflows and
coincident fixing and settlement dates are allowed. For an unsorted schedule the same identity
holds separately on each leg, with no joint integrability requirement beyond finitely many
integrable legs.

## Main results

* `Market.price_pay_atFixing`: one cashflow whose payoff is known on the fixing date.
* `Market.price_payFlows_atFixings`: heterogeneous fixings, settlement dates and payoffs.
* `Market.price_delayedCashCall`, `Market.price_rangeAccrual`: a delayed call and a range schedule.

## References

* [J. Hull, *Options, Futures, and Other Derivatives*][Hull], interest rates and forward valuation.

## Tags

fixing, cash settlement, zero-coupon bond, range accrual, stochastic rates, MSC 91G20, JEL G13
-/

@[expose] public section

open MeasureTheory MathFinLib.Contracts
open scoped NNReal

namespace MathFinLib.Market

variable {ι Ω : Type*} {m : MeasurableSpace Ω} {M : Market ι Ω} {Q : Measure Ω}
  [IsFiniteMeasure Q]

/-- A cashflow priced from its fixing-date payoff and the settlement bond. Only its discounted
payoff needs to be integrable; the payoff on its own can be unbounded or fail to be integrable. -/
theorem price_pay_atFixing {fixing payment : ℝ≥0} {a : Payoff ι}
    (hobs : ∀ p ∈ a.obsList, p.2 ≤ fixing) (hD : Integrable (M.deflator payment) Q)
    (hint : Integrable (fun ω ↦ M.deflator payment ω * a.eval (scenarioAt M.asset ω)) Q) :
    M.price Q (.pay payment a) = ∫ ω, a.eval (scenarioAt M.asset ω) *
      (M.deflator fixing ω * M.priceAt Q fixing (zeroCouponBond payment) ω) ∂Q := by
  let amount : Ω → ℝ := fun ω ↦ a.eval (scenarioAt M.asset ω)
  have hm : Measurable[M.𝓕 fixing] amount :=
    a.measurable_eval_of_obsList_le M.asset (fun j u ↦ (M.asset_adapted j u).measurable) hobs
  have hprod : Integrable (fun ω ↦ amount ω * M.deflator payment ω) Q :=
    hint.congr (.of_forall fun _ ↦ mul_comm _ _)
  have hce := integral_mul_condExp_of_integrable (M.𝓕.le fixing) hD hm hprod
  simp only [price_contract, Contract.value_pay, M.deflator_mul_priceAt, pathPV_zeroCouponBond]
  exact (hce.trans (integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _))).symm

/-- The settlement identity leg by leg. The observation condition is checked at each fixing,
not at the last date of the schedule. In a contract each fixing is at or before its payment. -/
theorem price_payFlows_atFixings (fixing payment : ℕ → ℝ≥0) (a : ℕ → Payoff ι) (n : ℕ)
    (hobs : ∀ j < n, ∀ p ∈ (a j).obsList, p.2 ≤ fixing j)
    (hD : ∀ j < n, Integrable (M.deflator (payment j)) Q)
    (hint : ∀ j < n, Integrable
      (fun ω ↦ M.deflator (payment j) ω * (a j).eval (scenarioAt M.asset ω)) Q) :
    M.price Q (payFlows payment a n) = ∑ j ∈ Finset.range n,
      ∫ ω, (a j).eval (scenarioAt M.asset ω) *
        (M.deflator (fixing j) ω * M.priceAt Q (fixing j) (zeroCouponBond (payment j)) ω) ∂Q := by
  rw [price_contract, Contract.value_payFlows _ _ _ _ _ _ hint]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' := Finset.mem_range.mp hj
  exact price_pay_atFixing (hobs j hj') (hD j hj') (hint j hj')

/-- The range accrual is a strip of discounts to the individual settlement dates, conditioned
at each fixing and paid only when that fixing is in `(lo, hi]`. -/
theorem price_rangeAccrual (i : ι) (fixing payment : ℕ → ℝ≥0) (lo hi : ℝ)
    (amount : ℕ → ℝ) (n : ℕ) (hD : ∀ j < n, Integrable (M.deflator (payment j)) Q) :
    M.price Q (rangeAccrual i fixing payment lo hi amount n) = ∑ j ∈ Finset.range n,
      ∫ ω, (if lo < M.asset i (fixing j) ω ∧ M.asset i (fixing j) ω ≤ hi then amount j else 0) *
        (M.deflator (fixing j) ω * M.priceAt Q (fixing j) (zeroCouponBond (payment j)) ω) ∂Q := by
  have hobs (j : ℕ) :
      ∀ p ∈ (rangeCoupon i (fixing j) lo hi (amount j)).obsList, p.2 ≤ fixing j := by
    simp [rangeCoupon, Payoff.obsList]
  have hint (j : ℕ) (hj : j < n) : Integrable (fun ω ↦ M.deflator (payment j) ω *
      (rangeCoupon i (fixing j) lo hi (amount j)).eval (scenarioAt M.asset ω)) Q := by
    have hm := M.measurable_asset i (fixing j)
    have he : MeasurableSet {ω | lo < M.asset i (fixing j) ω ∧ M.asset i (fixing j) ω ≤ hi} :=
      (measurableSet_lt measurable_const hm).inter (measurableSet_le hm measurable_const)
    refine (((hD j hj).mul_const (amount j)).indicator he).congr (.of_forall fun ω ↦ ?_)
    by_cases h : lo < M.asset i (fixing j) ω ∧ M.asset i (fixing j) ω ≤ hi <;>
      simp [eval_rangeCoupon, scenarioAt, h]
  unfold rangeAccrual
  rw [price_payFlows_atFixings fixing payment _ n (fun j _ ↦ hobs j) hD hint]
  refine Finset.sum_congr rfl fun j _ ↦ integral_congr_ae (.of_forall fun ω ↦ ?_)
  by_cases h : lo < M.asset i (fixing j) ω ∧ M.asset i (fixing j) ω ≤ hi <;>
    simp [eval_rangeCoupon, scenarioAt, h]

/-- A delayed cash call is priced using the discount to its settlement, not the discount to
expiry. With payment at expiry the contract is the ordinary European call. -/
theorem price_delayedCashCall {M : Market Unit Ω} {fixing payment : ℝ≥0} (K : ℝ)
    (hD : Integrable (M.deflator payment) Q)
    (hS : Integrable (fun ω ↦ M.deflator payment ω * M.asset () fixing ω) Q) :
    M.price Q (delayedCashCall K fixing payment) = ∫ ω, max (M.asset () fixing ω - K) 0 *
      (M.deflator fixing ω * M.priceAt Q fixing (zeroCouponBond payment) ω) ∂Q := by
  have h := price_pay_atFixing (M := M) (Q := Q) (fixing := fixing) (payment := payment)
    (a := europeanCallPayoff K fixing) (by simp [europeanCallPayoff, Payoff.obsList]) hD
  refine h ?_
  simpa only [europeanCallPayoff, Payoff.eval, scenarioAt,
    mul_max_of_nonneg _ _ (M.deflator_pos payment _).le, mul_zero, mul_sub, Pi.sub_apply] using
    (hS.sub (hD.mul_const K)).pos_part

end MathFinLib.Market
