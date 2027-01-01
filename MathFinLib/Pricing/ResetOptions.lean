/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Contracts.Instruments.ResetOptions
public import MathFinLib.Pricing.DynamicValue

/-!
# Canonical prices for cliquets and resetting coupons

The contracts use `Market.price` and the usual market deflator. The local clamps bound each
payment, so integrability of the deflators at the actual payment dates suffices; no return
moment, independence, or return distribution assumption is needed. The cashflow input results
check that the returns are observed by settlement. As elsewhere for `Market.price`, interpreting
the integral as an arbitrage-consistent price requires a pricing measure through the payment
horizon. Using a return as an auxiliary observation does not make its quote a traded asset.

## Main results

* `Market.price_cliquet_of_simple_returns`: identifies the required observation with the
  economic start-to-end simple return.
* `Market.price_cliquet_eq_unfloored_add_put`, `Market.price_cliquet_eq_unfloored_iff`,
  `Market.price_cliquet_bounds`: the price of the aggregate guarantee, when it is zero,
  and distribution-free bounds.
* `Market.price_resetCouponStrip_sub_unfloored`: the price effect of settling clamped returns
  at individual coupon dates instead of together at maturity.
* `Market.cashflowValueInputs_cliquet`, `Market.cashflowValueInputs_resetCouponStrip`:
  settlement-adapted, integrable cashflow inputs to dynamic valuation.

## References

* [J. Hull, *Options, Futures, and Other Derivatives*][Hull], exotic options.

## Tags

cliquet, global floor, discount timing, resetting coupons, MSC 91G20, JEL G13
-/

@[expose] public section

open MeasureTheory MathFinLib.Contracts
open scoped NNReal BigOperators

namespace MathFinLib.Market

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω} (M : Market ι Ω) (Q : Measure Ω)
  (p : ReturnResets ι) {lo hi : ℝ} {T : ℝ≥0}

/-- The deflated local coupon is integrable even when the observed return has no mean. -/
theorem integrable_deflated_resetCoupon (h : lo ≤ hi) (j : ℕ)
    (hD : Integrable (M.deflator T) Q) :
    Integrable (fun ω ↦ M.deflator T ω * (p.coupon lo hi j).eval (scenarioAt M.asset ω)) Q := by
  let K := max |lo| |hi|
  have hK : 0 ≤ K := (abs_nonneg lo).trans (le_max_left _ _)
  have hlo : -K ≤ lo := (neg_le_neg (le_max_left |lo| |hi|)).trans (neg_abs_le lo)
  have hhi : hi ≤ K := (le_abs_self hi).trans (le_max_right _ _)
  refine (hD.mul_const K).mono ((M.measurable_deflator T).mul
    ((p.coupon lo hi j).measurable_eval M.asset M.measurable_asset)).aestronglyMeasurable ?_
  refine ae_of_all _ fun ω ↦ ?_
  obtain ⟨hl, hu⟩ := p.coupon_bounds h j (scenarioAt M.asset ω)
  simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hK]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨hlo.trans hl, hu.trans hhi⟩) (abs_nonneg _)

private theorem integrable_deflated_resetAggregate (h : lo ≤ hi) (n : ℕ)
    (hD : Integrable (M.deflator T) Q) :
    Integrable (fun ω ↦ M.deflator T ω * (p.aggregate lo hi n).eval (scenarioAt M.asset ω)) Q := by
  simp only [p.eval_aggregate, Finset.mul_sum]
  exact integrable_finsetSum _ fun j _ ↦ M.integrable_deflated_resetCoupon Q p h j hD

private theorem integrable_deflated_cliquet (h : lo ≤ hi) (floor : ℝ) (n : ℕ)
    (hD : Integrable (M.deflator T) Q) : Integrable (fun ω ↦ M.deflator T ω *
      max floor ((p.aggregate lo hi n).eval (scenarioAt M.asset ω))) Q := by
  have hs := (hD.mul_const floor).sup (M.integrable_deflated_resetAggregate Q p h n hD)
  refine hs.congr (ae_of_all _ fun ω ↦ ?_)
  exact (mul_max_of_nonneg _ _ (M.deflator_pos T ω).le).symm

private theorem integrable_deflated_aggregatePut (h : lo ≤ hi) (floor : ℝ) (n : ℕ)
    (hD : Integrable (M.deflator T) Q) : Integrable (fun ω ↦ M.deflator T ω *
      ((p.aggregate lo hi n).put floor).eval (scenarioAt M.asset ω)) Q := by
  have hs := ((hD.mul_const floor).sub (M.integrable_deflated_resetAggregate Q p h n hD)).pos_part
  simpa only [Payoff.eval, mul_max_of_nonneg _ _ (M.deflator_pos T _).le, mul_zero, mul_sub,
    Pi.sub_apply] using hs

/-- Observe every reset before or at maturity to use the cliquet in dynamic cashflow valuation. -/
theorem cashflowValueInputs_cliquet (h : lo ≤ hi) (floor : ℝ) (n : ℕ)
    (hobs : ∀ j < n, p.fixing j ≤ T) (hD : Integrable (M.deflator T) Q) :
    M.CashflowValueInputs Q (cliquet p lo hi floor n T) := by
  unfold cliquet
  refine CashflowValueInputs.pay ?_ (M.integrable_deflated_cliquet Q p h floor n hD)
  intro u hu
  simp only [Payoff.obsList, List.nil_append, p.obsList_aggregate] at hu
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hu
  exact hobs j (List.mem_range.mp hj)

/-- Each coupon's fixing must be known by that coupon's own settlement. -/
theorem cashflowValueInputs_resetCouponStrip (payment : ℕ → ℝ≥0) (h : lo ≤ hi) (n : ℕ)
    (hobs : ∀ j < n, p.fixing j ≤ payment j)
    (hD : ∀ j < n, Integrable (M.deflator (payment j)) Q) :
    M.CashflowValueInputs Q (resetCouponStrip p payment lo hi n) := by
  unfold resetCouponStrip
  apply CashflowValueInputs.payFlows
  · intro j hj u hu
    rw [p.obsList_coupon, List.mem_singleton] at hu
    rw [hu]
    exact hobs j hj
  · exact fun j hj ↦ M.integrable_deflated_resetCoupon Q p h j (hD j hj)

/-- Discount the globally floored sum at the terminal date, not at the reset dates. -/
theorem price_cliquet (floor : ℝ) (n : ℕ) :
    M.price Q (cliquet p lo hi floor n T) = ∫ ω, M.deflator T ω *
      max floor (∑ j ∈ Finset.range n, (p.coupon lo hi j).eval (scenarioAt M.asset ω)) ∂Q := by
  rw [cliquet, price_contract, Contract.value_pay]
  simp only [Payoff.eval, p.eval_aggregate]

/-- For a simple return on a level series `S`, the fixing channel must match
`S(fixing j) / S(start j) - 1` for the very same period, not `S(fixing j)` or a rate
requiring a day-count conversion. The start level is positive; in the term sheet `start j`
precedes `fixing j`. This result makes no assertion that the level series or return is traded. -/
theorem price_cliquet_of_simple_returns (floor : ℝ) (n : ℕ) (start : ℕ → ℝ≥0)
    (S : ℝ≥0 → Ω → ℝ) (hmatch : ∀ᵐ ω ∂Q, ∀ j < n, 0 < S (start j) ω ∧
      M.asset (p.index j) (p.fixing j) ω = S (p.fixing j) ω / S (start j) ω - 1) :
    M.price Q (cliquet p lo hi floor n T) = ∫ ω, M.deflator T ω * max floor
      (∑ j ∈ Finset.range n, min (max (S (p.fixing j) ω / S (start j) ω - 1) lo) hi) ∂Q := by
  rw [M.price_cliquet Q p floor n]
  apply integral_congr_ae
  filter_upwards [hmatch] with ω hω
  have hs : (∑ j ∈ Finset.range n, (p.coupon lo hi j).eval (scenarioAt M.asset ω)) =
      ∑ j ∈ Finset.range n, min (max (S (p.fixing j) ω / S (start j) ω - 1) lo) hi :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [p.eval_coupon, scenarioAt, (hω j (Finset.mem_range.mp hj)).2]
  rw [hs]

/-- The unfloored cliquet is linear in the realized clamped coupons, all at maturity. -/
theorem price_cliquetUnfloored (n : ℕ) : M.price Q (cliquetUnfloored p lo hi n T) =
    ∫ ω, M.deflator T ω * (p.aggregate lo hi n).eval (scenarioAt M.asset ω) ∂Q := by
  rw [cliquetUnfloored, price_contract, Contract.value_pay]

/-- The floor costs the price of a single put on the aggregate of the locally clamped returns. -/
theorem price_cliquet_eq_unfloored_add_put (h : lo ≤ hi) (floor : ℝ) (n : ℕ)
    (hD : Integrable (M.deflator T) Q) : M.price Q (cliquet p lo hi floor n T) =
      M.price Q (cliquetUnfloored p lo hi n T) +
      M.price Q (Contract.pay T ((p.aggregate lo hi n).put floor)) := by
  rw [M.price_eq_of_equiv Q (cliquet_equiv_unfloored_both_put p lo hi floor n T)]
  simp only [price_contract]
  apply Contract.value_both
  · simpa only [cliquetUnfloored, Contract.pathPV_pay] using
      M.integrable_deflated_resetAggregate Q p h n hD
  · simpa only [Contract.pathPV_pay] using M.integrable_deflated_aggregatePut Q p h floor n hD

/-- The floor is free exactly when it does not raise the payment, almost surely under the law.
In particular `floor ≤ n * lo` is sufficient by `ReturnResets.aggregate_bounds`. -/
theorem price_cliquet_eq_unfloored_iff (h : lo ≤ hi) (floor : ℝ) (n : ℕ)
    (hD : Integrable (M.deflator T) Q) :
    M.price Q (cliquet p lo hi floor n T) = M.price Q (cliquetUnfloored p lo hi n T) ↔
      ∀ᵐ ω ∂Q, floor ≤ (p.aggregate lo hi n).eval (scenarioAt M.asset ω) := by
  rw [M.price_cliquet_eq_unfloored_add_put Q p h floor n hD]
  have hz : M.price Q (cliquetUnfloored p lo hi n T) +
        M.price Q (Contract.pay T ((p.aggregate lo hi n).put floor)) =
        M.price Q (cliquetUnfloored p lo hi n T) ↔
      M.price Q (Contract.pay T ((p.aggregate lo hi n).put floor)) = 0 :=
    ⟨fun he ↦ by linarith only [he], fun he ↦ by rw [he, add_zero]⟩
  rw [hz, price_contract, Contract.value_pay]
  simp only [Payoff.eval]
  have hi' : Integrable (fun ω ↦ M.deflator T ω *
      max (floor - (p.aggregate lo hi n).eval (scenarioAt M.asset ω)) 0) Q := by
    simpa only [Payoff.eval] using M.integrable_deflated_aggregatePut Q p h floor n hD
  rw [integral_eq_zero_iff_of_nonneg
    (fun ω ↦ mul_nonneg (M.deflator_pos T ω).le (le_max_right _ _)) hi']
  constructor
  · intro he
    filter_upwards [he] with ω hω
    have hz' : max (floor - (p.aggregate lo hi n).eval (scenarioAt M.asset ω)) 0 = 0 :=
      (mul_eq_zero.mp hω).resolve_left (M.deflator_pos T ω).ne'
    exact sub_nonpos.mp ((le_max_left _ _).trans_eq hz')
  · intro he
    filter_upwards [he] with ω hω
    simp only [max_eq_right (sub_nonpos.mpr hω), mul_zero, Pi.zero_apply]

/-- The globally floored price is at least the unfloored price and the discounted global floor;
its upper bound is the discounted larger of the global floor and the sum of the local caps. -/
theorem price_cliquet_bounds (h : lo ≤ hi) (floor : ℝ) (n : ℕ)
    (hD : Integrable (M.deflator T) Q) :
    max (M.price Q (cliquetUnfloored p lo hi n T)) (floor * M.price Q (zeroCouponBond T)) ≤
      M.price Q (cliquet p lo hi floor n T) ∧
      M.price Q (cliquet p lo hi floor n T) ≤
        max floor ((n : ℝ) * hi) * M.price Q (zeroCouponBond T) := by
  have hconst (x : ℝ) : x * M.price Q (zeroCouponBond T) = ∫ ω, M.deflator T ω * x ∂Q := by
    rw [price_zeroCouponBond, integral_mul_const, mul_comm]
  simp only [M.price_cliquet Q p, ← p.eval_aggregate, M.price_cliquetUnfloored Q p, hconst]
  have hf := M.integrable_deflated_cliquet Q p h floor n hD
  exact ⟨max_le
    (integral_mono (M.integrable_deflated_resetAggregate Q p h n hD) hf fun ω ↦
      mul_le_mul_of_nonneg_left (le_max_right _ _) (M.deflator_pos T ω).le)
    (integral_mono (hD.mul_const floor) hf fun ω ↦
      mul_le_mul_of_nonneg_left (le_max_left _ _) (M.deflator_pos T ω).le),
    integral_mono hf (hD.mul_const _) fun ω ↦
      mul_le_mul_of_nonneg_left (max_le_max le_rfl
        (p.aggregate_bounds h n (scenarioAt M.asset ω)).2) (M.deflator_pos T ω).le⟩

/-- The strip price sums the local coupon prices at their own settlement dates. -/
theorem price_resetCouponStrip (payment : ℕ → ℝ≥0) (h : lo ≤ hi) (n : ℕ)
    (hD : ∀ j < n, Integrable (M.deflator (payment j)) Q) :
    M.price Q (resetCouponStrip p payment lo hi n) = ∑ j ∈ Finset.range n,
      M.price Q (Contract.pay (payment j) (p.coupon lo hi j)) := by
  simp only [resetCouponStrip, price_contract]
  exact Contract.value_payFlows Q M.deflator M.asset payment (p.coupon lo hi) n
    fun j hj ↦ M.integrable_deflated_resetCoupon Q p h j (hD j hj)

/-- With no global floor, the price decomposes into local coupon prices all settled at `T`.
This uses linearity, not independence. -/
theorem price_cliquetUnfloored_eq_sum (h : lo ≤ hi) (n : ℕ) (hD : Integrable (M.deflator T) Q) :
    M.price Q (cliquetUnfloored p lo hi n T) = ∑ j ∈ Finset.range n,
      M.price Q (Contract.pay T (p.coupon lo hi j)) := by
  rw [M.price_eq_of_equiv Q (cliquetUnfloored_equiv_strip p lo hi n T),
    M.price_resetCouponStrip Q p (fun _ ↦ T) h n (fun _ _ ↦ hD)]

/-- Moving each clamped coupon to its own payment date is valued using the difference of
its own deflator and the maturity deflator, multiplied by that coupon on the same path.
With stochastic deflators, a marginal return law need not determine even a single coupon price. -/
theorem price_resetCouponStrip_sub_unfloored (payment : ℕ → ℝ≥0) (h : lo ≤ hi) (n : ℕ)
    (hD : ∀ j < n, Integrable (M.deflator (payment j)) Q) (hT : Integrable (M.deflator T) Q) :
    M.price Q (resetCouponStrip p payment lo hi n) - M.price Q (cliquetUnfloored p lo hi n T) =
      ∑ j ∈ Finset.range n, ∫ ω, (M.deflator (payment j) ω - M.deflator T ω) *
        (p.coupon lo hi j).eval (scenarioAt M.asset ω) ∂Q := by
  rw [M.price_resetCouponStrip Q p payment h n hD, M.price_cliquetUnfloored_eq_sum Q p h n hT,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [price_contract, Contract.value_pay, price_contract, Contract.value_pay]
  simp only [sub_mul]
  exact (integral_sub (M.integrable_deflated_resetCoupon Q p h j (hD j (Finset.mem_range.mp hj)))
    (M.integrable_deflated_resetCoupon Q p h j hT)).symm

end MathFinLib.Market
