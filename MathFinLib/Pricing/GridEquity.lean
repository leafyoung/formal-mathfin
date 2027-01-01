/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Contracts.Instruments.GridEquity
public import MathFinLib.Pricing.StructuredNotes

/-!
# Canonical prices for grid equity instruments

For a price interpretation, use a pricing measure through settlement and observations no
later than maturity. The integral identities themselves do not require these restrictions.

## Main results

* `Market.price_barrierReverseConvertible`: funding less the activated put price.
* `Market.price_reverseConvertible_le_barrierReverseConvertible`: restricting loss raises value.
* `Market.price_discreteLookbackCall_mono`: finer grids cannot lower the lookback price.
* `Market.price_europeanCall_le_discreteLookbackCall`: maturity-only monitoring gives the call.

## References

* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], exotic options.

## Tags

discrete monitoring, barrier protection, lookback dominance, MSC 91G20, JEL G13
-/

@[expose] public section

open MeasureTheory MathFinLib.Contracts
open scoped NNReal

namespace MathFinLib.Market
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} (M : Market Unit Ω) (Q : Measure Ω) {t T : ℝ≥0}

private theorem deflated_put_bounds (B K : ℝ) (ts : List ℝ≥0) (ω : Ω) :
    M.deflator T ω *
      (downAndInPayoff B (europeanPutPayoff K T) () t ts).eval (scenarioAt M.asset ω) ∈
      Set.Icc 0 (M.deflator T ω * (europeanPutPayoff K T).eval (scenarioAt M.asset ω)) := by
  rw [eval_downAndInPayoff]
  have hz := mul_nonneg (M.deflator_pos T ω).le (le_max_right (K - M.asset () T ω) 0)
  split_ifs
  · exact ⟨hz, le_rfl⟩
  · rw [mul_zero]; exact ⟨le_rfl, hz⟩

private theorem integrable_gridPut (B K : ℝ) (ts : List ℝ≥0)
    (hPut : Integrable
      (fun ω ↦ M.deflator T ω * (europeanPutPayoff K T).eval (scenarioAt M.asset ω)) Q) :
    Integrable (fun ω ↦ M.deflator T ω *
      (downAndInPayoff B (europeanPutPayoff K T) () t ts).eval (scenarioAt M.asset ω)) Q := by
  have hm := (downAndInPayoff B (europeanPutPayoff K T) () t ts).measurable_eval
    M.asset M.measurable_asset
  exact hPut.mono_nonneg ((M.measurable_deflator T).mul hm).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ (M.deflated_put_bounds (t := t) B K ts ω).1)
    (ae_of_all _ fun ω ↦ (M.deflated_put_bounds (t := t) B K ts ω).2)

/-- A face-and-coupon zero-coupon payment funded in part by writing an activated put. -/
theorem price_barrierReverseConvertible (face coupon q K B : ℝ) (ts : List ℝ≥0)
    (hD : Integrable (M.deflator T) Q)
    (hPut : Integrable
      (fun ω ↦ M.deflator T ω * (europeanPutPayoff K T).eval (scenarioAt M.asset ω)) Q) :
    M.price Q (barrierReverseConvertible face coupon q K B t T ts) =
      (face + coupon) * M.price Q (zeroCouponBond T) -
        q * M.price Q (downAndIn B (europeanPutPayoff K T) () t T ts) := by
  rw [price_zeroCouponBond]
  simp only [barrierReverseConvertible, price_contract, Contract.value_eq_integral, downAndIn,
    Contract.pathPV_both, Contract.pathPV_scale, Contract.pathPV_pay, Payoff.eval]
  rw [integral_add (hD.mul_const _) ((M.integrable_gridPut Q (t := t) B K ts hPut).const_mul (-q)),
    integral_mul_const, integral_const_mul, mul_comm (∫ ω, M.deflator T ω ∂Q) (face + coupon),
    neg_mul, ← sub_eq_add_neg]

/-- Restricting where the embedded short put pays raises the note's price for `q ≥ 0`. -/
theorem price_reverseConvertible_le_barrierReverseConvertible (face coupon q K B : ℝ)
    (ts : List ℝ≥0) (hq : 0 ≤ q) (hD : Integrable (M.deflator T) Q)
    (hS : Integrable (fun ω ↦ M.deflator T ω * M.asset () T ω) Q) :
    M.price Q (reverseConvertible face coupon q K T) ≤
      M.price Q (barrierReverseConvertible face coupon q K B t T ts) := by
  have hPut : Integrable
      (fun ω ↦ M.deflator T ω * (europeanPutPayoff K T).eval (scenarioAt M.asset ω)) Q := by
    simpa only [europeanPutPayoff, Payoff.eval, scenarioAt,
      mul_max_of_nonneg _ _ (M.deflator_pos T _).le, mul_zero, mul_sub, Pi.sub_apply]
      using ((hD.mul_const K).sub hS).pos_part
  rw [price_reverseConvertible hD hS, M.price_barrierReverseConvertible Q _ _ _ _ _ _ hD hPut]
  refine sub_le_sub_left (mul_le_mul_of_nonneg_left ?_ hq) _
  simp only [downAndIn, europeanPut, price_contract, Contract.value_pay]
  exact integral_mono (M.integrable_gridPut Q (t := t) B K ts hPut) hPut
    fun ω ↦ (M.deflated_put_bounds (t := t) (T := T) B K ts ω).2

/-- Refining a monitoring grid cannot lower its integrable lookback price. -/
theorem price_discreteLookbackCall_mono (K : ℝ) {ts us : List ℝ≥0} (h : T :: ts ⊆ T :: us)
    (ht : Integrable (fun ω ↦
      (discreteLookbackCall K T ts).pathPV (fun u ↦ M.deflator u ω) (scenarioAt M.asset ω)) Q)
    (hu : Integrable (fun ω ↦
      (discreteLookbackCall K T us).pathPV (fun u ↦ M.deflator u ω) (scenarioAt M.asset ω)) Q) :
    M.price Q (discreteLookbackCall K T ts) ≤ M.price Q (discreteLookbackCall K T us) := by
  simp only [price_contract, Contract.value_eq_integral]
  refine integral_mono ht hu fun ω ↦ ?_
  simp only [discreteLookbackCall, Contract.pathPV_pay, Payoff.call, Payoff.eval]
  exact mul_le_mul_of_nonneg_left
    (max_le_max (sub_le_sub_right (Payoff.eval_obsMax_mono (scenarioAt M.asset ω) () T h) K) le_rfl)
    (M.deflator_pos T ω).le

/-- The European call is the lookback with only maturity monitored. -/
theorem price_europeanCall_le_discreteLookbackCall (K : ℝ) (us : List ℝ≥0)
    (hv : Integrable (fun ω ↦
      (europeanCall K T).pathPV (fun u ↦ M.deflator u ω) (scenarioAt M.asset ω)) Q)
    (hu : Integrable (fun ω ↦
      (discreteLookbackCall K T us).pathPV (fun u ↦ M.deflator u ω) (scenarioAt M.asset ω)) Q) :
    M.price Q (europeanCall K T) ≤ M.price Q (discreteLookbackCall K T us) :=
  M.price_discreteLookbackCall_mono Q K (ts := [])
    (by intro u h; exact List.mem_cons.mpr (Or.inl (List.mem_singleton.mp h))) hv hu
end MathFinLib.Market
