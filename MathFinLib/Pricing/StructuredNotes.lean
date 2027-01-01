/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Contracts.Instruments.StructuredNotes
public import MathFinLib.Pricing.Market

/-!
# Prices of funded option notes

Bond, call and put prices in the same market give the price of each funded note, including a
buffered note whose upside is capped. The deflator and deflated stock at maturity are assumed
integrable. The formulas do not assume constant rates or a distribution of the stock.

## Main results

* `Market.price_participationNote`: face payment plus call participation.
* `Market.price_reverseConvertible`: face and coupon less the written puts.
* `Market.price_bufferedNote`: face plus a call less the lower-strike put.
* `Market.price_cappedBufferedNote`: capping upside sells one further call.
* `Market.price_reverseConvertible_eq_face_iff`: the coupon finances the written puts exactly
  when the note and its face payment have the same price.

## References

* [J. Hull, *Options, Futures, and Other Derivatives*][Hull], option portfolios.

## Tags

structured notes, option replication, reverse convertible, capped participation, MSC 91G20
-/

@[expose] public section

open MeasureTheory MathFinLib.Contracts
open scoped NNReal

namespace MathFinLib.Market

variable {Ω : Type*} {m : MeasurableSpace Ω} {M : Market Unit Ω} {Q : Measure Ω}
  {T : ℝ≥0}

private theorem integrable_call_pathPV (hD : Integrable (M.deflator T) Q)
    (hS : Integrable (fun ω ↦ M.deflator T ω * M.asset () T ω) Q) (K : ℝ) :
    Integrable (fun ω ↦ (europeanCall K T).pathPV (fun t ↦ M.deflator t ω)
      (scenarioAt M.asset ω)) Q := by
  have h := (hS.sub (hD.mul_const K)).pos_part
  simpa only [europeanCall, europeanCallPayoff, Contract.pathPV_pay, Payoff.eval, scenarioAt,
    mul_max_of_nonneg _ _ (M.deflator_pos T _).le, mul_zero, mul_sub, Pi.sub_apply]
    using h

private theorem integrable_put_pathPV (hD : Integrable (M.deflator T) Q)
    (hS : Integrable (fun ω ↦ M.deflator T ω * M.asset () T ω) Q) (K : ℝ) :
    Integrable (fun ω ↦ (europeanPut K T).pathPV (fun t ↦ M.deflator t ω)
      (scenarioAt M.asset ω)) Q := by
  have h := ((hD.mul_const K).sub hS).pos_part
  simpa only [europeanPut, europeanPutPayoff, Contract.pathPV_pay, Payoff.eval, scenarioAt,
    mul_max_of_nonneg _ _ (M.deflator_pos T _).le, mul_zero, mul_sub, Pi.sub_apply]
    using h

private theorem price_const_payment (a : ℝ) :
    M.price Q (.pay T (.const a) : Contract Unit) = a * M.price Q (zeroCouponBond T) := by
  rw [price_contract, Contract.value_pay, price_zeroCouponBond]
  simp only [Payoff.eval]
  exact integral_mul_const a _ |>.trans (mul_comm _ _)

private theorem price_add_scaled_leg (a b : Contract Unit) (q : ℝ)
    (ha : Integrable (fun ω ↦ a.pathPV (fun t ↦ M.deflator t ω) (scenarioAt M.asset ω)) Q)
    (hb : Integrable (fun ω ↦ b.pathPV (fun t ↦ M.deflator t ω) (scenarioAt M.asset ω)) Q) :
    M.price Q (a.both (b.scale q)) = M.price Q a + q * M.price Q b := by
  simp only [price_contract]
  rw [Contract.value_both Q M.deflator M.asset _ _ ha, Contract.value_scale]
  simpa only [Contract.pathPV_scale] using hb.const_mul q

/-- The market price of a participation note is the value of face plus its call participation. -/
theorem price_participationNote (hD : Integrable (M.deflator T) Q)
    (hS : Integrable (fun ω ↦ M.deflator T ω * M.asset () T ω) Q) (face q K : ℝ) :
    M.price Q (participationNote face q K T) =
      face * M.price Q (zeroCouponBond T) + q * M.price Q (europeanCall K T) := by
  have hd : Integrable (fun ω ↦ (Contract.pay T (.const face) : Contract Unit).pathPV
      (fun t ↦ M.deflator t ω) (scenarioAt M.asset ω)) Q := by
    simpa only [Contract.pathPV_pay, Payoff.eval] using hD.mul_const face
  rw [participationNote, price_add_scaled_leg _ _ q hd (integrable_call_pathPV hD hS K),
    price_const_payment]

/-- The reverse convertible sells puts against its face and coupon payment. -/
theorem price_reverseConvertible (hD : Integrable (M.deflator T) Q)
    (hS : Integrable (fun ω ↦ M.deflator T ω * M.asset () T ω) Q) (face coupon q K : ℝ) :
    M.price Q (reverseConvertible face coupon q K T) =
      (face + coupon) * M.price Q (zeroCouponBond T) - q * M.price Q (europeanPut K T) := by
  have hd : Integrable (fun ω ↦ (Contract.pay T (.const (face + coupon)) : Contract Unit).pathPV
      (fun t ↦ M.deflator t ω) (scenarioAt M.asset ω)) Q := by
    simpa only [Contract.pathPV_pay, Payoff.eval] using hD.mul_const (face + coupon)
  rw [reverseConvertible, price_add_scaled_leg _ _ (-q) hd (integrable_put_pathPV hD hS K),
    price_const_payment, neg_mul, ← sub_eq_add_neg]

private theorem integrable_bufferedNote_pathPV (hD : Integrable (M.deflator T) Q)
    (hS : Integrable (fun ω ↦ M.deflator T ω * M.asset () T ω) Q) (face L K : ℝ) :
    Integrable (fun ω ↦ (bufferedNote face L K T).pathPV (fun t ↦ M.deflator t ω)
      (scenarioAt M.asset ω)) Q := by
  simpa only [bufferedNote, participationNote, Contract.pathPV_both, Contract.pathPV_scale,
    Contract.pathPV_pay, Payoff.eval, one_mul] using
    ((hD.mul_const face).fun_add (integrable_call_pathPV hD hS K)).fun_add
      ((integrable_put_pathPV hD hS L).const_mul (-1))

/-- The buffered note finances a band of protection by selling the put at `L`. -/
theorem price_bufferedNote (hD : Integrable (M.deflator T) Q)
    (hS : Integrable (fun ω ↦ M.deflator T ω * M.asset () T ω) Q) (face L K : ℝ) :
    M.price Q (bufferedNote face L K T) = face * M.price Q (zeroCouponBond T) +
      M.price Q (europeanCall K T) - M.price Q (europeanPut L T) := by
  have hd : Integrable (fun ω ↦ (participationNote face 1 K T).pathPV
      (fun t ↦ M.deflator t ω) (scenarioAt M.asset ω)) Q := by
    simpa only [participationNote, Contract.pathPV_both, Contract.pathPV_scale,
      Contract.pathPV_pay, Payoff.eval, one_mul] using (hD.mul_const face).fun_add
        (integrable_call_pathPV hD hS K)
  rw [bufferedNote, price_add_scaled_leg _ _ (-1) hd (integrable_put_pathPV hD hS L),
    price_participationNote hD hS, one_mul, neg_one_mul, ← sub_eq_add_neg]

/-- Capping the buffered note at the upper strike `U` subtracts the price of that call. -/
theorem price_cappedBufferedNote (hD : Integrable (M.deflator T) Q)
    (hS : Integrable (fun ω ↦ M.deflator T ω * M.asset () T ω) Q) (face L K U : ℝ) :
    M.price Q (cappedBufferedNote face L K U T) = face * M.price Q (zeroCouponBond T) +
      M.price Q (europeanCall K T) - M.price Q (europeanCall U T) -
      M.price Q (europeanPut L T) := by
  rw [cappedBufferedNote, price_add_scaled_leg _ _ (-1)
    (integrable_bufferedNote_pathPV hD hS ..) (integrable_call_pathPV hD hS U),
    price_bufferedNote hD hS, neg_one_mul]
  ring

/-- A reverse convertible trades at the value of its face payment exactly when the value of
its coupon covers the written puts. This comparison is in discounted units. -/
theorem price_reverseConvertible_eq_face_iff (hD : Integrable (M.deflator T) Q)
    (hS : Integrable (fun ω ↦ M.deflator T ω * M.asset () T ω) Q) (face coupon q K : ℝ) :
    M.price Q (reverseConvertible face coupon q K T) = face * M.price Q (zeroCouponBond T) ↔
      coupon * M.price Q (zeroCouponBond T) = q * M.price Q (europeanPut K T) := by
  rw [price_reverseConvertible hD hS, add_mul]
  constructor <;> intro h <;> linarith

end MathFinLib.Market
