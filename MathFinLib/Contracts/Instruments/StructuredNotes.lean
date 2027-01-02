/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Contracts.Instruments.Options
public import MathFinLib.Contracts.Instruments.FixedIncome

/-!
# Funded notes and range coupons

A principal-protected participation note and a reverse convertible allocate upside and downside
differently. Nonnegative call participation preserves the face amount. Buying both at matching
strikes and participation restores linear exposure. A buffered note removes a band of losses. A
range accrual pays a fixed amount at each scheduled settlement whose fixing lies in the interval
(lower, upper]. The fixing and payment dates are supplied as data; no order between them is assumed.
All cash flows are in one settlement currency.

## Main definitions

* `participationNote`, `reverseConvertible`, `bufferedNote`, `cappedBufferedNote`: funded option
  portfolios.
* `rangeCoupon`, `rangeAccrual`: a single indicator coupon and its dated schedule.
* `securedRedemption`: repayment limited by a given collateral payoff.

## Main results

* `participation_reverse_equiv`: recombining the two exposures gives cash and a forward.
* `pathPV_bufferedNote`, `pathPV_cappedBufferedNote`: the buffer removes the loss inside the
  specified strike band; the capped note also stops participating above its cap strike.
* `pathPV_rangeAccrual`: the discounted sum over precisely the fixings inside the band.
* `securedRedemption_add_residual`, `securedRedemption_add_protection`: two ways to complete a
  secured claim, by retaining the collateral surplus or buying shortfall insurance.

## References

* [Hull, *Options, Futures, and Other Derivatives*][Hull], trading strategies involving options

## Tags

participation note, reverse convertible, buffer, range accrual, collateral, MSC 91G20, JEL G13
-/

@[expose] public section

open scoped NNReal

namespace MathFinLib.Contracts

variable {ι : Type*}

/-- Principal and a specified number of calls at maturity. -/
noncomputable def participationNote (P q K : ℝ) (T : ℝ≥0) : Contract Unit :=
  (.pay T (.const P) : Contract Unit).both ((europeanCall K T).scale q)

/-- Face plus coupon at maturity, less the loss on a specified number of written puts. -/
noncomputable def reverseConvertible (P coupon q K : ℝ) (T : ℝ≥0) : Contract Unit :=
  (.pay T (.const (P + coupon)) : Contract Unit).both ((europeanPut K T).scale (-q))

/-- Matching the option notionals of the funded notes leaves one linear forward exposure. -/
theorem participation_reverse_equiv (P coupon q K : ℝ) (T : ℝ≥0) :
    (participationNote P q K T).both (reverseConvertible P coupon q K T) ≈
      (.pay T (.const (2 * P + coupon)) : Contract Unit).both ((forward K T).scale q) := by
  intro D s
  simp only [participationNote, reverseConvertible, forward, europeanCall, europeanPut,
    Contract.pathPV_both, Contract.pathPV_scale, Contract.pathPV_pay, europeanCallPayoff,
    europeanPutPayoff, Payoff.eval]
  have h := Payoff.eval_call_sub_put s (.obs () T) K
  change max (s () T - K) 0 - max (K - s () T) 0 = s () T - K at h
  linear_combination D T * q * h

/-- A note with face `P`, one call struck at the initial reference `K`, and one written put at
the lower strike `L`. -/
noncomputable def bufferedNote (P L K : ℝ) (T : ℝ≥0) : Contract Unit :=
  (participationNote P 1 K T).both ((europeanPut L T).scale (-1))

theorem pathPV_bufferedNote {L K : ℝ} (h : L ≤ K) (P : ℝ) (T : ℝ≥0) (s : Scenario Unit)
    (D : ℝ≥0 → ℝ) :
    (bufferedNote P L K T).pathPV D s =
      D T * (P + (s () T - max L (min K (s () T)))) := by
  simp only [bufferedNote, participationNote, europeanCall, europeanPut, europeanCallPayoff,
    europeanPutPayoff, Contract.pathPV_both, Contract.pathPV_scale, Contract.pathPV_pay,
    Payoff.eval]
  rcases le_total (s () T) L with hL | hL
  · simp [min_eq_right (hL.trans h), max_eq_left hL, max_eq_right (sub_nonpos.mpr (hL.trans h)),
      max_eq_left (sub_nonneg.mpr hL)]
    ring
  rcases le_total (s () T) K with hK | hK
  · simp [min_eq_right hK, max_eq_right hL, max_eq_right (sub_nonpos.mpr hK),
      max_eq_right (sub_nonpos.mpr hL)]
  · simp [min_eq_left hK, max_eq_right h, max_eq_left (sub_nonneg.mpr hK),
      max_eq_right (sub_nonpos.mpr hL)]
    ring

/-- A buffered note which also sells the call at `U`. For `L ≤ K ≤ U` the upside stops
growing when the asset reaches `U`. -/
noncomputable def cappedBufferedNote (P L K U : ℝ) (T : ℝ≥0) : Contract Unit :=
  (bufferedNote P L K T).both ((europeanCall U T).scale (-1))

theorem pathPV_cappedBufferedNote {L K : ℝ} (h : L ≤ K) (P U : ℝ) (T : ℝ≥0)
    (s : Scenario Unit) (D : ℝ≥0 → ℝ) :
    (cappedBufferedNote P L K U T).pathPV D s =
      D T * (P + (min U (s () T) - max L (min K (s () T)))) := by
  simp only [cappedBufferedNote, Contract.pathPV_both, Contract.pathPV_scale, pathPV_bufferedNote h,
    europeanCall, europeanCallPayoff, Contract.pathPV_pay, Payoff.eval]
  have hcap : s () T - max (s () T - U) 0 = min U (s () T) := by
    rcases le_total (s () T) U with hU | hU
    · simp [max_eq_right (sub_nonpos.mpr hU), min_eq_right hU]
    · rw [max_eq_left (sub_nonneg.mpr hU), min_eq_left hU]
      ring
  linear_combination D T * hcap

/-- One amount per eligible fixing, with a strict lower and inclusive upper endpoint. -/
noncomputable def rangeCoupon (i : ι) (fixing : ℝ≥0) (lo hi amount : ℝ) : Payoff ι :=
  .mul (.const amount) (.mul (.indicatorLt (.const lo) (.obs i fixing))
    (.sub (.const 1) (.indicatorLt (.const hi) (.obs i fixing))))

theorem eval_rangeCoupon (s : Scenario ι) (i : ι) (t : ℝ≥0) (lo hi c : ℝ) :
    (rangeCoupon i t lo hi c).eval s = if lo < s i t ∧ s i t ≤ hi then c else 0 := by
  by_cases hl : lo < s i t <;> by_cases hh : hi < s i t <;>
    simp [rangeCoupon, Payoff.eval, le_of_not_gt, not_le_of_gt, *]

/-- A range accrual on a calendar of fixings and payments. The amount already incorporates
notional and accrual fraction. -/
noncomputable def rangeAccrual (i : ι) (fixing payment : ℕ → ℝ≥0)
    (lo hi : ℝ) (amount : ℕ → ℝ) (n : ℕ) : Contract ι :=
  payFlows payment (fun j ↦ rangeCoupon i (fixing j) lo hi (amount j)) n

theorem pathPV_rangeAccrual (s : Scenario ι) (D : ℝ≥0 → ℝ) (i : ι)
    (fixing payment : ℕ → ℝ≥0) (lo hi : ℝ) (amount : ℕ → ℝ) (n : ℕ) :
    (rangeAccrual i fixing payment lo hi amount n).pathPV D s =
      ∑ j ∈ Finset.range n, if lo < s i (fixing j) ∧ s i (fixing j) ≤ hi
        then D (payment j) * amount j else 0 := by
  simp [rangeAccrual, pathPV_payFlows, eval_rangeCoupon, mul_ite]

/-- A non-recourse claim capped by its face, written on terminal collateral in the payoff language.
Economic uses take a nonnegative collateral payoff and nonnegative face. -/
noncomputable def securedRedemption (collateral : Payoff ι) (face : ℝ) (T : ℝ≥0) : Contract ι :=
  .pay T (.min collateral (.const face))

/-- Senior repayment and the borrower's residual reassemble the collateral. -/
theorem securedRedemption_add_residual (u : Payoff ι) (K : ℝ) (T : ℝ≥0) :
    (securedRedemption u K T).both (.pay T (u.call K)) ≈ .pay T u := by
  intro D s
  simp only [securedRedemption, Contract.pathPV_both, Contract.pathPV_pay, Payoff.eval, ← mul_add]
  congr 1
  have h := max_sub_sub_right (u.eval s) K K
  rw [sub_self] at h
  linarith only [h, max_add_min (u.eval s) K]

/-- Buying shortfall protection turns the secured claim into a fixed face payment. -/
theorem securedRedemption_add_protection (u : Payoff ι) (K : ℝ) (T : ℝ≥0) :
    (securedRedemption u K T).both (.pay T (u.put K)) ≈ .pay T (.const K) := by
  intro D s
  simp only [securedRedemption, Contract.pathPV_both, Contract.pathPV_pay, Payoff.eval, ← mul_add]
  congr 1
  have h := max_sub_sub_right K (u.eval s) (u.eval s)
  rw [sub_self] at h
  linarith only [h, max_comm K (u.eval s), max_add_min (u.eval s) K]

end MathFinLib.Contracts
