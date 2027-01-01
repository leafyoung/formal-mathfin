/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Contracts.Instruments.FloatingDebt
public import MathFinLib.Pricing.CashSettlement
public import MathFinLib.Pricing.DynamicValue
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Par and spread on floating-rate debt

A matched reset has one-period funding value one: the gross reset amount `1 + δᵢ Lᵢ` times
its settlement bond price, observed at the reset, equals one. If `Bᵢ` is the opening balance
and `Dᵢ` the date-zero deflator, the reset-date conditional value of the deflated note payment
is the conditional value of `Dᵢ Bᵢ − Dᵢ₊₁ Bᵢ₊₁`. The tower property and the telescoping of these
balance differences give par after each scheduled payment, including zero after redemption.
This argument uses the settlement bond, not an advance-settled FRA or independence from discounting.

A fixed spread adds a fixed schedule proportional to the outstanding balance. An inverse floater
need not be at par: its floored amount is priced at each fixing using the settlement bond.
The matching assumption is a single-curve funding relation; it is not automatic from the
existence of a pricing measure and does not assert par for a different index or discount curve.

## Main definitions

* `Market.FloatingRateFunding`: the pricing, integrability and one-period funding conditions.

## Main results

* `Market.exDividendPriceAt_floatingRateNote_par`: after settlement at each reset, the zero-spread
  note is worth its outstanding balance.
* `Market.price_floatingRateNote_par`: par as a date-zero `Market.price`.
* `Market.price_floatingRateNote_spread`: the spread sensitivity is the annuity of outstanding
  principal times year fractions.
* `Market.price_inverseFloatingRateNote`: the floored inverse coupon and repayment priced from
  their fixing and settlement dates.

## References

* [D. Brigo and F. Mercurio, *Interest Rate Models — Theory and Practice*][BrigoMercurio2006],
  §1.5, for the single-curve bond/forward-rate relation.

## Tags

floating-rate note, inverse floater, par, amortization, reset date, spread, MSC 91G20, JEL G12
-/

@[expose] public section

open MeasureTheory MathFinLib.Contracts
open scoped NNReal

namespace MathFinLib.Market

variable {ι Ω : Type*} {m : MeasurableSpace Ω} {M : Market ι Ω} {Q : Measure Ω}
  {S : FloatingDebtSchedule} {index : ℕ → ι}

/-- One-period funding matches the observed simple rate to the price of the same period's
settlement bond, with no credit, liquidity or cross-curve adjustment. -/
structure FloatingRateFunding (M : Market ι Ω) (Q : Measure Ω) (S : FloatingDebtSchedule)
    (index : ℕ → ι) : Prop where
  pricing : M.IsPricingMeasure (S.date S.periods) Q
  discount_integrable : ∀ i ≤ S.periods, Integrable (M.deflator (S.date i)) Q
  discounted_rate_integrable : ∀ i < S.periods, Integrable (fun ω ↦
    M.deflator (S.date (i + 1)) ω * M.asset (index i) (S.date i) ω) Q
  «matches» : ∀ i < S.periods, (fun ω ↦ (1 + S.accrual i * M.asset (index i) (S.date i) ω) *
    M.priceAt Q (S.date i) (zeroCouponBond (S.date (i + 1))) ω) =ᵐ[Q] fun _ ↦ 1

private theorem integrable_floatingRatePayment (spread : ℝ) {i : ℕ}
    (hD : Integrable (M.deflator (S.date (i + 1))) Q)
    (hL : Integrable (fun ω ↦ M.deflator (S.date (i + 1)) ω * M.asset (index i) (S.date i) ω) Q) :
    Integrable (fun ω ↦ M.deflator (S.date (i + 1)) ω *
      (floatingRatePayment S index spread i).eval (scenarioAt M.asset ω)) Q := by
  refine (((hL.add (hD.mul_const spread)).const_mul (S.outstanding i * S.accrual i)).add
    (hD.mul_const (S.principalPayment i))).congr (.of_forall fun ω ↦ ?_)
  simp only [floatingRatePayment, floatingRateCoupon, Payoff.eval, scenarioAt, Pi.add_apply]
  ring

private noncomputable def deflatedBalance (M : Market ι Ω) (S : FloatingDebtSchedule) (i : ℕ) :
    Ω → ℝ := fun ω ↦ M.deflator (S.date i) ω * S.outstanding i

private theorem condExp_floatingRatePayment (h : M.FloatingRateFunding Q S index)
    {k i : ℕ} (hki : k ≤ i) (hi : i < S.periods) :
    Q[fun ω ↦ M.deflator (S.date (i + 1)) ω *
        (floatingRatePayment S index 0 i).eval (scenarioAt M.asset ω) | M.𝓕 (S.date k)] =ᵐ[Q]
      Q[deflatedBalance M S i - deflatedBalance M S (i + 1) | M.𝓕 (S.date k)] := by
  have : IsProbabilityMeasure Q := h.pricing.isProb
  let A : Ω → ℝ := fun ω ↦ S.outstanding i * (1 + S.accrual i * M.asset (index i) (S.date i) ω)
  let D := M.deflator (S.date (i + 1))
  let B := deflatedBalance M S
  have hD : Integrable D Q := h.discount_integrable (i + 1) (Nat.succ_le_of_lt hi)
  have hA : StronglyMeasurable[M.𝓕 (S.date i)] A :=
    stronglyMeasurable_const.mul (stronglyMeasurable_const.add
      (stronglyMeasurable_const.mul (M.asset_adapted (index i) (S.date i))))
  have hDS : Integrable (fun ω ↦ D ω + S.accrual i *
      (D ω * M.asset (index i) (S.date i) ω)) Q :=
    hD.add ((h.discounted_rate_integrable i hi).const_mul (S.accrual i))
  have hAD : Integrable (A * D) Q :=
    (hDS.const_mul (S.outstanding i)).congr (.of_forall fun ω ↦ by
      change S.outstanding i * (D ω + S.accrual i * (D ω * M.asset (index i) (S.date i) ω)) =
        (S.outstanding i * (1 + S.accrual i * M.asset (index i) (S.date i) ω)) * D ω
      ring)
  have hB (j : ℕ) (hj : j ≤ S.periods) : Integrable (B j) Q :=
    (h.discount_integrable j hj).mul_const (S.outstanding j)
  have hsettle (ω : Ω) : Q[D | M.𝓕 (S.date i)] ω =
      M.deflator (S.date i) ω * M.priceAt Q (S.date i) (zeroCouponBond (S.date (i + 1))) ω := by
    rw [M.deflator_mul_priceAt]
    simp only [D, pathPV_zeroCouponBond]
  have hmatched : Q[A * D | M.𝓕 (S.date i)] =ᵐ[Q] B i := by
    filter_upwards [condExp_mul_of_stronglyMeasurable_left hA hAD hD, h.matches i hi]
      with ω hp hm
    rw [hp, Pi.mul_apply, hsettle]
    change (1 + S.accrual i * M.asset (index i) (S.date i) ω) *
      M.priceAt Q (S.date i) (zeroCouponBond (S.date (i + 1))) ω = 1 at hm
    calc
      _ = B i ω * ((1 + S.accrual i * M.asset (index i) (S.date i) ω) *
          M.priceAt Q (S.date i) (zeroCouponBond (S.date (i + 1))) ω) := by
        dsimp [A, B, deflatedBalance]
        ring
      _ = _ := by rw [hm, mul_one]
  have hpayment : (fun ω ↦ M.deflator (S.date (i + 1)) ω *
      (floatingRatePayment S index 0 i).eval (scenarioAt M.asset ω)) = A * D - B (i + 1) := by
    funext ω
    simp only [floatingRatePayment, floatingRateCoupon, FloatingDebtSchedule.principalPayment,
      Payoff.eval, scenarioAt, Pi.sub_apply, Pi.mul_apply, A, B, D, deflatedBalance]
    ring
  have hknown : Q[B i | M.𝓕 (S.date i)] = B i :=
    condExp_of_stronglyMeasurable (M.𝓕.le _) ((M.stronglyMeasurable_deflator _).mul
      stronglyMeasurable_const) (hB i hi.le)
  have hlocal : Q[A * D - B (i + 1) | M.𝓕 (S.date i)] =ᵐ[Q]
      Q[B i - B (i + 1) | M.𝓕 (S.date i)] := by
    have hnext := hB (i + 1) (Nat.succ_le_of_lt hi)
    filter_upwards [condExp_sub hAD hnext (M.𝓕 (S.date i)), hmatched,
      condExp_sub (hB i hi.le) hnext (M.𝓕 (S.date i))] with ω hpay hmatch hbalance
    rw [hpay, hbalance, hknown]
    simp only [Pi.sub_apply, hmatch]
  rw [hpayment]
  have hle := M.𝓕.mono (S.date_mono hki hi.le)
  exact (condExp_condExp_of_le hle (M.𝓕.le (S.date i))).symm.trans
    ((condExp_congr_ae hlocal).trans (condExp_condExp_of_le hle (M.𝓕.le (S.date i))))

/-- Immediately after payments on a reset date, a zero-spread matched floater is worth
its outstanding principal. At maturity the scope is ex-dividend, so the redeemed note is
worth zero, not a second copy of its final principal. -/
theorem exDividendPriceAt_floatingRateNote_par (h : M.FloatingRateFunding Q S index) {k : ℕ}
    (hk : k ≤ S.periods) :
    M.exDividendPriceAt Q (S.date k) (floatingRateNote S index 0) =ᵐ[Q]
      fun _ ↦ S.outstanding k := by
  have : IsProbabilityMeasure Q := h.pricing.isProb
  let B := deflatedBalance M S
  have hB (j : ℕ) (hj : j ≤ S.periods) : Integrable (B j) Q :=
    (h.discount_integrable j hj).mul_const (S.outstanding j)
  have htail : (Finset.range S.periods).filter (fun j ↦ S.date k < S.date (j + 1)) =
      Finset.Ico k S.periods := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨hj, hd⟩
      refine ⟨?_, hj⟩
      by_contra! hlt
      exact hd.not_ge (S.date_mono (Nat.succ_le_of_lt hlt) hk)
    · rintro ⟨hkj, hj⟩
      exact ⟨hj, (S.date_mono hkj hj.le).trans_lt (S.date_lt j hj)⟩
  have hPV := M.exDividendPriceAt_payFlows (Q := Q) (fun j ↦ S.date (j + 1))
    (floatingRatePayment S index 0) S.periods
    (fun j hj ↦ integrable_floatingRatePayment 0
      (h.discount_integrable (j + 1) (Nat.succ_le_of_lt hj)) (h.discounted_rate_integrable j hj))
    (S.date k)
  rw [htail] at hPV
  have hlast : B S.periods = 0 := by
    funext ω
    change M.deflator (S.date S.periods) ω * S.outstanding S.periods = 0
    rw [S.outstanding_final, mul_zero]
  have htel : (∑ j ∈ Finset.Ico k S.periods, (B j - B (j + 1))) = B k := by
    calc
      _ = ∑ j ∈ Finset.Ico k S.periods, (-B (j + 1) - (-B j)) :=
        Finset.sum_congr rfl fun _ _ ↦ by abel
      _ = -B S.periods - (-B k) := Finset.sum_Ico_sub (fun j ↦ -B j) hk
      _ = B k := by rw [hlast, neg_zero, zero_sub, neg_neg]
  have hsum := condExp_finsetSum (μ := Q) (s := Finset.Ico k S.periods)
    (f := fun j ↦ B j - B (j + 1)) (fun j hj ↦
      (hB j (Finset.mem_Ico.mp hj).2.le).sub
        (hB (j + 1) (Nat.succ_le_of_lt (Finset.mem_Ico.mp hj).2))) (M.𝓕 (S.date k))
  have hknown : StronglyMeasurable[M.𝓕 (S.date k)] (B k) :=
    (M.stronglyMeasurable_deflator _).mul stronglyMeasurable_const
  rw [htel, condExp_of_stronglyMeasurable (M.𝓕.le _) hknown (hB k hk)] at hsum
  have hstep : ∀ᵐ ω ∂Q, ∀ j ∈ Finset.Ico k S.periods,
      Q[fun w ↦ M.deflator (S.date (j + 1)) w *
        (floatingRatePayment S index 0 j).eval (scenarioAt M.asset w) | M.𝓕 (S.date k)] ω =
        Q[B j - B (j + 1) | M.𝓕 (S.date k)] ω := by
    rw [ae_all_iff]
    intro j
    by_cases hj : j ∈ Finset.Ico k S.periods
    · filter_upwards [condExp_floatingRatePayment h (Finset.mem_Ico.mp hj).1
        (Finset.mem_Ico.mp hj).2] with ω hω _ using hω
    · exact ae_of_all _ fun _ hj' ↦ (hj hj').elim
  filter_upwards [hPV, hsum, hstep] with ω hPV hsum hstep
  change M.exDividendPriceAt Q (S.date k)
    (payFlows (fun j ↦ S.date (j + 1)) (floatingRatePayment S index 0) S.periods) ω =
      S.outstanding k
  rw [hPV, Finset.sum_congr rfl hstep, ← Finset.sum_apply, ← hsum]
  exact mul_div_cancel_left₀ _ (M.deflator_pos (S.date k) ω).ne'

/-- With its first fixing at zero, a zero-spread note funded by matched resets issues at par. -/
theorem price_floatingRateNote_par (h : M.FloatingRateFunding Q S index) (h₀ : S.date 0 = 0) :
    M.price Q (floatingRateNote S index 0) = S.outstanding 0 := by
  have : IsProbabilityMeasure Q := h.pricing.isProb
  have hremain : M.remainingPV (S.date 0) (floatingRateNote S index 0) = fun ω ↦
      (floatingRateNote S index 0).pathPV (fun t ↦ M.deflator t ω) (scenarioAt M.asset ω) := by
    rw [floatingRateNote, M.remainingPV_payFlows,
      Finset.filter_true_of_mem fun j hj ↦
        (S.date_mono (Nat.zero_le j) (Finset.mem_range.mp hj).le).trans_lt
          (S.date_lt j (Finset.mem_range.mp hj))]
    funext ω
    simp only [Finset.sum_apply, pathPV_payFlows]
  have hat : M.priceAt Q (S.date 0) (floatingRateNote S index 0) =
      M.exDividendPriceAt Q (S.date 0) (floatingRateNote S index 0) := by
    unfold priceAt exDividendPriceAt
    rw [hremain]
  rw [← M.integral_deflator_mul_priceAt Q (S.date 0) (floatingRateNote S index 0), hat]
  calc
    _ = ∫ _ : Ω, S.outstanding 0 ∂Q := by
      refine integral_congr_ae ((exDividendPriceAt_floatingRateNote_par h (Nat.zero_le _)).mono
        fun ω hω ↦ ?_)
      change M.deflator (S.date 0) ω *
        M.exDividendPriceAt Q (S.date 0) (floatingRateNote S index 0) ω = S.outstanding 0
      rw [hω, h₀]
      simp [deflator, (M.numeraire_pos 0 ω).ne']
    _ = _ := by simp

/-- A coupon spread adds its fixed outstanding-balance annuity, with no change in principal.
The linear valuation only needs integrable deflated payments; comparing market prices also
requires the measure to price the market through settlement. -/
theorem price_floatingRateNote_spread (spread : ℝ)
    (hD : ∀ i < S.periods, Integrable (M.deflator (S.date (i + 1))) Q)
    (hL : ∀ i < S.periods, Integrable (fun ω ↦
      M.deflator (S.date (i + 1)) ω * M.asset (index i) (S.date i) ω) Q) :
    M.price Q (floatingRateNote S index spread) = M.price Q (floatingRateNote S index 0) +
      spread * ∑ i ∈ Finset.range S.periods,
        zeroCurve Q M.deflator (S.date (i + 1)) * (S.outstanding i * S.accrual i) := by
  let a := floatingRateNote S index 0
  let b : Contract ι := fixedFlows (fun i ↦ S.date (i + 1))
    (fun i ↦ S.outstanding i * S.accrual i) S.periods
  have hs : floatingRateNote S index spread ≈ a.both (.scale spread b) := fun D s ↦ by
    simp only [a, b, floatingRateNote, Contract.pathPV_both, Contract.pathPV_scale,
      pathPV_payFlows, pathPV_fixedFlows, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      simp only [floatingRatePayment, floatingRateCoupon, Payoff.eval]
      ring
  have ha : Integrable (M.cashflowPV a) Q :=
    Contract.integrable_pathPV_payFlows Q M.deflator M.asset _ _ _ fun i hi ↦
      integrable_floatingRatePayment 0 (hD i hi) (hL i hi)
  have hb : Integrable (M.cashflowPV b) Q :=
    Contract.integrable_pathPV_payFlows Q M.deflator M.asset _ _ _ fun i hi ↦
      (hD i hi).mul_const (S.outstanding i * S.accrual i)
  have hb' : Integrable (M.cashflowPV (Contract.scale spread b)) Q := by
    change Integrable (fun ω ↦ (Contract.scale spread b).pathPV
      (fun t ↦ M.deflator t ω) (scenarioAt M.asset ω)) Q
    simp only [Contract.pathPV_scale]
    exact hb.const_mul spread
  rw [M.price_eq_of_equiv Q hs]
  simp only [price_contract]
  rw [Contract.value_both _ _ _ _ _ ha hb', Contract.value_scale]
  exact congrArg (fun z ↦ a.value Q M.deflator M.asset + spread * z)
    (value_fixedFlows M.asset _ _ _ hD)

/-- Price the inverse note by valuing the known floored coupon and the principal repayment on
its fixing date. The same settlement bond discounts both; no independence is needed. -/
theorem price_inverseFloatingRateNote (fixedRate : ℝ) (gearing : ℝ≥0)
    (hQ : M.IsPricingMeasure (S.date S.periods) Q)
    (hD : ∀ i < S.periods, Integrable (M.deflator (S.date (i + 1))) Q)
    (hL : ∀ i < S.periods, Integrable (fun ω ↦
      M.deflator (S.date (i + 1)) ω * M.asset (index i) (S.date i) ω) Q) :
    M.price Q (inverseFloatingRateNote S index fixedRate gearing) =
      ∑ i ∈ Finset.range S.periods, ∫ ω,
        (S.outstanding i * S.accrual i *
          max (fixedRate - (gearing : ℝ) * M.asset (index i) (S.date i) ω) 0 +
          S.principalPayment i) * (M.deflator (S.date i) ω *
          M.priceAt Q (S.date i) (zeroCouponBond (S.date (i + 1))) ω) ∂Q := by
  have : IsProbabilityMeasure Q := hQ.isProb
  have hint (i : ℕ) (hi : i < S.periods) : Integrable (fun ω ↦
      M.deflator (S.date (i + 1)) ω *
        (inverseFloatingRatePayment S index fixedRate gearing i).eval
          (scenarioAt M.asset ω)) Q := by
    have hnet : Integrable (fun ω ↦ M.deflator (S.date (i + 1)) ω *
        (fixedRate - (gearing : ℝ) * M.asset (index i) (S.date i) ω)) Q :=
      (((hD i hi).mul_const fixedRate).sub ((hL i hi).const_mul (gearing : ℝ))).congr
        (.of_forall fun ω ↦ by dsimp; ring)
    refine ((hnet.pos_part.const_mul (S.outstanding i * S.accrual i)).add
      ((hD i hi).mul_const (S.principalPayment i))).congr (.of_forall fun ω ↦ ?_)
    simp only [inverseFloatingRatePayment, Payoff.eval, scenarioAt, Pi.add_apply, mul_add]
    rw [mul_left_comm (M.deflator _ _), mul_max_of_nonneg _ _ (M.deflator_pos _ _).le, mul_zero]
  simpa only [inverseFloatingRateNote, inverseFloatingRatePayment, Payoff.eval, scenarioAt] using
    price_payFlows_atFixings S.date (fun i ↦ S.date (i + 1))
      (inverseFloatingRatePayment S index fixedRate gearing) S.periods
      (fun _ _ ↦ by simp) hD hint

end MathFinLib.Market
