/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFin.Contracts.Instruments.FixedIncome
public import MathFin.Models.Forwards.FxForwardParity
public import MathFin.Models.Rates.InterestRateSwap
public import MathFin.Models.Rates.ZCB
public import MathFin.Pricing.Value

/-!
# Currency and equity swaps at inception

A fixed-for-fixed currency swap exchanges a fixed rate in one currency for a fixed rate in
another, with the notionals exchanged at spot (the structure of the cross-currency basis swap,
without a basis spread). Its value at inception, in domestic currency, is the domestic value of
the foreign fixed leg less the domestic fixed leg, `V = S · B_f − S · B_d`, so it is worth zero
exactly when the domestic fixed leg equals the domestic value of the foreign fixed leg
(`currencySwapValue_eq_zero_iff`; on the `zcb` curves, `currencySwapValue_zcb_eq_zero_iff`).

Hull's two valuation routes agree (`currencySwapForwardRoute_eq_bondRoute`): converting each
foreign payment at the covered-interest-parity forward `fxForward S r_d r_f (T i)` and
discounting on the domestic curve gives the same domestic value as discounting on the foreign
curve and converting at spot. In a finite-state market pricing the domestic bond at `zcb r_d 0`
and the forward claim on the foreign unit at `S · zcb r_f 0` at every payment date, the schedule
of forwards struck at those parity rates is worth zero
(`market_currencySwapForwards_price_zero`): `market_covered_interest_parity` at each date.

An equity swap exchanges the total return on an index for a fixed or floating rate. When the
equity leg pays the total return, the swap is worth zero at a reset: receiving the index's
total return on notional `N` and paying the floating rate set at reset is worth zero when the
index's forward claim is worth the current index level (a total-return index carries no carry),
the index level is nonzero, and the rate satisfies the par-floater identity
(`market_equitySwap_zero_at_reset`).

## Main definitions

* `swapFixedLegValue`: the value on a discount curve of a fixed leg paying `κδ` per period on
  unit principal, coupons at `T i` for `i < n` and the principal at `T n`.
* `currencySwapValue`: the domestic value of a fixed-for-fixed currency swap on unit foreign
  principal, the foreign fixed leg at `κ_f` less the domestic fixed leg at `κ_d`, the domestic
  principal set at spot.

## Main results

* `currencySwapValue_eq_zero_iff`, `currencySwapValue_zcb_eq_zero_iff`: the swap is worth zero
  exactly when the domestic fixed leg equals the domestic value of the foreign fixed leg.
* `currencySwapValue_par_eq_zero`: at par coupons on both curves the swap is worth zero, for
  every spot.
* `currencySwapForwardRoute_eq_bondRoute`: the forward-rate route and the bond route agree.
* `market_currencySwapForwards_price_zero`: a schedule of forwards struck at the
  covered-interest-parity rates is worth zero.
* `market_equitySwap_zero_at_reset`: the total-return equity leg against the floating rate set
  at reset is worth zero.

## References

* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], ch. 7 (valuation of
  fixed-for-fixed currency swaps: the forward-rate and bond routes, Examples 7.2 and 7.3);
  ch. 34 §34.4 (equity swaps)
* [S. Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], Def. 7.27

## Tags

currency swap, fixed-for-fixed, equity swap, total return, covered interest parity, reset date,
MSC 91G15, JEL F31, JEL G13
-/

set_option autoImplicit false

@[expose] public section

namespace MathFin

open MeasureTheory
open scoped NNReal

/-- The value on a discount curve `P` of a **fixed leg** paying the rate `κ` with daycount `δ`
on unit principal: coupons `κδ` at each `T i`, `i < n`, and the principal at `T n`. -/
noncomputable def swapFixedLegValue (κ δ : ℝ) (P : ℝ≥0 → ℝ) (T : ℕ → ℝ≥0) (n : ℕ) : ℝ :=
  κ * annuity δ (fun i ↦ P (T i)) (Finset.range n) + P (T n)

/-- The **domestic value of a fixed-for-fixed currency swap** at spot `S` (domestic per unit of
foreign): receive the foreign fixed leg at rate `κ_f` on unit foreign principal and pay the
domestic fixed leg at rate `κ_d` on domestic principal `S` (the notionals exchanged at spot),
`V = S · B_f − S · B_d`. -/
noncomputable def currencySwapValue (S κ_f κ_d δ : ℝ) (Dd Df : ℝ≥0 → ℝ) (T : ℕ → ℝ≥0) (n : ℕ) :
    ℝ := S * swapFixedLegValue κ_f δ Df T n - S * swapFixedLegValue κ_d δ Dd T n

/-- **A fixed-for-fixed currency swap is worth zero exactly when the domestic fixed leg equals
the domestic value of the foreign fixed leg.** -/
theorem currencySwapValue_eq_zero_iff (S κ_f κ_d δ : ℝ) (Dd Df : ℝ≥0 → ℝ) (T : ℕ → ℝ≥0) (n : ℕ) :
    currencySwapValue S κ_f κ_d δ Dd Df T n = 0 ↔
      S * swapFixedLegValue κ_d δ Dd T n = S * swapFixedLegValue κ_f δ Df T n := by
  rw [currencySwapValue, sub_eq_zero, eq_comm]

/-- The zero-value condition for a fixed-for-fixed currency swap on the `zcb` curves: the swap
on the curves `zcb r_d 0`, `zcb r_f 0` is worth zero exactly when the domestic leg's coupons and
principal, in domestic currency, equal the foreign leg's converted at spot. -/
theorem currencySwapValue_zcb_eq_zero_iff (S r_d r_f κ_f κ_d δ : ℝ) (T : ℕ → ℝ≥0) (n : ℕ) :
    currencySwapValue S κ_f κ_d δ (fun τ ↦ zcb r_d 0 τ) (fun τ ↦ zcb r_f 0 τ) T n = 0 ↔
      S * (κ_d * annuity δ (fun i ↦ zcb r_d 0 (T i)) (Finset.range n) + zcb r_d 0 (T n))
        = S * (κ_f * annuity δ (fun i ↦ zcb r_f 0 (T i)) (Finset.range n) + zcb r_f 0 (T n)) :=
  currencySwapValue_eq_zero_iff S κ_f κ_d δ _ _ T n

/-- **At par coupons on both curves the currency swap is worth zero, for every spot.** A leg
paying its curve's par rate is worth its principal: both legs are worth `1`, so the value is
`S · 1 − S · 1 = 0` regardless of `S`. -/
theorem currencySwapValue_par_eq_zero (S κ_f κ_d δ : ℝ) (Dd Df : ℝ≥0 → ℝ) (T : ℕ → ℝ≥0) (n : ℕ)
    (hf : swapFixedLegValue κ_f δ Df T n = 1) (hd : swapFixedLegValue κ_d δ Dd T n = 1) :
    currencySwapValue S κ_f κ_d δ Dd Df T n = 0 := by
  rw [currencySwapValue, hf, hd]; ring

/-- **The two valuation routes of a currency swap agree.** Converting each foreign payment at
the covered-interest-parity forward for its date and discounting on the domestic curve gives
the same domestic value as discounting on the foreign curve and converting at spot. -/
theorem currencySwapForwardRoute_eq_bondRoute (S r_d r_f : ℝ) (T : ℕ → ℝ≥0) (c : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, c i * fxForward S r_d r_f (T i) * zcb r_d 0 (T i)
        + fxForward S r_d r_f (T n) * zcb r_d 0 (T n))
      = S * (∑ i ∈ Finset.range n, c i * zcb r_f 0 (T i) + zcb r_f 0 (T n)) := by
  have key : ∀ t : ℝ≥0, fxForward S r_d r_f t * zcb r_d 0 t = S * zcb r_f 0 t := by
    intro t
    rw [fxForward, zcb, zcb, mul_assoc, ← Real.exp_add]
    simp only [sub_zero]
    congr 2
    ring
  have hc : ∀ i ∈ Finset.range n,
      c i * fxForward S r_d r_f (T i) * zcb r_d 0 (T i) = S * (c i * zcb r_f 0 (T i)) :=
    fun i _ ↦ by rw [mul_assoc, key]; ring
  have hsum : ∑ i ∈ Finset.range n, c i * fxForward S r_d r_f (T i) * zcb r_d 0 (T i)
      = S * ∑ i ∈ Finset.range n, c i * zcb r_f 0 (T i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi ↦ hc i hi
  rw [hsum, key (T n), mul_add]

/-- **A currency swap struck at the covered-interest-parity forwards is worth zero at
inception.** In a finite-state market pricing the domestic bond at `zcb r_d 0 (T i)` and the
forward claim on the foreign unit at `S · zcb r_f 0 (T i)` at every payment date, the schedule
of forwards paying the spot less the parity rate at each `T i` is worth zero:
`market_covered_interest_parity` at each date. -/
theorem market_currencySwapForwards_price_zero {Ω : Type*} [MeasurableSpace Ω] [Fintype Ω]
    [MeasurableSingletonClass Ω] (M : Market Unit Ω) (Q : Measure Ω) [IsFiniteMeasure Q]
    (S r_d r_f : ℝ) (T : ℕ → ℝ≥0) (n : ℕ)
    (h_dom : ∀ i ∈ Finset.range n, M.price Q (.pay (T i) (.const 1)) = zcb r_d 0 (T i))
    (h_for : ∀ i ∈ Finset.range n, M.price Q (.pay (T i) (.obs () (T i))) = S * zcb r_f 0 (T i)) :
    M.price Q (Contracts.payFlows T
      (fun i ↦ Contracts.Payoff.sub (Contracts.Payoff.obs () (T i))
        (Contracts.Payoff.const (fxForward S r_d r_f (T i)))) n)
      = 0 := by
  rw [Market.price,
    Contracts.Contract.value_payFlows _ _ _ _ _ _ (fun i _ ↦ Integrable.of_finite)]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hd : ∀ i ∈ Finset.range n,
      M.price Q (.pay (T i) (.const 1)) = Real.exp (-(r_d * (T i : ℝ))) := fun i hi ↦ by
    simpa [zcb] using h_dom i hi
  have hhf : ∀ i ∈ Finset.range n,
      M.price Q (.pay (T i) (.obs () (T i))) = S * Real.exp (-(r_f * (T i : ℝ))) := fun i hi ↦ by
    simpa [zcb] using h_for i hi
  exact (market_covered_interest_parity M Q (T i) (hd i hi) (hhf i hi)).mpr rfl

/-- **An equity swap whose equity leg pays the total return is worth zero at reset.** One
period to the next payment date `T`: receiving `N` times the index's total return
`I_T / I_0 − 1` and paying the floating rate `δL` set at reset is worth zero when the index's
forward claim is worth the current index level `I_0` (a total-return index carries no carry),
the index level is nonzero, and the rate satisfies the par-floater identity
`(1 + δL) · P = 1` at the bond price `P`. The payment bundles the equity leg
`N · (I_T / I_0 − 1)` with the floating coupon `δL · N`: the package is a forward purchase of
`N / I_0` index units financed at the floating rate. -/
theorem market_equitySwap_zero_at_reset {Ω : Type*} [MeasurableSpace Ω] [Fintype Ω]
    [MeasurableSingletonClass Ω] (M : Market Unit Ω) (Q : Measure Ω) [IsFiniteMeasure Q]
    (T : ℝ≥0) {I₀ N δL : ℝ} (h_idx : M.price Q (.pay T (.obs () T)) = I₀)
    (hI₀ : I₀ ≠ 0) (h_rate : (1 + δL) * M.price Q (.pay T (.const 1)) = 1) :
    M.price Q (.pay T (Contracts.Payoff.sub (Contracts.Payoff.mul (Contracts.Payoff.const (N / I₀))
      (Contracts.Payoff.obs () T)) (Contracts.Payoff.const ((1 + δL) * N)))) = 0 := by
  have hP := Market.price_pay_eq_statePricePricing M Q T (.const 1)
  have hI := Market.price_pay_eq_statePricePricing M Q T (.obs () T)
  rw [Market.price_pay_eq_statePricePricing]
  simp only [statePricePricing, Contracts.Payoff.eval, Contracts.scenarioAt] at hP hI ⊢
  -- hP : M.price Q (.pay T (.const 1)) = ∑ ω, q ω · 1
  -- hI : M.price Q (.pay T (.obs () T)) = ∑ ω, q ω · asset ω
  -- goal : ∑ ω, q ω · ((N / I₀) · asset ω − (1 + δL) · N) = 0
  have h1 : ∑ i ∈ Finset.univ, M.statePrice Q T i * M.asset () T i = I₀ := by
    rw [← hI]
    exact h_idx
  have h2 : ∑ i ∈ Finset.univ, M.statePrice Q T i * 1 = M.price Q (.pay T (.const 1)) :=
    hP.symm
  calc ∑ i ∈ Finset.univ, M.statePrice Q T i * ((N / I₀) * M.asset () T i - (1 + δL) * N)
      = (N / I₀) * ∑ i ∈ Finset.univ, M.statePrice Q T i * M.asset () T i
          - (1 + δL) * N * ∑ i ∈ Finset.univ, M.statePrice Q T i * 1 := by
        have step : ∑ i ∈ Finset.univ, M.statePrice Q T i * ((N / I₀) * M.asset () T i
            - (1 + δL) * N)
            = ∑ i ∈ Finset.univ, (M.statePrice Q T i * ((N / I₀) * M.asset () T i)
              - M.statePrice Q T i * ((1 + δL) * N)) :=
          Finset.sum_congr rfl fun i _ ↦ mul_sub _ _ _
        rw [step, Finset.sum_sub_distrib]
        congr 1
        · rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        · rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = (N / I₀) * I₀ - (1 + δL) * N * M.price Q (.pay T (.const 1)) := by rw [h1, h2]
    _ = N - N := by
        have e1 : (N / I₀) * I₀ = N := div_mul_cancel₀ N hI₀
        have e2 : (1 + δL) * N * M.price Q (.pay T (.const 1)) = N := by
          have h3 : N * ((1 + δL) * M.price Q (.pay T (.const 1))) = N := by
            rw [h_rate, mul_one]
          calc (1 + δL) * N * M.price Q (.pay T (.const 1))
              = N * ((1 + δL) * M.price Q (.pay T (.const 1))) := by ring
            _ = N := h3
        rw [e1, e2]
    _ = 0 := sub_self N

end MathFin
