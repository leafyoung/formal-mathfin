/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.CurrencyCashflows
public import MathFinLib.Pricing.FloatingDebt
public import MathFinLib.Probability.Martingales.ConditionalRate
import MathFinLib.Probability.Analysis.ExponentialDiscountProduct
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Fixed-currency cash collateral

With full cash collateral in a specified currency `k`, the signed funding gain is
`(rₖ - cₖ) V dt`, where `V` is the ex-dividend value. Reinvestment at that yield removes this
running gain from the cash-account discounted gains and changes the discounting of the dated
payments. The collateral-adjusted balance is used only to evaluate cashflows. For FX, it is the
ratio of **traded cash accounts** that supplies the measure change: the same collateral factor
cancels in the ratio. This is the clean fixed-agreement case, without credit, gap or switching risk.

## Main definitions

* `collateralFactor`: accumulation at the collateral funding yield.
* `Market.withCashCollateral`: the cashflow evaluator with the adjusted discount factor.
* `Market.cashCollateralGains`: cash-account discounted contractual payments, ex-dividend value,
  and the running collateral gain.

## Main results

* `Market.cashCollateralGains_effective_martingale`: discounted gains after removal of the
  running funding gain.
* `Market.exDividendPriceAt_of_cashCollateralGains`: valuation of a signed schedule from its
  true cash-account gains martingale, with zero value after the last payment.
* `Market.cashCollateral_currencyConvertedLeg`: conditional FX transport through the traded
  cash account, and the corresponding inception value of the entire schedule.
* `Market.exDividendPriceAt_cashCollateralFXForward_eq_zero_iff`: par forward exchange rate.
* `Market.price_crossCurrencySwap_withCashCollateral`, `Market.price_floatingRateBasis_eq_zero_iff`:
  settlement of the cross-currency swap and the par spread on the received floating leg.

## References

* [H. Geman, N. El Karoui and J.-C. Rochet, *Changes of numéraire, changes of probability measure
  and option pricing*][GemanElKarouiRochet1995], Theorem 1, for the change of law.
* [D. Brigo and F. Mercurio, *Interest Rate Models — Theory and Practice*][BrigoMercurio2006],
  §1.5, for the scheduled floating coupons and annuity.

The clean collateral gains equation is from Fujii and Takahashi (arXiv:1508.06339v2), §2.
The constant-notional swap is from Moreni and Pallavicini (arXiv:1508.04321v2), §3.2.1.

## Tags

cash collateral, funding yield, discounting, cross-currency basis, MSC 91G20, JEL G13
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal BigOperators

namespace MathFinLib

variable {Ω : Type*} {m : MeasurableSpace Ω}

/-- The accumulation factor at the signed collateral funding yield `y = rₖ - cₖ`. -/
noncomputable def collateralFactor (y : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  Real.exp (∫ u in (0 : ℝ)..t, y u.toNNReal ω)

@[simp] theorem collateralFactor_zero (y : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    collateralFactor y 0 ω = 1 := by
  simp [collateralFactor]

theorem collateralFactor_pos (y : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    0 < collateralFactor y t ω := Real.exp_pos _

/-- The collateral accumulation is known by the date to which it has accrued. -/
theorem collateralFactor_adapted {𝓕 : Filtration ℝ≥0 m} {y : ℝ≥0 → Ω → ℝ}
    (hy : IsStronglyProgressive 𝓕 y) : StronglyAdapted 𝓕 (collateralFactor y) :=
  fun t ↦ (Real.measurable_exp.comp
    (stronglyAdapted_integral_of_isStronglyProgressive hy t).measurable).stronglyMeasurable

namespace Market

open Contracts

variable {ι κ : Type*} {M : Market ι Ω} {F : Market κ Ω} {Q : Measure Ω} {T : ℝ≥0}

/-- Evaluation in effective discount units, without asserting that the adjusted balance trades
or that `Q` prices the underlying assets in those units. -/
noncomputable def withCashCollateral (M : Market ι Ω) (y : ℝ≥0 → Ω → ℝ)
    (hy : IsStronglyProgressive M.𝓕 y) : Market ι Ω :=
  M.withNumeraire (fun t ω ↦ M.numeraire t ω / collateralFactor y t ω)
    (fun t ω ↦ div_pos (M.numeraire_pos t ω) (collateralFactor_pos y t ω))
    (fun t ↦ ((M.numeraire_adapted t).measurable.div
      (collateralFactor_adapted hy t).measurable).stronglyMeasurable)

/-- The common collateral factor multiplies the original cash-account deflator. -/
theorem deflator_withCashCollateral (y : ℝ≥0 → Ω → ℝ) (hy : IsStronglyProgressive M.𝓕 y)
    (t : ℝ≥0) (ω : Ω) :
    (M.withCashCollateral y hy).deflator t ω = collateralFactor y t ω * M.deflator t ω := by
  change (M.numeraire 0 ω / collateralFactor y 0 ω) /
    (M.numeraire t ω / collateralFactor y t ω) =
      collateralFactor y t ω * (M.numeraire 0 ω / M.numeraire t ω)
  rw [collateralFactor_zero, div_one]
  field_simp [(M.numeraire_pos t ω).ne', (collateralFactor_pos y t ω).ne']

/-- With the cash-account rate `r` and funding yield `y`, the effective short rate is `r-y`.
For collateral in the payment currency, take `y = r-c`, and the effective rate is `c`. -/
theorem deflator_withCashCollateral_eq_exp (r y : ℝ≥0 → Ω → ℝ)
    (hy : IsStronglyProgressive M.𝓕 y)
    (hB : ∀ t ω, M.numeraire t ω = Real.exp (∫ u in (0 : ℝ)..t, r u.toNNReal ω))
    (t : ℝ≥0) (ω : Ω)
    (hr : IntervalIntegrable (fun u : ℝ ↦ r u.toNNReal ω) volume 0 t)
    (hyi : IntervalIntegrable (fun u : ℝ ↦ y u.toNNReal ω) volume 0 t) :
    (M.withCashCollateral y hy).deflator t ω =
      Real.exp (-(∫ u in (0 : ℝ)..t, (r u.toNNReal ω - y u.toNNReal ω))) := by
  rw [deflator_withCashCollateral, collateralFactor, deflator, hB, hB,
    NNReal.coe_zero, intervalIntegral.integral_same, Real.exp_zero, one_div, ← Real.exp_neg,
    ← Real.exp_add, intervalIntegral.integral_sub hr hyi]
  congr 1
  ring

/-- The relative discount factor from `t` to `u` accrues only the effective rate on `(t,u]`. -/
theorem deflatorRatio_withCashCollateral (r y : ℝ≥0 → Ω → ℝ)
    (hy : IsStronglyProgressive M.𝓕 y)
    (hB : ∀ t ω, M.numeraire t ω = Real.exp (∫ u in (0 : ℝ)..t, r u.toNNReal ω))
    (t u : ℝ≥0) (ω : Ω)
    (hr₀ : IntervalIntegrable (fun v : ℝ ↦ r v.toNNReal ω) volume 0 t)
    (hr₁ : IntervalIntegrable (fun v : ℝ ↦ r v.toNNReal ω) volume t u)
    (hy₀ : IntervalIntegrable (fun v : ℝ ↦ y v.toNNReal ω) volume 0 t)
    (hy₁ : IntervalIntegrable (fun v : ℝ ↦ y v.toNNReal ω) volume t u) :
    (M.withCashCollateral y hy).deflator u ω / (M.withCashCollateral y hy).deflator t ω =
      Real.exp (-(∫ v in (t : ℝ)..u, (r v.toNNReal ω - y v.toNNReal ω))) := by
  rw [deflator_withCashCollateral_eq_exp r y hy hB u ω (hr₀.trans hr₁) (hy₀.trans hy₁),
    deflator_withCashCollateral_eq_exp r y hy hB t ω hr₀ hy₀, ← Real.exp_sub,
    ← intervalIntegral.integral_add_adjacent_intervals (hr₀.sub hy₀) (hr₁.sub hy₁)]
  congr 1
  ring

/-- With no spread between the cash funding and collateral rates the deflator is unchanged. -/
@[simp] theorem deflator_withCashCollateral_zero (h : IsStronglyProgressive M.𝓕 (fun _ _ ↦ 0))
    (t : ℝ≥0) (ω : Ω) : (M.withCashCollateral (fun _ _ ↦ 0) h).deflator t ω = M.deflator t ω := by
  rw [deflator_withCashCollateral]
  simp [collateralFactor]

/-- Under same-currency collateral the effective deflator is the accumulation at `-c`. -/
theorem deflator_withCashCollateral_same_currency (r c : ℝ≥0 → Ω → ℝ)
    (hy : IsStronglyProgressive M.𝓕 (fun t ω ↦ r t ω - c t ω))
    (hB : ∀ t ω, M.numeraire t ω = Real.exp (∫ u in (0 : ℝ)..t, r u.toNNReal ω))
    (t : ℝ≥0) (ω : Ω)
    (hr : IntervalIntegrable (fun u : ℝ ↦ r u.toNNReal ω) volume 0 t)
    (hc : IntervalIntegrable (fun u : ℝ ↦ c u.toNNReal ω) volume 0 t) :
    (M.withCashCollateral (fun t ω ↦ r t ω - c t ω) hy).deflator t ω =
      Real.exp (-(∫ u in (0 : ℝ)..t, c u.toNNReal ω)) := by
  simpa only [sub_sub_cancel] using
    deflator_withCashCollateral_eq_exp r _ hy hB t ω hr (hr.sub hc)

/-- Discounted ex-dividend value plus signed contractual payments already made, plus the signed
running collateral funding gain. The payments and funding gain are in cash-account units. -/
noncomputable def cashCollateralGains (M : Market ι Ω) (y V : ℝ≥0 → Ω → ℝ)
    (c : Contract ι) (t : ℝ≥0) (ω : Ω) : ℝ :=
  M.deflator t ω * V t ω + M.paidPV t c ω +
    ∫ u in (0 : ℝ)..t, y u.toNNReal ω * (M.deflator u.toNNReal ω * V u.toNNReal ω)

/-- A bounded progressive rate has integrable time sections on compact intervals,
including the extension by its time-zero value at negative times. -/
theorem intervalIntegrable_bounded_progressive_path {𝓕 : Filtration ℝ≥0 m}
    {y : ℝ≥0 → Ω → ℝ} (hy : IsStronglyProgressive 𝓕 y)
    {b : ℝ} (hb : ∀ t ω, ‖y t ω‖ ≤ b) (a c : ℝ) (ω : Ω) :
    IntervalIntegrable (fun u : ℝ ↦ y u.toNNReal ω) volume a c := by
  let d := (max a c).toNNReal
  have hm : StronglyMeasurable fun u : ℝ ↦ y (min u.toNNReal d) ω :=
    ((stronglyMeasurable_min_of_isStronglyProgressive hy d).mono
      (sup_le_sup (MeasurableSpace.comap_mono (𝓕.le d)) le_rfl)).comp_measurable
      (measurable_const.prodMk measurable_id)
  rw [intervalIntegrable_iff, Set.uIoc]
  refine (Integrable.of_bound hm.aestronglyMeasurable b (.of_forall fun u ↦ hb _ ω)).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  rw [min_eq_left (Real.toNNReal_le_toNNReal hu.2)]

private theorem factor_norm_le {y : ℝ≥0 → Ω → ℝ} {b : ℝ}
    (hb : ∀ t ω, ‖y t ω‖ ≤ b) {t T : ℝ≥0} (ht : t ≤ T) (ω : Ω) :
    ‖collateralFactor y t ω‖ ≤ Real.exp (b * T) := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := (t : ℝ)) (f := fun u ↦ y u.toNNReal ω) (C := b) (fun u _ ↦ hb _ ω)
  rw [sub_zero, abs_of_nonneg t.coe_nonneg] at h
  rw [Real.norm_of_nonneg (collateralFactor_pos y t ω).le, collateralFactor]
  refine Real.exp_le_exp.mpr ((le_abs_self _).trans (h.trans ?_))
  exact mul_le_mul_of_nonneg_left ht ((norm_nonneg _).trans (hb 0 ω))

private theorem collateralFactor_mul_integral_eq_sub {y : ℝ≥0 → Ω → ℝ} {s t : ℝ≥0}
    (ω : Ω) (hst : s ≤ t) (hy : IntervalIntegrable (fun u : ℝ ↦ y u.toNNReal ω) volume 0 t)
    {g g' : ℝ → ℝ} (hg : AbsolutelyContinuousOnInterval g 0 t)
    (hg' : ∀ᵐ u, u ∈ uIcc (0 : ℝ) t → HasDerivAt g (g' u) u) :
    let K := fun u : ℝ ↦ collateralFactor y u.toNNReal ω
    let D := fun u : ℝ ↦ (K u * y u.toNNReal ω) * g u + K u * g' u
    IntervalIntegrable D volume s t ∧
      (∫ u in (s : ℝ)..t, D u) = collateralFactor y t ω * g t - collateralFactor y s ω * g s := by
  let k := fun u : ℝ ↦ Real.exp (cumulativeIntensity (fun v ↦ y v.toNNReal ω) u)
  have hsub : uIcc (s : ℝ) t ⊆ uIcc (0 : ℝ) t :=
    uIcc_subset_uIcc_right (mem_uIcc_of_le s.coe_nonneg hst)
  obtain ⟨hi, h⟩ := integral_exp_cumulativeIntensity_mul_eq_sub hy left_mem_uIcc hg hg' hsub
  have he (u : ℝ) (hu : u ∈ uIoc (s : ℝ) t) : k u = collateralFactor y u.toNNReal ω := by
    rw [uIoc_of_le (show (s : ℝ) ≤ t from hst)] at hu
    simp only [k, collateralFactor, cumulativeIntensity,
      Real.coe_toNNReal _ (s.coe_nonneg.trans hu.1.le)]
  have hD (u : ℝ) (hu : u ∈ uIoc (s : ℝ) t) :
      (k u * y u.toNNReal ω) * g u + k u * g' u =
        (collateralFactor y u.toNNReal ω * y u.toNNReal ω) * g u +
          collateralFactor y u.toNNReal ω * g' u := by rw [he u hu]
  exact ⟨(intervalIntegrable_congr hD).mp hi,
    (intervalIntegral.integral_congr_ae (.of_forall hD)).symm.trans h⟩

private theorem collateralFactor_integral_eq_sub {y : ℝ≥0 → Ω → ℝ} {s t : ℝ≥0}
    (ω : Ω) (hst : s ≤ t) (hy : IntervalIntegrable (fun u : ℝ ↦ y u.toNNReal ω) volume 0 t) :
    IntervalIntegrable (fun u : ℝ ↦ collateralFactor y u.toNNReal ω * y u.toNNReal ω)
      volume s t ∧
      (∫ u in (s : ℝ)..t, collateralFactor y u.toNNReal ω * y u.toNNReal ω) =
        collateralFactor y t ω - collateralFactor y s ω := by
  have hone : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ (1 : ℝ)) 0 t :=
    (contDiff_const (c := (1 : ℝ))).contDiffOn.absolutelyContinuousOnInterval
  simpa only [mul_one, mul_zero, add_zero] using
    collateralFactor_mul_integral_eq_sub (g' := fun _ ↦ 0) ω hst hy hone
      (.of_forall fun u _ ↦ hasDerivAt_const u 1)

private theorem paidPV_cashCollateral_product (y : ℝ≥0 → Ω → ℝ)
    (hy : IsStronglyProgressive M.𝓕 y) (dates : ℕ → ℝ≥0) (a : ℕ → Payoff ι) (n : ℕ)
    (t : ℝ≥0) (ω : Ω) (hyI : IntervalIntegrable (fun u : ℝ ↦ y u.toNNReal ω) volume 0 t) :
    let L := fun u : ℝ ↦ collateralFactor y u.toNNReal ω * y u.toNNReal ω
    let A := fun s ↦ M.paidPV s (payFlows dates a n) ω
    IntervalIntegrable (fun u ↦ L u * A u.toNNReal) volume 0 t ∧
      collateralFactor y t ω * A t - (∫ u in (0 : ℝ)..t, L u * A u.toNNReal) =
        (M.withCashCollateral y hy).paidPV t (payFlows dates a n) ω := by
  let L := fun u : ℝ ↦ collateralFactor y u.toNNReal ω * y u.toNNReal ω
  have hL : IntervalIntegrable L volume 0 t :=
    (collateralFactor_integral_eq_sub (s := 0) ω zero_le hyI).1
  let w := fun i ↦ M.deflator (dates i) ω * (a i).eval (scenarioAt M.asset ω)
  have hpaid (s : ℝ≥0) : M.paidPV s (payFlows dates a n) ω =
      ∑ i ∈ Finset.range n, if dates i ≤ s then w i else 0 := by
    rw [M.paidPV_payFlows dates a n s, Finset.sum_apply, Finset.sum_filter]
  have heff : (M.withCashCollateral y hy).paidPV t (payFlows dates a n) ω =
      ∑ i ∈ Finset.range n,
        if dates i ≤ t then collateralFactor y (dates i) ω * w i else 0 := by
    rw [(M.withCashCollateral y hy).paidPV_payFlows dates a n t,
      Finset.sum_apply, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : dates i ≤ t
    · simp only [hi, ite_true, deflator_withCashCollateral]
      change (collateralFactor y (dates i) ω * M.deflator (dates i) ω) *
        (a i).eval (scenarioAt M.asset ω) = collateralFactor y (dates i) ω * w i
      exact mul_assoc _ _ _
    · simp only [hi, ite_false]
  let step := fun i ↦ (Ioi (dates i : ℝ)).indicator (fun u ↦ L u * w i)
  have hstep (i : ℕ) : ∀ᵐ u : ℝ, u ∈ uIoc (0 : ℝ) t →
      L u * (if dates i ≤ u.toNNReal then w i else 0) = step i u := by
    filter_upwards [Ioi_ae_eq_Ici (μ := volume) (a := (dates i : ℝ))] with u hu hut
    rw [uIoc_of_le t.coe_nonneg] at hut
    have hd : u ∈ Ioi (dates i : ℝ) ↔ dates i ≤ u.toNNReal := by
      rw [hu]
      change (dates i : ℝ) ≤ u ↔ (dates i : ℝ) ≤ (u.toNNReal : ℝ)
      rw [Real.coe_toNNReal _ hut.1.le]
    simp only [step, Set.indicator_apply, hd]
    by_cases h : dates i ≤ u.toNNReal <;> simp [h]
  have hsum : ∀ᵐ u : ℝ, u ∈ uIoc (0 : ℝ) t →
      L u * M.paidPV u.toNNReal (payFlows dates a n) ω = ∑ i ∈ Finset.range n, step i u := by
    filter_upwards [ae_all_iff.mpr hstep] with u hs hu
    rw [hpaid, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ hs i hu
  have hi (i : ℕ) : IntervalIntegrable (step i) volume 0 t :=
    intervalIntegrable_iff.mpr
      (((intervalIntegrable_iff.mp hL).mul_const (w i)).indicator measurableSet_Ioi)
  have hsumAE : (fun u ↦ L u * M.paidPV u.toNNReal (payFlows dates a n) ω)
      =ᵐ[volume.restrict (uIoc (0 : ℝ) t)] (fun u ↦ ∑ i ∈ Finset.range n, step i u) :=
    (ae_restrict_iff' measurableSet_uIoc).mpr hsum
  have hsteps : IntervalIntegrable (fun u ↦ ∑ i ∈ Finset.range n, step i u) volume 0 t :=
    intervalIntegrable_iff.mpr
      (integrable_finsetSum (Finset.range n) fun i _ ↦ intervalIntegrable_iff.mp (hi i))
  have hint :
      (∫ u in (0 : ℝ)..t, L u * M.paidPV u.toNNReal (payFlows dates a n) ω) =
        ∑ i ∈ Finset.range n, ∫ u in (0 : ℝ)..t, step i u :=
    (intervalIntegral.integral_congr_ae hsum).trans
      (intervalIntegral.integral_finsetSum (fun i _ ↦ hi i))
  refine ⟨hsteps.congr_ae hsumAE.symm, ?_⟩
  dsimp only
  rw [hint, hpaid, heff, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hset : (∫ u in (0 : ℝ)..t, step i u) = ∫ u in Ioc (dates i : ℝ) t, L u * w i := by
    change (∫ u in (0 : ℝ)..t, (Ioi (dates i : ℝ)).indicator (fun v ↦ L v * w i) u) = _
    rw [intervalIntegral.integral_of_le t.coe_nonneg, integral_indicator measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi, inter_comm, Ioc_inter_Ioi,
      sup_eq_right.mpr (dates i).coe_nonneg]
  rw [hset]
  by_cases h : dates i ≤ t
  · rw [ite_eq_left h, ite_eq_left h,
      ← intervalIntegral.integral_of_le (show (dates i : ℝ) ≤ t from h),
      intervalIntegral.integral_mul_const, (collateralFactor_integral_eq_sub ω h hyI).2,
      sub_mul, sub_sub_cancel]
  · simp [h, Ioc_eq_empty (show ¬ (dates i : ℝ) < t from fun hlt ↦ h hlt.le)]

private theorem cashCollateralGains_product {y V : ℝ≥0 → Ω → ℝ}
    (hy : IsStronglyProgressive M.𝓕 y) (dates : ℕ → ℝ≥0) (a : ℕ → Payoff ι) (n : ℕ)
    (t : ℝ≥0) (ω : Ω) (hyI : IntervalIntegrable (fun u : ℝ ↦ y u.toNNReal ω) volume 0 t)
    (hV : IntervalIntegrable (fun u : ℝ ↦ y u.toNNReal ω *
      (M.deflator u.toNNReal ω * V u.toNNReal ω)) volume 0 t) :
    let G := M.cashCollateralGains y V (payFlows dates a n)
    let L := fun u ω ↦ collateralFactor y u ω * y u ω
    let E := M.withCashCollateral y hy
    IntervalIntegrable (fun u : ℝ ↦ L u.toNNReal ω * G u.toNNReal ω) volume 0 t ∧
      E.deflator t ω * V t ω + E.paidPV t (payFlows dates a n) ω =
        collateralFactor y t ω * G t ω - ∫ u in (0 : ℝ)..t, L u.toNNReal ω * G u.toNNReal ω := by
  let G := M.cashCollateralGains y V (payFlows dates a n)
  let A := fun u ↦ M.paidPV u (payFlows dates a n) ω
  let K := fun u : ℝ ↦ collateralFactor y u.toNNReal ω
  let q := fun u : ℝ ↦ y u.toNNReal ω * (M.deflator u.toNNReal ω * V u.toNNReal ω)
  let c := fun z : ℝ ↦ ∫ u in (0 : ℝ)..z, q u
  let ell := fun u : ℝ ↦ K u * y u.toNNReal ω
  have hc : AbsolutelyContinuousOnInterval c 0 t :=
    hV.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hc' : ∀ᵐ u, u ∈ uIcc (0 : ℝ) t → HasDerivAt c (q u) u := by
    filter_upwards [hV.ae_hasDerivAt_integral] with u hu hx
    exact hu hx 0 left_mem_uIcc
  obtain ⟨hI, hprod⟩ := collateralFactor_mul_integral_eq_sub (s := 0) ω zero_le hyI hc hc'
  obtain ⟨hLA, hpay⟩ := paidPV_cashCollateral_product (M := M) y hy dates a n t ω hyI
  have hsplit (u : ℝ) (hu : u ∈ uIoc (0 : ℝ) t) :
      ell u * G u.toNNReal ω = ell u * A u.toNNReal + (ell u * c u + K u * q u) := by
    rw [uIoc_of_le t.coe_nonneg] at hu
    have hG : G u.toNNReal ω = M.deflator u.toNNReal ω * V u.toNNReal ω +
        A u.toNNReal + c u := by
      simp only [G, cashCollateralGains, A, c, q, Real.coe_toNNReal _ hu.1.le]
    rw [hG]
    dsimp only [ell, q]
    ring
  have hj : (∫ u in (0 : ℝ)..t, ell u * G u.toNNReal ω) =
      (∫ u in (0 : ℝ)..t, ell u * A u.toNNReal) + collateralFactor y t ω * c t := by
    calc
      _ = ∫ u in (0 : ℝ)..t, ell u * A u.toNNReal + (ell u * c u + K u * q u) :=
        intervalIntegral.integral_congr_ae (.of_forall hsplit)
      _ = _ := by
        rw [intervalIntegral.integral_add hLA hI]
        congr 1
        simpa only [c, NNReal.coe_zero, intervalIntegral.integral_same, mul_zero, sub_zero]
          using hprod
  refine ⟨(intervalIntegrable_congr (fun u hu ↦ (hsplit u hu).symm)).mp (hLA.add hI), ?_⟩
  change (M.withCashCollateral y hy).deflator t ω * V t ω + _ =
    collateralFactor y t ω * G t ω - (∫ u in (0 : ℝ)..t, ell u * G u.toNNReal ω)
  change collateralFactor y t ω * A t - (∫ u in (0 : ℝ)..t, ell u * A u.toNNReal) = _ at hpay
  rw [deflator_withCashCollateral, ← hpay, hj]
  change _ = collateralFactor y t ω * G t ω -
    ((∫ u in (0 : ℝ)..t, ell u * A u.toNNReal) + collateralFactor y t ω * c t)
  change _ = collateralFactor y t ω *
    (M.deflator t ω * V t ω + A t + c t) -
      ((∫ u in (0 : ℝ)..t, ell u * A u.toNNReal) + collateralFactor y t ω * c t)
  ring

private theorem cashCollateral_compensatedGains_sub {y G : ℝ≥0 → Ω → ℝ} {s t : ℝ≥0}
    (ω : Ω) (hst : s ≤ t) (hyI : IntervalIntegrable (fun u : ℝ ↦ y u.toNNReal ω) volume 0 t)
    (hLG : IntervalIntegrable (fun u : ℝ ↦
      (collateralFactor y u.toNNReal ω * y u.toNNReal ω) * G u.toNNReal ω) volume 0 t) :
    let K := collateralFactor y
    let L := fun u : ℝ ↦ K u.toNNReal ω * y u.toNNReal ω
    let W := fun v : ℝ≥0 ↦ K v ω * G v ω - ∫ u in (0 : ℝ)..v, L u * G u.toNNReal ω
    W t - W s = K s ω * (G t ω - G s ω) + ∫ u in (s : ℝ)..t, L u * (G t ω - G u.toNNReal ω) := by
  let K := collateralFactor y
  let L := fun u : ℝ ↦ K u.toNNReal ω * y u.toNNReal ω
  let J := fun v : ℝ≥0 ↦ ∫ u in (0 : ℝ)..v, L u * G u.toNNReal ω
  have h₁ := hLG.mono_set (uIcc_subset_uIcc_left (mem_uIcc_of_le s.coe_nonneg hst))
  have h₂ := hLG.mono_set (uIcc_subset_uIcc_right (mem_uIcc_of_le s.coe_nonneg hst))
  obtain ⟨hL, hprim⟩ := collateralFactor_integral_eq_sub ω hst hyI
  change (∫ u in (s : ℝ)..t, L u) = K t ω - K s ω at hprim
  change (K t ω * G t ω - J t) - (K s ω * G s ω - J s) =
    K s ω * (G t ω - G s ω) + ∫ u in (s : ℝ)..t, L u * (G t ω - G u.toNNReal ω)
  simp only [mul_sub]
  have hadd : J s + (∫ u in (s : ℝ)..t, L u * G u.toNNReal ω) = J t :=
    intervalIntegral.integral_add_adjacent_intervals h₁ h₂
  rw [intervalIntegral.integral_sub (hL.mul_const _) h₂, intervalIntegral.integral_mul_const,
    hprim, ← hadd]
  ring

private theorem cashCollateral_weighted_increment_integral_eq_zero [IsFiniteMeasure Q]
    {𝓕 : Filtration ℝ≥0 m} {y G : ℝ≥0 → Ω → ℝ} {s t : ℝ≥0} {B : Set Ω}
    (hst : s ≤ t) (ht : t ≤ T) (hB : MeasurableSet[𝓕 s] B)
    (hG : Martingale (fun v ↦ G (min v T)) 𝓕 Q)
    (hKa : StronglyMeasurable[𝓕 s] (collateralFactor y s))
    {Kmax Lmax : ℝ} (hKb : ∀ ω, ‖collateralFactor y s ω‖ ≤ Kmax)
    (hLp : IsStronglyProgressive 𝓕 (fun u ω ↦ collateralFactor y u ω * y u ω))
    (hLb : ∀ v ≤ T, ∀ ω, ‖collateralFactor y v ω * y v ω‖ ≤ Lmax)
    (hZ : Integrable (fun z : ℝ × Ω ↦ (collateralFactor y z.1.toNNReal z.2 * y z.1.toNNReal z.2) *
      (G t z.2 - G z.1.toNNReal z.2)) ((volume.restrict (Ioc (s : ℝ) t)).prod (Q.restrict B))) :
    let L := fun u ω ↦ collateralFactor y u ω * y u ω
    (∫ ω in B, collateralFactor y s ω * (G t ω - G s ω) +
      (∫ u in (s : ℝ)..t, L u.toNNReal ω * (G t ω - G u.toNNReal ω)) ∂Q) = 0 := by
  let L := fun u ω ↦ collateralFactor y u ω * y u ω
  let Z := fun (u : ℝ) ω ↦ L u.toNNReal ω * (G t ω - G u.toNNReal ω)
  let D := fun ω ↦ collateralFactor y s ω * (G t ω - G s ω)
  let U := fun ω ↦ ∫ u in (s : ℝ)..t, Z u ω
  have hmG := (martingale_min_iff (S := G)).mp hG
  have hm := 𝓕.le s B hB
  have hweighted {v : ℝ≥0} (hsv : s ≤ v) (hvt : v ≤ t) {A : Ω → ℝ}
      (ha : StronglyMeasurable[𝓕 v] A) {C : ℝ} (hbA : ∀ ω, ‖A ω‖ ≤ C) :
      ∫ ω in B, A ω * (G t ω - G v ω) ∂Q = 0 := by
    have hbB (ω : Ω) : |B.indicator A ω| ≤ C := by
      by_cases hω : ω ∈ B
      · simpa only [indicator_of_mem hω, Real.norm_eq_abs] using hbA ω
      · rw [indicator_of_notMem hω, abs_zero]
        exact (norm_nonneg _).trans (hbA ω)
    rw [← integral_indicator hm]
    simpa only [Set.indicator_mul_left] using
      (integral_mul_sub_condExp_eq_zero (𝓕.le v) (ha.indicator (𝓕.mono hsv B hB)) hbB
        (hmG.2.1 t ht) (hmG.2.2 hvt ht)).2
  have hU0 : (∫ ω in B, U ω ∂Q) = 0 := by
    simp only [U, intervalIntegral.integral_of_le (show (s : ℝ) ≤ t from hst)]
    rw [integral_integral_swap (f := Z) hZ |>.symm]
    calc
      _ = ∫ _u in Ioc (s : ℝ) t, (0 : ℝ) := by
        refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
        have hsu : s ≤ u.toNNReal := NNReal.le_toNNReal_of_coe_le hu.1.le
        have hut : u.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hu.2
        exact hweighted hsu hut (hLp.stronglyAdapted _) (hLb _ (hut.trans ht))
      _ = 0 := integral_zero _ _
  have hD : Integrable D Q :=
    ((hmG.2.1 t ht).sub (hmG.2.1 s (hst.trans ht))).bdd_mul
      (hKa.mono (𝓕.le s)).aestronglyMeasurable (.of_forall hKb)
  have hU : Integrable U (Q.restrict B) := by
    simp only [U, intervalIntegral.integral_of_le (show (s : ℝ) ≤ t from hst)]
    exact hZ.integral_prod_right
  change (∫ ω in B, D ω + U ω ∂Q) = 0
  have hD0 : (∫ ω in B, D ω ∂Q) = 0 := hweighted le_rfl hst hKa hKb
  rw [integral_add hD.integrableOn hU, hD0, hU0, add_zero]

/-- Multiplying a product-integrable function by a progressive weight bounded on the horizon
preserves integrability on the time/state product. Truncating the weight's time argument
first gives a measurable representative without assuming boundedness beyond the horizon. -/
theorem integrable_mul_bounded_progressive_on_horizon {𝓕 : Filtration ℝ≥0 m}
    {L : ℝ≥0 → Ω → ℝ} (hL : IsStronglyProgressive 𝓕 L)
    {b : ℝ} (hb : ∀ v ≤ T, ∀ ω, ‖L v ω‖ ≤ b)
    {f : ℝ × Ω → ℝ} (hf : Integrable f ((volume.restrict (Ioc (0 : ℝ) T)).prod Q)) :
    Integrable (fun z ↦ L z.1.toNNReal z.2 * f z)
      ((volume.restrict (Ioc (0 : ℝ) T)).prod Q) := by
  let ν := volume.restrict (Ioc (0 : ℝ) (T : ℝ))
  have hm : StronglyMeasurable (fun z : ℝ × Ω ↦ L (min z.1.toNNReal T) z.2) :=
    ((stronglyMeasurable_min_of_isStronglyProgressive hL T).mono
      (sup_le_sup (MeasurableSpace.comap_mono (𝓕.le T)) le_rfl)).comp_measurable measurable_swap
  have hb' : ∀ᵐ z : ℝ × Ω ∂ν.prod Q, ‖L (min z.1.toNNReal T) z.2‖ ≤ b :=
    .of_forall fun z ↦ hb _ (min_le_right _ _) z.2
  refine (hf.bdd_mul hm.aestronglyMeasurable hb').congr ?_
  have he : ∀ᵐ u ∂ν, u ∈ Ioc (0 : ℝ) T := ae_restrict_mem measurableSet_Ioc
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae he] with z hz
  rw [min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hz.2)]

/-- Removing the running cash collateral gain from a true discounted gains martingale gives
effective deflated value plus effective deflated contractual payments. The analytical conditions
ask for path integration of the cash funding gain and for product integrability of the original
gains; no dynamics or prices are imposed on the collateral-adjusted balance. -/
theorem cashCollateralGains_effective_martingale [IsFiniteMeasure Q]
    {y V : ℝ≥0 → Ω → ℝ} (hy : IsStronglyProgressive M.𝓕 y)
    {b : ℝ} (hb : ∀ t ω, ‖y t ω‖ ≤ b)
    (dates : ℕ → ℝ≥0) (a : ℕ → Payoff ι) (n : ℕ)
    (hobs : ∀ i < n, ∀ p ∈ (a i).obsList, p.2 ≤ dates i)
    (hint : ∀ i < n, Integrable (fun ω ↦ (M.withCashCollateral y hy).deflator (dates i) ω *
      (a i).eval (scenarioAt M.asset ω)) Q)
    (hV : StronglyAdapted M.𝓕 V)
    (hpath : ∀ ω, IntervalIntegrable
      (fun u : ℝ ↦ y u.toNNReal ω * (M.deflator u.toNNReal ω * V u.toNNReal ω)) volume 0 T)
    (hGprod : Integrable
      (fun z : ℝ × Ω ↦ M.cashCollateralGains y V (payFlows dates a n) z.1.toNNReal z.2)
      ((volume.restrict (Ioc (0 : ℝ) T)).prod Q))
    (hG : Martingale (fun t ↦ M.cashCollateralGains y V (payFlows dates a n) (min t T)) M.𝓕 Q) :
    Martingale (fun t ω ↦ (M.withCashCollateral y hy).deflator (min t T) ω * V (min t T) ω +
      (M.withCashCollateral y hy).paidPV (min t T) (payFlows dates a n) ω) M.𝓕 Q := by
  let E := M.withCashCollateral y hy
  let G := M.cashCollateralGains y V (payFlows dates a n)
  let K := collateralFactor y
  let L := fun t ω ↦ K t ω * y t ω
  let H := fun v ω ↦ E.deflator v ω * V v ω + E.paidPV v (payFlows dates a n) ω
  let J := fun (v : ℝ≥0) ω ↦ ∫ u in (0 : ℝ)..v, L u.toNNReal ω * G u.toNNReal ω
  have hKa := collateralFactor_adapted hy
  have hYi := intervalIntegrable_bounded_progressive_path hy hb
  have hKp : IsStronglyProgressive M.𝓕 K := hKa.isStronglyProgressive_of_continuous fun ω ↦ by
    have hc := intervalIntegral.continuous_primitive (fun s t ↦ hYi s t ω) (0 : ℝ)
    exact Real.continuous_exp.comp (hc.comp NNReal.continuous_coe)
  have hLp : IsStronglyProgressive M.𝓕 L := hKp.mul hy
  have hKb {v : ℝ≥0} (hv : v ≤ T) (ω : Ω) : ‖K v ω‖ ≤ Real.exp (b * T) :=
    factor_norm_le hb hv ω
  have hLb (v : ℝ≥0) (hv : v ≤ T) (ω : Ω) : ‖L v ω‖ ≤ Real.exp (b * T) * b := by
    change |K v ω * y v ω| ≤ _
    rw [abs_mul]
    exact mul_le_mul (hKb hv ω) (hb v ω) (abs_nonneg _) (Real.exp_pos _).le
  let ν := volume.restrict (Ioc (0 : ℝ) (T : ℝ))
  have hmul {f : ℝ × Ω → ℝ} (hf : Integrable f (ν.prod Q)) :
      Integrable (fun z ↦ L z.1.toNNReal z.2 * f z) (ν.prod Q) :=
    integrable_mul_bounded_progressive_on_horizon hLp hLb hf
  have hLG : Integrable (fun z ↦ L z.1.toNNReal z.2 * G z.1.toNNReal z.2) (ν.prod Q) :=
    hmul hGprod
  have hprod (v : ℝ≥0) (hv : v ≤ T) (ω : Ω) :
      IntervalIntegrable (fun u : ℝ ↦ L u.toNNReal ω * G u.toNNReal ω) volume 0 v ∧
        H v ω = K v ω * G v ω - J v ω :=
    cashCollateralGains_product hy dates a n v ω (hYi 0 v ω)
      ((hpath ω).mono_set (uIcc_subset_uIcc_left (mem_uIcc_of_le v.coe_nonneg hv)))
  have hmG := (martingale_min_iff (S := G)).mp hG
  have hKG (v : ℝ≥0) (hv : v ≤ T) : Integrable (fun ω ↦ K v ω * G v ω) Q :=
    (hmG.2.1 v hv).bdd_mul ((hKa v).mono (M.𝓕.le v)).aestronglyMeasurable (.of_forall (hKb hv))
  have hJ (v : ℝ≥0) (hv : v ≤ T) : Integrable (J v) Q := by
    simp only [J, intervalIntegral.integral_of_le v.coe_nonneg]
    exact (hLG.mono_measure (Measure.prod_mono
      (Measure.restrict_mono (Ioc_subset_Ioc_right (show (v : ℝ) ≤ T from hv))
        le_rfl) le_rfl)).integral_prod_right
  let W := fun v ↦ (fun ω ↦ K v ω * G v ω) - J v
  have hre (v : ℝ≥0) (hv : v ≤ T) : H v = W v :=
    funext fun ω ↦ (hprod v hv ω).2
  have hW (v : ℝ≥0) (hv : v ≤ T) : Integrable (W v) Q := (hKG v hv).sub (hJ v hv)
  have he := CashflowValueInputs.payFlows (M := E) (Q := Q) dates a n hobs hint
  change Martingale (fun t ↦ H (min t T)) M.𝓕 Q
  refine martingale_min_of_setIntegral_eq (S := H) (fun v _ ↦
    ((E.stronglyMeasurable_deflator v).mul (hV v)).add (he.paid_adapted v))
    (fun v hv ↦ (hre v hv).symm ▸ hW v hv) ?_
  intro s t hst ht B hB
  have hs := hst.trans ht
  rw [hre t ht, hre s hs]
  let Z := fun (u : ℝ) ω ↦ L u.toNNReal ω * (G t ω - G u.toNNReal ω)
  have hGt : Integrable (fun z : ℝ × Ω ↦ G t z.2) (ν.prod Q) :=
    (integrable_const (μ := ν) (1 : ℝ)).mul_prod (hmG.2.1 t ht)
      |>.congr (.of_forall fun _ ↦ one_mul _)
  have hZ : Integrable (fun z : ℝ × Ω ↦ Z z.1 z.2)
      ((volume.restrict (Ioc (s : ℝ) t)).prod (Q.restrict B)) := by
    refine (((hmul hGt).sub hLG).congr (.of_forall fun z ↦ ?_)).mono_measure
      (Measure.prod_mono (Measure.restrict_mono
        (Ioc_subset_Ioc (show (0 : ℝ) ≤ s from s.coe_nonneg) (show (t : ℝ) ≤ T from ht)) le_rfl)
        Measure.restrict_le_self)
    exact (mul_sub _ _ _).symm
  apply sub_eq_zero.mp
  rw [← integral_sub (hW t ht).integrableOn (hW s hs).integrableOn]
  change (∫ ω in B, W t ω - W s ω ∂Q) = 0
  calc
    _ = ∫ ω in B, K s ω * (G t ω - G s ω) + (∫ u in (s : ℝ)..t, Z u ω) ∂Q :=
      integral_congr_ae (.of_forall fun ω ↦
        cashCollateral_compensatedGains_sub (G := G) ω hst (hYi 0 t ω) (hprod t ht ω).1)
    _ = 0 :=
      cashCollateral_weighted_increment_integral_eq_zero (G := G) hst ht hB hG
        (hKa s) (hKb hs) hLp hLb hZ

/-- The clean gains condition identifies the ex-dividend value, rather than postulating a
discounted-payoff representation. Dates can repeat and amounts are signed. At the horizon the
contract is fully settled, so the ex-dividend value there is zero. -/
theorem exDividendPriceAt_of_cashCollateralGains (hQ : M.IsPricingMeasure T Q)
    {y V : ℝ≥0 → Ω → ℝ} (hy : IsStronglyProgressive M.𝓕 y)
    {b : ℝ} (hb : ∀ t ω, ‖y t ω‖ ≤ b)
    (dates : ℕ → ℝ≥0) (a : ℕ → Payoff ι) (n : ℕ)
    (hdates : ∀ i < n, dates i ≤ T)
    (hobs : ∀ i < n, ∀ p ∈ (a i).obsList, p.2 ≤ dates i)
    (hint : ∀ i < n, Integrable (fun ω ↦ (M.withCashCollateral y hy).deflator (dates i) ω *
      (a i).eval (scenarioAt M.asset ω)) Q)
    (hV : StronglyAdapted M.𝓕 V) (hend : V T =ᵐ[Q] 0)
    (hpath : ∀ ω, IntervalIntegrable
      (fun u : ℝ ↦ y u.toNNReal ω * (M.deflator u.toNNReal ω * V u.toNNReal ω)) volume 0 T)
    (hGprod : Integrable
      (fun z : ℝ × Ω ↦ M.cashCollateralGains y V (payFlows dates a n) z.1.toNNReal z.2)
      ((volume.restrict (Ioc (0 : ℝ) T)).prod Q))
    (hG : Martingale (fun t ↦ M.cashCollateralGains y V (payFlows dates a n) (min t T)) M.𝓕 Q)
    {s : ℝ≥0} (hs : s ≤ T) :
    V s =ᵐ[Q] (M.withCashCollateral y hy).exDividendPriceAt Q s (payFlows dates a n) := by
  let := hQ.isProb
  let E := M.withCashCollateral y hy
  let c := payFlows dates a n
  let H := fun t ω ↦ E.deflator t ω * V t ω + E.paidPV t c ω
  have hH : Martingale (fun t ↦ H (min t T)) M.𝓕 Q :=
    cashCollateralGains_effective_martingale hy hb dates a n hobs hint hV hpath hGprod hG
  have h := ((martingale_min_iff (S := H)).mp hH).2.2 hs (le_refl T)
  have he := CashflowValueInputs.payFlows (M := E) (Q := Q) dates a n hobs hint
  have hpaid : E.paidPV T c = E.cashflowPV c := by
    change E.paidPV T (payFlows dates a n) = _
    rw [E.paidPV_payFlows dates a n T,
      Finset.filter_true_of_mem (fun i hi ↦ hdates i (Finset.mem_range.mp hi))]
    funext ω
    change (∑ i ∈ Finset.range n, fun v ↦ E.deflator (dates i) v *
      (a i).eval (scenarioAt E.asset v)) ω = E.cashflowPV (payFlows dates a n) ω
    rw [Finset.sum_apply, cashflowPV, HasCashflows.pathPV_contract, pathPV_payFlows]
  have hfinal : H T =ᵐ[Q] E.cashflowPV c := by
    filter_upwards [hend] with ω hω
    change V T ω = 0 at hω
    simp [H, hω, hpaid]
  have hh : H s =ᵐ[Q] Q[E.cashflowPV c | E.𝓕 s] :=
    h.trans (condExp_congr_ae hfinal)
  filter_upwards [hh, deflatedGains_ae_eq_condExp he s] with ω h₁ h₂
  change E.deflator s ω * V s ω + E.paidPV s c ω = Q[E.cashflowPV c | E.𝓕 s] ω at h₁
  change E.deflatedGains Q c s ω = Q[E.cashflowPV c | E.𝓕 s] ω at h₂
  rw [← h₂] at h₁
  change _ = E.paidPV s c ω + E.deflator s ω * E.exDividendPriceAt Q s c ω at h₁
  apply mul_left_cancel₀ (E.deflator_pos s ω).ne'
  exact add_left_cancel ((add_comm _ _).trans h₁)

/-- The schedule pricer can also be written with the relative discount inside the conditional
expectation. For a cash-collateral evaluator the ratios are given by
`deflatorRatio_withCashCollateral`.
Integrability is required also in the date-`s` units used inside this expectation. -/
theorem exDividendPriceAt_payFlows_relativeDiscount
    (dates : ℕ → ℝ≥0) (a : ℕ → Payoff ι) (n : ℕ) (s : ℝ≥0)
    (hint : Integrable (M.remainingPV s (payFlows dates a n)) Q)
    (hrel : Integrable (fun ω ↦ ∑ i ∈ (Finset.range n).filter (fun i ↦ s < dates i),
      (M.deflator (dates i) ω / M.deflator s ω) * (a i).eval (scenarioAt M.asset ω)) Q) :
    M.exDividendPriceAt Q s (payFlows dates a n) =ᵐ[Q]
      Q[(fun ω ↦
        ∑ i ∈ (Finset.range n).filter (fun i ↦ s < dates i),
          (M.deflator (dates i) ω / M.deflator s ω) *
            (a i).eval (scenarioAt M.asset ω)) | M.𝓕 s] := by
  let R := M.remainingPV s (payFlows dates a n)
  let D := fun ω ↦ (M.deflator s ω)⁻¹
  have hD : StronglyMeasurable[M.𝓕 s] D :=
    (M.stronglyMeasurable_deflator s).measurable.inv.stronglyMeasurable
  have hfun : D * R = fun ω ↦ ∑ i ∈ (Finset.range n).filter (fun i ↦ s < dates i),
      (M.deflator (dates i) ω / M.deflator s ω) * (a i).eval (scenarioAt M.asset ω) := by
    funext ω
    simp only [Pi.mul_apply, D, R, M.remainingPV_payFlows, Finset.sum_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [div_eq_mul_inv]; ring
  have hce := condExp_mul_of_stronglyMeasurable_left hD (hfun.symm ▸ hrel) hint
  filter_upwards [hce] with ω hω
  simp only [hfun, Pi.mul_apply, D, R] at hω
  rw [hω, exDividendPriceAt, div_eq_mul_inv, mul_comm]

/-- A common collateral agreement cancels out of the terminal density of the traded account
change. This is an equality of measures, not a claim that either adjusted balance trades. -/
theorem numeraireMeasure_withCashCollateral (y : ℝ≥0 → Ω → ℝ)
    (hy : IsStronglyProgressive M.𝓕 y) (N : ℝ≥0 → Ω → ℝ) (b₀ n₀ : ℝ) :
    numeraireMeasure Q ((M.withCashCollateral y hy).numeraire T)
      (fun ω ↦ N T ω / collateralFactor y T ω) b₀ n₀ =
      numeraireMeasure Q (M.numeraire T) (N T) b₀ n₀ := by
  unfold numeraireMeasure numeraireDensity
  congr 1
  funext ω
  congr 1
  change (N T ω / collateralFactor y T ω) * b₀ /
    (n₀ * (M.numeraire T ω / collateralFactor y T ω)) =
      N T ω * b₀ / (n₀ * M.numeraire T ω)
  rw [div_mul_eq_mul_div, ← mul_div_assoc, div_div_div_cancel_right₀
    (collateralFactor_pos y T ω).ne']

/-- With the same collateral yield on both legs, settlement at spot and conversion of
the conditional foreign value give the same domestic value. The foreign law is generated by the
**traded** foreign cash account `k` in the domestic market. This applies to any finite schedule
of signed payment-date observable payoffs. The identity uses the totalized `collateralFactor`
algebraically; interpreting it as accrued collateral yield requires path integrability on the
relevant intervals. The last component gives the whole-schedule inception price, including
any initial exchanges. -/
theorem cashCollateral_currencyConvertedLeg {k : ι} {X : ℝ≥0 → Ω → ℝ} {b₀ f₀ x₀ : ℝ}
    (hQ : M.IsPricingMeasure T Q) (h𝓕 : F.𝓕 = M.𝓕)
    (y : ℝ≥0 → Ω → ℝ) (hy : IsStronglyProgressive M.𝓕 y)
    (hX : ∀ t ω, 0 < X t ω) (hk : ∀ t ω, M.asset k t ω = X t ω * F.numeraire t ω)
    (hB₀ : ∀ ω, M.numeraire 0 ω = b₀) (hF₀ : ∀ ω, F.numeraire 0 ω = f₀)
    (hX₀ : ∀ ω, X 0 ω = x₀)
    (dates : ℕ → ℝ≥0) (fx : ℝ≥0 → Payoff ι) (a : ℕ → Payoff ι) (aF : ℕ → Payoff κ) (n : ℕ)
    (hdates : ∀ i < n, dates i ≤ T)
    (hobs : ∀ i < n, ∀ p ∈ ((fx (dates i)).mul (a i)).obsList, p.2 ≤ dates i)
    (hfx : ∀ i < n, ∀ ω, (fx (dates i)).eval (scenarioAt M.asset ω) = X (dates i) ω)
    (ha : ∀ i < n, ∀ ω, (a i).eval (scenarioAt M.asset ω) = (aF i).eval (scenarioAt F.asset ω))
    (hint : ∀ i < n, Integrable (fun ω ↦ (M.withCashCollateral y hy).deflator (dates i) ω *
      ((fx (dates i)).mul (a i)).eval (scenarioAt M.asset ω)) Q) :
    let QF := numeraireMeasure Q (M.numeraire T) (M.asset k T) b₀ (x₀ * f₀)
    let E := M.withCashCollateral y hy
    let EF := F.withCashCollateral y (h𝓕.symm ▸ hy)
    (∀ s, E.exDividendPriceAt Q s (currencyConvertedLeg dates fx a n) =ᵐ[Q]
      fun ω ↦ X s ω * EF.exDividendPriceAt QF s (payFlows dates aF n) ω) ∧
    E.price Q (currencyConvertedLeg dates fx a n) = x₀ * EF.price QF (payFlows dates aF n) := by
  let := hQ.isProb
  dsimp only
  let E := M.withCashCollateral y hy
  let EF := F.withCashCollateral y (h𝓕.symm ▸ hy)
  let N := fun t ω ↦ M.asset k t ω / collateralFactor y t ω
  have hn : ∀ t ω, 0 < N t ω := fun t ω ↦ div_pos
    (hk t ω ▸ mul_pos (hX t ω) (F.numeraire_pos t ω)) (collateralFactor_pos y t ω)
  have hNa : StronglyAdapted E.𝓕 N := fun t ↦
    ((M.asset_adapted k t).measurable.div
      (collateralFactor_adapted hy t).measurable).stronglyMeasurable
  have hN₀ (ω : Ω) : N 0 ω = x₀ * f₀ := by
    simp only [N, collateralFactor_zero, div_one, hk, hX₀, hF₀]
  have hE₀ (ω : Ω) : E.numeraire 0 ω = b₀ := by
    change M.numeraire 0 ω / collateralFactor y 0 ω = b₀
    rw [collateralFactor_zero, div_one, hB₀]
  have hratio (t : ℝ≥0) (ω : Ω) : N t ω / E.numeraire t ω = M.deflated k t ω :=
    div_div_div_cancel_right₀ (collateralFactor_pos y t ω).ne' (M.asset k t ω) (M.numeraire t ω)
  have hmart : Martingale (fun t ω ↦ N (min t T) ω / E.numeraire (min t T) ω) E.𝓕 Q := by
    simp_rw [hratio]
    exact hQ.martingale k
  let A := E.withNumeraire N hn hNa
  let QF := numeraireMeasure Q (M.numeraire T) (M.asset k T) b₀ (x₀ * f₀)
  have hQF : numeraireMeasure Q (E.numeraire T) (N T) b₀ (x₀ * f₀) = QF :=
    numeraireMeasure_withCashCollateral y hy (M.asset k) b₀ (x₀ * f₀)
  let c := fun i ↦ (fx (dates i)).mul (a i)
  have hdef (t : ℝ≥0) (ω : Ω) :
      A.deflator t ω * X t ω = x₀ * EF.deflator t ω := by
    rw [deflator]
    change (N 0 ω / N t ω) * X t ω = x₀ * _
    rw [hN₀, deflator_withCashCollateral]
    change x₀ * f₀ / (M.asset k t ω / collateralFactor y t ω) * X t ω =
      x₀ * (collateralFactor y t ω * (F.numeraire 0 ω / F.numeraire t ω))
    rw [hk, hF₀]
    field_simp [(hX t ω).ne', (F.numeraire_pos t ω).ne', (collateralFactor_pos y t ω).ne']
  have hscaled (i : ℕ) (hi : i < n) (ω : Ω) :
      A.deflator (dates i) ω * (c i).eval (scenarioAt A.asset ω) =
        x₀ * (EF.deflator (dates i) ω * (aF i).eval (scenarioAt EF.asset ω)) := by
    change A.deflator (dates i) ω *
      ((fx (dates i)).eval (scenarioAt M.asset ω) * (a i).eval (scenarioAt M.asset ω)) =
        x₀ * (EF.deflator (dates i) ω * (aF i).eval (scenarioAt F.asset ω))
    rw [hfx i hi, ha i hi, ← mul_assoc, hdef, mul_assoc]
  have hAi (i : ℕ) (hi : i < n) : Integrable
      (fun ω ↦ A.deflator (dates i) ω * (c i).eval (scenarioAt A.asset ω)) QF := by
    rw [← hQF]
    exact (integrable_deflator_mul_withNumeraire_iff hn hNa hE₀ hN₀ hmart (hdates i hi)
      ((c i).measurable_eval_of_obsList_le E.asset (fun j u ↦ (E.asset_adapted j u).measurable)
        (hobs i hi)).stronglyMeasurable).2 (hint i hi)
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure Q
  have hx₀ : x₀ ≠ 0 := (hX₀ ω₀ ▸ hX 0 ω₀).ne'
  have hFi (i : ℕ) (hi : i < n) : Integrable
      (fun ω ↦ EF.deflator (dates i) ω * (aF i).eval (scenarioAt EF.asset ω)) QF :=
    ((hAi i hi).const_mul x₀⁻¹).congr (.of_forall fun ω ↦ by
      simp only [hscaled i hi, ← mul_assoc, inv_mul_cancel₀ hx₀, one_mul])
  change (∀ s, E.exDividendPriceAt Q s (payFlows dates c n) =ᵐ[Q] fun ω ↦
    X s ω * EF.exDividendPriceAt QF s (payFlows dates aF n) ω) ∧
    E.price Q (payFlows dates c n) = x₀ * EF.price QF (payFlows dates aF n)
  constructor
  · intro s
    have hchange := exDividendPriceAt_payFlows_withNumeraire hn hNa hE₀ hN₀ hmart dates c n
      hdates hobs hint s
    rw [hQF] at hchange
    refine hchange.symm.trans ?_
    have hrem : A.remainingPV s (payFlows dates c n) =
        x₀ • EF.remainingPV s (payFlows dates aF n) := by
      rw [A.remainingPV_payFlows, EF.remainingPV_payFlows]
      funext ω
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i hi ↦
        hscaled i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1) ω
    have hfin : Measurable (M.asset k T) := ((M.asset_adapted k T).mono (M.𝓕.le T)).measurable
    have hf₀ : 0 < f₀ := hF₀ ω₀ ▸ F.numeraire_pos 0 ω₀
    have hb₀ : 0 < b₀ := hB₀ ω₀ ▸ M.numeraire_pos 0 ω₀
    have hx₀' : 0 < x₀ := hX₀ ω₀ ▸ hX 0 ω₀
    have habs : Q ≪ QF := numeraireMeasure_absolutelyContinuous' hfin (M.measurable_numeraire T)
      (fun ω ↦ hk T ω ▸ mul_pos (hX T ω) (F.numeraire_pos T ω)) (M.numeraire_pos T)
      hb₀ (mul_pos hx₀' hf₀)
    have hce := habs.ae_le (condExp_smul (μ := QF) x₀
      (EF.remainingPV s (payFlows dates aF n)) (EF.𝓕 s))
    filter_upwards [hce] with ω hw
    change QF[A.remainingPV s (payFlows dates c n) | M.𝓕 s] ω / A.deflator s ω =
      X s ω * (QF[EF.remainingPV s (payFlows dates aF n) | F.𝓕 s] ω / EF.deflator s ω)
    change QF[x₀ • EF.remainingPV s (payFlows dates aF n) | F.𝓕 s] ω =
      x₀ * QF[EF.remainingPV s (payFlows dates aF n) | F.𝓕 s] ω at hw
    rw [hrem, ← h𝓕, hw]
    apply (div_eq_iff (A.deflator_pos s ω).ne').2
    let z := QF[EF.remainingPV s (payFlows dates aF n) | F.𝓕 s] ω
    change x₀ * z = (X s ω * (z / EF.deflator s ω)) * A.deflator s ω
    calc
      _ = (A.deflator s ω * X s ω) * (z / EF.deflator s ω) := by
        rw [hdef, mul_assoc, mul_div_cancel₀ _ (EF.deflator_pos s ω).ne']
      _ = _ := by ring
  · have hchange := price_payFlows_withNumeraire hn hNa hE₀ hN₀ hmart dates c n hdates hobs hint
    rw [hQF] at hchange
    rw [← hchange, price_contract, price_contract, Contract.value_payFlows _ _ _ _ _ _ hAi,
      Contract.value_payFlows _ _ _ _ _ _ hFi, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Contract.value_pay, Contract.value_pay, ← integral_const_mul]
    exact integral_congr_ae (.of_forall (hscaled i (Finset.mem_range.mp hi)))

/-- The inception evaluation of the received foreign schedule uses settlement FX, and equals
the foreign evaluation converted at inception spot. The domestic schedule is evaluated
directly under `Q`; the change-of-law horizon only covers the foreign payments in this
identity. For a cash valuation of the whole swap on this horizon, both schedules must settle
on the horizon and be observable at payment, and the collateral yield must be integrable
along the paths. Initial exchanges enter as signed payments at zero. -/
theorem price_crossCurrencySwap_withCashCollateral {k : ι} {X : ℝ≥0 → Ω → ℝ} {b₀ f₀ x₀ : ℝ}
    (hQ : M.IsPricingMeasure T Q) (h𝓕 : F.𝓕 = M.𝓕)
    (y : ℝ≥0 → Ω → ℝ) (hy : IsStronglyProgressive M.𝓕 y)
    (hX : ∀ t ω, 0 < X t ω) (hk : ∀ t ω, M.asset k t ω = X t ω * F.numeraire t ω)
    (hB₀ : ∀ ω, M.numeraire 0 ω = b₀) (hF₀ : ∀ ω, F.numeraire 0 ω = f₀)
    (hX₀ : ∀ ω, X 0 ω = x₀) (fx : ℝ≥0 → Payoff ι)
    (td : ℕ → ℝ≥0) (ad : ℕ → Payoff ι) (nd : ℕ)
    (tf : ℕ → ℝ≥0) (af : ℕ → Payoff ι) (aF : ℕ → Payoff κ) (nf : ℕ)
    (hdates : ∀ i < nf, tf i ≤ T)
    (hobs : ∀ i < nf, ∀ p ∈ ((fx (tf i)).mul (af i)).obsList, p.2 ≤ tf i)
    (hfx : ∀ i < nf, ∀ ω, (fx (tf i)).eval (scenarioAt M.asset ω) = X (tf i) ω)
    (ha : ∀ i < nf, ∀ ω, (af i).eval (scenarioAt M.asset ω) = (aF i).eval (scenarioAt F.asset ω))
    (hd : ∀ i < nd, Integrable (fun ω ↦ (M.withCashCollateral y hy).deflator (td i) ω *
      (ad i).eval (scenarioAt M.asset ω)) Q)
    (hf : ∀ i < nf, Integrable (fun ω ↦ (M.withCashCollateral y hy).deflator (tf i) ω *
      ((fx (tf i)).mul (af i)).eval (scenarioAt M.asset ω)) Q) :
    let QF := numeraireMeasure Q (M.numeraire T) (M.asset k T) b₀ (x₀ * f₀)
    let E := M.withCashCollateral y hy
    let EF := F.withCashCollateral y (h𝓕.symm ▸ hy)
    E.price Q (crossCurrencySwap fx td ad nd tf af nf) =
      x₀ * EF.price QF (payFlows tf aF nf) - E.price Q (payFlows td ad nd) := by
  dsimp only
  let E := M.withCashCollateral y hy
  let f := currencyConvertedLeg tf fx af nf
  let d := payFlows td ad nd
  have h₁ : Integrable (fun ω ↦ f.pathPV (fun t ↦ E.deflator t ω) (scenarioAt E.asset ω)) Q :=
    Contract.integrable_pathPV_payFlows Q E.deflator E.asset tf _ nf hf
  have h₂ : Integrable (fun ω ↦ ((payFlows td ad nd).scale (-1)).pathPV
      (fun t ↦ E.deflator t ω) (scenarioAt E.asset ω)) Q := by
    simp only [Contract.pathPV_scale]
    exact (Contract.integrable_pathPV_payFlows Q E.deflator E.asset td ad nd hd).const_mul _
  have hfxVal := (cashCollateral_currencyConvertedLeg hQ h𝓕 y hy hX hk hB₀ hF₀ hX₀
    tf fx af aF nf hdates hobs hfx ha hf).2
  change E.price Q (f.both (.scale (-1) d)) = _ - E.price Q d
  calc
    _ = E.price Q f + (-1) * E.price Q d := by
      simp only [price_contract]
      rw [Contract.value_both Q E.deflator E.asset f (.scale (-1) d) h₁ h₂, Contract.value_scale]
    _ = _ := by
      change E.price Q (currencyConvertedLeg tf fx af nf) + (-1) * E.price Q d = _
      rw [hfxVal]
      ring

private theorem remainingPV_pay_of_lt (E : Market ι Ω) {s d : ℝ≥0} (hs : s < d) (a : Payoff ι) :
    E.remainingPV s (Contract.pay d a) =
      fun ω ↦ E.deflator d ω * a.eval (scenarioAt E.asset ω) := by
  funext ω
  rw [remainingPV, HasCashflows.remainingPV, HasCashflows.pathPV_contract, Contract.pathPV_pay,
    ite_eq_left hs]

private theorem exDividendPriceAt_payFlows_one_of_lt (B : Market ι Ω) (R : Measure Ω)
    {s d : ℝ≥0} (hs : s < d) (b : Payoff ι) :
    B.exDividendPriceAt R s (payFlows (fun _ ↦ d) (fun _ ↦ b) 1) =
      B.exDividendPriceAt R s (Contract.pay d b) := by
  unfold exDividendPriceAt
  rw [B.remainingPV_payFlows, remainingPV_pay_of_lt B hs]
  simp [hs]

/-- For a forward receiving one foreign unit and paying `strike` domestic units at `d`, the
conditional par strike is spot times the ratio of the foreign and domestic unit payment values,
both under the same collateral agreement. The result is at one fixed pre-settlement time. -/
theorem exDividendPriceAt_cashCollateralFXForward_eq_zero_iff
    {k : ι} {X : ℝ≥0 → Ω → ℝ} {b₀ f₀ x₀ : ℝ}
    (hQ : M.IsPricingMeasure T Q) (h𝓕 : F.𝓕 = M.𝓕)
    (y : ℝ≥0 → Ω → ℝ) (hy : IsStronglyProgressive M.𝓕 y)
    (hX : ∀ t ω, 0 < X t ω) (hk : ∀ t ω, M.asset k t ω = X t ω * F.numeraire t ω)
    (hB₀ : ∀ ω, M.numeraire 0 ω = b₀) (hF₀ : ∀ ω, F.numeraire 0 ω = f₀)
    (hX₀ : ∀ ω, X 0 ω = x₀)
    {s d : ℝ≥0} (hsd : s < d) (hd : d ≤ T) (fx : Payoff ι) (strike : ℝ)
    (hobs : ∀ p ∈ fx.obsList, p.2 ≤ d)
    (hfx : ∀ ω, fx.eval (scenarioAt M.asset ω) = X d ω)
    (hUnit : Integrable ((M.withCashCollateral y hy).deflator d) Q)
    (hFX : Integrable (fun ω ↦ (M.withCashCollateral y hy).deflator d ω *
      fx.eval (scenarioAt M.asset ω)) Q) :
    let QF := numeraireMeasure Q (M.numeraire T) (M.asset k T) b₀ (x₀ * f₀)
    let E := M.withCashCollateral y hy
    let EF := F.withCashCollateral y (h𝓕.symm ▸ hy)
    ∀ᵐ ω ∂Q, E.exDividendPriceAt Q s (Contract.pay d (fx.sub (.const strike))) ω = 0 ↔
      strike = X s ω * EF.exDividendPriceAt QF s (zeroCouponBond d) ω /
        E.exDividendPriceAt Q s (zeroCouponBond d) ω := by
  let := hQ.isProb
  dsimp only
  let E := M.withCashCollateral y hy
  let EF := F.withCashCollateral y (h𝓕.symm ▸ hy)
  let QF := numeraireMeasure Q (M.numeraire T) (M.asset k T) b₀ (x₀ * f₀)
  have h := (cashCollateral_currencyConvertedLeg hQ h𝓕 y hy hX hk hB₀ hF₀ hX₀
    (fun _ ↦ d) (fun _ ↦ fx) (fun _ ↦ .const 1) (fun _ ↦ .const 1) 1
    (fun _ _ ↦ hd) (fun _ _ ↦ by simpa [Payoff.obsList] using hobs)
    (fun _ _ ↦ hfx) (fun _ _ _ ↦ rfl) (fun _ _ ↦ by simpa [Payoff.eval] using hFX)).1 s
  change E.exDividendPriceAt Q s (payFlows (fun _ ↦ d) (fun _ ↦ fx.mul (.const 1)) 1) =ᵐ[Q]
    (fun ω ↦ X s ω *
      EF.exDividendPriceAt QF s (payFlows (fun _ ↦ d) (fun _ ↦ .const 1) 1) ω) at h
  rw [exDividendPriceAt_payFlows_one_of_lt E Q hsd (fx.mul (.const 1)),
    exDividendPriceAt_payFlows_one_of_lt EF QF hsd (.const 1)] at h
  let f := fun ω ↦ E.deflator d ω * fx.eval (scenarioAt E.asset ω)
  let g := E.deflator d
  have hgPos := condExp_pos_of_ae_pos (E.𝓕.le s) hUnit
    (.of_forall fun ω ↦ E.deflator_pos d ω)
  have hft : E.remainingPV s (Contract.pay d (fx.sub (.const strike))) = f - strike • g := by
    rw [remainingPV_pay_of_lt E hsd]
    funext ω
    simp only [Payoff.eval, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, f, g]
    ring
  have hpfx : E.remainingPV s (Contract.pay d (fx.mul (.const 1))) = f := by
    rw [remainingPV_pay_of_lt E hsd]
    simp [Payoff.eval, f]
  have hpg : E.remainingPV s (zeroCouponBond d) = g := by
    rw [remainingPV_pay_of_lt E hsd]
    simp [Payoff.eval, g]
  have hfVal := condExp_sub (show Integrable f Q from hFX)
    (show Integrable (strike • g) Q from hUnit.const_mul strike) (E.𝓕 s)
  have hgVal := condExp_smul (μ := Q) strike g (E.𝓕 s)
  filter_upwards [h, hgPos, hfVal, hgVal] with ω hx hpos h₁ h₂
  change E.exDividendPriceAt Q s (Contract.pay d (fx.mul (.const 1))) ω =
    X s ω * EF.exDividendPriceAt QF s (zeroCouponBond d) ω at hx
  change E.exDividendPriceAt Q s (Contract.pay d (fx.sub (.const strike))) ω = 0 ↔
    strike = X s ω * EF.exDividendPriceAt QF s (zeroCouponBond d) ω /
      E.exDividendPriceAt Q s (zeroCouponBond d) ω
  rw [← hx]
  simp only [exDividendPriceAt, hft, hpfx, hpg, h₁, Pi.sub_apply, h₂,
    Pi.smul_apply, smul_eq_mul]
  rw [div_eq_zero_iff, or_iff_left (E.deflator_pos s ω).ne',
    div_div_div_cancel_right₀ (E.deflator_pos s ω).ne', eq_div_iff hpos.ne']
  exact ⟨fun h ↦ (sub_eq_zero.mp h).symm, fun h ↦ sub_eq_zero.mpr h.symm⟩

/-- The spread annuity of a scheduled received floating leg, expressed in its own currency.
Discounting and projection must use the same collateral agreement. -/
noncomputable def floatingSpreadAnnuity (M : Market ι Ω) (Q : Measure Ω)
    (S : FloatingDebtSchedule) : ℝ :=
  ∑ i ∈ Finset.range S.periods, zeroCurve Q M.deflator (S.date (i + 1)) *
    (S.outstanding i * S.accrual i)

/-- The annuity is positive if a live period has positive principal; all scheduled
balances are nonnegative and the discount factors are positive. -/
theorem floatingSpreadAnnuity_pos [IsProbabilityMeasure Q] (S : FloatingDebtSchedule)
    (hD : ∀ i < S.periods, Integrable (M.deflator (S.date (i + 1))) Q)
    {j : ℕ} (hj : j < S.periods) (hprincipal : 0 < S.outstanding j) :
    0 < M.floatingSpreadAnnuity Q S := by
  have hb {i : ℕ} (hi : i ≤ S.periods) : 0 ≤ S.outstanding i := by
    have hmono : ∀ k, i ≤ k → k ≤ S.periods → S.outstanding k ≤ S.outstanding i := by
      intro k hik
      induction k, hik using Nat.le_induction with
      | base => exact fun _ ↦ le_rfl
      | succ k hik ih => exact fun hk ↦ (S.outstanding_le k hk).trans (ih (Nat.le_of_succ_le hk))
    simpa only [S.outstanding_final] using hmono S.periods hi le_rfl
  have hz (i : ℕ) (hi : i < S.periods) : 0 < zeroCurve Q M.deflator (S.date (i + 1)) := by
    unfold zeroCurve
    rw [integral_pos_iff_support_of_nonneg (fun ω ↦ (M.deflator_pos _ ω).le) (hD i hi)]
    have he : Function.support (M.deflator (S.date (i + 1))) = univ :=
      Set.eq_univ_of_forall fun ω ↦ (M.deflator_pos _ ω).ne'
    rw [he, measure_univ]
    exact zero_lt_one
  unfold floatingSpreadAnnuity
  exact Finset.sum_pos' (fun i hi ↦
    mul_nonneg (hz i (Finset.mem_range.mp hi)).le
      (mul_nonneg (hb (Finset.mem_range.mp hi).le) (S.accrual_pos i (Finset.mem_range.mp hi)).le))
    ⟨j, Finset.mem_range.mpr hj, mul_pos (hz j hj) (mul_pos hprincipal (S.accrual_pos j hj))⟩

/-- A received floating spread is par exactly at minus the signed baseline divided by the
foreign annuity converted at valuation spot. The zero-spread foreign value here is the value of
its actual `floatingRateNote` schedule, not a par-at-reset substitution. -/
theorem price_floatingRateBasis_eq_zero_iff {QF : Measure Ω} [IsProbabilityMeasure QF]
    (S : FloatingDebtSchedule) (index : ℕ → κ) {x : ℝ} (hx : 0 < x)
    (L : ℝ) (spread : ℝ)
    (hD : ∀ i < S.periods, Integrable (F.deflator (S.date (i + 1))) QF)
    (hL : ∀ i < S.periods, Integrable
      (fun ω ↦ F.deflator (S.date (i + 1)) ω * F.asset (index i) (S.date i) ω) QF)
    {j : ℕ} (hj : j < S.periods) (hprincipal : 0 < S.outstanding j) :
    x * F.price QF (floatingRateNote S index spread) - L = 0 ↔
      spread = -(x * F.price QF (floatingRateNote S index 0) - L) /
        (x * F.floatingSpreadAnnuity QF S) := by
  have hA := mul_pos hx (floatingSpreadAnnuity_pos S hD hj hprincipal)
  rw [price_floatingRateNote_spread spread hD hL, eq_div_iff hA.ne']
  unfold floatingSpreadAnnuity
  constructor
  · intro h
    linear_combination h
  · intro h
    linear_combination h

end Market
end MathFinLib
