/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.ModelFree.SpxVix.Potentials
public import MathFinLib.Probability.Laws.CallTransform
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-!
# A finite-quote SPX/VIX certificate with contractual terminal bounds

In normalized forward units, suppose the later SPX is contractually confined to `[a,b]`,
with `0 < a < b`. Its scaled negative logarithm is dominated by the chord through the two
endpoints. The chord at the current SPX, less its scaled negative logarithm, bounds the conditional
variance. Above any strike whose square dominates that bound on the declared current SPX region,
shorting the log contract and holding the chord slope in SPX (a short position) superhedges `2K`
calls of strike `K`. The hedge holds on the entire declared state domain, not just on a grid.
For unrestricted positive terminal levels, buy the positive part of the log contract less the
chord as tail protection. Its price caps the proceeds available from the written calls. With
contractual terminal bounds the tail protection is unnecessary; otherwise its upper price
must be supplied separately. Neither test infers support or a log-tail price from vanilla quotes.

## Main definitions

* `SpxVix.logChord`, `SpxVix.logChordVarianceBound`: the chord and the conditional variance bound.
* `SpxVix.quoteCertificateDelta`, `SpxVix.quoteCertificateGamma`, `SpxVix.quoteCertificatePayoff`:
  the holdings and payoff of the certificate.

## Main results

* `SpxVix.sq_V_le_logChordVarianceBound`: the conditional variance bound under any calibrated law.
* `SpxVix.quoteCertificatePayoff_eq_of_lt`, `SpxVix.quoteCertificatePayoff_nonneg`: the exact
  residual on exercise and the pathwise hedge.
* `SpxVix.callTransform_eq_zero_of_logChordVarianceBound`,
  `SpxVix.not_exists_calibratedLaw_of_positive_call_bid`: the restriction with terminal bounds.
* `SpxVix.two_mul_strike_mul_callTransform_le_logChordTail`,
  `SpxVix.not_exists_calibratedLaw_of_logChordTailAsk_lt_callBid`: the restriction with a
  separately priced tail hedge and no terminal upper bound or positive floor.

## References

* [J. Guyon, *Dispersion-constrained martingale Schrödinger problems and the exact joint S&P 500/VIX
  smile calibration puzzle*][Guyon2024], §§3–4, §7 and Appendix B.

## Tags

SPX, VIX, semistatic hedging, finite quotes, model-free bounds, MSC 91G20, MSC 60G42
-/

@[expose] public section

open MeasureTheory Set Filter

namespace MathFinLib.SpxVix

/-- Slope of the chord of the scaled negative logarithm on `[a,b]`. -/
noncomputable def logChordSlope (τ a b : ℝ) : ℝ :=
  (-(2 / τ) * Real.log b - (-(2 / τ) * Real.log a)) / (b - a)

/-- The affine chord through the scaled negative logarithm at `a` and `b`. -/
noncomputable def logChord (τ a b y : ℝ) : ℝ :=
  -(2 / τ) * Real.log a + logChordSlope τ a b * (y - a)

/-- The chord meets the scaled negative logarithm at its left endpoint. -/
theorem logChord_left (τ a b : ℝ) : logChord τ a b a = -(2 / τ) * Real.log a := by
  simp [logChord]

/-- The chord meets the scaled negative logarithm at its right endpoint. -/
theorem logChord_right {a b : ℝ} (τ : ℝ) (hab : a ≠ b) :
    logChord τ a b b = -(2 / τ) * Real.log b := by
  rw [logChord, logChordSlope, div_mul_cancel₀ _ (sub_ne_zero.mpr hab.symm)]
  ring

/-- The chord height above the scaled negative logarithm at the current index `x`. -/
noncomputable def logChordVarianceBound (τ a b x : ℝ) : ℝ :=
  logChord τ a b x + (2 / τ) * Real.log x

/-- The scaled negative logarithm lies below its chord on the full terminal interval. -/
theorem neg_mul_log_le_logChord {τ a b y : ℝ} (hτ : 0 < τ) (ha : 0 < a) (hab : a < b)
    (hy : y ∈ Icc a b) : -(2 / τ) * Real.log y ≤ logChord τ a b y := by
  let t : ℝ := (y - a) / (b - a)
  have hb : 0 < b - a := sub_pos.mpr hab
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hy.1) hb.le
  have ht' : t ≤ 1 := (div_le_one hb).2 (sub_le_sub_right hy.2 a)
  have he : t * (b - a) = y - a := div_mul_cancel₀ _ hb.ne'
  have hx : (1 - t) * a + t * b = y := by linarith [he]
  have h := (strictConvexOn_neg_mul_log hτ).convexOn.2
    (show a ∈ Ioi (0 : ℝ) from ha) (show b ∈ Ioi (0 : ℝ) from ha.trans hab)
    (sub_nonneg.mpr ht') ht (sub_add_cancel 1 t)
  simp only [smul_eq_mul, hx] at h
  convert h using 1
  unfold logChord logChordSlope t
  ring

/-- At the first date, hold the chord slope in the index on the call exercise event. -/
noncomputable def quoteCertificateDelta (τ a b K : ℝ) (z : ℝ × ℝ) : ℝ :=
  if K < z.2 then logChordSlope τ a b else 0

/-- At the first date, short one forward-starting log contract on the call exercise event. -/
noncomputable def quoteCertificateGamma (K : ℝ) (z : ℝ × ℝ) : ℝ :=
  if K < z.2 then -1 else 0

/-- The explicit certificate: short `2K` VIX calls and trade the index and log contract only on
exercise. There are no static SPX positions. -/
noncomputable def quoteCertificatePayoff (τ a b K : ℝ) : (ℝ × ℝ) × ℝ → ℝ :=
  payoff τ 0 (fun v ↦ -(2 * K) * max (v - K) 0) 0
    (quoteCertificateDelta τ a b K) (quoteCertificateGamma K)

/-- Upon exercise the residual is the squared call payoff plus the two nonnegative slack terms
when the terminal interval and the variance ceiling hold. -/
theorem quoteCertificatePayoff_eq_of_lt {τ a b K : ℝ} {ω : (ℝ × ℝ) × ℝ}
    (hx : 0 < X ω) (hy : 0 < Y ω) (hV : K < V ω) :
    quoteCertificatePayoff τ a b K ω = (V ω - K) ^ 2 +
      (K ^ 2 - logChordVarianceBound τ a b (X ω)) +
      (logChord τ a b (Y ω) - (-(2 / τ) * Real.log (Y ω))) := by
  unfold quoteCertificatePayoff payoff dynamicGain
  rw [Real.log_div hy.ne' hx.ne']
  change K < ω.1.2 at hV
  simp only [quoteCertificateDelta, quoteCertificateGamma, logChordVarianceBound, logChord,
    Pi.zero_apply, zero_add, add_zero, X, V, max_eq_left (sub_nonneg.mpr hV.le)]
  simp only [hV, ite_true]
  ring

/-- The hedge works for every state in the declared domain, regardless of the VIX level. -/
theorem quoteCertificatePayoff_nonneg {τ a b K : ℝ} {ω : (ℝ × ℝ) × ℝ}
    (hτ : 0 < τ) (ha : 0 < a) (hab : a < b) (hx : 0 < X ω) (hy : Y ω ∈ Icc a b)
    (hbound : logChordVarianceBound τ a b (X ω) ≤ K ^ 2) :
    0 ≤ quoteCertificatePayoff τ a b K ω := by
  by_cases hV : K < V ω
  · rw [quoteCertificatePayoff_eq_of_lt hx (ha.trans_le hy.1) hV]
    exact add_nonneg (add_nonneg (sq_nonneg _) (sub_nonneg.mpr hbound))
      (sub_nonneg.mpr (neg_mul_log_le_logChord hτ ha hab hy))
  · change ¬ K < ω.1.2 at hV
    simp [quoteCertificatePayoff, payoff, dynamicGain, quoteCertificateDelta,
      quoteCertificateGamma, V, hV, max_eq_right (sub_nonpos.mpr (le_of_not_gt hV))]

/-- The later index's scaled negative logarithm in excess of the chord, floored at zero.
This extra terminal purchase covers both tails. In particular, it is not bounded near zero. -/
noncomputable def logChordTail (τ a b y : ℝ) : ℝ :=
  max (-(2 / τ) * Real.log y - logChord τ a b y) 0

/-- With the tail protection added, the certificate holds for every positive terminal index
level, not just on the interval used to build the chord. -/
theorem quoteCertificatePayoff_add_logChordTail_nonneg {τ a b K : ℝ}
    {ω : (ℝ × ℝ) × ℝ} (hx : 0 < X ω) (hy : 0 < Y ω)
    (hbound : logChordVarianceBound τ a b (X ω) ≤ K ^ 2) :
    0 ≤ quoteCertificatePayoff τ a b K ω + logChordTail τ a b (Y ω) := by
  by_cases hV : K < V ω
  · rw [quoteCertificatePayoff_eq_of_lt hx hy hV]
    have ht := le_max_left (-(2 / τ) * Real.log (Y ω) - logChord τ a b (Y ω)) 0
    unfold logChordTail
    linarith only [ht, hbound, sq_nonneg (V ω - K)]
  · change ¬ K < ω.1.2 at hV
    simp [quoteCertificatePayoff, payoff, dynamicGain, quoteCertificateDelta,
      quoteCertificateGamma, V, hV, max_eq_right (sub_nonpos.mpr (le_of_not_gt hV)), logChordTail]

section Expectation

variable {τ a b K : ℝ} {μ θ ν : Measure ℝ} {Q : Measure ((ℝ × ℝ) × ℝ)}

/-- First and log moments suffice to price the terminal tail purchase. -/
theorem integrable_logChordTail [IsFiniteMeasure ν] (hiY : Integrable id ν)
    (hlogY : Integrable Real.log ν) : Integrable (logChordTail τ a b) ν := by
  have hc := (integrable_const (-(2 / τ) * Real.log a)).fun_add
    ((hiY.sub (integrable_const a)).const_mul (logChordSlope τ a b))
  exact ((hlogY.const_mul (-(2 / τ))).sub hc).pos_part

private theorem info_le : info ≤ (inferInstance : MeasurableSpace ((ℝ × ℝ) × ℝ)) :=
  measurable_fst.comap_le

private theorem integrable_scaledLogReturn (hc : IsCoupling μ θ ν Q)
    (hx : ∀ᵐ x ∂μ, 0 < x) (hy : ∀ᵐ y ∂ν, 0 < y)
    (hlogX : Integrable Real.log μ) (hlogY : Integrable Real.log ν) :
    Integrable (fun ω ↦ -(2 / τ) * Real.log (Y ω / X ω)) Q := by
  refine (((hc.integrable_Y hlogY).sub (hc.integrable_X hlogX)).const_mul (-(2 / τ))).congr ?_
  filter_upwards [hc.measurePreserving_X.quasiMeasurePreserving.ae hx,
    hc.measurePreserving_Y.quasiMeasurePreserving.ae hy] with ω hX hY
  exact congrArg (fun r ↦ -(2 / τ) * r) (Real.log_div hY.ne' hX.ne').symm

/-- Every canonical calibrated law respecting the contractual floor and cap satisfies the
state-dependent upper bound on conditional variance. -/
theorem sq_V_le_logChordVarianceBound [IsProbabilityMeasure ν]
    (hQ : Q ∈ calibratedLaws τ μ θ ν) (hτ : 0 < τ) (ha : 0 < a) (hab : a < b)
    (hx : ∀ᵐ x ∂μ, 0 < x) (hy : ∀ᵐ y ∂ν, y ∈ Icc a b)
    (hiY : Integrable id ν) (hlogX : Integrable Real.log μ) (hlogY : Integrable Real.log ν) :
    ∀ᵐ ω ∂Q, V ω ^ 2 ≤ logChordVarianceBound τ a b (X ω) := by
  obtain ⟨hc, hcondY, hcondLog⟩ := hQ
  have := hc.isProbabilityMeasure
  let s := logChordSlope τ a b
  let c := -(2 / τ) * Real.log a - s * a
  let G : ((ℝ × ℝ) × ℝ) → ℝ := fun ω ↦ c + (2 / τ) * Real.log (X ω)
  have hiG : Integrable G Q := (integrable_const c).add ((hc.integrable_X hlogX).const_mul _)
  have hGm : StronglyMeasurable[info] G :=
    (measurable_const.add (measurable_const.mul (Real.measurable_log.comp
      (measurable_fst.comp (comap_measurable Prod.fst))))).stronglyMeasurable
  have hL := integrable_scaledLogReturn (τ := τ) hc hx (hy.mono fun y h ↦ ha.trans_le h.1)
    hlogX hlogY
  have hle : (fun ω ↦ -(2 / τ) * Real.log (Y ω / X ω)) ≤ᵐ[Q] s • Y + G := by
    filter_upwards [hc.measurePreserving_X.quasiMeasurePreserving.ae hx,
      hc.measurePreserving_Y.quasiMeasurePreserving.ae hy] with ω hX hY
    have hxω : 0 < X ω := hX
    have hyω : Y ω ∈ Icc a b := hY
    change -(2 / τ) * Real.log (Y ω / X ω) ≤ s * Y ω + G ω
    rw [Real.log_div (ha.trans_le hyω.1).ne' hxω.ne']
    calc
      _ = -(2 / τ) * Real.log (Y ω) + (2 / τ) * Real.log (X ω) := by ring
      _ ≤ logChord τ a b (Y ω) + (2 / τ) * Real.log (X ω) := by
        have hpoint : -(2 / τ) * Real.log (Y ω) ≤ logChord τ a b (Y ω) :=
          neg_mul_log_le_logChord hτ ha hab hyω
        linarith only [hpoint]
      _ = _ := by dsimp [G, c, s, logChord]; ring
  have hiSY : Integrable (s • Y) Q := (show Integrable Y Q from hc.integrable_Y hiY).const_mul s
  have hG := condExp_of_stronglyMeasurable info_le hGm hiG
  filter_upwards [condExp_mono (m := info) hL (hiSY.add hiG) hle, hcondY, hcondLog,
    condExp_add hiSY hiG info, condExp_smul s Y info] with ω hm hY hL ha' hs
  simp only [Pi.add_apply] at ha'
  simp only [Pi.smul_apply, smul_eq_mul] at hs
  rw [hL, ha', hs, hY, hG] at hm
  convert hm using 1 <;> (dsimp [G, c, s, logChordVarianceBound, logChord]; ring)

/-- Integrating the two gains on the first-date exercise event gives zero under calibration. -/
theorem quoteCertificateDynamicGain_integrable_integral_eq_zero [IsProbabilityMeasure ν]
    (hQ : Q ∈ calibratedLaws τ μ θ ν) (hx : ∀ᵐ x ∂μ, 0 < x) (hy : ∀ᵐ y ∂ν, 0 < y)
    (hiX : Integrable id μ) (hiY : Integrable id ν)
    (hlogX : Integrable Real.log μ) (hlogY : Integrable Real.log ν)
    (hV2 : Integrable (fun v ↦ v ^ 2) θ) :
    Integrable (dynamicGain τ (quoteCertificateDelta τ a b K) (quoteCertificateGamma K)) Q ∧
    ∫ ω, dynamicGain τ (quoteCertificateDelta τ a b K) (quoteCertificateGamma K) ω ∂Q = 0 := by
  classical
  obtain ⟨hc, hcondY, hcondLog⟩ := hQ
  have := hc.isProbabilityMeasure
  let A : Set ((ℝ × ℝ) × ℝ) := {ω | K < V ω}
  let L : (ℝ × ℝ) × ℝ → ℝ := fun ω ↦ -(2 / τ) * Real.log (Y ω / X ω)
  have hA : MeasurableSet[info] A :=
    ⟨{z | K < z.2}, measurableSet_lt measurable_const measurable_snd, rfl⟩
  have hXm : Integrable X Q := hc.integrable_X hiX
  have hYm : Integrable Y Q := hc.integrable_Y hiY
  have hLm : Integrable L Q := integrable_scaledLogReturn hc hx hy hlogX hlogY
  have hVm : Integrable (fun ω ↦ V ω ^ 2) Q := hc.integrable_V hV2
  have hzero {f g : (ℝ × ℝ) × ℝ → ℝ} (hf : Integrable f Q) (hg : Integrable g Q)
      (h : Q[f | info] =ᵐ[Q] g) : ∫ ω in A, (f ω - g ω) ∂Q = 0 := by
    rw [integral_sub hf.integrableOn hg.integrableOn, ← setIntegral_condExp info_le hf hA,
      setIntegral_congr_ae (info_le A hA) (h.mono fun ω hω _ ↦ hω), sub_self]
  have heq : dynamicGain τ (quoteCertificateDelta τ a b K) (quoteCertificateGamma K) =
      fun ω ↦ logChordSlope τ a b * A.indicator (fun ω ↦ Y ω - X ω) ω -
        A.indicator (fun ω ↦ L ω - V ω ^ 2) ω := by
    funext ω
    by_cases h : K < ω.1.2
    · simp [dynamicGain, quoteCertificateDelta, quoteCertificateGamma, A, L, V, h]; ring
    · simp [dynamicGain, quoteCertificateDelta, quoteCertificateGamma, A, V, h]
  have h₁ : Integrable (fun ω ↦ logChordSlope τ a b * A.indicator (fun u ↦ Y u - X u) ω) Q :=
    ((hYm.sub hXm).indicator (info_le A hA)).const_mul (logChordSlope τ a b)
  have h₂ : Integrable (A.indicator (fun ω ↦ L ω - V ω ^ 2)) Q :=
    (hLm.sub hVm).indicator (info_le A hA)
  rw [heq]
  refine ⟨h₁.sub h₂, ?_⟩
  rw [integral_sub h₁ h₂, integral_const_mul, integral_indicator (info_le A hA),
    integral_indicator (info_le A hA), hzero hYm hXm hcondY, hzero hLm hVm hcondLog,
    mul_zero, sub_self]

/-- The portfolio payoff is integrable and its mean is the written call's value.
The dynamic gains have zero mean. -/
theorem integrable_and_integral_quoteCertificatePayoff [IsProbabilityMeasure θ]
    [IsProbabilityMeasure ν]
    (hQ : Q ∈ calibratedLaws τ μ θ ν) (hx : ∀ᵐ x ∂μ, 0 < x) (hy : ∀ᵐ y ∂ν, 0 < y)
    (hiX : Integrable id μ) (hiY : Integrable id ν)
    (hlogX : Integrable Real.log μ) (hlogY : Integrable Real.log ν)
    (hV2 : Integrable (fun v ↦ v ^ 2) θ) :
    Integrable (quoteCertificatePayoff τ a b K) Q ∧
    ∫ ω, quoteCertificatePayoff τ a b K ω ∂Q = -(2 * K) * callTransform θ K := by
  obtain ⟨hgi, hg⟩ := quoteCertificateDynamicGain_integrable_integral_eq_zero
    (a := a) (b := b) (K := K) hQ hx hy hiX hiY hlogX hlogY hV2
  have hVi : Integrable id θ :=
    ((memLp_two_iff_integrable_sq aestronglyMeasurable_id).2 hV2).integrable one_le_two
  have hi : Integrable (fun v ↦ max (v - K) 0) θ := integrable_call hVi K
  have hiV : Integrable (fun ω ↦ max (V ω - K) 0) Q := hQ.1.integrable_V hi
  have hcall : ∫ ω, max (V ω - K) 0 ∂Q = callTransform θ K :=
    hQ.1.integral_V hi.aestronglyMeasurable
  have hs := hiV.const_mul (-(2 * K))
  have hpay : quoteCertificatePayoff τ a b K = fun ω ↦ -(2 * K) * max (V ω - K) 0 +
      dynamicGain τ (quoteCertificateDelta τ a b K) (quoteCertificateGamma K) ω := by
    funext ω
    simp [quoteCertificatePayoff, payoff]
  rw [hpay]
  refine ⟨hs.fun_add hgi, ?_⟩
  rw [integral_add hs hgi, integral_const_mul, hg, add_zero, hcall]

/-- The mean payoff of the certificate is the static call price, with the written notional. -/
theorem integral_quoteCertificatePayoff [IsProbabilityMeasure θ] [IsProbabilityMeasure ν]
    (hQ : Q ∈ calibratedLaws τ μ θ ν) (hx : ∀ᵐ x ∂μ, 0 < x) (hy : ∀ᵐ y ∂ν, 0 < y)
    (hiX : Integrable id μ) (hiY : Integrable id ν)
    (hlogX : Integrable Real.log μ) (hlogY : Integrable Real.log ν)
    (hV2 : Integrable (fun v ↦ v ^ 2) θ) :
    ∫ ω, quoteCertificatePayoff τ a b K ω ∂Q = -(2 * K) * callTransform θ K :=
  (integrable_and_integral_quoteCertificatePayoff hQ hx hy hiX hiY hlogX hlogY hV2).2

/-- With arbitrary positive terminal levels, the price of `2K` VIX calls of strike `K` is
at most the price of the extra tail payoff. This uses log and first moments, not support bounds. -/
theorem two_mul_strike_mul_callTransform_le_logChordTail [IsProbabilityMeasure θ]
    [IsProbabilityMeasure ν] {R : Set ℝ}
    (hQ : Q ∈ calibratedLaws τ μ θ ν) (hx : ∀ᵐ x ∂μ, x ∈ R)
    (hR : ∀ x ∈ R, 0 < x ∧ logChordVarianceBound τ a b x ≤ K ^ 2)
    (hy : ∀ᵐ y ∂ν, 0 < y) (hiX : Integrable id μ) (hiY : Integrable id ν)
    (hlogX : Integrable Real.log μ) (hlogY : Integrable Real.log ν)
    (hV2 : Integrable (fun v ↦ v ^ 2) θ) :
    (2 * K) * callTransform θ K ≤ ∫ y, logChordTail τ a b y ∂ν := by
  have hi : Integrable (logChordTail τ a b) ν := integrable_logChordTail hiY hlogY
  have ht : Integrable (fun ω ↦ logChordTail τ a b (Y ω)) Q := hQ.1.integrable_Y hi
  have he : ∫ ω, logChordTail τ a b (Y ω) ∂Q = ∫ y, logChordTail τ a b y ∂ν :=
    hQ.1.integral_Y hi.aestronglyMeasurable
  obtain ⟨hc, hmean⟩ := integrable_and_integral_quoteCertificatePayoff (a := a) (b := b)
    (K := K) hQ (hx.mono fun x h ↦ (hR x h).1) hy hiX hiY hlogX hlogY hV2
  have hpay : 0 ≤ ∫ ω, quoteCertificatePayoff τ a b K ω + logChordTail τ a b (Y ω) ∂Q := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hQ.1.measurePreserving_X.quasiMeasurePreserving.ae hx,
      hQ.1.measurePreserving_Y.quasiMeasurePreserving.ae hy] with ω hX hY
    exact quoteCertificatePayoff_add_logChordTail_nonneg (hR _ hX).1 hY (hR _ hX).2
  rw [integral_add hc ht, hmean, he, neg_mul] at hpay
  linarith

/-- If the tail protection costs less than the bid proceeds, the whole-domain covered trade
rules out a joint law, even without a positive terminal floor or finite cap. The ask is for
the actual tail payoff, or an independently justified bound on its price. -/
theorem not_exists_calibratedLaw_of_logChordTailAsk_lt_callBid [IsProbabilityMeasure θ]
    [IsProbabilityMeasure ν] {R : Set ℝ} {bid ask tailAsk : ℝ}
    (hK : 0 < K) (hmargin : tailAsk < (2 * K) * bid)
    (hx : ∀ᵐ x ∂μ, x ∈ R) (hR : ∀ x ∈ R, 0 < x ∧ logChordVarianceBound τ a b x ≤ K ^ 2)
    (hy : ∀ᵐ y ∂ν, 0 < y) (hiX : Integrable id μ) (hiY : Integrable id ν)
    (hlogX : Integrable Real.log μ) (hlogY : Integrable Real.log ν)
    (hV2 : Integrable (fun v ↦ v ^ 2) θ) :
    ¬ ∃ Q ∈ calibratedLaws τ μ θ ν, callTransform θ K ∈ Icc bid ask ∧
      (∫ y, logChordTail τ a b y ∂ν) ≤ tailAsk := by
  rintro ⟨Q, hQ, hquote, ht⟩
  have h := two_mul_strike_mul_callTransform_le_logChordTail hQ hx hR hy hiX hiY hlogX hlogY hV2
  exact hmargin.not_ge ((mul_le_mul_of_nonneg_left hquote.1 (by positivity)).trans (h.trans ht))

/-- The continuum hedge forces zero call value whenever the model respects the declared SPX
region and terminal floor and cap, and the region's variance ceiling is no greater than `K²`. -/
theorem callTransform_eq_zero_of_logChordVarianceBound [IsProbabilityMeasure θ]
    [IsProbabilityMeasure ν] {R : Set ℝ}
    (hQ : Q ∈ calibratedLaws τ μ θ ν) (hτ : 0 < τ) (ha : 0 < a) (hab : a < b) (hK : 0 < K)
    (hx : ∀ᵐ x ∂μ, x ∈ R) (hR : ∀ x ∈ R, 0 < x ∧ logChordVarianceBound τ a b x ≤ K ^ 2)
    (hy : ∀ᵐ y ∂ν, y ∈ Icc a b) (hiX : Integrable id μ) (hiY : Integrable id ν)
    (hlogX : Integrable Real.log μ) (hlogY : Integrable Real.log ν)
    (hV2 : Integrable (fun v ↦ v ^ 2) θ) : callTransform θ K = 0 := by
  have hpay : 0 ≤ ∫ ω, quoteCertificatePayoff τ a b K ω ∂Q := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hQ.1.measurePreserving_X.quasiMeasurePreserving.ae hx,
      hQ.1.measurePreserving_Y.quasiMeasurePreserving.ae hy] with ω hX hY
    exact quoteCertificatePayoff_nonneg hτ ha hab (hR _ hX).1 hY (hR _ hX).2
  rw [integral_quoteCertificatePayoff hQ (hx.mono fun x h ↦ (hR x h).1)
    (hy.mono fun y h ↦ ha.trans_le h.1) hiX hiY hlogX hlogY hV2] at hpay
  refine le_antisymm ?_ (callTransform_nonneg K)
  by_contra! h
  exact (mul_neg_of_neg_of_pos (by linarith : -(2 * K) < 0) h).not_ge hpay

/-- Selling `2K` calls at the bid has strictly negative upfront cost when the strike and bid
are strictly positive. The two first-date gains require no initial investment. -/
theorem quoteCertificate_cost_neg {bid : ℝ} (hK : 0 < K) (hbid : 0 < bid) :
    -(2 * K) * bid < 0 := mul_neg_of_neg_of_pos (by linarith) hbid

/-- No canonical calibrated law can price this quote inside the spread. The ask need not be used:
the bid contradicts the zero upper bound, so the same test excludes any larger book containing
this quote. -/
theorem not_exists_calibratedLaw_of_positive_call_bid [IsProbabilityMeasure θ]
    [IsProbabilityMeasure ν] {R : Set ℝ} {bid ask : ℝ}
    (hτ : 0 < τ) (ha : 0 < a) (hab : a < b) (hK : 0 < K) (hbid : 0 < bid)
    (hx : ∀ᵐ x ∂μ, x ∈ R) (hR : ∀ x ∈ R, 0 < x ∧ logChordVarianceBound τ a b x ≤ K ^ 2)
    (hy : ∀ᵐ y ∂ν, y ∈ Icc a b) (hiX : Integrable id μ) (hiY : Integrable id ν)
    (hlogX : Integrable Real.log μ) (hlogY : Integrable Real.log ν)
    (hV2 : Integrable (fun v ↦ v ^ 2) θ) :
    ¬ ∃ Q ∈ calibratedLaws τ μ θ ν, callTransform θ K ∈ Icc bid ask := by
  rintro ⟨Q, hQ, hquote⟩
  have h0 := callTransform_eq_zero_of_logChordVarianceBound hQ hτ ha hab hK hx hR hy
    hiX hiY hlogX hlogY hV2
  exact hbid.not_ge (hquote.1.trans_eq h0)

end Expectation

end MathFinLib.SpxVix
