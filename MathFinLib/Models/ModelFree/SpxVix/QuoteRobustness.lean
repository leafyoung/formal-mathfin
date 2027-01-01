/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.ModelFree.SpxVix.QuoteCertificate

/-!
# SPX/VIX quote separation with settlement error

The quoted call can settle on a different number from the variance-contract level in the model.
A joint law of the model and the settlement observation keeps this difference explicit. A bound on
its mean absolute size controls the difference in call values. The separating margin charges
this difference, the terminal log tail, and any excess of the first-date chord ceiling over the
squared strike. No support intervals for either index marginal are assumed. The financial
interpretation uses common normalized forward units, a positive annualization horizon `τ` and
positive distinct chord endpoints `a < b`. The algebraic identities do not need those restrictions.

## Main definitions

* `SpxVix.logChordCeilingExcess`: the liability above the squared strike at the first index date.

## Main results

* `SpxVix.quoteCertificatePayoff_add_debits_nonneg`: the pathwise hedge with both index adjustments.
* `SpxVix.two_mul_strike_mul_callTransform_le_debits`: the bound before settlement mismatch.
* `SpxVix.callTransform_le_of_mean_abs_error`: transfer between two settlement levels.
* `SpxVix.not_exists_calibratedLaw_of_settlementBid`: a positive spread-adjusted margin rules out a
  joint law with the given settlement error and upper price bounds.

## References

* [J. Guyon, *Dispersion-constrained martingale Schrödinger problems and the exact joint S&P 500/VIX
  smile calibration puzzle*][Guyon2024], §§3–4 and §7.

## Tags

SPX, VIX, settlement mismatch, bid–ask calibration, semistatic hedge, MSC 91G20
-/

@[expose] public section

open MeasureTheory Set Filter

namespace MathFinLib.SpxVix

/-- First-date transfer purchased to cover states where the chord ceiling exceeds the squared
strike. It is distinct from the terminal purchase protecting the log tail. -/
noncomputable def logChordCeilingExcess (τ a b K x : ℝ) : ℝ :=
  max (logChordVarianceBound τ a b x - K ^ 2) 0

/-- The two separate transfers give a nonnegative payoff for any strictly positive first and
second index levels, including outside the interval used to build the chord. -/
theorem quoteCertificatePayoff_add_debits_nonneg {τ a b K : ℝ} {ω : (ℝ × ℝ) × ℝ}
    (hx : 0 < X ω) (hy : 0 < Y ω) :
    0 ≤ quoteCertificatePayoff τ a b K ω + logChordTail τ a b (Y ω) +
      logChordCeilingExcess τ a b K (X ω) := by
  by_cases hV : K < V ω
  · rw [quoteCertificatePayoff_eq_of_lt hx hy hV]
    have ht := le_max_left (-(2 / τ) * Real.log (Y ω) - logChord τ a b (Y ω)) 0
    have he := le_max_left (logChordVarianceBound τ a b (X ω) - K ^ 2) 0
    unfold logChordTail logChordCeilingExcess
    linarith only [ht, he, sq_nonneg (V ω - K)]
  · change ¬ K < ω.1.2 at hV
    simp [quoteCertificatePayoff, payoff, dynamicGain, quoteCertificateDelta,
      quoteCertificateGamma, V, hV, max_eq_right (sub_nonpos.mpr (le_of_not_gt hV)),
      add_nonneg, logChordTail, logChordCeilingExcess]

section Calibrated

variable {τ a b K : ℝ} {μ θ ν : Measure ℝ} {Q : Measure ((ℝ × ℝ) × ℝ)}
  [IsProbabilityMeasure θ] [IsProbabilityMeasure ν]

/-- The model call is financed by the price of the terminal log tail and the price of the
first-date ceiling excess. No bound on either index's support is needed. -/
theorem two_mul_strike_mul_callTransform_le_debits
    (hQ : Q ∈ calibratedLaws τ μ θ ν) (hx : ∀ᵐ x ∂μ, 0 < x) (hy : ∀ᵐ y ∂ν, 0 < y)
    (hiX : Integrable id μ) (hiY : Integrable id ν) (hlogX : Integrable Real.log μ)
    (hlogY : Integrable Real.log ν) (hV2 : Integrable (fun v ↦ v ^ 2) θ) :
    (2 * K) * callTransform θ K ≤
      (∫ y, logChordTail τ a b y ∂ν) + ∫ x, logChordCeilingExcess τ a b K x ∂μ := by
  have := hQ.1.isProbabilityMeasure
  have : IsProbabilityMeasure μ := by
    rw [← hQ.1.measurePreserving_X.map_eq]
    infer_instance
  have ht : Integrable (logChordTail τ a b) ν := integrable_logChordTail hiY hlogY
  have hXaff : Integrable (logChord τ a b) μ := (integrable_const _).fun_add
    ((hiX.sub (integrable_const a)).const_mul (logChordSlope τ a b))
  have hc : Integrable (logChordCeilingExcess τ a b K) μ :=
    ((hXaff.fun_add (hlogX.const_mul (2 / τ))).sub (integrable_const (K ^ 2))).pos_part
  obtain ⟨hp, hpm⟩ := integrable_and_integral_quoteCertificatePayoff (a := a) (b := b)
    (K := K) hQ hx hy hiX hiY hlogX hlogY hV2
  have hh : 0 ≤ ∫ z, quoteCertificatePayoff τ a b K z + logChordTail τ a b (Y z) +
      logChordCeilingExcess τ a b K (X z) ∂Q := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hQ.1.measurePreserving_X.quasiMeasurePreserving.ae hx,
      hQ.1.measurePreserving_Y.quasiMeasurePreserving.ae hy] with z hzx hzy
    exact quoteCertificatePayoff_add_debits_nonneg hzx hzy
  have htQ : Integrable (fun z ↦ logChordTail τ a b (Y z)) Q := hQ.1.integrable_Y ht
  have hcQ : Integrable (fun z ↦ logChordCeilingExcess τ a b K (X z)) Q := hQ.1.integrable_X hc
  have htm : (∫ z, logChordTail τ a b (Y z) ∂Q) = ∫ y, logChordTail τ a b y ∂ν :=
    hQ.1.integral_Y ht.aestronglyMeasurable
  have hcm : (∫ z, logChordCeilingExcess τ a b K (X z) ∂Q) =
      ∫ x, logChordCeilingExcess τ a b K x ∂μ := hQ.1.integral_X hc.aestronglyMeasurable
  rw [integral_add (hp.fun_add htQ) hcQ, integral_add hp htQ, hpm, htm, hcm, neg_mul] at hh
  linarith only [hh]

end Calibrated

/-- Call value is one-Lipschitz under an observation error, in the mean absolute discrepancy of
any specified coupling. No conditional independence of the observations is assumed. -/
theorem callTransform_le_of_mean_abs_error {Ξ : Type*} [MeasurableSpace Ξ] {R : Measure Ξ}
    {θ η : Measure ℝ} [IsFiniteMeasure θ] [IsFiniteMeasure η] {v w : Ξ → ℝ} {K ε : ℝ}
    (hv : MeasurePreserving v R θ)
    (hw : MeasurePreserving w R η) (hiθ : Integrable id θ) (hiη : Integrable id η)
    (herr : (∫ z, |w z - v z| ∂R) ≤ ε) : callTransform η K ≤ callTransform θ K + ε := by
  have hiV : Integrable v R := hv.integrable_comp_of_integrable hiθ
  have hiW : Integrable w R := hw.integrable_comp_of_integrable hiη
  have hiVc : Integrable (fun z ↦ max (v z - K) 0) R :=
    hv.integrable_comp_of_integrable (integrable_call hiθ K)
  have hiWc : Integrable (fun z ↦ max (w z - K) 0) R :=
    hw.integrable_comp_of_integrable (integrable_call hiη K)
  have he : Integrable (fun z ↦ |w z - v z|) R := (hiW.sub hiV).abs
  have hb : (∫ z, max (w z - K) 0 ∂R) ≤ ∫ z, max (v z - K) 0 + |w z - v z| ∂R := by
    refine integral_mono hiWc (hiVc.fun_add he) (fun z ↦ max_le ?_ ?_)
    · linarith [le_abs_self (w z - v z), le_max_left (v z - K) 0]
    · exact add_nonneg (le_max_right _ _) (abs_nonneg _)
  have hvm : (∫ z, max (v z - K) 0 ∂R) = callTransform θ K := by
    change _ = ∫ x, max (x - K) 0 ∂θ
    rw [← hv.map_eq, integral_map hv.measurable.aemeasurable]
    rw [hv.map_eq]
    exact (integrable_call hiθ K).aestronglyMeasurable
  have hwm : (∫ z, max (w z - K) 0 ∂R) = callTransform η K := by
    change _ = ∫ x, max (x - K) 0 ∂η
    rw [← hw.map_eq, integral_map hw.measurable.aemeasurable]
    rw [hw.map_eq]
    exact (integrable_call hiη K).aestronglyMeasurable
  rw [integral_add hiVc he, hvm, hwm] at hb
  exact hb.trans (add_le_add le_rfl herr)

/-- A settlement bid cannot be matched if its proceeds exceed the sum of the two index debits
and the settlement-error reserve. `ρ` couples one canonical calibrated law `Q` with the observed
settlement law `η`. The reserve is a bound, not a claim that a hedge in the settlement difference
is traded. The asks on the two purchases must be independently justified. -/
theorem not_exists_calibratedLaw_of_settlementBid {τ a b K bid ask terminalAsk firstAsk ε : ℝ}
    {μ θ ν η : Measure ℝ} [IsProbabilityMeasure θ] [IsProbabilityMeasure ν] [IsFiniteMeasure η]
    (hK : 0 < K) (hmargin : terminalAsk + firstAsk + (2 * K) * ε < (2 * K) * bid)
    (hx : ∀ᵐ x ∂μ, 0 < x) (hy : ∀ᵐ y ∂ν, 0 < y) (hiX : Integrable id μ)
    (hiY : Integrable id ν) (hlogX : Integrable Real.log μ) (hlogY : Integrable Real.log ν)
    (hV2 : Integrable (fun v ↦ v ^ 2) θ) (hη : Integrable id η) :
    ¬ ∃ Q ∈ calibratedLaws τ μ θ ν, ∃ ρ : Measure (((ℝ × ℝ) × ℝ) × ℝ),
      MeasurePreserving Prod.fst ρ Q ∧ MeasurePreserving Prod.snd ρ η ∧
      (∫ z, |z.2 - V z.1| ∂ρ) ≤ ε ∧ callTransform η K ∈ Icc bid ask ∧
      (∫ y, logChordTail τ a b y ∂ν) ≤ terminalAsk ∧
      (∫ x, logChordCeilingExcess τ a b K x ∂μ) ≤ firstAsk := by
  rintro ⟨Q, hQ, ρ, hρQ, hρη, herr, hquote, ht, hf⟩
  have hV := ((memLp_two_iff_integrable_sq aestronglyMeasurable_id).2 hV2).integrable one_le_two
  have htransfer := callTransform_le_of_mean_abs_error (K := K)
    (hQ.1.measurePreserving_V.comp hρQ) hρη hV hη herr
  have hbase := two_mul_strike_mul_callTransform_le_debits (a := a) (b := b) (K := K)
    hQ hx hy hiX hiY hlogX hlogY hV2
  apply hmargin.not_ge
  calc
    (2 * K) * bid ≤ (2 * K) * (callTransform θ K + ε) :=
      mul_le_mul_of_nonneg_left (hquote.1.trans htransfer) (by positivity)
    _ ≤ terminalAsk + firstAsk + (2 * K) * ε := by
      rw [mul_add]
      exact add_le_add (hbase.trans (add_le_add ht hf)) le_rfl

end MathFinLib.SpxVix
