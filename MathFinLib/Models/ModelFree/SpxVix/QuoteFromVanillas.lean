/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.ModelFree.SpxVix.QuoteRobustness

/-!
# Charging the SPX/VIX debits at traded strikes

The endpoint tangents of the scaled negative logarithm bound the chord gap. At any traded interior
strike `r`, a sufficiently tall tent dominates that gap. It is a long call at each endpoint and
a short call at `r`, so the written leg crosses at the actual bid. The first-date reserve is
scaled down for the VIX strike squared. The terminal reserve still requires a separate scaled
negative-log position, net of the chord valued at the forward.

## Main definitions

* `SpxVix.logChordTentLeft`, `SpxVix.logChordTentRight`: slopes needed to cover the chord gap.
* `SpxVix.chordButterflyAsk`, `SpxVix.chordCeilingScale`: cost and first-date scaling.

## Main results

* `SpxVix.logChordDebits_price_le`: prices both debits from actually quoted strikes and a log leg.
* `SpxVix.not_exists_calibratedLaw_of_vanillaLogAsks`: a strict margin excludes every joint law
  and settlement coupling satisfying the quote and moment assumptions.

## References

* [J. Guyon, *Dispersion-constrained martingale Schrödinger problems and the exact joint S&P 500/VIX
  smile calibration puzzle*][Guyon2024], §§3–4 and §7.

## Tags

SPX, VIX, log contract, call butterfly, bid–ask calibration, MSC 91G20
-/

@[expose] public section

open MeasureTheory Set

namespace MathFinLib.SpxVix

/-- Slope of the left gap between the log chord and its endpoint tangent. -/
noncomputable def logChordTentLeft (τ a b : ℝ) : ℝ := logChordSlope τ a b + (2 / τ) / a

/-- Absolute slope of the right gap between the log chord and its endpoint tangent. -/
noncomputable def logChordTentRight (τ a b : ℝ) : ℝ := -(2 / τ / b) - logChordSlope τ a b

/-- Ask cost of the height-`H` tent with endpoint strikes `a`, `b` and middle strike `r`. -/
noncomputable def chordButterflyAsk (a r b H askA bidR askB : ℝ) : ℝ :=
  let α := H / (r - a)
  let β := H / (b - r)
  α * askA - (α + β) * bidR + β * askB

/-- Fraction of the tent needed for a first-date ceiling already reduced by `K²`. -/
noncomputable def chordCeilingScale (H K : ℝ) : ℝ := max (H - K ^ 2) 0 / H

private theorem logChord_eq_right {τ a b : ℝ} (hab : a < b) (y : ℝ) :
    logChord τ a b y = -(2 / τ) * Real.log b + logChordSlope τ a b * (y - b) := by
  have h := logChord_right τ hab.ne
  unfold logChord at h ⊢
  linarith only [h, mul_sub (logChordSlope τ a b) y a, mul_sub (logChordSlope τ a b) y b,
    mul_sub (logChordSlope τ a b) b a]

private theorem logChord_tangent_gaps {τ a b y : ℝ} (hτ : 0 < τ) (ha : 0 < a) (hab : a < b)
    (hy : 0 < y) :
    logChordVarianceBound τ a b y ≤ logChordTentLeft τ a b * (y - a) ∧
    logChordVarianceBound τ a b y ≤ logChordTentRight τ a b * (b - y) := by
  have htangent (x : ℝ) (hx : 0 < x) :
      -(2 / τ) * Real.log x - ((2 / τ) / x) * (y - x) ≤ -(2 / τ) * Real.log y := by
    have hl := Real.log_le_sub_one_of_pos (div_pos hy hx)
    have hr : y / x - 1 = (y - x) / x := by rw [sub_div, div_self hx.ne']
    rw [Real.log_div hy.ne' hx.ne', hr] at hl
    have h := mul_le_mul_of_nonneg_left hl (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hτ.le)
    rw [mul_div_left_comm] at h
    linarith only [h]
  have hl := htangent a ha
  have hr := htangent b (ha.trans hab)
  unfold logChordVarianceBound logChordTentLeft logChordTentRight
  refine ⟨?_, ?_⟩
  · unfold logChord
    nlinarith only [hl]
  · rw [logChord_eq_right hab]
    nlinarith only [hr]

private theorem chordButterflyAsk_intrinsic_eq_tent {a r b H y : ℝ}
    (har : a < r) (hrb : r < b) (hH : 0 ≤ H) :
    max (min ((H / (r - a)) * (y - a)) ((H / (b - r)) * (b - y))) 0 =
      chordButterflyAsk a r b H (max (y - a) 0) (max (y - r) 0) (max (y - b) 0) := by
  let α := H / (r - a)
  let β := H / (b - r)
  have hα : 0 ≤ α := div_nonneg hH (sub_nonneg.mpr har.le)
  have hβ : 0 ≤ β := div_nonneg hH (sub_nonneg.mpr hrb.le)
  have hL : α * (r - a) = H := div_mul_cancel₀ _ (sub_ne_zero.mpr har.ne')
  have hR : β * (b - r) = H := div_mul_cancel₀ _ (sub_ne_zero.mpr hrb.ne')
  have hdiff : α * (y - a) - β * (b - y) = (α + β) * (y - r) := by
    linear_combination hL - hR
  change max (min (α * (y - a)) (β * (b - y))) 0 =
    α * max (y - a) 0 - (α + β) * max (y - r) 0 + β * max (y - b) 0
  by_cases hya : y ≤ a
  · have hl : α * (y - a) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hα (sub_nonpos.mpr hya)
    rw [max_eq_right ((min_le_left _ _).trans hl), max_eq_right (sub_nonpos.mpr hya),
      max_eq_right (sub_nonpos.mpr (hya.trans har.le)),
      max_eq_right (sub_nonpos.mpr (hya.trans (har.trans hrb).le))]
    ring
  · have ha := (lt_of_not_ge hya).le
    by_cases hyr : y ≤ r
    · have hc : α * (y - a) ≤ β * (b - y) := sub_nonpos.mp (hdiff.trans_le
        (mul_nonpos_of_nonneg_of_nonpos (add_nonneg hα hβ) (sub_nonpos.mpr hyr)))
      rw [min_eq_left hc, max_eq_left (mul_nonneg hα (sub_nonneg.mpr ha)),
        max_eq_left (sub_nonneg.mpr ha), max_eq_right (sub_nonpos.mpr hyr),
        max_eq_right (sub_nonpos.mpr (hyr.trans hrb.le))]
      ring
    · have hr := (lt_of_not_ge hyr).le
      have hc : β * (b - y) ≤ α * (y - a) := sub_nonneg.mp (hdiff.symm ▸
        mul_nonneg (add_nonneg hα hβ) (sub_nonneg.mpr hr))
      rw [min_eq_right hc, max_eq_left (sub_nonneg.mpr ha), max_eq_left (sub_nonneg.mpr hr)]
      by_cases hyb : y ≤ b
      · rw [max_eq_left (mul_nonneg hβ (sub_nonneg.mpr hyb)), max_eq_right (sub_nonpos.mpr hyb)]
        linarith only [hdiff]
      · have hb := (lt_of_not_ge hyb).le
        rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos hβ (sub_nonpos.mpr hb)),
          max_eq_left (sub_nonneg.mpr hb)]
        nlinarith only [hdiff]

/-- Given a height that dominates the two tangent gaps at the chosen traded middle strike,
long/short call quotes at the actual three strikes bound both debits. Only the terminal debit
needs the separate log position. All three strikes are specified by the quotes. -/
theorem logChordDebits_price_le {τ a r b H K askA bidR askB : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hτ : 0 < τ) (ha : 0 < a) (har : a < r) (hrb : r < b) (hH : 0 ≤ H)
    (hL : logChordTentLeft τ a b * (r - a) ≤ H)
    (hR : logChordTentRight τ a b * (b - r) ≤ H)
    (hy : ∀ᵐ y ∂μ, 0 < y) (hi : Integrable id μ) (hl : Integrable Real.log μ)
    (hqA : callTransform μ a ≤ askA) (hqR : bidR ≤ callTransform μ r)
    (hqB : callTransform μ b ≤ askB) :
    (∫ y, logChordCeilingExcess τ a b K y ∂μ) ≤
        chordCeilingScale H K * chordButterflyAsk a r b H askA bidR askB ∧
    (∫ y, logChordTail τ a b y ∂μ) ≤ (∫ y, -(2 / τ) * Real.log y - logChord τ a b y ∂μ) +
        chordButterflyAsk a r b H askA bidR askB := by
  let α := H / (r - a)
  let β := H / (b - r)
  let f (y : ℝ) := max (min (α * (y - a)) (β * (b - y))) 0
  have hα : 0 ≤ α := div_nonneg hH (sub_nonneg.mpr har.le)
  have hβ : 0 ≤ β := div_nonneg hH (sub_nonneg.mpr hrb.le)
  have hf₀ (y : ℝ) : 0 ≤ f y := le_max_right _ _
  have hfH (y : ℝ) : f y ≤ H := by
    refine max_le ?_ hH
    rcases le_total y r with hyr | hry
    · exact (min_le_left _ _).trans
        ((mul_le_mul_of_nonneg_left (sub_le_sub_right hyr _) hα).trans_eq
          (div_mul_cancel₀ _ (sub_ne_zero.mpr har.ne')))
    · exact (min_le_right _ _).trans
        ((mul_le_mul_of_nonneg_left (sub_le_sub_left hry _) hβ).trans_eq
          (div_mul_cancel₀ _ (sub_ne_zero.mpr hrb.ne')))
  have hhc (y : ℝ) (hy₀ : 0 < y) : logChordVarianceBound τ a b y ≤ f y := by
    have hab := har.trans hrb
    obtain ⟨h₁, h₂⟩ := logChord_tangent_gaps hτ ha hab hy₀
    have hgap₀ (z : ℝ) (hz : 0 < z) (hz' : z ≤ a ∨ b ≤ z) :
        logChordVarianceBound τ a b z ≤ 0 := by
      have ⟨s, t⟩ := logChord_tangent_gaps hτ ha hab (y := z) hz
      have h₁' := (logChord_tangent_gaps hτ ha hab (y := b) (ha.trans hab)).1
      have h₂' := (logChord_tangent_gaps hτ ha hab (y := a) ha).2
      have hLa : 0 ≤ logChordTentLeft τ a b := by
        apply nonneg_of_mul_nonneg_left _ (sub_pos.mpr hab)
        simpa [logChordVarianceBound, logChord_right τ hab.ne] using h₁'
      have hRb : 0 ≤ logChordTentRight τ a b := by
        apply nonneg_of_mul_nonneg_left _ (sub_pos.mpr hab)
        simpa [logChordVarianceBound, logChord_left] using h₂'
      exact hz'.elim (fun k ↦ s.trans (mul_nonpos_of_nonneg_of_nonpos hLa (sub_nonpos.mpr k)))
        (fun k ↦ t.trans (mul_nonpos_of_nonneg_of_nonpos hRb (sub_nonpos.mpr k)))
    by_cases h : a ≤ y ∧ y ≤ b
    · refine (le_min (h₁.trans ?_) (h₂.trans ?_)).trans (le_max_left _ _)
      · exact mul_le_mul_of_nonneg_right ((le_div_iff₀ (sub_pos.mpr har)).mpr hL)
          (sub_nonneg.mpr h.1)
      · exact mul_le_mul_of_nonneg_right ((le_div_iff₀ (sub_pos.mpr hrb)).mpr hR)
          (sub_nonneg.mpr h.2)
    · exact (hgap₀ y hy₀ ((not_and_or.mp h).imp (fun k ↦ le_of_not_ge k)
        (fun k ↦ le_of_not_ge k))).trans (hf₀ y)
  have hA : Integrable (fun x ↦ α * max (x - a) 0) μ := (integrable_call hi a).const_mul α
  have hM : Integrable (fun x ↦ (α + β) * max (x - r) 0) μ := (integrable_call hi r).const_mul _
  have hB : Integrable (fun x ↦ β * max (x - b) 0) μ := (integrable_call hi b).const_mul β
  have heq (y : ℝ) : f y =
      α * max (y - a) 0 - (α + β) * max (y - r) 0 + β * max (y - b) 0 := by
    simpa only [chordButterflyAsk, f, α, β] using
      (chordButterflyAsk_intrinsic_eq_tent (y := y) har hrb hH)
  have hf : Integrable f μ := ((hA.sub hM).add hB).congr (.of_forall fun y ↦ (heq y).symm)
  have hval : (∫ y, f y ∂μ) ≤ chordButterflyAsk a r b H askA bidR askB := by
    simp only [heq]
    have hs : Integrable (fun x ↦ α * max (x - a) 0 - (α + β) * max (x - r) 0) μ := hA.sub hM
    rw [integral_add hs hB, integral_sub hA hM, integral_const_mul,
      integral_const_mul, integral_const_mul]
    exact add_le_add (sub_le_sub (mul_le_mul_of_nonneg_left hqA hα)
      (mul_le_mul_of_nonneg_left hqR (add_nonneg hα hβ))) (mul_le_mul_of_nonneg_left hqB hβ)
  have hc : Integrable (logChord τ a b) μ := (integrable_const _).fun_add
    ((hi.sub (integrable_const a)).const_mul (logChordSlope τ a b))
  have he : Integrable (logChordCeilingExcess τ a b K) μ :=
    ((hc.fun_add (hl.const_mul (2 / τ))).sub (integrable_const (K ^ 2))).pos_part
  have hlog : Integrable (fun y ↦ -(2 / τ) * Real.log y - logChord τ a b y) μ :=
    (hl.const_mul _).sub hc
  have hscale : 0 ≤ chordCeilingScale H K := div_nonneg (le_max_right _ _) hH
  constructor
  · have hfirst : ∀ᵐ y ∂μ, logChordCeilingExcess τ a b K y ≤ chordCeilingScale H K * f y :=
      hy.mono fun y hy₀ ↦ by
        change max (logChordVarianceBound τ a b y - K ^ 2) 0 ≤ _
        have hs := (hhc y hy₀).trans (hfH y)
        by_cases hHK : H ≤ K ^ 2
        · rw [max_eq_right (sub_nonpos.mpr (hs.trans hHK))]
          exact mul_nonneg hscale (hf₀ y)
        · have HK := (lt_of_not_ge hHK)
          have hHp := (sq_nonneg K).trans_lt HK
          refine max_le ?_ (mul_nonneg hscale (hf₀ y))
          unfold chordCeilingScale
          rw [max_eq_left (sub_nonneg.mpr HK.le), div_mul_eq_mul_div, le_div_iff₀ hHp]
          have h := mul_le_mul_of_nonneg_left (hfH y) (sq_nonneg K)
          nlinarith only [h, mul_le_mul_of_nonneg_right (hhc y hy₀) hH]
    have h := integral_mono_ae he (hf.const_mul (chordCeilingScale H K)) hfirst
    rw [integral_const_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_left hval hscale)
  · have htail (y : ℝ) (hy₀ : 0 < y) : logChordTail τ a b y ≤
        (-(2 / τ) * Real.log y - logChord τ a b y) + f y := by
      refine max_le (le_add_of_nonneg_right (hf₀ y)) ?_
      have h := hhc y hy₀
      unfold logChordVarianceBound at h
      linarith only [h]
    exact (integral_mono_ae (integrable_logChordTail hi hl) (hlog.fun_add hf)
      (hy.mono htail)).trans ((integral_add hlog hf).le.trans (add_le_add le_rfl hval))

/-- If the actual cost of the two quoted butterflies, the log leg net of the chord and the
settlement reserve is below the bid proceeds, there is no compatible joint law and coupling.
Finite vanilla quotes alone do not provide the log quote. -/
theorem not_exists_calibratedLaw_of_vanillaLogAsks
    {τ a r b H K bid ask xAskA xBidR xAskB yAskA yBidR yAskB fwd logAsk ε : ℝ}
    {μ θ ν η : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure θ]
    [IsProbabilityMeasure ν] [IsFiniteMeasure η]
    (hτ : 0 < τ) (ha : 0 < a) (har : a < r) (hrb : r < b) (hH : 0 ≤ H) (hK : 0 < K)
    (hL : logChordTentLeft τ a b * (r - a) ≤ H)
    (hR : logChordTentRight τ a b * (b - r) ≤ H)
    (hmargin : logAsk - logChord τ a b fwd + chordButterflyAsk a r b H yAskA yBidR yAskB +
      chordCeilingScale H K * chordButterflyAsk a r b H xAskA xBidR xAskB +
      (2 * K) * ε < (2 * K) * bid)
    (hx : ∀ᵐ x ∂μ, 0 < x) (hy : ∀ᵐ y ∂ν, 0 < y)
    (hiX : Integrable id μ) (hiY : Integrable id ν)
    (hlogX : Integrable Real.log μ) (hlogY : Integrable Real.log ν)
    (hV2 : Integrable (fun v ↦ v ^ 2) θ) (hη : Integrable id η)
    (hxA : callTransform μ a ≤ xAskA) (hxR : xBidR ≤ callTransform μ r)
    (hxB : callTransform μ b ≤ xAskB) (hyA : callTransform ν a ≤ yAskA)
    (hyR : yBidR ≤ callTransform ν r) (hyB : callTransform ν b ≤ yAskB)
    (hfwd : (∫ y, y ∂ν) = fwd) (hlog : (∫ y, -(2 / τ) * Real.log y ∂ν) ≤ logAsk) :
    ¬ ∃ Q ∈ calibratedLaws τ μ θ ν, ∃ ρ : Measure (((ℝ × ℝ) × ℝ) × ℝ),
      MeasurePreserving Prod.fst ρ Q ∧ MeasurePreserving Prod.snd ρ η ∧
      (∫ z, |z.2 - V z.1| ∂ρ) ≤ ε ∧ callTransform η K ∈ Icc bid ask := by
  have ht := (logChordDebits_price_le (K := K) hτ ha har hrb hH hL hR hy hiY hlogY hyA hyR hyB).2
  have he := (logChordDebits_price_le (K := K) hτ ha har hrb hH hL hR hx hiX hlogX hxA hxR hxB).1
  have hAff : Integrable (logChord τ a b) ν := (integrable_const _).fun_add
    ((hiY.sub (integrable_const a)).const_mul (logChordSlope τ a b))
  have hAffinePrice : (∫ y, logChord τ a b y ∂ν) = logChord τ a b fwd := by
    have hv : Integrable (fun y : ℝ ↦ y) ν := hiY
    have hi : Integrable (fun y ↦ y - a) ν := hv.sub (integrable_const a)
    have hsl : (∫ y, logChordSlope τ a b * (y - a) ∂ν) = logChordSlope τ a b * (fwd - a) := by
      rw [integral_const_mul, integral_sub hv (integrable_const a), hfwd, integral_const,
        probReal_univ, one_smul]
    unfold logChord
    rw [integral_add (integrable_const _) (hi.const_mul _), hsl, integral_const,
      probReal_univ, one_smul]
  rw [integral_sub (hlogY.const_mul _) hAff, hAffinePrice] at ht
  have htAsk := ht.trans (add_le_add (sub_le_sub_right hlog _) le_rfl)
  have h := not_exists_calibratedLaw_of_settlementBid (τ := τ) (a := a) (b := b) (ask := ask)
    hK hmargin hx hy hiX hiY hlogX hlogY hV2 hη
  rintro ⟨Q, hQ, ρ, hfst, hsnd, herr, hquote⟩
  exact h ⟨Q, hQ, ρ, hfst, hsnd, herr, hquote, htAsk, he⟩

end MathFinLib.SpxVix
