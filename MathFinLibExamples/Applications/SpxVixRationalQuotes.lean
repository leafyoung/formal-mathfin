/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib
public import MathFinLibExamples.Applications.SpxVixDeskData

/-!
# A proof-carrying rational SPX/VIX quote conflict

The index desk has forward `1`, quotes at strikes `1/2`, `1`, and `2`, and an ask of `29/125`
for the scaled terminal negative log. The VIX desk prices the strike-`1` call between `1/20`
and `3/50` using a two-atom model with the same variance-swap strike. The settlement reserve
allows a mean absolute deviation of `1/1000` in normalized units. The exact checker charges
less than `1/200` and excludes any joint calibration of the two desks.

## Main definitions

* `book`, `rareVixLaw`: the rational quote input and the VIX desk's two-atom witness.

## Main results

* `compute_book`: strict rejection with a rational cost bound; no rejection at equality.
* `negative_forward_gap_comparison`: when the forward lies below the left strike, the exact
  threshold includes both positive butterfly costs and the positive settlement reserve.
* `vix_desk_fits`: a fitted VIX desk with a second moment equal to the index implied variance.
* `no_joint_book`: no joint calibrated law or settlement coupling for the actual desk marginals.

## References

* [J. Guyon, *Dispersion-constrained martingale Schrödinger problems and the exact joint S&P 500/VIX
  smile calibration puzzle*][Guyon2024], §§3–4 and §7.

## Tags

SPX, VIX, rational certificate, bid–ask calibration, MSC 91G20
-/

@[expose] public section

open MeasureTheory Set MathFinLib MathFinLib.SpxVix
open MathFinLib.Examples.SpxVixQuoteConflict
  (atoms D firstSPXLaw terminalSPXLaw prob_atoms integrable_atoms integral_atoms)
open scoped ENNReal

namespace MathFinLib.Examples.SpxVixRationalQuotes

/-- Synthetic quote data. All executable inputs are rational. -/
def book : RationalQuoteBook :=
  ⟨2, 1 / 2, 1, 2, 1, 1 / 20, 3 / 50, ⟨1 / 2, 0, 0⟩, ⟨1 / 2, 1 / 3, 0⟩,
    1, 29 / 125, 1 / 1000⟩

/-- Six log terms certify the rejection without a floating-point oracle. Reducing the bid to
exactly the computed threshold leaves zero margin and does not certify rejection. -/
theorem compute_book : book.rejects 6 = true ∧ (book.reserveBound 6).2 < 1 / 200 ∧
    ({book with vixBid := (book.reserveBound 6).2 / 2}).rejects 6 = false := by
  simp only [book, RationalQuoteBook.rejects, RationalQuoteBook.reserveBound,
    RationalQuoteBook.butterflyCost]
  decide +kernel

private theorem variance_interval : (1 / 5 : ℝ) < D ∧ D ≤ 29 / 125 := by
  obtain ⟨hl, hu⟩ := rationalLogBounds_spec 6 (show (0 : ℚ) < 2 by decide)
  have h₁ : (3 / 5 : ℚ) < (rationalLogBounds 6 2).1 := by decide +kernel
  have h₂ : (rationalLogBounds 6 2).2 ≤ (87 / 125 : ℚ) := by decide +kernel
  have h₁' : ((3 / 5 : ℚ) : ℝ) < ((rationalLogBounds 6 2).1 : ℝ) := Rat.cast_lt.2 h₁
  have h₂' : ((rationalLogBounds 6 2).2 : ℝ) ≤ ((87 / 125 : ℚ) : ℝ) := Rat.cast_le.2 h₂
  push_cast at h₁' h₂'
  norm_num only [Rat.cast_ofNat] at hl hu
  unfold D
  exact ⟨by linarith only [h₁', hl], by linarith only [h₂', hu]⟩

/-- The nonzero volatility atom is `2`, with mass `D / 4`; the rest is at zero. -/
noncomputable def rareVixLaw : Measure ℝ := atoms (1 - D / 4) (D / 4) 0 2

private theorem rareMass_nonneg : 0 ≤ 1 - D / 4 := by linarith [variance_interval.2]
private theorem rareHigh_nonneg : 0 ≤ D / 4 := by linarith [variance_interval.1]

instance : IsProbabilityMeasure rareVixLaw :=
  prob_atoms 0 2 rareMass_nonneg rareHigh_nonneg (sub_add_cancel _ _)

private theorem rare_integral (f : ℝ → ℝ) :
    ∫ v, f v ∂rareVixLaw = (1 - D / 4) * f 0 + D / 4 * f 2 :=
  integral_atoms f rareMass_nonneg rareHigh_nonneg

/-- The explicit VIX book fits its own bid–ask spread and the same fair variance swap. -/
theorem vix_desk_fits : (∫ v, v ^ 2 ∂rareVixLaw) = D ∧
    callTransform rareVixLaw 1 ∈ Icc (1 / 20 : ℝ) (3 / 50) := by
  constructor
  · rw [rare_integral]
    ring
  · change (∫ v, max (v - 1) 0 ∂rareVixLaw) ∈ Icc _ _
    rw [rare_integral]
    norm_num [max_def, mem_Icc]
    exact ⟨by linarith [variance_interval.1], by linarith [variance_interval.2]⟩

/-- Both desks' marginal models and the explicit budget for settlement error cannot be joined.
The verifier uses quoted vanilla, forward and log inputs, not any hard SPX support constraint. -/
theorem no_joint_book :
    ¬ ∃ Q ∈ calibratedLaws 2 firstSPXLaw rareVixLaw terminalSPXLaw,
      ∃ ρ : Measure (((ℝ × ℝ) × ℝ) × ℝ),
        MeasurePreserving Prod.fst ρ Q ∧ MeasurePreserving Prod.snd ρ rareVixLaw ∧
        (∫ z, |z.2 - V z.1| ∂ρ) ≤ 1 / 1000 ∧
        callTransform rareVixLaw 1 ∈ Icc (1 / 20 : ℝ) (3 / 50) := by
  obtain ⟨hxA, hxR, hxB, hyA, hyR, hyB⟩ := SpxVixQuoteConflict.spx_butterfly_legs
  have hx : ∀ᵐ x ∂firstSPXLaw, 0 < x := by simp [firstSPXLaw]
  have hy : ∀ᵐ y ∂terminalSPXLaw, 0 < y := SpxVixQuoteConflict.terminal_support.mono
    (fun y h ↦ (by norm_num : (0 : ℝ) < 1 / 2).trans_le h.1)
  have hspx (f : ℝ → ℝ) : Integrable f terminalSPXLaw :=
    integrable_atoms (2 / 3) (1 / 3) (1 / 2) 2 f
  have hV : Integrable (fun v ↦ v ^ 2) rareVixLaw := integrable_atoms _ _ 0 2 _
  have hη : Integrable id rareVixLaw := integrable_atoms _ _ 0 2 _
  have : IsProbabilityMeasure firstSPXLaw := by unfold firstSPXLaw; infer_instance
  have hh := book.rejects_sound 6 compute_book.1 hx hy
    (by simpa only [firstSPXLaw] using (integrable_dirac (by simp) :
      Integrable (id : ℝ → ℝ) (Measure.dirac 1))) (hspx id)
    (by simpa only [firstSPXLaw] using (integrable_dirac (by simp) :
      Integrable Real.log (Measure.dirac 1))) (hspx Real.log) hV hη
  norm_num [book] at hh
  have hlog := SpxVixQuoteConflict.spx_scaledLog_eq_D.trans_le variance_interval.2
  norm_num at hyA hyR hlog
  rintro ⟨Q, hQ, ρ, hfst, hsnd, herror, hquote⟩
  exact (hh hxA.le hxR.ge hxB.le hyA.le hyR.ge hyB.le
    SpxVixQuoteConflict.spx_forward_and_call.1 hlog Q hQ ρ hfst hsnd herror hquote.1).not_ge hquote.2

/-- An arithmetic check with a negative forward-minus-left-strike gap and positive charges on
both dates and for settlement. Moving the proceeds by `1/400` across the threshold flips the
result. These inputs test evaluation of the certificate, not feasibility of the quote book. -/
theorem negative_forward_gap_comparison :
    let sample (bid : ℚ) : RationalQuoteBook :=
      ⟨2, 1, 5 / 4, 2, 1 / 4, bid, 3, ⟨41 / 256, 1 / 8, 5 / 64⟩, ⟨5 / 32, 71 / 512, 7 / 64⟩,
        1 / 2, 4 / 3, 1 / 100⟩
    let cost : ℚ := 25 / 24 + 1 / 64 + 1 / 200
    (sample (2 * (cost - 1 / 400))).rejects 1 = false ∧
      (sample (2 * (cost + 1 / 400))).rejects 1 = true := by
  intro sample cost
  simp only [sample, cost, RationalQuoteBook.rejects, RationalQuoteBook.reserveBound,
    RationalQuoteBook.butterflyCost]
  decide +kernel

end MathFinLib.Examples.SpxVixRationalQuotes
