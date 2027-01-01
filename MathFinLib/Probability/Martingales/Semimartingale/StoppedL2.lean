/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Martingales.Semimartingale.PredictableBracket

/-!
# Square integrability and localization at stopping times

A bounded stopping time keeps the sample on a deterministic compact interval. Doob's
square-integrable path bound there gives one `L²` bound for every slice of the stopped process.
The same bound applies to the localized martingales and hence to their stopped differences.

## Main results

* `isSquareIntegrable_stoppedProcess_of_le_const`: bounded stopping of a càdlàg `L²` martingale.
* `IsLocallySquareIntegrable.stoppedProcess_sub_of_le_const`: localization on a bounded
  stochastic interval.
* `isLocallySquareIntegrable_of_continuous`: continuous adapted local martingales are locally `L²`.

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic
  Calculus*][KaratzasShreve1991], §1.3.

## Tags

càdlàg martingale, bounded stopping time, Doob inequality, MSC 60G44
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace MathFinLib

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {F : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0} {T : ℝ≥0}

/-- If `τ ≤ T` almost surely, the stopped process of a càdlàg square-integrable martingale is still
square integrable. Its uniform bound comes from the running norm on `[0,T]`, not a limit at `∞`. -/
theorem isSquareIntegrable_stoppedProcess_of_le_const (hX : IsSquareIntegrable X F P)
    (hτ : IsStoppingTime F τ) (hτT : ∀ᵐ ω ∂P, τ ω ≤ T) :
    IsSquareIntegrable (stoppedProcess X τ) F P := by
  have hm := hX.martingale.stoppedProcess (fun ω ↦ (hX.cadlag ω).isRightContinuous) hτ
  have hdom := memLp_toReal_supUpTo_of_martingale hX.martingale hX.cadlag (hX.memLp_two T)
  refine ⟨hm, fun ω ↦ (hX.cadlag ω).stoppedProcess τ, (iSup_le fun t ↦ eLpNorm_mono_ae
    (((hm.stronglyAdapted t).mono (F.le t)).aestronglyMeasurable) ?_).trans_lt hdom.eLpNorm_lt_top⟩
  filter_upwards [hτT] with ω hω
  let s := (min (t : WithTop ℝ≥0) (τ ω)).untopA
  have hs : s ≤ T := WithTop.coe_le_coe.1 ((coe_untopA_min _ _).trans_le
    ((min_le_right _ _).trans hω))
  change ‖X s ω‖ ≤ ‖(supUpTo T X ω).toReal‖
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg, ← toReal_eNorm]
  exact ENNReal.toReal_mono (supUpTo_lt_top (hX.cadlag ω) T).ne (enorm_le_supUpTo X hs ω)

/-- The difference of two bounded stoppings of a locally `L²` martingale is locally `L²`.
Localizing commutes with both stops, including the indicator that discards paths on which the
localizing time is zero. -/
theorem _root_.ProbabilityTheory.IsLocallySquareIntegrable.stoppedProcess_sub_of_le_const
    (hX : IsLocallySquareIntegrable X F P) {σ : Ω → WithTop ℝ≥0}
    (hσ : IsStoppingTime F σ) (hτ : IsStoppingTime F τ)
    (hσT : ∀ᵐ ω ∂P, σ ω ≤ T) (hτT : ∀ᵐ ω ∂P, τ ω ≤ T) :
    IsLocallySquareIntegrable (stoppedProcess X τ - stoppedProcess X σ) F P := by
  obtain ⟨ρ, hρ, hm⟩ := hX
  refine ⟨ρ, hρ, fun n ↦ ?_⟩
  simpa only [stoppedProcess_indicator_sub, stoppedProcess_indicator_comm',
    stoppedProcess_stoppedProcess', min_comm (ρ n _) (τ _), min_comm (ρ n _) (σ _)] using
    (isSquareIntegrable_stoppedProcess_of_le_const (hm n) hτ hτT).sub
      (isSquareIntegrable_stoppedProcess_of_le_const (hm n) hσ hσT)

/-- A continuous adapted local martingale is locally `L²`, by local domination of the
continuous process `X² - X₀²`. No moment assumption on `X₀` is needed. -/
theorem isLocallySquareIntegrable_of_continuous (hX : IsLocalMartingale X F P)
    (ha : StronglyAdapted F X) (hc : ∀ ω, Continuous (X · ω)) :
    IsLocallySquareIntegrable X F P := by
  let Z t ω := X t ω * X t ω - X 0 ω * X 0 ω
  have hZa : StronglyAdapted F Z := fun t ↦
    ((ha t).mul (ha t)).sub (((ha 0).mul (ha 0)).mono (F.mono zero_le))
  have hZc (ω : Ω) : Continuous (Z · ω) :=
    ((hc ω).mul (hc ω)).sub continuous_const
  exact (isLocallySquareIntegrable_iff_isLocallyDominated hX ha (fun ω ↦ (hc ω).isCadlag)).2
    ((isLocallyBounded_of_continuous hZa hZc).isLocallyDominated hZa (fun ω ↦ (hZc ω).isCadlag))

end MathFinLib
