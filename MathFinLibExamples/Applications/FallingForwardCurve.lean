/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# Does a falling forward curve predict falling rates?

A forward curve that slopes down is often read as a forecast of lower rates. Take the Ho–Lee model
with volatility `σ` under its pricing measure and ask which initial curve makes the short rate a
fair game, a local martingale.

The answer is one curve, `f₀(T) = f₀(0) - σ² T² / 2` (`isLocalMartingale_shortRate_iff`). For
`σ ≠ 0` it falls, and ever faster, while the rate is expected to stay where it is. In general the
mean of the short rate at `t` is the forward rate `f₀(t)` plus `σ² t² / 2` (`integral_shortRate`).
With a volatility of one percentage point per year, the forward rate for thirty years ahead is four
and a half points below today's rate on the curve that forecasts nothing (`thirty_years`).

**Inputs.** A constant volatility, a Brownian motion with continuous paths, and a continuous initial
curve that is the integral of its slope up to the horizon `H`.

**Limits.** The means are under the pricing measure. A forecast also depends on the price of risk,
which is not modelled. The short rate is normal and may become negative.

## Main results

* `isLocalMartingale_shortRate_iff`: the curve on which the short rate is a local martingale.
* `integral_shortRate`: the mean of the short rate.
* `thirty_years`: the gap at thirty years.

## References

* [T. Ho and S.-B. Lee, *Term structure movements and pricing interest rate contingent
  claims*][HoLee1986]
* [Heath–Jarrow–Morton, *Bond pricing and the term structure*][HeathJarrowMorton1992], §3

## Tags

Heath–Jarrow–Morton, Ho–Lee model, short rate, forward curve, expectations hypothesis, convexity,
JEL E43, MSC 91G30, MSC 60H30
-/

@[expose] public section

noncomputable section

namespace MathFinLib.Examples.FallingForwardCurve

open MeasureTheory ProbabilityTheory Set
open MathFinLib MathFinLib.HJM MathFinLib.FilteredIto
open MathFinLib.ItoIntegralL2 MathFinLib.ItoLocalMartingale
open MathFinLib.AdaptedDrift (driftPath)
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} (hB : IsMeasurablePathPreBrownian B μ)
  (hBc : ∀ ω, Continuous fun t ↦ B t ω) {H : ℝ≥0} (σ : ℝ) {f₀ f₀' : ℝ≥0 → ℝ}
  (hf₀ : Continuous f₀)

/-- `∫₀ᵀ σ² s ds = σ² T² / 2`. -/
private theorem integral_variance (T : ℝ≥0) :
    ∫ s in Ioc 0 T, σ ^ 2 * (s : ℝ) ∂timeMeasure = σ ^ 2 * T ^ 2 / 2 := by
  rw [setIntegral_timeMeasure_Ioc_eq_intervalIntegral zero_le fun s ↦ σ ^ 2 * s,
    intervalIntegral.integral_const_mul, integral_id, NNReal.coe_zero]
  ring

/-- **The curve that forecasts nothing.** On the initial curve `f₀(T) = f₀(0) + ∫₀ᵀ f₀'`, the short
rate of the Ho–Lee model, stopped at `H`, is a local martingale if and only if
`f₀(T) = f₀(0) - σ² T² / 2` for every `T ≤ H`. -/
theorem isLocalMartingale_shortRate_iff (hf₀' : Measurable f₀')
    (hint : IntegrableOn f₀' (Ioc 0 H) timeMeasure)
    (hfd : ∀ T ≤ H, f₀ T = f₀ 0 + ∫ u in Ioc 0 T, f₀' u ∂timeMeasure) :
    IsLocalMartingale (fun t ω ↦ (hoLee hB hBc H σ f₀ hf₀).shortRate (min t H) ω
        - (hoLee hB hBc H σ f₀ hf₀).shortRate 0 ω)
        (nullAugmentation (natFiltration hB.measurable) μ) μ ↔
      ∀ T ≤ H, f₀ T = f₀ 0 - σ ^ 2 * T ^ 2 / 2 := by
  have hv : IntegrableOn (fun s : ℝ≥0 ↦ σ ^ 2 * (s : ℝ)) (Ioc 0 H) timeMeasure :=
    integrableOn_Ioc_of_continuousOn (by fun_prop)
  have hsum (T : ℝ≥0) (hT : T ≤ H) :
      ∫ s in Ioc 0 T, (f₀' s + σ ^ 2 * (s : ℝ)) ∂timeMeasure = f₀ T - f₀ 0 + σ ^ 2 * T ^ 2 / 2 := by
    rw [integral_add (hint.mono_set (Ioc_subset_Ioc_right hT))
      (hv.mono_set (Ioc_subset_Ioc_right hT)), integral_variance, hfd T hT, add_sub_cancel_left]
  rw [(hoLee_hasItoDifferential_shortRate hB hBc σ hf₀ hf₀' hint hfd).isLocalMartingale_iff
    le_sup_right (fun _ ↦ hBc)
    (fun t ↦ ((hoLee hB hBc H σ f₀ hf₀).fwd_adapted t t).mono le_sup_left)
    (hoLee_isRegular hB hBc H σ f₀ hf₀).continuous_shortRate]
  refine ⟨fun h T hT ↦ ?_, fun h ↦ ae_of_all _ fun ω ↦ ?_⟩
  · obtain ⟨_, h0⟩ := h.exists
    have h1 := hsum T hT
    rw [integral_eq_zero_of_ae (ae_mono (Measure.restrict_mono_set _ (Ioc_subset_Ioc_right hT)) h0)]
      at h1
    linarith
  · refine ae_eq_zero_of_driftPath_eq_zero (u := fun s (_ : Ω) ↦ f₀' s + σ ^ 2 * (s : ℝ)) (ω := ω)
      (hint.add hv) fun T hT ↦ ?_
    rw [driftPath, hsum T hT, h T hT]
    ring

/-- **The mean of the short rate** at `t` is the forward rate for `t` plus `σ² t² / 2`, for every
continuous initial curve. -/
theorem integral_shortRate (t : ℝ≥0) :
    ∫ ω, (hoLee hB hBc H σ f₀ hf₀).shortRate t ω ∂μ = f₀ t + σ ^ 2 * t ^ 2 / 2 := by
  have hi (s : ℝ≥0) : Integrable (B s) μ := hB.toIsPreBrownianReal.integrable_eval s
  have hd : Integrable (fun ω ↦ σ * (B t ω - B 0 ω)) μ := ((hi t).sub (hi 0)).const_mul σ
  change ∫ ω, (f₀ t + σ ^ 2 * (t : ℝ) * ((t : ℝ) - t / 2) + σ * (B t ω - B 0 ω)) ∂μ = _
  rw [integral_add (integrable_const _) hd, integral_const, probReal_univ, one_smul,
    integral_const_mul, integral_sub (hi t) (hi 0), hB.toIsPreBrownianReal.integral_eval,
    hB.toIsPreBrownianReal.integral_eval]
  ring

/-- **Thirty years ahead.** With a volatility of one percentage point, take a curve on which the
short rate is a local martingale up to thirty years. Its thirty-year forward rate is four and a half
percentage points below today's short rate, and the mean of the short rate in thirty years is
today's. -/
theorem thirty_years (hf₀' : Measurable f₀')
    (hint : IntegrableOn f₀' (Ioc 0 30) timeMeasure)
    (hfd : ∀ T ≤ 30, f₀ T = f₀ 0 + ∫ u in Ioc 0 T, f₀' u ∂timeMeasure)
    (h : IsLocalMartingale (fun t ω ↦ (hoLee hB hBc 30 (1 / 100) f₀ hf₀).shortRate (min t 30) ω
      - (hoLee hB hBc 30 (1 / 100) f₀ hf₀).shortRate 0 ω)
      (nullAugmentation (natFiltration hB.measurable) μ) μ) :
    f₀ 30 = f₀ 0 - 45 / 1000 ∧
      ∫ ω, (hoLee hB hBc 30 (1 / 100) f₀ hf₀).shortRate 30 ω ∂μ = f₀ 0 := by
  have h1 := (isLocalMartingale_shortRate_iff hB hBc (1 / 100) hf₀ hf₀' hint hfd).1 h 30 le_rfl
  rw [integral_shortRate, h1]
  norm_num

end MathFinLib.Examples.FallingForwardCurve
