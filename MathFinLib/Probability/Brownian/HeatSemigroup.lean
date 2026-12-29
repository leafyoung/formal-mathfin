/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import BrownianMotion.Gaussian.BrownianMotion
public import MathFinLib.Probability.Analysis.IndepFreezing

/-!
# Conditional Gaussian smoothing along a Brownian path

For a filtered pre-Brownian motion, the value at time `s ≤ t` of a payoff of the form
`f (Y + W t)` is a Gaussian average with the time-`s` variable `Y + W s` held fixed.
This uses the independence of the Brownian increment from the past and the existing
conditional expectation formula for freezing an independent variable.

## Main results

* `condExp_comp_add_brownian` expresses this conditional expectation as an integral
  against the standard normal law. The shifted payoff must be integrable.

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  §2.5.

## Tags

Brownian motion, heat semigroup, Gaussian smoothing, conditional expectation, MSC 60J65
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **The heat semigroup as a conditional expectation.** For `Y` known at time `s ≤ t`, the
value at time `s` of `f (Y + W t)` is the average of `f (Y + W s + √(t - s) z)` over a standard
normal `z`. -/
theorem condExp_comp_add_brownian [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ}
    {ℱ : Filtration ℝ≥0 mΩ} (hW : IsFilteredPreBrownian W ℱ P) {s t : ℝ≥0} (hst : s ≤ t)
    {Y : Ω → ℝ} (hY : Measurable[ℱ s] Y) {f : ℝ → ℝ} (hf : Measurable f)
    (hi : Integrable (fun ω ↦ f (Y ω + W t ω)) P) :
    P[fun ω ↦ f (Y ω + W t ω) | ℱ s] =ᵐ[P]
      fun ω ↦ ∫ z, f (Y ω + W s ω + Real.sqrt (t - s) * z) ∂gaussianReal 0 1 := by
  have hYW : Measurable[ℱ s] fun ω ↦ Y ω + W s ω := hY.add (hW.stronglyAdapted s).measurable
  have hlaw := hW.toIsPreBrownianReal.hasLaw_sub t s
  have he : (fun ω ↦ f (Y ω + W t ω)) = fun ω ↦ f ((Y ω + W s ω) + (W t - W s) ω) := by
    funext ω
    rw [Pi.sub_apply]
    congr 1
    ring
  have hg : StronglyMeasurable fun p : ℝ × ℝ ↦ f (p.1 + p.2) :=
    (hf.comp (measurable_fst.add measurable_snd)).stronglyMeasurable
  have h := condExp_comp_prodMk_of_indep (P := P) (ℱ.le s) hYW hlaw.aemeasurable
    (hW.indep s t hst) hg (he ▸ hi)
  rw [he]
  refine h.trans (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hv : (gaussianReal 0 1).map (Real.sqrt (t - s) * ·) = gaussianReal 0 (nndist t.1 s.1) := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    refine NNReal.eq ?_
    have h' : (s : ℝ) ≤ t := hst
    change Real.sqrt (t - s) ^ 2 = dist (t : ℝ) s
    rw [Real.sq_sqrt (sub_nonneg.2 h'), Real.dist_eq, abs_of_nonneg (sub_nonneg.2 h')]
  change ∫ y, f (Y ω + W s ω + y) ∂P.map (W t - W s) = _
  have hfm : Measurable fun y ↦ f (Y ω + W s ω + y) := hf.comp (by fun_prop)
  rw [hlaw.map_eq, ← hv, integral_map (by fun_prop) hfm.aestronglyMeasurable]

end MathFinLib
