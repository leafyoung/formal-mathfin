/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Probability.Analysis.FiniteMeasureCauchySchwarz
public import MathFinLib.Probability.Brownian.Ito.Filtered.PredictableKernel
public import MathFinLib.Probability.Martingales.DriftPath

/-!
# The time integral of a square-integrable rate

Let `f` be a predictable rate that is square integrable over `(0, T] × Ω`. Its integral
`∫₀ᵀ f dt` is square integrable, by the Cauchy–Schwarz inequality in time. Against the terminal
value of a martingale `Z` the integral sees only the running value,

`E[Z_T ∫₀ᵀ f dt] = E ∫₀ᵀ Z_t f_t dt`,

because `f_t` is known at the time `t`. With `Z` a density process this turns a price at the horizon
into a price of the flow.

## Main results

* `memLp_two_driftPath`: the integral of a square-integrable rate is square integrable.
* `Martingale.integral_mul_driftPath`: the identity above.

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  ch. 3

## Tags

drift, time integral, martingale, density process, Cauchy–Schwarz inequality, Fubini theorem,
MSC 60G44, MSC 60H05
-/

@[expose] public section

namespace MathFinLib

open AdaptedDrift FilteredIto MeasureTheory ProbabilityTheory Set
open ItoIntegralL2 (timeMeasure)
open scoped NNReal ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0}

/-- The integral over `(0, T]` of a predictable process that is square integrable over
`(0, T] × Ω` is square integrable. -/
theorem memLp_two_driftPath [SFinite μ] {f : ℝ≥0 → Ω → ℝ} (hf : IsStronglyPredictable ℱ f)
    (hf2 : MemLp (Function.uncurry f) 2 ((timeMeasureT T).prod μ)) :
    MemLp (driftPath f T) 2 μ := by
  have : IsFiniteMeasure (timeMeasure.restrict (Ioc 0 T)) :=
    inferInstanceAs (IsFiniteMeasure (timeMeasureT T))
  have hm : StronglyMeasurable (Function.uncurry f) := hf.mono ℱ.predictable_le_prod
  have hP : AEStronglyMeasurable (driftPath f T) μ :=
    (hm.comp_measurable measurable_swap).integral_prod_right'.aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq hP).2 (Integrable.mono'
    (hf2.integrable_sq.integral_prod_right.const_mul (timeMeasureT T univ).toReal) (hP.pow 2) ?_)
  filter_upwards [hf2.integrable_sq.prod_left_ae] with ω h
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact sq_integral_le_measureReal_mul ((memLp_two_iff_integrable_sq
    (hm.comp_measurable measurable_prodMk_right).aestronglyMeasurable).2 h)

/-- **The terminal value of a martingale weights a flow by its running value.** For a martingale `Z`
with `Z_T` square integrable and a predictable process `f` that is square integrable over
`(0, T] × Ω`, with `Z f` integrable there, `E[Z_T ∫₀ᵀ f dt] = E ∫₀ᵀ Z f dt`. -/
theorem _root_.MeasureTheory.Martingale.integral_mul_driftPath [IsProbabilityMeasure μ]
    {Z f : ℝ≥0 → Ω → ℝ} (hZ : Martingale Z ℱ μ) (hZ2 : MemLp (Z T) 2 μ)
    (hf : IsStronglyPredictable ℱ f)
    (hf2 : MemLp (Function.uncurry f) 2 ((timeMeasureT T).prod μ))
    (hZf : Integrable (fun p : ℝ≥0 × Ω ↦ Z p.1 p.2 * f p.1 p.2) ((timeMeasureT T).prod μ)) :
    ∫ ω, Z T ω * driftPath f T ω ∂μ
      = ∫ p, Z p.1 p.2 * f p.1 p.2 ∂((timeMeasureT T).prod μ) := by
  have hi : Integrable (fun p : ℝ≥0 × Ω ↦ Z T p.2 * f p.1 p.2) ((timeMeasureT T).prod μ) :=
    (hZ2.comp_snd (timeMeasureT T)).integrable_mul hf2
  have h1 : ∫ ω, Z T ω * driftPath f T ω ∂μ
      = ∫ p, Z T p.2 * f p.1 p.2 ∂((timeMeasureT T).prod μ) := by
    rw [integral_prod_symm _ hi]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ (integral_const_mul _ _).symm)
  rw [h1, integral_prod _ hi, integral_prod _ hZf]
  refine integral_congr_ae ?_
  filter_upwards [hi.prod_right_ae, ae_restrict_mem measurableSet_Ioc] with s h2 hs
  have hfs : StronglyMeasurable[ℱ s] (f s) := hf.isStronglyProgressive.stronglyAdapted s
  rw [← integral_condExp (ℱ.le s)]
  refine integral_congr_ae ?_
  filter_upwards [condExp_mul_of_stronglyMeasurable_right hfs h2 (hZ.integrable T),
    hZ.condExp_ae_eq hs.2] with ω h3 h4
  exact h3.trans (by rw [Pi.mul_apply, h4])

end MathFinLib
