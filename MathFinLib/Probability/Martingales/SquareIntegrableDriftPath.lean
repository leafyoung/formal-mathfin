/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye, Raphael Coelho
-/
module

public import MathFinLib.Probability.Analysis.FiniteMeasureCauchySchwarz
public import MathFinLib.Probability.Brownian.Ito.Filtered.PredictableKernel
public import MathFinLib.Probability.Martingales.DriftPath

/-!
# The time integral of a square-integrable rate

Let `α` be a measurable rate. If the `L²` norms `‖α_s‖` of its values are integrable over
`(0, t]`, its integral `∫₀ᵗ α ds` is square integrable and its mean against a square-integrable
variable is the time integral of the means. A rate that is square integrable over `(0, T] × Ω` is
such a rate, by the Cauchy–Schwarz inequality in time; the converse fails, for instance for the
drift of a Brownian bridge.

Let `f` be a predictable rate that is square integrable over `(0, T] × Ω`. Against the terminal
value of a martingale `Z` the integral sees only the running value,

`E[Z_T ∫₀ᵀ f dt] = E ∫₀ᵀ Z_t f_t dt`,

because `f_t` is known at the time `t`. With `Z` a density process this turns a price at the horizon
into a price of the flow.

## Main results

* `memLp_two_driftPath_of_lintegral_ne_top`: the integral of a rate whose `L²` norms are integrable
  in time is square integrable.
* `integral_mul_driftPath_of_lintegral_ne_top`: Fubini's theorem for its mean against a
  square-integrable variable.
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

/-! ### Rates whose `L²` norms are integrable in time -/

section LIntegral

variable [SFinite μ] {α : ℝ≥0 → Ω → ℝ} {t : ℝ≥0}

/-- The Cauchy–Schwarz inequality at each time, integrated over the times. -/
private lemma lintegral_lintegral_mul_le (hα : Measurable (Function.uncurry α))
    {V : Ω → ℝ} (hV : AEStronglyMeasurable V μ) :
    ∫⁻ s in Ioc 0 t, ∫⁻ ω, ‖V ω‖ₑ * ‖α s ω‖ₑ ∂μ ∂timeMeasure
      ≤ (∫⁻ ω, ‖V ω‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ)
        * ∫⁻ s in Ioc 0 t, (∫⁻ ω, ‖α s ω‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ) ∂timeMeasure := by
  rw [← lintegral_const_mul _ ((Measurable.lintegral_prod_right'
    (f := fun p : ℝ≥0 × Ω ↦ ‖α p.1 p.2‖ₑ ^ 2) (hα.eNorm.pow_const 2)).pow_const _)]
  refine lintegral_mono fun s ↦ ?_
  simpa only [ENNReal.rpow_one, mul_one, ENNReal.rpow_two, one_div] using
    lintegral_mul_rpow_le hV.eNorm
      (show Measurable (α s) from hα.comp measurable_prodMk_left).eNorm.aemeasurable zero_le_one

/-- The integral over `(0, t]` of a measurable process is square integrable if the `L²` norms of
its values are integrable over `(0, t]`. -/
theorem memLp_two_driftPath_of_lintegral_ne_top (hα : Measurable (Function.uncurry α))
    (h : ∫⁻ s in Ioc 0 t, (∫⁻ ω, ‖α s ω‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ) ∂timeMeasure ≠ ∞) :
    MemLp (driftPath α t) 2 μ := by
  have hαs (s : ℝ≥0) : Measurable (α s) := hα.comp measurable_prodMk_left
  set e : Ω → ℝ≥0∞ := fun ω ↦ ∫⁻ s in Ioc 0 t, ‖α s ω‖ₑ ∂timeMeasure
  have hem : Measurable e := Measurable.lintegral_prod_left' hα.eNorm
  have hm : StronglyMeasurable (driftPath α t) :=
    StronglyMeasurable.integral_prod_left' (f := fun p : ℝ≥0 × Ω ↦ α p.1 p.2) hα.stronglyMeasurable
  have h1 (s : ℝ≥0) : ∫⁻ ω, ‖α s ω‖ₑ * e ω ∂μ
      ≤ (∫⁻ ω, ‖α s ω‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ)
        * ∫⁻ r in Ioc 0 t, (∫⁻ ω, ‖α r ω‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ) ∂timeMeasure := by
    have h2 (ω : Ω) : ‖α s ω‖ₑ * e ω = ∫⁻ r in Ioc 0 t, ‖α s ω‖ₑ * ‖α r ω‖ₑ ∂timeMeasure :=
      (lintegral_const_mul' _ _ eNorm_ne_top).symm
    simp_rw [h2]
    rw [lintegral_lintegral_swap (by fun_prop)]
    exact lintegral_lintegral_mul_le hα (hαs s).aestronglyMeasurable
  refine (memLp_two_iff_lintegral hm.aestronglyMeasurable).2 (ne_top_of_le_ne_top
    (ENNReal.mul_ne_top h h) ?_)
  calc ∫⁻ ω, ‖driftPath α t ω‖ₑ ^ 2 ∂μ
      ≤ ∫⁻ ω, ∫⁻ s in Ioc 0 t, ‖α s ω‖ₑ * e ω ∂timeMeasure ∂μ := by
        refine lintegral_mono fun ω ↦ ?_
        rw [lintegral_mul_const _ (by fun_prop), sq]
        exact mul_le_mul' (eNorm_integral_le_lintegral_eNorm _)
          (eNorm_integral_le_lintegral_eNorm _)
    _ = ∫⁻ s in Ioc 0 t, ∫⁻ ω, ‖α s ω‖ₑ * e ω ∂μ ∂timeMeasure :=
        lintegral_lintegral_swap (by fun_prop)
    _ ≤ _ := (lintegral_mono fun s ↦ h1 s).trans_eq (lintegral_mul_const' _ _ h)

/-- Under the same bound, the product of a square-integrable variable and the process is integrable
on `(0, t] × Ω`. -/
theorem integrable_mul_prod_of_lintegral_ne_top (hα : Measurable (Function.uncurry α))
    (h : ∫⁻ s in Ioc 0 t, (∫⁻ ω, ‖α s ω‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ) ∂timeMeasure ≠ ∞)
    {V : Ω → ℝ} (hV : MemLp V 2 μ) :
    Integrable (fun p : ℝ≥0 × Ω ↦ V p.2 * α p.1 p.2) ((timeMeasure.restrict (Ioc 0 t)).prod μ) := by
  have hm : AEStronglyMeasurable (fun p : ℝ≥0 × Ω ↦ V p.2 * α p.1 p.2)
      ((timeMeasure.restrict (Ioc 0 t)).prod μ) :=
    hV.aestronglyMeasurable.comp_snd.mul hα.aestronglyMeasurable
  refine ⟨hm, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod _ hm.eNorm]
  simp only [eNorm_mul]
  exact (lintegral_lintegral_mul_le hα hV.aestronglyMeasurable).trans_lt
    (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num)
      ((memLp_two_iff_lintegral hV.aestronglyMeasurable).1 hV)) (lt_top_iff_ne_top.2 h))

/-- **Fubini's theorem for the integral of such a process**: against a square-integrable variable
`V`, `E[V ∫₀ᵗ α ds] = ∫₀ᵗ E[V α_s] ds`. -/
theorem integral_mul_driftPath_of_lintegral_ne_top (hα : Measurable (Function.uncurry α))
    (h : ∫⁻ s in Ioc 0 t, (∫⁻ ω, ‖α s ω‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ) ∂timeMeasure ≠ ∞)
    {V : Ω → ℝ} (hV : MemLp V 2 μ) :
    ∫ ω, V ω * driftPath α t ω ∂μ = ∫ s in Ioc 0 t, ∫ ω, V ω * α s ω ∂μ ∂timeMeasure := by
  rw [integral_integral_swap (integrable_mul_prod_of_lintegral_ne_top hα h hV)]
  exact integral_congr_ae (ae_of_all _ fun ω ↦ (integral_const_mul _ _).symm)

/-- Under the same bound, almost every path of the process is integrable on `(0, t]`. -/
theorem ae_integrableOn_of_lintegral_ne_top [IsFiniteMeasure μ]
    (hα : Measurable (Function.uncurry α))
    (h : ∫⁻ s in Ioc 0 t, (∫⁻ ω, ‖α s ω‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ) ∂timeMeasure ≠ ∞) :
    ∀ᵐ ω ∂μ, IntegrableOn (fun s ↦ α s ω) (Ioc 0 t) timeMeasure := by
  simpa only [one_mul, IntegrableOn] using
    (integrable_mul_prod_of_lintegral_ne_top hα h (memLp_const (1 : ℝ))).prod_left_ae

end LIntegral

/-! ### Square-integrable predictable rates -/

/-- A process that is square integrable over `(0, T] × Ω` has `L²` norms that are integrable over
`(0, T]`, by the Cauchy–Schwarz inequality in time. -/
private lemma lintegral_rpow_ne_top_of_memLp_two [SFinite μ] {f : ℝ≥0 → Ω → ℝ}
    (hf : Measurable (Function.uncurry f))
    (hf2 : MemLp (Function.uncurry f) 2 ((timeMeasureT T).prod μ)) :
    ∫⁻ s in Ioc 0 T, (∫⁻ ω, ‖f s ω‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ) ∂timeMeasure ≠ ∞ := by
  have : IsFiniteMeasure (timeMeasure.restrict (Ioc 0 T)) :=
    inferInstanceAs (IsFiniteMeasure (timeMeasureT T))
  have h2 := (memLp_two_iff_lintegral hf2.aestronglyMeasurable).1 hf2
  rw [lintegral_prod _ (hf.eNorm.pow_const 2).aemeasurable] at h2
  have h := sq_lintegral_le_measure_univ_mul (timeMeasure.restrict (Ioc 0 T))
    fun s ↦ (∫⁻ ω, ‖f s ω‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ)
  have hsq (x : ℝ≥0∞) : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    norm_num
  simp only [hsq] at h
  intro htop
  rw [htop, ENNReal.top_pow two_ne_zero, top_le_iff] at h
  exact ENNReal.mul_ne_top (measure_ne_top _ _) h2 h

/-- The integral over `(0, T]` of a predictable process that is square integrable over
`(0, T] × Ω` is square integrable. -/
theorem memLp_two_driftPath [SFinite μ] {f : ℝ≥0 → Ω → ℝ} (hf : IsStronglyPredictable ℱ f)
    (hf2 : MemLp (Function.uncurry f) 2 ((timeMeasureT T).prod μ)) :
    MemLp (driftPath f T) 2 μ :=
  have hm : Measurable (Function.uncurry f) := (hf.mono ℱ.predictable_le_prod).measurable
  memLp_two_driftPath_of_lintegral_ne_top hm (lintegral_rpow_ne_top_of_memLp_two hm hf2)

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
  have hm : Measurable (Function.uncurry f) := (hf.mono ℱ.predictable_le_prod).measurable
  rw [integral_mul_driftPath_of_lintegral_ne_top hm (lintegral_rpow_ne_top_of_memLp_two hm hf2) hZ2,
    integral_prod _ hZf]
  refine integral_congr_ae ?_
  filter_upwards [hi.prod_right_ae, ae_restrict_mem measurableSet_Ioc] with s h2 hs
  have hfs : StronglyMeasurable[ℱ s] (f s) := hf.isStronglyProgressive.stronglyAdapted s
  rw [← integral_condExp (ℱ.le s)]
  refine integral_congr_ae ?_
  filter_upwards [condExp_mul_of_stronglyMeasurable_right hfs h2 (hZ.integrable T),
    hZ.condExp_ae_eq hs.2] with ω h3 h4
  exact h3.trans (by rw [Pi.mul_apply, h4])

end MathFinLib
