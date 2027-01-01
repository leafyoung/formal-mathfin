/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# The log-utility bound for a funded clock rate

On an optional clock of unit expected mass, a local martingale deflator `Z` bounds the log
utility of any financed optional rate by `log x - E_clock[log Z]`. The bound works with a
strict local martingale deflator: no risk-neutral probability is needed. It is an upper bound,
not a claim that the rate proportional to `1 / Z` can be financed.

## What the library supplies

* `IsCadlagIncreasing.FinancesRate.erealUtility_le_conjugate_add`: the random Fenchel bound
  using an actual financed rate and a local deflator.
* `IsCadlagIncreasing.ae_optionalClockMeasure_of_forall`: positivity on the optional clock.
* `inverseMarginal_log`: the pointwise log conjugate at a positive dual rate.

## Source

A log-utility application of the stochastic-clock budget and Fenchel inequality in
Mostovyi's consumption problem.
-/

@[expose] public section

open MeasureTheory Filter Function
open scoped NNReal

namespace MathFinLib.Examples.ClockLogDeflator

/-- Any financed optional rate has clock log utility at most initial log capital less the
clock mean of the log deflator. Only expected clock mass, not its pathwise terminal mass,
has to equal one. -/
theorem fundedLogUtility_le {Ω ι : Type*} [Fintype ι] {m : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 m} {P : Measure Ω} [IsProbabilityMeasure P] [𝓕.IsComplete P]
    {κ Z : ℝ≥0 → Ω → ℝ} {S : ι → ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {x : ℝ}
    {c : ℝ≥0 × Ω → ℝ} (hκ : IsCadlagIncreasing 𝓕 κ) (hZ : IsClockDeflator 𝓕 P S T Z)
    (hF : hκ.FinancesRate P S T x c) (hc : IsOptionalProcess 𝓕 (curry c))
    (hc₀ : ∀ w, 0 ≤ c w) (hx : 0 < x)
    (hmass : hκ.optionalClockMeasure T P Set.univ = 1)
    (hlog : letI : MeasurableSpace (ℝ≥0 × Ω) := optionalSigmaAlgebra 𝓕
      Integrable (fun w ↦ Real.log (Z w.1 w.2)) (hκ.optionalClockMeasure T P)) :
    letI : MeasurableSpace (ℝ≥0 × Ω) := optionalSigmaAlgebra 𝓕
    let μ := hκ.optionalClockMeasure T P
    erealIntegral μ (fun w ↦ extendedUtility Real.log (c w)) ≤
      ((Real.log x - ∫ w, Real.log (Z w.1 w.2) ∂μ : ℝ) : EReal) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := optionalSigmaAlgebra 𝓕
  let μ := hκ.optionalClockMeasure T P
  let : IsProbabilityMeasure μ := ⟨hmass⟩
  have hU : IsRandomInadaUtility (fun _ : ℝ≥0 × Ω ↦ Real.log) :=
    ⟨fun _ ↦ isInadaUtility_log, fun _ _ ↦ measurable_const⟩
  have hm : Measurable (uncurry Z) :=
    isOptionalProcess_of_isCadlag (fun t ↦ (hZ.adapted t).measurable) hZ.cadlag
  have hZp : ∀ᵐ w ∂μ, 0 < Z w.1 w.2 :=
    hκ.ae_optionalClockMeasure_of_forall (measurableSet_lt measurable_const hm) hZ.pos
  have hv : ∀ᵐ w ∂μ, utilityConjugate Real.log (x⁻¹ * Z w.1 w.2) =
      ((Real.log x - 1 - Real.log (Z w.1 w.2) : ℝ) : EReal) := by
    filter_upwards [hZp] with w hw
    have hp := mul_pos (inv_pos.mpr hx) hw
    rw [isInadaUtility_log.utilityConjugate_eq hp, inverseMarginal_log hp,
      inv_mul_cancel₀ hp.ne', Real.log_inv, Real.log_mul (inv_ne_zero hx.ne') hw.ne', Real.log_inv]
    congr 1
    ring
  have hi : Integrable (fun w ↦ Real.log x - 1 - Real.log (Z w.1 w.2)) μ :=
    (integrable_const (μ := μ) (Real.log x - 1)).sub hlog
  have hmean : (∫ w, Real.log x - 1 - Real.log (Z w.1 w.2) ∂μ) =
      Real.log x - 1 - ∫ w, Real.log (Z w.1 w.2) ∂μ := by
    calc
      _ = (∫ _ : ℝ≥0 × Ω, Real.log x - 1 ∂μ) - ∫ w, Real.log (Z w.1 w.2) ∂μ :=
        integral_sub (integrable_const _) hlog
      _ = _ := by rw [integral_const, probReal_univ, one_smul]
  calc
    _ ≤ erealIntegral μ (fun w ↦ utilityConjugate Real.log (x⁻¹ * Z w.1 w.2)) +
        ((x * x⁻¹ : ℝ) : EReal) :=
      hF.erealUtility_le_conjugate_add hκ hc hc₀ hZ hx.le (inv_nonneg.mpr hx.le) hU
    _ = _ := by
      rw [erealIntegral_congr hv, erealIntegral_coe hi, hmean,
        mul_inv_cancel₀ hx.ne', ← EReal.coe_add]
      congr 1
      ring

end MathFinLib.Examples.ClockLogDeflator
