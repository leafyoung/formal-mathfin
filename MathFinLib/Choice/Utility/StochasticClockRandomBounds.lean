/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Choice.Utility.RandomUtilityBounds
public import MathFinLib.Choice.Utility.StochasticClock

/-!
# The random-utility bound for financed stochastic-clock consumption

A local martingale deflator supplies an integrable cost bound on the optional clock measure.
Combining it with the random Fenchel inequality bounds the utility of any financed optional
rate. No equivalent martingale law or clock normalization is required. This is the weak
inequality for actual consumption strategies, not sufficiency of the deflator budget.

## Main definitions

* `clockDeflatorRates`: the local martingale deflators viewed as optional rates.

## Main results

* `IsCadlagIncreasing.ae_optionalClockMeasure_of_forall`: a pathwise almost sure property
  at every date also holds on the optional clock measure.
* `IsCadlagIncreasing.FinancesRate.erealUtility_le_conjugate_add`: weak utility duality for
  an actually financed optional rate and a local martingale deflator.
* `IsCadlagIncreasing.FinancesRate.mem_polar_clockDeflatorRates`: funded unit-capital rates
  lie in the polar of the local deflators.
* `IsCadlagIncreasing.isUtilityDualPair_clockDeflatorRates`: this polar and its bipolar are a
  utility dual pair if the unit rate is financeable and a local deflator exists.

## References

* [O. Mostovyi, *Necessary and sufficient conditions in the problem of optimal investment with
  intermediate consumption*][Mostovyi2015IntermediateConsumption], Theorem 3.2.

## Tags

stochastic clock, optional random utility, local martingale deflator, consumption, MSC 91G10
-/

@[expose] public section

open MeasureTheory Filter Set Function
open scoped NNReal ENNReal

namespace MathFinLib

/-- Local martingale deflators viewed as rates on the optional time–state space. -/
def clockDeflatorRates {Ω ι : Type*} [Fintype ι] {m : MeasurableSpace Ω}
    (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (S : ι → ℝ≥0 → Ω → ℝ) (T : ℝ≥0) :
    Set (ℝ≥0 × Ω → ℝ) :=
  uncurry '' {Z | IsClockDeflator 𝓕 P S T Z}

namespace IsCadlagIncreasing

variable {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m} {P : Measure Ω}
  {κ : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} (hκ : IsCadlagIncreasing 𝓕 κ)

/-- An optional event containing all dates on almost every path has full optional clock measure. -/
theorem ae_optionalClockMeasure_of_forall [SFinite P] {E : Set (ℝ≥0 × Ω)}
    (hE : MeasurableSet[optionalSigmaAlgebra 𝓕] E) (h : ∀ᵐ ω ∂P, ∀ t, (t, ω) ∈ E) :
    letI : MeasurableSpace (ℝ≥0 × Ω) := optionalSigmaAlgebra 𝓕
    ∀ᵐ z ∂hκ.optionalClockMeasure T P, z ∈ E := by
  let : MeasurableSpace (ℝ≥0 × Ω) := optionalSigmaAlgebra 𝓕
  let g : ℝ≥0 × Ω → ℝ≥0∞ := Eᶜ.indicator (fun _ ↦ 1)
  have hg : Measurable g := measurable_const.indicator hE.compl
  apply ae_iff.mpr
  change hκ.optionalClockMeasure T P Eᶜ = 0
  calc
    _ = ∫⁻ z, g z ∂hκ.optionalClockMeasure T P := by
      simp only [g, lintegral_indicator_const hE.compl, one_mul]
    _ = ∫⁻ ω, ∫⁻ t, g (t, ω) ∂hκ.pathMeasure T ω ∂P := hκ.lintegral_optionalClockMeasure hg
    _ = 0 := by
      rw [← lintegral_zero]
      refine lintegral_congr_ae ?_
      filter_upwards [h] with ω hω
      simp [g, hω]

variable {ι : Type*} [Fintype ι] [IsProbabilityMeasure P] [𝓕.IsComplete P]
  {S : ι → ℝ≥0 → Ω → ℝ} {Z : ℝ≥0 → Ω → ℝ} {c : ℝ≥0 × Ω → ℝ} {x y : ℝ}
  {U : (ℝ≥0 × Ω) → ℝ → ℝ}

/-- A financed nonnegative optional rate and a local martingale deflator satisfy the integrated
random Fenchel bound on the clock. The possible lack of a separating probability law plays
no role in this necessary inequality. -/
theorem FinancesRate.erealUtility_le_conjugate_add
    (hF : hκ.FinancesRate P S T x c) (hc : IsOptionalProcess 𝓕 (curry c))
    (hc₀ : ∀ z, 0 ≤ c z) (hZ : IsClockDeflator 𝓕 P S T Z) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hU : @IsRandomInadaUtility _ (optionalSigmaAlgebra 𝓕) U) :
    letI : MeasurableSpace (ℝ≥0 × Ω) := optionalSigmaAlgebra 𝓕
    let μ := hκ.optionalClockMeasure T P
    erealIntegral μ (fun z ↦ extendedUtility (U z) (c z)) ≤
      erealIntegral μ (fun z ↦ utilityConjugate (U z) (y * Z z.1 z.2)) +
        ((x * y : ℝ) : EReal) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := optionalSigmaAlgebra 𝓕
  let μ := hκ.optionalClockMeasure T P
  let z := uncurry Z
  have hcm : Measurable c := hc
  have hzm : Measurable z :=
    isOptionalProcess_of_isCadlag (fun t ↦ (hZ.adapted t).measurable) hZ.cadlag
  have hz₀ : ∀ᵐ w ∂μ, 0 ≤ z w :=
    hκ.ae_optionalClockMeasure_of_forall (measurableSet_le measurable_const hzm)
      (hZ.pos.mono fun _ h t ↦ (h t).le)
  have hcost : ∀ᵐ w ∂μ, 0 ≤ c w * (y * z w) :=
    hz₀.mono fun w hw ↦ mul_nonneg (hc₀ w) (mul_nonneg hy hw)
  have hb : ∫⁻ w, ENNReal.ofReal (c w * (y * z w)) ∂μ ≤ ENNReal.ofReal (x * y) := by
    calc
      _ = ∫⁻ w, ENNReal.ofReal y * (ENNReal.ofReal (c w) * ENNReal.ofReal (z w)) ∂μ := by
        refine lintegral_congr fun w ↦ ?_
        rw [show c w * (y * z w) = y * (c w * z w) by ring,
          ENNReal.ofReal_mul hy, ENNReal.ofReal_mul (hc₀ w)]
      _ = ENNReal.ofReal y * ∫⁻ w, ENNReal.ofReal (c w) * ENNReal.ofReal (z w) ∂μ :=
        lintegral_const_mul _ (hcm.ennreal_ofReal.mul hzm.ennreal_ofReal)
      _ ≤ ENNReal.ofReal y * ENNReal.ofReal x := by
        gcongr
        exact hF.deflator_budget hκ hc hZ
      _ = ENNReal.ofReal (x * y) := by rw [← ENNReal.ofReal_mul hy, mul_comm]
  obtain ⟨hi, hle⟩ := (lintegral_ofReal_le_iff
    (hcm.mul (hzm.const_mul y)).aemeasurable hcost (mul_nonneg hx hy)).mp hb
  exact (hU.erealIntegral_extendedUtility_le_add hcm.aemeasurable (.of_forall hc₀) hi).trans
    (add_le_add_right (EReal.coe_le_coe_iff.2 hle) _)

/-- A rate financed from one unit of capital satisfies the optional polar budget for all
local martingale deflators. This is a necessary condition without an equivalent pricing law. -/
theorem FinancesRate.mem_polar_clockDeflatorRates
    (hF : hκ.FinancesRate P S T 1 c) (hc : IsOptionalProcess 𝓕 (curry c))
    (hc₀ : ∀ z, 0 ≤ c z) :
    letI : MeasurableSpace (ℝ≥0 × Ω) := optionalSigmaAlgebra 𝓕
    c ∈ polarL0 (hκ.optionalClockMeasure T P) (clockDeflatorRates 𝓕 P S T) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := optionalSigmaAlgebra 𝓕
  let μ := hκ.optionalClockMeasure T P
  have hcm : Measurable c := hc
  refine ⟨⟨hcm.aemeasurable, .of_forall hc₀⟩, ?_⟩
  rintro _ ⟨Z, hZ, rfl⟩
  have hZm : Measurable (uncurry Z) :=
    isOptionalProcess_of_isCadlag (fun t ↦ (hZ.adapted t).measurable) hZ.cadlag
  have hZ₀ : ∀ᵐ w ∂μ, 0 ≤ Z w.1 w.2 :=
    hκ.ae_optionalClockMeasure_of_forall (measurableSet_le measurable_const hZm)
      (hZ.pos.mono fun _ hh t ↦ (hh t).le)
  calc
    _ = ∫⁻ w, ENNReal.ofReal (c w) * ENNReal.ofReal (Z w.1 w.2) ∂μ := by
      refine lintegral_congr_ae ?_
      filter_upwards [hZ₀] with w hw
      change ENNReal.ofReal (Z w.1 w.2 * c w) =
        ENNReal.ofReal (c w) * ENNReal.ofReal (Z w.1 w.2)
      rw [ENNReal.ofReal_mul hw, mul_comm]
    _ ≤ 1 := by simpa only [ENNReal.ofReal_one] using hF.deflator_budget hκ hc hZ

/-- If the unit rate is financed from one unit of capital and some local martingale deflator
exists, the optional deflator polar and its bipolar are an abstract utility dual pair.
This does not identify the polar with the actual financing set. -/
theorem isUtilityDualPair_clockDeflatorRates
    (hF : hκ.FinancesRate P S T 1 (fun _ ↦ 1))
    (hne : (clockDeflatorRates 𝓕 P S T).Nonempty) :
    letI : MeasurableSpace (ℝ≥0 × Ω) := optionalSigmaAlgebra 𝓕
    let μ := hκ.optionalClockMeasure T P
    let C := polarL0 μ (clockDeflatorRates 𝓕 P S T)
    IsUtilityDualPair μ C (polarL0 μ C) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := optionalSigmaAlgebra 𝓕
  let μ := hκ.optionalClockMeasure T P
  let D := clockDeflatorRates 𝓕 P S T
  have hpos (v : ℝ≥0 × Ω → ℝ) (hv : v ∈ D) :
      AEMeasurable v μ ∧ ∀ᵐ w ∂μ, 0 < v w := by
    obtain ⟨Z, hZ, rfl⟩ := hv
    have hm : Measurable (uncurry Z) :=
      isOptionalProcess_of_isCadlag (fun t ↦ (hZ.adapted t).measurable) hZ.cadlag
    exact ⟨hm.aemeasurable, hκ.ae_optionalClockMeasure_of_forall
      (measurableSet_lt measurable_const hm) hZ.pos⟩
  have hD : D ⊆ nonnegL0 μ :=
    fun v hv ↦ ⟨(hpos v hv).1, (hpos v hv).2.mono fun _ hh ↦ hh.le⟩
  obtain ⟨v, hv⟩ := hne
  have hC : IsOptionalProcess 𝓕 (curry fun _ : ℝ≥0 × Ω ↦ (1 : ℝ)) := measurable_const
  exact ⟨(polarL0_polarL0_polarL0 hD).symm, rfl,
    hF.mem_polar_clockDeflatorRates hκ hC (fun _ ↦ zero_le_one),
    ⟨v, subset_polarL0_polarL0 hD hv, (hpos v hv).2⟩⟩

end IsCadlagIncreasing

end MathFinLib
