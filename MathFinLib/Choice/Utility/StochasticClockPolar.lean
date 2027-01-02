/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Choice.Utility.StochasticClock
public import MathFinLib.Choice.Utility.MarketUtilityDuality

/-!
# The optional polar of a stochastic-clock budget

The separating laws on paths induce finite measures on optional events through the stochastic
clock. When the clock mass is bounded and a separating law exists, financing from one unit of
capital is the polar budget of their optional densities.
For clock mass bounded by one, this polar and its bipolar form a utility dual pair. The densities
here come from separating laws, not from closing the family of local martingale deflators under
NUPBR alone.

## Main definitions

* `IsCadlagIncreasing.clockPricingMeasures`: optional clock measures of separating laws.

## Main results

* `IsCadlagIncreasing.optionalClockMeasure_absolutelyContinuous`: an absolutely continuous change
  of path law induces an absolutely continuous change of the optional clock measure.
* `IsCadlagIncreasing.financesRate_one_iff_mem_polar`: the optional `L⁰` financing criterion.
* `IsCadlagIncreasing.isUtilityDualPair_clockPricingMeasures`: the resulting abstract dual pair.

## References

* [O. Mostovyi, *Necessary and sufficient conditions in the problem of optimal investment with
  intermediate consumption*][Mostovyi2015IntermediateConsumption], Proposition 4.4.

## Tags

stochastic clock, consumption budget, optional sigma-algebra, bipolar theorem, MSC 91G10, MSC 91G20
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped NNReal ENNReal

namespace MathFinLib.IsCadlagIncreasing

variable {Ω ι : Type*} [Fintype ι] {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}
  {P Q : Measure Ω} {S : ι → ℝ≥0 → Ω → ℝ} {κ : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
  (hκ : IsCadlagIncreasing 𝓕 κ)

/-- The total optional measure is the expected mass of the clock. -/
theorem optionalClockMeasure_univ [SFinite P] :
    hκ.optionalClockMeasure T P univ = ∫⁻ ω, ENNReal.ofReal (κ T ω) ∂P := by
  have h := hκ.lintegral_optionalClockMeasure (P := P) (T := T)
    (measurable_const (a := (1 : ℝ≥0∞)))
  simpa only [lintegral_one, hκ.pathMeasure_univ] using h

/-- Absolute continuity on the path space is preserved by taking the clock measure on optional
sets. In particular equivalent path laws give the same optional null sets. -/
theorem optionalClockMeasure_absolutelyContinuous [SFinite P] [SFinite Q] (hQP : Q ≪ P) :
    hκ.optionalClockMeasure T Q ≪ hκ.optionalClockMeasure T P := by
  let : MeasurableSpace (ℝ≥0 × Ω) := optionalSigmaAlgebra 𝓕
  refine Measure.AbsolutelyContinuous.mk fun E hE hP ↦ ?_
  let g : ℝ≥0 × Ω → ℝ≥0∞ := E.indicator fun _ ↦ 1
  have hg : Measurable g := measurable_const.indicator hE
  have hm : Measurable fun ω ↦ ∫⁻ t, g (t, ω) ∂hκ.pathMeasure T ω :=
    hκ.measurable_lintegral_pathMeasure T (hg.mono (optionalSigmaAlgebra_le_product 𝓕) le_rfl)
  have he (R : Measure Ω) [SFinite R] : hκ.optionalClockMeasure T R E =
      ∫⁻ ω, ∫⁻ t, g (t, ω) ∂hκ.pathMeasure T ω ∂R := by
    simpa only [g, lintegral_indicator_const hE, one_mul] using
      hκ.lintegral_optionalClockMeasure (P := R) (T := T) hg
  rw [he P] at hP
  rw [he Q]
  exact (lintegral_eq_zero_iff hm).2 (hQP.ae_le ((lintegral_eq_zero_iff hm).1 hP))

/-- The optional clock measures obtained from the separating laws on the underlying paths. -/
noncomputable def clockPricingMeasures (P : Measure Ω) (S : ι → ℝ≥0 → Ω → ℝ) (T : ℝ≥0) :
    Set (@Measure (ℝ≥0 × Ω) (optionalSigmaAlgebra 𝓕)) :=
  (fun Q ↦ hκ.optionalClockMeasure T Q) '' Payoff.separatingLaws P (admissibleGains 𝓕 P S T)

variable [IsProbabilityMeasure P] [𝓕.IsComplete P]

/-- For an integrably bounded clock, an optional nonnegative rate is funded from one unit of
capital exactly when it is in the polar of the clock pricing densities. -/
theorem financesRate_one_iff_mem_polar {c : ℝ≥0 × Ω → ℝ} {a : ℝ}
    (hc : IsOptionalProcess 𝓕 (curry c)) (hc₀ : ∀ z, 0 ≤ c z) (hb : ∀ᵐ ω ∂P, κ T ω ≤ a)
    (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (hne : (Payoff.separatingLaws P (admissibleGains 𝓕 P S T)).Nonempty) :
    hκ.FinancesRate P S T 1 c ↔
      c ∈ @polarL0 _ (optionalSigmaAlgebra 𝓕) (hκ.optionalClockMeasure T P)
        (@lawDensities _ (optionalSigmaAlgebra 𝓕) (hκ.optionalClockMeasure T P)
          (hκ.clockPricingMeasures P S T)) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := optionalSigmaAlgebra 𝓕
  let μ := hκ.optionalClockMeasure T P
  let 𝒬 := hκ.clockPricingMeasures P S T
  change _ ↔ c ∈ polarL0 μ (lawDensities μ 𝒬)
  have : IsFiniteMeasure μ := hκ.isFiniteMeasure_optionalClockMeasure (hκ.integrable_of_le hb)
  have h𝒬 : ∀ ν ∈ 𝒬, IsFiniteMeasure ν ∧ ν ≪ μ := by
    rintro ν ⟨Q, hQ, rfl⟩
    have := hQ.1.isProb
    exact ⟨hκ.isFiniteMeasure_optionalClockMeasure (hκ.integrable_of_le (hQ.1.ac.ae_le hb)),
      hκ.optionalClockMeasure_absolutelyContinuous hQ.1.ac⟩
  have hcm : Measurable c := hc
  have hn : c ∈ nonnegL0 μ := ⟨hcm.aemeasurable, .of_forall hc₀⟩
  rw [hκ.financesRate_iff_separatingLaws hc zero_le_one hS hne,
    mem_polarL0_lawDensities_iff h𝒬, and_iff_right hn, ENNReal.ofReal_one]
  constructor
  · rintro h _ ⟨Q, hQ, rfl⟩
    exact h Q hQ
  · intro h Q hQ
    exact h (hκ.optionalClockMeasure T Q) ⟨Q, hQ, rfl⟩

omit [𝓕.IsComplete P] in
/-- The normalized optional financing set and its pricing-density bipolar satisfy the abstract
utility dual-pair hypotheses when the clock has mass at most one. -/
theorem isUtilityDualPair_clockPricingMeasures (hb : ∀ᵐ ω ∂P, κ T ω ≤ 1)
    (hne : (Payoff.separatingLaws P (admissibleGains 𝓕 P S T)).Nonempty) :
    letI : MeasurableSpace (ℝ≥0 × Ω) := optionalSigmaAlgebra 𝓕
    let μ := hκ.optionalClockMeasure T P
    let D := lawDensities μ (hκ.clockPricingMeasures P S T)
    IsUtilityDualPair μ (polarL0 μ D) (polarL0 μ (polarL0 μ D)) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := optionalSigmaAlgebra 𝓕
  let μ := hκ.optionalClockMeasure T P
  let 𝒬 := hκ.clockPricingMeasures P S T
  have : IsFiniteMeasure μ := hκ.isFiniteMeasure_optionalClockMeasure (hκ.integrable_of_le hb)
  have h𝒬 : ∀ ν ∈ 𝒬, IsFiniteMeasure ν ∧ ν ≪ μ := by
    rintro ν ⟨Q, hQ, rfl⟩
    have := hQ.1.isProb
    exact ⟨hκ.isFiniteMeasure_optionalClockMeasure (hκ.integrable_of_le (hQ.1.ac.ae_le hb)),
      hκ.optionalClockMeasure_absolutelyContinuous hQ.1.ac⟩
  refine ⟨(polarL0_polarL0_polarL0 lawDensities_subset).symm, rfl, ?_, ?_⟩
  · refine (mem_polarL0_lawDensities_iff h𝒬).mpr
      ⟨⟨aemeasurable_const, .of_forall fun _ ↦ zero_le_one⟩, ?_⟩
    rintro _ ⟨Q, hQ, rfl⟩
    have := hQ.1.isProb
    simp only [ENNReal.ofReal_one, lintegral_one]
    rw [hκ.optionalClockMeasure_univ]
    have hbQ : ∀ᵐ ω ∂Q, κ T ω ≤ 1 := hQ.1.ac.ae_le hb
    calc
      ∫⁻ ω, ENNReal.ofReal (κ T ω) ∂Q ≤ ∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂Q :=
        lintegral_mono_ae (hbQ.mono fun _ h ↦ by
          simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal h)
      _ = 1 := by simp
  · obtain ⟨Q, hQ⟩ := hne
    have := hQ.1.isProb
    let ν := hκ.optionalClockMeasure T Q
    have hν : ν ∈ 𝒬 := ⟨Q, hQ, rfl⟩
    have : IsFiniteMeasure ν := (h𝒬 ν hν).1
    obtain ⟨Z, hZ, hD⟩ := exists_mem_lawDensities hν (h𝒬 ν hν).2
    have hpos : ∀ᵐ z ∂ν, ENNReal.ofReal (Z z) ≠ 0 := hD ▸
      (ae_withDensity_iff' hZ.1.1.ennreal_ofReal).mpr (.of_forall fun _ h ↦ h)
    refine ⟨Z, subset_polarL0_polarL0 lawDensities_subset hZ, ?_⟩
    filter_upwards [(hκ.optionalClockMeasure_absolutelyContinuous hQ.1.ac').ae_le hpos] with z hz
    exact ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr hz)

end MathFinLib.IsCadlagIncreasing
