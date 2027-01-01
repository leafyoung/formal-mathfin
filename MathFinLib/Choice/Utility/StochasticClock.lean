/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.FTAP.Continuous.ClockStieltjesBudget
public import MathFinLib.Probability.Martingales.OptionalSection
public import MathFinLib.Probability.Martingales.Semimartingale.ProgressiveDensity
public import MathFinLib.Probability.Analysis.FatouLowerBound

/-!
# An optional stochastic-clock budget under separating laws

Restrict the existing product Doléans measure of a clock to optional events. For consumption
at a nonnegative optional rate, the finite-horizon budget over separating laws is equivalent to
funding at every date by one predictable strategy. The clock is adapted and càdlàg; it may have
random mass, jump at random times, or have a continuous component. A bound on the clock mass is
needed for finiteness of the optional measure, not for the financing criterion.

## Main definitions

* `IsCadlagIncreasing.optionalClockMeasure`: the clock measure on the optional σ-algebra.
* `IsCadlagIncreasing.FinancesRate`: financing an optional rate paid through the clock.

## Main results

* `IsCadlagIncreasing.lintegral_optionalClockMeasure`: the optional-measure integral is the
  expected pathwise clock integral.
* `IsCadlagIncreasing.financesRate_iff_separatingLaws`: the exact budget under separating laws.
  In particular, an optional rate with finite budget has locally finite withdrawals up to the
  given horizon, even though pathwise finiteness was not assumed.
* `IsCadlagIncreasing.FinancesRate.deflator_budget`: the necessary local martingale deflator
  budget for arbitrary optional clocks and rates.

## References

* [O. Mostovyi, *Necessary and sufficient conditions in the problem of optimal investment with
  intermediate consumption*][Mostovyi2015IntermediateConsumption], Proposition 4.4.

## Tags

optional σ-algebra, stochastic clock, consumption budget, Doléans measure, MSC 91G10, MSC 91G20
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped NNReal ENNReal

namespace MathFinLib

variable {Ω ι : Type*} [Fintype ι] {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}
  {P Q : Measure Ω} {S : ι → ℝ≥0 → Ω → ℝ} {κ : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {x : ℝ}
  {c : ℝ≥0 × Ω → ℝ}

/-- Every optional event is measurable for the time–path product σ-algebra. -/
theorem optionalSigmaAlgebra_le_product (𝓕 : Filtration ℝ≥0 m) :
    optionalSigmaAlgebra 𝓕 ≤ Prod.instMeasurableSpace :=
  iSup₂_le fun _ h ↦ (isOptionalProcess_of_isCadlag h.1 h.2).measurable_uncurry.comap_le

namespace IsCadlagIncreasing

variable (hκ : IsCadlagIncreasing 𝓕 κ)

/-- The Doléans measure of the stochastic clock, restricted to the optional σ-algebra. -/
noncomputable def optionalClockMeasure (T : ℝ≥0) (P : Measure Ω) :
    @Measure (ℝ≥0 × Ω) (optionalSigmaAlgebra 𝓕) :=
  (hκ.doleansProd T P).trim (optionalSigmaAlgebra_le_product 𝓕)

/-- Integrating an optional function against the clock measure integrates first along each path
and then under the probability measure. -/
theorem lintegral_optionalClockMeasure [SFinite P] {f : ℝ≥0 × Ω → ℝ≥0∞}
    (hf : Measurable[optionalSigmaAlgebra 𝓕] f) :
    @lintegral _ (optionalSigmaAlgebra 𝓕) (hκ.optionalClockMeasure T P) f =
      ∫⁻ ω, ∫⁻ t, f (t, ω) ∂hκ.pathMeasure T ω ∂P := by
  rw [optionalClockMeasure, lintegral_trim (optionalSigmaAlgebra_le_product 𝓕) hf]
  exact hκ.lintegral_doleansProd (hf.mono (optionalSigmaAlgebra_le_product 𝓕) le_rfl)

/-- The optional measure is finite whenever the mass of the clock up to `T` is integrable. -/
theorem isFiniteMeasure_optionalClockMeasure [SFinite P] (hi : Integrable (κ T) P) :
    @IsFiniteMeasure _ (optionalSigmaAlgebra 𝓕) (hκ.optionalClockMeasure T P) :=
  letI := hκ.isFiniteMeasure_doleansProd hi
  isFiniteMeasure_trim (optionalSigmaAlgebra_le_product 𝓕)

/-- Trading finances a rate when its cumulative clock payments on `[0,T]` form an increasing
process which one trading strategy covers. The density `ofReal (c z)` uses the positive part of
`c`; it is the rate itself for nonnegative consumption. -/
def FinancesRate (hκ : IsCadlagIncreasing 𝓕 κ) (P : Measure Ω) (S : ι → ℝ≥0 → Ω → ℝ)
    (T : ℝ≥0) (x : ℝ) (c : ℝ≥0 × Ω → ℝ) : Prop :=
  ∃ A, ∃ hA : IsCadlagIncreasing 𝓕 A,
    (∀ᵐ ω ∂P, ∀ t ≤ T, hA.pathMeasure t ω =
      (hκ.pathMeasure t ω).withDensity fun s ↦ ENNReal.ofReal (c (s, ω))) ∧
    FinancesConsumption 𝓕 P S T x A

variable [IsProbabilityMeasure P] [𝓕.IsComplete P]

/-- The exact budget of an optional nonnegative rate in a market with a separating law. No pathwise
integrability hypothesis on the rate is needed: one finite pricing-law expectation gives it up to
`T`, and the conditional supermartingale bound makes the terminal hedge finance earlier payments. -/
theorem financesRate_iff_separatingLaws (hc : IsOptionalProcess 𝓕 (curry c)) (hx : 0 ≤ x)
    (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (hne : (Payoff.separatingLaws P (admissibleGains 𝓕 P S T)).Nonempty) :
    hκ.FinancesRate P S T x c ↔
      ∀ Q ∈ Payoff.separatingLaws P (admissibleGains 𝓕 P S T),
        @lintegral _ (optionalSigmaAlgebra 𝓕) (hκ.optionalClockMeasure T Q)
          (fun z ↦ ENNReal.ofReal (c z)) ≤ ENNReal.ofReal x := by
  have hcm : Measurable[optionalSigmaAlgebra 𝓕] c := hc
  have heval (Q) [IsProbabilityMeasure Q] := hκ.lintegral_optionalClockMeasure (P := Q) (T := T)
    (show Measurable[optionalSigmaAlgebra 𝓕] fun z ↦ ENNReal.ofReal (c z) from hcm.ennreal_ofReal)
  have hterm {A} (hA : IsCadlagIncreasing 𝓕 A)
      (hD : ∀ᵐ ω ∂P, ∀ t ≤ T, hA.pathMeasure t ω =
        (hκ.pathMeasure t ω).withDensity fun s ↦ ENNReal.ofReal (c (s, ω)))
      (Q) (hQ : Q ∈ Payoff.separatingLaws P (admissibleGains 𝓕 P S T)) :
      (@lintegral _ (optionalSigmaAlgebra 𝓕) (hκ.optionalClockMeasure T Q)
          (fun z ↦ ENNReal.ofReal (c z)) ≤ ENNReal.ofReal x) ↔
        Integrable (A T) Q ∧ ∫ ω, A T ω ∂Q ≤ x := by
    have := hQ.1.isProb
    rw [heval Q, ← lintegral_ofReal_le_iff (hA.measurable T).aemeasurable
      (.of_forall (hA.nonneg T)) hx]
    have heq : (∫⁻ ω, ∫⁻ t, ENNReal.ofReal (c (t, ω)) ∂hκ.pathMeasure T ω ∂Q) =
        ∫⁻ ω, ENNReal.ofReal (A T ω) ∂Q := by
      refine lintegral_congr_ae ?_
      filter_upwards [hQ.1.ac.ae_le hD] with ω hω
      rw [← hA.pathMeasure_univ, hω T le_rfl, withDensity_apply _ MeasurableSet.univ,
        setLIntegral_univ]
    rw [heq]
  constructor
  · rintro ⟨A, hA, hD, hF⟩ Q hQ
    exact (hterm hA hD Q hQ).mpr ((financesConsumption_iff_separatingLaws hA hS hne).mp hF Q hQ)
  · intro h
    obtain ⟨Q, hQ⟩ := hne
    have := hQ.1.isProb
    have hmeas := hκ.measurable_lintegral_pathMeasure T
      (hcm.mono (optionalSigmaAlgebra_le_product 𝓕) le_rfl).ennreal_ofReal
    have hbound := h Q hQ
    rw [heval Q] at hbound
    have hfin : ∀ᵐ ω ∂P, (∫⁻ t, ENNReal.ofReal (c (t, ω)) ∂hκ.pathMeasure T ω) < ∞ :=
      hQ.1.ac'.ae_le (ae_lt_top hmeas (hbound.trans_lt ENNReal.ofReal_lt_top).ne)
    let B : ℝ≥0 → Ω → ℝ := fun t ↦ κ (min t T)
    have hB : IsCadlagIncreasing 𝓕 B := hκ.min_const T fun t ↦
      (hκ.adapted _).mono (𝓕.mono (min_le_left t T))
    have hpath (t : ℝ≥0) (ω : Ω) : hB.pathMeasure t ω = hκ.pathMeasure (min t T) ω := by
      refine Measure.ext_of_Iic _ _ fun s ↦ ?_
      simp only [hB.pathMeasure_Iic, hκ.pathMeasure_Iic, B, min_assoc]
    have hcp : Measurable[progressiveSigmaAlgebra 𝓕] c := by
      simpa only [uncurry_curry] using isStronglyProgressive_iff.mp hc.isStronglyProgressive
    obtain ⟨A, hA, hD⟩ := hB.exists_density (P := P) hcp
      (hfin.mono fun ω hω t ↦ by
        rw [hpath]
        exact ne_of_lt ((lintegral_mono'
          (hκ.pathMeasure_mono (min_le_right t T) ω) le_rfl).trans_lt hω))
    have hD' : ∀ᵐ ω ∂P, ∀ t ≤ T, hA.pathMeasure t ω =
        (hκ.pathMeasure t ω).withDensity fun s ↦ ENNReal.ofReal (c (s, ω)) := by
      filter_upwards [hD] with ω hω t ht
      simpa only [hpath t ω, min_eq_left ht] using hω t
    exact ⟨A, hA, hD', (financesConsumption_iff_separatingLaws hA hS ⟨Q, hQ⟩).mpr
      fun R hR ↦ (hterm hA hD' R hR).mp (h R hR)⟩

/-- Under any local martingale deflator the expected clock-weighted deflated rate of a funded
plan is at most its initial capital. No separating law is required. -/
theorem FinancesRate.deflator_budget {Z : ℝ≥0 → Ω → ℝ}
    (hF : hκ.FinancesRate P S T x c) (hc : IsOptionalProcess 𝓕 (curry c))
    (hZ : IsClockDeflator 𝓕 P S T Z) :
    @lintegral _ (optionalSigmaAlgebra 𝓕) (hκ.optionalClockMeasure T P)
      (fun z ↦ ENNReal.ofReal (c z) * ENNReal.ofReal (Z z.1 z.2)) ≤ ENNReal.ofReal x := by
  obtain ⟨A, hA, hD, hF⟩ := hF
  have hc' : Measurable[optionalSigmaAlgebra 𝓕] c := hc
  have hZm := isOptionalProcess_of_isCadlag (fun t ↦ (hZ.adapted t).measurable) hZ.cadlag
  have hm : Measurable[optionalSigmaAlgebra 𝓕]
      fun z ↦ ENNReal.ofReal (c z) * ENNReal.ofReal (Z z.1 z.2) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := optionalSigmaAlgebra 𝓕
    have hZo : Measurable (uncurry Z) := hZm
    exact hc'.ennreal_ofReal.mul hZo.ennreal_ofReal
  rw [hκ.lintegral_optionalClockMeasure hm]
  refine (lintegral_congr_ae ?_).trans_le (hZ.lintegral_le_of_financesConsumption hA hF)
  filter_upwards [hD] with ω hω
  have hcmω : Measurable fun s ↦ ENNReal.ofReal (c (s, ω)) :=
    ((hc'.mono (optionalSigmaAlgebra_le_product 𝓕) le_rfl).comp
      measurable_prodMk_right).ennreal_ofReal
  have hZmω : Measurable fun s ↦ ENNReal.ofReal (Z s ω) :=
    (hZm.measurable_uncurry.comp measurable_prodMk_right).ennreal_ofReal
  rw [hω T le_rfl]
  exact (lintegral_withDensity_eq_lintegral_mul _ hcmω hZmω).symm

end IsCadlagIncreasing

end MathFinLib
