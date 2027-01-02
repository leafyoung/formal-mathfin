/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Choice.Utility.StochasticClockRandomBounds
public import MathFinLib.Pricing.FTAP.Continuous.ClockBudgetLocalDeflators

/-!
# Optional consumption rates financed against local deflators

The reference deflator stays away from zero on the finite clock horizon almost surely, even
when it jumps. Thus a finite deflated budget makes cumulative consumption finite on almost
every path. The cumulative withdrawal theorem finances the associated rate without assuming a
separating law.
Dividing the rate by positive initial capital identifies the actual feasible set with the
canonical polar of optional local martingale deflators.

## Main results

* `IsCadlagIncreasing.financesRate_iff_localDeflators`: exact optional rate budget,
  when `𝓕 0` is trivial and a local martingale deflator exists.
* `IsCadlagIncreasing.financesRate_mul_iff_mem_polar_clockDeflatorRates`: the scaled rate is
  financed if and only if its normalized rate lies in the deflator polar.
* `IsCadlagIncreasing.isUtilityDualPair_of_bounded_clock`: the polar pair when the clock mass
  is at most one, with no pricing law for the unstopped market assumed.

## References

* [H. N. Chau, A. Cosso, C. Fontana and O. Mostovyi, *Optimal investment with intermediate
  consumption under no unbounded profit with bounded risk*][ChauCossoFontanaMostovyi2017],
  Lemma 3.1 and Theorem 2.4.

## Tags

stochastic clock, consumption, local martingale deflator, optional polar, MSC 91G10
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped NNReal ENNReal

namespace MathFinLib.IsCadlagIncreasing

variable {Ω ι : Type*} [Fintype ι] {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] [𝓕.IsComplete P] [𝓕.IsRightContinuous]
  {S : ι → ℝ≥0 → Ω → ℝ} {κ Z : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {x : ℝ}
  {c : ℝ≥0 × Ω → ℝ} (hκ : IsCadlagIncreasing 𝓕 κ)

omit [IsProbabilityMeasure P] [𝓕.IsComplete P] [𝓕.IsRightContinuous] in
private theorem measurable_deflated_rate (hc : IsOptionalProcess 𝓕 (curry c))
    (hZ : IsClockDeflator 𝓕 P S T Z) :
    Measurable[optionalSigmaAlgebra 𝓕]
      fun z ↦ ENNReal.ofReal (c z) * ENNReal.ofReal (Z z.1 z.2) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := optionalSigmaAlgebra 𝓕
  have hcm : Measurable c := hc
  have hZm : Measurable (uncurry Z) :=
    isOptionalProcess_of_isCadlag (fun t ↦ (hZ.adapted t).measurable) hZ.cadlag
  exact hcm.ennreal_ofReal.mul hZm.ennreal_ofReal

omit [𝓕.IsRightContinuous] in
/-- Finiteness of the deflated clock cost under one positive deflator makes the cumulative
rate finite along almost every path up to `T`. This needs no existence of a financing trade. -/
theorem ae_lintegral_rate_lt_top_of_deflatorBudget
    (hc : IsOptionalProcess 𝓕 (curry c)) (hZ : IsClockDeflator 𝓕 P S T Z)
    (hT : 0 < T)
    (h₀ : ∀ f : Ω → ℝ, StronglyMeasurable[𝓕 0] f → ∃ a : ℝ, f =ᵐ[P] fun _ ↦ a)
    (hweighted : @lintegral _ (optionalSigmaAlgebra 𝓕) (hκ.optionalClockMeasure T P)
      (fun z ↦ ENNReal.ofReal (c z) * ENNReal.ofReal (Z z.1 z.2)) < ∞) :
    ∀ᵐ ω ∂P, (∫⁻ t, ENNReal.ofReal (c (t, ω)) ∂hκ.pathMeasure T ω) < ∞ := by
  have hcm : Measurable[optionalSigmaAlgebra 𝓕] c := hc
  have hcm' := hcm.mono (optionalSigmaAlgebra_le_product 𝓕) le_rfl
  have hcω (ω : Ω) : Measurable fun t ↦ ENNReal.ofReal (c (t, ω)) :=
    (hcm'.comp measurable_prodMk_right).ennreal_ofReal
  have hm := measurable_deflated_rate hc hZ
  rw [hκ.lintegral_optionalClockMeasure hm] at hweighted
  have hfinite : ∀ᵐ ω ∂P, (∫⁻ t, ENNReal.ofReal (c (t, ω)) * ENNReal.ofReal (Z t ω)
      ∂hκ.pathMeasure T ω) < ∞ :=
    ae_lt_top (hκ.measurable_lintegral_pathMeasure T
      (hm.mono (optionalSigmaAlgebra_le_product 𝓕) le_rfl))
      hweighted.ne
  obtain ⟨τ, _, hτ, _, hreach, hM⟩ :=
    hZ.localMartingale.exists_positive_stops_reaching_horizon hZ.adapted hZ.cadlag hT h₀
  have hlow := hZ.ae_exists_pos_le_frozen_of_localizers (fun n ω ↦ (hτ n ω).2) hreach hM
  filter_upwards [hfinite, hlow] with ω hω hzω
  obtain ⟨d, hd, hd₀⟩ := hzω
  have hscale : ENNReal.ofReal d *
      (∫⁻ t, ENNReal.ofReal (c (t, ω)) ∂hκ.pathMeasure T ω) ≤
      ∫⁻ t, ENNReal.ofReal (c (t, ω)) * ENNReal.ofReal (Z t ω) ∂hκ.pathMeasure T ω := by
    rw [← lintegral_const_mul _ (hcω ω)]
    refine lintegral_mono_ae ((hκ.ae_mem_Ioc_pathMeasure T ω).mono fun t ht ↦ ?_)
    rw [mul_comm (ENNReal.ofReal d)]
    gcongr
    simpa only [min_eq_left ht.2] using hd₀ t
  by_contra! htop
  rw [top_le_iff.mp htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hd).ne'] at hscale
  exact hω.not_ge hscale

/-- The local-deflator budget is sufficient for actual trading to finance an optional rate on
a finite horizon. Neither local boundedness of gains nor continuity of the reference deflator
is needed. The deflated budget also implies pathwise finiteness of the rate integral. -/
theorem financesRate_iff_localDeflators (hc : IsOptionalProcess 𝓕 (curry c))
    (hZ : IsClockDeflator 𝓕 P S T Z) (hT : 0 < T) (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (h₀ : ∀ f : Ω → ℝ, StronglyMeasurable[𝓕 0] f → ∃ a : ℝ, f =ᵐ[P] fun _ ↦ a) (hx : 0 ≤ x) :
    hκ.FinancesRate P S T x c ↔ ∀ R, IsClockDeflator 𝓕 P S T R →
      @lintegral _ (optionalSigmaAlgebra 𝓕) (hκ.optionalClockMeasure T P)
        (fun z ↦ ENNReal.ofReal (c z) * ENNReal.ofReal (R z.1 z.2)) ≤ ENNReal.ofReal x := by
  refine ⟨fun h R hR ↦ h.deflator_budget hκ hc hR, fun hbudget ↦ ?_⟩
  have hcm : Measurable[optionalSigmaAlgebra 𝓕] c := hc
  have hcω (ω : Ω) : Measurable fun t ↦ ENNReal.ofReal (c (t, ω)) :=
    ((hcm.mono (optionalSigmaAlgebra_le_product 𝓕) le_rfl).comp
      measurable_prodMk_right).ennreal_ofReal
  have hunweighted := hκ.ae_lintegral_rate_lt_top_of_deflatorBudget hc hZ hT h₀
    ((hbudget Z hZ).trans_lt ENNReal.ofReal_lt_top)
  let B : ℝ≥0 → Ω → ℝ := fun t ↦ κ (min t T)
  have hB : IsCadlagIncreasing 𝓕 B := hκ.min_const T fun t ↦
    (hκ.adapted _).mono (𝓕.mono (min_le_left t T))
  have hpath (t : ℝ≥0) (ω : Ω) : hB.pathMeasure t ω = hκ.pathMeasure (min t T) ω := by
    refine Measure.ext_of_Iic _ _ fun s ↦ ?_
    simp only [hB.pathMeasure_Iic, hκ.pathMeasure_Iic, B, min_assoc]
  have hcp : Measurable[progressiveSigmaAlgebra 𝓕] c := by
    simpa only [uncurry_curry] using isStronglyProgressive_iff.mp hc.isStronglyProgressive
  obtain ⟨A, hA, hD⟩ := hB.exists_density (P := P) hcp (hunweighted.mono fun ω hω t ↦ by
    rw [hpath]
    exact ne_of_lt
      ((lintegral_mono' (hκ.pathMeasure_mono (min_le_right t T) ω) le_rfl).trans_lt hω))
  have hD' : ∀ᵐ ω ∂P, ∀ t ≤ T, hA.pathMeasure t ω =
      (hκ.pathMeasure t ω).withDensity fun s ↦ ENNReal.ofReal (c (s, ω)) := by
    filter_upwards [hD] with ω hω t ht
    simpa only [hpath t ω, min_eq_left ht] using hω t
  refine ⟨A, hA, hD', (hZ.financesConsumption_iff_localDeflators hT hS h₀ hA hx).2 ?_⟩
  intro R hR
  have h := hbudget R hR
  rw [hκ.lintegral_optionalClockMeasure (measurable_deflated_rate hc hR)] at h
  refine (lintegral_congr_ae ?_).trans_le h
  filter_upwards [hD'] with ω hω
  have hRm : Measurable (R · ω) := (hR.cadlag ω).isRightContinuous.measurable
  rw [hω T le_rfl, lintegral_withDensity_eq_lintegral_mul _ (hcω ω) hRm.ennreal_ofReal]
  rfl

/-- At positive capital `x`, the optional rate `x * c` is actually financed if and only if its
normalized nonnegative rate `c` lies in the polar of the local deflators. -/
theorem financesRate_mul_iff_mem_polar_clockDeflatorRates
    (hc : IsOptionalProcess 𝓕 (curry c)) (hc₀ : ∀ z, 0 ≤ c z)
    (hZ : IsClockDeflator 𝓕 P S T Z) (hT : 0 < T) (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (h₀ : ∀ f : Ω → ℝ, StronglyMeasurable[𝓕 0] f → ∃ a : ℝ, f =ᵐ[P] fun _ ↦ a) (hx : 0 < x) :
    hκ.FinancesRate P S T x (fun z ↦ x * c z) ↔
      c ∈ @polarL0 _ (optionalSigmaAlgebra 𝓕) (hκ.optionalClockMeasure T P)
        (clockDeflatorRates 𝓕 P S T) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := optionalSigmaAlgebra 𝓕
  let μ := hκ.optionalClockMeasure T P
  have hcm : Measurable c := hc
  have hBudget (R : ℝ≥0 → Ω → ℝ) (hR : IsClockDeflator 𝓕 P S T R) :
      (∫⁻ z, ENNReal.ofReal (x * c z) * ENNReal.ofReal (R z.1 z.2) ∂μ) ≤ ENNReal.ofReal x ↔
        (∫⁻ z, ENNReal.ofReal (R z.1 z.2 * c z) ∂μ) ≤ 1 := by
    have hRm : Measurable (uncurry R) := isOptionalProcess_of_isCadlag
      (fun t ↦ (hR.adapted t).measurable) hR.cadlag
    have he : (fun z ↦ ENNReal.ofReal (x * c z) * ENNReal.ofReal (R z.1 z.2)) =
        fun z ↦ ENNReal.ofReal x * ENNReal.ofReal (R z.1 z.2 * c z) := by
      funext z
      rw [mul_comm (R z.1 z.2), ENNReal.ofReal_mul (hc₀ z), ENNReal.ofReal_mul hx.le, mul_assoc]
    have hm : Measurable (fun z ↦ R z.1 z.2 * c z) := hRm.mul hcm
    rw [he, lintegral_const_mul _ hm.ennreal_ofReal]
    nth_rw 2 [← mul_one (ENNReal.ofReal x)]
    exact ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hx).ne' ENNReal.ofReal_ne_top
  have hcx : IsOptionalProcess 𝓕 (curry fun z ↦ x * c z) := hcm.const_mul x
  rw [hκ.financesRate_iff_localDeflators hcx hZ hT hS h₀ hx.le]
  refine ⟨fun h ↦ ⟨⟨hcm.aemeasurable, .of_forall hc₀⟩, ?_⟩, fun h R hR ↦ ?_⟩
  · rintro _ ⟨R, hR, rfl⟩
    exact (hBudget R hR).1 (h R hR)
  · exact (hBudget R hR).2 (h.2 _ ⟨R, hR, rfl⟩)

omit [𝓕.IsRightContinuous] in
/-- If the clock's total mass is at most one, the unit rate is financed simply by holding cash.
Together with existence of one local deflator, this verifies the hypotheses of the abstract
optional utility dual pair. -/
theorem isUtilityDualPair_of_bounded_clock (hZ : IsClockDeflator 𝓕 P S T Z)
    (hS : ∀ i, IsIntegrator 𝓕 P (S i)) (hb : ∀ᵐ ω ∂P, κ T ω ≤ 1) :
    letI : MeasurableSpace (ℝ≥0 × Ω) := optionalSigmaAlgebra 𝓕
    let μ := hκ.optionalClockMeasure T P
    let C := polarL0 μ (clockDeflatorRates 𝓕 P S T)
    IsUtilityDualPair μ C (polarL0 μ C) := by
  refine hκ.isUtilityDualPair_clockDeflatorRates ⟨κ, hκ, ?_, ?_⟩ ⟨uncurry Z, Z, hZ, rfl⟩
  · exact .of_forall fun ω t _ ↦ by simp
  · obtain ⟨K, hK⟩ := (isAdmissibleIntegral_zero hS T).exists_integrand
    refine ⟨K, (0 : ℝ≥0 → Ω → ℝ), hK, ?_⟩
    filter_upwards [hb] with ω hω t ht
    simpa only [Pi.zero_apply, add_zero] using (hκ.mono ω ht).trans hω

end MathFinLib.IsCadlagIncreasing
