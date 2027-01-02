/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Choice.Utility.StochasticClockMeasureHalfLine
public import MathFinLib.Pricing.FTAP.Continuous.ClockBudgetAllDates
public import MathFinLib.Probability.Analysis.BipolarL0
import MathFinLib.Choice.Utility.StochasticClockLocalDeflators

/-!
# Financing optional consumption at all dates

The cumulative payments of an optional rate integrate against the stochastic clock on each
finite prefix. The whole-clock budget identifies when one strategy finances this entire
payment stream. Finite deflators extend to the half-line, so applying the budget to a global
deflator does not lose a constraint from any prefix.

## Main definitions

* `clockDeflatorRatesAllDates`: optional rates obtained from market deflators on all horizons.
* `IsCadlagIncreasing.FinancesRateAllDates`: one strategy covers the cumulative payments
  on every finite prefix with the same initial capital.

## Main results

* `IsCadlagIncreasing.financesRateAllDates_iff_localDeflators`: exact whole-clock budget,
  when `𝓕 0` is trivial and a deflator exists on every horizon.
* `IsCadlagIncreasing.financesRateAllDates_mul_iff_mem_polar`: the normalized feasibility set.

## References

* [H. N. Chau, A. Cosso, C. Fontana and O. Mostovyi, *Optimal investment with intermediate
  consumption under no unbounded profit with bounded risk*][ChauCossoFontanaMostovyi2017],
  Lemma 3.1.

## Tags

stochastic clock, optional consumption, budget, local martingale deflators, MSC 91G10
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped NNReal ENNReal

namespace MathFinLib

/-- The optional rates obtained by viewing one half-line local martingale deflator at all dates. -/
def clockDeflatorRatesAllDates {Ω ι : Type*} [Fintype ι] {m : MeasurableSpace Ω}
    (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (S : ι → ℝ≥0 → Ω → ℝ) :
    Set (ℝ≥0 × Ω → ℝ) :=
  uncurry '' {Z | ∀ T : ℝ≥0, IsClockDeflator 𝓕 P S T Z}

namespace IsCadlagIncreasing

variable {Ω ι : Type*} [Fintype ι] {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}
  {P : Measure Ω} {S : ι → ℝ≥0 → Ω → ℝ} {κ Z : ℝ≥0 → Ω → ℝ}
  {x : ℝ} {c : ℝ≥0 × Ω → ℝ} (hκ : IsCadlagIncreasing 𝓕 κ)

/-- One gain finances the entire cumulative stream, whose density at every finite date is
the positive part of the specified rate. -/
def FinancesRateAllDates (P : Measure Ω) (S : ι → ℝ≥0 → Ω → ℝ) (x : ℝ)
    (c : ℝ≥0 × Ω → ℝ) : Prop :=
  ∃ A, ∃ hA : IsCadlagIncreasing 𝓕 A,
    (∀ᵐ ω ∂P, ∀ t, hA.pathMeasure t ω =
      (hκ.pathMeasure t ω).withDensity fun s ↦ ENNReal.ofReal (c (s, ω))) ∧
    ∃ H G, IsVectorIntegral 𝓕 P S H G ∧ ∀ᵐ ω ∂P, ∀ t, A t ω ≤ x + G t ω

/-- A half-line deflator rate is optional and strictly positive almost everywhere for the clock. -/
theorem clockDeflatorRatesAllDates_pos [SFinite P] {g : ℝ≥0 × Ω → ℝ}
    (hg : g ∈ clockDeflatorRatesAllDates 𝓕 P S) :
    Measurable[optionalSigmaAlgebra 𝓕] g ∧ ∀ᵐ z ∂hκ.optionalClockMeasureHalfLine P, 0 < g z := by
  obtain ⟨R, hR, rfl⟩ := hg
  have hm : Measurable[optionalSigmaAlgebra 𝓕] (uncurry R) :=
    isOptionalProcess_of_isCadlag (fun t ↦ ((hR 0).adapted t).measurable) (hR 0).cadlag
  let : MeasurableSpace (ℝ≥0 × Ω) := optionalSigmaAlgebra 𝓕
  exact ⟨hm, hκ.ae_optionalClockMeasureHalfLine_of_forall (P := P)
    (E := {z | 0 < uncurry R z}) (measurableSet_lt measurable_const hm) (hR 0).pos⟩

variable [IsProbabilityMeasure P] [𝓕.IsComplete P] [𝓕.IsRightContinuous]

/-- With trivial initial information and one local martingale deflator for every horizon, one
strategy finances the entire optional rate if and only if its cost under every global local
martingale deflator is at most its initial capital. Boundedness of the clock itself is not needed
for this characterization. -/
theorem financesRateAllDates_iff_localDeflators (hc : IsOptionalProcess 𝓕 (curry c))
    (hZ : ∀ T : ℝ≥0, IsClockDeflator 𝓕 P S T Z) (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (h₀ : ∀ f : Ω → ℝ, StronglyMeasurable[𝓕 0] f → ∃ a : ℝ, f =ᵐ[P] fun _ ↦ a)
    (hx : 0 ≤ x) :
    hκ.FinancesRateAllDates P S x c ↔
      ∀ R, (∀ T : ℝ≥0, IsClockDeflator 𝓕 P S T R) →
        @lintegral _ (optionalSigmaAlgebra 𝓕) (hκ.optionalClockMeasureHalfLine P)
          (fun z ↦ ENNReal.ofReal (c z) * ENNReal.ofReal (R z.1 z.2)) ≤ ENNReal.ofReal x := by
  let : MeasurableSpace (ℝ≥0 × Ω) := optionalSigmaAlgebra 𝓕
  have hcm : Measurable c := hc
  let f (R : ℝ≥0 → Ω → ℝ) (z : ℝ≥0 × Ω) := ENNReal.ofReal (c z) * ENNReal.ofReal (R z.1 z.2)
  have hm (R : ℝ≥0 → Ω → ℝ) {T} (hR : IsClockDeflator 𝓕 P S T R) : Measurable (f R) :=
    hcm.ennreal_ofReal.mul
      ((show Measurable (uncurry R) from
        isOptionalProcess_of_isCadlag (fun t ↦ (hR.adapted t).measurable) hR.cadlag).ennreal_ofReal)
  refine ⟨?_, fun hb ↦ ?_⟩
  · rintro ⟨A, hA, hD, H, G, hG, hbudget⟩ R hR
    rw [hκ.lintegral_optionalClockMeasureHalfLine (hm R (hR 0))]
    exact iSup_le fun n ↦
      (FinancesRate.deflator_budget hκ ⟨A, hA, hD.mono fun _ he t _ ↦ he t,
        H, G, hG, hbudget.mono fun _ h t _ ↦ h t⟩ hc (hR n))
  have hprefix (T : ℝ≥0) {R : ℝ≥0 → Ω → ℝ} (hR : IsClockDeflator 𝓕 P S T R) :
      ∫⁻ z, f R z ∂hκ.optionalClockMeasure T P ≤ ENNReal.ofReal x := by
    obtain ⟨U, hU, he⟩ := hR.exists_global_extension (fun t ↦ ⟨Z, hZ t⟩)
    rw [hκ.lintegral_optionalClockMeasure (hm R hR)]
    refine le_trans (b := ∫⁻ ω, ∫⁻ t, f U (t, ω) ∂hκ.pathMeasure T ω ∂P)
      (le_of_eq (lintegral_congr fun ω ↦ ?_)) ?_
    · exact lintegral_congr_ae ((hκ.ae_mem_Ioc_pathMeasure T ω).mono fun s hs ↦ by
        simp only [f, he s hs.2 ω])
    · obtain ⟨n, hn⟩ := exists_nat_ge T
      refine (lintegral_mono fun ω ↦
        lintegral_mono' (hκ.pathMeasure_mono hn ω) le_rfl).trans ?_
      rw [← hκ.lintegral_optionalClockMeasure (hm U (hU n))]
      exact (le_iSup (fun n : ℕ ↦ ∫⁻ z, f U z ∂hκ.optionalClockMeasure n P) n).trans
        ((hκ.lintegral_optionalClockMeasureHalfLine (hm U (hU 0))).symm.le.trans (hb U hU))
  have hfin (n : ℕ) : ∀ᵐ ω ∂P,
      (∫⁻ t, ENNReal.ofReal (c (t, ω)) ∂hκ.pathMeasure (↑(n + 1) : ℝ≥0) ω) < ∞ := by
    let T : ℝ≥0 := ↑(n + 1)
    have hT : 0 < T := Nat.cast_pos.2 (Nat.succ_pos n)
    exact hκ.ae_lintegral_rate_lt_top_of_deflatorBudget hc (hZ T) hT h₀
      ((hprefix T (hZ T)).trans_lt ENNReal.ofReal_lt_top)
  have hcp : Measurable[progressiveSigmaAlgebra 𝓕] c := by
    simpa only [uncurry_curry] using isStronglyProgressive_iff.mp hc.isStronglyProgressive
  obtain ⟨A, hA, hD⟩ := hκ.exists_density (P := P) hcp
    ((ae_all_iff.2 hfin).mono fun ω hf t ↦ by
      obtain ⟨n, hn⟩ := exists_nat_ge t
      have htn : t ≤ (↑(n + 1) : ℝ≥0) := hn.trans (Nat.cast_le.2 (Nat.le_succ n))
      exact ((lintegral_mono' (hκ.pathMeasure_mono htn ω) le_rfl).trans_lt (hf n)).ne)
  refine ⟨A, hA, hD, (IsClockDeflator.financesConsumption_allDates_iff_localDeflators
    hZ hS h₀ hA hx).2 ?_⟩
  intro R hR T
  refine le_trans (b := ∫⁻ ω, ∫⁻ t, f R (t, ω) ∂hκ.pathMeasure T ω ∂P)
    (le_of_eq (lintegral_congr_ae (hD.mono fun ω hd ↦ ?_))) ?_
  · have hcω : Measurable fun t ↦ ENNReal.ofReal (c (t, ω)) :=
      (((hcm.mono (optionalSigmaAlgebra_le_product 𝓕) le_rfl).comp
        measurable_prodMk_right)).ennreal_ofReal
    have hRω : Measurable (R · ω) := ((hR T).cadlag ω).isRightContinuous.measurable
    change (∫⁻ t, ENNReal.ofReal (R t ω) ∂hA.pathMeasure T ω) =
      ∫⁻ t, f R (t, ω) ∂hκ.pathMeasure T ω
    rw [hd T, lintegral_withDensity_eq_lintegral_mul _ hcω hRω.ennreal_ofReal]
    rfl
  · rw [← hκ.lintegral_optionalClockMeasure (hm R (hR T))]
    exact hprefix T (hR T)

/-- Scaling a nonnegative optional rate by initial capital identifies its exact trading budget
with the polar of the global deflator rates. -/
theorem financesRateAllDates_mul_iff_mem_polar (hc : IsOptionalProcess 𝓕 (curry c))
    (hc₀ : ∀ z, 0 ≤ c z) (hZ : ∀ T : ℝ≥0, IsClockDeflator 𝓕 P S T Z)
    (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (h₀ : ∀ f : Ω → ℝ, StronglyMeasurable[𝓕 0] f → ∃ a : ℝ, f =ᵐ[P] fun _ ↦ a)
    (hx : 0 < x) :
    hκ.FinancesRateAllDates P S x (fun z ↦ x * c z) ↔
      c ∈ @polarL0 _ (optionalSigmaAlgebra 𝓕) (hκ.optionalClockMeasureHalfLine P)
        (clockDeflatorRatesAllDates 𝓕 P S) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := optionalSigmaAlgebra 𝓕
  let μ := hκ.optionalClockMeasureHalfLine P
  have hcm : Measurable c := hc
  have hcx : IsOptionalProcess 𝓕 (curry fun z ↦ x * c z) := hcm.const_mul x
  have hbudget (R : ℝ≥0 → Ω → ℝ) (hR : ∀ T : ℝ≥0, IsClockDeflator 𝓕 P S T R) :
      (∫⁻ z, ENNReal.ofReal (x * c z) * ENNReal.ofReal (R z.1 z.2) ∂μ) ≤ ENNReal.ofReal x ↔
      (∫⁻ z, ENNReal.ofReal (R z.1 z.2 * c z) ∂μ) ≤ 1 := by
    have hm := (hκ.clockDeflatorRatesAllDates_pos (g := uncurry R) ⟨R, hR, rfl⟩).1
    have he : (fun z : ℝ≥0 × Ω ↦ ENNReal.ofReal (x * c z) * ENNReal.ofReal (R z.1 z.2)) =
        fun z ↦ ENNReal.ofReal x * ENNReal.ofReal (R z.1 z.2 * c z) := by
      funext z
      rw [mul_comm (R z.1 z.2), ENNReal.ofReal_mul (hc₀ z), ENNReal.ofReal_mul hx.le, mul_assoc]
    have hm' : Measurable (fun z : ℝ≥0 × Ω ↦ R z.1 z.2 * c z) := hm.mul hcm
    rw [he, lintegral_const_mul _ hm'.ennreal_ofReal]
    nth_rw 2 [← mul_one (ENNReal.ofReal x)]
    exact ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hx).ne' ENNReal.ofReal_ne_top
  rw [hκ.financesRateAllDates_iff_localDeflators hcx hZ hS h₀ hx.le]
  refine ⟨fun h ↦ ⟨⟨hcm.aemeasurable, .of_forall hc₀⟩, ?_⟩, fun h R hR ↦ ?_⟩
  · rintro _ ⟨R, hR, rfl⟩
    exact (hbudget R hR).1 (h R hR)
  · exact (hbudget R hR).2 (h.2 _ ⟨R, hR, rfl⟩)

end IsCadlagIncreasing

end MathFinLib
