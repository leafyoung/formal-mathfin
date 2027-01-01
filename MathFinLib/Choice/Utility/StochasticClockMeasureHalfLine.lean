/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module
public import MathFinLib.Choice.Utility.StochasticClock

/-!
# The optional clock on the whole half-line

Glue finite optional clock measures on disjoint unit intervals. Restriction to each closed
time prefix recovers its finite clock measure, including jumps at the endpoint. A common
almost-sure bound on the accumulated clock mass makes the whole optional measure finite.

## Main definitions

* `IsCadlagIncreasing.optionalClockMeasureHalfLine`: the optional measure formed by summing
  the restrictions of finite clock measures to disjoint unit intervals.

## Main results

* `IsCadlagIncreasing.optionalClockMeasureHalfLine_restrict`: exact restriction to a prefix.
* `IsCadlagIncreasing.lintegral_optionalClockMeasureHalfLine`: prefix-monotone integration.
* `IsCadlagIncreasing.isFiniteMeasure_optionalClockMeasureHalfLine`: clock finiteness.

## References

* [H. N. Chau, A. Cosso, C. Fontana and O. Mostovyi, *Optimal investment with intermediate
  consumption under no unbounded profit with bounded risk*][ChauCossoFontanaMostovyi2017],
  Lemma 3.1.

## Tags

Doléans measure, stochastic clock, optional sigma algebra, MSC 60G55, MSC 91G10
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped NNReal ENNReal Topology

namespace MathFinLib.IsCadlagIncreasing

variable {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}
  {κ : ℝ≥0 → Ω → ℝ} (hκ : IsCadlagIncreasing 𝓕 κ) {P : Measure Ω}

/-- The time–path pairs at or before `T`, including all paths at the endpoint. -/
def clockPrefix (T : ℝ≥0) : Set (ℝ≥0 × Ω) := Prod.fst ⁻¹' Iic T

/-- The half-open unit time slab, with every path included. -/
def clockSlab (n : ℕ) : Set (ℝ≥0 × Ω) :=
  Prod.fst ⁻¹' Ico (n : ℝ≥0) (↑(n + 1) : ℝ≥0)

private theorem measurable_clockTime :
    Measurable[optionalSigmaAlgebra 𝓕] (Prod.fst : ℝ≥0 × Ω → ℝ≥0) := by
  have hr : IsOptionalProcess 𝓕 (fun t _ ↦ (t : ℝ)) :=
    isOptionalProcess_of_measurable_time 𝓕 NNReal.continuous_coe.measurable
  simpa only [Function.comp_def, Real.toNNReal_coe] using measurable_real_toNNReal.comp hr

private theorem measurableSet_clockPrefix (T : ℝ≥0) :
    MeasurableSet[optionalSigmaAlgebra 𝓕] (clockPrefix (Ω := Ω) T) :=
  measurableSet_Iic.preimage (measurable_clockTime (𝓕 := 𝓕))

private theorem measurableSet_clockSlab (n : ℕ) :
    MeasurableSet[optionalSigmaAlgebra 𝓕] (clockSlab (Ω := Ω) n) :=
  measurableSet_Ico.preimage (measurable_clockTime (𝓕 := 𝓕))

/-- A finite clock measure is the restriction of any longer clock measure to its dates.
An atom at the right endpoint is included. -/
theorem optionalClockMeasure_eq_restrict_prefix [SFinite P] {T U : ℝ≥0} (hTU : T ≤ U) :
    hκ.optionalClockMeasure T P =
      @Measure.restrict (ℝ≥0 × Ω) (optionalSigmaAlgebra 𝓕) (hκ.optionalClockMeasure U P)
        (clockPrefix T) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := optionalSigmaAlgebra 𝓕
  have hT := measurableSet_clockPrefix (𝓕 := 𝓕) T
  ext E hE
  have h₁ : Measurable (E.indicator (fun _ ↦ (1 : ℝ≥0∞))) :=
    Measurable.indicator measurable_const hE
  have h₂ : Measurable ((E ∩ clockPrefix T).indicator (fun _ ↦ (1 : ℝ≥0∞))) :=
    Measurable.indicator measurable_const (hE.inter hT)
  rw [Measure.restrict_apply hE, ← lintegral_indicator_one hE,
    ← lintegral_indicator_one (hE.inter hT)]
  change (∫⁻ z, E.indicator (fun _ ↦ (1 : ℝ≥0∞)) z ∂hκ.optionalClockMeasure T P) =
    ∫⁻ z, (E ∩ clockPrefix T).indicator (fun _ ↦ (1 : ℝ≥0∞)) z ∂hκ.optionalClockMeasure U P
  rw [hκ.lintegral_optionalClockMeasure h₁, hκ.lintegral_optionalClockMeasure h₂]
  refine lintegral_congr fun ω ↦ ?_
  rw [hκ.pathMeasure_eq_restrict hTU, ← lintegral_indicator measurableSet_Iic]
  refine lintegral_congr fun t ↦ ?_
  have hmem : (t, ω) ∈ clockPrefix T ↔ t ≤ T := Iff.rfl
  by_cases ht : t ≤ T <;> by_cases h : (t, ω) ∈ E <;>
    simp [hmem, ht, h]

/-- The optional clock measure over all dates, gluing its restrictions on the disjoint
half-open unit intervals `[n,n+1)`. No terminal time or choice of an extension is needed. -/
noncomputable def optionalClockMeasureHalfLine (P : Measure Ω) :
    @Measure (ℝ≥0 × Ω) (optionalSigmaAlgebra 𝓕) :=
  @Measure.sum (ℝ≥0 × Ω) ℕ (optionalSigmaAlgebra 𝓕)
    (fun n ↦ @Measure.restrict (ℝ≥0 × Ω) (optionalSigmaAlgebra 𝓕)
      (hκ.optionalClockMeasure (↑(n + 1) : ℝ≥0) P) (clockSlab n))

/-- Restriction of the glued clock preserves every finite clock measure exactly. -/
theorem optionalClockMeasureHalfLine_restrict [SFinite P] (T : ℝ≥0) :
    @Measure.restrict (ℝ≥0 × Ω) (optionalSigmaAlgebra 𝓕) (hκ.optionalClockMeasureHalfLine P)
      (clockPrefix T) = hκ.optionalClockMeasure T P := by
  let : MeasurableSpace (ℝ≥0 × Ω) := optionalSigmaAlgebra 𝓕
  have hT := measurableSet_clockPrefix (𝓕 := 𝓕) T
  have hs (n : ℕ) := measurableSet_clockSlab (𝓕 := 𝓕) n
  ext E hE
  rw [Measure.restrict_apply hE, optionalClockMeasureHalfLine, Measure.sum_apply _ (hE.inter hT)]
  have hUnion : (⋃ n : ℕ, E ∩ clockSlab n) = E := by
    ext z
    refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
    · obtain ⟨n, hn⟩ := mem_iUnion.1 hz
      exact hn.1
    · exact mem_iUnion.2 ⟨⌊z.1⌋₊,
        hz, Nat.floor_le zero_le, Nat.lt_succ_floor z.1⟩
  have hdisj : Pairwise (Disjoint on fun n : ℕ ↦ E ∩ clockSlab n) := by
    intro n k hnk
    refine Set.disjoint_left.2 fun z hn hk ↦ ?_
    rcases lt_or_gt_of_ne hnk with hnk | hkn
    · have hle : (↑(n + 1) : ℝ≥0) ≤ k := Nat.cast_le.2 hnk
      exact (not_lt_of_ge (hle.trans hk.2.1)) hn.2.2
    · have hle : (↑(k + 1) : ℝ≥0) ≤ n := Nat.cast_le.2 hkn
      exact (not_lt_of_ge (hle.trans hn.2.1)) hk.2.2
  nth_rw 2 [← hUnion]
  rw [measure_iUnion hdisj (fun n ↦ hE.inter (hs n))]
  congr 1
  funext n
  rw [Measure.restrict_apply (hE.inter hT)]
  rcases le_total T (↑(n + 1) : ℝ≥0) with h | h
  · rw [hκ.optionalClockMeasure_eq_restrict_prefix (P := P) h,
      Measure.restrict_apply (hE.inter (hs n))]
    exact congrArg (hκ.optionalClockMeasure (↑(n + 1) : ℝ≥0) P) (inter_right_comm _ _ _)
  · have hu : E ∩ clockSlab n ⊆ clockPrefix (↑(n + 1) : ℝ≥0) := fun _ hz ↦ hz.2.2.le
    have ht : E ∩ clockSlab n ⊆ clockPrefix T := fun _ hz ↦ hz.2.2.le.trans h
    have he : E ∩ clockPrefix T ∩ clockSlab n = E ∩ clockSlab n := by
      rw [inter_right_comm, inter_eq_left.2 ht]
    rw [he, hκ.optionalClockMeasure_eq_restrict_prefix (P := P) h,
      Measure.restrict_apply (hE.inter (hs n)), inter_eq_left.2 hu]

/-- A nonnegative optional integral on the half-line is the supremum of its prefix integrals. -/
theorem lintegral_optionalClockMeasureHalfLine [SFinite P] {f : ℝ≥0 × Ω → ℝ≥0∞}
    (hf : Measurable[optionalSigmaAlgebra 𝓕] f) :
    @lintegral _ (optionalSigmaAlgebra 𝓕) (hκ.optionalClockMeasureHalfLine P) f =
      ⨆ n : ℕ, @lintegral _ (optionalSigmaAlgebra 𝓕) (hκ.optionalClockMeasure (n : ℝ≥0) P) f := by
  let : MeasurableSpace (ℝ≥0 × Ω) := optionalSigmaAlgebra 𝓕
  let g (n : ℕ) := (clockPrefix (n : ℝ≥0)).indicator f
  have hg (n : ℕ) : Measurable (g n) := hf.indicator (measurableSet_clockPrefix _)
  have hgm : Monotone g := by
    intro n m h z
    by_cases hn : z.1 ≤ (n : ℝ≥0)
    · have hm := hn.trans (Nat.cast_le.2 h : (n : ℝ≥0) ≤ m)
      simp [g, clockPrefix, hn, hm]
    · simp [g, clockPrefix, hn]
  have he : f = fun z ↦ ⨆ n, g n z := by
    funext z
    have hu (n : ℕ) : g n z ≤ f z := by
      by_cases h : z.1 ≤ (n : ℝ≥0) <;> simp [g, clockPrefix, h]
    obtain ⟨n, hn⟩ := exists_nat_ge z.1
    have hmem : z ∈ clockPrefix (n : ℝ≥0) := hn
    refine le_antisymm ?_ (iSup_le hu)
    simpa only [g, indicator_of_mem hmem] using (le_iSup (fun n ↦ g n z) n)
  calc
    _ = ∫⁻ z, ⨆ n, g n z ∂hκ.optionalClockMeasureHalfLine P := congrArg _ he
    _ = ⨆ n, ∫⁻ z, g n z ∂hκ.optionalClockMeasureHalfLine P := lintegral_iSup hg hgm
    _ = _ := by
      congr 1
      funext n
      simp only [g, lintegral_indicator (measurableSet_clockPrefix _),
        hκ.optionalClockMeasureHalfLine_restrict]

/-- A probability law and an almost-sure common bound on the clock masses give a finite
optional measure on the whole half-line. -/
theorem isFiniteMeasure_optionalClockMeasureHalfLine [IsProbabilityMeasure P] {B : ℝ}
    (hb : ∀ n : ℕ, κ n ≤ᵐ[P] fun _ ↦ B) :
    @IsFiniteMeasure _ (optionalSigmaAlgebra 𝓕) (hκ.optionalClockMeasureHalfLine P) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := optionalSigmaAlgebra 𝓕
  refine ⟨lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := B))⟩
  rw [← one_mul ((hκ.optionalClockMeasureHalfLine P) univ), ← lintegral_const,
    hκ.lintegral_optionalClockMeasureHalfLine (P := P) measurable_const]
  refine iSup_le fun n ↦ ?_
  rw [hκ.lintegral_optionalClockMeasure (P := P) measurable_const]
  simp only [lintegral_const, one_mul, hκ.pathMeasure_univ]
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal B ∂P :=
      lintegral_mono_ae ((hb n).mono fun _ hw ↦ ENNReal.ofReal_le_ofReal hw)
    _ = _ := by simp

/-- An optional set containing every date on almost every path has full half-line measure. -/
theorem ae_optionalClockMeasureHalfLine_of_forall [SFinite P] {E : Set (ℝ≥0 × Ω)}
    (hE : MeasurableSet[optionalSigmaAlgebra 𝓕] E)
    (h : ∀ᵐ ω ∂P, ∀ t, (t, ω) ∈ E) :
    letI : MeasurableSpace (ℝ≥0 × Ω) := optionalSigmaAlgebra 𝓕
    ∀ᵐ z ∂hκ.optionalClockMeasureHalfLine P, z ∈ E := by
  let : MeasurableSpace (ℝ≥0 × Ω) := optionalSigmaAlgebra 𝓕
  let g : ℝ≥0 × Ω → ℝ≥0∞ := Eᶜ.indicator (fun _ ↦ 1)
  have hg : Measurable g := measurable_const.indicator hE.compl
  apply ae_iff.mpr
  change hκ.optionalClockMeasureHalfLine P Eᶜ = 0
  rw [← show (∫⁻ z, g z ∂hκ.optionalClockMeasureHalfLine P) =
    hκ.optionalClockMeasureHalfLine P Eᶜ by
      simp only [g, lintegral_indicator_const hE.compl, one_mul]]
  rw [hκ.lintegral_optionalClockMeasureHalfLine hg]
  refine iSup_eq_bot.2 fun n ↦ ?_
  change _ = (0 : ℝ≥0∞)
  rw [hκ.lintegral_optionalClockMeasure hg, ← lintegral_zero]
  refine lintegral_congr_ae ?_
  filter_upwards [h] with ω hω
  simp [g, hω]

end MathFinLib.IsCadlagIncreasing
