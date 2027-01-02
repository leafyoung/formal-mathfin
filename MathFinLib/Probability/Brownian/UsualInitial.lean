/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Martingales.CompletedFiltration
public import BrownianMotion.Gaussian.BrownianMotion

/-!
# Blumenthal's zero–one law after the usual augmentation

Completing the filtration by null sets commutes with taking its right-continuous version at
each finite date. In particular a real random variable measurable at time zero in the usual
Brownian filtration is almost surely constant.

## Main results

* `usualFiltration_apply_eq_eventuallyMeasurableSpace_rightCont`: each event has one raw
  right-continuous representative, obtained from a countable sequence of later dates.
* `ProbabilityTheory.IsBrownianReal.exists_ae_eq_constant_of_usual_initial`: initial Brownian
  observations are almost surely constant after completion and right-continuity.

## References

* [I. Karatzas and S. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  Chapter 2.

## Tags

Blumenthal zero–one law, Brownian germ, usual augmentation, MSC 60J65, MSC 60G44
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- At a finite time, the events of the usual augmentation are exactly the almost-sure versions
of the events of the right-continuous filtration. A tail union and intersection of raw versions
along decreasing dates gives one representative at every strictly later date. -/
theorem usualFiltration_apply_eq_eventuallyMeasurableSpace_rightCont
    (𝓕 : Filtration ℝ≥0 m) (t : ℝ≥0) :
    usualFiltration 𝓕 P t = eventuallyMeasurableSpace (𝓕.rightCont t) (ae P) := by
  refine le_antisymm ?_ ?_
  · intro A hA
    rw [usualFiltration, Filtration.rightCont_eq, MeasurableSpace.measurableSet_iInf] at hA
    let s (n : ℕ) : ℝ≥0 := t + 1 / ((n : ℝ≥0) + 1)
    have hs (n : ℕ) : t < s n := lt_add_of_pos_right _ (by positivity)
    have hlim : Tendsto s atTop (𝓝 t) := by
      simpa only [s, add_zero] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)).const_add t
    have hraw (n : ℕ) : ∃ B, MeasurableSet[𝓕 (s n)] B ∧ A =ᶠ[ae P] B := by
      have h := MeasurableSpace.measurableSet_iInf.mp (hA (s n)) (hs n)
      rwa [nullAugmentation_completedAmbientFiltration_apply] at h
    choose B hB hBE using hraw
    let C : Set Ω := ⋂ N : ℕ, ⋃ n : {n : ℕ // N ≤ n}, B n.val
    refine ⟨C, ?_, ?_⟩
    · rw [Filtration.rightCont_eq, MeasurableSpace.measurableSet_iInf]
      intro u
      rw [MeasurableSpace.measurableSet_iInf]
      intro htu
      obtain ⟨K, hK⟩ := eventually_atTop.1 (hlim.eventually (Iio_mem_nhds htu))
      have htail : C = ⋂ N : ℕ, ⋃ n : {n : ℕ // max N K ≤ n}, B n.val := by
        ext ω
        simp only [C, mem_iInter, mem_iUnion, Subtype.exists]
        exact ⟨fun h N ↦ h (max N K), fun h N ↦ by
          obtain ⟨n, hn, hw⟩ := h N
          exact ⟨n, (le_max_left _ _).trans hn, hw⟩⟩
      rw [htail]
      exact .iInter fun N ↦ .iUnion fun n ↦
        𝓕.mono (hK n.val ((le_max_right N K).trans n.property)).le _ (hB n.val)
    · filter_upwards [ae_all_iff.2 hBE] with ω hω
      show ω ∈ A ↔ ω ∈ C
      simp only [C, mem_iInter, mem_iUnion, Subtype.exists, ← hω]
      exact ⟨fun h N ↦ ⟨N, le_rfl, h⟩, fun h ↦ (h 0).choose_spec.2⟩
  · rintro A ⟨B, hB, h⟩
    rw [usualFiltration, Filtration.rightCont_eq, MeasurableSpace.measurableSet_iInf]
    intro u
    rw [MeasurableSpace.measurableSet_iInf]
    intro htu
    rw [nullAugmentation_completedAmbientFiltration_apply]
    rw [Filtration.rightCont_eq, MeasurableSpace.measurableSet_iInf] at hB
    exact ⟨B, MeasurableSpace.measurableSet_iInf.mp (hB u) htu, h⟩

/-- If all initially observable events have probability zero or one, every real observation at
that date is almost surely constant. Boundedness is obtained by applying the arctangent. -/
theorem exists_ae_eq_constant_of_zero_one [IsProbabilityMeasure P]
    {m₀ : MeasurableSpace Ω} (hle : m₀ ≤ m)
    (hzeroOne : ∀ A, MeasurableSet[m₀] A → P A = 0 ∨ P A = 1)
    {f : Ω → ℝ} (hf : StronglyMeasurable[m₀] f) : ∃ b, f =ᵐ[P] fun _ ↦ b := by
  let g := Real.arctan ∘ f
  let b := ∫ ω, g ω ∂P
  have hg : StronglyMeasurable[m₀] g := Real.continuous_arctan.comp_stronglyMeasurable hf
  have hi : Integrable g P := .of_bound (hg.mono hle).aestronglyMeasurable (Real.pi / 2)
    (.of_forall fun _ ↦ abs_le.2 ⟨(Real.neg_pi_div_two_lt_arctan _).le,
      (Real.arctan_lt_pi_div_two _).le⟩)
  let N := ItoLocalMartingale.nullsAlg m P
  have hleN : m₀ ≤ (⊥ ⊔ N) := by
    refine le_trans ?_ le_sup_right
    intro A hA
    rcases hzeroOne A hA with h0 | h1
    · exact MeasurableSpace.measurableSet_generateFrom ⟨hle _ hA, h0⟩
    · have hAc : MeasurableSet[N] Aᶜ :=
        MeasurableSpace.measurableSet_generateFrom ⟨(hle _ hA).compl, by
          rw [measure_compl (hle _ hA) (measure_ne_top _ _), h1, measure_univ, tsub_self]⟩
      exact hAc.of_compl
  have hgE := condExp_of_stronglyMeasurable
    (sup_le bot_le ItoLocalMartingale.nullsAlg_le) (hg.mono hleN) hi
  have hn : (P[g | ⊥ ⊔ N]) =ᵐ[P] fun _ ↦ b := by
    simpa only [condExp_bot] using ItoLocalMartingale.condExp_sup_nulls (μ := P) bot_le hi
  refine ⟨Real.tan b, ?_⟩
  filter_upwards [(Eq.eventuallyEq hgE).symm.trans hn] with ω hω
  rw [← hω, show g ω = Real.arctan (f ω) from rfl, Real.tan_arctan]

/-- Blumenthal’s zero-one law for the usual Brownian initial filtration, including null events. -/
theorem _root_.ProbabilityTheory.IsBrownianReal.exists_ae_eq_constant_of_usual_initial
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hm : ∀ t, Measurable (B t)) (hc : ∀ ω, Continuous (B · ω))
    {f : Ω → ℝ}
    (hf : StronglyMeasurable[usualFiltration
      (Filtration.natural B (fun t ↦ (hm t).stronglyMeasurable)) P 0] f) :
    ∃ b, f =ᵐ[completedMeasure P] fun _ ↦ b := by
  let 𝓕 := Filtration.natural B (fun t ↦ (hm t).stronglyMeasurable)
  refine exists_ae_eq_constant_of_zero_one ((usualFiltration 𝓕 P).le 0) ?_ hf
  intro A hA
  rw [usualFiltration_apply_eq_eventuallyMeasurableSpace_rightCont] at hA
  obtain ⟨C, hC, hAC⟩ := hA
  rw [completedMeasure_apply, measure_congr hAC]
  rw [Filtration.rightCont_eq] at hC
  exact hB.indep_zero hm hc hC

end MathFinLib
