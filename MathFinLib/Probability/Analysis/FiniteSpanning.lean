/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, Graham Bertele, Aditya Viswanathan
-/
module

public import MathFinLib.Init
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
public import Mathlib.Data.Set.Card

import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.Restrict

/-!
# Finite spanning and the support of observable laws

A family spanning all event indicators modulo null sets must have at least as many
members as there are disjoint observable events of positive probability. In particular
it bounds the support of the law of any observable in a Hausdorff space. Modulo null sets,
every event is a union of members of one finite partition. The family may be redundant and
the underlying set of outcomes can be infinite.

## Main results

* `card_le_of_indicator_mem_span_ae` bounds the size of a disjoint family by the number
  of spanning functions.
* `encard_support_map_le_of_indicator_mem_span_ae` applies this to disjoint neighbourhoods of
  support points. The codomain need not be second countable.
* `exists_partition_of_indicator_mem_span_ae` takes a disjoint family of maximal size as the
  partition. Every event is almost surely a union of its members.
* `exists_pos_forall_le_measure_of_indicator_mem_span_ae`: the events of positive measure have
  measure at least some `ε > 0`, the measure of the least likely member.

## Tags

measure support, finite spanning, linear independence, atoms, partition, MSC 60G42
-/

@[expose] public section

namespace MeasureTheory

variable {Ω ι : Type*} {I m₀ : MeasurableSpace Ω} {P : Measure Ω} [Fintype ι]

/-- The evaluations of a spanning family on disjoint positive-measure events give
a right inverse for the matrix of indicator coefficients. -/
theorem card_le_of_indicator_mem_span_ae {J : Type*} [Fintype J]
    (g : ι → Ω → ℝ) (A : J → Set Ω) (hp : ∀ i, 0 < P (A i))
    (hd : Pairwise fun i j ↦ Disjoint (A i) (A j))
    (hs : ∀ j, ∃ a : ι → ℝ,
      (A j).indicator (fun _ ↦ (1 : ℝ)) =ᵐ[P] fun ω ↦ ∑ k, a k * g k ω) :
    Fintype.card J ≤ Fintype.card ι := by
  classical
  choose a ha using hs
  have hm : ∀ᵐ ω ∂P, ∀ j, (A j).indicator (fun _ ↦ (1 : ℝ)) ω = ∑ k, a j k * g k ω :=
    ae_all_iff.mpr ha
  have hlin : LinearIndependent ℝ a := by
    refine Fintype.linearIndependent_iff.mpr fun c hc j ↦ ?_
    obtain ⟨ω, hω, he⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae (hp j).ne'
      (ae_restrict_of_ae hm)
    have hz : ∑ k, (∑ i, c i * a i k) * g k ω = 0 := by
      have hv (k) : ∑ i, c i * a i k = 0 := by
        simpa [Finset.sum_apply] using congrFun hc k
      simp [hv]
    simp_rw [Finset.sum_mul, mul_assoc] at hz
    rw [Finset.sum_comm] at hz
    simp_rw [← Finset.mul_sum, ← he] at hz
    rw [Finset.sum_eq_single j] at hz
    · simpa [hω] using hz
    · intro i _ hij
      have hnot : ω ∉ A i := fun hi ↦ Set.disjoint_left.mp (hd hij) hi hω
      simp [hnot]
    · simp
  simpa using hlin.fintype_card_le_finrank

/-- If every `I`-event indicator has a representation using a fixed finite family, the law
of every `I`-measurable observation has at most that many support points. -/
theorem encard_support_map_le_of_indicator_mem_span_ae
    {E : Type*} [TopologicalSpace E] [T2Space E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (hI : I ≤ m₀) (g : ι → Ω → ℝ) (hs : ∀ A : Set Ω, MeasurableSet[I] A → ∃ a : ι → ℝ,
      A.indicator (fun _ ↦ (1 : ℝ)) =ᵐ[P] fun ω ↦ ∑ k, a k * g k ω)
    {Y : Ω → E} (hY : Measurable[I] Y) :
    (P.map Y).support.encard ≤ Fintype.card ι := by
  classical
  by_contra! h
  have hlarge : (↑(Fintype.card ι + 1) : ℕ∞) ≤ (P.map Y).support.encard := by
    rw [Nat.cast_add, Nat.cast_one]
    exact Order.add_one_le_of_lt h
  obtain ⟨x, hx, hinj⟩ := (Set.le_encard_iff_exists_fin_injective _ _).mp hlarge
  obtain ⟨U, hU, hd⟩ := (Set.finite_range x).t2_separation
  let A (i) := Y ⁻¹' U (x i)
  have hm (i) := (hU (x i)).2.measurableSet
  have hp (i) : 0 < P (A i) := by
    unfold A
    rw [← Measure.map_apply (hY.mono hI le_rfl) (hm i)]
    exact (Measure.mem_support_iff_forall _).mp (hx i) _
      ((hU _).2.mem_nhds (hU _).1)
  have hdis : Pairwise fun i j ↦ Disjoint (A i) (A j) := by
    intro i j hij
    exact (hd (Set.mem_range_self i) (Set.mem_range_self j) (hinj.ne hij)).preimage Y
  have hc := card_le_of_indicator_mem_span_ae g A hp hdis (fun i ↦ hs _ (hY (hm i)))
  simp at hc

/-- If every `I`-event indicator has a representation using a fixed finite family, then a finite
partition generates `I` modulo null sets. Its members are disjoint `I`-events of positive measure,
at most as many as the functions in the family. They cover almost every outcome, and every
`I`-event is almost surely a union of some of them. -/
theorem exists_partition_of_indicator_mem_span_ae
    (g : ι → Ω → ℝ) (hs : ∀ A : Set Ω, MeasurableSet[I] A → ∃ a : ι → ℝ,
      A.indicator (fun _ ↦ (1 : ℝ)) =ᵐ[P] fun ω ↦ ∑ k, a k * g k ω) :
    ∃ n ≤ Fintype.card ι, ∃ A : Fin n → Set Ω,
      (∀ i, MeasurableSet[I] (A i) ∧ 0 < P (A i)) ∧ (Pairwise fun i j ↦ Disjoint (A i) (A j)) ∧
      (∀ᵐ ω ∂P, ω ∈ ⋃ i, A i) ∧
      ∀ B, MeasurableSet[I] B → ∃ s : Set (Fin n), B =ᵐ[P] ⋃ i ∈ s, A i := by
  let S : Set ℕ := {n | ∃ A : Fin n → Set Ω, (∀ i, MeasurableSet[I] (A i) ∧ 0 < P (A i)) ∧
    Pairwise fun i j ↦ Disjoint (A i) (A j)}
  have hS : Fintype.card ι ∈ upperBounds S := fun n ⟨A, hA, hd⟩ ↦ by
    simpa using card_le_of_indicator_mem_span_ae g A (fun i ↦ (hA i).2) hd fun i ↦ hs _ (hA i).1
  obtain ⟨n, ⟨A, hA, hd⟩, hmax⟩ := BddAbove.exists_isGreatest_of_nonempty (S := S) ⟨_, hS⟩
    ⟨0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  have hcover {C : Fin n → Set Ω} (hC : ∀ i, MeasurableSet[I] (C i) ∧ 0 < P (C i))
      (hCd : Pairwise fun i j ↦ Disjoint (C i) (C j)) : ∀ᵐ ω ∂P, ω ∈ ⋃ i, C i := by
    by_contra h
    have hU : MeasurableSet[I] (⋃ i, C i)ᶜ := (MeasurableSet.iUnion fun i ↦ (hC i).1).compl
    have hUC (i) : Disjoint (⋃ i, C i)ᶜ (C i) :=
      disjoint_compl_left.mono_right (Set.subset_iUnion C i)
    exact n.not_succ_le_self (hmax ⟨Fin.cons (⋃ i, C i)ᶜ C,
      Fin.cases ⟨hU, pos_iff_ne_zero.2 h⟩ hC, pairwise_fin_succ_iff_of_isSymm.2 ⟨hUC, hCd⟩⟩)
  refine ⟨n, hS ⟨A, hA, hd⟩, A, hA, hd, hcover hA hd, fun B hB ↦ ?_⟩
  -- Each member has a part of positive measure on one side of `B`. These parts also cover.
  have hpart (i) : ∃ C ⊆ A i, (MeasurableSet[I] C ∧ 0 < P C) ∧ (C ⊆ B ∨ Disjoint C B) := by
    by_cases h : P (A i ∩ B) = 0
    · exact ⟨A i \ B, Set.sdiff_subset,
        ⟨(hA i).1.diff hB, (hA i).2.trans_eq (measure_sdiff_null' h).symm⟩,
        .inr Set.disjoint_sdiff_left⟩
    · exact ⟨A i ∩ B, Set.inter_subset_left, ⟨(hA i).1.inter hB, pos_iff_ne_zero.2 h⟩,
        .inl Set.inter_subset_right⟩
  choose C hCA hC hCB using hpart
  refine ⟨{i | C i ⊆ B}, ?_⟩
  filter_upwards [hcover hC fun i j hij ↦ (hd hij).mono (hCA i) (hCA j)] with ω hω
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hω
  rw [Set.mem_iUnion₂]
  refine ⟨fun h ↦ ⟨i, (hCB i).resolve_right (Set.not_disjoint_iff.2 ⟨ω, hi, h⟩), hCA i hi⟩, ?_⟩
  rintro ⟨j, hj, h⟩
  obtain rfl := hd.eq (Set.not_disjoint_iff.2 ⟨ω, hCA i hi, h⟩)
  exact hj hi

/-- If every `I`-event indicator has a representation using a fixed finite family, then the
`I`-events of positive measure have measure at least some `ε > 0`. -/
theorem exists_pos_forall_le_measure_of_indicator_mem_span_ae
    (g : ι → Ω → ℝ) (hs : ∀ A : Set Ω, MeasurableSet[I] A → ∃ a : ι → ℝ,
      A.indicator (fun _ ↦ (1 : ℝ)) =ᵐ[P] fun ω ↦ ∑ k, a k * g k ω) :
    ∃ ε > 0, ∀ B, MeasurableSet[I] B → P B ≠ 0 → ε ≤ P B := by
  obtain ⟨n, -, A, hA, -, -, hunion⟩ := exists_partition_of_indicator_mem_span_ae g hs
  refine ⟨Finset.univ.inf fun i ↦ P (A i),
    (Finset.lt_inf_iff ENNReal.zero_lt_top).2 fun i _ ↦ (hA i).2, fun B hB h ↦ ?_⟩
  obtain ⟨s, hs⟩ := hunion B hB
  obtain ⟨ω, hω⟩ := nonempty_of_measure_ne_zero ((measure_congr hs).symm.trans_ne h)
  obtain ⟨j, hj, -⟩ := Set.mem_iUnion₂.1 hω
  exact (Finset.inf_le (Finset.mem_univ j)).trans
    ((measure_mono (Set.subset_biUnion_of_mem hj)).trans_eq (measure_congr hs).symm)

end MeasureTheory
