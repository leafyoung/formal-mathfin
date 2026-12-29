/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Discrete.FiltrationAtoms
public import MathFinLib.Risk.HedgedRisk
public import MathFinLib.Risk.ExpectedShortfall
public import MathFinLib.Pricing.FTAP.TradedGainsSubmodule
import Mathlib.Data.Fintype.Powerset
import Mathlib.Probability.ConditionalProbability

/-!
# Dynamic coherent risk on a finite tree

The risk of a loss at a node is the upper conditional expectation over a family of equivalent
probability laws. The family is stable under pasting if, after fixing a law up to a date, one
can choose a continuation law separately on each of its information atoms. Pasting such
continuations gives the Bellman recursion for risk. When every law prices the market, the
recursion for the loss net of a predictable hedge accounts for the gains realised so far.

## Main definitions

* `pasteAt` pastes conditional probability laws on the atoms of a finite filtration.
* `StableUnderPasting` requires the pasted laws to stay in the family.
* `conditionalUpperRisk` is the upper expectation conditional on the information at a date.
* `conditionalExpectedShortfall` evaluates expected shortfall under the law of the observed atom.

## Main results

* `conditionalUpperRisk_tower` is the Bellman recursion for a stable family.
* `stableUnderPasting_of_tower_of_representingSet` recovers stability from time consistency
  when the family contains all full-support laws in the root risk measure's representing set.
* `isCoherentRiskMeasure_conditionalUpperRisk` verifies the coherence axioms at every node.
* `conditionalUpperRisk_netGain_tower` gives the risk recursion after predictable trading.
* `hedgedRisk_conditionalUpperRisk_eq` identifies capital after optimising over traded gains
  with the initial upper expectation when the risk scenarios all price the market.

## References

* [H. Föllmer and A. Schied, *Stochastic Finance*][FollmerSchied], chapter 11.

## Tags

dynamic risk measures, rectangularity, stability under pasting, filtered probability, martingale
measures, expected shortfall, MSC 91G70, MSC 60G05, JEL G32
-/

@[expose] public section

namespace MathFinLib.FiniteDynamicRisk

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ℕ mΩ} {s t : ℕ}

private theorem atom_measurable [Countable Ω] (a : FiltrationAtom 𝓕 t) :
    MeasurableSet[𝓕 t] a.1 := by
  rw [← atomOf_rep a]
  exact @MeasurableSet.measurableAtom_of_countable Ω (𝓕 t) _ _

private theorem iUnion_atoms : (⋃ a : FiltrationAtom 𝓕 t, a.1) = univ :=
  eq_univ_of_forall fun ω ↦ mem_iUnion.mpr ⟨atomOf 𝓕 t ω, mem_atomOf⟩

/-- Keep the mass of each date-`t` atom under the base law and use its selected continuation law
conditional on that atom. Positive mass of the selected laws on their atoms gives a probability
law. -/
noncomputable def pasteAt (𝓕 : Filtration ℕ mΩ) (t : ℕ) (P : Measure Ω)
    (Q : FiltrationAtom 𝓕 t → Measure Ω) : Measure Ω :=
  Measure.sum fun a ↦ P a.1 • (Q a)[|a.1]

variable [Finite Ω]

theorem restrict_pasteAt_atom (P : Measure Ω) (Q : FiltrationAtom 𝓕 t → Measure Ω)
    (a : FiltrationAtom 𝓕 t) :
    (pasteAt 𝓕 t P Q).restrict a.1 = P a.1 • (Q a)[|a.1] := by
  have ha := 𝓕.le t _ (atom_measurable a)
  rw [pasteAt, Measure.restrict_sum _ ha]
  ext A hA
  rw [Measure.sum_apply _ hA, tsum_eq_single a]
  · simp only [ProbabilityTheory.cond, Measure.restrict_smul,
      Measure.restrict_restrict_of_subset Subset.rfl]
  · intro b hb
    have hdis : Disjoint a.1 b.1 := FiltrationAtom.pairwise_disjoint hb.symm
    simp [ProbabilityTheory.cond, Measure.restrict_smul, Measure.restrict_restrict ha,
      Set.disjoint_iff_inter_eq_empty.mp hdis]

theorem isProbabilityMeasure_pasteAt (P : Measure Ω) [IsProbabilityMeasure P]
    (Q : FiltrationAtom 𝓕 t → Measure Ω) (hQ : ∀ a, IsProbabilityMeasure (Q a))
    (hp : ∀ a, Q a a.1 ≠ 0) : IsProbabilityMeasure (pasteAt 𝓕 t P Q) := by
  constructor
  have hm (a : FiltrationAtom 𝓕 t) := 𝓕.le t _ (atom_measurable a)
  rw [← iUnion_atoms (𝓕 := 𝓕) (t := t),
    measure_iUnion FiltrationAtom.pairwise_disjoint hm]
  have hn (a : FiltrationAtom 𝓕 t) : pasteAt 𝓕 t P Q a.1 = P a.1 := by
    have := hQ a
    have := ProbabilityTheory.cond_isProbabilityMeasure (hp a)
    rw [← Measure.restrict_apply_univ, restrict_pasteAt_atom, smul_apply,
      measure_univ, smul_eq_mul, mul_one]
  simp_rw [hn]
  rw [← measure_iUnion FiltrationAtom.pairwise_disjoint hm, iUnion_atoms, measure_univ]

/-- A paste of full-support continuation laws onto a full-support base law keeps full support. -/
theorem pasteAt_pos_singletons (P : Measure Ω) (hP : ∀ x, 0 < P {x})
    (Q : FiltrationAtom 𝓕 t → Measure Ω) (hQ : ∀ a, IsFiniteMeasure (Q a))
    (hpos : ∀ a x, 0 < Q a {x}) (x : Ω) : 0 < pasteAt 𝓕 t P Q {x} := by
  let a := atomOf 𝓕 t x
  have := hQ a
  refine lt_of_lt_of_le ?_ ((Measure.le_sum (fun b ↦ P b.1 • (Q b)[|b.1]) a) {x})
  have hx : ({x} : Set Ω) ⊆ a.1 := singleton_subset_iff.mpr mem_atomOf
  rw [smul_apply, smul_eq_mul, ProbabilityTheory.cond_apply (𝓕.le t _ (atom_measurable a)),
    inter_eq_right.mpr hx]
  exact ENNReal.mul_pos (a.measure_pos_of_pos_singletons hP).ne'
    (ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)) (hpos a x).ne').ne'

/-- If no node changes its continuation law, pasting recovers the original law. -/
theorem pasteAt_self (P : Measure Ω) [IsFiniteMeasure P]
    (hp : ∀ a : FiltrationAtom 𝓕 t, P a.1 ≠ 0) :
    pasteAt 𝓕 t P (fun _ ↦ P) = P := by
  have h (a : FiltrationAtom 𝓕 t) : P a.1 • P[|a.1] = P.restrict a.1 := by
    rw [ProbabilityTheory.cond, smul_smul, ENNReal.mul_inv_cancel (hp a) (measure_ne_top P _),
      one_smul]
  simp_rw [pasteAt, h]
  rw [← Measure.restrict_iUnion FiltrationAtom.pairwise_disjoint
      (fun a ↦ 𝓕.le t _ (atom_measurable a)),
    iUnion_atoms, Measure.restrict_univ]

variable [MeasurableSingletonClass Ω]

/-- Conditional expectation on the atom of a state is integration against the probability
conditional on that atom. -/
theorem condExp_eq_integral_condAtom (P : Measure Ω) [IsFiniteMeasure P] (L : Ω → ℝ)
    (ω : Ω) (hP : P (atomOf 𝓕 t ω).1 ≠ 0) :
    (P[L | 𝓕 t]) ω = ∫ x, L x ∂P[|(atomOf 𝓕 t ω).1] := by
  have hne : P.real (atomOf 𝓕 t ω).1 ≠ 0 := by
    rwa [measureReal_def, ENNReal.toReal_ne_zero, and_iff_left (measure_ne_top P _)]
  rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
    ← measureReal_def, ← measureReal_atomOf_mul_condExp P L t ω, inv_mul_cancel_left₀ hne]

/-- Integrating a terminal loss after the paste, on an event known at the paste date, amounts
to averaging the selected conditional expectations against the base law. -/
theorem setIntegral_pasteAt (P : Measure Ω) [IsProbabilityMeasure P]
    (Q : FiltrationAtom 𝓕 t → Measure Ω) (hQ : ∀ a, IsProbabilityMeasure (Q a))
    (hp : ∀ a, Q a a.1 ≠ 0) (L : Ω → ℝ) {E : Set Ω} (hE : MeasurableSet[𝓕 t] E) :
    ∫ x in E, L x ∂pasteAt 𝓕 t P Q =
      ∫ x in E, ((Q (atomOf 𝓕 t x))[L | 𝓕 t]) x ∂P := by
  classical
  let _ := Fintype.ofFinite (FiltrationAtom 𝓕 t)
  have := isProbabilityMeasure_pasteAt P Q hQ hp
  let k (x : Ω) := ((Q (atomOf 𝓕 t x))[L | 𝓕 t]) x
  change (∫ x in E, L x ∂pasteAt 𝓕 t P Q) = ∫ x in E, k x ∂P
  let part (a : FiltrationAtom 𝓕 t) : Set Ω := E ∩ a.1
  have he : (⋃ a, part a) = E := by
    ext x
    simp only [mem_iUnion, part, mem_inter_iff]
    exact ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ⟨atomOf 𝓕 t x, hx, mem_atomOf⟩⟩
  have hm (a) : MeasurableSet (part a) := 𝓕.le t _ (hE.inter (atom_measurable a))
  have hd : Pairwise (Disjoint on part) :=
    fun a b hab ↦ (FiltrationAtom.pairwise_disjoint hab).mono inter_subset_right inter_subset_right
  have hpart (μ : Measure Ω) [IsFiniteMeasure μ] (f : Ω → ℝ) :
      ∫ x in E, f x ∂μ = ∑ a, ∫ x in part a, f x ∂μ := by
    rw [← he]
    exact integral_iUnion_fintype hm hd fun _ ↦ Integrable.of_finite.integrableOn
  rw [hpart, hpart]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hin (x) (hx : x ∈ a.1) : x ∈ E ↔ a.rep ∈ E := by
    have hx' : x ∈ (atomOf 𝓕 t a.rep).1 := by rwa [atomOf_rep]
    refine ⟨fun h ↦ ?_, fun h ↦ @mem_of_mem_measurableAtom Ω (𝓕 t) a.rep x hx' _ hE h⟩
    have h' : a.rep ∈ (atomOf 𝓕 t x).1 := by
      rw [(mem_iff_atomOf_eq a).mp hx]
      exact a.rep_mem
    exact @mem_of_mem_measurableAtom Ω (𝓕 t) x a.rep h' _ hE h
  by_cases h : a.rep ∈ E
  · have hk (x) (hx : x ∈ a.1) : k x = ((Q a)[L | 𝓕 t]) a.rep := by
      dsimp only [k]
      rw [(mem_iff_atomOf_eq a).mp hx]
      apply apply_eq_of_mem_atomOf stronglyMeasurable_condExp
      rwa [atomOf_rep]
    have hpEq : part a = a.1 := inter_eq_right.mpr fun x hx ↦ (hin x hx).2 h
    rw [hpEq]
    calc
      _ = P.real a.1 * ∫ x, L x ∂(Q a)[|a.1] := by
        rw [restrict_pasteAt_atom, integral_smul_measure, smul_eq_mul, measureReal_def]
      _ = P.real a.1 * ((Q a)[L | 𝓕 t]) a.rep := by
        have := hQ a
        have he := condExp_eq_integral_condAtom (𝓕 := 𝓕) (t := t) (Q a) L a.rep
          (by rw [atomOf_rep]; exact hp a)
        rw [atomOf_rep] at he
        rw [he]
      _ = ∫ x in a.1, k x ∂P := by
        rw [setIntegral_congr_fun (𝓕.le t _ (atom_measurable a)) hk,
          setIntegral_const, smul_eq_mul]
  · have heq : part a = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun x hx ↦ h ((hin x hx.2).1 hx.1)
    simp only [heq, setIntegral_empty]

/-- At an earlier date, a pasted law evaluates the loss by first taking the selected
continuation expectations and then conditioning them under the base law. -/
theorem condExp_pasteAt (P : Measure Ω) [IsProbabilityMeasure P]
    (Q : FiltrationAtom 𝓕 t → Measure Ω) (hQ : ∀ a, IsProbabilityMeasure (Q a))
    (hp : ∀ a, Q a a.1 ≠ 0) (L : Ω → ℝ) (hst : s ≤ t) (ω : Ω)
    (hP : P (atomOf 𝓕 s ω).1 ≠ 0) :
    ((pasteAt 𝓕 t P Q)[L | 𝓕 s]) ω =
      (P[fun x ↦ ((Q (atomOf 𝓕 t x))[L | 𝓕 t]) x | 𝓕 s]) ω := by
  let a := (atomOf 𝓕 s ω).1
  have hmeas : MeasurableSet[𝓕 t] a := 𝓕.mono hst _ (atom_measurable (atomOf 𝓕 s ω))
  have := isProbabilityMeasure_pasteAt P Q hQ hp
  have hmass : (pasteAt 𝓕 t P Q).real a = P.real a := by
    have h := setIntegral_pasteAt P Q hQ hp (fun _ ↦ (1 : ℝ)) hmeas
    have he (x : Ω) : ((Q (atomOf 𝓕 t x))[fun _ ↦ (1 : ℝ) | 𝓕 t]) x = 1 := by
      have := hQ (atomOf 𝓕 t x)
      rw [condExp_const (𝓕.le t)]
    simpa only [he, setIntegral_const, smul_eq_mul, mul_one] using h
  have h := setIntegral_pasteAt P Q hQ hp L hmeas
  rw [← measureReal_atomOf_mul_condExp _ L s ω,
    ← measureReal_atomOf_mul_condExp P (fun x ↦ ((Q (atomOf 𝓕 t x))[L | 𝓕 t]) x) s ω] at h
  change (pasteAt 𝓕 t P Q).real a * _ = P.real a * _ at h
  rw [hmass] at h
  exact mul_left_cancel₀ (by
    rwa [measureReal_def, ENNReal.toReal_ne_zero, and_iff_left (measure_ne_top P _)]) h

/-- Stability under choosing a separate continuation on each atom at any date. -/
def StableUnderPasting (𝓕 : Filtration ℕ mΩ) (𝒬 : Set (Measure Ω)) : Prop :=
  ∀ (t : ℕ) (P : Measure Ω), P ∈ 𝒬 → ∀ (Q : FiltrationAtom 𝓕 t → Measure Ω),
    (∀ a, Q a ∈ 𝒬) → pasteAt 𝓕 t P Q ∈ 𝒬

omit [MeasurableSingletonClass Ω] in
theorem stableUnderPasting_singleton (P : Measure Ω) [IsProbabilityMeasure P]
    (hP : ∀ x, 0 < P {x}) : StableUnderPasting 𝓕 {P} := by
  intro t R hR Q hQ
  have he : Q = fun _ ↦ P := funext fun a ↦ mem_singleton_iff.mp (hQ a)
  rw [mem_singleton_iff.mp hR, he, pasteAt_self P
    (fun a ↦ (a.measure_pos_of_pos_singletons hP).ne')]
  exact mem_singleton _

/-- The risk of a loss conditional on the date-`t` information is the upper conditional
expectation over the family. The following results assume a nonempty family of full-support
probabilities, so these pointwise conditional expectations are independent of versions. -/
noncomputable def conditionalUpperRisk (𝓕 : Filtration ℕ mΩ) (𝒬 : Set (Measure Ω))
    (t : ℕ) (L : Ω → ℝ) (ω : Ω) : ℝ :=
  sSup ((fun Q : Measure Ω ↦ (Q[L | 𝓕 t]) ω) '' 𝒬)

/-- Expected shortfall of the loss given the state of information at date `t`. -/
noncomputable def conditionalExpectedShortfall (𝓕 : Filtration ℕ mΩ) (P : Measure Ω)
    (t : ℕ) (L : Ω → ℝ) (α : ℝ) (ω : Ω) : ℝ :=
  expectedShortfall L P[|(atomOf 𝓕 t ω).1] α

section ConditionalRisk

variable {𝒬 : Set (Measure Ω)} (hne : 𝒬.Nonempty)
  (h𝒬 : ∀ Q ∈ 𝒬, IsProbabilityMeasure Q ∧ ∀ x, 0 < Q {x})

include hne h𝒬 in
theorem conditionalUpperRisk_isLUB (t : ℕ) (L : Ω → ℝ) (ω : Ω) :
    IsLUB ((fun Q : Measure Ω ↦ (Q[L | 𝓕 t]) ω) '' 𝒬)
      (conditionalUpperRisk 𝓕 𝒬 t L ω) := by
  obtain ⟨B, hB⟩ := (finite_range L).bddAbove
  refine isLUB_csSup (hne.image _) ⟨B, ?_⟩
  rintro _ ⟨Q, hQ, rfl⟩
  have := (h𝒬 Q hQ).1
  have hm := condExp_mono (m := 𝓕 t) Integrable.of_finite (integrable_const B)
    (ae_of_all Q fun x ↦ hB ⟨x, rfl⟩)
  rw [condExp_const (𝓕.le t)] at hm
  exact (ae_iff_forall_of_singleton_ne_zero (fun x ↦ ((h𝒬 Q hQ).2 x).ne')).1 hm ω

omit [MeasurableSingletonClass Ω] in
/-- The upper conditional risk depends only on the current information atom. -/
theorem stronglyAdapted_conditionalUpperRisk (𝒬 : Set (Measure Ω)) (L : Ω → ℝ) :
    StronglyAdapted 𝓕 (fun t ↦ conditionalUpperRisk 𝓕 𝒬 t L) := by
  intro t
  let f (a : FiltrationAtom 𝓕 t) := conditionalUpperRisk 𝓕 𝒬 t L a.rep
  have he : conditionalUpperRisk 𝓕 𝒬 t L = fun ω ↦ f (atomOf 𝓕 t ω) := by
    funext ω
    refine congrArg (sSup : Set ℝ → ℝ) (Set.image_congr fun Q _ ↦ ?_)
    have hQ : StronglyMeasurable[𝓕 t] (Q[L | 𝓕 t]) := stronglyMeasurable_condExp
    exact (apply_eq_of_mem_atomOf hQ (FiltrationAtom.rep_mem _)).symm
  change StronglyMeasurable[𝓕 t] (conditionalUpperRisk 𝓕 𝒬 t L)
  rw [he]
  exact stronglyMeasurable_atomOf le_rfl f

include hne h𝒬

/-- At every node, the upper conditional risk obeys the coherence axioms. -/
theorem isCoherentRiskMeasure_conditionalUpperRisk {P : Measure Ω} (hP : ∀ x, P {x} ≠ 0)
    (t : ℕ) (ω : Ω) : IsCoherentRiskMeasure P (fun L ↦ conditionalUpperRisk 𝓕 𝒬 t L ω) := by
  classical
  let _ := Fintype.ofFinite Ω
  let atom := atomOf 𝓕 t ω
  let p (Q : Measure Ω) (x : Ω) : ℝ := Q[|atom.1].real {x}
  refine coherentRisk_of_isLUB_probabilityVectors hP (A := p '' 𝒬) ?_ fun L ↦ ?_
  · rintro _ ⟨Q, hQ, rfl⟩
    have := (h𝒬 Q hQ).1
    have := ProbabilityTheory.cond_isProbabilityMeasure
      (atom.measure_pos_of_pos_singletons (h𝒬 Q hQ).2).ne'
    exact ⟨fun _ ↦ measureReal_nonneg, (sum_measureReal_singleton Finset.univ).trans (by simp)⟩
  · rw [Set.image_image]
    have hL (Q : Measure Ω) (hQ : Q ∈ 𝒬) :
        (∑ x, p Q x * L x) = (Q[L | 𝓕 t]) ω := by
      have := (h𝒬 Q hQ).1
      have hpos := (atom.measure_pos_of_pos_singletons (h𝒬 Q hQ).2).ne'
      have := ProbabilityTheory.cond_isProbabilityMeasure hpos
      rw [condExp_eq_integral_condAtom Q L ω hpos, integral_fintype Integrable.of_finite]
      rfl
    rw [Set.image_congr hL]
    exact conditionalUpperRisk_isLUB hne h𝒬 t L ω

/-- **Time consistency.** Re-evaluate conditional capital at any later date and then again at
the earlier date. Stability under atomwise pasting makes the result equal to evaluating the
original loss directly at the earlier date. -/
theorem conditionalUpperRisk_tower (hstable : StableUnderPasting 𝓕 𝒬) (hst : s ≤ t)
    (L : Ω → ℝ) :
    conditionalUpperRisk 𝓕 𝒬 s (conditionalUpperRisk 𝓕 𝒬 t L) =
      conditionalUpperRisk 𝓕 𝒬 s L := by
  classical
  let V := conditionalUpperRisk 𝓕 𝒬 t L
  funext ω
  change conditionalUpperRisk 𝓕 𝒬 s V ω = conditionalUpperRisk 𝓕 𝒬 s L ω
  have hv := conditionalUpperRisk_isLUB (𝓕 := 𝓕) hne h𝒬 s V ω
  have hL := conditionalUpperRisk_isLUB (𝓕 := 𝓕) hne h𝒬 s L ω
  refine le_antisymm (hv.2 ?_) (hL.2 ?_)
  · rintro _ ⟨P, hP, rfl⟩
    have := (h𝒬 P hP).1
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hnear (a : FiltrationAtom 𝓕 t) :
        ∃ Q ∈ 𝒬, V a.rep - ε < (Q[L | 𝓕 t]) a.rep := by
      by_contra! h
      have hb := (conditionalUpperRisk_isLUB (𝓕 := 𝓕) hne h𝒬 t L a.rep).2
        (show V a.rep - ε ∈ upperBounds _ by rintro _ ⟨Q, hQ, rfl⟩; exact h Q hQ)
      linarith
    choose Q hQ hnear using hnear
    let R := pasteAt 𝓕 t P Q
    have hR : R ∈ 𝒬 := hstable t P hP Q hQ
    let k (x : Ω) := ((Q (atomOf 𝓕 t x))[L | 𝓕 t]) x
    have hk (x : Ω) : V x - ε ≤ k x := by
      let a := atomOf 𝓕 t x
      have h1 : V a.rep = V x :=
        apply_eq_of_mem_atomOf (stronglyAdapted_conditionalUpperRisk (𝓕 := 𝓕) 𝒬 L t)
          (FiltrationAtom.rep_mem _)
      have h2 : ((Q a)[L | 𝓕 t]) a.rep = k x :=
        apply_eq_of_mem_atomOf stronglyMeasurable_condExp (FiltrationAtom.rep_mem _)
      exact (h1 ▸ h2 ▸ hnear a).le
    have hmono := condExp_mono (m := 𝓕 s) Integrable.of_finite Integrable.of_finite
      (ae_of_all P hk)
    have hsub := condExp_sub (μ := P) (f := V) Integrable.of_finite
      (integrable_const ε) (𝓕 s)
    rw [condExp_const (𝓕.le s)] at hsub
    have hle := (ae_iff_forall_of_singleton_ne_zero (fun x ↦ ((h𝒬 P hP).2 x).ne')).1 hmono ω
    have hh := (ae_iff_forall_of_singleton_ne_zero (fun x ↦ ((h𝒬 P hP).2 x).ne')).1 hsub ω
    change (P[V - (fun _ ↦ ε) | 𝓕 s]) ω ≤ (P[k | 𝓕 s]) ω at hle
    rw [hh] at hle
    have he := condExp_pasteAt P Q (fun a ↦ (h𝒬 _ (hQ a)).1)
      (fun a ↦ (a.measure_pos_of_pos_singletons (h𝒬 _ (hQ a)).2).ne')
      L hst ω ((atomOf 𝓕 s ω).measure_pos_of_pos_singletons (h𝒬 P hP).2).ne'
    have hu := hL.1 ⟨R, hR, rfl⟩
    change (R[L | 𝓕 s]) ω = (P[k | 𝓕 s]) ω at he
    change (R[L | 𝓕 s]) ω ≤ conditionalUpperRisk 𝓕 𝒬 s L ω at hu
    rw [he] at hu
    exact sub_le_iff_le_add.mp (hle.trans hu)
  · rintro _ ⟨P, hP, rfl⟩
    have := (h𝒬 P hP).1
    have hmon := condExp_mono (m := 𝓕 s) Integrable.of_finite Integrable.of_finite
      (ae_of_all P fun x ↦
        (conditionalUpperRisk_isLUB (𝓕 := 𝓕) hne h𝒬 t L x).1 ⟨P, hP, rfl⟩)
    have htower := condExp_condExp_of_le (μ := P) (f := L) (𝓕.mono hst) (𝓕.le t)
    refine le_trans ?_ (hv.1 ⟨P, hP, rfl⟩)
    exact (ae_iff_forall_of_singleton_ne_zero (fun x ↦ ((h𝒬 P hP).2 x).ne')).1
      (htower.symm.trans_le hmon) ω

/-- **Converse on a finite tree with its full-support dual family.** At a trivial initial date,
if the family contains every full-support probability in the representing set of the initial
risk measure, time consistency forces stability under atomwise pasting. -/
theorem stableUnderPasting_of_tower_of_representingSet [Fintype Ω]
    (hzero : 𝓕 0 = ⊥) (ω₀ : Ω)
    (hrep : ∀ R : Measure Ω, IsProbabilityMeasure R → (∀ x, 0 < R {x}) →
      (fun x ↦ R.real {x}) ∈ representingSet (fun L ↦ conditionalUpperRisk 𝓕 𝒬 0 L ω₀) →
      R ∈ 𝒬)
    (htower : ∀ (t : ℕ) (L : Ω → ℝ),
      conditionalUpperRisk 𝓕 𝒬 0 (conditionalUpperRisk 𝓕 𝒬 t L) =
        conditionalUpperRisk 𝓕 𝒬 0 L) : StableUnderPasting 𝓕 𝒬 := by
  intro t P hP Q hQ
  have := (h𝒬 P hP).1
  have hprobs (a : FiltrationAtom 𝓕 t) := (h𝒬 _ (hQ a)).1
  have hpos (a : FiltrationAtom 𝓕 t) := (h𝒬 _ (hQ a)).2
  have ha (a : FiltrationAtom 𝓕 t) : Q a a.1 ≠ 0 :=
    (a.measure_pos_of_pos_singletons (hpos a)).ne'
  let R := pasteAt 𝓕 t P Q
  have hR : IsProbabilityMeasure R := isProbabilityMeasure_pasteAt P Q hprobs ha
  have hRpos := pasteAt_pos_singletons P (h𝒬 P hP).2 Q
    (fun a ↦ by let _ := hprobs a; infer_instance) hpos
  refine hrep R hR hRpos ⟨fun _ ↦ measureReal_nonneg,
    (sum_measureReal_singleton Finset.univ).trans (by simp), ?_⟩
  intro L hL
  let V := conditionalUpperRisk 𝓕 𝒬 t L
  have hbound : (∫ x, L x ∂R) ≤ conditionalUpperRisk 𝓕 𝒬 0 L ω₀ := calc
    _ = ∫ x, ((Q (atomOf 𝓕 t x))[L | 𝓕 t]) x ∂P := by
      simpa only [setIntegral_univ] using setIntegral_pasteAt P Q hprobs ha L
        (E := univ) MeasurableSet.univ
    _ ≤ ∫ x, V x ∂P :=
      integral_mono Integrable.of_finite Integrable.of_finite fun x ↦
        (conditionalUpperRisk_isLUB (𝓕 := 𝓕) hne h𝒬 t L x).1 ⟨_, hQ _, rfl⟩
    _ = (P[V | 𝓕 0]) ω₀ := by rw [hzero, condExp_bot]
    _ ≤ conditionalUpperRisk 𝓕 𝒬 0 V ω₀ :=
      (conditionalUpperRisk_isLUB (𝓕 := 𝓕) hne h𝒬 0 V ω₀).1 ⟨P, hP, rfl⟩
    _ = conditionalUpperRisk 𝓕 𝒬 0 L ω₀ := congrFun (htower t L) ω₀
  change conditionalUpperRisk 𝓕 𝒬 0 L ω₀ ≤ 0 at hL
  simpa only [integral_fintype Integrable.of_finite, smul_eq_mul] using hbound.trans hL

private theorem conditionalUpperRisk_sub_common (L U : Ω → ℝ) (ω : Ω) (a : ℝ)
    (ha : ∀ Q ∈ 𝒬, (Q[U | 𝓕 t]) ω = a) :
    conditionalUpperRisk 𝓕 𝒬 t (L - U) ω = conditionalUpperRisk 𝓕 𝒬 t L ω - a := by
  let A := (fun Q : Measure Ω ↦ (Q[L | 𝓕 t]) ω) '' 𝒬
  let e : ℝ ≃o ℝ := OrderIso.addRight (-a)
  have hcalc (Q) (hQ : Q ∈ 𝒬) : (Q[L - U | 𝓕 t]) ω = e ((Q[L | 𝓕 t]) ω) := by
    have := (h𝒬 Q hQ).1
    have hsub := condExp_sub (μ := Q) (f := L) (g := U) Integrable.of_finite Integrable.of_finite
      (𝓕 t)
    have hh := (ae_iff_forall_of_singleton_ne_zero (fun x ↦ ((h𝒬 Q hQ).2 x).ne')).1 hsub ω
    simpa only [Pi.sub_apply, ha Q hQ, e, OrderIso.addRight_apply, sub_eq_add_neg] using hh
  have heq : (fun Q : Measure Ω ↦ (Q[L - U | 𝓕 t]) ω) '' 𝒬 = e '' A := by
    dsimp only [A]
    rw [Set.image_image]
    exact Set.image_congr hcalc
  have hlub := conditionalUpperRisk_isLUB (𝓕 := 𝓕) hne h𝒬 t L ω
  change sSup _ = _
  rw [heq, ← e.map_csSup' (hne.image _) ⟨_, hlub.1⟩]
  simp [e, conditionalUpperRisk, sub_eq_add_neg]

/-- Under equivalent martingale pricing scenarios, the risk of the loss net of a strategy's
terminal gain is the risk of the loss less the gain realised at the current date. -/
theorem conditionalUpperRisk_netGain {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] {P : Measure Ω} {S φ : ℕ → Ω → F} {T : ℕ}
    (hEMM : ∀ Q ∈ 𝒬, IsEMM 𝓕 P S T Q) (ht : t ≤ T)
    (hpred : ∀ u < T, StronglyMeasurable[𝓕 u] (φ (u + 1)))
    (hbdd : ∃ K : ℝ, ∀ n ≤ T, ∀ ω, ‖φ n ω‖ ≤ K) (L : Ω → ℝ) :
    conditionalUpperRisk 𝓕 𝒬 t (L - martingaleTransform φ S T) =
      conditionalUpperRisk 𝓕 𝒬 t L - martingaleTransform φ S t := by
  funext ω
  refine conditionalUpperRisk_sub_common hne h𝒬 L _ ω _ fun Q hQ ↦ ?_
  obtain ⟨V, hV, hEq⟩ := (hEMM Q hQ).exists_martingale_gains_eq_through_horizon hpred hbdd
  rw [← hEq T le_rfl, ← hEq t ht]
  exact (ae_iff_forall_of_singleton_ne_zero (fun x ↦ ((h𝒬 Q hQ).2 x).ne')).1
    (hV.condExp_ae_eq ht) ω

/-- Under the pricing scenarios, the earlier capital for a loss net of a predictable hedge is
obtained by computing the capital at the later date, subtracting the gains realised there, and
applying the earlier conditional risk. -/
theorem conditionalUpperRisk_netGain_tower {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] {P : Measure Ω} {S φ : ℕ → Ω → F} {T : ℕ}
    (hEMM : ∀ Q ∈ 𝒬, IsEMM 𝓕 P S T Q) (hstable : StableUnderPasting 𝓕 𝒬)
    (hst : s ≤ t) (ht : t ≤ T) (hpred : ∀ u < T, StronglyMeasurable[𝓕 u] (φ (u + 1)))
    (hbdd : ∃ K : ℝ, ∀ n ≤ T, ∀ ω, ‖φ n ω‖ ≤ K) (L : Ω → ℝ) :
    conditionalUpperRisk 𝓕 𝒬 s (L - martingaleTransform φ S T) =
      conditionalUpperRisk 𝓕 𝒬 s
        (conditionalUpperRisk 𝓕 𝒬 t L - martingaleTransform φ S t) := by
  rw [← conditionalUpperRisk_netGain hne h𝒬 hEMM ht hpred hbdd L,
    conditionalUpperRisk_tower hne h𝒬 hstable hst]

/-- If every risk scenario prices the market, every zero-cost predictable terminal gain leaves
initial upper risk unchanged. The infimum of the risks after trading is that same capital. -/
theorem hedgedRisk_conditionalUpperRisk_eq {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] {P : Measure Ω} {S : ℕ → Ω → F} {T : ℕ}
    (hEMM : ∀ Q ∈ 𝒬, IsEMM 𝓕 P S T Q) (L : Ω → ℝ) (ω : Ω) :
    hedgedRisk (fun H ↦ conditionalUpperRisk 𝓕 𝒬 0 H ω) (tradedGainsSubmodule 𝓕 S T) L =
      conditionalUpperRisk 𝓕 𝒬 0 L ω := by
  have hvalues : ((fun g ↦ conditionalUpperRisk 𝓕 𝒬 0 (L - g) ω) ''
      (tradedGainsSubmodule 𝓕 S T : Set (Ω → ℝ))) = {conditionalUpperRisk 𝓕 𝒬 0 L ω} := by
    ext v
    constructor
    · rintro ⟨g, hg, rfl⟩
      obtain ⟨φ, hpred, hbdd, rfl⟩ := mem_tradedGainsSubmodule.mp hg
      have he := conditionalUpperRisk_netGain (t := 0) hne h𝒬 hEMM (Nat.zero_le T) hpred hbdd L
      rw [martingaleTransform_zero, sub_zero] at he
      exact mem_singleton_iff.mpr (congrFun he ω)
    · intro hv
      rw [mem_singleton_iff.mp hv]
      exact ⟨0, (tradedGainsSubmodule 𝓕 S T).zero_mem, by simp only [sub_zero]⟩
  rw [hedgedRisk, hvalues, csInf_singleton]

end ConditionalRisk

end MathFinLib.FiniteDynamicRisk
