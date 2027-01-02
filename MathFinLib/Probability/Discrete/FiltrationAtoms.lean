/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Init
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Process.Adapted

/-!
# The atoms of a filtration on a countable or finite space

On a finite probability space a filtration is a tree: its nodes at date `t` are the atoms of
`𝓕 t`. An adapted process is constant on each of them, a function of the node is known at the date
of the node, and the conditional expectation is the average over the atom.

## Main definitions

* `MathFinLib.FiltrationAtom`, `MathFinLib.atomOf`, `MathFinLib.FiltrationAtom.rep`.
* `MathFinLib.FiltrationAtom.parent`, `MathFinLib.FiltrationAtom.Child`.

## Main results

* `MathFinLib.apply_eq_of_mem_atomOf`: adapted values are constant on atoms.
* `MathFinLib.stronglyMeasurable_atomOf`: functions of the node are adapted.
* `MathFinLib.FiltrationAtom.pairwise_disjoint`: distinct nodes at one date are disjoint.
* `MathFinLib.ae_eq_iff_eq_of_pos_atoms` upgrades almost-sure equality between two observable
  functions to pointwise equality when each atom has positive mass.
* `MathFinLib.measureReal_atomOf_mul_condExp`: conditional expectation as an average.

## References

* [D. Williams, *Probability with Martingales*][Williams1991], §9 (conditional expectation).

## Tags

filtration, atom, event tree, finite probability space, conditional expectation, MSC 60G05,
MSC 60A10
-/

@[expose] public section

open MeasureTheory Set

namespace MathFinLib

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ℕ mΩ} {s t : ℕ} {ω ω' : Ω}

/-- The atoms of `𝓕 t`: the smallest sets of the information at `t`. -/
abbrev FiltrationAtom (𝓕 : Filtration ℕ mΩ) (t : ℕ) : Type _ :=
  Set.range fun ω : Ω ↦ @measurableAtom Ω (𝓕 t) ω

/-- The atom of `𝓕 t` that holds the state `ω`. -/
def atomOf (𝓕 : Filtration ℕ mΩ) (t : ℕ) (ω : Ω) : FiltrationAtom 𝓕 t :=
  ⟨_, ω, rfl⟩

variable {𝓕 : Filtration ℕ mΩ} {s t : ℕ} {ω ω' : Ω}

theorem mem_atomOf : ω ∈ (atomOf 𝓕 t ω).1 := @mem_measurableAtom_self Ω (𝓕 t) ω

/-- A state of the atom. -/
noncomputable def FiltrationAtom.rep (a : FiltrationAtom 𝓕 t) : Ω := a.2.choose

theorem atomOf_rep (a : FiltrationAtom 𝓕 t) : atomOf 𝓕 t (a.rep) = a :=
  Subtype.ext a.2.choose_spec

/-- Distinct nodes have distinct chosen representatives. -/
theorem FiltrationAtom.rep_injective : Function.Injective (FiltrationAtom.rep (𝓕 := 𝓕) (t := t)) :=
  (show Function.LeftInverse (atomOf 𝓕 t) FiltrationAtom.rep from atomOf_rep).injective

theorem FiltrationAtom.rep_mem (a : FiltrationAtom 𝓕 t) : a.rep ∈ a.1 := by
  have h := mem_atomOf (𝓕 := 𝓕) (t := t) (ω := a.rep)
  rwa [atomOf_rep] at h

/-- A measure charging every singleton charges each node. -/
theorem FiltrationAtom.measure_pos_of_pos_singletons (a : FiltrationAtom 𝓕 t) {P : Measure Ω}
    (hP : ∀ ω, 0 < P {ω}) : 0 < P a.1 :=
  (hP a.rep).trans_le (measure_mono (singleton_subset_iff.2 a.rep_mem))

/-- A state of the atom of `ω` has the same atom. -/
theorem atomOf_eq_of_mem (h : ω' ∈ (atomOf 𝓕 t ω).1) :
    atomOf 𝓕 t ω' = atomOf 𝓕 t ω :=
  Subtype.ext (@measurableAtom_eq_of_mem Ω (𝓕 t) ω' ω h)

/-- A process known at `t` is constant on the atoms of `𝓕 t`. -/
theorem apply_eq_of_mem_atomOf {E : Type*} [TopologicalSpace E] [T1Space E]
    [TopologicalSpace.PseudoMetrizableSpace E] {f : Ω → E}
    (hf : StronglyMeasurable[𝓕 t] f) (h : ω' ∈ (atomOf 𝓕 t ω).1) : f ω' = f ω := by
  let _ : MeasurableSpace E := borel E
  let _ : BorelSpace E := ⟨rfl⟩
  exact @mem_of_mem_measurableAtom Ω (𝓕 t) ω ω' h (f ⁻¹' {f ω})
    (hf.measurable (measurableSet_singleton _)) rfl

/-- An adapted process takes at the chosen state of an atom its value on the atom. -/
theorem apply_rep {E : Type*} [TopologicalSpace E] [T1Space E]
    [TopologicalSpace.PseudoMetrizableSpace E] {f : ℕ → Ω → E}
    (hf : StronglyAdapted 𝓕 f) (t : ℕ) (ω : Ω) : f t ((atomOf 𝓕 t ω).rep) = f t ω :=
  apply_eq_of_mem_atomOf (hf t) (FiltrationAtom.rep_mem _)

/-- Membership in an atom. -/
theorem mem_iff_atomOf_eq (a : FiltrationAtom 𝓕 t) : ω ∈ a.1 ↔ atomOf 𝓕 t ω = a := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ mem_atomOf⟩
  rw [← atomOf_rep a] at h ⊢
  exact atomOf_eq_of_mem h

/-- Distinct atoms of the information at one date are disjoint. -/
theorem FiltrationAtom.pairwise_disjoint :
    Pairwise (Function.onFun Disjoint (Subtype.val : FiltrationAtom 𝓕 t → Set Ω)) := by
  intro a b hab
  refine Set.disjoint_left.mpr fun ω ha hb ↦ hab ?_
  exact ((mem_iff_atomOf_eq a).mp ha).symm.trans ((mem_iff_atomOf_eq b).mp hb)

/-- An earlier atom is constant on a later one. -/
theorem atomOf_eq_of_mem_of_le [Countable Ω] (hst : s ≤ t)
    (h : ω' ∈ (atomOf 𝓕 t ω).1) : atomOf 𝓕 s ω' = atomOf 𝓕 s ω :=
  atomOf_eq_of_mem <| @mem_of_mem_measurableAtom Ω (𝓕 t) ω ω' h _
    (𝓕.mono hst _ (@MeasurableSet.measurableAtom_of_countable Ω (𝓕 s) _ _)) mem_atomOf

/-- Each later node is contained in the earlier node of the same outcome. -/
theorem atomOf_subset_of_le [Countable Ω] (hst : s ≤ t) :
    (atomOf 𝓕 t ω).1 ⊆ (atomOf 𝓕 s ω).1 :=
  fun _ h ↦ (mem_iff_atomOf_eq _).2 (atomOf_eq_of_mem_of_le hst h)

/-- Two functions of the information at `t` agree everywhere if they agree almost surely
and each node at `t` has positive mass. Each node contains a state where the equality holds. -/
theorem ae_eq_iff_eq_of_pos_atoms {E : Type*} [TopologicalSpace E] [T1Space E]
    [TopologicalSpace.PseudoMetrizableSpace E] {P : Measure Ω} {f g : Ω → E}
    (hP : ∀ a : FiltrationAtom 𝓕 t, 0 < P a.1)
    (hf : StronglyMeasurable[𝓕 t] f) (hg : StronglyMeasurable[𝓕 t] g) :
    f =ᵐ[P] g ↔ f = g := by
  refine ⟨fun h ↦ funext fun ω ↦ ?_, Filter.EventuallyEq.of_eq⟩
  obtain ⟨x, hx, he⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (hP (atomOf 𝓕 t ω)).ne' (ae_restrict_of_ae h)
  exact (apply_eq_of_mem_atomOf hf hx).symm.trans (he.trans (apply_eq_of_mem_atomOf hg hx))

/-- The earlier atom of a state chosen in a later atom. -/
theorem atomOf_rep_atomOf [Countable Ω] (hst : s ≤ t) :
    atomOf 𝓕 s ((atomOf 𝓕 t ω).rep) = atomOf 𝓕 s ω :=
  atomOf_eq_of_mem_of_le hst (FiltrationAtom.rep_mem _)

/-- The node at date `t` containing this date-`t + 1` node. -/
noncomputable def FiltrationAtom.parent (a : FiltrationAtom 𝓕 (t + 1)) : FiltrationAtom 𝓕 t :=
  atomOf 𝓕 t a.rep

/-- The next-date nodes contained in this node. -/
abbrev FiltrationAtom.Child (a : FiltrationAtom 𝓕 t) : Type _ :=
  {b : FiltrationAtom 𝓕 (t + 1) // b.parent = a}

@[simp]
theorem FiltrationAtom.parent_atomOf [Countable Ω] :
    (atomOf 𝓕 (t + 1) ω).parent = atomOf 𝓕 t ω :=
  atomOf_rep_atomOf (Nat.le_succ t)

/-- The next-date node of `ω`, viewed as a child of its current node. -/
noncomputable def childOf [Countable Ω] (𝓕 : Filtration ℕ mΩ) (t : ℕ) (ω : Ω) :
    (atomOf 𝓕 t ω).Child :=
  ⟨atomOf 𝓕 (t + 1) ω, FiltrationAtom.parent_atomOf⟩

/-- On a finite space the conditional expectation is the average over the atom. -/
theorem measureReal_atomOf_mul_condExp [Finite Ω] [MeasurableSingletonClass Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (Y : Ω → ℝ) (t : ℕ) (ω : Ω) :
    P.real (atomOf 𝓕 t ω).1 * (P[Y | 𝓕 t]) ω = ∫ x in (atomOf 𝓕 t ω).1, Y x ∂P := by
  have ha : MeasurableSet[𝓕 t] (atomOf 𝓕 t ω).1 :=
    @MeasurableSet.measurableAtom_of_countable Ω (𝓕 t) _ _
  rw [← setIntegral_condExp (𝓕.le t) Integrable.of_finite ha, ← smul_eq_mul,
    ← setIntegral_const]
  exact setIntegral_congr_fun (𝓕.le _ _ ha) fun x hx ↦
    (apply_eq_of_mem_atomOf stronglyMeasurable_condExp hx).symm

/-- A function of the atom at `s` is known at every later date. -/
theorem stronglyMeasurable_atomOf [Finite Ω] {E : Type*} [TopologicalSpace E] (h : s ≤ t)
    (F : FiltrationAtom 𝓕 s → E) : StronglyMeasurable[𝓕 t] fun ω ↦ F (atomOf 𝓕 s ω) := by
  refine StronglyMeasurable.mono ?_ (𝓕.mono h)
  have : Finite (FiltrationAtom 𝓕 s) := (Set.finite_range _).to_subtype
  let _ : MeasurableSpace (FiltrationAtom 𝓕 s) := ⊤
  have hm : @Measurable Ω (FiltrationAtom 𝓕 s) (𝓕 s) ⊤ (atomOf 𝓕 s) := by
    let _ := 𝓕 s
    refine measurable_to_countable' fun a ↦ ?_
    have : atomOf 𝓕 s ⁻¹' {a} = @measurableAtom Ω (𝓕 s) (a.rep) := by
      ext ω
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have hω := mem_atomOf (𝓕 := 𝓕) (t := s) (ω := ω)
        rwa [mem_singleton_iff.1 h, ← atomOf_rep a] at hω
      · exact (atomOf_eq_of_mem h).trans (atomOf_rep a)
    rw [this]
    exact .measurableAtom_of_countable _
  exact (StronglyMeasurable.of_discrete (f := F)).comp_measurable hm

end MathFinLib
