/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Init
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Appending a last entry to a finite history

A history of `n + 1` states is a history of `n` states followed by one more. This file records that
splitting as a measurable equivalence and shows that it preserves product measures.

## Main definitions

* `snocEquiv`: `Fin.snoc` as a measurable equivalence.

## Main results

* `measurable_finInit`, `measurable_finSnoc`: dropping and appending a last entry are measurable.
* `map_finInit_map_snocEquiv`: appending a state and then dropping it leaves the law of the history.
* `measurePreserving_snocEquiv`: `n` independent draws from `μ` followed by one more are `n + 1`
  independent draws from `μ`.

## References

* [P. Billingsley, *Probability and Measure*][Billingsley1995], §18

## Tags

product measure, finite sequence, measurable equivalence, MSC 28A35, MSC 60A10
-/

@[expose] public section

open MeasureTheory

namespace MathFinLib

variable {Ω : Type*} [MeasurableSpace Ω]

theorem measurable_finInit (n : ℕ) : Measurable (Fin.init : (Fin (n + 1) → Ω) → Fin n → Ω) :=
  measurable_pi_iff.2 fun i ↦ measurable_pi_apply i.castSucc

variable (Ω) in
/-- Append the next state to a history. -/
def snocEquiv (n : ℕ) : (Fin n → Ω) × Ω ≃ᵐ (Fin (n + 1) → Ω) where
  toFun p := Fin.snoc p.1 p.2
  invFun ω := (Fin.init ω, ω (Fin.last n))
  left_inv p := by simp
  right_inv ω := Fin.snoc_init_self ω
  measurable_toFun := by
    convert (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Ω)
      (Fin.last n)).symm.measurable.comp measurable_swap using 1
    exact funext fun p ↦ (Fin.insertNth_last' _ _).symm
  measurable_invFun := (measurable_finInit n).prodMk (measurable_pi_apply _)

@[simp]
theorem snocEquiv_apply (n : ℕ) (p : (Fin n → Ω) × Ω) : snocEquiv Ω n p = Fin.snoc p.1 p.2 := rfl

theorem measurable_finSnoc {n : ℕ} (a : Fin n → Ω) :
    Measurable (fun w : Ω ↦ (Fin.snoc a w : Fin (n + 1) → Ω)) :=
  (snocEquiv Ω n).measurable.comp measurable_prodMk_left

/-- Appending a state and then dropping it leaves the law of the history. -/
theorem map_finInit_map_snocEquiv {n : ℕ} (μ : Measure ((Fin n → Ω) × Ω)) :
    (μ.map (snocEquiv Ω n)).map Fin.init = μ.fst := by
  rw [Measure.map_map (measurable_finInit n) (snocEquiv Ω n).measurable,
    show Fin.init ∘ snocEquiv Ω n = Prod.fst from funext fun p ↦ Fin.init_snoc _ _]
  rfl

/-- `n` independent draws from `μ` followed by one more are `n + 1` independent draws from `μ`. -/
theorem measurePreserving_snocEquiv (n : ℕ) (μ : Measure Ω) [SigmaFinite μ] :
    MeasurePreserving (snocEquiv Ω n) ((Measure.pi fun _ ↦ μ).prod μ) (Measure.pi fun _ ↦ μ) := by
  have h := ((measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) (Fin.last n)).symm _).comp
    (Measure.measurePreserving_swap (μ := Measure.pi fun _ : Fin n ↦ μ) (ν := μ))
  convert h using 1
  exact funext fun p ↦ (Fin.insertNth_last' _ _).symm

end MathFinLib
