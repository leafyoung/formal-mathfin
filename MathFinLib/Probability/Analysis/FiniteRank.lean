/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Init
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Families that are combinations of finitely many vectors

A family of vectors spans at most `n` dimensions exactly when its members are combinations of `n`
fixed vectors, which can then be taken in the span. In `L²` a combination can be read almost
everywhere.

## Main results

* `Module.exists_mem_span_eq_sum_of_rank_le`, `Module.rank_span_range_le_of_eq_sum`: the two
  directions.
* `MeasureTheory.Lp.eq_sum_smul_iff`: a finite combination in `L²`, almost everywhere.

## Tags

rank, linear span, finite-dimensional space, square integrable function, MSC 46E30
-/

@[expose] public section

open Set

namespace Module

/-- A family whose span has dimension at most `n` consists of combinations of `n` fixed vectors of
that span. -/
theorem exists_mem_span_eq_sum_of_rank_le {ι E : Type*} [AddCommGroup E] [Module ℝ E] {v : ι → E}
    {n : ℕ} (h : Module.rank ℝ (Submodule.span ℝ (range v)) ≤ n) :
    ∃ (e : Fin n → E) (c : Fin n → ι → ℝ), (∀ k, e k ∈ Submodule.span ℝ (range v)) ∧
      ∀ i, v i = ∑ k, c k i • e k := by
  have : FiniteDimensional ℝ (Submodule.span ℝ (range v)) :=
    Module.rank_lt_aleph0_iff.1 (h.trans_lt Cardinal.natCast_lt_aleph0)
  have hm : Module.finrank ℝ (Submodule.span ℝ (range v)) ≤ n := Module.finrank_le_of_rank_le h
  let b := Module.finBasis ℝ (Submodule.span ℝ (range v))
  let e : Fin n → Submodule.span ℝ (range v) := fun k ↦
    if hk : (k : ℕ) < Module.finrank ℝ (Submodule.span ℝ (range v)) then b ⟨k, hk⟩ else 0
  have he : Submodule.span ℝ (range e) = ⊤ := by
    rw [← top_le_iff, ← b.span_eq, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact Submodule.subset_span ⟨Fin.castLE hm k, dite_eq_left k.2⟩
  choose c hc using fun i ↦ (Submodule.mem_span_range_iff_exists_fun ℝ).1
    (he ▸ Submodule.mem_top : (⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩ :
      Submodule.span ℝ (range v)) ∈ Submodule.span ℝ (range e))
  refine ⟨fun k ↦ e k, fun k i ↦ c i k, fun k ↦ (e k).2, fun i ↦ ?_⟩
  simpa using congrArg Subtype.val (hc i).symm

/-- A family whose members are combinations of `n` fixed vectors spans at most `n` dimensions. -/
theorem rank_span_range_le_of_eq_sum {ι E : Type*} [AddCommGroup E] [Module ℝ E] {v : ι → E}
    {n : ℕ} {e : Fin n → E} {c : Fin n → ι → ℝ} (h : ∀ i, v i = ∑ k, c k i • e k) :
    Module.rank ℝ (Submodule.span ℝ (range v)) ≤ n := by
  have hle : Submodule.span ℝ (range v) ≤ Submodule.span ℝ (range e) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    exact (Submodule.mem_span_range_iff_exists_fun ℝ).2 ⟨fun k ↦ c k i, (h i).symm⟩
  have : FiniteDimensional ℝ (Submodule.span ℝ (range e)) :=
    FiniteDimensional.span_of_finite ℝ (finite_range e)
  have := Submodule.finiteDimensional_of_le hle
  rw [← Module.finrank_eq_rank]
  exact_mod_cast (Submodule.finrank_mono hle).trans
    ((finrank_range_le_card e).trans_eq (Fintype.card_fin n))

end Module

namespace MeasureTheory

/-- An element of `L²` is a combination of `n` others exactly when it is so almost everywhere. -/
theorem Lp.eq_sum_smul_iff {α : Type*} {mα : MeasurableSpace α} {ν : Measure α} {n : ℕ}
    (f : Lp ℝ 2 ν) (X : Fin n → Lp ℝ 2 ν) (c : Fin n → ℝ) :
    f = ∑ i, c i • X i ↔ f =ᵐ[ν] fun ω ↦ ∑ i, c i * X i ω := by
  have h : ⇑(∑ i, c i • X i) =ᵐ[ν] fun ω ↦ ∑ i, c i * X i ω := by
    refine (Lp.coeFn_finsetSum _ _).trans ?_
    filter_upwards [ae_all_iff.2 fun i ↦ Lp.coeFn_smul (c i) (X i)] with ω hω
    simp [hω, Finset.sum_apply]
  exact ⟨fun hf ↦ hf ▸ h, fun hf ↦ Lp.ext (hf.trans h.symm)⟩

end MeasureTheory
