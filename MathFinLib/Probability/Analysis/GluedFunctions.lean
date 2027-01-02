/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye, axknxla
-/
module

public import MathFinLib.Init
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Functions joined at points of the line

`glue x P k` joins the pieces `P 0, …, P k` at the points `x 0, …, x (k-1)`. If adjacent pieces
agree at the point they share, the joined function is continuous when the pieces are. If their
derivatives agree there too, it is differentiable, and its derivative is the join of the
derivatives. The case of two pieces is `hasDerivAt_of_halfLines`.

## Main definitions

* `glue`: the pieces `P 0, …, P k` joined at the points `x 0, …, x (k-1)`.

## Main results

* `hasDerivAt_of_halfLines`: the derivative of a function made of two pieces.
* `continuous_glue`: continuity of the joined function.
* `hasDerivAt_glue`: the derivative of the joined function.

## Tags

piecewise function, gluing, one-sided derivatives, splines, MSC 26A24, MSC 26A15
-/

@[expose] public section

namespace MathFinLib

open Set

/-- A function which agrees with `f₁` on the right of `L` and with `f₂` on the left of `L` has the
derivative `d` at `x`, if `f₁` has it when `L ≤ x` and `f₂` has it when `x ≤ L`. -/
theorem hasDerivAt_of_halfLines {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f f₁ f₂ : ℝ → E} {d : E} {x L : ℝ} (h₁ : ∀ z, L ≤ z → f z = f₁ z)
    (h₂ : ∀ z, z ≤ L → f z = f₂ z) (hd₁ : L ≤ x → HasDerivAt f₁ d x)
    (hd₂ : x ≤ L → HasDerivAt f₂ d x) : HasDerivAt f d x := by
  rcases lt_trichotomy x L with h | rfl | h
  · refine (hd₂ h.le).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with z hz using h₂ z (le_of_lt hz)
  · rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := x)]
    exact ((hd₂ le_rfl).hasDerivWithinAt.congr h₂ (h₂ x le_rfl)).union
      ((hd₁ le_rfl).hasDerivWithinAt.congr h₁ (h₁ x le_rfl))
  · refine (hd₁ h.le).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with z hz using h₁ z (le_of_lt hz)

/-- The functions `P 0, …, P k` joined at the points `x 0, …, x (k-1)`: `P 0` up to `x 0`, then
`P (j+1)` between `x j` and `x (j+1)`, and `P k` beyond `x (k-1)`. -/
noncomputable def glue (x : ℕ → ℝ) (P : ℕ → ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, t => P 0 t
  | k + 1, t => if t ≤ x k then glue x P k t else P (k + 1) t

/-- Up to the point `x k`, adding the piece `P (k+1)` changes nothing. -/
theorem glue_succ_of_le {x : ℕ → ℝ} {P : ℕ → ℝ → ℝ} {k : ℕ} {t : ℝ} (ht : t ≤ x k) :
    glue x P (k + 1) t = glue x P k t :=
  ite_eq_left ht

/-- At the last of increasing points the join of `P 0, …, P k` is the piece `P k`. -/
theorem glue_node {x : ℕ → ℝ} {P : ℕ → ℝ → ℝ} {k : ℕ}
    (hx : ∀ j < k, x j < x (j + 1)) : glue x P k (x k) = P k (x k) := by
  cases k with
  | zero => rfl
  | succ k => exact ite_eq_right (not_le.2 (hx k k.lt_succ_self))

/-- From the point `x k` on, the join of `P 0, …, P (k+1)` is the piece `P (k+1)`, if the points
increase and the last two pieces agree at `x k`. -/
theorem glue_succ_of_ge {x : ℕ → ℝ} {P : ℕ → ℝ → ℝ} {k : ℕ} {t : ℝ}
    (hx : ∀ j < k, x j < x (j + 1)) (hP : P k (x k) = P (k + 1) (x k)) (ht : x k ≤ t) :
    glue x P (k + 1) t = P (k + 1) t := by
  rcases ht.eq_or_lt with rfl | ht
  · rw [glue_succ_of_le le_rfl, glue_node hx, hP]
  · exact ite_eq_right (not_le.2 ht)

/-- Continuous pieces which agree at the increasing points they share join to a continuous
function. -/
theorem continuous_glue {x : ℕ → ℝ} {P : ℕ → ℝ → ℝ} (hc : ∀ j, Continuous (P j)) :
    ∀ {k : ℕ}, (∀ j, j + 1 < k → x j < x (j + 1)) →
      (∀ j < k, P j (x j) = P (j + 1) (x j)) → Continuous (glue x P k)
  | 0, _, _ => hc 0
  | k + 1, hx, hP => by
    refine Continuous.if_le (continuous_glue hc (fun j hj ↦ hx j (by omega))
      fun j hj ↦ hP j (by omega)) (hc (k + 1)) continuous_id continuous_const ?_
    rintro t rfl
    rw [glue_node fun j hj ↦ hx j (by omega), hP k k.lt_succ_self]

/-- Differentiable pieces whose values and derivatives agree at the increasing points they share
join to a differentiable function, whose derivative is the join of the derivatives. -/
theorem hasDerivAt_glue {x : ℕ → ℝ} {P : ℕ → ℝ → ℝ} (hd : ∀ j, Differentiable ℝ (P j))
    (t : ℝ) : ∀ {k : ℕ}, (∀ j, j + 1 < k → x j < x (j + 1)) →
      (∀ j < k, P j (x j) = P (j + 1) (x j)) →
      (∀ j < k, deriv (P j) (x j) = deriv (P (j + 1)) (x j)) →
      HasDerivAt (glue x P k) (glue x (fun j ↦ deriv (P j)) k t) t
  | 0, _, _, _ => (hd 0 t).hasDerivAt
  | k + 1, hx, hP, hP' => by
    have hx' : ∀ j < k, x j < x (j + 1) := fun j hj ↦ hx j (by omega)
    refine hasDerivAt_of_halfLines (L := x k) (f₁ := P (k + 1)) (f₂ := glue x P k)
      (fun z hz ↦ glue_succ_of_ge hx' (hP k k.lt_succ_self) hz)
      (fun z hz ↦ glue_succ_of_le hz) (fun h ↦ ?_) fun h ↦ ?_
    · rw [glue_succ_of_ge hx' (hP' k k.lt_succ_self) h]
      exact (hd (k + 1) t).hasDerivAt
    · rw [glue_succ_of_le h]
      exact hasDerivAt_glue hd t (fun j hj ↦ hx j (by omega)) (fun j hj ↦ hP j (by omega))
        fun j hj ↦ hP' j (by omega)

end MathFinLib
