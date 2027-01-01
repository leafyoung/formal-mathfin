/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib

/-!
# The gain of following a leading asset depends on the order of the moves

Two prices move along straight lines, first by `u` over `[0, 1]` and then by `v` over `[1, 2]`. A
trader holds, at each time, as many units of asset `1` as asset `0` has risen since time `0`. With
zero interest his gain is `∫₀² (X⁰ₛ - X⁰₀) dX¹ₛ`, which is the coordinate of the signature at the
word `0 1`. Chen's identity and the signature of a linear path give it:

  `u₀ u₁ / 2 + u₀ v₁ + v₀ v₁ / 2`.

The only term with both moves is `u₀ v₁`, the rise of the leader in the first period times the rise
of the follower in the second. Let asset `0` rise by `10` and asset `1` by `5`, one after the other.
If asset `0` moves first, the gain is `50`. If asset `1` moves first, it is `0`. The prices at time
`2` are the same in both cases, so the gain is not a function of the total moves.

The second level of the signature collects the four words in the two assets. It is
`u² / 2 + u v + v² / 2` in the tensor algebra, where `u v` and `v u` can differ.

The moves are illustrative numbers. The path is deterministic, and there are no costs of trading.

## Tags

signature, iterated integral, lead-lag, trading gain, worked example, MSC 60L10, MSC 91G10
-/

@[expose] public section

namespace MathFinLib.Examples.LeadLagGain

open MathFinLib Set intervalIntegral
open scoped Interval

/-- The prices which move by `u` over `[0, 1]` and then by `v` over `[1, 2]`, from `0`. -/
noncomputable def twoMoves (u v : Fin 2 → ℝ) : ℝ → Fin 2 → ℝ :=
  pathConcat (fun s ↦ s • u) (fun s ↦ s • v) 1

private lemma absolutelyContinuousOnInterval_line (v : Fin 2 → ℝ) (a b : ℝ) (i : Fin 2) :
    AbsolutelyContinuousOnInterval (fun s : ℝ ↦ (s • v) i) a b :=
  (ContDiff.contDiffOn (by simp only [Pi.smul_apply, smul_eq_mul]; fun_prop)
    ).absolutelyContinuousOnInterval

/-- The gain is a coordinate of the signature of the prices. -/
theorem gain_eq_iteratedIntegral (u v : Fin 2 → ℝ) :
    ∫ s in (0 : ℝ)..2, (twoMoves u v s 0 - twoMoves u v 0 0) * deriv (twoMoves u v · 1) s
      = iteratedIntegral (twoMoves u v) 0 [0, 1] 2 := by
  rw [← List.singleton_append, iteratedIntegral_concat]
  refine integral_congr fun s hs ↦ ?_
  have h := absolutelyContinuousOnInterval_pathConcat zero_le_one one_le_two
    (absolutelyContinuousOnInterval_line u 0 1) (absolutelyContinuousOnInterval_line v 1 2) 0
  simp only [iteratedIntegral_singleton (h.mono (uIcc_subset_uIcc_left hs)), twoMoves]

/-- The gain in terms of the two moves. -/
theorem gain_eq (u v : Fin 2 → ℝ) :
    ∫ s in (0 : ℝ)..2, (twoMoves u v s 0 - twoMoves u v 0 0) * deriv (twoMoves u v · 1) s
      = u 0 * u 1 / 2 + u 0 * v 1 + v 0 * v 1 / 2 := by
  have hd (w : Fin 2 → ℝ) (a b : ℝ) (i : Fin 2) :
      ∀ᵐ s : ℝ, s ∈ Ι a b → deriv (fun r : ℝ ↦ (r • w) i) s = w i :=
    .of_forall fun s _ ↦ by simp
  rw [gain_eq_iteratedIntegral, twoMoves, iteratedIntegral_pathConcat zero_le_one one_le_two
    (absolutelyContinuousOnInterval_line u 0 1) (absolutelyContinuousOnInterval_line v 1 2)]
  simp only [iteratedIntegral_of_deriv_eq_const (hd u 0 1) _ 1 right_mem_uIcc,
    iteratedIntegral_of_deriv_eq_const (hd v 1 2) _ 2 right_mem_uIcc]
  norm_num [Finset.sum_range_succ]
  ring

/-- **The second level of the signature of the two moves**, by Chen's identity. -/
theorem signatureLevel_two (u v : Fin 2 → ℝ) :
    signatureLevel (twoMoves u v) 0 2 2
      = (2 : ℝ)⁻¹ • TensorAlgebra.ι ℝ u ^ 2 + TensorAlgebra.ι ℝ u * TensorAlgebra.ι ℝ v
        + (2 : ℝ)⁻¹ • TensorAlgebra.ι ℝ v ^ 2 := by
  have h1 (n : ℕ) : signatureLevel (fun s : ℝ ↦ s • u) 0 1 n
      = (n.factorial : ℝ)⁻¹ • TensorAlgebra.ι ℝ u ^ n := by
    rw [signatureLevel_linear u fun s _ ↦ by simp]
    simp
  have h2 (n : ℕ) : signatureLevel (fun s : ℝ ↦ s • v) 1 2 n
      = (n.factorial : ℝ)⁻¹ • TensorAlgebra.ι ℝ v ^ n := by
    rw [signatureLevel_linear v fun s _ ↦ by rw [← add_smul, add_sub_cancel],
      ← sub_smul, show (2 : ℝ) - 1 = 1 by norm_num, one_smul]
  rw [twoMoves, signatureLevel_pathConcat zero_le_one one_le_two
    (absolutelyContinuousOnInterval_line u 0 1) (absolutelyContinuousOnInterval_line v 1 2)]
  simp only [h1, h2, Finset.Nat.antidiagonal_succ, Finset.Nat.antidiagonal_zero]
  simp
  abel

/-- The leader rises by `10`, then the follower by `5`: the gain is `50`. -/
theorem gain_leader_first :
    ∫ s in (0 : ℝ)..2, (twoMoves ![10, 0] ![0, 5] s 0 - twoMoves ![10, 0] ![0, 5] 0 0)
      * deriv (twoMoves ![10, 0] ![0, 5] · 1) s = 50 := by
  norm_num [gain_eq]

/-- With the same two moves in the other order the gain is `0`. -/
theorem gain_follower_first :
    ∫ s in (0 : ℝ)..2, (twoMoves ![0, 5] ![10, 0] s 0 - twoMoves ![0, 5] ![10, 0] 0 0)
      * deriv (twoMoves ![0, 5] ![10, 0] · 1) s = 0 := by
  norm_num [gain_eq]

/-- Both orders end at the same prices. -/
theorem twoMoves_end : twoMoves ![10, 0] ![0, 5] 2 = twoMoves ![0, 5] ![10, 0] 2 := by
  ext i
  fin_cases i <;> norm_num [twoMoves, pathConcat]

end MathFinLib.Examples.LeadLagGain
