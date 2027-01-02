/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Init
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Instances.NNReal.Lemmas

/-!
# Cauchy's exponential equation on the half line

A nonincreasing solution of `p (s + t) = p s * p t` on `[0, ∞)` which tends to `1` at `0` is an
exponential with a nonpositive rate.

## Main results

* `MathFinLib.exists_eq_exp_neg_mul_of_antitone`: such a `p` is `t ↦ exp (-r t)` for some `r ≥ 0`.

## References

* [S. Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], (2.2)

## Tags

Cauchy functional equation, exponential equation, survival function, memorylessness, MSC 39B22
-/

@[expose] public section

namespace MathFinLib

open Filter Topology Set
open scoped NNReal

/-- **Cauchy's exponential equation.** A nonincreasing `p` on `[0, ∞)` with
`p (s + t) = p s * p t` and `p t → 1` as `t ↓ 0` is `t ↦ exp (-r t)` for some `r ≥ 0`. -/
theorem exists_eq_exp_neg_mul_of_antitone {p : ℝ≥0 → ℝ} (hadd : ∀ s t, p (s + t) = p s * p t)
    (hanti : Antitone p) (h1 : Tendsto p (𝓝[>] 0) (𝓝 1)) :
    ∃ r : ℝ≥0, ∀ t, p t = Real.exp (-(r * t)) := by
  have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ≥0), 0 < p h := h1.eventually (lt_mem_nhds one_pos)
  obtain ⟨h₀, hh₀⟩ := hev.exists
  have h0 : p 0 = 1 := by
    have h := hadd h₀ 0
    rw [add_zero] at h
    exact (mul_eq_left₀ hh₀.ne').1 h.symm
  have hpow (n : ℕ) (t : ℝ≥0) : p (n * t) = p t ^ n := by
    induction n with
    | zero => simp [h0]
    | succ n ih => rw [Nat.cast_succ, add_one_mul, hadd, ih, pow_succ]
  have hpos (t : ℝ≥0) : 0 < p t := by
    obtain ⟨u, hu, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' one_pos).1 hev
    obtain ⟨n, hn⟩ := exists_nat_gt (t / u)
    have hn0 : (0 : ℝ≥0) < n := (zero_le).trans_lt hn
    rcases eq_zero_or_pos t with rfl | ht
    · rw [h0]; exact one_pos
    · have h2 : 0 < p (t / n) :=
        hsub ⟨div_pos ht hn0, (div_lt_comm₀ hn0 hu).2 hn⟩
      rw [← mul_div_cancel₀ t hn0.ne', hpow]
      exact pow_pos h2 n
  set L : ℝ≥0 → ℝ := fun t ↦ -Real.log (p t) with hL
  have hmono : Monotone L := fun s t hst ↦
    neg_le_neg (Real.log_le_log (hpos t) (hanti hst))
  have hmul (n : ℕ) (t : ℝ≥0) : L (n * t) = n * L t := by
    simp only [hL, hpow, Real.log_pow, mul_neg]
  have hL1 : 0 ≤ L 1 := by
    have h := hmono (zero_le (a := (1 : ℝ≥0)))
    rwa [show L 0 = 0 by simp [hL, h0]] at h
  refine ⟨⟨L 1, hL1⟩, fun t ↦ ?_⟩
  have hbound (n : ℕ) : n * |L t - L 1 * t| ≤ L 1 := by
    have hlo := hmono (Nat.floor_le (zero_le (a := (n : ℝ≥0) * t)))
    have hhi := hmono (Nat.lt_floor_add_one ((n : ℝ≥0) * t)).le
    have hlo' : ((⌊(n : ℝ≥0) * t⌋₊ : ℕ) : ℝ) ≤ n * t := mod_cast Nat.floor_le (zero_le)
    have hhi' : (n * t : ℝ) ≤ (⌊(n : ℝ≥0) * t⌋₊ : ℕ) + 1 :=
      mod_cast (Nat.lt_floor_add_one ((n : ℝ≥0) * t)).le
    have e1 := hmul ⌊(n : ℝ≥0) * t⌋₊ 1
    have e2 := hmul (⌊(n : ℝ≥0) * t⌋₊ + 1) 1
    rw [mul_one] at e1 e2
    push_cast at e2
    rw [e1, hmul] at hlo
    rw [e2, hmul] at hhi
    rw [← Nat.abs_cast n, ← abs_mul, abs_le]
    constructor <;> nlinarith
  have hzero : L t = L 1 * t := by
    by_contra hne
    obtain ⟨n, hn⟩ := exists_nat_gt (L 1 / |L t - L 1 * t|)
    exact ((div_lt_iff₀ (abs_pos.2 (sub_ne_zero.2 hne))).1 hn).not_ge (hbound n)
  change p t = Real.exp (-(L 1 * t))
  rw [← hzero, hL, neg_neg, Real.exp_log (hpos t)]

end MathFinLib
