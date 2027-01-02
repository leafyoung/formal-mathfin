/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Init
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Exact rational bounds for the logarithm

The certificate uses Mathlib's `Real.sum_range_sub_log_div_le` for the finite-series remainder.

## Main definitions

* `MathFinLib.rationalLogBounds`: rational endpoints from a finite odd-power series.

## Main results

* `MathFinLib.rationalLogBounds_spec`: the endpoints enclose the logarithm of a positive rational.

## Tags

logarithm, Taylor remainder, rational arithmetic, MSC 26D07
-/

@[expose] public section

namespace MathFinLib

/-- Accumulate the odd-power series and carry the first omitted power. The caller computes
`z₂ = z²` once and supplies it for the recurrence. -/
def rationalLogBounds.series (z z₂ : ℚ) : ℕ → ℚ × ℚ
  | 0 => (0, z)
  | n + 1 =>
    let (s, p) := rationalLogBounds.series z z₂ n
    (s + p / (2 * (n : ℚ) + 1), p * z₂)

/-- Exact rational endpoints around the `n`-term series for `log a`. The enclosure is
certified for `0 < a` by `rationalLogBounds_spec`. -/
def rationalLogBounds (n : ℕ) (a : ℚ) : ℚ × ℚ :=
  let z := (a - 1) / (a + 1)
  let z₂ := z ^ 2
  let (s, p) := rationalLogBounds.series z z₂ n
  let midpoint := 2 * s
  let radius := 2 * |p| / (1 - z₂)
  (midpoint - radius, midpoint + radius)

private theorem logSeries_eq (z : ℚ) (n : ℕ) :
    rationalLogBounds.series z (z ^ 2) n =
      (∑ i ∈ Finset.range n, z ^ (2 * i + 1) / (2 * (i : ℚ) + 1), z ^ (2 * n + 1)) := by
  induction n with
  | zero => simp [rationalLogBounds.series]
  | succ n ih =>
    rw [rationalLogBounds.series, ih, Finset.sum_range_succ]
    change (_, z ^ (2 * n + 1) * z ^ 2) = (_, z ^ (2 * (n + 1) + 1))
    rw [← pow_add, show 2 * n + 1 + 2 = 2 * (n + 1) + 1 by omega]

/-- The rational endpoints enclose the real logarithm of any positive rational `a`. -/
theorem rationalLogBounds_spec (n : ℕ) {a : ℚ} (ha : 0 < a) :
    (↑((rationalLogBounds n a).1) : ℝ) ≤ Real.log (a : ℝ) ∧
      Real.log (a : ℝ) ≤ ↑((rationalLogBounds n a).2) := by
  have haR : 0 < (a : ℝ) := by exact_mod_cast ha
  have hd : 0 < (a : ℝ) + 1 := by linarith
  let z : ℝ := ((a : ℝ) - 1) / ((a : ℝ) + 1)
  have hz : |z| < 1 := by
    rw [abs_lt]
    dsimp [z]
    exact ⟨(lt_div_iff₀ hd).2 (by linarith), (div_lt_iff₀ hd).2 (by linarith)⟩
  have hratio : (1 + z) / (1 - z) = (a : ℝ) := by
    apply (div_eq_iff (sub_ne_zero.mpr (abs_lt.mp hz).2.ne')).2
    dsimp [z]
    field_simp [hd.ne']
    ring
  have h := Real.sum_range_sub_log_div_le hz n
  rw [hratio, abs_le] at h
  rw [rationalLogBounds]
  dsimp only
  rw [logSeries_eq]
  dsimp only
  push_cast
  change 2 * (∑ i ∈ Finset.range n, z ^ (2 * i + 1) / (2 * (i : ℝ) + 1)) -
      2 * |z ^ (2 * n + 1)| / (1 - z ^ 2) ≤ Real.log (a : ℝ) ∧
      Real.log (a : ℝ) ≤ 2 * (∑ i ∈ Finset.range n, z ^ (2 * i + 1) / (2 * (i : ℝ) + 1)) +
        2 * |z ^ (2 * n + 1)| / (1 - z ^ 2)
  simp only [abs_pow, mul_div_assoc]
  constructor <;> linarith [h.1, h.2]

/-- Every truncation gives the exact logarithm at `1`. -/
@[simp] theorem rationalLogBounds_one (n : ℕ) : rationalLogBounds n 1 = (0, 0) := by
  unfold rationalLogBounds
  dsimp only
  rw [logSeries_eq]
  simp

example : rationalLogBounds 1 (1 / 2) = (-3 / 4, -7 / 12) := by
  norm_num [rationalLogBounds, rationalLogBounds.series, Prod.mk.injEq]

end MathFinLib
