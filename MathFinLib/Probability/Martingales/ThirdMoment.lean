/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Discrete.DiscreteItoPolynomial
public import MathFinLib.Probability.Martingales.MartingaleSetIntegral

/-!
# Third moments of a martingale increment

In the cubing identity for a price martingale, the predictable factor times the increment has
mean zero. The second-order term need not vanish: the current price can be related to the
conditional variance of the next increment. Third moments of increments alone therefore do not
in general determine the change in the third moment of the price.

## Main results

* `integral_cube_sub_cube_of_martingale`: the one-step moment identity for a martingale bounded
  at the current date, with the second- and third-order terms integrable.

## References

* [Y. F. Saporito, *Stochastic Processes*][Saporito], Ch. 7

## Tags

martingale, third moment, discrete Itô formula, MSC 60G42, MSC 60H05
-/

@[expose] public section

open MeasureTheory

namespace MathFinLib

/-- The first-order term in the discrete cubing identity has zero expectation for a martingale
with bounded current value. This leaves the level times the squared increment and the cubed
increment. -/
theorem integral_cube_sub_cube_of_martingale {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {F : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ}
    (hX : Martingale X F P) {k : ℕ} {K : ℝ} (hK : ∀ ω, |X k ω| ≤ K)
    (hCube : Integrable (fun ω ↦ (X (k + 1) ω - X k ω) ^ 3) P) :
    (∫ ω, X (k + 1) ω ^ 3 - X k ω ^ 3 ∂P) =
      3 * (∫ ω, X k ω * (X (k + 1) ω - X k ω) ^ 2 ∂P) +
        ∫ ω, (X (k + 1) ω - X k ω) ^ 3 ∂P := by
  have hm (n : ℕ) : StronglyMeasurable (X n) := (hX.1 n).mono (F.le n)
  have hVar : Integrable (fun ω ↦ X k ω * (X (k + 1) ω - X k ω) ^ 2) P := by
    refine (((integrable_const (1 : ℝ)).add hCube.abs).const_mul K).mono'
      ((hm k).mul (((hm (k + 1)).sub (hm k)).pow 2)).aestronglyMeasurable ?_
    refine ae_of_all _ fun ω ↦ ?_
    let d := X (k + 1) ω - X k ω
    change ‖X k ω * d ^ 2‖ ≤ K * (1 + |d ^ 3|)
    have hd : d ^ 2 ≤ 1 + |d ^ 3| := by
      rw [abs_pow, ← sq_abs d]
      by_cases h : |d| ≤ 1
      · have h2 := pow_le_pow_left₀ (abs_nonneg d) h 2
        nlinarith [pow_nonneg (abs_nonneg d) 3]
      · have h1 : 1 ≤ |d| := le_of_not_ge h
        have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg |d|)
        rw [mul_one, ← pow_succ] at h2
        change |d| ^ 2 ≤ |d| ^ 3 at h2
        exact h2.trans (le_add_of_nonneg_left zero_le_one)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg d)]
    exact (mul_le_mul_of_nonneg_right (hK ω) (sq_nonneg d)).trans
      (mul_le_mul_of_nonneg_left hd ((abs_nonneg _).trans (hK ω)))
  have hbound (ω : Ω) : |X k ω ^ 2| ≤ K ^ 2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hK ω) _
  obtain ⟨hlinear, hmean⟩ := integral_mul_sub_condExp_eq_zero (F.le k)
    ((hX.1 k).pow 2) hbound (hX.integrable (k + 1))
    (hX.condExp_ae_eq (Nat.le_succ k)).symm
  have hstep (ω : Ω) : X (k + 1) ω ^ 3 - X k ω ^ 3 =
      3 * (X k ω ^ 2 * (X (k + 1) ω - X k ω)) +
      3 * (X k ω * (X (k + 1) ω - X k ω) ^ 2) +
      (X (k + 1) ω - X k ω) ^ 3 := by
    simpa only [Finset.sum_range_one, Nat.add_zero] using
      discrete_cubing_identity 1 (fun j ↦ X (k + j) ω)
  have hsum₁ := integral_add (hlinear.const_mul 3) (hVar.const_mul 3)
  have hsum₂ := integral_add ((hlinear.const_mul 3).add (hVar.const_mul 3)) hCube
  simp only [Pi.add_apply, Pi.pow_apply] at hsum₁ hsum₂ hmean
  simp_rw [hstep]
  rw [hsum₂, hsum₁, integral_const_mul, integral_const_mul, hmean, mul_zero, zero_add]

end MathFinLib
