/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# Equal weights from a geometric-mean generator

In a two-stock market with positive continuous weights, the geometric mean generates a
predictable self-financing portfolio. Each stock's marked position is half the relative
wealth, even as the market weights change.

## Main results

* `geometric_mean_equal_weight` gives the actual holdings, initial relative capital one half
  at an equal-weight start, and the log master equation.

## Tags

functional portfolio generation, equal-weight portfolio, self-financing
-/

@[expose] public section

namespace MathFinLib.Examples.GeometricMeanPortfolio

open MeasureTheory ProbabilityTheory Set MathFinLib.FilteredIto
open scoped NNReal

/-- The geometric mean of the two market weights. -/
noncomputable def generator (x : Fin 2 → ℝ) : ℝ := Real.sqrt (x 0 * x 1)

private theorem weighted_partial {x : Fin 2 → ℝ} (hx : ∀ i, 0 < x i) (i : Fin 2) :
    x i * pd generator i x = generator x / 2 := by
  have hprod : 0 < x 0 * x 1 := mul_pos (hx 0) (hx 1)
  have hs := Real.sq_sqrt hprod.le
  have hne := (Real.sqrt_pos.2 hprod).ne'
  have hd := ((hasFDerivAt_apply 0 x).mul (hasFDerivAt_apply 1 x)).sqrt hprod.ne'
  have he := hd.fderiv
  change fderiv ℝ generator x = _ at he
  rw [pd, he]
  unfold generator
  have hne' : Real.sqrt (x 1 * x 0) ≠ 0 := by rwa [mul_comm]
  have hs' : Real.sqrt (x 1 * x 0) ^ 2 = x 1 * x 0 := by simpa only [mul_comm (x 1)] using hs
  fin_cases i <;> simp [ContinuousLinearMap.proj_apply, smul_eq_mul] <;>
    field_simp [hne, hne'] <;> nlinarith

/-- Each stock position marks to half of the positive generated wealth, whose logarithm
is the log geometric mean plus the accumulated correction. -/
theorem geometric_mean_equal_weight {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {F : Filtration ℝ≥0 m} [F.IsComplete P] {μ : Fin 2 → ℝ≥0 → Ω → ℝ}
    (hμ : ∀ i, IsSemimartingale F P (μ i)) (hc : ∀ i ω, Continuous (μ i · ω))
    (hs : ∀ᵐ ω ∂P, ∀ t, ∑ i, μ i t ω = 1)
    (hp : ∀ i t ω, 0 < μ i t ω) (h₀ : ∀ᵐ ω ∂P, ∀ i, μ i 0 ω = 1/2) :
    ∃ (A V : ℝ≥0 → Ω → ℝ) (φ : Fin 2 → ℝ≥0 × Ω → ℝ),
      IsFiniteVariationProcess F A ∧ IsVectorIntegral F P μ φ (fun t ω ↦ V t ω - 1/2) ∧
      ∀ᵐ ω ∂P, ∀ t, 0 < V t ω ∧
        Real.log (V t ω) = Real.log (generator (μ · t ω)) + A t ω ∧
        ∀ i, μ i t ω * φ i (t, ω) = V t ω / 2 := by
  let D := {x : Fin 2 → ℝ | ∀ i, 0 < x i}
  have hD : IsOpen D := by
    rw [show D = ⋂ i : Fin 2, {x : Fin 2 → ℝ | (0 : ℝ) < x i} from by
      ext x
      simp [D]]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (continuous_apply i)
  have hG : ContDiffOn ℝ 2 generator D :=
    ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).mul
      (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1)).contDiffOn.sqrt
        (fun x (hx : x ∈ D) ↦ (mul_pos (hx 0) (hx 1)).ne')
  have h0 : ∀ᵐ ω ∂P, generator (μ · 0 ω) = (1/2 : ℝ) := by
    filter_upwards [h₀] with ω h
    simp only [generator, h]
    rw [← sq, Real.sqrt_sq (by norm_num)]
  obtain ⟨Γ, A, V, φ, -, hA, hφ, h⟩ := multiplicative_master_equation hμ hc hs hD
    (fun t ω i ↦ hp i t ω) hG (fun x (hx : x ∈ D) ↦ Real.sqrt_pos.2 (mul_pos (hx 0) (hx 1))) h0
  refine ⟨A, V, φ, hA, hφ, ?_⟩
  filter_upwards [h] with ω hw t
  obtain ⟨_, _, hpos, hval, hlog, _, hhold⟩ := hw t
  refine ⟨hpos, hlog, fun i ↦ ?_⟩
  have hm : ∑ j, μ j t ω * pd generator j (μ · t ω) = generator (μ · t ω) := by
    simp only [weighted_partial (fun j ↦ hp j t ω), Fin.sum_univ_two]
    ring
  rw [hhold i, hm, add_sub_cancel_right, hval, ← mul_assoc, mul_comm (μ i t ω), mul_assoc,
    weighted_partial (fun j ↦ hp j t ω)]
  ring

end MathFinLib.Examples.GeometricMeanPortfolio
