/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Init
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Integrals of unbounded observables along a weakly convergent sequence

A continuous observable with a uniform second moment along a weakly convergent sequence of laws
has the same bound under the limit, and its integrals converge. This is the uniform
integrability step in passing a martingale problem to a weak limit.

## Main results

* `lintegral_enorm_sq_le_of_tendsto`: the second moment bound passes to the limit.
* `tendsto_integral_of_tendsto_of_lintegral_sq_le`: the integrals converge.

## References

* [P. Billingsley, *Convergence of Probability Measures*][Billingsley1999], Theorem 3.5.

## Tags

weak convergence, uniform integrability, MSC 60B10
-/

@[expose] public section

noncomputable section

namespace MathFinLib

open MeasureTheory Filter
open scoped NNReal ENNReal Topology BoundedContinuousFunction

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  {ν : ℕ → ProbabilityMeasure E} {ν₀ : ProbabilityMeasure E} {φ : E → ℝ} {C : ℝ≥0∞}

/-- A uniform second moment bound of a continuous function passes to a weak limit. -/
theorem lintegral_enorm_sq_le_of_tendsto (hν : Tendsto ν atTop (𝓝 ν₀)) (hφ : Continuous φ)
    (h : ∀ n, ∫⁻ x, ‖φ x‖ₑ ^ 2 ∂(ν n : Measure E) ≤ C) :
    ∫⁻ x, ‖φ x‖ₑ ^ 2 ∂(ν₀ : Measure E) ≤ C := by
  let f (N : ℕ) (x : E) : ℝ≥0 := min (‖φ x‖₊ ^ 2) N
  have hfc (N : ℕ) : Continuous (f N) := (hφ.nnNorm.pow 2).min continuous_const
  have hsup (x : E) : ‖φ x‖ₑ ^ 2 = ⨆ N, (f N x : ℝ≥0∞) := by
    refine le_antisymm ?_ (iSup_le fun N ↦ ?_)
    · obtain ⟨N, hN⟩ := exists_nat_ge (‖φ x‖₊ ^ 2)
      refine le_iSup_of_le N ?_
      simp only [f, min_eq_left hN, ENNReal.coe_pow, eNorm_eq_nnNorm, le_refl]
    · rw [eNorm_eq_nnNorm, ← ENNReal.coe_pow]
      exact ENNReal.coe_le_coe.2 (min_le_left _ _)
  simp only [hsup]
  rw [lintegral_iSup (fun N ↦ (hfc N).measurable.coe_nnreal_ennreal) fun a b hab x ↦
    ENNReal.coe_le_coe.2 (min_le_min le_rfl (Nat.cast_le.2 hab))]
  refine iSup_le fun N ↦ ?_
  let g : E →ᵇ ℝ≥0 := BoundedContinuousFunction.mkOfBound ⟨f N, hfc N⟩ N fun x y ↦ by
    have hx : (f N x : ℝ) ≤ N := by exact_mod_cast min_le_right _ _
    have hy : (f N y : ℝ) ≤ N := by exact_mod_cast min_le_right _ _
    change dist (f N x) (f N y) ≤ N
    rw [NNReal.dist_eq, abs_sub_le_iff]
    exact ⟨by linarith only [hx, (f N y).coe_nonneg], by linarith only [hy, (f N x).coe_nonneg]⟩
  refine le_of_tendsto' (ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.1 hν g) fun n ↦ ?_
  refine (lintegral_mono fun x ↦ ?_).trans (h n)
  change (f N x : ℝ≥0∞) ≤ ‖φ x‖ₑ ^ 2
  rw [eNorm_eq_nnNorm, ← ENNReal.coe_pow]
  exact ENNReal.coe_le_coe.2 (min_le_left _ _)

/-- A continuous function with a uniform second moment has convergent integrals along a weakly
convergent sequence of probability measures. -/
theorem tendsto_integral_of_tendsto_of_lintegral_sq_le (hν : Tendsto ν atTop (𝓝 ν₀))
    (hφ : Continuous φ) (hC : C ≠ ∞) (h : ∀ n, ∫⁻ x, ‖φ x‖ₑ ^ 2 ∂(ν n : Measure E) ≤ C) :
    Tendsto (fun n ↦ ∫ x, φ x ∂(ν n : Measure E)) atTop (𝓝 (∫ x, φ x ∂(ν₀ : Measure E))) := by
  let c (R : ℝ) (x : E) : ℝ := max (-R) (min R (φ x))
  have hcc (R : ℝ) : Continuous (c R) := continuous_const.max (continuous_const.min hφ)
  have hcb (R : ℝ) (hR : 0 ≤ R) (x : E) : ‖c R x‖ ≤ R := by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith only [hR]) (min_le_left _ _)⟩
  have htail (R : ℝ) (hR : 0 < R) (x : E) : |φ x - c R x| ≤ φ x ^ 2 / R := by
    rcases le_or_gt |φ x| R with hx | hx
    · rw [abs_le] at hx
      simp only [c, min_eq_right hx.2, max_eq_right hx.1, sub_self, abs_zero]
      positivity
    · have h1 : |φ x - c R x| ≤ |φ x| := by
        rcases le_total 0 (φ x) with h0 | h0
        · have hm : min R (φ x) = R := min_eq_left (by rw [abs_of_nonneg h0] at hx; exact hx.le)
          rw [abs_of_nonneg h0] at hx ⊢
          simp only [c, hm, max_eq_right (show -R ≤ R by linarith only [hR])]
          rw [abs_of_nonneg (by linarith only [hx])]
          linarith only [hR]
        · rw [abs_of_nonpos h0] at hx ⊢
          have hm : min R (φ x) = φ x := min_eq_right (by linarith only [h0, hR])
          simp only [c, hm, max_eq_left (show φ x ≤ -R by linarith only [hx])]
          rw [abs_of_nonpos (by linarith only [hx])]
          linarith only [hR]
      refine h1.trans ((le_div_iff₀ hR).2 ?_)
      rw [← sq_abs (φ x), sq]
      exact mul_le_mul_of_nonneg_left hx.le (abs_nonneg _)
  -- the truncation error, uniformly over laws with the moment bound
  have herr (P : ProbabilityMeasure E) (hP : ∫⁻ x, ‖φ x‖ₑ ^ 2 ∂(P : Measure E) ≤ C) (R : ℝ)
      (hR : 0 < R) :
      |(∫ x, φ x ∂(P : Measure E)) - ∫ x, c R x ∂(P : Measure E)| ≤ C.toReal / R := by
    have he (x : E) : ‖φ x‖ₑ ^ 2 = ENNReal.ofReal (φ x ^ 2) := by
      rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    have h2 : MemLp φ 2 (P : Measure E) := by
      refine (memLp_two_iff_integrable_sq hφ.aestronglyMeasurable).2
        ⟨(hφ.pow 2).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x ↦ sq_nonneg (φ x))]
      simp only [← he]
      exact hP.trans_lt hC.lt_top
    have hc : Integrable (c R) (P : Measure E) :=
      .of_bound (hcc R).aestronglyMeasurable R (ae_of_all _ (hcb R hR.le))
    have hsq : (∫ x, φ x ^ 2 ∂(P : Measure E)) ≤ C.toReal := by
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x ↦ sq_nonneg (φ x))
        (hφ.pow 2).aestronglyMeasurable]
      simp only [← he]
      exact ENNReal.toReal_mono hC hP
    rw [← integral_sub (h2.integrable one_le_two) hc]
    refine (abs_integral_le_integral_abs).trans ?_
    refine (integral_mono ((h2.integrable one_le_two).sub hc).abs (h2.integrable_sq.div_const R)
      (htail R hR)).trans ?_
    rw [integral_div]
    exact div_le_div_of_nonneg_right hsq hR.le
  have h₀ := lintegral_enorm_sq_le_of_tendsto hν hφ h
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨R, hR⟩ := exists_gt (max (3 * C.toReal / ε) 0)
  have hR0 : 0 < R := (le_max_right _ _).trans_lt hR
  have hsmall : C.toReal / R < ε / 3 := by
    rw [div_lt_iff₀ hR0]
    have h1 := (div_lt_iff₀ hε).1 ((le_max_left _ _).trans_lt hR)
    linarith only [h1]
  let g : E →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (c R) (hcc R) R (hcb R hR0.le)
  have hg := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hν g
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hg (ε / 3) (by linarith only [hε])
  refine ⟨N, fun n hn ↦ ?_⟩
  have h1 := abs_le.1 (herr (ν n) (h n) R hR0)
  have h2 := abs_le.1 (herr ν₀ h₀ R hR0)
  have h3 := hN n hn
  rw [Real.dist_eq, abs_lt] at h3 ⊢
  change -(ε / 3) < (∫ x, c R x ∂(ν n : Measure E)) - (∫ x, c R x ∂(ν₀ : Measure E)) ∧
    (∫ x, c R x ∂(ν n : Measure E)) - (∫ x, c R x ∂(ν₀ : Measure E)) < ε / 3 at h3
  constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, hsmall]

end MathFinLib
