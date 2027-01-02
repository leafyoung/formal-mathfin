/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Probability.Laws.Esscher
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# The polynomials are complete in `L²` of a law with exponential moments

A square-integrable function orthogonal to every power of `x` vanishes almost everywhere, when the
finite measure has every exponential moment.

## Main results

* `ae_eq_zero_of_forall_integral_pow_mul_eq_zero`: if `f ∈ L²(μ)` and `∫ xⁿ f dμ = 0` for every
  `n`, then `f = 0` `μ`-almost everywhere, for a finite measure `μ` on `ℝ` with `∫ e^{ux} dμ < ∞`
  for every `u`.

## References

* [G. A. Pavliotis, *Stochastic Processes and Applications*][Pavliotis2014], §4.4, where the
  Hermite polynomials are a basis of `L²` of the normal law

## Tags

orthogonal polynomials, completeness, moment-generating function, MSC 60E10, MSC 46E30
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

/-- **The powers of `x` are complete in `L²(μ)`** for a finite measure `μ` on `ℝ` with every
exponential moment: if `f ∈ L²(μ)` and `∫ xⁿ f dμ = 0` for every `n`, then `f = 0` `μ`-almost
everywhere. The measures with densities `f⁺` and `f⁻` have the same moments and finite exponential
moments, so their moment-generating functions have the same power series at `0`, and
`measure_eq_of_mgf_id_eventuallyEq` makes them equal. -/
theorem ae_eq_zero_of_forall_integral_pow_mul_eq_zero {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hexp : ∀ u, Integrable (fun x ↦ Real.exp (u * x)) μ) {f : ℝ → ℝ} (hf : MemLp f 2 μ)
    (h : ∀ n : ℕ, ∫ x, x ^ n * f x ∂μ = 0) : f =ᵐ[μ] 0 := by
  have hfi : Integrable f μ := hf.integrable (by norm_num)
  have hexp2 (u : ℝ) : MemLp (fun x ↦ Real.exp (u * x)) 2 μ := by
    refine (memLp_two_iff_integrable_sq (by fun_prop)).2 ((hexp (2 * u)).congr (ae_of_all _ ?_))
    intro x
    simp only [← Real.exp_nat_mul]
    ring_nf
  have hofReal {g : ℝ → ℝ} (hg : MemLp g 2 μ) : AEMeasurable (fun x ↦ ENNReal.ofReal (g x)) μ :=
    hg.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hfin {g : ℝ → ℝ} (hg : MemLp g 2 μ) :
      IsFiniteMeasure (μ.withDensity fun x ↦ ENNReal.ofReal (g x)) :=
    isFiniteMeasure_withDensity_ofReal (hg.integrable (by norm_num)).2
  have hint {g : ℝ → ℝ} (hg : MemLp g 2 μ) (k : ℝ → ℝ) :
      ∫ x, k x ∂(μ.withDensity fun x ↦ ENNReal.ofReal (g x)) = ∫ x, k x * max (g x) 0 ∂μ := by
    rw [integral_withDensity_eq_integral_toReal_smul₀ (hofReal hg)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    simp [ENNReal.toReal_ofReal', mul_comm]
  have hset {g : ℝ → ℝ} (hg : MemLp g 2 μ) :
      integrableExpSet id (μ.withDensity fun x ↦ ENNReal.ofReal (g x)) = Set.univ := by
    refine Set.eq_univ_of_forall fun u ↦ ?_
    change Integrable _ _
    rw [integrable_withDensity_iff_integrable_smul₀' (hofReal hg)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    exact ((hexp2 u).integrable_mul (hg.sup (MemLp.zero' : MemLp (fun _ ↦ (0 : ℝ)) 2 μ))).congr
      (ae_of_all _ fun x ↦ by simp [ENNReal.toReal_ofReal', mul_comm])
  have := hfin hf
  have := hfin hf.neg
  have hpow (n : ℕ) {g : ℝ → ℝ} (hg : MemLp g 2 μ) :
      Integrable (fun x ↦ x ^ n * max (g x) 0) μ := by
    have hp : MemLp (fun x : ℝ ↦ x ^ n) 2 μ := by
      refine (memLp_two_iff_integrable_sq (by fun_prop)).2 ?_
      have h0 : (0 : ℝ) ∈ interior (integrableExpSet id μ) := by
        rw [show integrableExpSet id μ = Set.univ from Set.eq_univ_of_forall hexp]
        simp
      simpa [pow_mul, mul_comm] using integrable_pow_of_mem_interior_integrableExpSet h0 (2 * n)
    exact hp.integrable_mul (hg.sup (MemLp.zero' : MemLp (fun _ ↦ (0 : ℝ)) 2 μ))
  have hmom (n : ℕ) : ∫ x, x ^ n ∂(μ.withDensity fun x ↦ ENNReal.ofReal (f x))
      = ∫ x, x ^ n ∂(μ.withDensity fun x ↦ ENNReal.ofReal ((-f) x)) := by
    rw [hint hf, hint hf.neg, ← sub_eq_zero, ← integral_sub (hpow n hf) (hpow n hf.neg)]
    refine (integral_congr_ae (ae_of_all _ fun x ↦ ?_)).trans (h n)
    simp only [Pi.neg_apply, ← mul_sub]
    rw [max_zero_sub_max_neg_zero_eq_self]
  have heq := measure_eq_of_mgf_id_eventuallyEq (by simp [hset hf])
    (μ := μ.withDensity fun x ↦ ENNReal.ofReal (f x))
    (μ' := μ.withDensity fun x ↦ ENNReal.ofReal ((-f) x)) <| by
      have h1 := hasFPowerSeriesAt_mgf (X := id) (v := 0)
        (μ := μ.withDensity fun x ↦ ENNReal.ofReal (f x)) (by simp [hset hf])
      have h2 := hasFPowerSeriesAt_mgf (X := id) (v := 0)
        (μ := μ.withDensity fun x ↦ ENNReal.ofReal ((-f) x)) (by rw [hset hf.neg]; simp)
      simp only [id, zero_mul, Real.exp_zero, mul_one, hmom] at h1
      simp only [id, zero_mul, Real.exp_zero, mul_one] at h2
      filter_upwards [h1.eventually_hasSum_sub, h2.eventually_hasSum_sub] with y hy hy'
      exact hy.unique hy'
  rw [withDensity_eq_iff_of_sigmaFinite (hofReal hf) (hofReal hf.neg)] at heq
  filter_upwards [heq] with x hx
  have hx' := congrArg ENNReal.toReal hx
  rw [ENNReal.toReal_ofReal', ENNReal.toReal_ofReal'] at hx'
  have := max_zero_sub_max_neg_zero_eq_self (f x)
  simp only [Pi.neg_apply] at hx'
  simp only [Pi.zero_apply]
  linarith

end MathFinLib
