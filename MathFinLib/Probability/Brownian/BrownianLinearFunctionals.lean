/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye, Raphael Coelho
-/
module

public import MathFinLib.Probability.Brownian.BrownianMartingale

/-! # Gaussian linear functionals of Brownian coordinates

A pre-Brownian motion is a Gaussian process, so a finite linear combination `∑ⱼ uⱼ W_{tⱼ}` of
its coordinates is Gaussian, jointly with any single coordinate, and its covariances come from
`cov[W_s, W_t] = min(s, t)`.

## Main results

* `brownian_pair_gaussian`: `(α W_{tₖ}, β ∑ⱼ uⱼ W_{tⱼ})` is jointly Gaussian.
* `brownian_pair_sum_gaussian`: a pair of scaled finite linear combinations
  `(β ∑ⱼ uⱼ W_{tⱼ}, γ ∑ⱼ vⱼ W_{tⱼ})` is jointly Gaussian.
* `brownian_add_pair_gaussian`: `(α W_{tᵢ} + α W_{tⱼ}, β ∑ₖ uₖ W_{tₖ})` is jointly Gaussian.
* `brownian_cov_sum`: `cov[W_{tₖ}, ∑ⱼ uⱼ W_{tⱼ}] = ∑ⱼ uⱼ min(tₖ, tⱼ)`.
* `brownian_var_sum`: `Var[∑ⱼ uⱼ W_{tⱼ}] = ∑ᵢ ∑ⱼ uᵢ uⱼ min(tᵢ, tⱼ)`.

## Tags

Gaussian process, Brownian motion, covariance, linear functional, MSC 60G15, MSC 60J65
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω}

/-- **Two Brownian linear functionals are jointly Gaussian.** For a pre-Brownian `W`, the pair
`(β ∑ⱼ uⱼ W_{tⱼ}, γ ∑ⱼ vⱼ W_{tⱼ})` of scaled finite linear combinations is jointly Gaussian,
being a linear image of finitely many coordinates of a Gaussian process. -/
lemma brownian_pair_sum_gaussian {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) {m : ℕ}
    (ts : Fin m → ℝ≥0) (u v : Fin m → ℝ) (β γ : ℝ) :
    HasGaussianLaw (fun ω ↦ (β * ∑ j, u j * W (ts j) ω, γ * ∑ j, v j * W (ts j) ω)) P := by
  classical
  let I : Finset ℝ≥0 := Finset.univ.image ts
  have hmem : ∀ j, ts j ∈ I := fun j ↦ Finset.mem_image_of_mem _ (Finset.mem_univ j)
  let L : (I → ℝ) →L[ℝ] ℝ × ℝ :=
    (β • ∑ j, u j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) ⟨ts j, hmem j⟩).prod
      (γ • ∑ j, v j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) ⟨ts j, hmem j⟩)
  have := (hW.isGaussianProcess.hasGaussianLaw I).map_fun L
  convert this using 2 with ω
  simp [L, I]

/-- **A pair of Brownian linear functionals is jointly Gaussian.** For a pre-Brownian `W`,
`(α W_{tₖ}, β ∑ⱼ uⱼ W_{tⱼ})` is jointly Gaussian: `brownian_pair_sum_gaussian`
with a single coordinate in the first place. -/
lemma brownian_pair_gaussian {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) {m : ℕ}
    (ts : Fin m → ℝ≥0) (u : Fin m → ℝ) (α β : ℝ) (k : Fin m) :
    HasGaussianLaw (fun ω ↦ (α * W (ts k) ω, β * ∑ j, u j * W (ts j) ω)) P := by
  simpa [Pi.single_apply] using brownian_pair_sum_gaussian hW ts (Pi.single k 1) u α β

/-- `(α W_{tᵢ} + α W_{tⱼ}, β ∑ₖ uₖ W_{tₖ})` is jointly Gaussian. -/
lemma brownian_add_pair_gaussian {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) {m : ℕ}
    (ts : Fin m → ℝ≥0) (u : Fin m → ℝ) (α β : ℝ) (i j : Fin m) :
    HasGaussianLaw (fun ω ↦
      (α * W (ts i) ω + α * W (ts j) ω, β * ∑ k, u k * W (ts k) ω)) P := by
  convert brownian_pair_sum_gaussian hW ts (Pi.single i 1 + Pi.single j 1) u α β using 3 with ω
  simp [Pi.single_apply, add_mul, Finset.sum_add_distrib, mul_add]

/-- `cov[W_{tₖ}, ∑ⱼ uⱼ W_{tⱼ}] = ∑ⱼ uⱼ min(tₖ, tⱼ)`, from `cov[W_s, W_t] = min(s, t)`. -/
lemma brownian_cov_sum {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) [IsProbabilityMeasure P]
    {m : ℕ} (ts : Fin m → ℝ≥0) (u : Fin m → ℝ) (k : Fin m) :
    cov[W (ts k), fun ω ↦ ∑ j, u j * W (ts j) ω; P] = ∑ j, u j * min (ts k : ℝ) (ts j) := by
  have hm : ∀ t, MemLp (W t) 2 P := fun t ↦ (hW.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  rw [covariance_fun_sum_right (fun j ↦ (hm (ts j)).const_mul (u j)) (hm (ts k))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [covariance_const_mul_right]
  have := hW.covariance_eval (ts k) (ts j)
  simp only [NNReal.coe_min] at this ⊢
  rw [this]

/-- `Var[∑ⱼ uⱼ W_{tⱼ}] = ∑ᵢ ∑ⱼ uᵢ uⱼ min(tᵢ, tⱼ)`. -/
lemma brownian_var_sum {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) [IsProbabilityMeasure P]
    {m : ℕ} (ts : Fin m → ℝ≥0) (u : Fin m → ℝ) :
    Var[fun ω ↦ ∑ j, u j * W (ts j) ω; P] = ∑ i, ∑ j, u i * u j * min (ts i : ℝ) (ts j) := by
  have hm : ∀ t, MemLp (W t) 2 P := fun t ↦ (hW.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  have hS : MemLp (fun ω ↦ ∑ j, u j * W (ts j) ω) 2 P :=
    memLp_finsetSum (Finset.univ : Finset (Fin m)) fun j _ ↦ (hm (ts j)).const_mul (u j)
  rw [← covariance_self hS.aemeasurable,
    covariance_fun_sum_fun_sum (fun i ↦ (hm (ts i)).const_mul (u i))
      (fun j ↦ (hm (ts j)).const_mul (u j))]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [covariance_const_mul_left, covariance_const_mul_right]
  have := hW.covariance_eval (ts i) (ts j)
  simp only [NNReal.coe_min] at this
  rw [this]
  ring

end MathFinLib
