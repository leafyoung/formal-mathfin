/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Probability.Analysis.IndepIsometryKernel
public import MathFinLib.Probability.Analysis.MomentBounds
public import MathFinLib.Probability.Brownian.QuadraticVariationL2
public import MathFinLib.Probability.Laws.Estimation
public import MathFinLib.Probability.Martingales.QuadraticSums
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Realised variance of a noisily observed Brownian path

A Brownian path `σB` is observed on the uniform grid of `[0, T]` with an independent error at each
date: `Yᵢ = σB_{iT/n} + εᵢ`, the `εᵢ` independent, centred, of variance `η²`, and independent of
`B`. The sum of squared increments has mean `σ²T + 2nη²`, so sampling faster makes it worse. This
file proves that two corrections remove the growing bias, and that the first recovers `σ²T`.

**Two time scales.** With `[Y,Y]⁽ᴷ⁾ = (1/K) ∑_{i=K}^n (Yᵢ − Y_{i−K})²` and `n̄ = (n − K + 1)/K`, the
estimator `[Y,Y]⁽ᴷ⁾ − (n̄/n)[Y,Y]⁽¹⁾` of Zhang, Mykland and Aït-Sahalia has mean
`σ²T · (n − K + 1)(K − 1)/(nK)` whatever `η` is. For fourth moments of the errors bounded by `M` its
mean square distance to that mean is at most `96 (σ⁴T²K/n + 2σ²η²T/K + nM/K²)`. It therefore
converges to `σ²T` in `L²` when `K/n → 0` and `n/K² → 0`, in particular when `K` grows like
`n^{2/3}`. The ordinary realised variance, divided by `n`, converges to `2η²` instead.

**Adjacent returns.** Two consecutive observed returns share one error, with opposite signs, so
their product has mean `−η²`. Adding twice the sum of these products to the realised variance gives
mean `σ²T + 2η²`, a bias that does not grow with `n`.

## Scope

The volatility is constant and there is no drift. No limit law is proved: the rate `n^{-1/6}` and
the asymptotic variance of the two-scale estimator are not here. The constant `96` is not sharp.

## Main definitions

* `laggedSqSum y n k`: `∑ (y_{i+k} − y_i)²` over the pairs of dates `0, …, n` that are `k` apart.
* `twoScaleVariance y n K`: `[y,y]⁽ᴷ⁾ − (n̄/n)[y,y]⁽¹⁾`.
* `noisyObs σ B ε T n`: the observations `σB_{iT/n} + εᵢ`.
* `IsObservationNoise ε B η P`: the errors are independent, centred, of variance `η²`, and
  independent of `B`.

## Main results

* `laggedSqSum_one`: at `k = 1` the lagged sum is the library's `sqSum`.
* `exists_isObservationNoise`: Gaussian errors satisfy the hypotheses.
* `integral_laggedSqSum`, `integral_twoScaleVariance`: the mean of the sum of squared returns over
  `k` cells, and the mean of the two-scale estimator.
* `integral_adjacent_returns`, `integral_realisedVariance_add_adjacent`: the mean of a product of
  adjacent returns, and the mean of the realised variance corrected by them.
* `integral_sq_noisyObs_sub`: the mean of one squared return over `k` cells.
* `integral_sq_laggedSqSum_sub_le`, `integral_sq_twoScaleVariance_sub_le`: the mean square errors.
* `tendsto_twoScaleVariance`, `tendsto_twoScaleVariance_div`,
  `tendsto_twoScaleVariance_of_two_thirds`: convergence in `L²` of the estimator, of its unbiased
  version, and of the estimator at the scale `K ~ c n^{2/3}`.
* `tendsto_realisedVariance_div`: `[Y,Y]⁽¹⁾/n → 2η²` in `L²`.

## References

* [L. Zhang, P. A. Mykland and Y. Aït-Sahalia, *A tale of two time scales: determining integrated
  volatility with noisy high-frequency data*][ZhangMyklandAitSahalia2005], equations (14), (16),
  (33), (34) and (37) of the technical report version (Carnegie Mellon Statistics, report 786).

## Tags

realised variance, market microstructure noise, two time scales, bid-ask bounce, high-frequency
data, integrated volatility, MSC 60J65, MSC 62F10, MSC 91G70, JEL C58
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Finset QuadraticVariationL2
open scoped NNReal ENNReal Topology

/-! ## The estimators -/

/-- The sum of the squared differences `(y_{i+k} − y_i)²` over the dates `0, …, n`. At `k = 1` this
is the realised variance; divided by `k` it is the average of the realised variances of the `k`
subgrids of step `k`. -/
noncomputable def laggedSqSum (y : ℕ → ℝ) (n k : ℕ) : ℝ :=
  ∑ i ∈ range (n + 1 - k), (y (i + k) - y i) ^ 2

/-- At `k = 1` the lagged sum along the values of a process is its sum of squared increments
`sqSum`. -/
lemma laggedSqSum_one {Ω : Type*} (M : ℝ≥0 → Ω → ℝ) (u : ℕ → ℝ≥0) (n : ℕ) (ω : Ω) :
    laggedSqSum (fun i ↦ M (u i) ω) n 1 = sqSum M u n ω := by
  simp [laggedSqSum, sqSum]

/-- The two-scale estimator `[y,y]⁽ᴷ⁾ − (n̄/n)[y,y]⁽¹⁾` with `n̄ = (n − K + 1)/K`. It is meant for
`1 ≤ K ≤ n`. -/
noncomputable def twoScaleVariance (y : ℕ → ℝ) (n K : ℕ) : ℝ :=
  laggedSqSum y n K / K - ((n : ℝ) - K + 1) / K / n * laggedSqSum y n 1

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- The observations `Yᵢ = σB_{iT/n} + εᵢ` of a Brownian path on the uniform grid of `[0, T]`. -/
noncomputable def noisyObs (σ : ℝ) (B : ℝ≥0 → Ω → ℝ) (ε : ℕ → Ω → ℝ) (T : ℝ≥0) (n i : ℕ)
    (ω : Ω) : ℝ :=
  σ * B (unifPart T n i) ω + ε i ω

/-- The errors `εᵢ` are independent, centred, of variance `η²`, and independent of the path `B`.
They need not have the same law. -/
structure IsObservationNoise (ε : ℕ → Ω → ℝ) (B : ℝ≥0 → Ω → ℝ) (η : ℝ) (P : Measure Ω) :
    Prop where
  memLp : ∀ i, MemLp (ε i) 2 P
  integral_eq_zero : ∀ i, ∫ ω, ε i ω ∂P = 0
  integral_sq : ∀ i, ∫ ω, ε i ω ^ 2 ∂P = η ^ 2
  iIndepFun : iIndepFun ε P
  indepFun : IndepFun (fun ω t ↦ B t ω) (fun ω i ↦ ε i ω) P

variable {B : ℝ≥0 → Ω → ℝ} {ε : ℕ → Ω → ℝ} {σ η M : ℝ}

/-! ## The increments of the path and the errors -/

private lemma unifPart_le_add (T : ℝ≥0) (n k i : ℕ) : unifPart T n i ≤ unifPart T n (i + k) :=
  unifPart_mono T n (Nat.le_add_right i k)

/-- The increment of the path over `k` cells of the uniform grid. -/
private noncomputable def pathIncr (B : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (n k i : ℕ) (ω : Ω) : ℝ :=
  B (unifPart T n (i + k)) ω - B (unifPart T n i) ω

private lemma memLp_pathIncr (hB : IsPreBrownianReal B P) (T : ℝ≥0) (n k i : ℕ) :
    MemLp (pathIncr B T n k i) 2 P :=
  (hB.hasLaw_sub _ _).memLp (memLp_id_gaussianReal 2)

private lemma aesm_pathIncr (hB : IsPreBrownianReal B P) (T : ℝ≥0) (n k i : ℕ) :
    AEStronglyMeasurable (pathIncr B T n k i) P :=
  (memLp_pathIncr hB T n k i).aestronglyMeasurable

private lemma integral_sq_pathIncr_centred_mul (hB : IsPreBrownianReal B P) (T : ℝ≥0)
    (n : ℕ) {k i j : ℕ} (hij : i + k ≤ j) :
    ∫ ω, (pathIncr B T n k i ω ^ 2 - k * T / n) * (pathIncr B T n k j ω ^ 2 - k * T / n) ∂P
      = 0 := by
  have hmono : Monotone fun l : ℕ ↦
      if l = 0 then unifPart T n i else if l = 1 then unifPart T n (i + k)
        else if l = 2 then unifPart T n j else unifPart T n (j + k) := by
    refine monotone_nat_of_le_succ fun l ↦ ?_
    rcases l with _ | _ | _ | l
    · exact unifPart_mono T n (by omega)
    · exact unifPart_mono T n hij
    · exact unifPart_mono T n (by omega)
    · exact le_rfl
  have hind := (hB.hasIndepIncrements.nat hmono).indepFun (by decide : (0 : ℕ) ≠ 2)
  have hind' : pathIncr B T n k i ⟂ᵢ[P] pathIncr B T n k j := hind
  have hc := hind'.comp (φ := fun x : ℝ ↦ x ^ 2 - k * T / n) (ψ := fun x : ℝ ↦ x ^ 2 - k * T / n)
    (by fun_prop) (by fun_prop)
  have h := integral_increment_centered_mean hB (unifPart_le_add T n k i)
  rw [unifPart_add_sub] at h
  have hm := fun i ↦ ((aesm_pathIncr hB T n k i).pow 2).sub
    (aestronglyMeasurable_const (b := (k * T / n : ℝ)))
  exact (hc.integral_fun_mul_eq_mul_integral (hm i) (hm j)).trans (mul_eq_zero_of_left h _)

namespace IsObservationNoise

private lemma aesm (h : IsObservationNoise ε B η P) (i : ℕ) : AEStronglyMeasurable (ε i) P :=
  (h.memLp i).aestronglyMeasurable

private lemma integral_mul (h : IsObservationNoise ε B η P) {i j : ℕ} (hij : i ≠ j) :
    ∫ ω, ε i ω * ε j ω ∂P = 0 := by
  rw [(h.iIndepFun.indepFun hij).integral_fun_mul_eq_mul_integral (h.aesm i) (h.aesm j),
    h.integral_eq_zero i, zero_mul]

private lemma indepFun_pathIncr (h : IsObservationNoise ε B η P) (T : ℝ≥0) (n k i j : ℕ) :
    pathIncr B T n k i ⟂ᵢ[P] ε j :=
  h.indepFun.comp (φ := fun b : ℝ≥0 → ℝ ↦ b (unifPart T n (i + k)) - b (unifPart T n i))
    (ψ := fun e : ℕ → ℝ ↦ e j) (by fun_prop) (by fun_prop)

private lemma memLp_pathIncr_mul (h : IsObservationNoise ε B η P) (hB : IsPreBrownianReal B P)
    (T : ℝ≥0) (n k i j : ℕ) : MemLp (fun ω ↦ pathIncr B T n k i ω * ε j ω) 2 P :=
  (h.indepFun_pathIncr T n k i j).memLp_two_mul (memLp_pathIncr hB T n k i) (h.memLp j)

private lemma integral_sq_pathIncr_mul (h : IsObservationNoise ε B η P)
    (hB : IsPreBrownianReal B P) (T : ℝ≥0) (n k i j : ℕ) :
    ∫ ω, (pathIncr B T n k i ω * ε j ω) ^ 2 ∂P = k * T / n * η ^ 2 := by
  simp_rw [mul_pow]
  rw [← unifPart_add_sub T n k i,
    ← ItoIsometryAdapted.integral_increment_sq hB (unifPart_le_add T n k i), ← h.integral_sq j]
  exact ((h.indepFun_pathIncr T n k i j).comp (φ := (· ^ 2)) (ψ := (· ^ 2)) (by fun_prop)
    (by fun_prop)).integral_fun_mul_eq_mul_integral ((aesm_pathIncr hB T n k i).pow 2)
    ((h.aesm j).pow 2)

private lemma integral_pathIncr_mul_mul (h : IsObservationNoise ε B η P)
    (hB : IsPreBrownianReal B P) (T : ℝ≥0) (n k i j : ℕ) {a b : ℕ} (hab : a ≠ b) :
    ∫ ω, (pathIncr B T n k i ω * ε a ω) * (pathIncr B T n k j ω * ε b ω) ∂P = 0 := by
  have hind : (fun ω ↦ pathIncr B T n k i ω * pathIncr B T n k j ω)
      ⟂ᵢ[P] (fun ω ↦ ε a ω * ε b ω) :=
    h.indepFun.comp (φ := fun b : ℝ≥0 → ℝ ↦ (b (unifPart T n (i + k)) - b (unifPart T n i))
        * (b (unifPart T n (j + k)) - b (unifPart T n j)))
      (ψ := fun e : ℕ → ℝ ↦ e a * e b) (by fun_prop) (by fun_prop)
  have hre : ∀ ω, (pathIncr B T n k i ω * ε a ω) * (pathIncr B T n k j ω * ε b ω)
      = (pathIncr B T n k i ω * pathIncr B T n k j ω) * (ε a ω * ε b ω) :=
    fun ω ↦ mul_mul_mul_comm _ _ _ _
  simp_rw [hre]
  rw [hind.integral_fun_mul_eq_mul_integral
    ((aesm_pathIncr hB T n k i).mul (aesm_pathIncr hB T n k j))
    ((h.aesm a).mul (h.aesm b)), h.integral_mul hab, mul_zero]

private lemma memLp_mul (h : IsObservationNoise ε B η P) {i j : ℕ} (hij : i ≠ j) :
    MemLp (fun ω ↦ ε i ω * ε j ω) 2 P :=
  (h.iIndepFun.indepFun hij).memLp_two_mul (h.memLp i) (h.memLp j)

private lemma integral_sq_mul (h : IsObservationNoise ε B η P) {i j : ℕ} (hij : i ≠ j) :
    ∫ ω, (ε i ω * ε j ω) ^ 2 ∂P = η ^ 4 := by
  simp_rw [mul_pow]
  rw [show η ^ 4 = η ^ 2 * η ^ 2 by ring]
  nth_rw 1 [← h.integral_sq i]
  rw [← h.integral_sq j]
  exact ((h.iIndepFun.indepFun hij).comp (φ := (· ^ 2)) (ψ := (· ^ 2)) (by fun_prop)
    (by fun_prop)).integral_fun_mul_eq_mul_integral ((h.aesm i).pow 2) ((h.aesm j).pow 2)

private lemma integral_mul_mul (h : IsObservationNoise ε B η P) {k i j : ℕ} (hk : 0 < k)
    (hij : i < j) : ∫ ω, (ε (i + k) ω * ε i ω) * (ε (j + k) ω * ε j ω) ∂P = 0 := by
  classical
  have hind := h.iIndepFun.indepFun_finset₀ {i + k, i, j} {j + k}
    (by simp only [disjoint_singleton_right, mem_insert, mem_singleton]; omega)
    fun i ↦ (h.aesm i).aemeasurable
  have hind' : (fun ω ↦ ε (i + k) ω * ε i ω * ε j ω) ⟂ᵢ[P] ε (j + k) :=
    hind.comp (φ := fun v : ({i + k, i, j} : Finset ℕ) → ℝ ↦
        v ⟨i + k, by simp⟩ * v ⟨i, by simp⟩ * v ⟨j, by simp⟩)
      (ψ := fun v : ({j + k} : Finset ℕ) → ℝ ↦ v ⟨j + k, by simp⟩) (by fun_prop) (by fun_prop)
  have hre : ∀ ω, (ε (i + k) ω * ε i ω) * (ε (j + k) ω * ε j ω)
      = (ε (i + k) ω * ε i ω * ε j ω) * ε (j + k) ω := fun ω ↦ by ring
  simp_rw [hre]
  rw [hind'.integral_fun_mul_eq_mul_integral
    (((h.aesm _).mul (h.aesm _)).mul (h.aesm _)) (h.aesm _),
    h.integral_eq_zero, mul_zero]

private lemma integral_sq_sub_sq (h : IsObservationNoise ε B η P) [IsProbabilityMeasure P]
    (h4 : ∀ i, MemLp (ε i) 4 P) (i : ℕ) :
    ∫ ω, (ε i ω ^ 2 - η ^ 2) ^ 2 ∂P = ∫ ω, ε i ω ^ 4 ∂P - η ^ 4 := by
  have hi4 : Integrable (fun ω ↦ ε i ω ^ 4) P := by
    simpa [Real.norm_eq_abs, Even.pow_abs (by decide : Even 4)] using
      (h4 i).integrable_norm_pow (by norm_num)
  have hre : ∀ ω, (ε i ω ^ 2 - η ^ 2) ^ 2 = ε i ω ^ 4 - (2 * η ^ 2 * ε i ω ^ 2 - η ^ 4) :=
    fun ω ↦ by ring
  simp_rw [hre]
  have hi2 : Integrable (fun ω ↦ 2 * η ^ 2 * ε i ω ^ 2 - η ^ 4) P :=
    ((h.memLp i).integrable_sq.const_mul _).sub (integrable_const _)
  rw [integral_sub hi4 hi2,
    integral_sub ((h.memLp i).integrable_sq.const_mul _) (integrable_const _),
    integral_const_mul, h.integral_sq, integral_const, probReal_univ, one_smul]
  ring

private lemma integral_sq_sub_mul (h : IsObservationNoise ε B η P) [IsProbabilityMeasure P]
    {i j : ℕ} (hij : i ≠ j) :
    ∫ ω, (ε i ω ^ 2 - η ^ 2) * (ε j ω ^ 2 - η ^ 2) ∂P = 0 := by
  have hm : ∀ i, AEStronglyMeasurable (fun ω ↦ ε i ω ^ 2 - η ^ 2) P := fun i ↦
    ((h.aesm i).pow 2).sub aestronglyMeasurable_const
  have h0 : ∫ ω, (ε i ω ^ 2 - η ^ 2) ∂P = 0 := by
    rw [integral_sub (h.memLp i).integrable_sq (integrable_const _), h.integral_sq,
      integral_const, probReal_univ, one_smul, sub_self]
  exact (((h.iIndepFun.indepFun hij).comp (φ := fun x : ℝ ↦ x ^ 2 - η ^ 2)
    (ψ := fun x : ℝ ↦ x ^ 2 - η ^ 2) (by fun_prop)
    (by fun_prop)).integral_fun_mul_eq_mul_integral (hm i) (hm j)).trans
    (mul_eq_zero_of_left h0 _)

end IsObservationNoise

/-- **Gaussian errors are an example.** A Brownian motion `B` lives on a product space together with
independent `N(0, η²)` errors that satisfy `IsObservationNoise`, with fourth moments `3η⁴`. -/
theorem exists_isObservationNoise (hB : IsMeasurablePathPreBrownian B P)
    (η : ℝ) : ∃ (Q : Measure (Ω × (ℕ → ℝ))) (ε : ℕ → Ω × (ℕ → ℝ) → ℝ),
      IsPreBrownianReal (fun t ω ↦ B t ω.1) Q ∧ IsObservationNoise ε (fun t ω ↦ B t ω.1) η Q ∧
        (∀ i, MemLp (ε i) 4 Q) ∧ ∀ i, ∫ ω, ε i ω ^ 4 ∂Q = 3 * η ^ 4 := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  set v : ℝ≥0 := ⟨η ^ 2, sq_nonneg η⟩ with hv
  set ν : Measure (ℕ → ℝ) := Measure.infinitePi fun _ ↦ gaussianReal 0 v
  have hlaw : ∀ i, HasLaw (fun ω : Ω × (ℕ → ℝ) ↦ ω.2 i) (gaussianReal 0 v) (P.prod ν) := fun i ↦
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ gaussianReal 0 v) i).hasLaw.fun_comp
      measurePreserving_snd.hasLaw
  have hmoment : ∀ (i : ℕ) (f : ℝ → ℝ), Measurable f →
      ∫ ω, f (ω.2 i) ∂(P.prod ν) = ∫ x, f x ∂(gaussianReal 0 v) := fun i f hf ↦
    (hlaw i).integral_comp hf.aestronglyMeasurable
  refine ⟨P.prod ν, fun i ω ↦ ω.2 i, ⟨fun I ↦ (hB.hasLaw I).fun_comp
    measurePreserving_fst.hasLaw⟩, ⟨fun i ↦ (hlaw i).memLp (memLp_id_gaussianReal 2), fun i ↦ ?_,
    fun i ↦ ?_, ?_, ?_⟩, fun i ↦ (hlaw i).memLp (memLp_id_gaussianReal 4), fun i ↦ ?_⟩
  · rw [hmoment i (fun x ↦ x) measurable_id, integral_id_gaussianReal]
  · rw [hmoment i (fun x ↦ x ^ 2) (by fun_prop), integral_sq_gaussianReal, hv]
    rfl
  · rw [iIndepFun_iff_map_fun_eq_infinitePi_map (by fun_prop)]
    simp_rw [fun i ↦ (hlaw i).map_eq]
    exact measurePreserving_snd.map_eq
  · exact indepFun_prod (X := fun ω t ↦ B t ω) (Y := id) (measurable_pi_iff.2 hB.measurable)
      measurable_id
  · rw [hmoment i (fun x ↦ x ^ 4) (by fun_prop), integral_pow4_gaussianReal, hv]
    change 3 * (η ^ 2) ^ 2 = 3 * η ^ 4
    ring

/-! ## The means -/

private lemma noisyObs_sub (σ : ℝ) (B : ℝ≥0 → Ω → ℝ) (ε : ℕ → Ω → ℝ) (T : ℝ≥0) (n k i : ℕ)
    (ω : Ω) : noisyObs σ B ε T n (i + k) ω - noisyObs σ B ε T n i ω
      = σ * pathIncr B T n k i ω + (ε (i + k) ω - ε i ω) := by
  simp only [noisyObs, pathIncr]
  ring

/-- The observations are square-integrable. -/
private lemma memLp_noisyObs (hB : IsPreBrownianReal B P) (hε : IsObservationNoise ε B η P)
    (T : ℝ≥0) (n i : ℕ) : MemLp (noisyObs σ B ε T n i) 2 P :=
  (((hB.hasLaw_eval _).memLp (memLp_id_gaussianReal 2)).const_mul σ).add (hε.memLp i)

/-- The squared observed return over `k ≥ 1` cells has mean `σ² kT/n + 2η²`: the two errors count
twice whatever the length of the return. One term of `integral_sum_sq_noisy_increments`. -/
theorem integral_sq_noisyObs_sub (hB : IsPreBrownianReal B P) (hε : IsObservationNoise ε B η P)
    (T : ℝ≥0) (n i : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    ∫ ω, (noisyObs σ B ε T n (i + k) ω - noisyObs σ B ε T n i ω) ^ 2 ∂P
      = σ ^ 2 * (k * T / n) + 2 * η ^ 2 := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have hD := (memLp_pathIncr hB T n k i).const_mul σ
  have hind : ∀ j, (fun ω ↦ σ * pathIncr B T n k i ω) ⟂ᵢ[P] ε j := fun j ↦
    (hε.indepFun_pathIncr T n k i j).comp (φ := (σ * ·)) (ψ := id) (by fun_prop) measurable_id
  have h := integral_sum_sq_noisy_increments (n := 1) (dt := k * T / n) (T := k * T / n)
    (sigma := σ) (eta := η) (μ := P) (by simp) (fun _ ω ↦ σ * pathIncr B T n k i ω)
    (fun j ↦ ε (i + j * k)) (fun _ _ ↦ hD.integrable one_le_two)
    (fun j _ ↦ (hε.memLp _).integrable one_le_two) (fun _ _ ↦ hD.integrable_mul hD)
    (fun j _ ↦ (hε.memLp _).integrable_mul (hε.memLp _))
    (fun _ _ ↦ by
      rw [← unifPart_add_sub T n k i, ← ItoIsometryAdapted.integral_increment_sq hB
        (unifPart_le_add T n k i), ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun ω ↦ by simp only [pathIncr]; ring))
    (fun j _ ↦ by simp_rw [← sq]; exact hε.integral_sq _) (fun j _ ↦ hε.integral_eq_zero _)
    (fun j _ ↦ hε.iIndepFun.indepFun (by nlinarith))
    (fun j _ ↦ ⟨hind _, hind _⟩)
  simp only [range_one, sum_singleton, zero_mul, add_zero, zero_add, one_mul, Nat.cast_one] at h
  simp_rw [noisyObs_sub]
  rw [h]
  ring

private lemma integrable_sq_noisyObs_sub (hB : IsPreBrownianReal B P)
    (hε : IsObservationNoise ε B η P) (T : ℝ≥0) (n i j : ℕ) :
    Integrable (fun ω ↦ (noisyObs σ B ε T n j ω - noisyObs σ B ε T n i ω) ^ 2) P :=
  ((memLp_noisyObs hB hε T n j).sub (memLp_noisyObs hB hε T n i)).integrable_sq

/-- The observed sum of squares is integrable. -/
private lemma integrable_laggedSqSum (hB : IsPreBrownianReal B P) (hε : IsObservationNoise ε B η P)
    (T : ℝ≥0) (n k : ℕ) :
    Integrable (fun ω ↦ laggedSqSum (noisyObs σ B ε T n · ω) n k) P :=
  integrable_finsetSum _ fun i _ ↦ integrable_sq_noisyObs_sub hB hε T n i (i + k)

/-- The mean of the sum of squared returns over `k` cells. At `k = 1` it is `σ²T + 2nη²`. -/
theorem integral_laggedSqSum (hB : IsPreBrownianReal B P) (hε : IsObservationNoise ε B η P)
    (T : ℝ≥0) {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∫ ω, laggedSqSum (noisyObs σ B ε T n · ω) n k ∂P
      = ((n : ℝ) - k + 1) * (σ ^ 2 * (k * T / n) + 2 * η ^ 2) := by
  simp only [laggedSqSum]
  rw [integral_finsetSum _ fun i _ ↦ integrable_sq_noisyObs_sub hB hε T n i (i + k),
    sum_congr rfl fun i _ ↦ integral_sq_noisyObs_sub hB hε T n i hk, sum_const, card_range,
    nsmul_eq_mul, Nat.cast_sub (by omega)]
  push_cast
  ring

/-- **The two-scale estimator has no noise in its mean.** For `1 ≤ K ≤ n`,
`E[[Y,Y]⁽ᴷ⁾ − (n̄/n)[Y,Y]⁽¹⁾] = σ²T (n − K + 1)(K − 1)/(nK)`: the factor does not involve `η`, and
dividing by it (`K > 1`) gives an unbiased estimator of `σ²T`. -/
theorem integral_twoScaleVariance (hB : IsPreBrownianReal B P) (hε : IsObservationNoise ε B η P)
    (T : ℝ≥0) {n K : ℕ} (hK : 1 ≤ K) (hKn : K ≤ n) :
    ∫ ω, twoScaleVariance (noisyObs σ B ε T n · ω) n K ∂P
      = σ ^ 2 * T * (((n : ℝ) - K + 1) * (K - 1) / (n * K)) := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hK0 : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
  simp only [twoScaleVariance]
  rw [integral_sub ((integrable_laggedSqSum hB hε T n K).div_const _)
    ((integrable_laggedSqSum hB hε T n 1).const_mul _), integral_div, integral_const_mul,
    integral_laggedSqSum hB hε T hK hKn, integral_laggedSqSum hB hε T le_rfl (hK.trans hKn)]
  push_cast
  field_simp
  ring

/-- **Adjacent returns are negatively correlated by the error they share**:
`E[(Yᵢ₊₁ − Yᵢ)(Yᵢ₊₂ − Yᵢ₊₁)] = −η²`. Roll's model of the bid-ask bounce
(`covariance_rollPriceChange` in `Markets/Microstructure/RollSpread.lean`) has the same effect with
random signs of size `s/2` as the errors. -/
theorem integral_adjacent_returns (hB : IsPreBrownianReal B P) (hε : IsObservationNoise ε B η P)
    (T : ℝ≥0) (n i : ℕ) :
    ∫ ω, (noisyObs σ B ε T n (i + 1) ω - noisyObs σ B ε T n i ω)
      * (noisyObs σ B ε T n (i + 2) ω - noisyObs σ B ε T n (i + 1) ω) ∂P = -η ^ 2 := by
  have hint : ∀ i k, Integrable
      (fun ω ↦ (noisyObs σ B ε T n (i + k) ω - noisyObs σ B ε T n i ω) ^ 2) P := fun i k ↦
    integrable_sq_noisyObs_sub hB hε T n i (i + k)
  have hre : ∀ ω, (noisyObs σ B ε T n (i + 1) ω - noisyObs σ B ε T n i ω)
      * (noisyObs σ B ε T n (i + 2) ω - noisyObs σ B ε T n (i + 1) ω)
      = ((noisyObs σ B ε T n (i + 2) ω - noisyObs σ B ε T n i ω) ^ 2
        - (noisyObs σ B ε T n (i + 1) ω - noisyObs σ B ε T n i ω) ^ 2
        - (noisyObs σ B ε T n (i + 1 + 1) ω - noisyObs σ B ε T n (i + 1) ω) ^ 2) / 2 :=
    fun ω ↦ by ring
  simp_rw [hre]
  rw [integral_div, integral_sub (by exact (hint i 2).sub (hint i 1)) (hint (i + 1) 1),
    integral_sub (hint i 2) (hint i 1), integral_sq_noisyObs_sub hB hε T n i one_le_two,
    integral_sq_noisyObs_sub hB hε T n i le_rfl, integral_sq_noisyObs_sub hB hε T n (i + 1) le_rfl]
  push_cast
  ring

/-- **The realised variance corrected by the products of adjacent returns** has mean `σ²T + 2η²`.
The bias `2nη²` of the realised variance has become `2η²`, which does not grow with `n`. -/
theorem integral_realisedVariance_add_adjacent (hB : IsPreBrownianReal B P)
    (hε : IsObservationNoise ε B η P) (T : ℝ≥0) {n : ℕ} (hn : 1 ≤ n) :
    ∫ ω, (laggedSqSum (noisyObs σ B ε T n · ω) n 1 + 2 * ∑ i ∈ range (n - 1),
      (noisyObs σ B ε T n (i + 1) ω - noisyObs σ B ε T n i ω)
        * (noisyObs σ B ε T n (i + 2) ω - noisyObs σ B ε T n (i + 1) ω)) ∂P
      = σ ^ 2 * T + 2 * η ^ 2 := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hint : ∀ i ∈ range (n - 1), Integrable
      (fun ω ↦ (noisyObs σ B ε T n (i + 1) ω - noisyObs σ B ε T n i ω)
        * (noisyObs σ B ε T n (i + 2) ω - noisyObs σ B ε T n (i + 1) ω)) P := fun i _ ↦
    ((memLp_noisyObs hB hε T n (i + 1)).sub (memLp_noisyObs hB hε T n i)).integrable_mul
      ((memLp_noisyObs hB hε T n (i + 2)).sub (memLp_noisyObs hB hε T n (i + 1)))
  rw [integral_add (integrable_laggedSqSum hB hε T n 1)
    ((integrable_finsetSum _ hint).const_mul 2), integral_const_mul, integral_finsetSum _ hint,
    integral_laggedSqSum hB hε T le_rfl hn,
    sum_congr rfl fun i _ ↦ integral_adjacent_returns hB hε T n i, sum_const, card_range,
    nsmul_eq_mul, Nat.cast_sub hn]
  push_cast
  field_simp
  ring

/-! ## The mean square errors -/

/-- **The mean square error of the sum of squared returns over `k` cells** about its mean. With
fourth moments of the errors at most `M`, it is at most `24 (σ⁴T²k³/n + 2σ²η²kT + nM)`. The centred
sum is split into the path, the products of path and error, and the errors; in each part the terms
are orthogonal, at lag `k` for the path and at lag `1` for the others. -/
theorem integral_sq_laggedSqSum_sub_le (hB : IsPreBrownianReal B P)
    (hε : IsObservationNoise ε B η P) (h4 : ∀ i, MemLp (ε i) 4 P)
    (hM : ∀ i, ∫ ω, ε i ω ^ 4 ∂P ≤ M) (T : ℝ≥0) {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∫ ω, (laggedSqSum (noisyObs σ B ε T n · ω) n k
      - ((n : ℝ) - k + 1) * (σ ^ 2 * (k * T / n) + 2 * η ^ 2)) ^ 2 ∂P
      ≤ 24 * (σ ^ 4 * T ^ 2 * k ^ 3 / n + 2 * σ ^ 2 * η ^ 2 * k * T + n * M) := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set δ : ℝ := k * T / n with hδ
  have hδ0 : 0 ≤ δ := by positivity
  set m := n + 1 - k with hm
  have hmn : (m : ℝ) ≤ n := by exact_mod_cast (by omega : m ≤ n)
  have hηM : η ^ 4 ≤ M := by
    have h := hε.integral_sq_sub_sq h4 0
    have : 0 ≤ ∫ ω, (ε 0 ω ^ 2 - η ^ 2) ^ 2 ∂P := integral_nonneg fun ω ↦ sq_nonneg _
    linarith [hM 0]
  let S : Fin 6 → ℕ → Ω → ℝ := ![fun i ω ↦ pathIncr B T n k i ω ^ 2 - δ,
    fun i ω ↦ pathIncr B T n k i ω * ε (i + k) ω, fun i ω ↦ pathIncr B T n k i ω * ε i ω,
    fun i ω ↦ ε (i + k) ω ^ 2 - η ^ 2, fun i ω ↦ ε i ω ^ 2 - η ^ 2,
    fun i ω ↦ ε (i + k) ω * ε i ω]
  let a : Fin 6 → ℝ := ![σ ^ 2, 2 * σ, -(2 * σ), 1, 1, -2]
  have hL : ∀ j i, MemLp (S j i) 2 P := by
    intro j i
    fin_cases j
    · exact memLp_increment_sq_centered_two hB _ _ _
    · exact hε.memLp_pathIncr_mul hB T n k i _
    · exact hε.memLp_pathIncr_mul hB T n k i _
    · exact (memLp_two_sq_of_memLp_four (h4 _)).sub (memLp_const _)
    · exact (memLp_two_sq_of_memLp_four (h4 _)).sub (memLp_const _)
    · exact hε.memLp_mul (by omega)
  have hdecomp : ∀ ω, laggedSqSum (noisyObs σ B ε T n · ω) n k
      - ((n : ℝ) - k + 1) * (σ ^ 2 * δ + 2 * η ^ 2) = ∑ j, a j * ∑ i ∈ range m, S j i ω := by
    intro ω
    have hcast : (n : ℝ) - k + 1 = m := by
      rw [hm, Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [hcast, ← nsmul_eq_mul, ← card_range m, ← sum_const, card_range,
      laggedSqSum, ← hm, ← sum_sub_distrib]
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [noisyObs_sub]
    simp only [Fin.sum_univ_six, S, a, Matrix.cons_val]
    ring
  have hpath : ∫ ω, (∑ i ∈ range m, S 0 i ω) ^ 2 ∂P ≤ m * ((2 * k - 1 : ℕ) * (2 * δ ^ 2)) := by
    simpa only [card_range] using integral_sq_sum_le_of_lag (s := range m) (k := k) (hL 0)
      (fun i ↦ by
        have h := integral_increment_sq_centered hB (unifPart_le_add T n k i)
        rw [unifPart_add_sub] at h
        exact h.le)
      (fun i j hij ↦ integral_sq_pathIncr_centred_mul hB T n hij)
  have hone : ∀ (j : Fin 6) (C : ℝ), (∀ i, ∫ ω, S j i ω ^ 2 ∂P ≤ C) →
      (∀ i l, i < l → ∫ ω, S j i ω * S j l ω ∂P = 0) →
      ∫ ω, (∑ i ∈ range m, S j i ω) ^ 2 ∂P ≤ m * C := by
    intro j C hC h0
    simpa using integral_sq_sum_le_of_lag (s := range m) (k := 1) (hL j) hC h0
  have hcross1 := hone 1 (δ * η ^ 2) (fun i ↦ (hε.integral_sq_pathIncr_mul hB T n k i _).le)
    fun i l hil ↦ hε.integral_pathIncr_mul_mul hB T n k i l (by omega)
  have hcross2 := hone 2 (δ * η ^ 2) (fun i ↦ (hε.integral_sq_pathIncr_mul hB T n k i _).le)
    fun i l hil ↦ hε.integral_pathIncr_mul_mul hB T n k i l hil.ne
  have hnoise1 := hone 3 (M - η ^ 4)
    (fun i ↦ (hε.integral_sq_sub_sq h4 _).trans_le (sub_le_sub_right (hM _) _))
    fun i l hil ↦ hε.integral_sq_sub_mul (by omega)
  have hnoise2 := hone 4 (M - η ^ 4)
    (fun i ↦ (hε.integral_sq_sub_sq h4 _).trans_le (sub_le_sub_right (hM _) _))
    fun i l hil ↦ hε.integral_sq_sub_mul hil.ne
  have hnoise3 := hone 5 (η ^ 4) (fun i ↦ (hε.integral_sq_mul (by omega)).le)
    fun i l hil ↦ hε.integral_mul_mul hk hil
  have hLsum : ∀ j, Integrable (fun ω ↦ (a j * ∑ i ∈ range m, S j i ω) ^ 2) P := fun j ↦
    ((memLp_finsetSum _ fun i _ ↦ hL j i).const_mul (a j)).integrable_sq
  calc ∫ ω, (laggedSqSum (noisyObs σ B ε T n · ω) n k
        - ((n : ℝ) - k + 1) * (σ ^ 2 * δ + 2 * η ^ 2)) ^ 2 ∂P
      ≤ ∫ ω, 6 * ∑ j, (a j * ∑ i ∈ range m, S j i ω) ^ 2 ∂P := by
        refine integral_mono_of_nonneg (ae_of_all _ fun ω ↦ sq_nonneg _)
          ((integrable_finsetSum _ fun j _ ↦ hLsum j).const_mul 6) (ae_of_all _ fun ω ↦ ?_)
        change (_ : ℝ) ^ 2 ≤ _
        rw [hdecomp ω]
        simpa using sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin 6)))
          (f := fun j ↦ a j * ∑ i ∈ range m, S j i ω)
    _ = 6 * ∑ j, a j ^ 2 * ∫ ω, (∑ i ∈ range m, S j i ω) ^ 2 ∂P := by
        rw [integral_const_mul, integral_finsetSum _ fun j _ ↦ hLsum j]
        simp_rw [mul_pow, integral_const_mul]
    _ ≤ 6 * (σ ^ 4 * (m * ((2 * k - 1 : ℕ) * (2 * δ ^ 2))) + 8 * σ ^ 2 * (m * (δ * η ^ 2))
          + 2 * (m * (M - η ^ 4)) + 4 * (m * η ^ 4)) := by
        simp only [Fin.sum_univ_six, a, Matrix.cons_val]
        have h0 := mul_le_mul_of_nonneg_left hpath (by positivity : 0 ≤ (σ ^ 2) ^ 2)
        have h1 := mul_le_mul_of_nonneg_left hcross1 (by positivity : 0 ≤ (2 * σ) ^ 2)
        have h2 := mul_le_mul_of_nonneg_left hcross2 (by positivity : 0 ≤ (-(2 * σ)) ^ 2)
        linarith
    _ ≤ 6 * (σ ^ 4 * (n * (2 * k * (2 * δ ^ 2))) + 8 * σ ^ 2 * (n * (δ * η ^ 2))
          + 4 * (n * M)) := by
        have hcast : ((2 * k - 1 : ℕ) : ℝ) ≤ 2 * k := by exact_mod_cast Nat.sub_le _ _
        have hnm : (m : ℝ) * (M - η ^ 4) + 2 * (m * η ^ 4) ≤ 2 * (n * M) := by
          nlinarith [mul_le_mul hmn hηM (by positivity) hn0.le,
            mul_le_mul_of_nonneg_right hmn ((by positivity : 0 ≤ η ^ 4).trans hηM)]
        have h1 : (m : ℝ) * ((2 * k - 1 : ℕ) * (2 * δ ^ 2)) ≤ n * (2 * k * (2 * δ ^ 2)) := by
          gcongr
        have h2 : (m : ℝ) * (δ * η ^ 2) ≤ n * (δ * η ^ 2) := by gcongr
        have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ σ ^ 4)
        have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 8 * σ ^ 2)
        linarith
    _ = 24 * (σ ^ 4 * T ^ 2 * k ^ 3 / n + 2 * σ ^ 2 * η ^ 2 * k * T + n * M) := by
        rw [hδ]
        field_simp
        ring

/-- With fourth moments of the errors, the sum of squared returns is square-integrable. -/
private lemma memLp_laggedSqSum (hB : IsPreBrownianReal B P) (h4 : ∀ i, MemLp (ε i) 4 P) (T : ℝ≥0)
    (n k : ℕ) : MemLp (fun ω ↦ laggedSqSum (noisyObs σ B ε T n · ω) n k) 2 P := by
  have hY : ∀ i, MemLp (noisyObs σ B ε T n i) 4 P := fun i ↦
    (((hB.hasLaw_eval _).memLp (memLp_id_gaussianReal 4)).const_mul σ).add (h4 i)
  exact memLp_finsetSum _ fun i _ ↦ memLp_two_sq_of_memLp_four ((hY (i + k)).sub (hY i))

/-- With fourth moments of the errors, the two-scale estimator is square-integrable, so the
integrals of its squared error below are finite. -/
private lemma memLp_twoScaleVariance (hB : IsPreBrownianReal B P) (h4 : ∀ i, MemLp (ε i) 4 P)
    (T : ℝ≥0) (n K : ℕ) : MemLp (fun ω ↦ twoScaleVariance (noisyObs σ B ε T n · ω) n K) 2 P := by
  have h := ((memLp_laggedSqSum (σ := σ) hB h4 T n K).const_mul (K : ℝ)⁻¹).sub
    ((memLp_laggedSqSum (σ := σ) hB h4 T n 1).const_mul (((n : ℝ) - K + 1) / K / n))
  refine h.ae_eq (ae_of_all _ fun ω ↦ ?_)
  simp only [Pi.sub_apply, twoScaleVariance]
  ring

/-- **The mean square error of the two-scale estimator** about its mean, for `1 ≤ K ≤ n` and fourth
moments of the errors at most `M`: at most `96 (σ⁴T²K/n + 2σ²η²T/K + nM/K²)`. The first term is the
cost of long returns, the last the cost of the noise that was cancelled in the mean; at
`K = c n^{2/3}` both are of order `n^{-1/3}`. -/
theorem integral_sq_twoScaleVariance_sub_le (hB : IsPreBrownianReal B P)
    (hε : IsObservationNoise ε B η P) (h4 : ∀ i, MemLp (ε i) 4 P)
    (hM : ∀ i, ∫ ω, ε i ω ^ 4 ∂P ≤ M) (T : ℝ≥0) {n K : ℕ} (hK : 1 ≤ K) (hKn : K ≤ n) :
    ∫ ω, (twoScaleVariance (noisyObs σ B ε T n · ω) n K
      - σ ^ 2 * T * (((n : ℝ) - K + 1) * (K - 1) / (n * K))) ^ 2 ∂P
      ≤ 96 * (σ ^ 4 * T ^ 2 * (K / n) + 2 * σ ^ 2 * η ^ 2 * T * (1 / K) + M * (n / K ^ 2)) := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hKn' : (K : ℝ) ≤ n := by exact_mod_cast hKn
  have hM0 : 0 ≤ M := (integral_nonneg fun ω ↦ by positivity).trans (hM 0)
  set A : ℕ → Ω → ℝ := fun k ω ↦ laggedSqSum (noisyObs σ B ε T n · ω) n k
    - ((n : ℝ) - k + 1) * (σ ^ 2 * (k * T / n) + 2 * η ^ 2) with hA
  have hAi : ∀ k, Integrable (fun ω ↦ A k ω ^ 2) P := fun k ↦
    ((memLp_laggedSqSum hB h4 T n k).sub (memLp_const _)).integrable_sq
  have hAK : ∫ ω, A K ω ^ 2 ∂P ≤ _ :=
    integral_sq_laggedSqSum_sub_le (σ := σ) hB hε h4 hM T hK hKn
  have hA1 : ∫ ω, A 1 ω ^ 2 ∂P ≤ _ :=
    integral_sq_laggedSqSum_sub_le (σ := σ) hB hε h4 hM T le_rfl (hK.trans hKn)
  set b := ((n : ℝ) - K + 1) / n with hb
  have hb0 : 0 ≤ b := div_nonneg (by linarith) hn0.le
  have hb1 : b ^ 2 ≤ 1 := pow_le_one₀ hb0 ((div_le_one hn0).2 (by linarith))
  have hsplit : ∀ ω, twoScaleVariance (noisyObs σ B ε T n · ω) n K
      - σ ^ 2 * T * (((n : ℝ) - K + 1) * (K - 1) / (n * K)) = (A K ω - b * A 1 ω) / K := by
    intro ω
    simp only [twoScaleVariance, hA, hb]
    push_cast
    field_simp
    ring
  calc _ ≤ ∫ ω, 2 / (K : ℝ) ^ 2 * (A K ω ^ 2 + A 1 ω ^ 2) ∂P := by
        refine integral_mono_of_nonneg (ae_of_all _ fun ω ↦ sq_nonneg _)
          (((hAi K).add (hAi 1)).const_mul _) (ae_of_all _ fun ω ↦ ?_)
        have hle : (A K ω - b * A 1 ω) ^ 2 ≤ 2 * (A K ω ^ 2 + A 1 ω ^ 2) := by
          linarith [sq_nonneg (A K ω + b * A 1 ω),
            mul_le_mul_of_nonneg_right hb1 (sq_nonneg (A 1 ω))]
        change (_ : ℝ) ^ 2 ≤ 2 / (K : ℝ) ^ 2 * (A K ω ^ 2 + A 1 ω ^ 2)
        rw [hsplit ω, div_pow, div_mul_eq_mul_div (2 : ℝ)]
        exact div_le_div_of_nonneg_right hle (sq_nonneg _)
    _ = 2 / (K : ℝ) ^ 2 * (∫ ω, A K ω ^ 2 ∂P + ∫ ω, A 1 ω ^ 2 ∂P) := by
        rw [integral_const_mul, integral_add (hAi K) (hAi 1)]
    _ ≤ 2 / (K : ℝ) ^ 2 * (2 * (24 * (σ ^ 4 * T ^ 2 * K ^ 3 / n + 2 * σ ^ 2 * η ^ 2 * K * T
          + n * M))) := by
        have h1 : 24 * (σ ^ 4 * T ^ 2 * ((1 : ℕ) : ℝ) ^ 3 / n
            + 2 * σ ^ 2 * η ^ 2 * ((1 : ℕ) : ℝ) * T + n * M)
            ≤ 24 * (σ ^ 4 * T ^ 2 * K ^ 3 / n + 2 * σ ^ 2 * η ^ 2 * K * T + n * M) := by
          rw [Nat.cast_one]
          gcongr
        gcongr
        linarith [hAK, hA1.trans h1]
    _ = _ := by
        field_simp
        ring

/-! ## Consistency -/

private lemma tendsto_twoScale_mse (hB : IsPreBrownianReal B P)
    (hε : IsObservationNoise ε B η P) (h4 : ∀ i, MemLp (ε i) 4 P)
    (hM : ∀ i, ∫ ω, ε i ω ^ 4 ∂P ≤ M) (T : ℝ≥0) {K : ℕ → ℕ} (hK : ∀ᶠ n in atTop, 1 ≤ K n)
    (hKn : Tendsto (fun n ↦ (K n : ℝ) / n) atTop (𝓝 0))
    (hnK : Tendsto (fun n : ℕ ↦ (n : ℝ) / K n ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) - K n + 1) * (K n - 1) / (n * K n)) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ ↦ ∫ ω, (twoScaleVariance (noisyObs σ B ε T n · ω) n (K n)
      - σ ^ 2 * T * (((n : ℝ) - K n + 1) * (K n - 1) / (n * K n))) ^ 2 ∂P) atTop (𝓝 0) := by
  have hinv : Tendsto (fun n ↦ 1 / (K n : ℝ)) atTop (𝓝 0) := by
    refine (by simpa using hKn.mul hnK : Tendsto _ atTop (𝓝 (0 : ℝ))).congr' ?_
    filter_upwards [hK, eventually_gt_atTop 0] with n h1 h2
    have : (K n : ℝ) ≠ 0 := by exact_mod_cast (by omega : K n ≠ 0)
    have : (n : ℝ) ≠ 0 := by exact_mod_cast h2.ne'
    field_simp
  constructor
  · have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub hKn).add
      (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)) |>.mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv)
    rw [sub_zero, add_zero, mul_one] at h
    refine h.congr' ?_
    filter_upwards [hK, eventually_gt_atTop 0] with n h1 h2
    have : (K n : ℝ) ≠ 0 := by exact_mod_cast (by omega : K n ≠ 0)
    have : (n : ℝ) ≠ 0 := by exact_mod_cast h2.ne'
    field_simp
  · have h := (((hKn.const_mul (σ ^ 4 * (T : ℝ) ^ 2)).add
      (hinv.const_mul (2 * σ ^ 2 * η ^ 2 * T))).add (hnK.const_mul M)).const_mul 96
    simp only [mul_zero, add_zero] at h
    refine squeeze_zero' (Eventually.of_forall fun n ↦ integral_nonneg fun ω ↦ sq_nonneg _) ?_ h
    filter_upwards [hK, hKn.eventually_lt_const one_pos, eventually_gt_atTop 0] with n h1 h2 h3
    have hle : K n ≤ n := by
      exact_mod_cast ((div_lt_one (by exact_mod_cast h3 : (0 : ℝ) < n)).1 h2).le
    exact integral_sq_twoScaleVariance_sub_le hB hε h4 hM T h1 hle

/-- **The two-scale estimator recovers the variance of the path.** Along scales with `K/n → 0` and
`n/K² → 0`, and with fourth moments of the errors bounded, it converges to `σ²T` in `L²`. -/
theorem tendsto_twoScaleVariance (hB : IsPreBrownianReal B P)
    (hε : IsObservationNoise ε B η P) (h4 : ∀ i, MemLp (ε i) 4 P)
    (hM : ∀ i, ∫ ω, ε i ω ^ 4 ∂P ≤ M) (T : ℝ≥0) {K : ℕ → ℕ} (hK : ∀ᶠ n in atTop, 1 ≤ K n)
    (hKn : Tendsto (fun n ↦ (K n : ℝ) / n) atTop (𝓝 0))
    (hnK : Tendsto (fun n : ℕ ↦ (n : ℝ) / K n ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ ω, (twoScaleVariance (noisyObs σ B ε T n · ω) n (K n)
      - σ ^ 2 * T) ^ 2 ∂P) atTop (𝓝 0) := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  obtain ⟨hf, hmse⟩ := tendsto_twoScale_mse (σ := σ) hB hε h4 hM T hK hKn hnK
  set f : ℕ → ℝ := fun n ↦ ((n : ℝ) - K n + 1) * (K n - 1) / (n * K n) with hfdef
  have hbias : Tendsto (fun n ↦ 2 * (σ ^ 2 * T * (f n - 1)) ^ 2) atTop (𝓝 0) := by
    simpa using (((hf.sub_const 1).const_mul (σ ^ 2 * (T : ℝ))).pow 2).const_mul 2
  refine squeeze_zero (fun n ↦ integral_nonneg fun ω ↦ sq_nonneg _) (fun n ↦ ?_)
    (by simpa using (hmse.const_mul 2).add hbias)
  have hi : Integrable (fun ω ↦ (twoScaleVariance (noisyObs σ B ε T n · ω) n (K n)
      - σ ^ 2 * T * f n) ^ 2) P :=
    ((memLp_twoScaleVariance hB h4 T n (K n)).sub (memLp_const _)).integrable_sq
  calc _ ≤ ∫ ω, (2 * (twoScaleVariance (noisyObs σ B ε T n · ω) n (K n) - σ ^ 2 * T * f n) ^ 2
        + 2 * (σ ^ 2 * T * (f n - 1)) ^ 2) ∂P := by
        refine integral_mono_of_nonneg (ae_of_all _ fun ω ↦ sq_nonneg _)
          ((hi.const_mul 2).add (integrable_const _)) (ae_of_all _ fun ω ↦ ?_)
        have h := add_sq_le (a := twoScaleVariance (noisyObs σ B ε T n · ω) n (K n)
          - σ ^ 2 * T * f n) (b := σ ^ 2 * T * (f n - 1))
        rw [mul_add] at h
        convert h using 2
        ring
    _ = _ := by
        rw [integral_add (hi.const_mul 2) (integrable_const _), integral_const_mul, integral_const,
          probReal_univ, one_smul]

/-- **The unbiased version** of the two-scale estimator, divided by
`(n − K + 1)(K − 1)/(nK)`, converges to `σ²T` in `L²` as well. The factor is the exact one for a
constant volatility. The small-sample factor of the paper, `1 − n̄/n = (n + 1)(K − 1)/(nK)`, has the
same limit. -/
theorem tendsto_twoScaleVariance_div (hB : IsPreBrownianReal B P)
    (hε : IsObservationNoise ε B η P) (h4 : ∀ i, MemLp (ε i) 4 P)
    (hM : ∀ i, ∫ ω, ε i ω ^ 4 ∂P ≤ M) (T : ℝ≥0) {K : ℕ → ℕ} (hK : ∀ᶠ n in atTop, 1 ≤ K n)
    (hKn : Tendsto (fun n ↦ (K n : ℝ) / n) atTop (𝓝 0))
    (hnK : Tendsto (fun n : ℕ ↦ (n : ℝ) / K n ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ ∫ ω, (twoScaleVariance (noisyObs σ B ε T n · ω) n (K n)
      / (((n : ℝ) - K n + 1) * (K n - 1) / (n * K n)) - σ ^ 2 * T) ^ 2 ∂P) atTop (𝓝 0) := by
  obtain ⟨hf, hmse⟩ := tendsto_twoScale_mse (σ := σ) hB hε h4 hM T hK hKn hnK
  have h := ((hf.pow 2).inv₀ (by norm_num)).mul hmse
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [hf.eventually_ne one_ne_zero] with n hn
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  change _ * _ ^ 2 = (_ : ℝ) ^ 2
  rw [div_sub' hn, div_pow _ (_ / _), mul_comm (σ ^ 2 * (T : ℝ)), ← div_eq_inv_mul]

/-- **The scale `K ~ c n^{2/3}`** of Zhang, Mykland and Aït-Sahalia balances the two errors, and
the two-scale estimator converges to `σ²T` in `L²` along it. -/
theorem tendsto_twoScaleVariance_of_two_thirds (hB : IsPreBrownianReal B P)
    (hε : IsObservationNoise ε B η P) (h4 : ∀ i, MemLp (ε i) 4 P)
    (hM : ∀ i, ∫ ω, ε i ω ^ 4 ∂P ≤ M) (T : ℝ≥0) {K : ℕ → ℕ} {c : ℝ} (hc : 0 < c)
    (hK : Tendsto (fun n : ℕ ↦ (K n : ℝ) / (n : ℝ) ^ (2 / 3 : ℝ)) atTop (𝓝 c)) :
    Tendsto (fun n ↦ ∫ ω, (twoScaleVariance (noisyObs σ B ε T n · ω) n (K n)
      - σ ^ 2 * T) ^ 2 ∂P) atTop (𝓝 0) := by
  have hthird : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 3) : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop
  have hpos : ∀ᶠ n in atTop, 1 ≤ K n := by
    filter_upwards [hK.eventually_const_lt hc] with n hn
    refine Nat.one_le_iff_ne_zero.2 fun h0 ↦ ?_
    simp [h0] at hn
  refine tendsto_twoScaleVariance hB hε h4 hM T hpos ?_ ?_
  · refine (by simpa using hK.mul hthird : Tendsto _ atTop (𝓝 (0 : ℝ))).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    rw [Real.rpow_neg hn0.le, ← div_eq_mul_inv, div_div, ← Real.rpow_add hn0]
    norm_num
  · refine (by simpa using ((hK.pow 2).inv₀ (by positivity)).mul hthird :
      Tendsto _ atTop (𝓝 (0 : ℝ))).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have h : ((n : ℝ) ^ (2 / 3 : ℝ)) ^ 2 * (n : ℝ) ^ (-(1 / 3) : ℝ) = n := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le, ← Real.rpow_add hn0]
      norm_num
    rw [div_pow, inv_div, div_mul_eq_mul_div, ← one_div, h]

/-- **What the ordinary realised variance measures under noise.** Divided by the number of returns,
it converges in `L²` to `2η²`: at high frequency it estimates the noise, not the path. -/
theorem tendsto_realisedVariance_div (hB : IsPreBrownianReal B P)
    (hε : IsObservationNoise ε B η P) (h4 : ∀ i, MemLp (ε i) 4 P)
    (hM : ∀ i, ∫ ω, ε i ω ^ 4 ∂P ≤ M) (T : ℝ≥0) :
    Tendsto (fun n : ℕ ↦ ∫ ω, (laggedSqSum (noisyObs σ B ε T n · ω) n 1 / n - 2 * η ^ 2) ^ 2 ∂P)
      atTop (𝓝 0) := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have h0 := tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)
  have hlim : Tendsto (fun n : ℕ ↦ 2 * (24 * (σ ^ 4 * T ^ 2 * (1 / n : ℝ) ^ 3
      + 2 * σ ^ 2 * η ^ 2 * T * (1 / n : ℝ) ^ 2 + M * (1 / n)))
      + 2 * (σ ^ 2 * T * (1 / n : ℝ)) ^ 2) atTop (𝓝 0) := by
    have h := (((((h0.pow 3).const_mul (σ ^ 4 * (T : ℝ) ^ 2)).add
      ((h0.pow 2).const_mul (2 * σ ^ 2 * η ^ 2 * T))).add
      (h0.const_mul M)).const_mul 24).const_mul 2 |>.add
      (((h0.const_mul (σ ^ 2 * (T : ℝ))).pow 2).const_mul 2)
    simpa using h
  refine squeeze_zero' (Eventually.of_forall fun n ↦ integral_nonneg fun ω ↦ sq_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hle := integral_sq_laggedSqSum_sub_le (σ := σ) hB hε h4 hM T le_rfl hn
  set A : Ω → ℝ := fun ω ↦ laggedSqSum (noisyObs σ B ε T n · ω) n 1
    - ((n : ℝ) - (1 : ℕ) + 1) * (σ ^ 2 * ((1 : ℕ) * T / n) + 2 * η ^ 2) with hA
  have hi : Integrable (fun ω ↦ A ω ^ 2) P :=
    ((memLp_laggedSqSum hB h4 T n 1).sub (memLp_const _)).integrable_sq
  calc _ ≤ ∫ ω, (2 * (1 / n : ℝ) ^ 2 * A ω ^ 2 + 2 * (σ ^ 2 * T * (1 / n : ℝ)) ^ 2) ∂P := by
        refine integral_mono_of_nonneg (ae_of_all _ fun ω ↦ sq_nonneg _)
          ((hi.const_mul _).add (integrable_const _)) (ae_of_all _ fun ω ↦ ?_)
        have hsplit : laggedSqSum (noisyObs σ B ε T n · ω) n 1 / n - 2 * η ^ 2
            = 1 / n * A ω + σ ^ 2 * T * (1 / n) := by
          simp only [hA, Nat.cast_one]
          field_simp
          ring
        have h := add_sq_le (a := 1 / n * A ω) (b := σ ^ 2 * T * (1 / n : ℝ))
        change (_ : ℝ) ^ 2 ≤ 2 * (1 / n : ℝ) ^ 2 * A ω ^ 2 + 2 * (σ ^ 2 * T * (1 / n : ℝ)) ^ 2
        rw [hsplit]
        linarith
    _ = 2 * (1 / n : ℝ) ^ 2 * ∫ ω, A ω ^ 2 ∂P + 2 * (σ ^ 2 * T * (1 / n : ℝ)) ^ 2 := by
        rw [integral_add (hi.const_mul _) (integrable_const _), integral_const_mul, integral_const,
          probReal_univ, one_smul]
    _ ≤ 2 * (1 / n : ℝ) ^ 2 * (24 * (σ ^ 4 * T ^ 2 * (1 : ℕ) ^ 3 / n
          + 2 * σ ^ 2 * η ^ 2 * (1 : ℕ) * T + n * M)) + 2 * (σ ^ 2 * T * (1 / n : ℝ)) ^ 2 := by
        gcongr
    _ = _ := by
        push_cast
        field_simp

end MathFinLib
