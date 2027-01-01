/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Probability.Dependence.IncrementFiltration
public import MathFinLib.Probability.Dependence.IndepPast
public import MathFinLib.Probability.Jumps.EsscherIncrements
public import MathFinLib.Probability.Martingales.EquivMeasure
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Basic

/-!
# Tilting a sequence of independent standard normal variables

Let `ε₀, ε₁, …` be measurable, independent and standard normal under a probability measure `P`,
let `λ` be a constant, and let `Q` be `P` with a density proportional to
`exp (−λ (ε₀ + ⋯ + ε_{n−1}))`. This is the discrete Girsanov change of measure: `Q` is equivalent
to `P`, the `ε_t + λ` are independent under `Q`, and the first `n` of them are standard normal.

It is the Esscher transform of a process with independent increments
(`Probability/Jumps/EsscherIncrements.lean`) applied to the partial sums of the `ε_t`.

## Main results

* `integrable_exp_mul_sum_gaussian`: `exp (c (ε₀ + ⋯ + ε_{n−1}))` is integrable under `P`.
* `isEquivProbMeasure_tilted_sum_gaussian`: `Q` is a probability measure equivalent to `P`.
* `indep_tilted_sum_gaussian`: under `Q`, `ε_t` is independent of the first `t` variables.
* `iIndepFun_add_tilted_sum_gaussian`: the `ε_t + λ` are independent under `Q`.
* `hasLaw_add_tilted_sum_gaussian`: for `t < n`, `ε_t + λ` is standard normal under `Q`.

## References

* [H. U. Gerber and E. S. W. Shiu, *Option pricing by Esscher transforms*][GerberShiu1994]

## Tags

discrete Girsanov theorem, Esscher transform, exponential tilting, independent normal variables,
change of measure, MSC 60G42, MSC 60E05
-/

@[expose] public section

namespace MathFinLib

open Finset MeasureTheory ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ε : ℕ → Ω → ℝ} {lam : ℝ} (hε : ∀ t, Measurable (ε t)) (hind : iIndepFun ε P)
  (hlaw : ∀ t, HasLaw (ε t) (gaussianReal 0 1) P)
include hε hind hlaw

/-- The exponential of a multiple of `ε₀ + ⋯ + ε_{n−1}` is integrable, for independent standard
normal `ε_t`. -/
theorem integrable_exp_mul_sum_gaussian (c : ℝ) (n : ℕ) :
    Integrable (fun ω ↦ Real.exp (c * ∑ i ∈ range n, ε i ω)) P := by
  have := hind.integrable_exp_mul_sum (t := c) hε (s := range n) fun i _ ↦ by
    have h := integrable_exp_mul_gaussianReal (μ := 0) (v := 1) c
    rw [← (hlaw i).map_eq] at h
    exact h.comp_measurable (hε i)
  simpa only [Finset.sum_apply] using this

/-- `P` tilted by `exp (−λ (ε₀ + ⋯ + ε_{n−1}))` is a probability measure equivalent to `P`, for
measurable `ε_t` that are independent and standard normal under the probability measure `P`. -/
theorem isEquivProbMeasure_tilted_sum_gaussian (n : ℕ) :
    IsEquivProbMeasure P (P.tilted fun ω ↦ -lam * ∑ i ∈ range n, ε i ω) :=
  isEquivProbMeasure_tilted (integrable_exp_mul_sum_gaussian hε hind hlaw (-lam) n)

/-- Under `P` tilted by `exp (−λ (ε₀ + ⋯ + ε_{n−1}))` the variable `ε_t` is independent of the
first `t` variables, for every `t`. -/
theorem indep_tilted_sum_gaussian (n t : ℕ) :
    Indep (MeasurableSpace.comap (ε t) inferInstance) (incrementFiltration ε hε t)
      (P.tilted fun ω ↦ -lam * ∑ i ∈ range n, ε i ω) := by
  have hint := integrable_exp_mul_sum_gaussian hε hind hlaw (-lam) n
  have h1 : ∀ s : ℕ, (fun ω ↦ ∑ i ∈ range (s + 1), ε i ω - ∑ i ∈ range s, ε i ω) = ε s :=
    fun s ↦ funext fun ω ↦ sum_range_succ_sub_sum (ε · ω)
  rcases lt_or_ge t n with h | h
  · have := indep_increment_tilted (L := AddMonoidHom.mulLeft (-lam))
      (adapted_sum_incrementFiltration hε)
      (measurable_const_mul _) t.le_succ (indep_sum_sub_incrementFiltration hε hind t.le_succ)
      (indep_sum_sub_incrementFiltration hε hind h) hint
    simp only [h1] at this
    exact this
  · have := indep_tilted_add (μ := P) (D := ε t) (f := fun _ ↦ 0) ((incrementFiltration ε hε).le t)
      (((adapted_sum_incrementFiltration hε n).mono
        ((incrementFiltration ε hε).mono h) le_rfl).const_mul (-lam)) (hε t) measurable_const
      (by simpa only [h1] using indep_sum_sub_incrementFiltration hε hind t.le_succ)
      (by simpa only [add_zero] using hint)
    simp only [add_zero] at this
    exact this

/-- **The shifted variables are independent under the tilted measure**: the `ε_t + λ`, for all
`t`, are independent under `P` tilted by `exp (−λ (ε₀ + ⋯ + ε_{n−1}))`, for every `n`. -/
theorem iIndepFun_add_tilted_sum_gaussian (n : ℕ) :
    iIndepFun (fun t ω ↦ ε t ω + lam) (P.tilted fun ω ↦ -lam * ∑ i ∈ range n, ε i ω) := by
  have := (isEquivProbMeasure_tilted_sum_gaussian (lam := lam) hε hind hlaw n).isProb
  exact (iIndepFun_of_indep_past (𝒢 := incrementFiltration ε hε) (incrementFiltration ε hε).mono'
    (fun t ↦ measurable_incrementFiltration hε t.lt_succ_self)
    (indep_tilted_sum_gaussian hε hind hlaw n)).comp (fun _ x ↦ x + lam) fun _ ↦ by fun_prop

/-- **The shifted variables are standard normal under the tilted measure up to the horizon**: for
`t < n`, `ε_t + λ` is standard normal under `P` tilted by `exp (−λ (ε₀ + ⋯ + ε_{n−1}))`. -/
theorem hasLaw_add_tilted_sum_gaussian {n t : ℕ} (h : t < n) :
    HasLaw (fun ω ↦ ε t ω + lam) (gaussianReal 0 1)
      (P.tilted fun ω ↦ -lam * ∑ i ∈ range n, ε i ω) := by
  have hmap := map_increment_tilted (L := AddMonoidHom.mulLeft (-lam))
    (adapted_sum_incrementFiltration hε)
    (measurable_const_mul _) t.le_succ (indep_sum_sub_incrementFiltration hε hind t.le_succ)
    (indep_sum_sub_incrementFiltration hε hind h)
    (integrable_exp_mul_sum_gaussian hε hind hlaw (-lam) n)
  have h1 : (fun ω ↦ ∑ i ∈ range (t + 1), ε i ω - ∑ i ∈ range t, ε i ω) = ε t :=
    funext fun ω ↦ sum_range_succ_sub_sum (ε · ω)
  rw [h1, (hlaw t).map_eq] at hmap
  have h2 : HasLaw (ε t) (gaussianReal (-lam) 1)
      (P.tilted fun ω ↦ -lam * ∑ i ∈ range n, ε i ω) :=
    ⟨(hε t).aemeasurable, hmap.trans
      ((gaussianReal_tilted_const_mul 0 1 (-lam)).trans (by simp))⟩
  simpa using gaussianReal_add_const h2 lam

end MathFinLib
