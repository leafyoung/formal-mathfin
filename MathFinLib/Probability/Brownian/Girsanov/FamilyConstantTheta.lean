/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Probability.Brownian.BrownianMartingale
public import MathFinLib.Probability.Brownian.ExpMartingaleQBrownian
public import MathFinLib.Probability.Brownian.Ito.Filtered.CorrelatedNoise
public import MathFinLib.Probability.Martingales.ChangeOfMeasure
public import MathFinLib.Probability.Martingales.EquivMeasure
public import MathFinLib.Probability.Martingales.MartingaleFrozen

/-!
# Girsanov's theorem for a Brownian family and a constant vector

Let `B j`, `j ∈ J`, be finitely many independent Brownian motions on one filtration `𝓕` under `P`,
and `θ : J → ℝ`. On the horizon `H` put `dQ = exp(−∑ⱼ θⱼ Bʲ_H − |θ|² H/2) dP`. Then `Q` is a
probability measure equivalent to `P`, and for every `a : J → ℝ` the exponential

  `exp(∑ⱼ aⱼ (Bʲ_t + θⱼ t) − |a|² t/2)`

frozen at `H` is a `Q`-martingale. Hence every combination `∑ⱼ cⱼ (Bʲ_t + θⱼ t)` with `|c| = 1` is a
Brownian motion on `[0, H]` under `Q`, in the sense of `IsBrownianOn`: path continuity is not
stated, and neither is the independence of the corrected drivers under `Q`.

The density and the product of the density with the exponential are both Wald exponentials, at `−θ`
and at `a − θ`, so the Bayes rule (`changeOfMeasure_setIntegral_eq_of_ae_martingale`) gives the
martingale. The results for one driver in `GirsanovConstantTheta` are the case of one member.

## Main definitions

* `familyGirsanovMeasure`: the measure `Q`.

## Main results

* `IsBrownianFamily.martingale_exp_linearCombination`: Wald's exponential in a direction `a`.
* `IsBrownianFamily.isEquivProbMeasure_familyGirsanovMeasure`: `Q` is equivalent to `P`.
* `IsBrownianFamily.setIntegral_exp_familyGirsanovMeasure`,
  `IsBrownianFamily.martingale_exp_familyGirsanovMeasure`: the exponential `Q`-martingales.
* `IsBrownianFamily.isBrownianOn_familyGirsanovMeasure`: the `Q`-Brownian motions on `[0, H]`.

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991], 3.5
* [S. E. Shreve, *Stochastic Calculus for Finance II: Continuous-Time Models*][ShreveSCFII], 5.4

## Tags

Girsanov theorem, several Brownian motions, market price of risk vector, Wald exponential,
MSC 60J65, MSC 60G44, MSC 91G20
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

variable {Ω J : Type*} [Fintype J] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}

/-- **The Girsanov measure of a constant vector** `θ` with horizon `H`, for the drivers `B`:
the density with respect to `P` is `exp(−∑ⱼ θⱼ Bʲ_H − |θ|² H/2)`. -/
noncomputable def familyGirsanovMeasure (P : Measure Ω) (B : J → ℝ≥0 → Ω → ℝ) (θ : J → ℝ)
    (H : ℝ≥0) : Measure Ω :=
  P.withDensity fun ω ↦ ENNReal.ofReal
    (Real.exp (∑ j, -θ j * B j H ω - (∑ j, θ j ^ 2) * (H : ℝ) / 2))

namespace FilteredIto.IsBrownianFamily

/-- **Wald's exponential in a direction**: `exp(∑ⱼ aⱼ Bʲ_t − |a|² t/2)` is a martingale. -/
theorem martingale_exp_linearCombination (h : IsBrownianFamily B 𝓕 P) (a : J → ℝ) :
    Martingale (fun t ω ↦ Real.exp (∑ j, a j * B j t ω - (∑ j, a j ^ 2) * (t : ℝ) / 2)) 𝓕 P := by
  have : IsProbabilityMeasure P := h.paths_independent.isProbabilityMeasure
  have h0 : 0 ≤ ∑ j, a j ^ 2 := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  rcases h0.eq_or_lt with ha | ha
  · have hz (j : J) : a j = 0 :=
      pow_eq_zero_iff two_ne_zero |>.1
        ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).1 ha.symm j (Finset.mem_univ j))
    simpa [hz] using martingale_const 𝓕 P (1 : ℝ)
  · set s := Real.sqrt (∑ j, a j ^ 2) with hs
    have hs0 : s ≠ 0 := (Real.sqrt_pos.2 ha).ne'
    have hs2 : s ^ 2 = ∑ j, a j ^ 2 := Real.sq_sqrt h0
    have hX := h.linearCombination (fun j ↦ a j / s) (by
      simp only [div_pow, ← Finset.sum_div, hs2, div_self ha.ne'])
    have hsum (t : ℝ≥0) (ω : Ω) : s * ∑ j, a j / s * B j t ω = ∑ j, a j * B j t ω := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by field_simp
    simpa only [hsum, hs2] using hX.waldExponential_isMartingale s

/-- `Q` is a probability measure with the null events of `P`. -/
theorem isEquivProbMeasure_familyGirsanovMeasure (h : IsBrownianFamily B 𝓕 P) (θ : J → ℝ)
    (H : ℝ≥0) : IsEquivProbMeasure P (familyGirsanovMeasure P B θ H) := by
  have : IsProbabilityMeasure P := h.paths_independent.isProbabilityMeasure
  have hM := h.martingale_exp_linearCombination (-θ)
  simp only [Pi.neg_apply, neg_sq] at hM
  refine isEquivProbMeasure_withDensity P (fun _ ↦ Real.exp_pos _) (hM.integrable H) ?_
  have h0 : ∀ᵐ ω ∂P, ∀ j, B j 0 ω = 0 := ae_all_iff.2 fun j ↦ (h.law j).eval_zero_ae_eq_zero
  have hm := hM.setIntegral_eq (zero_le (a := H)) MeasurableSet.univ
  rw [setIntegral_univ, setIntegral_univ] at hm
  rw [← hm, integral_congr_ae (g := fun _ ↦ (1 : ℝ)) (h0.mono fun ω hω ↦ by simp [hω])]
  simp

/-- **Girsanov's theorem for a family, set-integral form.** For every direction `a`, the exponential
`exp(∑ⱼ aⱼ (Bʲ_t + θⱼ t) − |a|² t/2)` is integrable under the Girsanov measure of `θ` at each
`t ≤ H`, and its integrals at `s ≤ t ≤ H` over an event of `𝓕 s` agree. -/
theorem setIntegral_exp_familyGirsanovMeasure (h : IsBrownianFamily B 𝓕 P) (θ a : J → ℝ) (H : ℝ≥0) :
    (∀ t ≤ H, Integrable (fun ω ↦ Real.exp (∑ j, a j * (B j t ω + θ j * t)
      - (∑ j, a j ^ 2) * (t : ℝ) / 2)) (familyGirsanovMeasure P B θ H)) ∧
    ∀ ⦃s t : ℝ≥0⦄, s ≤ t → t ≤ H → ∀ ⦃A : Set Ω⦄, MeasurableSet[𝓕 s] A →
      ∫ ω in A, Real.exp (∑ j, a j * (B j t ω + θ j * t) - (∑ j, a j ^ 2) * (t : ℝ) / 2)
          ∂familyGirsanovMeasure P B θ H
        = ∫ ω in A, Real.exp (∑ j, a j * (B j s ω + θ j * s) - (∑ j, a j ^ 2) * (s : ℝ) / 2)
          ∂familyGirsanovMeasure P B θ H := by
  have : IsProbabilityMeasure P := h.paths_independent.isProbabilityMeasure
  have hZ := h.martingale_exp_linearCombination (-θ)
  simp only [Pi.neg_apply, neg_sq] at hZ
  have hM := h.martingale_exp_linearCombination (a - θ)
  have hD (u : ℝ≥0) : StronglyMeasurable[𝓕 u] fun ω ↦
      Real.exp (∑ j, a j * (B j u ω + θ j * u) - (∑ j, a j ^ 2) * (u : ℝ) / 2) := by
    have hmu (j : J) : Measurable[𝓕 u] (B j u) := (h.adapted j u).measurable
    exact Measurable.stronglyMeasurable (by fun_prop)
  -- the exponential times the density is the exponential martingale of `a - θ`
  have hZD (u : ℝ≥0) (ω : Ω) :
      Real.exp (∑ j, -θ j * B j u ω - (∑ j, θ j ^ 2) * (u : ℝ) / 2)
          * Real.exp (∑ j, a j * (B j u ω + θ j * u) - (∑ j, a j ^ 2) * (u : ℝ) / 2)
        = Real.exp (∑ j, (a - θ) j * B j u ω - (∑ j, (a - θ) j ^ 2) * (u : ℝ) / 2) := by
    simp only [← Real.exp_add, Pi.sub_apply]
    congr 1
    have e : ∑ j, (a j - θ j) ^ 2 = ∑ j, a j ^ 2 - 2 * ∑ j, a j * θ j + ∑ j, θ j ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have e' : ∑ j, a j * (θ j * (u : ℝ)) = (∑ j, a j * θ j) * u := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp only [mul_add, sub_mul, neg_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_neg_distrib, e, e']
    ring
  refine ⟨fun t ht ↦ ?_, fun s t hst ht A hA ↦ changeOfMeasure_setIntegral_eq_of_ae_martingale H
    (fun _ ↦ (Real.exp_pos _).le) hD hZ hM (fun u _ ↦ .of_forall (hZD u)) hst ht hA⟩
  refine (integrable_withDensity_iff
    ((hZ.stronglyAdapted H).mono (𝓕.le H)).measurable.ennreal_ofReal
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).2 ?_
  simpa only [ENNReal.toReal_ofReal (Real.exp_pos _).le] using
    hZ.integrable_mul_of_le ht (.of_forall fun _ ↦ (Real.exp_pos _).le) (hD t)
      ((hM.integrable t).congr (.of_forall fun ω ↦ (hZD t ω).symm.trans (mul_comm _ _)))

/-- **Girsanov's theorem for a family, exponential form.** For every direction `a`, the
exponential `exp(∑ⱼ aⱼ (Bʲ_t + θⱼ t) − |a|² t/2)`, frozen at the horizon `H`, is a martingale under
the Girsanov measure of `θ`. -/
theorem martingale_exp_familyGirsanovMeasure (h : IsBrownianFamily B 𝓕 P) (θ a : J → ℝ)
    (H : ℝ≥0) :
    Martingale (fun t ω ↦ Real.exp (∑ j, a j * (B j (min t H) ω + θ j * (min t H : ℝ≥0))
      - (∑ j, a j ^ 2) * ((min t H : ℝ≥0) : ℝ) / 2)) 𝓕 (familyGirsanovMeasure P B θ H) := by
  have := (h.isEquivProbMeasure_familyGirsanovMeasure θ H).isProb
  obtain ⟨hint, hset⟩ := h.setIntegral_exp_familyGirsanovMeasure θ a H
  refine martingale_min_of_setIntegral_eq (S := fun t ω ↦ Real.exp
    (∑ j, a j * (B j t ω + θ j * t) - (∑ j, a j ^ 2) * (t : ℝ) / 2)) (fun t _ ↦ ?_) hint hset
  have hmt (j : J) : Measurable[𝓕 t] (B j t) := (h.adapted j t).measurable
  exact Measurable.stronglyMeasurable (by fun_prop)

/-- **Girsanov's theorem for a family.** For `∑ⱼ cⱼ² = 1` the combination `∑ⱼ cⱼ (Bʲ_t + θⱼ t)` of
the drift-corrected drivers is a Brownian motion on `[0, H]` under the Girsanov measure of `θ`. -/
theorem isBrownianOn_familyGirsanovMeasure (h : IsBrownianFamily B 𝓕 P) (θ : J → ℝ) {c : J → ℝ}
    (hc : ∑ j, c j ^ 2 = 1) (H : ℝ≥0) :
    IsBrownianOn (familyGirsanovMeasure P B θ H) H
      (fun t ω ↦ ∑ j, c j * (B j t ω + θ j * t)) := by
  have hQ := h.isEquivProbMeasure_familyGirsanovMeasure θ H
  have := hQ.isProb
  refine isBrownianOn_of_expMartingale (𝓕 := 𝓕) ⟨fun t ↦ ?_, ?_, fun a s t hst ht A hA ↦ ?_⟩
  · have hmt (j : J) : Measurable[𝓕 t] (B j t) := (h.adapted j t).measurable
    exact Measurable.stronglyMeasurable (by fun_prop)
  · have h0 : ∀ᵐ ω ∂P, ∀ j, B j 0 ω = 0 := ae_all_iff.2 fun j ↦ (h.law j).eval_zero_ae_eq_zero
    exact hQ.ac.ae_le (h0.mono fun ω hω ↦ by simp [hω])
  · have he (u : ℝ≥0) (ω : Ω) : a * ∑ j, c j * (B j u ω + θ j * u) - a ^ 2 * (u : ℝ) / 2
        = ∑ j, a * c j * (B j u ω + θ j * u) - (∑ j, (a * c j) ^ 2) * (u : ℝ) / 2 := by
      simp only [mul_pow, ← Finset.mul_sum, hc, mul_one, mul_assoc]
    simp only [he]
    exact (h.setIntegral_exp_familyGirsanovMeasure θ (fun j ↦ a * c j) H).2 hst ht hA

end FilteredIto.IsBrownianFamily

end MathFinLib
