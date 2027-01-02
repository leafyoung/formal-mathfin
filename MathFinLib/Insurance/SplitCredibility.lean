/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, Yang Ye
-/
module

public import MathFinLib.Insurance.CredibilityModel
public import MathFinLib.Risk.Credit.TrancheLoss

/-!
# The primary loss of one claim and the excess loss of another

Experience rating splits a claim `X` at a point `K` into the **primary loss** `min X K` and the
**excess loss** `min X C - min X K`, where `C` caps the claim. In the credibility model the claims
of one insured are independent given a risk parameter `Θ`, so two of them are related only through
`Θ`: the covariance of `f(Xᵢ)` and `g(Xⱼ)` is the covariance of their conditional means
`E[f(X) | Θ]` and `E[g(X) | Θ]` (`covariance_claim_claim`).

Hong conjectures that the correlation between the primary loss of one claim and the excess loss of
another is nondecreasing in `K` and in `C`. It is neither
(`exists_primaryExcessCorrelation_not_monotone`). In the example a claim is `10` with probability
`1/10` whatever the parameter is, and otherwise `0` in the good class and `2` in the bad one.

* Raising the cap `C` from `2` to `10` adds the rare claim to the excess loss. It says nothing about
  the parameter, so the covariance stays the same, the variance grows, and the correlation falls
  from `9/11` to below `1/5`.
* Raising the split `K` from `1` to `2` moves all that the parameter decides into the primary loss.
  The correlation falls to `0`.

The claims of the example take three values. Claims with a density, the sign of the correlation and
the correlation of aggregate losses are not treated.

## Main definitions

* `primaryLoss`, `excessLoss`: the two parts of a claim. The excess loss is the loss of the tranche
  `[K, C]`, not divided by its width (`excessLoss_eq_mul_tranchePayoff`).
* `primaryExcessCorrelation`: the correlation of the primary loss of claim `i` with the excess loss
  of claim `j`.

## Main results

* `exists_primaryExcessCorrelation_not_monotone`: the correlation decreases in `C`, and in `K`.

## References

* [Hong, *On the Properties of the Primary Loss and the Excess Loss in NCCI's Experience Rating
  Plan*][Hong2019], Conjecture 5.1
* [H. Bühlmann and A. Gisler, *A Course in Credibility Theory and its
  Applications*][BuhlmannGisler2005], §3.1

## Tags

experience rating, split credibility, primary loss, excess loss, correlation,
JEL G22, MSC 62P05
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace MathFinLib

variable {Θ Ξ : Type*} [MeasurableSpace Θ] [MeasurableSpace Ξ] {n : ℕ}

/-! ### Primary and excess losses -/

/-- The **primary loss** of a claim `x`: the part up to the split point `K`. -/
def primaryLoss (K x : ℝ) : ℝ := min x K

/-- The **excess loss** of a claim `x`: the part between the split point `K` and the cap `C`. -/
def excessLoss (K C x : ℝ) : ℝ := min x C - min x K

/-- The excess loss is the loss of the tranche that attaches at `K` and detaches at `C`, times its
width. -/
lemma excessLoss_eq_mul_tranchePayoff {K C : ℝ} (h : K < C) (x : ℝ) :
    excessLoss K C x = (C - K) * tranchePayoff K C x := by
  rw [tranchePayoff, mul_div_cancel₀ _ (sub_pos.2 h).ne', excessLoss, posPart_def, posPart_def]
  grind

/-- The correlation of the primary loss of claim `i` with the excess loss of claim `j`, for claims
of sizes `v ξ₁, …, v ξₙ` in the credibility model with prior `π` and claim laws `κ θ`. -/
noncomputable def primaryExcessCorrelation (π : Measure Θ) (κ : Kernel Θ Ξ) [IsMarkovKernel κ]
    (v : Ξ → ℝ) (i j : Fin n) (K C : ℝ) : ℝ :=
  cov[fun ω ↦ primaryLoss K (v (ω.2 i)), fun ω ↦ excessLoss K C (v (ω.2 j)); claimsLaw n π κ] /
    (√Var[fun ω ↦ primaryLoss K (v (ω.2 i)); claimsLaw n π κ] *
      √Var[fun ω ↦ excessLoss K C (v (ω.2 j)); claimsLaw n π κ])

/-! ### The counterexample -/

section Finite

variable [Fintype Θ] [Fintype Ξ] [MeasurableSingletonClass Θ] [MeasurableSingletonClass Ξ]
  {π : Measure Θ} [IsProbabilityMeasure π] {κ : Kernel Θ Ξ} [IsMarkovKernel κ] {p : Θ → ℝ}
  {w : Θ → Ξ → ℝ}

private lemma integral_claim_eq_sum (hp : ∀ θ, π.real {θ} = p θ)
    (hw : ∀ θ ξ, (κ θ).real {ξ} = w θ ξ) (f : Ξ → ℝ) (i : Fin n) :
    ∫ ω, f (ω.2 i) ∂claimsLaw n π κ = ∑ θ, p θ * ∑ ξ, w θ ξ * f ξ := by
  rw [integral_claim .of_finite, integral_fintype .of_finite]
  simp only [hypotheticalMean, integral_fintype .of_finite, hp, hw, smul_eq_mul]

private lemma variance_claim_eq_sum (hp : ∀ θ, π.real {θ} = p θ)
    (hw : ∀ θ ξ, (κ θ).real {ξ} = w θ ξ) (f : Ξ → ℝ) (i : Fin n) :
    Var[fun ω ↦ f (ω.2 i); claimsLaw n π κ]
      = ∑ θ, p θ * ∑ ξ, w θ ξ * f ξ ^ 2 - (∑ θ, p θ * ∑ ξ, w θ ξ * f ξ) ^ 2 := by
  rw [variance_eq_sub .of_discrete, integral_claim_eq_sum hp hw f]
  exact congrArg (· - _) (integral_claim_eq_sum hp hw (fun ξ ↦ f ξ ^ 2) i)

private lemma covariance_claim_claim_eq_sum (hp : ∀ θ, π.real {θ} = p θ)
    (hw : ∀ θ ξ, (κ θ).real {ξ} = w θ ξ) (f g : Ξ → ℝ) {i j : Fin n} (hij : i ≠ j) :
    cov[fun ω ↦ f (ω.2 i), fun ω ↦ g (ω.2 j); claimsLaw n π κ]
      = ∑ θ, p θ * ((∑ ξ, w θ ξ * f ξ) * ∑ ξ, w θ ξ * g ξ)
        - (∑ θ, p θ * ∑ ξ, w θ ξ * f ξ) * ∑ θ, p θ * ∑ ξ, w θ ξ * g ξ := by
  rw [covariance_claim_claim (measurable_of_finite f) (measurable_of_finite g) .of_discrete
    .of_discrete hij, covariance_eq_sub .of_discrete .of_discrete]
  simp only [Pi.mul_apply, hypotheticalMean, integral_fintype .of_finite, hp, hw, smul_eq_mul]

end Finite

/-- **The correlation of the primary loss of one claim with the excess loss of another is not
monotone**, neither in the cap `C` nor in the split point `K`. There are two equally likely classes
of risk and three sizes of a claim, and the values hold for any number of claims. All the variances
are positive. -/
theorem exists_primaryExcessCorrelation_not_monotone :
    ∃ (π : Measure (Fin 2)) (κ : Kernel (Fin 2) (Fin 3)) (_ : IsProbabilityMeasure π)
      (_ : IsMarkovKernel κ) (v : Fin 3 → ℝ), (∀ ξ, 0 ≤ v ξ) ∧
      ∀ (n : ℕ) (i j : Fin n), i ≠ j →
        0 < Var[fun ω ↦ primaryLoss 1 (v (ω.2 i)); claimsLaw n π κ] ∧
        0 < Var[fun ω ↦ primaryLoss 2 (v (ω.2 i)); claimsLaw n π κ] ∧
        0 < Var[fun ω ↦ excessLoss 1 2 (v (ω.2 j)); claimsLaw n π κ] ∧
        0 < Var[fun ω ↦ excessLoss 1 10 (v (ω.2 j)); claimsLaw n π κ] ∧
        0 < Var[fun ω ↦ excessLoss 2 10 (v (ω.2 j)); claimsLaw n π κ] ∧
        primaryExcessCorrelation π κ v i j 1 2 = 9 / 11 ∧
        primaryExcessCorrelation π κ v i j 1 10 ∈ Set.Ioo 0 (1 / 5) ∧
        primaryExcessCorrelation π κ v i j 2 10 = 0 := by
  let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let w : Fin 2 → Fin 3 → ℝ := ![![9 / 10, 0, 1 / 10], ![0, 9 / 10, 1 / 10]]
  have hp0 (θ) : 0 ≤ p θ := by fin_cases θ <;> norm_num [p]
  have hw0 (θ ξ) : 0 ≤ w θ ξ := by fin_cases θ <;> fin_cases ξ <;> norm_num [w]
  let κ : Kernel (Fin 2) (Fin 3) :=
    Kernel.ofFunOfCountable fun θ ↦ Measure.ofWeights Finset.univ (w θ)
  have hπ : IsProbabilityMeasure (Measure.ofWeights Finset.univ p) :=
    Measure.isProbabilityMeasure_ofWeights (fun θ _ ↦ hp0 θ) (by norm_num [p, Fin.sum_univ_succ])
  have hw1 (θ) : ∑ ξ, w θ ξ = 1 := by fin_cases θ <;> norm_num [w, Fin.sum_univ_succ]
  have hκ : IsMarkovKernel κ :=
    ⟨fun θ ↦ Measure.isProbabilityMeasure_ofWeights (fun ξ _ ↦ hw0 θ ξ) (hw1 θ)⟩
  have hp (θ) : (Measure.ofWeights Finset.univ p).real {θ} = p θ := by
    rw [measureReal_def, Measure.ofWeights_singleton, ENNReal.toReal_ofReal (hp0 θ)]
  have hw (θ ξ) : (κ θ).real {ξ} = w θ ξ := by
    rw [measureReal_def]
    exact (congrArg _ (Measure.ofWeights_singleton (w θ) ξ)).trans (ENNReal.toReal_ofReal (hw0 θ ξ))
  refine ⟨_, κ, hπ, hκ, ![0, 2, 10], by simp [Fin.forall_fin_succ], fun n i j hij ↦ ?_⟩
  have hP (K : ℝ) := variance_claim_eq_sum hp hw (fun ξ ↦ primaryLoss K (![0, 2, 10] ξ)) i
  have hE (K C : ℝ) := variance_claim_eq_sum hp hw (fun ξ ↦ excessLoss K C (![0, 2, 10] ξ)) j
  have hc (K C : ℝ) := covariance_claim_claim_eq_sum hp hw
    (fun ξ ↦ primaryLoss K (![0, 2, 10] ξ)) (fun ξ ↦ excessLoss K C (![0, 2, 10] ξ)) hij
  simp only [primaryExcessCorrelation]
  set μ := claimsLaw n (Measure.ofWeights Finset.univ p) κ
  have hP₁ : Var[fun ω ↦ primaryLoss 1 (![0, 2, 10] (ω.2 i)); μ] = 99 / 400 := by
    rw [hP]
    norm_num [p, w, Fin.sum_univ_succ, primaryLoss, min_def]
  have hP₂ : Var[fun ω ↦ primaryLoss 2 (![0, 2, 10] (ω.2 i)); μ] = 99 / 100 := by
    rw [hP]
    norm_num [p, w, Fin.sum_univ_succ, primaryLoss, min_def]
  have hE₁ : Var[fun ω ↦ excessLoss 1 2 (![0, 2, 10] (ω.2 j)); μ] = 99 / 400 := by
    rw [hE]
    norm_num [p, w, Fin.sum_univ_succ, excessLoss, min_def]
  have hE₂ : Var[fun ω ↦ excessLoss 1 10 (![0, 2, 10] (ω.2 j)); μ] = 2691 / 400 := by
    rw [hE]
    norm_num [p, w, Fin.sum_univ_succ, excessLoss, min_def]
  have hE₃ : Var[fun ω ↦ excessLoss 2 10 (![0, 2, 10] (ω.2 j)); μ] = 144 / 25 := by
    rw [hE]
    norm_num [p, w, Fin.sum_univ_succ, excessLoss, min_def]
  refine ⟨by rw [hP₁]; norm_num, by rw [hP₂]; norm_num, by rw [hE₁]; norm_num,
    by rw [hE₂]; norm_num, by rw [hE₃]; norm_num, ?_, ?_, ?_⟩
  · rw [hc, hP₁, hE₁, Real.mul_self_sqrt (by norm_num)]
    norm_num [p, w, Fin.sum_univ_succ, primaryLoss, excessLoss, min_def]
  · have h : cov[fun ω ↦ primaryLoss 1 (![0, 2, 10] (ω.2 i)),
        fun ω ↦ excessLoss 1 10 (![0, 2, 10] (ω.2 j)); μ] = 81 / 400 := by
      rw [hc]
      norm_num [p, w, Fin.sum_univ_succ, primaryLoss, excessLoss, min_def]
    rw [h, hP₁, hE₂, ← Real.sqrt_mul (by norm_num)]
    have h₁ : (81 / 80 : ℝ) < √(99 / 400 * (2691 / 400)) := Real.lt_sqrt_of_sq_lt (by norm_num)
    exact ⟨by positivity, by rw [div_lt_iff₀ (by positivity)]; linarith⟩
  · rw [hc]
    norm_num [p, w, Fin.sum_univ_succ, primaryLoss, excessLoss, min_def]

end MathFinLib
