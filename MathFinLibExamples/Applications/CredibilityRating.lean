/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib
public import MathFinLibExamples.Applications.Provenance

/-!
# Using the library: rating a risk from its claim record

A policyholder's yearly claim amounts are normal around a risk parameter that the insurer does not
see, and the parameter is normal across the portfolio. This file takes a worked tariff and answers
what the premium for the next year is after five years of claims.

1. The tariff is data: the portfolio mean `1000`, the variance `50000` of the risk parameter and the
   variance `250000` of a claim around it.
2. The credibility weight of five years is `1/2`, and the record `1200, 900, 1500, 1100, 1300`,
   with mean `1200`, gives the premium `1100` (`premium_record`).
3. The premium is affine in the claims, but it is the best prediction of the next claim among all
   square-integrable functions of the past claims, not only the affine ones (`best_prediction`).

`sample_checked` states the worked answer.

## What the library supplies

* `MathFinLib.claimsLaw`: the joint law of the parameter and the claims.
* `MathFinLib.credibilityPremium_gaussian`: the premium of the normal model.
* `MathFinLib.integral_sq_nextClaim_sub_credibilityPremium_le`: the premium has the least mean
  squared error among the square-integrable functions of the past claims.

## What it does not

The three parameters of the tariff are taken as known; estimating them from a portfolio is not
treated. Claims are normal, so they can be negative. All years carry the same weight, and there is
no trend, deductible, expense loading or safety loading.

## Source

The shape of the file follows the capped-call example
(`MathFinLibExamples/Applications/CappedCall.lean`). The numbers are illustrative.
-/

@[expose] public section

namespace MathFinLib.Examples.CredibilityRating

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-! ### The tariff, as data -/

/-- A tariff of the normal model: the mean and variance of the risk parameter across the portfolio
and the variance of a yearly claim around the parameter. -/
structure Tariff extends Provenance String where
  /-- The portfolio mean `m`. -/
  mean : ℝ
  /-- The variance `a` of the risk parameter. -/
  parameterVar : ℝ≥0
  /-- The variance `s` of a claim given the parameter. -/
  claimVar : ℝ≥0

namespace Tariff

variable (t : Tariff)

/-- The law of a claim given the risk parameter `θ`. -/
noncomputable def claimKernel : Kernel ℝ ℝ where
  toFun θ := gaussianReal θ t.claimVar
  measurable' := measurable_gaussianReal.comp (measurable_id.prodMk measurable_const)

instance : IsMarkovKernel t.claimKernel :=
  ⟨fun θ ↦ inferInstanceAs (IsProbabilityMeasure (gaussianReal θ t.claimVar))⟩

lemma claimKernel_apply (θ : ℝ) : t.claimKernel θ = gaussianReal θ t.claimVar := rfl

/-- The premium after the claims of `n` years. -/
noncomputable def premium (n : ℕ) (claims : Fin n → ℝ) : ℝ :=
  credibilityPremium n (gaussianReal t.mean t.parameterVar) t.claimKernel id (0, claims)

/-- The premium is `m + Z (X̄ - m)` with `Z = n a / (n a + s)`. -/
theorem premium_eq (n : ℕ) (claims : Fin n → ℝ) :
    t.premium n claims = t.mean + (n * t.parameterVar / (n * t.parameterVar + t.claimVar) : ℝ)
      * ((∑ i, claims i) / n - t.mean) :=
  credibilityPremium_gaussian t.claimKernel_apply _

/-- **The premium is the best prediction of the next claim** among all square-integrable functions
of the past claims. -/
theorem best_prediction (n : ℕ) {g : (Fin n → ℝ) → ℝ} (hg : Measurable g)
    (hg2 : MemLp (fun ω ↦ g (pastClaims ω).2) 2
      (claimsLaw (n + 1) (gaussianReal t.mean t.parameterVar) t.claimKernel)) :
    ∫ ω, (ω.2 (Fin.last n) - t.premium n (pastClaims ω).2) ^ 2
        ∂claimsLaw (n + 1) (gaussianReal t.mean t.parameterVar) t.claimKernel
      ≤ ∫ ω, (ω.2 (Fin.last n) - g (pastClaims ω).2) ^ 2
        ∂claimsLaw (n + 1) (gaussianReal t.mean t.parameterVar) t.claimKernel :=
  integral_sq_nextClaim_sub_credibilityPremium_le t.claimKernel_apply hg hg2

end Tariff

/-- The worked tariff. -/
def sample : Tariff where
  mean := 1000
  parameterVar := 50000
  claimVar := 250000
  sources := ["illustrative portfolio mean and variances of a yearly claim"]
  unmodelled := ["estimation of the three parameters", "negative claims are not excluded",
    "trend, deductibles and loadings"]

/-- Five years of claims of one policyholder. -/
def record : Fin 5 → ℝ := ![1200, 900, 1500, 1100, 1300]

/-- The premium after the record is `1100`: half way from the portfolio mean `1000` to the record's
mean `1200`. -/
theorem premium_record : sample.premium 5 record = 1100 := by
  rw [sample.premium_eq]
  simp [sample, record, Fin.sum_univ_five]
  norm_num

/-- **The worked answer.** The premium after the record is `1100`, and no square-integrable function
of five past claims predicts the sixth with a smaller mean squared error than the premium. -/
theorem sample_checked :
    sample.premium 5 record = 1100 ∧
      ∀ g : (Fin 5 → ℝ) → ℝ, Measurable g →
        MemLp (fun ω ↦ g (pastClaims ω).2) 2
          (claimsLaw 6 (gaussianReal sample.mean sample.parameterVar) sample.claimKernel) →
        ∫ ω, (ω.2 (Fin.last 5) - sample.premium 5 (pastClaims ω).2) ^ 2
            ∂claimsLaw 6 (gaussianReal sample.mean sample.parameterVar) sample.claimKernel
          ≤ ∫ ω, (ω.2 (Fin.last 5) - g (pastClaims ω).2) ^ 2
            ∂claimsLaw 6 (gaussianReal sample.mean sample.parameterVar) sample.claimKernel :=
  ⟨premium_record, fun _ hg hg2 ↦ sample.best_prediction 5 hg hg2⟩

end MathFinLib.Examples.CredibilityRating
