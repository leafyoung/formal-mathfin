/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# Recovering a constant jump size from high cumulants

Suppose each jump of a log price has the same nonzero size. Starting at the third cumulant,
the Brownian component drops out. Each of these cumulants is the jump intensity times the
length of the return interval times the jump size raised to its order. Their consecutive
ratio recovers the signed jump size without knowing the intensity or diffusion volatility.

## Main results

* `jumpSize_eq_cumulant_ratio` recovers the common jump size at any order from the third on.

## References

* [Cont and Tankov, *Financial Modelling with Jump Processes*][ContTankov2004].

## Tags

jump diffusion, constant jump size, cumulants, log returns, MSC 60G51, JEL G17
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace MathFinLib.Examples.ConstantJumpCumulants

/-- In a jump diffusion with a fixed jump size and positive intensity and horizon,
the ratio of cumulants of order `k + 1` and `k` recovers the nonzero jump size for `k ≥ 3`. -/
theorem jumpSize_eq_cumulant_ratio (b σ j : ℝ) (Λ τ : ℝ≥0)
    (hj : j ≠ 0) (hΛ : Λ ≠ 0) (hτ : τ ≠ 0) {k : ℕ} (hk : 3 ≤ k) :
    iteratedDeriv (k + 1) (cgf id (jumpDiffusionIncrementLaw b σ Λ (Measure.dirac j) τ)) 0 /
      iteratedDeriv k (cgf id (jumpDiffusionIncrementLaw b σ Λ (Measure.dirac j) τ)) 0 = j := by
  have hexp : integrableExpSet id (Measure.dirac j) = univ :=
    eq_univ_of_forall fun θ ↦ integrable_dirac (by finiteness)
  have hν : 0 ∈ interior (integrableExpSet id (Measure.dirac j)) := by
    rw [hexp, interior_univ]
    exact mem_univ _
  have hc (n : ℕ) (hn : 3 ≤ n) :
      iteratedDeriv n (cgf id (jumpDiffusionIncrementLaw b σ Λ (Measure.dirac j) τ)) 0 =
        (Λ : ℝ) * j ^ n * τ := by
    rw [iteratedDeriv_cgf_jumpDiffusionIncrementLaw b σ Λ hν τ n,
      iteratedDeriv_jumpDiffusionExponent_zero b σ Λ hν hn, integral_dirac]
  rw [hc (k + 1) (by omega), hc k hk]
  have hden : (Λ : ℝ) * j ^ k * (τ : ℝ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (NNReal.coe_ne_zero.mpr hΛ) (pow_ne_zero _ hj))
      (NNReal.coe_ne_zero.mpr hτ)
  apply (div_eq_iff hden).2
  rw [pow_succ]
  ring

end MathFinLib.Examples.ConstantJumpCumulants
