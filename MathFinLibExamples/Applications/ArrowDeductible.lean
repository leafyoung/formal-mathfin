/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib

/-!
# The same premium: a deductible against a proportional contract

A loss is uniform on `1`, `3`, `8`. Two contracts leave the insured the same expected `7/3`:
the deductible `min(X, 3)`, which retains `1, 3, 3`, and the proportional contract
`(7/12) · X`, which retains `7/12, 7/4, 14/3`. The insurer's expected payment is `5/3` under
each, so at actuarial fairness they cost the same premium. Arrow's theorem says a buyer who
judges a contract by any convex view of what is kept does at least as well under the
deductible. On this law the
gap is strict and computable: the variance of what is kept is `8/9` under the deductible
against `637/216` under the proportional contract — the same premium keeps `637/192` times
the variance.

## Main results

* `deductible_beats_proportional`: both variances on this law, and that the deductible's is
  the smaller — the general inequality is Arrow's, the numbers are this instance's.

## What the library supplies

* `MathFinLib.deductible_variance_le`: Arrow's theorem read on the variance — among contracts
  of the same expected payment, the deductible keeps the least variance.
* `MathFinLib.uniform3`: the uniform law on three atoms, with `MathFinLib.integral_uniform3`
  computing its integrals as the average of the three values.

## What it does not

The premium is the expected payment by hypothesis; no premium principle is derived. One loss
law and one rival contract are computed. Expected shortfall and expected utility are covered
by the module's corollaries and are not evaluated here.

## References

* [Arrow, *Uncertainty and the welfare economics of medical care*][Arrow1963], appendix
* [Ohlin, *On a class of measures of dispersion with application to optimal reinsurance*][Ohlin1969]

## Tags

deductible, insurance, reinsurance, proportional reinsurance, convex order, variance, MSC 91G70,
JEL G22
-/

@[expose] public section

namespace MathFinLib.Examples.ArrowDeductible

open MeasureTheory ProbabilityTheory Filter

/-- **The same premium, the deductible keeps less variance.** The loss is uniform on `1, 3, 8`,
the deductible is `min(X, 3)` and the rival contract is the proportional `(7/12) · X`; both
leave the insured the same expected `7/3`, so the insurer's expected payment is `5/3` under
each. The variance of what is kept is `8/9` under the deductible and `637/216` under the
proportional contract. -/
theorem deductible_beats_proportional :
    variance (fun ω : Fin 3 ↦ min (![(1 : ℝ), 3, 8] ω) 3) (uniform3 0 1 2) = 8 / 9 ∧
    variance (fun ω : Fin 3 ↦ (7 : ℝ) / 12 * ![(1 : ℝ), 3, 8] ω) (uniform3 0 1 2) = 637 / 216 ∧
    variance (fun ω : Fin 3 ↦ min (![(1 : ℝ), 3, 8] ω) 3) (uniform3 0 1 2) ≤
      variance (fun ω : Fin 3 ↦ (7 : ℝ) / 12 * ![(1 : ℝ), 3, 8] ω) (uniform3 0 1 2) := by
  have hXm : Measurable (fun ω : Fin 3 ↦ ![(1 : ℝ), 3, 8] ω) := Measurable.of_discrete
  have hRm : Measurable (fun ω : Fin 3 ↦ (7 : ℝ) / 12 * ![(1 : ℝ), 3, 8] ω) :=
    Measurable.of_discrete
  have hRX : ∀ ω : Fin 3, 0 ≤ (7 : ℝ) / 12 * ![(1 : ℝ), 3, 8] ω ∧
      (7 : ℝ) / 12 * ![(1 : ℝ), 3, 8] ω ≤ ![(1 : ℝ), 3, 8] ω := by
    intro ω
    fin_cases ω <;> simp <;> norm_num
  have hR2 : Integrable (fun ω : Fin 3 ↦ ((7 : ℝ) / 12 * ![(1 : ℝ), 3, 8] ω) ^ 2)
      (uniform3 0 1 2) :=
    Integrable.mono' (integrable_const ((14 : ℝ) ^ 2 / 3 ^ 2))
      Measurable.of_discrete.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        fin_cases ω <;> simp <;> norm_num)
  have hmean : ∫ ω, min (![(1 : ℝ), 3, 8] ω) 3 ∂(uniform3 0 1 2) = 7 / 3 ∧
      ∫ ω, (7 : ℝ) / 12 * ![(1 : ℝ), 3, 8] ω ∂(uniform3 0 1 2) = 7 / 3 := by
    constructor
    · rw [integral_uniform3 (f := fun ω ↦ min (![(1 : ℝ), 3, 8] ω) 3) Measurable.of_discrete]
      norm_num
    · rw [integral_uniform3 (f := fun ω ↦ (7 : ℝ) / 12 * ![(1 : ℝ), 3, 8] ω)
        Measurable.of_discrete]
      norm_num
  have hg : Integrable (fun ω : Fin 3 ↦ min (![(1 : ℝ), 3, 8] ω) 3) (uniform3 0 1 2) :=
    Integrable.mono' (integrable_const ((3 : ℝ) ^ 2)) Measurable.of_discrete.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        fin_cases ω <;> simp <;> norm_num)
  have hprem : ∫ ω, (7 : ℝ) / 12 * ![(1 : ℝ), 3, 8] ω ∂(uniform3 0 1 2)
      = ∫ ω, min (![(1 : ℝ), 3, 8] ω) 3 ∂(uniform3 0 1 2) :=
    hmean.2.trans hmean.1.symm
  refine ⟨?_, ?_, deductible_variance_le (d := 3) hXm hRm hR2 hRX
    (by norm_num : (0 : ℝ) ≤ 3) hprem⟩
  · rw [variance_eq_integral hg.aemeasurable, hmean.1,
      integral_uniform3 (f := fun ω ↦ (min (![(1 : ℝ), 3, 8] ω) 3 - 7 / 3) ^ 2)
      Measurable.of_discrete]
    norm_num
  · rw [variance_eq_integral hRm.aemeasurable, hmean.2,
      integral_uniform3 (f := fun ω ↦ ((7 : ℝ) / 12 * ![(1 : ℝ), 3, 8] ω - 7 / 3) ^ 2)
        Measurable.of_discrete]
    norm_num

end MathFinLib.Examples.ArrowDeductible
