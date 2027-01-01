/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib

/-!
# The same premium: a deductible against a proportional contract

A loss is uniform on `1`, `3`, `8`. The deductible `min(X, 3)` retains `1, 3, 3`, and the
proportional contract `(7/12) · X` retains `7/12, 7/4, 14/3`. The insurer's expected payment is
`5/3` under each, so both expected-value premiums are `2` at a common loading of `1/5`.
Cancelling the loading factor and subtracting the expected indemnities from the expected loss
gives equal expected retentions. Arrow's theorem then compares their variances: `8/9` under
the deductible against `637/216` under the proportional contract.

## Main results

* `deductible_beats_proportional`: both variances on this law, and that the deductible's is
  the smaller — the general inequality is Arrow's, the numbers are this instance's.

## What the library supplies

* `MathFinLib.expectedValuePremium`: the expected indemnity multiplied by `1 + θ`.
* `MathFinLib.deductible_variance_le`: Arrow's variance comparison at equal expected retention.
* `MathFinLib.uniform3`: the uniform law on three atoms, with `MathFinLib.integral_uniform3`
  computing its integrals as the average of the three values.

## What it does not

The comparison uses one loss law, one rival contract, and expected-value pricing. It does not
compare expected shortfall or expected utility numerically, or use a premium that depends on
the variance of the indemnity.

## References

* [Arrow, *Uncertainty and the welfare economics of medical care*][Arrow1963], appendix
* [Ohlin, *On a class of measures of dispersion with application to optimal reinsurance*][Ohlin1969]

## Tags

deductible, insurance, reinsurance, proportional reinsurance, convex order, variance, MSC 91G70,
JEL G22
-/

@[expose] public section

namespace MathFinLib.Examples.ArrowDeductible

open MeasureTheory ProbabilityTheory

/-- **The same premium, the deductible keeps less variance.** The loss is uniform on `1, 3, 8`,
the deductible is `min(X, 3)` and the rival contract is the proportional `(7/12) · X`.
Both expected-value premiums are `2` at a common loading of `1/5`. The variance of what is
kept is `8/9` under the deductible and `637/216` under the proportional contract. -/
theorem deductible_beats_proportional :
    variance (fun ω : Fin 3 ↦ min (![(1 : ℝ), 3, 8] ω) 3) (uniform3 0 1 2) = 8 / 9 ∧
    variance (fun ω : Fin 3 ↦ (7 : ℝ) / 12 * ![(1 : ℝ), 3, 8] ω) (uniform3 0 1 2) = 637 / 216 ∧
    variance (fun ω : Fin 3 ↦ min (![(1 : ℝ), 3, 8] ω) 3) (uniform3 0 1 2) ≤
      variance (fun ω : Fin 3 ↦ (7 : ℝ) / 12 * ![(1 : ℝ), 3, 8] ω) (uniform3 0 1 2) := by
  let X : Fin 3 → ℝ := ![1, 3, 8]
  let G : Fin 3 → ℝ := fun ω ↦ min (X ω) 3
  let R : Fin 3 → ℝ := fun ω ↦ (7 : ℝ) / 12 * X ω
  let P : Measure (Fin 3) := uniform3 0 1 2
  let θ : ℝ := 1 / 5
  have hθ : 0 ≤ θ := by norm_num [θ]
  have hXm : Measurable X := Measurable.of_discrete
  have hRm : Measurable R := Measurable.of_discrete
  have hRX : ∀ ω, 0 ≤ R ω ∧ R ω ≤ X ω := by
    intro ω
    fin_cases ω <;> simp [R, X] <;> norm_num
  have hR2 : Integrable (fun ω ↦ R ω ^ 2) P := Integrable.of_finite
  have hX : Integrable X P := Integrable.of_finite
  have hG : Integrable G P := Integrable.of_finite
  have hR : Integrable R P := Integrable.of_finite
  let IG : Fin 3 → ℝ := fun ω ↦ X ω - G ω
  let IR : Fin 3 → ℝ := fun ω ↦ X ω - R ω
  have hIG : Integrable IG P := hX.sub hG
  have hIR : Integrable IR P := hX.sub hR
  have hpriceG : expectedValuePremium θ (∫ ω, IG ω ∂P) = 2 := by
    rw [show P = uniform3 (0 : Fin 3) 1 2 from rfl,
      integral_uniform3 (f := IG) Measurable.of_discrete]
    norm_num [expectedValuePremium, θ, IG, G, X]
  have hpriceR : expectedValuePremium θ (∫ ω, IR ω ∂P) = 2 := by
    rw [show P = uniform3 (0 : Fin 3) 1 2 from rfl,
      integral_uniform3 (f := IR) Measurable.of_discrete]
    norm_num [expectedValuePremium, θ, IR, R, X]
  have hprem := hpriceR.trans hpriceG.symm
  have hIndemnity : ∫ ω, IR ω ∂P = ∫ ω, IG ω ∂P :=
    mul_left_cancel₀ (ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one hθ)) hprem
  have hretention (S I : Fin 3 → ℝ) (hI : Integrable I P)
      (hS : ∀ ω, S ω = X ω - I ω) : ∫ ω, S ω ∂P = ∫ ω, X ω ∂P - ∫ ω, I ω ∂P := by
    rw [integral_congr_ae (ae_of_all P hS), integral_sub hX hI]
  have hretG := hretention G IG hIG (fun ω ↦ (sub_sub_cancel (X ω) (G ω)).symm)
  have hretR := hretention R IR hIR (fun ω ↦ (sub_sub_cancel (X ω) (R ω)).symm)
  have hret : ∫ ω, R ω ∂P = ∫ ω, G ω ∂P := by
    rw [hretR, hretG, hIndemnity]
  have hmeanG : ∫ ω, G ω ∂P = 7 / 3 := by
    rw [show P = uniform3 (0 : Fin 3) 1 2 from rfl,
      integral_uniform3 (f := G) Measurable.of_discrete]
    norm_num [G, X]
  have hmeanR := hret.trans hmeanG
  change variance G P = 8 / 9 ∧ variance R P = 637 / 216 ∧ variance G P ≤ variance R P
  refine ⟨?_, ?_, deductible_variance_le (d := 3) hXm hRm hR2 hRX
    (by norm_num : (0 : ℝ) ≤ 3) hret⟩
  · rw [variance_eq_integral hG.aemeasurable, hmeanG,
      show P = uniform3 (0 : Fin 3) 1 2 from rfl,
      integral_uniform3 (f := fun ω ↦ (G ω - 7 / 3) ^ 2) Measurable.of_discrete]
    norm_num [G, X]
  · rw [variance_eq_integral hRm.aemeasurable, hmeanR,
      show P = uniform3 (0 : Fin 3) 1 2 from rfl,
      integral_uniform3 (f := fun ω ↦ (R ω - 7 / 3) ^ 2) Measurable.of_discrete]
    norm_num [R, X]

end MathFinLib.Examples.ArrowDeductible
