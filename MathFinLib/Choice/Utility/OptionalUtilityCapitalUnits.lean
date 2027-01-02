/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Choice.Utility.OptionalUtilityOptimisers
public import MathFinLib.Choice.Utility.UtilityCapitalUnits

/-!
# Changing capital units for financed optional optimizers

The scale of a normalized primal domain can change without moving payments, changing the
optional measure, or changing the utility function. Where the primal value is differentiable at
`x * a`, the dual price rate changes inversely and its product with the new marginal value of
capital is unchanged.

## Main results

* `HasOptionalUtilityOptimum.smul_capital`: transport attainment and uniqueness, keeping the
  same financed consumption and the same marginal state payments.

## References

* [H. N. Chau, A. Cosso, C. Fontana and O. Mostovyi, *Optimal investment with intermediate
  consumption under no unbounded profit with bounded risk*][ChauCossoFontanaMostovyi2017],
  Theorem 2.4.

## Tags

stochastic clock, optional utility, optimizer, capital units, MSC 91G10, MSC 91B16
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Set Function
open scoped NNReal Pointwise

variable {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}
  {μ : @Measure (ℝ≥0 × Ω) (optionalSigmaAlgebra 𝓕)}
  {C : Set (ℝ≥0 × Ω → ℝ)} {finances : (ℝ≥0 × Ω → ℝ) → Prop}
  {U : (ℝ≥0 × Ω) → ℝ → ℝ} {x a : ℝ}

/-- Moving a positive scale from capital to the feasible unit rates preserves financed
optimal consumption. The price rate in the bipolar is divided by the scale factor. -/
theorem HasOptionalUtilityOptimum.smul_capital (ha : 0 < a)
    (hd : letI : MeasurableSpace (ℝ≥0 × Ω) := optionalSigmaAlgebra 𝓕
      DifferentiableAt ℝ (fun q ↦ (randomPrimalUtilityValue μ U C q).toReal) (x * a))
    (h : HasOptionalUtilityOptimum μ finances (x * a) U C) :
    HasOptionalUtilityOptimum μ finances x U (a • C) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := optionalSigmaAlgebra 𝓕
  let D := polarL0 μ C
  let v := randomDualUtilityValue μ U D
  let u := randomPrimalUtilityValue μ U C
  let y := deriv (fun q ↦ (u q).toReal) (x * a)
  let v' := randomDualUtilityValue μ U (polarL0 μ (a • C))
  let u' := randomPrimalUtilityValue μ U (a • C)
  have hU (q : ℝ) : randomPrimalUtilityValue μ U (a • C) q = u (q * a) :=
    randomPrimalUtilityValue_smul_set a
  have hD : polarL0 μ (a • C) = a⁻¹ • D := polarL0_smul_set ha
  have hV (p : ℝ) : v' p = v (p * a⁻¹) := by
    dsimp only [v', v]
    rw [hD, randomDualUtilityValue_smul_set]
  have hY : deriv (fun q ↦ (u' q).toReal) x = a * y := by
    rw [show (fun q ↦ (u' q).toReal) = (fun q ↦ (u q).toReal) ∘ (· * a) from
      funext fun q ↦ congrArg EReal.toReal (hU q)]
    simpa only [id_eq, one_mul, mul_one, mul_comm] using (hd.hasDerivAt.comp x
      ((hasDerivAt_id x).mul_const a)).deriv
  have hinf : (⨅ p ∈ Ioi (0 : ℝ), randomDualUtilityValue μ U (polarL0 μ (a • C)) p +
      ((x * p : ℝ) : EReal)) = ⨅ q ∈ Ioi (0 : ℝ), v q + (((x * a) * q : ℝ) : EReal) := by
    change (⨅ p ∈ Ioi (0 : ℝ), v' p + ((x * p : ℝ) : EReal)) = _
    have hc (q : ℝ) : v' (a * q) + ((x * (a * q) : ℝ) : EReal) =
        v q + (((x * a) * q : ℝ) : EReal) := by
      rw [hV, show a * q * a⁻¹ = q by
        rw [mul_right_comm, mul_inv_cancel₀ ha.ne', one_mul], mul_assoc]
    refine le_antisymm (le_iInf₂ fun q hq ↦ ?_) (le_iInf₂ fun p hp ↦ ?_)
    · exact iInf₂_le_of_le (a * q) (mul_pos ha hq) (hc q).le
    · exact iInf₂_le_of_le (p * a⁻¹) (mul_pos hp (inv_pos.mpr ha)) (by
        rw [← hc, show a * (p * a⁻¹) = p by field_simp [ha.ne']])
  have hvy : randomDualUtilityValue μ U (polarL0 μ (a • C)) (a * y) = v y := by
    change v' (a * y) = v y
    rw [hV, mul_right_comm a y, mul_inv_cancel₀ ha.ne', one_mul]
  have harg (R : ℝ≥0 × Ω → ℝ) (z : ℝ≥0 × Ω) : (a * y) * (a⁻¹ • R) z = y * R z := by
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp [ha.ne']
  rcases h with ⟨hy, hconj, hgap, Z, hZm, hZopt, hZpos, hZval, hZunique, c, hcopt,
    hc₀, hf, hMarg, hBudget, hVal, hUnique⟩
  have hZm' : a⁻¹ • Z ∈ polarL0 μ (a • C) := hD.symm ▸ ⟨Z, hZm, rfl⟩
  have hZmeas : Measurable Z := hZopt
  dsimp only [HasOptionalUtilityOptimum]
  change 0 < deriv (fun q ↦ (u' q).toReal) x ∧ _
  rw [hY]
  refine ⟨mul_pos ha hy, by rw [hU, hinf]; exact hconj,
    by rw [hU, hvy, ← mul_assoc]; exact hgap, a⁻¹ • Z, hZm',
    hZmeas.const_smul _, hZpos.mono (fun z hz ↦ mul_pos (inv_pos.mpr ha) hz),
    by simpa only [harg, hvy] using hZval, ?_, c, hcopt, hc₀, hf,
    by simpa only [harg] using hMarg, by simpa only [harg, mul_assoc] using hBudget,
    by simpa only [hU] using hVal, ?_⟩
  · intro R hR hRv
    rw [hD] at hR
    obtain ⟨Q, hQ, rfl⟩ := hR
    have hf := hZunique Q hQ (by simpa only [harg, hvy] using hRv)
    exact hf.fun_comp (a⁻¹ * ·)
  · intro f ho hn hf
    simpa only [hU] using hUnique f ho hn hf

end MathFinLib
