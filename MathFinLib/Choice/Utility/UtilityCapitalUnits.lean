/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Choice.Utility.RandomUtilityConjugacy

/-!
# Changing capital units in utility duality

Rescaling a generator set by a positive constant inversely rescales its polar. The two
utility values under a change of units use the same pointwise consumption and state prices:
only the capital or the multiplier argument changes. Inada regularity survives the
positive linear change in capital.

## Main results

* `polarL0_smul_set`: a positive scale factor in the polar moves to its reciprocal.
* `randomPrimalUtilityValue_smul_set`, `randomDualUtilityValue_smul_set`: values in new units.
* `IsInadaUtility.comp_pos_mul`: rescaling the capital argument preserves Inada utility.

## References

* [H. N. Chau, A. Cosso, C. Fontana and O. Mostovyi, *Optimal investment with intermediate
  consumption under no unbounded profit with bounded risk*][ChauCossoFontanaMostovyi2017],
  Theorem 2.4.

## Tags

utility duality, polar, capital units, stochastic clock, MSC 91G10, MSC 91B16
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory Filter Set Function
open scoped Pointwise Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {G C D : Set (Ω → ℝ)}
  {U : Ω → ℝ → ℝ} {a x y : ℝ}

private theorem nonnegL0_smul_iff (ha : 0 < a) {f : Ω → ℝ} :
    a • f ∈ nonnegL0 μ ↔ f ∈ nonnegL0 μ := by
  constructor
  · intro ⟨hm, hn⟩
    refine ⟨?_, hn.mono fun z hz ↦ nonneg_of_mul_nonneg_right hz ha⟩
    have he : a⁻¹ • (a • f) = f := by rw [smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
    exact he ▸ hm.const_smul a⁻¹
  · intro ⟨hm, hn⟩
    exact ⟨hm.const_smul a, hn.mono fun z hz ↦ mul_nonneg ha.le hz⟩

/-- Rescaling the generator by a positive scalar rescales the polar by its inverse. -/
theorem polarL0_smul_set (ha : 0 < a) : polarL0 μ (a • G) = a⁻¹ • polarL0 μ G := by
  ext f
  have he (g : Ω → ℝ) (z : Ω) : (a • g) z * f z = g z * (a • f) z := by
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hmul : f ∈ polarL0 μ (a • G) ↔ a • f ∈ polarL0 μ G := by
    constructor
    · intro ⟨hf, h⟩
      refine ⟨(nonnegL0_smul_iff ha).2 hf, fun g hg ↦ ?_⟩
      simpa only [he] using h (a • g) ⟨g, hg, rfl⟩
    · intro ⟨hf, h⟩
      refine ⟨(nonnegL0_smul_iff ha).1 hf, ?_⟩
      rintro _ ⟨g, hg, rfl⟩
      simpa only [he] using h g hg
  rw [hmul]
  constructor
  · intro hf
    exact ⟨a • f, hf, by simp only [smul_smul, inv_mul_cancel₀ ha.ne', one_smul]⟩
  · rintro ⟨g, hg, rfl⟩
    simpa only [smul_smul, mul_inv_cancel₀ ha.ne', one_smul] using hg

/-- The primal scale can be transferred from the feasible rates to the capital. -/
theorem randomPrimalUtilityValue_smul_set (a : ℝ) :
    randomPrimalUtilityValue μ U (a • C) x = randomPrimalUtilityValue μ U C (x * a) := by
  unfold randomPrimalUtilityValue
  refine le_antisymm (iSup₂_le ?_) (iSup₂_le ?_)
  · rintro _ ⟨g, hg, rfl⟩
    exact le_iSup₂_of_le g hg (by simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, le_rfl])
  · intro g hg
    exact le_iSup₂_of_le (a • g) ⟨g, hg, rfl⟩
      (by simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, le_rfl])

/-- The dual scale can be transferred from the price rates to the multiplier. -/
theorem randomDualUtilityValue_smul_set (a : ℝ) :
    randomDualUtilityValue μ U (a • D) y = randomDualUtilityValue μ U D (y * a) := by
  unfold randomDualUtilityValue
  refine le_antisymm (le_iInf₂ ?_) (le_iInf₂ ?_)
  · intro g hg
    exact iInf₂_le_of_le (a • g) ⟨g, hg, rfl⟩
      (by simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, le_rfl])
  · rintro _ ⟨g, hg, rfl⟩
    exact iInf₂_le_of_le g hg (by simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, le_rfl])

/-- Multiplication by a positive scalar preserves the right-hand approach to zero. -/
theorem tendsto_pos_mul_nhdsGT_zero (ha : 0 < a) :
    Tendsto (fun z : ℝ ↦ a * z) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have hcont : Continuous (fun z : ℝ ↦ a * z) := continuous_const.mul continuous_id
    simpa only [mul_zero] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  · exact Filter.Eventually.mono (@self_mem_nhdsWithin ℝ _ 0 (Ioi 0)) fun z hz ↦ mul_pos ha hz

/-- Rescaling capital by a positive factor preserves strict concavity and both marginal limits. -/
theorem IsInadaUtility.comp_pos_mul {u : ℝ → ℝ} (hu : IsInadaUtility u) (ha : 0 < a) :
    IsInadaUtility (fun z ↦ u (a * z)) := by
  have hd (z : ℝ) (hz : 0 < z) := (hu.differentiableAt (a * z) (mul_pos ha hz)).hasDerivAt.comp z
    ((hasDerivAt_id z).const_mul a)
  have he (z : ℝ) (hz : 0 < z) : deriv (fun w ↦ u (a * w)) z = a * deriv u (a * z) := by
    simpa only [Function.comp_def, id_eq, mul_one, mul_comm] using (hd z hz).deriv
  refine ⟨⟨convex_Ioi _, ?_⟩, fun z hz ↦ (hd z hz).differentiableAt, ?_, ?_⟩
  · intro z hz w hw hne c d hc hd hcd
    have hp := hu.strictConcaveOn.2 (mul_pos ha hz) (mul_pos ha hw)
      (fun heq ↦ hne (mul_left_cancel₀ ha.ne' heq)) hc hd hcd
    simpa only [smul_eq_mul, mul_add, mul_left_comm a] using hp
  · exact ((tendsto_const_mul_atTop_of_pos ha).2
      (hu.tendsto_deriv_zero.comp (tendsto_pos_mul_nhdsGT_zero ha))).congr'
      (Filter.Eventually.mono (@self_mem_nhdsWithin ℝ _ 0 (Ioi 0)) fun z hz ↦ (he z hz).symm)
  · have ht : Tendsto (fun z ↦ a * deriv u (a * z)) atTop (𝓝 (a * 0)) :=
      tendsto_const_nhds.mul (hu.tendsto_deriv_atTop.comp
        ((tendsto_const_mul_atTop_of_pos ha).2 tendsto_id))
    simpa only [mul_zero] using ht.congr'
      ((eventually_gt_atTop (0 : ℝ)).mono fun z hz ↦ (he z hz).symm)

end MathFinLib
