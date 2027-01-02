/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Brownian.Malliavin.BrownianDerivative
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-!
# The Clark–Ocone formula

On the joint natural filtration of a finite Brownian family, the unique Itô integrands of a
Malliavin differentiable claim are the conditional expectations of its Malliavin derivatives on the
predictable σ-algebra for the time–probability product measure. This gives a predictable version
of the projection, with equality in the measure used by the Itô isometry.

## Main results

* `HasMalliavinDerivProcess.existsUnique_clarkOcone`: the Clark–Ocone representation of a claim.

## References

* [D. Nualart, *The Malliavin Calculus and Related Topics*][Nualart2006], Ch. 1

## Tags

Clark–Ocone formula, Malliavin derivative, martingale representation, predictable integrand,
MSC 60H07, MSC 60H05, MSC 91G20
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal InnerProductSpace

namespace MathFinLib
namespace HasMalliavinDerivProcess

open FilteredIto LpMulIsometry

/-- **Clark–Ocone.** The unique predictable integrands representing `H - E[H]` on the natural
filtration are the conditional expectations of `D` on the predictable σ-algebra of `(0,T] × Ω`.
The projection and equality are for `dt ⊗ μ`, not a choice of representative at each fixed date. -/
theorem existsUnique_clarkOcone {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Fintype J]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {B : J → ℝ≥0 → Ω → ℝ}
    {hBm : ∀ j t, Measurable (B j t)} {T : ℝ≥0}
    {h : IsBrownianFamily B (jointNatFiltration hBm) μ}
    {H : Ω → ℝ} {D : J → ℝ≥0 × Ω → ℝ}
    (hD : HasMalliavinDerivProcess h T H D) (hc : ∀ j ω, Continuous (B j · ω)) :
    ∃! φ : J → Lp ℝ 2 (trimMeasureT (μ := μ) T (jointNatFiltration hBm)),
      (H =ᵐ[μ] fun ω ↦ (∫ x, H x ∂μ) + (∑ j, itoIntegralCLM (h.filtered j) T (φ j)) ω) ∧
        ∀ j, (φ j : ℝ≥0 × Ω → ℝ) =ᵐ[(timeMeasureT T).prod μ]
          ((timeMeasureT T).prod μ)[D j | (jointNatFiltration hBm).predictable] := by
  classical
  let ℱ := jointNatFiltration hBm
  let ν := (timeMeasureT T).prod μ
  let V := Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)
  let I := vectorItoIsometry h T
  let e : lpMeas ℝ ℝ ℱ.predictable 2 ν ≃ₗᵢ[ℝ] V :=
    lpMeasToLpTrimLie ℝ ℝ 2 ν ℱ.predictable_le_prod
  let P (j : J) := condExpL2 ℝ ℝ ℱ.predictable_le_prod ((hD.memLp j).toLp (D j))
  let ψ (j : J) := e (P j)
  have hp (j : J) : e.symm (ψ j) = P j := e.symm_apply_apply _
  have he (f : V) : (e.symm f : Lp ℝ 2 ν) =ᵐ[ν] (f : ℝ≥0 × Ω → ℝ) :=
    lpTrimToLpMeas_ae_eq (𝕜 := ℝ) ℱ.predictable_le_prod f
  have hproj (j : J) (f : V) : ⟪ψ j, f⟫_ℝ = ∫ z, D j z * f z ∂ν := by
    rw [← e.symm.toLinearIsometry.inner_map_map]
    change ⟪(e.symm (ψ j) : Lp ℝ 2 ν), (e.symm f : Lp ℝ 2 ν)⟫_ℝ = _
    rw [hp j]
    rw [inner_condExpL2_eq_inner_fun ℱ.predictable_le_prod _ _ (lpMeas.aestronglyMeasurable _),
      inner_eq_integral_mul]
    exact integral_congr_ae (((hD.memLp j).coeFn_toLp).mul (he f))
  let H₂ := hD.memLp_fst.toLp H
  have hH₂ : H₂ =ᵐ[μ] H := hD.memLp_fst.coeFn_toLp
  have hH : AEStronglyMeasurable[ℱ T] H μ := by
    obtain ⟨G, hG, _⟩ := hD.exists_hasMalliavinDeriv
    exact (hG.aestronglyMeasurable_of_forall (isIsonormal_wienerIsometry h T) (ℱ.le T)
      (aestronglyMeasurable_wienerIsometry h hBm)).1
  obtain ⟨φ, hφ, hφ_unique⟩ :=
    existsUnique_sum_itoIntegral_representation h hc T H₂ (hH.congr hH₂.symm)
  have hmean : (∫ x, H₂ x ∂μ) = ∫ x, H x ∂μ := integral_congr_ae hH₂
  rw [hmean] at hφ
  have hrep : H =ᵐ[μ] fun ω ↦ (∫ x, H x ∂μ) + I (WithLp.toLp 2 φ) ω := hH₂.symm.trans hφ
  have htest (f : PiLp 2 fun _ : J ↦ V) :
      ⟪WithLp.toLp 2 φ, f⟫_ℝ = ⟪WithLp.toLp 2 ψ, f⟫_ℝ := by
    have hm : (fun ω ↦ H ω * I f ω) =ᵐ[μ]
        fun ω ↦ (∫ x, H x ∂μ) * I f ω + I (WithLp.toLp 2 φ) ω * I f ω :=
      hrep.mono fun ω hω ↦ by simpa only [add_mul] using congrArg (· * I f ω) hω
    have hi₁ : Integrable (fun ω ↦ (∫ x, H x ∂μ) * I f ω) μ :=
      ((Lp.memLp (I f)).integrable one_le_two).const_mul _
    have hi₂ : Integrable (fun ω ↦ I (WithLp.toLp 2 φ) ω * I f ω) μ :=
      (Lp.memLp (I (WithLp.toLp 2 φ))).integrable_mul (Lp.memLp (I f))
    have hi := integral_congr_ae hm
    rw [integral_add hi₁ hi₂, integral_const_mul,
      show ∫ ω, I f ω ∂μ = 0 from integral_vectorItoIsometry h T f, mul_zero, zero_add] at hi
    calc
      _ = ⟪I (WithLp.toLp 2 φ), I f⟫_ℝ := (I.inner_map_map _ _).symm
      _ = ∫ ω, H ω * I f ω ∂μ := (inner_eq_integral_mul _ _).trans hi.symm
      _ = ∑ j, ∫ z, D j z * f j z ∂ν := hD.integral_mul_vectorItoIsometry f
      _ = ∑ j, ⟪ψ j, f j⟫_ℝ := Finset.sum_congr rfl fun j _ ↦ (hproj j (f j)).symm
      _ = _ := rfl
  have hdiff := htest (WithLp.toLp 2 φ - WithLp.toLp 2 ψ)
  rw [← sub_eq_zero, ← inner_sub_left] at hdiff
  have heq : φ = ψ := congrArg WithLp.ofLp (sub_eq_zero.mp (inner_self_eq_zero.mp hdiff))
  refine ⟨φ, ⟨hH₂.symm.trans hφ, fun j ↦ ?_⟩, fun f hf ↦ ?_⟩
  · rw [heq]
    have hψ := (he (ψ j)).symm
    rw [hp j] at hψ
    exact hψ.trans ((hD.memLp j).condExpL2_ae_eq_condExp (𝕜 := ℝ) ℱ.predictable_le_prod)
  · apply hφ_unique
    rw [hmean]
    exact hH₂.trans hf.1

end HasMalliavinDerivProcess
end MathFinLib
