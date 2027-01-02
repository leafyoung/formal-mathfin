/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# A Clark–Ocone hedge for the Black–Scholes call

Take the risk-neutral Brownian motion and the discounted stock with positive starting value and
nonzero volatility. Take the strike `K` in the same discounted units as the stock. The call is
replicated by predictable holdings in the stock. The holding times the stock's diffusion
coefficient is the predictable projection of `σ S_T 1_{S_T > K}`. This describes the actual stock
holding rather than only its exposure to Brownian motion.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal

namespace MathFinLib.Examples.BlackScholesClarkOcone

open Contracts.BlackScholes FilteredIto ItoIntegralAgainstMartingale LpMulIsometry
open ItoIntegralL2 (natFiltration)

/-- Replication of the discounted call and identification of the holding on time–probability
space. The gain is integrated against the discounted stock, with its actual bracket measure. -/
theorem call_stock_hedge {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {B : ℝ≥0 → Ω → ℝ} (hB : IsMeasurablePathPreBrownian B Q)
    (hc : ∀ ω, Continuous (B · ω))
    {S σ : ℝ} (hS : 0 < S) (hσ : σ ≠ 0) (T : ℝ≥0) (K : ℝ) :
    let A := pathAssets S 0 σ B
    let H := fun ω ↦ max (A () T ω - K) 0
    let v := stockVol hB hc T S σ
    let ν := (timeMeasureT T).prod Q
    ∃ ψ : Lp ℝ 2 (bracketMeasure (μ := Q) T v),
      (H =ᵐ[Q] fun ω ↦ (∫ x, H x ∂Q) +
        itoIntegralAgainstCLM hB.isFilteredPreBrownian_natural T v ψ ω) ∧
      (fun z ↦ v z * ψ z) =ᵐ[ν]
        ν[(fun z ↦ (if K < A () T z.2 then 1 else 0) * (σ * A () T z.2)) |
          (natFiltration hB.measurable).predictable] := by
  let A := pathAssets S 0 σ B
  let F := natFiltration hB.measurable
  let H := fun ω ↦ max (A () T ω - K) 0
  let D := fun z : ℝ≥0 × Ω ↦ (if K < A () T z.2 then 1 else 0) * (σ * A () T z.2)
  let h := isBrownianFamily_natFiltration hB
  have hG : HasMalliavinDeriv (wienerIsometry h T) (A () T)
      (fun ω ↦ (σ * A () T ω) • PiLp.single 2 () (timeIndicator T 0 T)) := by
    have he : A () T = fun ω ↦ gbmValue S 0 σ T (B T ω) :=
      funext (pathAssets_eq_gbmValue S 0 σ B T)
    rw [he]
    exact hasMalliavinDeriv_gbmValue h S 0 σ le_rfl
  have hd : HasMalliavinDerivProcess h T (A () T) (fun _ z ↦ σ * A () T z.2) := by
    refine hG.hasMalliavinDerivProcess (fun _ ↦
      hG.memLp.aestronglyMeasurable.comp_snd.const_mul σ) (.of_forall fun ω j ↦ ?_)
    cases j
    have hI : timeIndicator T 0 T =ᵐ[timeMeasureT T] (Ioc 0 T).indicator (fun _ ↦ 1) :=
      indicatorConstLp_coeFn
    filter_upwards [hI, ae_restrict_mem measurableSet_Ioc,
      Lp.coeFn_smul (σ * A () T ω) (timeIndicator T 0 T)] with t hi ht hs
    simp only [PiLp.smul_apply, PiLp.single_apply, ite_true, hs, Pi.smul_apply, hi,
      indicator_of_mem ht, smul_eq_mul, mul_one]
  have identify (G : Filtration ℝ≥0 _)
      (hF : G = jointNatFiltration (B := fun _ : Unit ↦ B) (fun _ ↦ hB.measurable))
      (hG : IsBrownianFamily (fun _ : Unit ↦ B) G Q)
      (hD : HasMalliavinDerivProcess hG T H (fun _ ↦ D)) :
      ∃ φ : Lp ℝ 2 (trimMeasureT (μ := Q) T G),
        (H =ᵐ[Q] fun ω ↦ (∫ x, H x ∂Q) + itoIntegralCLM (hG.filtered ()) T φ ω) ∧
        (φ : ℝ≥0 × Ω → ℝ) =ᵐ[(timeMeasureT T).prod Q]
          ((timeMeasureT T).prod Q)[D | G.predictable] := by
    subst G
    obtain ⟨φ, ⟨hφ, hP⟩, _⟩ := hD.existsUnique_clarkOcone (fun _ ↦ hc)
    exact ⟨φ (), by simpa only [Fintype.sum_unique] using hφ, hP ()⟩
  obtain ⟨φ, hφ, hP⟩ := identify F (jointNatFiltration_of_unique
    (fun _ : Unit ↦ hB.measurable)).symm h (hd.posPart_sub K)
  let v := stockVol hB hc T S σ
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Lp ℝ 2 (bracketMeasure (μ := Q) T v),
      mulLI (trimMeasureT (μ := Q) T F) (Lp.stronglyMeasurable v).measurable ψ = φ :=
    exists_mulLI_eq (Lp.stronglyMeasurable v).measurable (stockVol_ne_zero hB hc T hS hσ) φ
  refine ⟨ψ, ?_, ?_⟩
  · change H =ᵐ[Q] fun ω ↦ (∫ x, H x ∂Q) +
      itoIntegralAgainstCLM hB.isFilteredPreBrownian_natural T v ψ ω
    rw [itoIntegralAgainstCLM_apply, hψ]
    exact hφ
  · have hv : (φ : ℝ≥0 × Ω → ℝ) =ᵐ[trimMeasureT (μ := Q) T F] fun z ↦ v z * ψ z := by
      rw [← hψ]
      exact coeFn_mulLI _ (Lp.stronglyMeasurable v).measurable ψ
    have he : (φ : ℝ≥0 × Ω → ℝ) =ᵐ[(timeMeasureT T).prod Q] fun z ↦ v z * ψ z :=
      ae_of_ae_trim F.predictable_le_prod hv
    exact he.symm.trans hP

end MathFinLib.Examples.BlackScholesClarkOcone
