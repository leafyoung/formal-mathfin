/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Choice.Utility.VonNeumannMorgenstern
public import MathFinLib.Risk.EntropicRisk
public import Mathlib.Analysis.Convex.Deriv

/-!
# Sharing a risk: entropic agents and Pareto optimal splits

Finitely many agents share one total loss. Two classical statements.

**Entropic agents.** Agent `i` measures risk by the entropic risk measure `ρ_{γᵢ}` at risk
aversion `γᵢ > 0`. The least total risk `∑ ρ_{γᵢ}(Xᵢ)` over the splits of an essentially
bounded loss `X` into essentially bounded parts is the entropic risk at the pooled risk
aversion `1/γ = ∑ 1/γᵢ` (`entropicRiskSharing_min`), and it is attained when agent `i` takes
the fraction `γ/γᵢ` of the loss (`entropicRiskSharing_attained`). The proof of the lower bound
is Gibbs' variational inequality for each agent at the Esscher tilt of the total loss, which
is where the tilt attains the dual of `ρ_γ`.

## Main definitions

* `MathFinLib.RiskSharing.sharedRiskAversion`: the pooled risk aversion `1/γ = ∑ 1/γᵢ`.

## Main results

* `MathFinLib.RiskSharing.entropicRiskSharing_attained`, `entropicRiskSharing_min`: the least
  total entropic risk over bounded splits of a bounded loss, and the split attaining it.

## References

* [P. Barrieu, N. El Karoui, *Inf-convolution of risk measures and optimizing risk transfer*][BarrieuElKaroui2005], §4
* [K. Borch, *Equilibrium in a reinsurance market*][Borch1962], §3
* [J. Niakh, *Aggregation of risk utilities and tempered stable inf-convolution*][Niakh2023], Thm 2.5

## Tags

risk sharing, Pareto optimality, Borch theorem, entropic risk measure, inf-convolution,
MSC 91B30, MSC 91G70, JEL G22, JEL D81
-/

@[expose] public section

namespace MathFinLib.RiskSharing

open MeasureTheory Real Finset InformationTheory
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ι : Type*} [Fintype ι] [Nonempty ι]

/-! ### Entropic agents share a loss in proportion to their tolerance -/

/-- The **pooled risk aversion** of agents with risk aversions `γ i > 0`: `1/γ = ∑ 1/γᵢ`. -/
noncomputable def sharedRiskAversion (γ : ι → ℝ) : ℝ := (∑ i, (γ i)⁻¹)⁻¹

private theorem sum_inv_pos (γ : ι → ℝ) (hγ : ∀ i, 0 < γ i) : 0 < ∑ i, (γ i)⁻¹ := by
  obtain ⟨i₀⟩ : Nonempty ι := inferInstance
  exact Finset.sum_pos' (fun i _ => (inv_pos.2 (hγ i)).le)
    ⟨i₀, Finset.mem_univ i₀, inv_pos.2 (hγ i₀)⟩

theorem sharedRiskAversion_pos (γ : ι → ℝ) (hγ : ∀ i, 0 < γ i) : 0 < sharedRiskAversion γ :=
  inv_pos.2 (sum_inv_pos γ hγ)

theorem sharedRiskAversion_mul_sum (γ : ι → ℝ) (hγ : ∀ i, 0 < γ i) :
    sharedRiskAversion γ * ∑ i, (γ i)⁻¹ = 1 := by
  rw [sharedRiskAversion, inv_mul_cancel₀ (ne_of_gt (sum_inv_pos γ hγ))]

omit [IsProbabilityMeasure P] in
/-- Entropic risk does not see changes on a null set. -/
theorem entropicRisk_congr_ae {γ : ℝ} {f g : Ω → ℝ} (h : f =ᵐ[P] g) :
    entropicRisk f P γ = entropicRisk g P γ := by
  simp only [entropicRisk]
  exact congrArg (fun t => γ⁻¹ * Real.log t)
    (integral_congr_ae (h.fun_comp fun x ↦ exp (γ * x)))

omit [IsProbabilityMeasure P] in
/-- **Attainment of the least total entropic risk**: agent `i` takes the fraction
`γ/γᵢ = (1/γᵢ)/(∑ 1/γⱼ)` of the essentially bounded loss `X`, and the total risk is then the
entropic risk of `X` at the pooled aversion. -/
theorem entropicRiskSharing_attained (γ : ι → ℝ) (hγ : ∀ i, 0 < γ i) (X : Lp ℝ ∞ P) :
    ∑ i, entropicRisk ((sharedRiskAversion γ / γ i) • X) P (γ i)
      = entropicRisk X P (sharedRiskAversion γ) := by
  have hpos := sharedRiskAversion_pos γ hγ
  have hne (i : ι) : sharedRiskAversion γ / γ i ≠ 0 :=
    div_ne_zero hpos.ne' (ne_of_gt (hγ i))
  have hsmul (i : ι) :
      entropicRisk ((sharedRiskAversion γ / γ i) • X) P (γ i)
        = (sharedRiskAversion γ / γ i) * entropicRisk X P (sharedRiskAversion γ) := by
    rw [entropicRisk_congr_ae (Lp.coeFn_smul _ X), entropicRisk_smul (hne i)]
    exact congrArg (fun t => (sharedRiskAversion γ / γ i) * entropicRisk X P t)
      (div_mul_cancel₀ (sharedRiskAversion γ) (ne_of_gt (hγ i)))
  have hcoef : ∑ i, sharedRiskAversion γ / γ i = 1 := by
    have h1 (i : ι) : sharedRiskAversion γ / γ i = sharedRiskAversion γ * (γ i)⁻¹ :=
      div_eq_mul_inv _ _
    rw [Finset.sum_congr rfl fun i (_ : i ∈ univ) => h1 i, ← Finset.mul_sum,
      sharedRiskAversion_mul_sum γ hγ]
  rw [Finset.sum_congr rfl fun i _ => hsmul i, ← Finset.sum_mul, hcoef, one_mul]

/-- **The least total entropic risk**: for every split of the essentially bounded loss `X`
into essentially bounded parts `Xᵢ`, the total entropic risk of the parts is at least the
entropic risk of `X` at the pooled risk aversion. -/
theorem entropicRiskSharing_min (γ : ι → ℝ) (hγ : ∀ i, 0 < γ i) (X : Lp ℝ ∞ P)
    (Xs : ι → Lp ℝ ∞ P)
    (hsum : (fun ω ↦ ∑ i, (Xs i : Ω → ℝ) ω) =ᵐ[P] (X : Ω → ℝ)) :
    entropicRisk X P (sharedRiskAversion γ) ≤ ∑ i, entropicRisk (Xs i) P (γ i) := by
  have hpos := sharedRiskAversion_pos γ hγ
  have hexp : Integrable (fun ω ↦ exp (sharedRiskAversion γ * X ω)) P :=
    integrable_exp_mul_of_bounded X (sharedRiskAversion γ)
  have hQprob : IsProbabilityMeasure (P.tilted fun ω ↦ sharedRiskAversion γ * X ω) :=
    isProbabilityMeasure_tilted hexp
  have hac : (P.tilted fun ω ↦ sharedRiskAversion γ * X ω) ≪ P :=
    tilted_absolutelyContinuous P fun ω ↦ sharedRiskAversion γ * X ω
  have hXt : Integrable (X : Ω → ℝ) (P.tilted fun ω ↦ sharedRiskAversion γ * X ω) :=
    (Lp.memLp X).integrable_of_ac_top hac
  obtain ⟨hK, heq⟩ := klDiv_tilted_ne_top_and_eq_entropicRisk hpos hexp hXt
  have hXi (i : ι) : Integrable (Xs i : Ω → ℝ) (P.tilted fun ω ↦ sharedRiskAversion γ * X ω) :=
    (Lp.memLp (Xs i)).integrable_of_ac_top hac
  have hint : ∑ i, ∫ ω, (Xs i : Ω → ℝ) ω ∂(P.tilted fun ω ↦ sharedRiskAversion γ * X ω)
      = ∫ ω, (X : Ω → ℝ) ω ∂(P.tilted fun ω ↦ sharedRiskAversion γ * X ω) := by
    rw [← integral_finsetSum univ (fun i (_ : i ∈ univ) => hXi i)]
    exact integral_congr_ae (hac.ae_eq hsum)
  have hinv : (∑ i, (γ i)⁻¹) = (sharedRiskAversion γ)⁻¹ := by
    rw [sharedRiskAversion, inv_inv]
  have htotal : ∑ i, ((∫ ω, (Xs i : Ω → ℝ) ω ∂(P.tilted fun ω ↦ sharedRiskAversion γ * X ω))
        - (γ i)⁻¹ * (klDiv (P.tilted fun ω ↦ sharedRiskAversion γ * X ω) P).toReal)
      = ∫ ω, (X : Ω → ℝ) ω ∂(P.tilted fun ω ↦ sharedRiskAversion γ * X ω)
        - (sharedRiskAversion γ)⁻¹ * (klDiv (P.tilted fun ω ↦ sharedRiskAversion γ * X ω) P).toReal := by
    rw [Finset.sum_sub_distrib, hint, ← Finset.sum_mul, hinv]
  calc entropicRisk X P (sharedRiskAversion γ)
      = ∫ ω, (X : Ω → ℝ) ω ∂(P.tilted fun ω ↦ sharedRiskAversion γ * X ω)
          - (sharedRiskAversion γ)⁻¹ * (klDiv (P.tilted fun ω ↦ sharedRiskAversion γ * X ω) P).toReal :=
        heq.symm
    _ = ∑ i, ((∫ ω, (Xs i : Ω → ℝ) ω ∂(P.tilted fun ω ↦ sharedRiskAversion γ * X ω))
          - (γ i)⁻¹ * (klDiv (P.tilted fun ω ↦ sharedRiskAversion γ * X ω) P).toReal) := htotal.symm
    _ ≤ ∑ i, entropicRisk (Xs i) P (γ i) := Finset.sum_le_sum fun i _ =>
        integral_sub_inv_mul_klDiv_le_entropicRisk (hγ i)
          (integrable_exp_mul_of_bounded (Xs i) (γ i)) hK (hXi i)

end MathFinLib.RiskSharing
