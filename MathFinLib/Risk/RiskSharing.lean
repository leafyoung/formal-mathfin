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

**Pareto optimal splits.** A feasible split is Pareto optimal when no other feasible split
makes every agent weakly better off in expected utility and one agent strictly better off
(`IsParetoOptimal`). On a finite space with strictly positive state weights and utilities that
are differentiable, strictly increasing and strictly concave (`IsUtilityProfile`), a feasible
split is Pareto optimal exactly when the agents' marginal-utility densities have a positive
representative: weights `αᵢ > 0` with `αᵢ uᵢ'(Yᵢ ω)` the same over agents in each state
(`borch_of_isParetoOptimal`, `isParetoOptimal_of_borch`). Sufficiency is the tangent-line
inequality for concave utilities; necessity moves a small amount between two agents in one
state and back in another, where different marginal-utility ratios let both agents gain, so
no separation theorem is used. Under the condition each share rises with the total endowment
(`shares_mono_of_isParetoOptimal`).

## Main definitions

* `MathFinLib.RiskSharing.sharedRiskAversion`: the pooled risk aversion `1/γ = ∑ 1/γᵢ`.
* `MathFinLib.RiskSharing.IsUtilityProfile`: differentiable, strictly increasing, strictly
  concave utilities for every agent.
* `MathFinLib.RiskSharing.IsParetoOptimal`: feasibility plus no strict Pareto improvement.

## Main results

* `MathFinLib.RiskSharing.entropicRiskSharing_attained`, `entropicRiskSharing_min`: the least
  total entropic risk over bounded splits of a bounded loss, and the split attaining it.
* `MathFinLib.RiskSharing.isParetoOptimal_of_borch`: the marginal-utility condition implies
  Pareto optimality.
* `MathFinLib.RiskSharing.borch_of_isParetoOptimal`: on a finite space with positive state
  weights, Pareto optimality implies the marginal-utility condition.
* `MathFinLib.RiskSharing.shares_mono_of_isParetoOptimal`: under the condition, each share is nondecreasing
  in the total endowment.
* `MathFinLib.RiskSharing.isParetoOptimal_entropicSplit`: the two halves meet — for exponential
  utilities `uᵢ x = -exp (-γᵢ x)` the entropic-optimal split `(γ/γᵢ) • X` is Pareto optimal.

## References

* [P. Barrieu, N. El Karoui, *Inf-convolution of risk measures and optimal risk
  transfer*][BarrieuElKaroui2005], §4
* [K. Borch, *Equilibrium in a reinsurance market*][Borch1962], §3
* [F. Niakh, *A fixed point approach for computing actuarially fair Pareto optimal
  risk-sharing rules*][Niakh2023] (arXiv:2303.05421), Thm 2.5

## Tags

risk sharing, Pareto optimality, Borch theorem, entropic risk measure, inf-convolution,
MSC 91G70, JEL G22, JEL D81
-/

@[expose] public section

namespace MathFinLib.RiskSharing

open MeasureTheory Real Finset Filter InformationTheory
open scoped ENNReal Topology

section Entropic

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ι : Type*} [Fintype ι] [Nonempty ι]

/-! ### Entropic agents share a loss in proportion to their tolerance -/

/-- The **pooled risk aversion** of agents with risk aversions `γ i > 0`: `1/γ = ∑ 1/γᵢ`. -/
noncomputable def sharedRiskAversion (γ : ι → ℝ) : ℝ := (∑ i, (γ i)⁻¹)⁻¹

theorem sharedRiskAversion_pos (γ : ι → ℝ) (hγ : ∀ i, 0 < γ i) : 0 < sharedRiskAversion γ := by
  obtain ⟨i₀⟩ : Nonempty ι := inferInstance
  refine inv_pos.2 (Finset.sum_pos' (fun i _ => (inv_pos.2 (hγ i)).le)
    ⟨i₀, Finset.mem_univ i₀, inv_pos.2 (hγ i₀)⟩)

theorem sharedRiskAversion_mul_sum (γ : ι → ℝ) (hγ : ∀ i, 0 < γ i) :
    sharedRiskAversion γ * ∑ i, (γ i)⁻¹ = 1 := by
  rw [sharedRiskAversion]
  obtain ⟨i₀⟩ : Nonempty ι := inferInstance
  exact inv_mul_cancel₀ (ne_of_gt (Finset.sum_pos' (fun i _ => (inv_pos.2 (hγ i)).le)
    ⟨i₀, Finset.mem_univ i₀, inv_pos.2 (hγ i₀)⟩))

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
        - (sharedRiskAversion γ)⁻¹
          * (klDiv (P.tilted fun ω ↦ sharedRiskAversion γ * X ω) P).toReal := by
    rw [Finset.sum_sub_distrib, hint, ← Finset.sum_mul, hinv]
  calc entropicRisk X P (sharedRiskAversion γ)
      = ∫ ω, (X : Ω → ℝ) ω ∂(P.tilted fun ω ↦ sharedRiskAversion γ * X ω)
          - (sharedRiskAversion γ)⁻¹
            * (klDiv (P.tilted fun ω ↦ sharedRiskAversion γ * X ω) P).toReal :=
        heq.symm
    _ = ∑ i, ((∫ ω, (Xs i : Ω → ℝ) ω ∂(P.tilted fun ω ↦ sharedRiskAversion γ * X ω))
          - (γ i)⁻¹ * (klDiv (P.tilted fun ω ↦ sharedRiskAversion γ * X ω) P).toReal) := htotal.symm
    _ ≤ ∑ i, entropicRisk (Xs i) P (γ i) := Finset.sum_le_sum fun i _ =>
        integral_sub_inv_mul_klDiv_le_entropicRisk (hγ i)
          (integrable_exp_mul_of_bounded (Xs i) (γ i)) hK (hXi i)


end Entropic

/-! ### Pareto optimal splits: Borch's theorem -/

section Borch

variable {ι : Type*} [Fintype ι] [Nonempty ι] {Ω : Type*} [Fintype Ω]

/-- The profile of Borch's agents: utilities that are differentiable, strictly increasing and
strictly concave on the whole line. -/
structure IsUtilityProfile (u : ι → ℝ → ℝ) : Prop where
  differentiable : ∀ i, Differentiable ℝ (u i)
  strictMono : ∀ i, StrictMono (u i)
  strictConcave : ∀ i, StrictConcaveOn ℝ Set.univ (u i)

omit [Fintype Ω] [Fintype ι] [Nonempty ι] in
/-- The marginal utility of a Borch agent is strictly positive everywhere: a strictly
increasing strictly concave differentiable utility has neither a flat nor a decreasing
stretch. -/
private theorem deriv_pos {u : ι → ℝ → ℝ} (hu : IsUtilityProfile u) (i : ι) (x : ℝ) :
    0 < deriv (u i) x := by
  have h1 : slope (u i) x (x + 1) < deriv (u i) x :=
    (hu.strictConcave i).slope_lt_deriv (Set.mem_univ x) (Set.mem_univ (x + 1)) (by linarith)
      (hu.differentiable i x)
  have h2 : 0 < slope (u i) x (x + 1) := by
    rw [slope_def_field]
    exact div_pos (by linarith [hu.strictMono i (show (x:ℝ) < x + 1 by linarith)])
      (by linarith)
  exact h2.trans h1

omit [Fintype Ω] [Fintype ι] [Nonempty ι] in
private theorem deriv_strictAnti {u : ι → ℝ → ℝ} (hu : IsUtilityProfile u) (i : ι) :
    StrictAnti (deriv (u i)) := by
  intro a b hab
  exact (hu.strictConcave i).strictAntiOn_deriv (fun x _ => hu.differentiable i x)
    (Set.mem_univ a) (Set.mem_univ b) hab

omit [Fintype Ω] [Fintype ι] [Nonempty ι] in
private theorem tangent_bound {u : ι → ℝ → ℝ} (hu : IsUtilityProfile u) (i : ι) (x z : ℝ) :
    u i z ≤ u i x + deriv (u i) x * (z - x) := by
  rcases lt_trichotomy z x with h | h | h
  · have hs : deriv (u i) x ≤ slope (u i) z x :=
      (hu.strictConcave i).concaveOn.deriv_le_slope (Set.mem_univ z) (Set.mem_univ x) h
        (hu.differentiable i x)
    rw [slope_def_field] at hs
    have hxz : 0 < x - z := by linarith
    have hprod : deriv (u i) x * (x - z) = deriv (u i) x * x - deriv (u i) x * z := by ring
    linarith [(le_div_iff₀ hxz).mp hs, hprod]
  · subst h
    linarith
  · have hs : slope (u i) x z ≤ deriv (u i) x :=
      (hu.strictConcave i).concaveOn.slope_le_deriv (Set.mem_univ x) (Set.mem_univ z) h
        (hu.differentiable i x)
    rw [slope_def_field] at hs
    have hxz : 0 < z - x := by linarith
    have hprod : deriv (u i) x * (z - x) = deriv (u i) x * z - deriv (u i) x * x := by ring
    linarith [(div_le_iff₀ hxz).mp hs, hprod]

omit [Nonempty ι] in
/-- A feasible allocation `Y` of the endowment `S` is **Pareto optimal** when no other feasible
allocation makes every agent weakly better off in expected utility and one agent strictly
better off. -/
structure IsParetoOptimal (u : ι → ℝ → ℝ) (p : Ω → ℝ) (S : Ω → ℝ) (Y : ι → Ω → ℝ) : Prop where
  feasible : ∀ ω, ∑ i, Y i ω = S ω
  noImprovement : ∀ Z : ι → Ω → ℝ, (∀ ω, ∑ i, Z i ω = S ω) →
    (∀ i, expectedUtility univ (fun ω ↦ u i (Z i ω)) p
        ≥ expectedUtility univ (fun ω ↦ u i (Y i ω)) p) →
    ∀ i, expectedUtility univ (fun ω ↦ u i (Z i ω)) p
        = expectedUtility univ (fun ω ↦ u i (Y i ω)) p

omit [Nonempty ι] in
/-- **Borch's marginal-utility condition implies Pareto optimality**: if the agents'
marginal-utility densities have a positive representative, weights `αᵢ > 0` with
`αᵢ · uᵢ'(Yᵢ ω)` the same over agents in each state `ω`, then no feasible reallocation makes
every agent weakly better off and one strictly better off. The argument is the tangent-line
inequality for concave utilities and needs no structure on the space of states. -/
theorem isParetoOptimal_of_borch {u : ι → ℝ → ℝ} (hu : IsUtilityProfile u) {p : Ω → ℝ}
    (hp : ∀ ω, 0 < p ω) {S : Ω → ℝ} {Y : ι → Ω → ℝ} (hY : ∀ ω, ∑ i, Y i ω = S ω)
    (hborch : ∃ α : ι → ℝ, (∀ i, 0 < α i) ∧ ∃ lam : Ω → ℝ,
      ∀ i ω, α i * deriv (u i) (Y i ω) = lam ω) :
    IsParetoOptimal u p S Y := by
  classical
  obtain ⟨α, hαpos, lam, hlam⟩ := hborch
  refine ⟨hY, fun Z hZ hdom => ?_⟩
  have hpt (σ : Ω) : ∑ i, α i * u i (Z i σ) ≤ ∑ i, α i * u i (Y i σ) := by
    have hi (i : ι) : α i * u i (Z i σ) ≤ α i * u i (Y i σ) + lam σ * (Z i σ - Y i σ) := by
      calc α i * u i (Z i σ)
          ≤ α i * (u i (Y i σ) + deriv (u i) (Y i σ) * (Z i σ - Y i σ)) :=
            mul_le_mul_of_nonneg_left (tangent_bound hu i (Y i σ) (Z i σ)) (le_of_lt (hαpos i))
        _ = α i * u i (Y i σ) + α i * deriv (u i) (Y i σ) * (Z i σ - Y i σ) := by ring
        _ = α i * u i (Y i σ) + lam σ * (Z i σ - Y i σ) := by rw [hlam i σ]
    calc ∑ i, α i * u i (Z i σ)
        ≤ ∑ i, (α i * u i (Y i σ) + lam σ * (Z i σ - Y i σ)) := Finset.sum_le_sum fun i _ => hi i
      _ = ∑ i, α i * u i (Y i σ) + lam σ * (∑ i, Z i σ - ∑ i, Y i σ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_sub_distrib]
      _ = ∑ i, α i * u i (Y i σ) := by rw [hZ, hY, sub_self, mul_zero, add_zero]
  have hsplit : ∀ F : ι → Ω → ℝ, ∑ i, α i * expectedUtility univ (fun ω ↦ u i (F i ω)) p
      = ∑ ω, p ω * (∑ i, α i * u i (F i ω)) := by
    intro F
    have e1 : ∀ i, α i * expectedUtility univ (fun ω ↦ u i (F i ω)) p
        = ∑ ω, α i * (p ω * u i (F i ω)) := fun i => by
      rw [show expectedUtility univ (fun ω ↦ u i (F i ω)) p = ∑ ω, p ω * u i (F i ω) from rfl,
        Finset.mul_sum]
    calc ∑ i, α i * expectedUtility univ (fun ω ↦ u i (F i ω)) p
        = ∑ i, ∑ ω, α i * (p ω * u i (F i ω)) := Finset.sum_congr rfl fun i _ => e1 i
      _ = ∑ ω, ∑ i, α i * (p ω * u i (F i ω)) := Finset.sum_comm
      _ = ∑ ω, p ω * (∑ i, α i * u i (F i ω)) := Finset.sum_congr rfl fun ω _ => by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
  have hwd : ∑ ω, p ω * (∑ i, α i * u i (Z i ω)) ≤ ∑ ω, p ω * (∑ i, α i * u i (Y i ω)) :=
    Finset.sum_le_sum fun ω _ =>
      mul_le_mul_of_nonneg_left (hpt ω) (le_of_lt (hp ω))
  intro i
  by_contra hne
  have hstrict : expectedUtility univ (fun ω ↦ u i (Z i ω)) p
      > expectedUtility univ (fun ω ↦ u i (Y i ω)) p := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact absurd (hdom i) (by linarith)
    · exact h
  have hgt : ∑ j, α j * expectedUtility univ (fun ω ↦ u j (Z j ω)) p
      > ∑ j, α j * expectedUtility univ (fun ω ↦ u j (Y j ω)) p := by
    have hnonneg : ∀ j ∈ (Finset.univ : Finset ι), 0 ≤ α j *
        (expectedUtility univ (fun ω ↦ u j (Z j ω)) p
          - expectedUtility univ (fun ω ↦ u j (Y j ω)) p) := fun j _ =>
      mul_nonneg (le_of_lt (hαpos j)) (by linarith [hdom j])
    have hsingle := Finset.single_le_sum (f := fun j => α j *
      (expectedUtility univ (fun ω ↦ u j (Z j ω)) p
        - expectedUtility univ (fun ω ↦ u j (Y j ω)) p)) hnonneg (Finset.mem_univ i)
    calc ∑ j, α j * expectedUtility univ (fun ω ↦ u j (Z j ω)) p
        = ∑ j, (α j * expectedUtility univ (fun ω ↦ u j (Y j ω)) p
            + α j * (expectedUtility univ (fun ω ↦ u j (Z j ω)) p
              - expectedUtility univ (fun ω ↦ u j (Y j ω)) p)) :=
          Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ j, α j * expectedUtility univ (fun ω ↦ u j (Y j ω)) p
            + ∑ j, α j * (expectedUtility univ (fun ω ↦ u j (Z j ω)) p
              - expectedUtility univ (fun ω ↦ u j (Y j ω)) p) := Finset.sum_add_distrib
      _ > ∑ j, α j * expectedUtility univ (fun ω ↦ u j (Y j ω)) p := by
          have hpos : 0 < α i * (expectedUtility univ (fun ω ↦ u i (Z i ω)) p
              - expectedUtility univ (fun ω ↦ u i (Y i ω)) p) :=
            mul_pos (hαpos i) (by linarith)
          linarith
  rw [hsplit Z, hsplit Y] at hgt
  linarith

omit [Nonempty ι] in
/-- A positive derivative at `0` gives a strict gain for a small positive step; combined with
the two-state transfer below. -/
private theorem exists_strictImprovement_of_minor {u : ι → ℝ → ℝ} (hu : IsUtilityProfile u)
    {p : Ω → ℝ} (hp : ∀ ω, 0 < p ω) {S : Ω → ℝ} {Y : ι → Ω → ℝ}
    (hY : ∀ ω, ∑ k, Y k ω = S ω) {i i₀ : ι} {ω ω₀ : Ω} (hii : i ≠ i₀) (hww : ω ≠ ω₀)
    (hminor : deriv (u i) (Y i ω) * deriv (u i₀) (Y i₀ ω₀)
      > deriv (u i₀) (Y i₀ ω) * deriv (u i) (Y i ω₀)) :
    ∃ Z : ι → Ω → ℝ, (∀ σ, ∑ k, Z k σ = S σ) ∧
      (∀ k, expectedUtility univ (fun σ ↦ u k (Z k σ)) p
        ≥ expectedUtility univ (fun σ ↦ u k (Y k σ)) p) ∧
      expectedUtility univ (fun σ ↦ u i (Z i σ)) p
        > expectedUtility univ (fun σ ↦ u i (Y i σ)) p ∧
      expectedUtility univ (fun σ ↦ u i₀ (Z i₀ σ)) p
        > expectedUtility univ (fun σ ↦ u i₀ (Y i₀ σ)) p := by
  classical
  have hM1 := deriv_pos hu i (Y i ω)
  have hM2 := deriv_pos hu i (Y i ω₀)
  have hM3 := deriv_pos hu i₀ (Y i₀ ω)
  have hM4 := deriv_pos hu i₀ (Y i₀ ω₀)
  have hratio : deriv (u i) (Y i ω) / deriv (u i) (Y i ω₀)
      > deriv (u i₀) (Y i₀ ω) / deriv (u i₀) (Y i₀ ω₀) := by
    rw [gt_iff_lt]
    exact (div_lt_div_iff₀ (deriv_pos hu i₀ (Y i₀ ω₀)) (deriv_pos hu i (Y i ω₀))).mpr
      (by linarith)
  have hdiff : 0 < deriv (u i) (Y i ω) / deriv (u i) (Y i ω₀)
      - deriv (u i₀) (Y i₀ ω) / deriv (u i₀) (Y i₀ ω₀) := by linarith
  set r : ℝ := (p ω / p ω₀) * ((deriv (u i) (Y i ω) / deriv (u i) (Y i ω₀)
      + deriv (u i₀) (Y i₀ ω) / deriv (u i₀) (Y i₀ ω₀)) / 2) with hrdef
  have hrpos : 0 < r := by
    rw [hrdef]
    exact mul_pos (div_pos (hp ω) (hp ω₀)) (by positivity)
  set c : ι → Ω → ℝ := fun k σ =>
    if k = i then (if σ = ω then (1:ℝ) else if σ = ω₀ then -r else 0)
    else if k = i₀ then (if σ = ω then -(1:ℝ) else if σ = ω₀ then r else 0) else 0 with hcdef
  have hciω : c i ω = 1 := by simp [hcdef]
  have hciω₀ : c i ω₀ = -r := by simp [hcdef, Ne.symm hww]
  have hci₀ω : c i₀ ω = -1 := by simp [hcdef, Ne.symm hii]
  have hci₀ω₀ : c i₀ ω₀ = r := by simp [hcdef, Ne.symm hii, Ne.symm hww]
  have hc0 (k : ι) (σ : Ω) (h1 : k ≠ i) (h2 : k ≠ i₀) : c k σ = 0 := by
    simp [hcdef, h1, h2]
  have hcsumω : ∑ k, c k ω = 0 := by
    rw [(Finset.insert_erase (Finset.mem_univ i)).symm,
      Finset.sum_insert (by simp), hciω,
      Finset.sum_eq_single_of_mem i₀ (Finset.mem_erase.mpr ⟨Ne.symm hii, Finset.mem_univ i₀⟩)
        (fun k hmem hk => by
          exact hc0 k ω (Finset.mem_erase.mp hmem).1 hk),
      hci₀ω]
    ring
  have hcsumω₀ : ∑ k, c k ω₀ = 0 := by
    rw [(Finset.insert_erase (Finset.mem_univ i)).symm,
      Finset.sum_insert (by simp), hciω₀,
      Finset.sum_eq_single_of_mem i₀ (Finset.mem_erase.mpr ⟨Ne.symm hii, Finset.mem_univ i₀⟩)
        (fun k hmem hk => by
          exact hc0 k ω₀ (Finset.mem_erase.mp hmem).1 hk),
      hci₀ω₀]
    ring
  have hczero (k : ι) (σ : Ω) (hσ : σ ≠ ω) (hσ' : σ ≠ ω₀) : c k σ = 0 := by
    rcases eq_or_ne k i with rfl | hk
    · simp [hcdef, hσ, hσ']
    rcases eq_or_ne k i₀ with rfl | hk'
    · simp [hcdef, hk, hσ, hσ']
    · exact hc0 k σ hk hk'
  have hcsum (σ : Ω) : ∑ k, c k σ = 0 := by
    rcases eq_or_ne σ ω with rfl | hσ
    · exact hcsumω
    rcases eq_or_ne σ ω₀ with rfl | hσ'
    · exact hcsumω₀
    · exact Finset.sum_eq_zero
        fun (k : ι) (_ : k ∈ (Finset.univ : Finset ι)) => hczero k σ hσ hσ'
  have hfeas (t : ℝ) (σ : Ω) : ∑ k, (Y k σ + c k σ * t) = S σ := by
    rw [← hY σ, Finset.sum_add_distrib, ← Finset.sum_mul, hcsum σ, zero_mul, add_zero]
  have hGk (k : ι) : HasDerivAt
      (fun t ↦ expectedUtility univ (fun σ ↦ u k (Y k σ + c k σ * t)) p
        - expectedUtility univ (fun σ ↦ u k (Y k σ)) p)
      (p ω * deriv (u k) (Y k ω) * c k ω + p ω₀ * deriv (u k) (Y k ω₀) * c k ω₀) 0 := by
    have hid (σ : Ω) : HasDerivAt (fun t : ℝ ↦ c k σ * t) (c k σ) 0 := by
      simpa using HasDerivAt.const_mul (c k σ) (hasDerivAt_id 0)
    have hterm (σ : Ω) : HasDerivAt (fun t ↦ p σ * u k (Y k σ + c k σ * t))
        (p σ * (deriv (u k) (Y k σ) * c k σ)) 0 := by
      have hin : HasDerivAt (fun t : ℝ ↦ Y k σ + c k σ * t) (c k σ) 0 := by
        simpa using HasDerivAt.const_add (Y k σ) (hid σ)
      have hu' : HasDerivAt (u k) (deriv (u k) (Y k σ)) (Y k σ + c k σ * 0) := by
        simpa using DifferentiableAt.hasDerivAt (hu.differentiable k (Y k σ))
      exact HasDerivAt.const_mul _ (hu'.comp 0 hin)
    have hcoll : ∑ σ, p σ * (deriv (u k) (Y k σ) * c k σ)
        = p ω * deriv (u k) (Y k ω) * c k ω + p ω₀ * deriv (u k) (Y k ω₀) * c k ω₀ := by
      set rest : Finset Ω := (univ.erase ω).erase ω₀ with hrestdef
      have huniv : univ = insert ω (insert ω₀ rest) := by
        ext σ
        simp only [Finset.mem_insert, Finset.mem_erase, hrestdef]
        by_cases h1 : σ = ω
        · subst h1
          simp
        by_cases h2 : σ = ω₀
        · subst h2
          simp [Ne.symm hww]
        · simp [h1, h2]
      rw [huniv, Finset.sum_insert (by simp [hrestdef, Ne.symm hww]),
        Finset.sum_insert (by simp [hrestdef]),
        Finset.sum_eq_zero (fun σ hσ => by
          obtain ⟨h1, h2⟩ : σ ≠ ω ∧ σ ≠ ω₀ := by
            simp only [hrestdef, Finset.mem_erase] at hσ
            exact ⟨hσ.2.1, hσ.1⟩
          simp [hczero k σ h1 h2])]
      ring
    simp only [expectedUtility]
    have hsum := HasDerivAt.sum fun σ (_ : σ ∈ univ) => hterm σ
    rw [hcoll] at hsum
    simpa using hsum.sub_const (∑ σ, p σ * u k (Y k σ))
  have hDi : 0 < p ω * deriv (u i) (Y i ω) * c i ω + p ω₀ * deriv (u i) (Y i ω₀) * c i ω₀ := by
    rw [hciω, mul_one, hciω₀, mul_neg, ← sub_eq_add_neg, hrdef]
    set q : ℝ := deriv (u i) (Y i ω) / deriv (u i) (Y i ω₀) with hqdef
    set e : ℝ := deriv (u i₀) (Y i₀ ω) / deriv (u i₀) (Y i₀ ω₀) with hedef
    have hkey : deriv (u i) (Y i ω) = deriv (u i) (Y i ω₀) * q := by
      rw [hqdef]
      exact (mul_div_cancel₀ (deriv (u i) (Y i ω))
        (ne_of_gt (deriv_pos hu i (Y i ω₀)))).symm
    rw [hkey]
    have hp₀ : p ω₀ ≠ 0 := ne_of_gt (hp ω₀)
    have hform : p ω * (deriv (u i) (Y i ω₀) * q)
        - p ω₀ * deriv (u i) (Y i ω₀) * (p ω / p ω₀ * ((q + e) / 2))
        = deriv (u i) (Y i ω₀) * p ω * (q - e) / 2 := by
      field_simp [hp₀]
      ring
    rw [hform]
    exact div_pos (mul_pos (mul_pos (deriv_pos hu i (Y i ω₀)) (hp ω)) hdiff) two_pos
  have hDi₀ : 0 < p ω * deriv (u i₀) (Y i₀ ω) * c i₀ ω
      + p ω₀ * deriv (u i₀) (Y i₀ ω₀) * c i₀ ω₀ := by
    rw [hci₀ω, mul_neg, mul_one, hci₀ω₀, hrdef]
    set q : ℝ := deriv (u i) (Y i ω) / deriv (u i) (Y i ω₀) with hqdef
    set e : ℝ := deriv (u i₀) (Y i₀ ω) / deriv (u i₀) (Y i₀ ω₀) with hedef
    have hkey : deriv (u i₀) (Y i₀ ω) = deriv (u i₀) (Y i₀ ω₀) * e := by
      rw [hedef]
      exact (mul_div_cancel₀ (deriv (u i₀) (Y i₀ ω))
        (ne_of_gt (deriv_pos hu i₀ (Y i₀ ω₀)))).symm
    rw [hkey]
    have hp₀ : p ω₀ ≠ 0 := ne_of_gt (hp ω₀)
    have hform : -(p ω * (deriv (u i₀) (Y i₀ ω₀) * e))
        + p ω₀ * deriv (u i₀) (Y i₀ ω₀) * (p ω / p ω₀ * ((q + e) / 2))
        = deriv (u i₀) (Y i₀ ω₀) * p ω * (q - e) / 2 := by
      field_simp [hp₀]
      ring
    rw [hform]
    exact div_pos (mul_pos (mul_pos (deriv_pos hu i₀ (Y i₀ ω₀)) (hp ω)) hdiff) two_pos
  have exists_pos_deriv_gain : ∀ {f : ℝ → ℝ} {D : ℝ},
      HasDerivAt f D 0 → 0 < D →
      ∃ δ : ℝ, 0 < δ ∧ ∀ h, 0 < h → h < δ → 0 < f h - f 0 := by
    intro f D hf hD
    have hD2 : 0 < D / 2 := by linarith
    have hq : Tendsto (slope f 0) (𝓝 0 ⊓ 𝓟 {(0:ℝ)}ᶜ) (𝓝 D) :=
      hasDerivAtFilter_iff_tendsto_slope.1 hf
    have hr : Tendsto (slope f 0) (𝓝[(Set.Ioi (0:ℝ))] 0) (𝓝 D) :=
      hq.mono_left (inf_le_inf le_rfl (Filter.principal_mono.2 fun x hx => ne_of_gt hx))
    have hev : ∀ᶠ h in 𝓝[(Set.Ioi (0:ℝ))] 0, slope f 0 h ∈ Set.Ioi (D / 2) :=
      hr.eventually (Ioi_mem_nhds (show (D:ℝ) / 2 < D by linarith))
    rw [eventually_nhdsWithin_iff] at hev
    obtain ⟨ε, hε, hε'⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨min ε (1:ℝ), by positivity, ?_⟩
    intro h hh hhlt
    have hdist : dist h 0 < ε := by
      rw [Real.dist_eq, abs_of_pos (show (0:ℝ) < h - 0 by linarith)]
      have hmin := min_le_left ε (1:ℝ)
      linarith
    have h1 : D / 2 < (f h - f 0) / h := by
      have hmem := hε' hdist hh
      rw [slope_def_field, sub_zero] at hmem
      exact Set.mem_Ioi.mp hmem
    have h3 : 0 < h * (D / 2) := mul_pos hh hD2
    have h4 := mul_lt_mul_of_pos_left h1 hh
    rw [mul_div_cancel₀ (f h - f 0) (ne_of_gt hh)] at h4
    linarith
  obtain ⟨δi, hδi, hgaini⟩ := exists_pos_deriv_gain (hGk i) hDi
  obtain ⟨δ0, hδ0, hgain0⟩ := exists_pos_deriv_gain (hGk i₀) hDi₀
  refine ⟨fun k σ => Y k σ + c k σ * (min δi δ0 / 2), fun σ => hfeas _ σ, ?_, ?_, ?_⟩
  · intro k
    rcases eq_or_ne k i with rfl | hk
    · have hgain := hgaini (min δi δ0 / 2) (by positivity) (by
        have := min_le_left δi δ0
        linarith)
      have hz : expectedUtility univ (fun σ ↦ u k (Y k σ + c k σ * 0)) p
          = expectedUtility univ (fun σ ↦ u k (Y k σ)) p := by
        simp [expectedUtility]
      rw [hz] at hgain
      exact le_of_lt (show expectedUtility univ (fun σ ↦ u k (Y k σ)) p
          < expectedUtility univ
              (fun σ ↦ u k (Y k σ + c k σ * (min δi δ0 / 2))) p by
        linarith)
    rcases eq_or_ne k i₀ with rfl | hk'
    · have hgain := hgain0 (min δi δ0 / 2) (by positivity) (by
        have := min_le_right δi δ0
        linarith)
      have hz : expectedUtility univ (fun σ ↦ u k (Y k σ + c k σ * 0)) p
          = expectedUtility univ (fun σ ↦ u k (Y k σ)) p := by
        simp [expectedUtility]
      rw [hz] at hgain
      exact le_of_lt (show expectedUtility univ (fun σ ↦ u k (Y k σ)) p
          < expectedUtility univ
              (fun σ ↦ u k (Y k σ + c k σ * (min δi δ0 / 2))) p by
        linarith)
    · have hfeq : (fun σ ↦ u k (Y k σ + c k σ * (min δi δ0 / 2)))
          = (fun σ ↦ u k (Y k σ)) := by
        funext σ
        simp [hc0 k σ hk hk']
      rw [hfeq]
  · have hgain := hgaini (min δi δ0 / 2) (by positivity) (by
      have := min_le_left δi δ0
      linarith)
    have hz : expectedUtility univ (fun σ ↦ u i (Y i σ + c i σ * 0)) p
        = expectedUtility univ (fun σ ↦ u i (Y i σ)) p := by
      simp [expectedUtility]
    simpa [hz] using hgain
  · have hgain := hgain0 (min δi δ0 / 2) (by positivity) (by
      have := min_le_right δi δ0
      linarith)
    have hz : expectedUtility univ (fun σ ↦ u i₀ (Y i₀ σ + c i₀ σ * 0)) p
        = expectedUtility univ (fun σ ↦ u i₀ (Y i₀ σ)) p := by
      simp [expectedUtility]
    simpa [hz] using hgain

/-- **Borch's theorem, necessity**: on a finite space with strictly positive state weights, a
Pareto optimal allocation has a positive representative of its marginal-utility densities:
weights `αᵢ > 0` with `αᵢ · uᵢ'(Yᵢ ω)` the same over agents in each state. The proof moves a
small amount between two agents in one state and back in another; when no weights exist, one
such transfer strictly improves both agents, contradicting Pareto optimality. -/
theorem borch_of_isParetoOptimal {u : ι → ℝ → ℝ} (hu : IsUtilityProfile u) {p : Ω → ℝ}
    (hp : ∀ ω, 0 < p ω) {S : Ω → ℝ} {Y : ι → Ω → ℝ} (hY : IsParetoOptimal u p S Y) :
    ∃ α : ι → ℝ, (∀ i, 0 < α i) ∧ ∃ lam : Ω → ℝ, ∀ i ω, α i * deriv (u i) (Y i ω) = lam ω := by
  classical
  obtain ⟨i₀⟩ : Nonempty ι := inferInstance
  rcases isEmpty_or_nonempty Ω with hΩ | hΩ
  · exact ⟨fun _ => 1, fun _ => one_pos, fun ω => hΩ.elim ω, fun i ω => hΩ.elim ω⟩
  obtain ⟨ω₀⟩ := hΩ
  rcases Classical.em (∀ k σ, deriv (u k) (Y k σ) * deriv (u i₀) (Y i₀ ω₀)
      = deriv (u i₀) (Y i₀ σ) * deriv (u k) (Y k ω₀)) with hall | hfail
  · exact ⟨fun k => deriv (u i₀) (Y i₀ ω₀) / deriv (u k) (Y k ω₀),
      fun k => div_pos (deriv_pos hu i₀ (Y i₀ ω₀)) (deriv_pos hu k (Y k ω₀)),
      fun σ => deriv (u i₀) (Y i₀ σ), fun k σ => by
        rw [mul_comm (deriv (u i₀) (Y i₀ ω₀) / deriv (u k) (Y k ω₀)) (deriv (u k) (Y k σ)),
          ← mul_div_assoc, div_eq_iff (ne_of_gt (deriv_pos hu k (Y k ω₀)))]
        exact hall k σ⟩
  obtain ⟨k, σ, hne⟩ : ∃ k : ι, ∃ σ : Ω, ¬(deriv (u k) (Y k σ) * deriv (u i₀) (Y i₀ ω₀)
      = deriv (u i₀) (Y i₀ σ) * deriv (u k) (Y k ω₀)) := by
    rw [Classical.not_forall] at hfail
    obtain ⟨k, hk⟩ := hfail
    rw [Classical.not_forall] at hk
    exact ⟨k, hk⟩
  have hki₀ : k ≠ i₀ := by
    intro h
    subst h
    exact hne (by ring)
  have hσω : σ ≠ ω₀ := by
    intro h
    subst h
    exact hne (by ring)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨Z, hZf, hZd, hZ1, _⟩ :=
      exists_strictImprovement_of_minor hu hp hY.feasible hki₀ (Ne.symm hσω) (by linarith)
    exact absurd (hY.noImprovement Z hZf hZd k) (by linarith)
  · obtain ⟨Z, hZf, hZd, hZ1, _⟩ :=
      exists_strictImprovement_of_minor hu hp hY.feasible hki₀ hσω hgt
    exact absurd (hY.noImprovement Z hZf hZd k) (by linarith)

/-- **Borch's theorem, monotone shares**: a Pareto optimal allocation shares the endowment
monotonically — the finite-space form of "each `Yᵢ` is a nondecreasing function of `S`".
Pareto optimality produces the marginal-utility representative (`borch_of_isParetoOptimal`),
and under it each share is nondecreasing in the total endowment: the common value `lam` is
the channel, and the strict antitonicity of `uᵢ'` does the rest. -/
theorem shares_mono_of_isParetoOptimal {u : ι → ℝ → ℝ} (hu : IsUtilityProfile u) {p : Ω → ℝ}
    (hp : ∀ ω, 0 < p ω) {S : Ω → ℝ} {Y : ι → Ω → ℝ}
    (hY : IsParetoOptimal u p S Y) (i : ι) :
    ∀ ω ω' : Ω, S ω ≤ S ω' → Y i ω ≤ Y i ω' := by
  obtain ⟨α, hαpos, lam, hlam⟩ := borch_of_isParetoOptimal hu hp hY
  have hderiv_eq (k : ι) (hσ : Ω) : deriv (u k) (Y k hσ) = lam hσ / α k := by
    rw [eq_div_iff (ne_of_gt (hαpos k)), mul_comm]
    exact hlam k hσ
  have hltChain : ∀ σ σ' : Ω, lam σ' < lam σ → ∀ k : ι, Y k σ' > Y k σ := by
    intro σ σ' hcon k
    have hd : deriv (u k) (Y k σ') < deriv (u k) (Y k σ) := by
      rw [hderiv_eq k σ', hderiv_eq k σ]
      exact (div_lt_div_iff₀ (hαpos k) (hαpos k)).mpr
        (mul_lt_mul_of_pos_right hcon (hαpos k))
    rcases lt_trichotomy (Y k σ') (Y k σ) with h | h | h
    · exact absurd (deriv_strictAnti hu k h) (by linarith)
    · rw [h] at hd
      exact absurd hd (lt_irrefl _)
    · exact h
  have hlamcomp : ∀ σ σ' : Ω, S σ' < S σ → lam σ ≤ lam σ' := by
    intro σ σ' hS
    by_contra hcon
    push_neg at hcon
    have hsum : ∑ k, Y k σ' > ∑ k, Y k σ :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
        (fun (k : ι) (_ : k ∈ Finset.univ) => hltChain σ σ' hcon k)
    rw [hY.feasible σ, hY.feasible σ'] at hsum
    linarith
  intro ω ω' hS
  rcases lt_or_eq_of_le hS with hlt | heq
  · have hlamle : lam ω' ≤ lam ω := hlamcomp ω' ω (by linarith)
    have hd : deriv (u i) (Y i ω') ≤ deriv (u i) (Y i ω) := by
      rw [hderiv_eq i ω', hderiv_eq i ω]
      exact (div_le_div_iff₀ (hαpos i) (hαpos i)).mpr
        (mul_le_mul_of_nonneg_right hlamle (le_of_lt (hαpos i)))
    rcases lt_trichotomy (Y i ω) (Y i ω') with hh | hh | hh
    · exact le_of_lt hh
    · exact le_of_eq hh
    · exact absurd (deriv_strictAnti hu i hh) (by linarith)
  · have hlamEq : lam ω = lam ω' := by
      rcases lt_trichotomy (lam ω) (lam ω') with hlt | hlamq | hgt
      · exfalso
        have hsum : ∑ k, Y k ω' < ∑ k, Y k ω :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
            (fun (k : ι) (_ : k ∈ Finset.univ) => hltChain ω' ω hlt k)
        rw [hY.feasible ω', hY.feasible ω] at hsum
        rw [heq] at hsum
        linarith
      · exact hlamq
      · exfalso
        have hsum : ∑ k, Y k ω < ∑ k, Y k ω' :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
            (fun (k : ι) (_ : k ∈ Finset.univ) => hltChain ω ω' hgt k)
        rw [hY.feasible ω, hY.feasible ω'] at hsum
        rw [← heq] at hsum
        linarith
    have hd : deriv (u i) (Y i ω) = deriv (u i) (Y i ω') := by
      rw [hderiv_eq i ω, hderiv_eq i ω', hlamEq]
    rcases lt_trichotomy (Y i ω) (Y i ω') with hh | hh | hh
    · exact absurd (deriv_strictAnti hu i hh) (by linarith)
    · exact le_of_eq hh
    · exact absurd (deriv_strictAnti hu i hh) (by linarith)

/-- **Exponential agents share the entropic way**: on a finite space with strictly positive
state weights, the split `Yᵢ = (γ/γᵢ) • X` — the one that attains the least total entropic
risk — is Pareto optimal for the exponential utilities `uᵢ x = -exp (-γᵢ x)`, with the total
`X` as the endowment. The utility profile is proved inline; the weights are `(γᵢ)⁻¹`, for
which `(γᵢ)⁻¹ uᵢ'(Yᵢ ω) = exp (-γ X ω)` is the same over agents in each state. With
`entropicRiskSharing_attained` this ties the two halves of the module together: the entropic
sharing rule of exponential agents is an actual Pareto optimum. -/
theorem isParetoOptimal_entropicSplit {ι : Type*} [Fintype ι] [Nonempty ι] {Ω : Type*}
    [Fintype Ω] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (p : Ω → ℝ) (hp : ∀ ω, 0 < p ω) (γ : ι → ℝ) (hγ : ∀ i, 0 < γ i) (X : Lp ℝ ∞ P) :
    IsParetoOptimal (fun i x => -exp (-γ i * x)) p (X : Ω → ℝ)
      (fun i ω => sharedRiskAversion γ / γ i * (X : Ω → ℝ) ω) ∧
    ∑ i, entropicRisk ((sharedRiskAversion γ / γ i) • X) P (γ i)
      = entropicRisk X P (sharedRiskAversion γ) := by
  refine ⟨?_, entropicRiskSharing_attained γ hγ X⟩
  have hfeas : ∀ ω, ∑ i, sharedRiskAversion γ / γ i * (X : Ω → ℝ) ω = (X : Ω → ℝ) ω := by
    intro ω
    rw [← Finset.sum_mul]
    have hcoef : ∑ i, (sharedRiskAversion γ / γ i) = 1 := by
      rw [Finset.sum_congr rfl fun i (_ : i ∈ univ) => div_eq_mul_inv _ _,
        ← Finset.mul_sum, sharedRiskAversion_mul_sum γ hγ]
    rw [hcoef, one_mul]
  have hprof : IsUtilityProfile (fun i x => -exp (-γ i * x)) :=
    ⟨fun i => (differentiable_exp.comp (differentiable_id.const_mul (-γ i))).neg,
      fun i x y hxy => by
        have hexp : exp (-γ i * y) < exp (-γ i * x) :=
          Real.exp_lt_exp.mpr (by linarith [mul_lt_mul_of_pos_right hxy (hγ i)])
        exact neg_lt_neg hexp,
      fun i => by
        have haff : ConvexOn ℝ (Set.univ : Set ℝ) (fun x => -γ i * x) := by
          refine ⟨convex_univ, ?_⟩
          intro x _ y _ a b ha hb hab
          simp only [smul_eq_mul]
          calc -γ i * (a * x + b * y)
              = a * (-γ i * x) + b * (-γ i * y) := by ring
            _ ≤ a * (-γ i * x) + b * (-γ i * y) := le_refl _
        have hconvImage : Convex ℝ ((fun x => -γ i * x) '' (Set.univ : Set ℝ)) := by
          rw [Set.image_univ_of_surjective (fun y => ⟨-y / γ i, by
            have hne : γ i ≠ 0 := ne_of_gt (hγ i)
            field_simp⟩)]
          exact convex_univ
        have hscExp : StrictConvexOn ℝ (Set.univ : Set ℝ) (fun x => exp (-γ i * x)) :=
          strictConvexOn_exp.subset (Set.subset_univ _) hconvImage |>.comp_convexOn haff
            (Real.exp_strictMono.monotone.monotoneOn
              ((fun x => -γ i * x) '' (Set.univ : Set ℝ)))
            (fun a _ b _ h => by
              have hh : -γ i * a = -γ i * b := h
              exact mul_left_cancel₀ (by linarith [hγ i]) hh)
        exact StrictConvexOn.neg hscExp⟩
  refine isParetoOptimal_of_borch hprof hp hfeas
    ⟨fun i => (γ i)⁻¹, fun i => inv_pos.2 (hγ i),
      fun ω => exp (-sharedRiskAversion γ * (X : Ω → ℝ) ω), ?_⟩
  have hdu (i : ι) (z : ℝ) :
      deriv (fun x => -exp (-γ i * x)) z = γ i * exp (-γ i * z) := by
    have hinner : HasDerivAt (fun t : ℝ ↦ -γ i * t) (-γ i) z := by
      simpa using HasDerivAt.const_mul (-(γ i)) (hasDerivAt_id z)
    have hcomp : HasDerivAt (fun x => exp (-γ i * x)) (exp (-γ i * z) * (-γ i)) z :=
      (hasDerivAt_exp (-γ i * z)).comp z hinner
    rw [show deriv (fun x => -exp (-γ i * x)) z
        = -(exp (-γ i * z) * (-γ i)) from hcomp.neg.deriv]
    ring
  intro i ω
  have harg : (-γ i) * (sharedRiskAversion γ / γ i * (X : Ω → ℝ) ω)
      = -sharedRiskAversion γ * (X : Ω → ℝ) ω := by
    have hne : γ i ≠ 0 := ne_of_gt (hγ i)
    field_simp
  rw [hdu i (sharedRiskAversion γ / γ i * (X : Ω → ℝ) ω), harg,
    ← mul_assoc, inv_mul_cancel₀ (ne_of_gt (hγ i)), one_mul]

end Borch

end MathFinLib.RiskSharing

