/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# Expected-shortfall capital with a short-sale constraint

Use the same equally likely states and discounted asset moves `(2, 1, -1)` as
`HedgedShortfallCapital`, but now the loss is minus the asset move. At level `1/2`, shorting one
unit eliminates the loss and the unconstrained capital is zero. When short sales are prohibited,
the capital is `1/3` and holding nothing attains it.

The capped stress probabilities `(0, 1/2, 1/2)` and `(0, 1/3, 2/3)` certify the respective lower
bounds via the adjusted least-penalty representation. The latter stress has asset mean `-1/3`:
it satisfies the polar inequality for long positions but would not price all holdings at zero.

## Main results

* `unrestricted_capital`: with unrestricted asset holdings the capital is zero.
* `no_short_capital`: with only nonnegative asset holdings the capital is `1/3`.
* `capped_holding_penalty`: capping the asset position at one half adds `5/6` to a stress penalty.

## References

* [H. Föllmer and A. Schied, *Convex measures of risk and trading constraints*][FollmerSchied2002]

## Tags

expected shortfall, short-sale constraint, capital, hedging, MSC 91G70, JEL G32
-/

@[expose] public section

namespace MathFinLib.Examples.ConstrainedShortfallCapital

open MeasureTheory Set
open scoped ENNReal

/-- The law induced by weights on the three states. -/
noncomputable def law (q : Fin 3 → ℝ) : Measure (Fin 3) := Measure.ofWeights Finset.univ q

/-- The three states are equally likely. -/
noncomputable def P : Measure (Fin 3) := law (fun _ ↦ 1 / 3)

instance : IsProbabilityMeasure P := by
  unfold P law
  exact Measure.isProbabilityMeasure_ofWeights (s := Finset.univ) (p := fun _ : Fin 3 ↦ 1 / 3)
    (fun _ _ ↦ by norm_num) (by norm_num [Fin.sum_univ_three])

/-- The change in the discounted asset price in each state. -/
def move : Fin 3 → ℝ := ![2, 1, -1]

/-- A loss exactly offset by a short position of one unit. -/
noncomputable def liability : Lp ℝ ∞ P := finiteStateLossLp P (-move)

/-- The underlying risk is expected shortfall at level one half. -/
noncomputable def risk (X : Lp ℝ ∞ P) : ℝ := expectedShortfall X P (1 / 2)

/-- The discounted gain from a holding of `a` units of the asset. -/
noncomputable def holding : ℝ →ₗ[ℝ] Lp ℝ ∞ P :=
  LinearMap.id.smulRight (finiteStateLossLp P move)

/-- With no shorting, only nonnegative numbers of units may be held. -/
noncomputable def noShort : Set (Lp ℝ ∞ P) := holding '' Ici 0

/-- With unrestricted trading, the gain vectors form the span of the asset move. -/
def gains : Submodule ℝ (Fin 3 → ℝ) := Submodule.span ℝ {move}

private theorem level : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num

private theorem coherent : IsCoherentRiskMeasure P
    (fun X : Fin 3 → ℝ ↦ expectedShortfall X P (1 / 2)) :=
  expectedShortfall_isCoherentRiskMeasure level

private theorem physical_mass (i : Fin 3) : P.real {i} = 1 / 3 := by
  rw [measureReal_def, P, law, Measure.ofWeights_singleton]
  exact ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 3)

private theorem half_cap (i : Fin 3) : (1 - (1 / 2 : ℝ))⁻¹ * P.real {i} = 2 / 3 := by
  rw [physical_mass]
  norm_num

private theorem law_ac (q : Fin 3 → ℝ) : law q ≪ P := by
  unfold P law
  exact Measure.ofWeights_absolutelyContinuous_of_pos (p := fun _ : Fin 3 ↦ 1 / 3) (q := q)
    (fun _ ↦ by norm_num)

private theorem vec_integral {q : Fin 3 → ℝ} (hq : ∀ i, 0 ≤ q i) (X : Fin 3 → ℝ) :
    (∫ i, X i ∂law q) = ∑ i, q i * X i :=
  Measure.integral_ofWeights _ (fun i _ ↦ hq i) X

private theorem lp_integral {q : Fin 3 → ℝ} (hq : ∀ i, 0 ≤ q i) (X : Fin 3 → ℝ) :
    (∫ i, (finiteStateLossLp P X) i ∂law q) = ∑ i, q i * X i :=
  (integral_congr_ae ((law_ac q).ae_eq (finiteStateLossLp_ae X))).trans (vec_integral hq X)

private theorem holding_integral {q : Fin 3 → ℝ} (hq : ∀ i, 0 ≤ q i) (a : ℝ) :
    (∫ i, holding a i ∂law q) = a * (2 * q 0 + q 1 - q 2) := by
  change (∫ i, (a • finiteStateLossLp P move : Lp ℝ ∞ P) i ∂law q) = _
  rw [← (finiteStateLossLp P).map_smul, lp_integral hq, Fin.sum_univ_three]
  simp [move, Pi.smul_apply, smul_eq_mul]
  ring

private theorem liability_integral {q : Fin 3 → ℝ} (hq : ∀ i, 0 ≤ q i) :
    (∫ i, liability i ∂law q) = -(2 * q 0 + q 1 - q 2) := by
  rw [liability, lp_integral hq, Fin.sum_univ_three]
  simp [move]
  ring

private theorem risk_zero : risk 0 = 0 :=
  (coherent.toIsConvexRiskMeasure.congr_ae .of_finite .of_finite
    (Lp.coeFn_zero ℝ ∞ P)).trans coherent.rho_zero

private theorem stress_penalty {q : Fin 3 → ℝ} (hq : ∀ i, 0 ≤ q i)
    (h1 : ∑ i, q i = 1) (hcap : ∀ i, q i ≤ 2 / 3) : leastPenalty risk (law q) = 0 := by
  have hstress : q ∈ representingSet (fun X : Fin 3 → ℝ ↦ expectedShortfall X P (1 / 2)) := by
    rw [representingSet_expectedShortfall P level]
    exact ⟨hq, h1, fun i ↦ (hcap i).trans_eq (half_cap i).symm⟩
  refine le_antisymm ?_ ?_
  · rw [leastPenalty]
    refine iSup_le fun X ↦ ?_
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff, sub_nonpos, vec_integral hq]
    exact (expectedShortfall_isLUB_representingSet P level X).1 ⟨q, hstress, rfl⟩
  · have hzero : (∫ i, (0 : Lp ℝ ∞ P) i ∂law q) = 0 := by
      simpa only [Pi.zero_apply, integral_zero] using
        integral_congr_ae ((law_ac q).ae_eq (Lp.coeFn_zero ℝ ∞ P))
    simpa only [hzero, risk_zero, sub_zero, EReal.coe_zero] using
      integral_sub_le_leastPenalty risk (law q) 0

private theorem stress_lower_bound {q : Fin 3 → ℝ} (hq : ∀ i, 0 ≤ q i)
    (h1 : ∑ i, q i = 1) (hcap : ∀ i, q i ≤ 2 / 3) {C : Set (Lp ℝ ∞ P)}
    (hC : Convex ℝ C) (h0 : (0 : Lp ℝ ∞ P) ∈ C)
    (hs : ∀ g ∈ C, (∫ i, g i ∂law q) ≤ 0) :
    IsProperHedge risk C ∧ (∫ i, liability i ∂law q) ≤ constrainedHedgedRisk risk C liability := by
  letI : IsProbabilityMeasure (law q) := Measure.isProbabilityMeasure_ofWeights (fun i _ ↦ hq i) h1
  have hpen := stress_penalty hq h1 hcap
  have hsup := (gainSupport_eq_zero_iff (law_ac q) h0).2 hs
  have hp := isProperHedge_of_finite_penalty (law_ac q) h0 (ρ := risk)
    (by rw [hpen]; simp) (by rw [hsup]; simp)
  have hρ : IsConvexOnBoundedLosses risk := coherent.toIsConvexRiskMeasure.on_bounded_losses
  refine ⟨hp, ((constrainedHedgedRisk_representation hρ hC h0 hp).isLUB_toReal liability).1 ?_⟩
  exact ⟨law q, ⟨inferInstance, law_ac q, by simp [hpen, hsup]⟩, by simp [hpen, hsup]⟩

/-- The stress vector `(2/3, 1/3, 0)` has zero original penalty. Capping holdings at one half
adds a finite penalty of `5/6`, instead of simply admitting or rejecting the stress. -/
theorem capped_holding_penalty :
    leastPenalty (constrainedHedgedRisk risk (holding '' Icc 0 (1 / 2 : ℝ)))
      (law ![2 / 3, 1 / 3, 0]) = ((5 / 6 : ℝ) : EReal) := by
  let q : Fin 3 → ℝ := ![2 / 3, 1 / 3, 0]
  let C := holding '' Icc 0 (1 / 2 : ℝ)
  have hq : ∀ i, 0 ≤ q i := by intro i; fin_cases i <;> norm_num [q]
  have h1 : ∑ i, q i = 1 := by norm_num [q, Fin.sum_univ_three]
  have hcap : ∀ i, q i ≤ 2 / 3 := by intro i; fin_cases i <;> norm_num [q]
  letI : IsProbabilityMeasure (law q) :=
    Measure.isProbabilityMeasure_ofWeights (fun i _ ↦ hq i) h1
  have hzero : (0 : Lp ℝ ∞ P) ∈ C := ⟨0, ⟨le_rfl, by norm_num⟩, map_zero holding⟩
  have hhalf : holding (1 / 2) ∈ C := ⟨1 / 2, ⟨by norm_num, le_rfl⟩, rfl⟩
  have hm : 2 * q 0 + q 1 - q 2 = 5 / 3 := by norm_num [q]
  have heval : (∫ i, holding (1 / 2) i ∂law q) = 5 / 6 := by
    rw [holding_integral hq, hm]
    norm_num
  have hsup : gainSupport C (law q) = ((5 / 6 : ℝ) : EReal) := by
    unfold gainSupport
    refine le_antisymm (iSup_le fun g ↦ EReal.coe_le_coe_iff.2 ?_) ?_
    · obtain ⟨a, ha, hga⟩ := g.prop
      change (∫ i, (g : Lp ℝ ∞ P) i ∂law q) ≤ 5 / 6
      rw [← hga, holding_integral hq, hm]
      linarith [ha.2]
    · rw [← heval]
      exact le_iSup (fun g : C ↦ ((∫ i, (g : Lp ℝ ∞ P) i ∂law q : ℝ) : EReal))
        ⟨holding (1 / 2), hhalf⟩
  have hpen := stress_penalty hq h1 hcap
  have hp : IsProperHedge risk C := isProperHedge_of_finite_penalty (law_ac q) hzero
    (by rw [hpen]; simp) (by rw [hsup]; simp)
  change leastPenalty (constrainedHedgedRisk risk C) (law q) = ((5 / 6 : ℝ) : EReal)
  rw [leastPenalty_constrainedHedgedRisk (law_ac q) hzero hp, hpen, hsup, zero_add]

private theorem unrestricted_adjusted :
    constrainedHedgedRisk risk (gains.map (finiteStateLossLp P) : Set (Lp ℝ ∞ P)) liability =
      0 := by
  let q : Fin 3 → ℝ := ![0, 1 / 2, 1 / 2]
  have hq : ∀ i, 0 ≤ q i := by intro i; fin_cases i <;> norm_num [q]
  have hg : liability ∈ gains.map (finiteStateLossLp P) :=
    Submodule.mem_map_of_mem (gains.neg_mem (Submodule.mem_span_singleton_self move))
  have hs (g : Lp ℝ ∞ P) (h : g ∈ gains.map (finiteStateLossLp P)) :
      (∫ i, g i ∂law q) ≤ 0 := by
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp h
    have hw' : w ∈ Submodule.span ℝ {move} := hw
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw'
    rw [map_smul]
    change (∫ i, holding a i ∂law q) ≤ 0
    rw [holding_integral hq]
    norm_num [q]
  obtain ⟨hp, hlow⟩ := stress_lower_bound (C := (gains.map (finiteStateLossLp P) : Set (Lp ℝ ∞ P)))
    hq (by norm_num [q, Fin.sum_univ_three]) (by intro i; fin_cases i <;> norm_num [q])
    (gains.map (finiteStateLossLp P)).convex (gains.map (finiteStateLossLp P)).zero_mem hs
  refine le_antisymm ?_ ?_
  · simpa only [sub_self, risk_zero] using constrainedHedgedRisk_le hp (X := liability) hg
  · rw [liability_integral hq] at hlow
    norm_num [q] at hlow
    exact hlow

/-- Unrestricted holdings leave zero capital: a short position of one unit attains this value. -/
theorem unrestricted_capital :
    hedgedRisk (fun X ↦ expectedShortfall X P (1 / 2)) gains (-move) = 0 := by
  have hr : risk ∘ finiteStateLossLp P = fun X ↦ expectedShortfall X P (1 / 2) :=
    funext fun X ↦
      coherent.toIsConvexRiskMeasure.congr_ae .of_finite .of_finite (finiteStateLossLp_ae X)
  simpa only [liability, constrainedHedgedRisk_map_eq_hedgedRisk, hr] using unrestricted_adjusted

private theorem risk_liability_le : risk liability ≤ 1 / 3 := by
  have heq : risk liability = expectedShortfall (-move) P (1 / 2) :=
    coherent.toIsConvexRiskMeasure.congr_ae .of_finite .of_finite (finiteStateLossLp_ae (-move))
  rw [heq]
  refine (expectedShortfall_isLUB_representingSet P level (-move)).2 ?_
  rw [representingSet_expectedShortfall P level]
  rintro _ ⟨q, ⟨hq, h1, hcap⟩, rfl⟩
  have h2 := (hcap 2).trans_eq (half_cap 2)
  rw [Fin.sum_univ_three] at h1
  change ∑ i, q i * (-move) i ≤ 1 / 3
  simp [Fin.sum_univ_three, move]
  linarith [hq 0]

/-- Under the short-sale constraint the best capital is `1/3`, attained by holding nothing. -/
theorem no_short_capital : constrainedHedgedRisk risk noShort liability = 1 / 3 := by
  let q : Fin 3 → ℝ := ![0, 1 / 3, 2 / 3]
  have hq : ∀ i, 0 ≤ q i := by intro i; fin_cases i <;> norm_num [q]
  have h0 : (0 : Lp ℝ ∞ P) ∈ noShort := ⟨0, le_rfl, map_zero holding⟩
  have hs (g : Lp ℝ ∞ P) (hg : g ∈ noShort) : (∫ i, g i ∂law q) ≤ 0 := by
    obtain ⟨a, ha, rfl⟩ := hg
    rw [holding_integral hq]
    exact mul_nonpos_of_nonneg_of_nonpos ha (by norm_num [q])
  obtain ⟨hp, hlow⟩ := stress_lower_bound hq (by norm_num [q, Fin.sum_univ_three])
    (by intro i; fin_cases i <;> norm_num [q]) ((convex_Ici (0 : ℝ)).linear_image holding) h0 hs
  have hu : constrainedHedgedRisk risk noShort liability ≤ risk liability := by
    simpa only [sub_zero, noShort] using constrainedHedgedRisk_le hp (X := liability) h0
  refine le_antisymm (hu.trans risk_liability_le) ?_
  rw [liability_integral hq] at hlow
  norm_num [q] at hlow
  exact hlow

end MathFinLib.Examples.ConstrainedShortfallCapital
