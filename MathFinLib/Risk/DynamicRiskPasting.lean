/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Martingales.ContinuousSnell
public import MathFinLib.Pricing.DynamicValue
import MathFinLib.Probability.Analysis.AtomLaws
import MathFinLib.Probability.Analysis.BoundedConvergenceCone
import MathFinLib.Probability.Analysis.KrepsYan
import MathFinLib.Probability.Analysis.SubalgebraWeight
import MathFinLib.Probability.Martingales.CondExpConvergence
import MathFinLib.Probability.Martingales.DensityConditionalExpectation
import Mathlib.Analysis.Convex.Topology

/-!
# Rectangular scenario densities and dynamic upper risk

A family of probability densities on a common space defines a conditional upper expectation
using its equivalent scenarios. Eventwise pasting keeps the first law before the chosen date,
uses a second continuation on the chosen event, and keeps the first continuation elsewhere.

## Main definitions

* `ScenarioDensities`: probability densities in `L¹(P)` with a strictly positive member.
* `ScenarioDensities.IsMStable`: closure under eventwise pasting with an equivalent continuation.
* `ScenarioDensities.conditionalRisk`: the essential supremum of equivalent-scenario conditional
  expectations of a bounded loss.

## Main results

* `ScenarioDensities.conditionalRisk_tower`: pasting implies the tower property at every pair of
  ordered dates, on an arbitrary probability space.
* `ScenarioDensities.mStable_iff_initialConsistency`: for a convex, norm-closed family and trivial
  initial information, initial-date consistency implies stability and conversely.
* `ScenarioDensities.mStable_iff_tower`: under the same hypotheses, stability is equivalent to
  the tower property.
* `Market.isEssSup_scenario_priceAt`: conditional upper risk applied to a discounted cashflow
  is the upper envelope of the contract's deflated conditional prices over equivalent scenarios.

## References

* [F. Delbaen, *The Structure of m-Stable Sets*][Delbaen2006].

## Tags

coherent risk, time consistency, rectangularity, m-stability, conditional expectation, MSC 91G70
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology MeasureTheory.Filtration

namespace MathFinLib

variable {Ω : Type*} {m n : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- The law obtained from an `L¹(P)` density. For a probability density this is a probability
law; the formula does not depend on the chosen representative. -/
noncomputable def densityLaw (z : Lp ℝ 1 P) : Measure Ω :=
  P.withDensity fun ω ↦ ENNReal.ofReal (z ω)

/-- A scenario family in the normed space of densities, with at least one equivalent law. -/
structure ScenarioDensities (P : Measure Ω) where
  /-- The admissible probability densities relative to `P`. -/
  carrier : Set (Lp ℝ 1 P)
  nonneg : ∀ z ∈ carrier, 0 ≤ z
  integral_eq_one : ∀ z ∈ carrier, (∫ ω, z ω ∂P) = 1
  exists_positive : ∃ z ∈ carrier, ∀ᵐ ω ∂P, 0 < z ω

namespace ScenarioDensities

variable [IsProbabilityMeasure P] {D : ScenarioDensities P}

open Classical in
variable (m) in
/-- The density of the first law off `A`, and the first marginal times the second conditional
likelihood on `A`. In particular there is no division by the first marginal, which may vanish. -/
noncomputable def splice (A : Set Ω) (z w : Lp ℝ 1 P) : Ω → ℝ :=
  A.piecewise (fun ω ↦ ((P[z | m]) ω / (P[w | m]) ω) * w ω) z

/-- Closure under deterministic-date pasting: `z` is arbitrary, and `w` represents a law
that is equivalent to `P`. Membership of the pasted density is up to `P`-almost sure equality. -/
def IsMStable (D : ScenarioDensities P) (𝓕 : Filtration ℕ mΩ) (T : ℕ) : Prop :=
  ∀ t ≤ T, ∀ z ∈ D.carrier, ∀ w ∈ D.carrier, (∀ᵐ ω ∂P, 0 < w ω) →
    ∀ A, MeasurableSet[𝓕 t] A → ∃ u ∈ D.carrier, (u : Ω → ℝ) =ᵐ[P] splice (𝓕 t) A z w

omit [IsProbabilityMeasure P] in
/-- A nonnegative density of mass one induces a probability law. -/
theorem isProbabilityMeasure_densityLaw {z : Lp ℝ 1 P} (hz : 0 ≤ z) (h1 : (∫ ω, z ω ∂P) = 1) :
    IsProbabilityMeasure (densityLaw z) :=
  KrepsYan.isProbabilityMeasure_withDensity hz h1

omit [IsProbabilityMeasure P] in
private theorem law_ac (z : Lp ℝ 1 P) : densityLaw z ≪ P := withDensity_absolutelyContinuous _ _

omit [IsProbabilityMeasure P] in
private theorem ac_law {z : Lp ℝ 1 P} (hz : ∀ᵐ ω ∂P, 0 < z ω) : P ≪ densityLaw z :=
  absolutelyContinuous_withDensity_ofReal P (Lp.stronglyMeasurable z).measurable.aemeasurable hz

omit [IsProbabilityMeasure P] in
/-- A scenario law is equivalent to the reference law exactly when its density is strictly
positive almost surely. -/
theorem isEquivProbMeasure_densityLaw_iff (D : ScenarioDensities P) {z : Lp ℝ 1 P}
    (hz : z ∈ D.carrier) : IsEquivProbMeasure P (densityLaw z) ↔ ∀ᵐ ω ∂P, 0 < z ω := by
  refine ⟨fun h ↦ ?_, fun h ↦
    ⟨isProbabilityMeasure_densityLaw (D.nonneg z hz) (D.integral_eq_one z hz), law_ac z, ac_law h⟩⟩
  let B : Set Ω := {ω | z ω ≤ 0}
  have hB : MeasurableSet B :=
    measurableSet_le (Lp.stronglyMeasurable z).measurable measurable_const
  have hnull : densityLaw z B = 0 := by
    rw [densityLaw, withDensity_apply _ hB,
      lintegral_eq_zero_iff (Lp.stronglyMeasurable z).measurable.ennreal_ofReal]
    exact (ae_restrict_mem hB).mono fun _ h' ↦ ENNReal.ofReal_eq_zero.mpr h'
  rw [ae_iff]
  simpa only [not_lt] using h.ac' hnull

omit [IsProbabilityMeasure P] in
/-- Integrating over a measurable event under a scenario is integration against its density. -/
theorem setIntegral_densityLaw {z : Lp ℝ 1 P} (hz : 0 ≤ z) (f : Ω → ℝ)
    {B : Set Ω} (hB : MeasurableSet B) :
    ∫ ω in B, f ω ∂densityLaw z = ∫ ω in B, z ω * f ω ∂P := by
  rw [densityLaw, setIntegral_withDensity_eq_setIntegral_toReal_smul
    (Lp.stronglyMeasurable z).measurable.ennreal_ofReal
    (ae_of_all (P.restrict B) fun _ ↦ ENNReal.ofReal_lt_top) f hB]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae ((Lp.coeFn_nonneg z).mpr hz)] with ω hω
  simp only [ENNReal.toReal_ofReal hω, smul_eq_mul]

private theorem bayes (hm : m ≤ mΩ) {z : Lp ℝ 1 P} (hz : 0 ≤ z)
    [IsProbabilityMeasure (densityLaw z)] {f : Ω → ℝ} (hf : Integrable f (densityLaw z)) :
    P[(fun ω ↦ z ω * f ω) | m] =ᵐ[P] fun ω ↦ (P[z | m]) ω * ((densityLaw z)[f | m]) ω := by
  let g : Ω → ℝ := fun ω ↦ max 0 (z ω)
  have hg : Measurable[mΩ] g := measurable_const.max (Lp.stronglyMeasurable z).measurable
  have he : g =ᵐ[P] (z : Ω → ℝ) :=
    ((Lp.coeFn_nonneg z).mpr hz).mono fun _ h ↦ max_eq_right h
  have hgi := (L1.integrable_coeFn z).congr he.symm
  have hl : densityLaw z = P.withDensity (fun ω ↦ ENNReal.ofReal (g ω)) :=
    withDensity_congr_ae (he.symm.mono fun _ h ↦ congrArg ENNReal.ofReal h)
  have h := condExp_mul_density_ae_eq (m₀ := mΩ) hm hg (fun _ ↦ le_max_left _ _) hgi hl hf
  exact (condExp_congr_ae (he.symm.mul (EventuallyEq.refl _ _))).trans
    (h.trans ((condExp_congr_ae he).mul (EventuallyEq.refl _ _)))

/-- A strictly positive continuation density remains integrable when reweighted by the ratio
of the two conditional density means. -/
theorem integrable_density_reweight (hm : m ≤ mΩ) {z w : Lp ℝ 1 P}
    (hz : 0 ≤ z) (hw : ∀ᵐ ω ∂P, 0 < w ω) :
    Integrable (fun ω ↦ ((P[z | m]) ω / (P[w | m]) ω) * w ω) P := by
  let q := P[z | m]
  let r := P[w | m]
  let k : Ω → ℝ := fun ω ↦ q ω / r ω
  have hq : Measurable[m] q := stronglyMeasurable_condExp.measurable
  have hr : Measurable[m] r := stronglyMeasurable_condExp.measurable
  have hk := hq.div hr
  have hwi := L1.integrable_coeFn w
  have hrp := condExp_pos_of_ae_pos (m₀ := mΩ) hm hwi hw
  have hqn := condExp_nonneg (m := m) ((Lp.coeFn_nonneg z).mpr hz)
  have hkn : ∀ᵐ ω ∂P, 0 ≤ k ω := (hqn.and hrp).mono fun _ ⟨a, b⟩ ↦ div_nonneg a b.le
  have hkr : ∀ᵐ ω ∂P, k ω * r ω = q ω := hrp.mono fun _ h ↦ div_mul_cancel₀ _ h.ne'
  have hset (B : Set Ω) (hB : MeasurableSet[m] B) :
      ∫⁻ ω in B, ENNReal.ofReal (w ω) ∂P = ∫⁻ ω in B, ENNReal.ofReal (r ω) ∂P := by
    rw [← ofReal_integral_eq_lintegral_ofReal hwi.integrableOn
        (ae_restrict_of_ae (hw.mono fun _ h ↦ h.le)),
      ← ofReal_integral_eq_lintegral_ofReal integrable_condExp.integrableOn
        (ae_restrict_of_ae (hrp.mono fun _ h ↦ h.le)), setIntegral_condExp hm hwi hB]
  have hwmeas := (Lp.stronglyMeasurable w).measurable
  have eq : ∫⁻ ω, ENNReal.ofReal (k ω) * ENNReal.ofReal (w ω) ∂P =
      ∫⁻ ω, ENNReal.ofReal (k ω) * ENNReal.ofReal (r ω) ∂P :=
    le_antisymm
      (lintegral_mul_le_of_forall_setLIntegral_le hm hwmeas.ennreal_ofReal.aemeasurable
        (hr.mono hm le_rfl).ennreal_ofReal.aemeasurable hk.ennreal_ofReal
        (fun B hB ↦ (hset B hB).le))
      (lintegral_mul_le_of_forall_setLIntegral_le hm
        (hr.mono hm le_rfl).ennreal_ofReal.aemeasurable hwmeas.ennreal_ofReal.aemeasurable
        hk.ennreal_ofReal (fun B hB ↦ (hset B hB).ge))
  refine ⟨((hk.mono hm le_rfl).mul hwmeas).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal ((hkn.and hw).mono fun _ ⟨a, b⟩ ↦ mul_nonneg a b.le)).2 ?_⟩
  calc
    ∫⁻ ω, ENNReal.ofReal (k ω * w ω) ∂P =
        ∫⁻ ω, ENNReal.ofReal (k ω) * ENNReal.ofReal (w ω) ∂P :=
      lintegral_congr_ae (hkn.mono fun _ h ↦ ENNReal.ofReal_mul h)
    _ = ∫⁻ ω, ENNReal.ofReal (k ω) * ENNReal.ofReal (r ω) ∂P := eq
    _ = ∫⁻ ω, ENNReal.ofReal (q ω) ∂P := by
      refine lintegral_congr_ae ((hkn.and hkr).mono fun ω ⟨h₁, h₂⟩ ↦ ?_)
      change ENNReal.ofReal (k ω) * ENNReal.ofReal (r ω) = ENNReal.ofReal (q ω)
      rw [← ENNReal.ofReal_mul h₁, h₂]
    _ < ∞ := (hasFiniteIntegral_iff_ofReal hqn).1 integrable_condExp.hasFiniteIntegral

private theorem splice_integrable (hm : m ≤ mΩ) {A : Set Ω} (hA : MeasurableSet[m] A)
    {z w : Lp ℝ 1 P} (hz : 0 ≤ z) (hw : ∀ᵐ ω ∂P, 0 < w ω) :
    Integrable (splice m A z w) P := by
  classical
  refine (((integrable_density_reweight hm hz hw).indicator (hm _ hA)).add
    ((L1.integrable_coeFn z).indicator (hm _ hA.compl))).congr (.of_forall fun ω ↦ ?_)
  by_cases h : ω ∈ A <;> simp [splice, h]

omit [IsProbabilityMeasure P] in
private theorem splice_nonneg {A : Set Ω} {z w : Lp ℝ 1 P} (hz : 0 ≤ z)
    (hw : 0 ≤ w) : ∀ᵐ ω ∂P, 0 ≤ splice m A z w ω := by
  classical
  filter_upwards [(Lp.coeFn_nonneg z).mpr hz, (Lp.coeFn_nonneg w).mpr hw,
    condExp_nonneg (m := m) ((Lp.coeFn_nonneg z).mpr hz),
    condExp_nonneg (m := m) ((Lp.coeFn_nonneg w).mpr hw)] with ω hz' hw' hq hr
  by_cases h : ω ∈ A
  · simpa [splice, h] using mul_nonneg (div_nonneg hq hr) hw'
  · simpa [splice, h] using hz'

private theorem splice_pos (hm : m ≤ mΩ) {A : Set Ω} {z w : Lp ℝ 1 P}
    (hz : ∀ᵐ ω ∂P, 0 < z ω) (hw : ∀ᵐ ω ∂P, 0 < w ω) :
    ∀ᵐ ω ∂P, 0 < splice m A z w ω := by
  classical
  filter_upwards [hz, hw, condExp_pos_of_ae_pos (m₀ := mΩ) hm (L1.integrable_coeFn z) hz,
    condExp_pos_of_ae_pos (m₀ := mΩ) hm (L1.integrable_coeFn w) hw] with ω hz' hw' hq hr
  by_cases h : ω ∈ A
  · simpa [splice, h] using mul_pos (div_pos hq hr) hw'
  · simpa [splice, h] using hz'

open Classical in
private theorem condExp_splice_mul (hm : m ≤ mΩ) {A : Set Ω} (hA : MeasurableSet[m] A)
    {z w : Lp ℝ 1 P} (hz : 0 ≤ z) (hw : ∀ᵐ ω ∂P, 0 < w ω)
    [IsProbabilityMeasure (densityLaw z)] [IsProbabilityMeasure (densityLaw w)]
    {f : Ω → ℝ} (hf : MemLp f ∞ P) :
    P[(fun ω ↦ splice m A z w ω * f ω) | m] =ᵐ[P]
      fun ω ↦ (P[z | m]) ω * (A.piecewise ((densityLaw w)[f | m]) ((densityLaw z)[f | m])) ω := by
  classical
  let k : Ω → ℝ := fun ω ↦ (P[z | m]) ω / (P[w | m]) ω
  let a := A.indicator k
  let b := Aᶜ.indicator (fun _ : Ω ↦ (1 : ℝ))
  have ha : Measurable[m] a :=
    (stronglyMeasurable_condExp.measurable.div stronglyMeasurable_condExp.measurable).indicator hA
  have hb : Measurable[m] b := measurable_const.indicator hA.compl
  have hwf := (L1.integrable_coeFn w).mul_bdd hf.aestronglyMeasurable (ae_le_lpNorm_exponent_top hf)
  have hzf := (L1.integrable_coeFn z).mul_bdd hf.aestronglyMeasurable (ae_le_lpNorm_exponent_top hf)
  have hawf : Integrable (fun ω ↦ a ω * (w ω * f ω)) P := by
    have hi := ((integrable_density_reweight hm hz hw).mul_bdd hf.aestronglyMeasurable
      (ae_le_lpNorm_exponent_top hf)).indicator (hm _ hA)
    refine hi.congr (.of_forall fun ω ↦ ?_)
    by_cases h : ω ∈ A <;> simp [a, k, h, mul_assoc]
  have hbzf : Integrable (fun ω ↦ b ω * (z ω * f ω)) P := by
    refine (hzf.indicator (hm _ hA.compl)).congr (.of_forall fun ω ↦ ?_)
    by_cases h : ω ∈ A <;> simp [b, h]
  have he : (fun ω ↦ splice m A z w ω * f ω) =
      (fun ω ↦ a ω * (w ω * f ω)) + (fun ω ↦ b ω * (z ω * f ω)) := by
    funext ω
    by_cases h : ω ∈ A <;> simp [splice, a, b, k, h, mul_assoc]
  rw [he]
  refine (condExp_add hawf hbzf m).trans ?_
  have h₁ := condExp_mul_of_stronglyMeasurable_left ha.stronglyMeasurable hawf hwf
  have h₂ := condExp_mul_of_stronglyMeasurable_left hb.stronglyMeasurable hbzf hzf
  have h₃ := bayes hm ((Lp.coeFn_nonneg w).mp (hw.mono fun _ h ↦ h.le))
    (hf.integrable_of_ac_top (law_ac w))
  have h₄ := bayes hm hz (hf.integrable_of_ac_top (law_ac z))
  filter_upwards [h₁, h₂, h₃, h₄, condExp_pos_of_ae_pos (m₀ := mΩ) hm (L1.integrable_coeFn w) hw]
    with ω e₁ e₂ e₃ e₄ hp
  change P[a * (fun ω ↦ w ω * f ω) | m] ω +
    P[b * (fun ω ↦ z ω * f ω) | m] ω = _
  simp only [Pi.mul_apply] at e₁ e₂
  rw [e₁, e₂, e₃, e₄]
  by_cases h : ω ∈ A
  · have hc : ω ∉ Aᶜ := fun ha ↦ ha h
    simp only [a, b, k, indicator_of_mem h, indicator_of_notMem hc,
      zero_mul, add_zero, piecewise_eq_of_mem _ _ _ h]
    rw [← mul_assoc, div_mul_cancel₀ _ hp.ne']
  · simp [a, b, h]

/-- A pasted density exists in `L¹`, is nonnegative, and has mass one, even when the first scenario
is not equivalent to the reference probability. -/
theorem exists_splice (hm : m ≤ mΩ) {A : Set Ω} (hA : MeasurableSet[m] A)
    {z w : Lp ℝ 1 P} (hz : 0 ≤ z) (hz1 : (∫ ω, z ω ∂P) = 1)
    (hw : ∀ᵐ ω ∂P, 0 < w ω) (hw1 : (∫ ω, w ω ∂P) = 1) :
    ∃ u : Lp ℝ 1 P, (u : Ω → ℝ) =ᵐ[P] splice m A z w ∧
      0 ≤ u ∧ (∫ ω, u ω ∂P) = 1 := by
  have hw₀ := (Lp.coeFn_nonneg w).mp (hw.mono fun _ h ↦ h.le)
  have := isProbabilityMeasure_densityLaw hz hz1
  have := isProbabilityMeasure_densityLaw hw₀ hw1
  have hi := splice_integrable hm hA hz hw
  let u := hi.toL1 (splice m A z w)
  have hu : (u : Ω → ℝ) =ᵐ[P] splice m A z w := hi.coeFn_toL1
  have hu₀ : 0 ≤ u := (Lp.coeFn_nonneg u).mp <| by
    filter_upwards [hu, splice_nonneg (m := m) (A := A) hz hw₀] with ω h₁ h₂
    rwa [h₁]
  refine ⟨u, hu, hu₀, ?_⟩
  have hf : MemLp (fun _ : Ω ↦ (1 : ℝ)) ∞ P := memLp_const 1
  have he := condExp_splice_mul hm hA hz hw hf
  rw [condExp_const hm, condExp_const hm] at he
  have he' : P[splice m A z w | m] =ᵐ[P] P[z | m] := by
    classical
    filter_upwards [he] with ω h
    by_cases hω : ω ∈ A <;> simpa [hω] using h
  rw [integral_congr_ae hu, ← integral_condExp hm, integral_congr_ae he', integral_condExp hm, hz1]

open Classical in
private theorem setIntegral_splice (hm : m ≤ mΩ) {A : Set Ω} (hA : MeasurableSet[m] A)
    {z w u : Lp ℝ 1 P} (hz : 0 ≤ z) (hw : ∀ᵐ ω ∂P, 0 < w ω) (hu : 0 ≤ u)
    [IsProbabilityMeasure (densityLaw z)] [IsProbabilityMeasure (densityLaw w)]
    (he : (u : Ω → ℝ) =ᵐ[P] splice m A z w) {f : Ω → ℝ} (hf : MemLp f ∞ P)
    {B : Set Ω} (hB : MeasurableSet[m] B) :
    ∫ ω in B, f ω ∂densityLaw u =
      ∫ ω in B, A.piecewise ((densityLaw w)[f | m]) ((densityLaw z)[f | m]) ω ∂densityLaw z := by
  let g := A.piecewise ((densityLaw w)[f | m]) ((densityLaw z)[f | m])
  have hgm : StronglyMeasurable[m] g := StronglyMeasurable.piecewise hA stronglyMeasurable_condExp
    stronglyMeasurable_condExp
  have hg : ∀ᵐ ω ∂densityLaw z, ‖g ω‖ ≤ lpNorm f ∞ P := by
    have hw' := ((law_ac z).trans (ac_law hw)).ae_le
      (ae_bdd_norm_condExp_of_ae_bdd_norm (m := m)
        ((law_ac w).ae_le (ae_le_lpNorm_exponent_top hf)))
    have hz' := ae_bdd_norm_condExp_of_ae_bdd_norm (m := m)
      ((law_ac z).ae_le (ae_le_lpNorm_exponent_top hf))
    filter_upwards [hw', hz'] with ω h₁ h₂
    classical
    by_cases h : ω ∈ A
    · simpa only [g, piecewise_eq_of_mem _ _ _ h] using h₁
    · simpa only [g, piecewise_eq_of_notMem _ _ _ h] using h₂
  have hgz : Integrable g (densityLaw z) := .of_bound (hgm.mono hm).aestronglyMeasurable _ hg
  have hgi : Integrable (fun ω ↦ z ω * g ω) P := by
    have hi := (integrable_withDensity_iff_integrable_smul₀'
      (Lp.stronglyMeasurable z).measurable.ennreal_ofReal.aemeasurable
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).1 hgz
    refine hi.congr (((Lp.coeFn_nonneg z).mpr hz).mono fun ω hω ↦ ?_)
    simp [ENNReal.toReal_ofReal hω, smul_eq_mul]
  have hfi := (L1.integrable_coeFn u).mul_bdd hf.aestronglyMeasurable (ae_le_lpNorm_exponent_top hf)
  rw [setIntegral_densityLaw hu f (hm _ hB), setIntegral_densityLaw hz g (hm _ hB),
    ← setIntegral_condExp hm hfi hB, ← setIntegral_condExp hm hgi hB]
  apply integral_congr_ae
  apply ae_restrict_of_ae
  exact (condExp_congr_ae (he.mul (EventuallyEq.refl _ _))).trans
    ((condExp_splice_mul hm hA hz hw hf).trans
      (condExp_mul_of_stronglyMeasurable_right hgm hgi (L1.integrable_coeFn z)).symm)

open Classical in
private theorem condExp_splice (hm : m ≤ mΩ) (hn : n ≤ m) {A : Set Ω}
    (hA : MeasurableSet[m] A) {z w u : Lp ℝ 1 P}
    (hz : ∀ᵐ ω ∂P, 0 < z ω) (hw : ∀ᵐ ω ∂P, 0 < w ω)
    [IsProbabilityMeasure (densityLaw z)] [IsProbabilityMeasure (densityLaw w)]
    [IsProbabilityMeasure (densityLaw u)]
    (he : (u : Ω → ℝ) =ᵐ[P] splice m A z w) {f : Ω → ℝ} (hf : MemLp f ∞ P) :
    (densityLaw u)[f | n] =ᵐ[P]
      (densityLaw z)[A.piecewise ((densityLaw w)[f | m]) ((densityLaw z)[f | m]) | n] := by
  let g := A.piecewise ((densityLaw w)[f | m]) ((densityLaw z)[f | m])
  have hzg : 0 ≤ z := (Lp.coeFn_nonneg z).mp (hz.mono fun _ h ↦ h.le)
  have hup : ∀ᵐ ω ∂P, 0 < u ω := by
    filter_upwards [he, splice_pos hm (A := A) hz hw] with ω h₁ h₂
    rwa [h₁]
  have hu : 0 ≤ u := (Lp.coeFn_nonneg u).mp (hup.mono fun _ h ↦ h.le)
  have hagree (B : Set Ω) (hB : MeasurableSet[n] B) : densityLaw u B = densityLaw z B := by
    have h := setIntegral_splice hm hA hzg hw hu he
      (f := fun _ : Ω ↦ 1) (memLp_const 1) (hn _ hB)
    rw [condExp_const hm, condExp_const hm] at h
    have hpiece : A.piecewise (fun _ : Ω ↦ (1 : ℝ)) (fun _ ↦ 1) = fun _ ↦ 1 := by
      ext ω
      by_cases hω : ω ∈ A <;> simp [hω]
    rw [hpiece, setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul,
      mul_one, mul_one] at h
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp h
  have hgm : StronglyMeasurable[m] g := StronglyMeasurable.piecewise hA stronglyMeasurable_condExp
    stronglyMeasurable_condExp
  have hgb : ∀ᵐ ω ∂P, ‖g ω‖ ≤ lpNorm f ∞ P := by
    have bound (v : Lp ℝ 1 P) (hp : ∀ᵐ ω ∂P, 0 < v ω) :=
      (ac_law hp).ae_le (ae_bdd_norm_condExp_of_ae_bdd_norm (m := m)
        ((law_ac v).ae_le (ae_le_lpNorm_exponent_top hf)))
    filter_upwards [bound w hw, bound z hz] with ω h₁ h₂
    classical
    by_cases h : ω ∈ A
    · simpa only [g, piecewise_eq_of_mem _ _ _ h] using h₁
    · simpa only [g, piecewise_eq_of_notMem _ _ _ h] using h₂
  have hgi : Integrable g (densityLaw z) :=
    .of_bound (hgm.mono hm).aestronglyMeasurable _ ((law_ac z).ae_le hgb)
  have hci : Integrable ((densityLaw z)[g | n]) (densityLaw u) :=
    integrable_of_forall_measurableSet (hn.trans hm) (fun B hB ↦ (hagree B hB).symm)
      stronglyMeasurable_condExp integrable_condExp
  apply (ac_law hup).ae_eq
  refine (ae_eq_condExp_of_forall_setIntegral_eq (hn.trans hm)
    (hf.integrable_of_ac_top (law_ac u)) (fun _ _ _ ↦ hci.integrableOn)
    (fun B hB _ ↦ ?_) stronglyMeasurable_condExp.aestronglyMeasurable).symm
  rw [setIntegral_eq_of_forall_measurableSet (hn.trans hm) hagree stronglyMeasurable_condExp hB,
    setIntegral_condExp (hn.trans hm) hgi hB]
  exact (setIntegral_splice hm hA hzg hw hu he hf (hn _ hB)).symm

variable (m) in
/-- The conditional values used for upper risk: only the strictly positive scenario densities
are used, so that all the conditional expectations are specified up to the same null sets. -/
noncomputable def conditionalValues (D : ScenarioDensities P) (f : Ω → ℝ) :
    Set (Ω → ℝ) :=
  (fun z : Lp ℝ 1 P ↦ (densityLaw z)[f | m]) ''
    {z | z ∈ D.carrier ∧ ∀ᵐ ω ∂P, 0 < z ω}

omit [IsProbabilityMeasure P] in
variable (m) in
private theorem conditionalValues_nonempty (D : ScenarioDensities P) (f : Ω → ℝ) :
    (D.conditionalValues m f).Nonempty := by
  obtain ⟨z, hz, hp⟩ := D.exists_positive
  exact ⟨_, z, ⟨hz, hp⟩, rfl⟩

omit [IsProbabilityMeasure P] in
private theorem conditionalValues_bound (D : ScenarioDensities P) {f : Ω → ℝ} (hf : MemLp f ∞ P)
    {g : Ω → ℝ} (hg : g ∈ D.conditionalValues m f) : ∀ᵐ ω ∂P, ‖g ω‖ ≤ lpNorm f ∞ P := by
  obtain ⟨z, ⟨_, hp⟩, rfl⟩ := hg
  exact (ac_law hp).ae_le (ae_bdd_norm_condExp_of_ae_bdd_norm (m := m)
    ((law_ac z).ae_le (ae_le_lpNorm_exponent_top hf)))

/-- Every bounded loss has a measurable conditional upper risk. -/
theorem exists_conditionalRisk (D : ScenarioDensities P) (hm : m ≤ mΩ) {f : Ω → ℝ}
    (hf : MemLp f ∞ P) : ∃ g, StronglyMeasurable[m] g ∧ IsEssSup P (D.conditionalValues m f) g := by
  let K := {z : Lp ℝ 1 P | z ∈ D.carrier ∧ ∀ᵐ ω ∂P, 0 < z ω}
  have : Nonempty K := by
    obtain ⟨z, hz, hp⟩ := D.exists_positive
    exact ⟨⟨z, hz, hp⟩⟩
  have he : D.conditionalValues m f = range (fun z : K ↦ (densityLaw z.1)[f | m]) := by
    ext g
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, hz⟩, rfl⟩
    · rintro ⟨z, rfl⟩
      exact ⟨z.1, z.2, rfl⟩
  rw [he]
  refine exists_isEssSup hm _ (fun _ ↦ stronglyMeasurable_condExp) (g := fun _ ↦ lpNorm f ∞ P)
    (fun z ↦ (D.conditionalValues_bound (m := m) hf ⟨z.1, z.2, rfl⟩).mono fun _ h ↦ (abs_le.mp h).2)

/-- The robust conditional upper expectation, with its representative chosen measurable for `m`.
The payoff need only be essentially bounded; its values on null sets do not affect the risk. -/
noncomputable def conditionalRisk (D : ScenarioDensities P) (hm : m ≤ mΩ) {f : Ω → ℝ}
    (hf : MemLp f ∞ P) : Ω → ℝ :=
  (D.exists_conditionalRisk hm hf).choose

theorem stronglyMeasurable_conditionalRisk (D : ScenarioDensities P) (hm : m ≤ mΩ)
    {f : Ω → ℝ} (hf : MemLp f ∞ P) : StronglyMeasurable[m] (D.conditionalRisk hm hf) :=
  (D.exists_conditionalRisk hm hf).choose_spec.1

theorem isEssSup_conditionalRisk (D : ScenarioDensities P) (hm : m ≤ mΩ)
    {f : Ω → ℝ} (hf : MemLp f ∞ P) :
    IsEssSup P (D.conditionalValues m f) (D.conditionalRisk hm hf) :=
  (D.exists_conditionalRisk hm hf).choose_spec.2

theorem memLp_conditionalRisk (D : ScenarioDensities P) (hm : m ≤ mΩ) {f : Ω → ℝ}
    (hf : MemLp f ∞ P) : MemLp (D.conditionalRisk hm hf) ∞ P := by
  have h := D.isEssSup_conditionalRisk hm hf
  obtain ⟨g, hg⟩ := D.conditionalValues_nonempty m f
  have hm' := (D.stronglyMeasurable_conditionalRisk hm hf).mono hm
  refine memLp_top_of_bound hm'.aestronglyMeasurable (lpNorm f ∞ P) ?_
  have h₁ := (D.conditionalValues_bound (m := m) hf hg).mono fun _ h' ↦ (abs_le.mp h').1
  have h₂ := h.least (fun _ ↦ lpNorm f ∞ P) measurable_const.aemeasurable
    (fun _ hv ↦ (D.conditionalValues_bound (m := m) hf hv).mono fun _ h' ↦ (abs_le.mp h').2)
  filter_upwards [h₁, h.le g hg, h₂] with ω hl hg hU
  exact abs_le.mpr ⟨hl.trans hg, hU⟩

/-- Conditional risk is well-defined on `L∞(P)` classes. -/
theorem conditionalRisk_congr_ae (D : ScenarioDensities P) (hm : m ≤ mΩ)
    {f g : Ω → ℝ} (hf : MemLp f ∞ P) (hg : MemLp g ∞ P)
    (hfg : f =ᵐ[P] g) : D.conditionalRisk hm hf =ᵐ[P] D.conditionalRisk hm hg := by
  suffices hh : ∀ {f g : Ω → ℝ} (hf : MemLp f ∞ P) (hg : MemLp g ∞ P),
      f =ᵐ[P] g → D.conditionalRisk hm hf ≤ᵐ[P] D.conditionalRisk hm hg from
    (hh hf hg hfg).antisymm (hh hg hf hfg.symm)
  intro f g hf hg he
  have h := D.isEssSup_conditionalRisk hm hg
  refine (D.isEssSup_conditionalRisk hm hf).least _ h.aemeasurable ?_
  rintro _ ⟨z, ⟨hz, hp⟩, rfl⟩
  have he' : (densityLaw z)[f | m] =ᵐ[P] (densityLaw z)[g | m] :=
    (ac_law hp).ae_eq (condExp_congr_ae ((law_ac z).ae_eq he))
  exact he'.le.trans (h.le _ ⟨z, ⟨hz, hp⟩, rfl⟩)

/-- With full information, conditional risk gives back the loss. -/
theorem conditionalRisk_full (D : ScenarioDensities P) {f : Ω → ℝ} (hf : MemLp f ∞ P) :
    D.conditionalRisk (le_rfl : mΩ ≤ mΩ) hf =ᵐ[P] f := by
  have hce (z : Lp ℝ 1 P) (hz : z ∈ D.carrier) (hp : ∀ᵐ ω ∂P, 0 < z ω) :
      (densityLaw z)[f | mΩ] =ᵐ[P] f := by
    have := isProbabilityMeasure_densityLaw (D.nonneg z hz) (D.integral_eq_one z hz)
    exact (ac_law hp).ae_le (condExp_of_aestronglyMeasurable' le_rfl
      (hf.aestronglyMeasurable.mono_ac (law_ac z)) (hf.integrable_of_ac_top (law_ac z)))
  refine (D.isEssSup_conditionalRisk le_rfl hf).ae_eq ⟨hf.aestronglyMeasurable.aemeasurable, ?_, ?_⟩
  · rintro _ ⟨z, ⟨hz, hp⟩, rfl⟩
    exact (hce z hz hp).le
  · intro g _ hg
    obtain ⟨z, hz, hp⟩ := D.exists_positive
    exact (hce z hz hp).symm.le.trans (hg _ ⟨z, ⟨hz, hp⟩, rfl⟩)

private theorem conditionalValues_directed {𝓕 : Filtration ℕ mΩ} {t T : ℕ}
    (hD : D.IsMStable 𝓕 T) (ht : t ≤ T) {f : Ω → ℝ} (hf : MemLp f ∞ P) :
    ∀ g ∈ D.conditionalValues (𝓕 t) f, ∀ h ∈ D.conditionalValues (𝓕 t) f,
      ∃ k ∈ D.conditionalValues (𝓕 t) f, g ≤ᵐ[P] k ∧ h ≤ᵐ[P] k := by
  classical
  rintro _ ⟨z, ⟨hz, hzp⟩, rfl⟩ _ ⟨w, ⟨hw, hwp⟩, rfl⟩
  let A : Set Ω := {ω | ((densityLaw z)[f | 𝓕 t]) ω ≤ ((densityLaw w)[f | 𝓕 t]) ω}
  have hA : MeasurableSet[𝓕 t] A :=
    measurableSet_le stronglyMeasurable_condExp.measurable stronglyMeasurable_condExp.measurable
  obtain ⟨u, hu, he⟩ := hD t ht z hz w hw hwp A hA
  have := isProbabilityMeasure_densityLaw (D.nonneg z hz) (D.integral_eq_one z hz)
  have := isProbabilityMeasure_densityLaw (D.nonneg w hw) (D.integral_eq_one w hw)
  have := isProbabilityMeasure_densityLaw (D.nonneg u hu) (D.integral_eq_one u hu)
  have hup : ∀ᵐ ω ∂P, 0 < u ω := by
    filter_upwards [he, splice_pos (𝓕.le t) (A := A) hzp hwp] with ω h₁ h₂
    rwa [h₁]
  let g := A.piecewise ((densityLaw w)[f | 𝓕 t]) ((densityLaw z)[f | 𝓕 t])
  have hgm : StronglyMeasurable[𝓕 t] g :=
    StronglyMeasurable.piecewise hA stronglyMeasurable_condExp stronglyMeasurable_condExp
  have hgi : Integrable g (densityLaw z) := by
    have hbz := (law_ac z).ae_le (D.conditionalValues_bound (m := 𝓕 t) hf ⟨z, ⟨hz, hzp⟩, rfl⟩)
    have hbw := (law_ac z).ae_le (D.conditionalValues_bound (m := 𝓕 t) hf ⟨w, ⟨hw, hwp⟩, rfl⟩)
    refine .of_bound (hgm.mono (𝓕.le t)).aestronglyMeasurable (lpNorm f ∞ P) ?_
    filter_upwards [hbw, hbz] with ω h₁ h₂
    by_cases h : ω ∈ A
    · simpa only [g, piecewise_eq_of_mem _ _ _ h] using h₁
    · simpa only [g, piecewise_eq_of_notMem _ _ _ h] using h₂
  have hc : (densityLaw u)[f | 𝓕 t] =ᵐ[P] g :=
    (condExp_splice (𝓕.le t) le_rfl hA hzp hwp he hf).trans
      (.of_forall fun ω ↦ congrFun (condExp_of_stronglyMeasurable (𝓕.le t) hgm hgi) ω)
  refine ⟨_, ⟨u, ⟨hu, hup⟩, rfl⟩, ?_, ?_⟩
  · filter_upwards [hc] with ω h
    change (densityLaw z)[f | 𝓕 t] ω ≤ (densityLaw u)[f | 𝓕 t] ω
    rw [h]
    by_cases hω : ω ∈ A
    · rw [show g ω = _ from piecewise_eq_of_mem _ _ _ hω]
      exact hω
    · rw [show g ω = _ from piecewise_eq_of_notMem _ _ _ hω]
  · filter_upwards [hc] with ω h
    change (densityLaw w)[f | 𝓕 t] ω ≤ (densityLaw u)[f | 𝓕 t] ω
    rw [h]
    by_cases hω : ω ∈ A
    · rw [show g ω = _ from piecewise_eq_of_mem _ _ _ hω]
    · rw [show g ω = _ from piecewise_eq_of_notMem _ _ _ hω]
      exact le_of_not_ge hω

/-- **Dynamic tower under m-stability.** Follow a fixed equivalent first scenario up to `t`
and use an increasing sequence of equivalent continuations that reaches the robust risk there.
Dominated convergence on every earlier event gives the tower at `s`. -/
theorem conditionalRisk_tower {𝓕 : Filtration ℕ mΩ} {s t T : ℕ}
    (hD : D.IsMStable 𝓕 T) (hst : s ≤ t) (ht : t ≤ T) {f : Ω → ℝ} (hf : MemLp f ∞ P) :
    D.conditionalRisk (𝓕.le s) (D.memLp_conditionalRisk (𝓕.le t) hf) =ᵐ[P]
      D.conditionalRisk (𝓕.le s) hf := by
  let v := D.conditionalRisk (𝓕.le t) hf
  let r := D.conditionalRisk (𝓕.le s) hf
  have hv := D.memLp_conditionalRisk (𝓕.le t) hf
  have ht' := D.isEssSup_conditionalRisk (𝓕.le t) hf
  have hs' := D.isEssSup_conditionalRisk (𝓕.le s) hf
  have hh := D.isEssSup_conditionalRisk (𝓕.le s) hv
  refine (hh.least r hs'.aemeasurable ?_).antisymm (hs'.least _ hh.aemeasurable ?_)
  · obtain ⟨u, hu, _, hlim⟩ := ht'.exists_tendsto_seq (D.conditionalValues_nonempty (𝓕 t) f)
      (by rintro _ ⟨z, _, rfl⟩; exact (stronglyMeasurable_condExp.mono (𝓕.le t)).measurable)
      (conditionalValues_directed hD ht hf)
    have hwitness (k : ℕ) : ∃ w : Lp ℝ 1 P, w ∈ D.carrier ∧
        (∀ᵐ ω ∂P, 0 < w ω) ∧ (densityLaw w)[f | 𝓕 t] = u k := by
      obtain ⟨w, ⟨hw, hp⟩, he⟩ := hu k
      exact ⟨w, hw, hp, he⟩
    choose w hw hwp he using hwitness
    rintro _ ⟨z, ⟨hz, hzp⟩, rfl⟩
    let Q := densityLaw z
    have : IsProbabilityMeasure Q :=
      isProbabilityMeasure_densityLaw (D.nonneg z hz) (D.integral_eq_one z hz)
    have hrm : StronglyMeasurable[𝓕 s] r := D.stronglyMeasurable_conditionalRisk (𝓕.le s) hf
    have hri : Integrable r Q :=
      (D.memLp_conditionalRisk (𝓕.le s) hf).integrable_of_ac_top (law_ac z)
    have hvi : Integrable v Q := hv.integrable_of_ac_top (law_ac z)
    have hui (k : ℕ) : Integrable (u k) Q := by
      refine .of_bound ?_ _ ((law_ac z).ae_le (D.conditionalValues_bound (m := 𝓕 t) hf (hu k)))
      rw [← he k]
      exact (stronglyMeasurable_condExp.mono (𝓕.le t)).aestronglyMeasurable
    have hle (k : ℕ) : Q[u k | 𝓕 s] ≤ᵐ[Q] r := by
      obtain ⟨a, ha, hae⟩ := hD t ht z hz (w k) (hw k) (hwp k) univ MeasurableSet.univ
      have := isProbabilityMeasure_densityLaw (D.nonneg (w k) (hw k))
        (D.integral_eq_one (w k) (hw k))
      have := isProbabilityMeasure_densityLaw (D.nonneg a ha) (D.integral_eq_one a ha)
      have hap : ∀ᵐ ω ∂P, 0 < a ω := by
        filter_upwards [hae, splice_pos (𝓕.le t) (A := univ) hzp (hwp k)] with ω h₁ h₂
        rwa [h₁]
      have hc := condExp_splice (𝓕.le t) (𝓕.mono hst) MeasurableSet.univ
        hzp (hwp k) hae hf
      rw [piecewise_univ, he k] at hc
      exact (law_ac z).ae_le (hc.symm.le.trans (hs'.le _ ⟨a, ⟨ha, hap⟩, rfl⟩))
    apply (ac_law hzp).ae_le
    refine condExp_le_of_setIntegral_le (𝓕.le s) hvi hri hrm.aestronglyMeasurable fun B hB ↦ ?_
    have hconv : Tendsto (fun k ↦ ∫ ω in B, u k ω ∂Q) atTop (𝓝 (∫ ω in B, v ω ∂Q)) :=
      tendsto_integral_of_dominated_convergence (fun _ ↦ lpNorm f ∞ P)
        (fun k ↦ (hui k).aestronglyMeasurable.mono_measure Measure.restrict_le_self)
        (integrable_const _)
        (fun k ↦ ae_restrict_of_ae
          ((law_ac z).ae_le (D.conditionalValues_bound (m := 𝓕 t) hf (hu k))))
        (ae_restrict_of_ae ((law_ac z).ae_le hlim))
    refine le_of_tendsto' hconv fun k ↦ ?_
    rw [← setIntegral_condExp (𝓕.le s) (hui k) hB]
    exact integral_mono_ae integrable_condExp.integrableOn hri.integrableOn
      (ae_restrict_of_ae (hle k))
  · rintro _ ⟨z, ⟨hz, hzp⟩, rfl⟩
    have := isProbabilityMeasure_densityLaw (D.nonneg z hz) (D.integral_eq_one z hz)
    have he := condExp_condExp_of_le (μ := densityLaw z) (f := f) (𝓕.mono hst) (𝓕.le t)
    have hq := condExp_mono (m := 𝓕 s) integrable_condExp (hv.integrable_of_ac_top (law_ac z))
      ((law_ac z).ae_le (ht'.le _ ⟨z, ⟨hz, hzp⟩, rfl⟩))
    have hzv : (densityLaw z)[f | 𝓕 s] ≤ᵐ[P] (densityLaw z)[v | 𝓕 s] :=
      (ac_law hzp).ae_le (he.symm.le.trans hq)
    exact hzv.trans (hh.le _ ⟨z, ⟨hz, hzp⟩, rfl⟩)

omit [IsProbabilityMeasure P] in
private theorem integral_le_of_positive (D : ScenarioDensities P) (hc : Convex ℝ D.carrier)
    {f : Ω → ℝ} (hf : MemLp f ∞ P) {c : ℝ}
    (hpos : ∀ a ∈ D.carrier, (∀ᵐ ω ∂P, 0 < a ω) → ∫ ω, f ω ∂densityLaw a ≤ c)
    {z : Lp ℝ 1 P} (hz : z ∈ D.carrier) : ∫ ω, f ω ∂densityLaw z ≤ c := by
  let F := Lp.integralPairing P (hf.toLp f)
  have hF (a : Lp ℝ 1 P) (ha : a ∈ D.carrier) : F a = ∫ ω, f ω ∂densityLaw a := by
    have e := KrepsYan.integral_withDensity_eq_pairing (D.nonneg a ha) (hf.toLp f)
    exact e.symm.trans (integral_congr_ae ((law_ac a).ae_le hf.coeFn_toLp))
  obtain ⟨w, hw, hwp⟩ := D.exists_positive
  have hcont : Continuous F :=
    (((ContinuousLinearMap.mul ℝ ℝ).lpPairing P ∞ 1) (hf.toLp f)).continuous
  rw [← hF z hz]
  refine closure_minimal (s := openSegment ℝ z w) (t := {y | F y ≤ c}) ?_
    (isClosed_le hcont continuous_const) (segment_subset_closure_openSegment (left_mem_segment ..))
  rintro _ ⟨a, b, ha, hb, hab, rfl⟩
  have hy := hc hz hw ha.le hb.le hab
  change F (a • z + b • w) ≤ c
  rw [hF _ hy]
  refine hpos _ hy ?_
  filter_upwards [Lp.coeFn_add (a • z) (b • w), Lp.coeFn_smul a z, Lp.coeFn_smul b w,
    (Lp.coeFn_nonneg z).mpr (D.nonneg z hz), hwp] with ω e e₁ e₂ hz' hw'
  rw [e, Pi.add_apply, e₁, e₂]
  change 0 < a * z ω + b * w ω
  exact add_pos_of_nonneg_of_pos (mul_nonneg ha.le hz') (mul_pos hb hw')

private theorem integral_initialRisk_le (D : ScenarioDensities P) (hc : Convex ℝ D.carrier)
    (hm : m ≤ mΩ) (h₀ : m = ⊥) {f : Ω → ℝ} (hf : MemLp f ∞ P)
    {z : Lp ℝ 1 P} (hz : z ∈ D.carrier) :
    ∫ ω, f ω ∂densityLaw z ≤ ∫ ω, D.conditionalRisk hm hf ω ∂P := by
  subst m
  refine integral_le_of_positive D hc hf (fun a ha hp ↦ ?_) hz
  have := isProbabilityMeasure_densityLaw (D.nonneg a ha) (D.integral_eq_one a ha)
  have hh : (densityLaw a)[f | ⊥] ≤ᵐ[P] D.conditionalRisk hm hf :=
    (D.isEssSup_conditionalRisk hm hf).le _ ⟨a, ⟨ha, hp⟩, rfl⟩
  rw [condExp_bot] at hh
  have h := integral_mono_ae (integrable_const _)
    ((D.memLp_conditionalRisk hm hf).integrable_of_ac_top .rfl) hh
  simpa only [integral_const, probReal_univ, one_smul] using h

/-- Re-evaluating at the initial date any bounded conditional risk up to `T` gives the same
initial risk as the original loss. -/
def IsInitiallyConsistent (D : ScenarioDensities P) (𝓕 : Filtration ℕ mΩ) (T : ℕ) : Prop :=
  ∀ t ≤ T, ∀ (f : Ω → ℝ) (hf : MemLp f ∞ P),
    D.conditionalRisk (𝓕.le 0) (D.memLp_conditionalRisk (𝓕.le t) hf) =ᵐ[P]
      D.conditionalRisk (𝓕.le 0) hf

private theorem mStable_of_initialConsistency {𝓕 : Filtration ℕ mΩ} {T : ℕ}
    (h₀ : 𝓕 0 = ⊥) (hc : Convex ℝ D.carrier) (hclosed : IsClosed D.carrier)
    (hD : D.IsInitiallyConsistent 𝓕 T) : D.IsMStable 𝓕 T := by
  classical
  intro t ht z hz w hw hwp A hA
  have := isProbabilityMeasure_densityLaw (D.nonneg z hz) (D.integral_eq_one z hz)
  have := isProbabilityMeasure_densityLaw (D.nonneg w hw) (D.integral_eq_one w hw)
  obtain ⟨u, hu, hu₀, _⟩ := exists_splice (𝓕.le t) hA (D.nonneg z hz)
    (D.integral_eq_one z hz) hwp (D.integral_eq_one w hw)
  refine ⟨u, ?_, hu⟩
  by_contra hn
  obtain ⟨F, a, hF, hU⟩ := geometric_hahn_banach_closed_point hc hclosed hn
  obtain ⟨X, -, hX⟩ := Lp.integralPairing_rep F
  let f : Ω → ℝ := X
  have hf : MemLp f ∞ P := Lp.memLp X
  let v := D.conditionalRisk (𝓕.le t) hf
  have hv : MemLp v ∞ P := D.memLp_conditionalRisk (𝓕.le t) hf
  have hs := D.isEssSup_conditionalRisk (𝓕.le t) hf
  let g := A.piecewise ((densityLaw w)[f | 𝓕 t]) ((densityLaw z)[f | 𝓕 t])
  have hgi : Integrable g (densityLaw z) := by
    have h₁ := ((law_ac z).trans (ac_law hwp)).ae_le (ae_bdd_norm_condExp_of_ae_bdd_norm (m := 𝓕 t)
      ((law_ac w).ae_le (ae_le_lpNorm_exponent_top hf)))
    have h₂ := ae_bdd_norm_condExp_of_ae_bdd_norm (m := 𝓕 t)
      ((law_ac z).ae_le (ae_le_lpNorm_exponent_top hf))
    have hgm : StronglyMeasurable[𝓕 t] g :=
      StronglyMeasurable.piecewise hA stronglyMeasurable_condExp stronglyMeasurable_condExp
    refine .of_bound (hgm.mono (𝓕.le t)).aestronglyMeasurable (lpNorm f ∞ P) ?_
    filter_upwards [h₁, h₂] with ω h₁ h₂
    by_cases h : ω ∈ A
    · simpa only [g, piecewise_eq_of_mem _ _ _ h] using h₁
    · simpa only [g, piecewise_eq_of_notMem _ _ _ h] using h₂
  have huv : ∫ ω, f ω ∂densityLaw u ≤ ∫ ω, v ω ∂densityLaw z := by
    have he := setIntegral_splice (𝓕.le t) hA (D.nonneg z hz) hwp hu₀ hu hf
      (B := univ) MeasurableSet.univ
    simp only [setIntegral_univ] at he
    rw [he]
    have hvi := hv.integrable_of_ac_top (law_ac z)
    refine integral_mono_ae hgi hvi ?_
    have hzv : (densityLaw z)[f | 𝓕 t] ≤ᵐ[densityLaw z] v := by
      refine condExp_le_of_setIntegral_le (𝓕.le t) (hf.integrable_of_ac_top (law_ac z)) hvi
        (D.stronglyMeasurable_conditionalRisk (𝓕.le t) hf).aestronglyMeasurable fun B hB ↦ ?_
      have hBm := 𝓕.le t _ hB
      have htest (y : Lp ℝ 1 P) (hy : y ∈ D.carrier)
          (hp : ∀ᵐ ω ∂P, 0 < y ω) :
          ∫ ω, B.indicator (f - v) ω ∂densityLaw y ≤ 0 := by
        have := isProbabilityMeasure_densityLaw (D.nonneg y hy) (D.integral_eq_one y hy)
        have hfi := hf.integrable_of_ac_top (law_ac y)
        have hvy := hv.integrable_of_ac_top (law_ac y)
        simp only [integral_indicator hBm, Pi.sub_apply]
        rw [integral_sub hfi.integrableOn hvy.integrableOn, sub_nonpos,
          ← setIntegral_condExp (𝓕.le t) hfi hB]
        exact integral_mono_ae integrable_condExp.integrableOn hvy.integrableOn
          (ae_restrict_of_ae ((law_ac y).ae_le (hs.le _ ⟨y, ⟨hy, hp⟩, rfl⟩)))
      have h := integral_le_of_positive D hc ((hf.sub hv).indicator hBm.nullMeasurableSet) htest hz
      simp only [integral_indicator hBm, Pi.sub_apply] at h
      rw [integral_sub (hf.integrable_of_ac_top (law_ac z)).integrableOn hvi.integrableOn,
        sub_nonpos] at h
      exact h
    have hwv : (densityLaw w)[f | 𝓕 t] ≤ᵐ[densityLaw z] v :=
      (law_ac z).ae_le (hs.le _ ⟨w, ⟨hw, hwp⟩, rfl⟩)
    filter_upwards [hwv, hzv] with ω h₁ h₂
    by_cases hω : ω ∈ A
    · simpa only [piecewise_eq_of_mem _ _ _ hω] using h₁
    · simpa only [piecewise_eq_of_notMem _ _ _ hω] using h₂
  have hi := integral_initialRisk_le D hc (𝓕.le 0) h₀ hv hz
  have hle := (huv.trans hi).trans_eq (integral_congr_ae (hD t ht f hf))
  have hbound : D.conditionalRisk (𝓕.le 0) hf ≤ᵐ[P] fun _ ↦ a := by
    refine (D.isEssSup_conditionalRisk (𝓕.le 0) hf).least _ measurable_const.aemeasurable ?_
    rintro _ ⟨y, ⟨hy, _⟩, rfl⟩
    have := isProbabilityMeasure_densityLaw (D.nonneg y hy) (D.integral_eq_one y hy)
    change (densityLaw y)[f | 𝓕 0] ≤ᵐ[P] fun _ ↦ a
    rw [h₀, condExp_bot]
    refine ae_of_all P fun _ ↦ ?_
    have he := KrepsYan.integral_withDensity_eq_pairing (D.nonneg y hy) X
    exact he.trans_le ((hX y).trans_le (hF y hy).le)
  have hupper := integral_mono_ae
    ((D.memLp_conditionalRisk (𝓕.le 0) hf).integrable_of_ac_top .rfl) (integrable_const a) hbound
  simp only [integral_const, probReal_univ, one_smul] at hupper
  have huF : (∫ ω, f ω ∂densityLaw u) = F u :=
    (KrepsYan.integral_withDensity_eq_pairing hu₀ X).trans (hX u)
  exact hU.not_ge (huF.symm.trans_le (hle.trans hupper))

/-- **m-stability is equivalent to initial-date time consistency** for a closed convex scenario
family. The converse separates the pasted density from the closed convex family in `L¹` and
represents that separating functional by an `L∞` payoff. -/
theorem mStable_iff_initialConsistency {𝓕 : Filtration ℕ mΩ} {T : ℕ}
    (h₀ : 𝓕 0 = ⊥) (hc : Convex ℝ D.carrier) (hclosed : IsClosed D.carrier) :
    D.IsMStable 𝓕 T ↔ D.IsInitiallyConsistent 𝓕 T :=
  ⟨fun h t ht _ hf ↦ conditionalRisk_tower h (Nat.zero_le t) ht hf,
    mStable_of_initialConsistency h₀ hc hclosed⟩

/-- **m-stability is equivalent to the tower at all dates**, for a closed convex set of densities
and trivial initial information. The result needs no condition on the terminal sigma-algebra, so in
particular it applies to a filtration with `𝓕 T = mΩ`. -/
theorem mStable_iff_tower {𝓕 : Filtration ℕ mΩ} {T : ℕ}
    (h₀ : 𝓕 0 = ⊥) (hc : Convex ℝ D.carrier) (hclosed : IsClosed D.carrier) :
    D.IsMStable 𝓕 T ↔ ∀ s t : ℕ, s ≤ t → t ≤ T → ∀ (f : Ω → ℝ) (hf : MemLp f ∞ P),
      D.conditionalRisk (𝓕.le s) (D.memLp_conditionalRisk (𝓕.le t) hf) =ᵐ[P]
        D.conditionalRisk (𝓕.le s) hf :=
  ⟨fun h _ _ hst ht _ hf ↦ conditionalRisk_tower h hst ht hf,
    fun h ↦ (mStable_iff_initialConsistency h₀ hc hclosed).2
      (fun t ht f hf ↦ h 0 t (Nat.zero_le t) ht f hf)⟩

end ScenarioDensities

/-- Applying conditional upper risk to a contract's essentially bounded deflated
payments gives the upper envelope of the deflated `Market.priceAt` over the equivalent
scenarios. When those scenarios price the market this is an upper conditional valuation, not
a claim that all scenarios are pricing measures. -/
theorem Market.isEssSup_scenario_priceAt {ι : Type*} [IsProbabilityMeasure P]
    (M : Market ι Ω) (D : ScenarioDensities P) (t : ℝ≥0) (c : Contracts.Contract ι)
    (hf : MemLp (M.cashflowPV c) ∞ P) :
    IsEssSup P ((fun z : Lp ℝ 1 P ↦ fun ω ↦ M.deflator t ω * M.priceAt (densityLaw z) t c ω) ''
      {z | z ∈ D.carrier ∧ ∀ᵐ ω ∂P, 0 < z ω}) (D.conditionalRisk (M.𝓕.le t) hf) := by
  have he : (fun z : Lp ℝ 1 P ↦ fun ω ↦ M.deflator t ω * M.priceAt (densityLaw z) t c ω) =
      fun z : Lp ℝ 1 P ↦ (densityLaw z)[M.cashflowPV c | M.𝓕 t] := by
    funext z ω
    exact M.deflator_mul_priceAt (densityLaw z) t c ω
  rw [he]
  exact D.isEssSup_conditionalRisk (M.𝓕.le t) hf

end MathFinLib
