/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Models.Credit.CoxConstruction

/-!
# Several default times, one clock each

A finite family of names has hazard processes `Λⁱ` on one market. Each name defaults at the first
time its hazard reaches its own unit exponential clock, on the product of the market with the
clocks. Given the market the names default independently. The conditioning is on all the
information of the market, at all dates.

## Main definitions

* `jointDefaultTime`: the default time of each name, with a clock for each.

## Main results

* `measure_forall_lt_jointDefaultTime`: `P(τᵢ > Tᵢ for all i ∈ I) = 𝔼[exp(−∑ Λⁱ_{Tᵢ})]`.
* `condExp_forall_lt_jointDefaultTime`, `condExp_forall_lt_jointDefaultTime_eq_prod`: the names are
  independent given the market.

## References

* [D. Lando, *On Cox processes and credit risky bonds*][Lando1994]
* [S. Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], ch. 18

## Tags

credit risk, default dependence, Cox process, doubly stochastic default time, joint survival
probability, conditional independence, MSC 91G40, MSC 60G55, JEL G12
-/

@[expose] public section

namespace MathFinLib.Cox

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped NNReal ENNReal

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {Λ Λ' : ι → ℝ≥0 → Ω → ℝ}

/-- The default time of name `i` on the product of the market with one clock for each name: the
first time the hazard `Λ i` reaches the `i`-th clock. -/
noncomputable def jointDefaultTime (Λ : ι → ℝ≥0 → Ω → ℝ) (i : ι) : Ω × (ι → ℝ) → WithTop ℝ≥0 :=
  defaultTime (fun t p ↦ Λ i t p.1) fun p ↦ p.2 i

variable [Fintype ι]

/-- On the product, joint survival is almost surely the event that each clock is beyond its
hazard. -/
private theorem jointSurvival_ae_eq (hΛ : ∀ i, IsHazardProcess P 𝓕 (Λ i)) (I : Finset ι)
    (T : ι → ℝ≥0) :
    ({p | ∀ i ∈ I, (T i : WithTop ℝ≥0) < jointDefaultTime Λ i p} : Set (Ω × (ι → ℝ)))
      =ᵐ[P.prod (Measure.pi fun _ ↦ expMeasure 1)] {p | ∀ i ∈ I, Λ i (T i) p.1 < p.2 i} := by
  filter_upwards [ae_all_iff.2 fun i ↦ Measure.quasiMeasurePreserving_fst.ae (hΛ i).mono,
    ae_all_iff.2 fun i ↦ Measure.quasiMeasurePreserving_fst.ae (hΛ i).rightCont] with p h1 h2
  exact forall₂_congr fun i _ ↦ lt_defaultTime_iff
    (Λ := fun t (p : Ω × (ι → ℝ)) ↦ Λ i t p.1) (ξ := fun p ↦ p.2 i) (h1 i) (h2 i) (T i)

omit [Fintype ι] in
private theorem measurableSet_forall_lt_clock (hΛ : ∀ i, IsHazardProcess P 𝓕 (Λ i)) (I : Finset ι)
    (T : ι → ℝ≥0) : MeasurableSet {p : Ω × (ι → ℝ) | ∀ i ∈ I, Λ i (T i) p.1 < p.2 i} := by
  simp only [ofPred_forall]
  exact I.measurableSet_biInter fun i _ ↦ measurableSet_lt
    (((hΛ i).measurable (T i)).comp measurable_fst)
    ((measurable_pi_apply i).comp measurable_snd)

private theorem measure_jointSurvival_inter (hΛ : ∀ i, IsHazardProcess P 𝓕 (Λ i)) (I : Finset ι)
    (T : ι → ℝ≥0) {A : Set Ω} (hA : MeasurableSet A) :
    (P.prod (Measure.pi fun _ : ι ↦ expMeasure 1))
        ({p | ∀ i ∈ I, (T i : WithTop ℝ≥0) < jointDefaultTime Λ i p} ∩ Prod.fst ⁻¹' A)
      = ∫⁻ ω in A, ENNReal.ofReal (rexp (-∑ i ∈ I, Λ i (T i) ω)) ∂P := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  rw [measure_congr ((jointSurvival_ae_eq hΛ I T).inter .rfl), Measure.prod_apply
    ((measurableSet_forall_lt_clock hΛ I T).inter (measurable_fst hA)), ← lintegral_indicator hA]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_all_iff.2 fun i ↦ (hΛ i).nonneg] with ω h0
  by_cases hω : ω ∈ A
  · have h2 : (Prod.mk ω ⁻¹' ({p | ∀ i ∈ I, Λ i (T i) p.1 < p.2 i} ∩ Prod.fst ⁻¹' A) : Set (ι → ℝ))
        = (I : Set ι).pi fun i ↦ Ioi (Λ i (T i) ω) := by
      ext x
      simp [hω, Set.mem_pi]
    rw [h2, indicator_of_mem hω, Measure.pi_pi_finset,
      Finset.prod_congr rfl fun i _ ↦ expClock_Ioi (h0 i (T i)),
      ← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (exp_pos _).le, ← exp_sum, Finset.sum_neg_distrib]
  · have h2 : (Prod.mk ω ⁻¹' ({p | ∀ i ∈ I, Λ i (T i) p.1 < p.2 i} ∩ Prod.fst ⁻¹' A) : Set (ι → ℝ))
        = ∅ := by
      ext x
      simp [hω]
    rw [h2, measure_empty, indicator_of_notMem hω]

/-- **Joint survival is the mean of the exponential of the added hazards**: for hazard processes
`Λⁱ`, with one independent unit exponential clock for each of finitely many names,
`P(τᵢ > Tᵢ for all i ∈ I) = 𝔼[exp(−∑_{i ∈ I} Λⁱ_{Tᵢ})]`. -/
theorem measure_forall_lt_jointDefaultTime (hΛ : ∀ i, IsHazardProcess P 𝓕 (Λ i)) (I : Finset ι)
    (T : ι → ℝ≥0) :
    (P.prod (Measure.pi fun _ : ι ↦ expMeasure 1))
        {p | ∀ i ∈ I, (T i : WithTop ℝ≥0) < jointDefaultTime Λ i p}
      = ∫⁻ ω, ENNReal.ofReal (rexp (-∑ i ∈ I, Λ i (T i) ω)) ∂P := by
  simpa using measure_jointSurvival_inter hΛ I T .univ

variable [IsFiniteMeasure P]

/-- **Joint survival given the market**: for hazard processes `Λⁱ` on a finite measure space, with
one independent unit exponential clock for each of finitely many names,
`P(τᵢ > Tᵢ for all i ∈ I | market) = ∏_{i ∈ I} e^{−Λⁱ_{Tᵢ}}` almost surely. The market is all the
information that does not see the clocks, at all dates; `condExp_lt_defaultTime_prod` is about one
name and the market up to a date. -/
theorem condExp_forall_lt_jointDefaultTime (hΛ : ∀ i, IsHazardProcess P 𝓕 (Λ i)) (I : Finset ι)
    (T : ι → ℝ≥0) :
    (P.prod (Measure.pi fun _ : ι ↦ expMeasure 1))⟦{p | ∀ i ∈ I,
        (T i : WithTop ℝ≥0) < jointDefaultTime Λ i p} | mΩ.comap Prod.fst⟧
      =ᵐ[P.prod (Measure.pi fun _ : ι ↦ expMeasure 1)]
        fun p ↦ ∏ i ∈ I, rexp (-Λ i (T i) p.1) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  set Q := P.prod (Measure.pi fun _ : ι ↦ expMeasure 1)
  set S := {p : Ω × (ι → ℝ) | ∀ i ∈ I, (T i : WithTop ℝ≥0) < jointDefaultTime Λ i p}
  have hm (i : ι) := (hΛ i).measurable (T i)
  have hg : Measurable fun ω ↦ rexp (-∑ i ∈ I, Λ i (T i) ω) := by fun_prop
  have hle : mΩ.comap Prod.fst ≤ mΩ.prod (inferInstance : MeasurableSpace (ι → ℝ)) :=
    measurable_fst.comap_le
  have hS : NullMeasurableSet S Q :=
    (measurableSet_forall_lt_clock hΛ I T).nullMeasurableSet.congr (jointSurvival_ae_eq hΛ I T).symm
  have hint : Integrable (fun p : Ω × (ι → ℝ) ↦ rexp (-∑ i ∈ I, Λ i (T i) p.1)) Q := by
    refine .of_bound (C := 1) (hg.comp measurable_fst).aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_all_iff.2 fun i ↦ (hΛ i).nonneg)]
      with p hp
    rw [Real.norm_of_nonneg (exp_pos _).le]
    exact exp_le_one_iff.2 (neg_nonpos.2 (Finset.sum_nonneg fun i _ ↦ hp i (T i)))
  simp only [← exp_sum, Finset.sum_neg_distrib]
  refine (ae_eq_condExp_of_forall_setIntegral_eq hle
    ((integrable_const (1 : ℝ)).indicator₀ hS) (fun _ _ _ ↦ hint.integrableOn) ?_
    (hg.comp (comap_measurable Prod.fst)).stronglyMeasurable.aestronglyMeasurable).symm
  rintro _ ⟨A, hA, rfl⟩ -
  have hA' : MeasurableSet (Prod.fst ⁻¹' A : Set (Ω × (ι → ℝ))) := measurable_fst hA
  have h1 := measure_jointSurvival_inter hΛ I T hA
  rw [integral_indicator₀ (hS.mono_ac Measure.absolutelyContinuous_restrict), setIntegral_const,
    smul_eq_mul, mul_one, measureReal_def, Measure.restrict_apply' hA', h1,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ (exp_pos _).le)
      (hg.comp measurable_fst).aestronglyMeasurable]
  have h2 : Q.restrict (Prod.fst ⁻¹' A)
      = (P.restrict A).prod (Measure.pi fun _ ↦ expMeasure 1) := by
    have h := Measure.prod_restrict (μ := P) (ν := Measure.pi fun _ : ι ↦ expMeasure 1) A univ
    rw [Measure.restrict_univ, prod_univ] at h
    exact h.symm
  rw [h2, lintegral_prod _ (by fun_prop)]
  simp

/-- **The names are independent given the market**: for hazard processes on a finite measure space,
with one independent unit exponential clock for each of finitely many names, the conditional
probability that all the names of `I` survive, each to its own date, is the product of their
conditional survival probabilities. -/
theorem condExp_forall_lt_jointDefaultTime_eq_prod (hΛ : ∀ i, IsHazardProcess P 𝓕 (Λ i))
    (I : Finset ι) (T : ι → ℝ≥0) :
    (P.prod (Measure.pi fun _ : ι ↦ expMeasure 1))⟦{p | ∀ i ∈ I,
        (T i : WithTop ℝ≥0) < jointDefaultTime Λ i p} | mΩ.comap Prod.fst⟧
      =ᵐ[P.prod (Measure.pi fun _ : ι ↦ expMeasure 1)]
        fun p ↦ ∏ i ∈ I, ((P.prod (Measure.pi fun _ : ι ↦ expMeasure 1))⟦{p |
          (T i : WithTop ℝ≥0) < jointDefaultTime Λ i p} | mΩ.comap Prod.fst⟧) p := by
  have h (i : ι) := condExp_forall_lt_jointDefaultTime hΛ {i} T
  simp only [Finset.mem_singleton, forall_eq, Finset.prod_singleton] at h
  filter_upwards [condExp_forall_lt_jointDefaultTime hΛ I T, ae_all_iff.2 h] with p h1 h2
  rw [h1]
  exact Finset.prod_congr rfl fun i _ ↦ (h2 i).symm

omit [Fintype ι] in
/-- The default time of name `i` at `p` depends on the hazard only through its path there. -/
theorem jointDefaultTime_congr {i : ι} {p : Ω × (ι → ℝ)} (h : ∀ t, Λ i t p.1 = Λ' i t p.1) :
    jointDefaultTime Λ i p = jointDefaultTime Λ' i p := by
  change defaultTime (fun t (_ : Unit) ↦ Λ i t p.1) (fun _ ↦ p.2 i) ()
    = defaultTime (fun t (_ : Unit) ↦ Λ' i t p.1) (fun _ ↦ p.2 i) ()
  simp only [h]

end MathFinLib.Cox
