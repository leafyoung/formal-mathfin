/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.FTAP.NondominatedBellman
public import MathFinLib.Risk.SemistaticExercise
import Mathlib.Probability.Distributions.Uniform

/-!
# Exercise notices in a nondominated two-step market

The existing exercise-time lift places no constraint on the exercise date conditional on the
state. A product with a positive weight at every exercise date dominates any lifted law whose
state marginal it dominates. Thus the lift preserves directedness without making the family
dominated, and it preserves initial no arbitrage because the first traded gain ignores notice.

With two exercise dates, the first holding sees no notice and the second holding may use whether
exercise has occurred. The date-one payment depends only on the first market observation. Neither
stock increment depends on the exercise date, and exercise is settled in terminal cash units.
The result here is for dynamic holdings and bounded measurable rewards, with the conditional
prior graph copied to each noticed history. It does not impose an inception option quote.

## Main definitions

* `Exercise.twoStepPriorGraph`: the native conditional prior graph at a noticed history.
* `Exercise.twoStepExercisePayoff`: the selected cash reward from the two exercise dates.

## Main results

* `Exercise.directedOn_liftedPriors`: directedness passes to the existing finite exercise lift.
* `Exercise.noArbitrage_liftedPriors`: adding an untraded exercise coordinate does not introduce
  initial arbitrage.
* `Exercise.twoStep_dynamic_dual`: the bounded two-step dynamic dual with exercise information.
* `Exercise.twoStepPricingMeasures_map_section`: native product pricing laws extend to any
  fixed exercise date.

## References

* [A. Aksamit, S. Deng, J. Obłój and X. Tan, *Robust pricing–hedging duality for American options
  in discrete time financial markets*][AksamitDengOblojTan2019], §1.2 and Theorem 1.3.

## Tags

American exercise, nondominated priors, exercise notices, calibrated products, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.Exercise

open MeasureTheory ProbabilityTheory Set Nondominated
open scoped ENNReal InnerProductSpace

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]

/-- A law on state-date pairs is dominated by a product if its state marginal is dominated by
that product's state marginal and every date has positive mass in the product. The state and date
under the law need not be independent. -/
theorem absolutelyContinuous_prod_of_date_atoms {E : Type*} [MeasurableSpace E]
    {ρ : Measure (X × E)} {P : Measure X} {U : Measure E} [SFinite U]
    (hP : ρ.map Prod.fst ≪ P) (hU : ∀ d, U {d} ≠ 0) : ρ ≪ P.prod U := by
  refine Measure.AbsolutelyContinuous.mk fun A hA hnull ↦ ?_
  have hsec : ∀ᵐ a ∂P, ∀ d, (a, d) ∉ A := by
    filter_upwards [(Measure.measure_prod_null hA).1 hnull] with a ha d hd
    refine hU d (measure_mono_null ?_ ha)
    intro e he
    have h : e = d := mem_singleton_iff.1 he
    subst e
    exact hd
  have h : ∀ᵐ z ∂ρ, z ∉ A :=
    (ae_of_ae_map measurable_fst.aemeasurable (hP.ae_le hsec)).mono fun z hz ↦ hz z.2
  simpa only [ae_iff, not_not, setOf_mem_eq] using h

/-- Lifted priors with positive finite exercise horizon are directed by absolute continuity
whenever the native priors are. A comparison prior uses the uniform exercise-date law, but
membership in the lifted family imposes no restriction on the date law. -/
theorem directedOn_liftedPriors {T : ℕ} (hT : 0 < T) {priors : Set (ProbabilityMeasure X)}
    (hdir : DirectedOn
      (fun P R : ProbabilityMeasure X ↦ (P : Measure X) ≪ (R : Measure X)) priors) :
    DirectedOn (fun P R : ProbabilityMeasure (X × Fin T) ↦
      (P : Measure (X × Fin T)) ≪ (R : Measure (X × Fin T))) (liftedPriors T priors) := by
  let U := Measure.uniformOfFinset (Finset.univ : Finset (Fin T))
  have hcard : (T : ℝ≥0∞) ≠ 0 := by exact_mod_cast hT.ne'
  let : IsProbabilityMeasure U := ⟨by
    rw [Measure.uniformOfFinset_apply]
    simp only [mem_univ, Finset.filter_true, Finset.card_univ, Fintype.card_fin]
    exact ENNReal.div_self hcard (ENNReal.natCast_ne_top T)⟩
  have hpos (d : Fin T) : U {d} ≠ 0 := by
    rw [Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ d)]
    simp only [Finset.card_univ, Fintype.card_fin, ne_eq, ENNReal.inv_eq_zero]
    exact ENNReal.natCast_ne_top T
  intro P hP Q hQ
  obtain ⟨R, hR, hPR, hQR⟩ := hdir (P.map Prod.fst) hP (Q.map Prod.fst) hQ
  let S : ProbabilityMeasure (X × Fin T) := ⟨(R : Measure X).prod U, inferInstance⟩
  have hS : S.map Prod.fst = R := by
    apply ProbabilityMeasure.toMeasure_injective
    change ((R : Measure X).prod U).fst = _
    exact Measure.fst_prod
  refine ⟨S, ?_, absolutelyContinuous_prod_of_date_atoms hPR hpos,
    absolutelyContinuous_prod_of_date_atoms hQR hpos⟩
  change S.map Prod.fst ∈ priors
  rwa [hS]

/-- The initial stock gain does not depend on the exercise date, so a constant holding cannot
make an arbitrage in the lifted family if it cannot in the native family. -/
theorem noArbitrage_liftedPriors {T : ℕ} (hT : 0 < T) {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {priors : Set (ProbabilityMeasure X)} {Y₀ : X → F}
    (hNA : Nondominated.NoArbitrage priors Y₀) :
    Nondominated.NoArbitrage (liftedPriors T priors) (lift Y₀) := by
  intro H hH
  rw [ae_liftedPriors_iff] at hH ⊢
  exact fun P hP _ ↦ hNA H (fun Q hQ ↦ hH Q hQ ⟨0, hT⟩) P hP

/-- The allowed conditional laws for a history do not change when notice is added to it. -/
def twoStepPriorGraph (T : ℕ) (𝒟 : Set (X × ProbabilityMeasure Ω)) :
    Set ((X × Fin T) × ProbabilityMeasure Ω) := {p | (p.1.1, p.2) ∈ 𝒟}

/-- Date one reads only the first observation. Date two reads the entire market state. -/
def twoStepExercisePayoff (early : X → ℝ) (late : X × Ω → ℝ) (p : (X × Fin 2) × Ω) : ℝ :=
  terminalPayoff (fun n z ↦ if n = 1 then early z.1 else late z) ((p.1.1, p.2), p.1.2)

section DynamicDual

variable [StandardBorelSpace Ω] [Nonempty Ω] {F G : Type*}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasurableSpace F] [BorelSpace F] [MeasurableSpace G] [BorelSpace G]

/-- In the exercise-augmented product market, cash bounds the selected reward's values under
all dynamic pricing products exactly when it buys a hedge. The first holding is shared across
exercise dates. The second may depend on the first observation and the notice, not on the last
move. The permitted priors at the last step are the corresponding native fibres. -/
theorem twoStep_dynamic_dual {priors : Set (ProbabilityMeasure X)}
    {𝒟 : Set (X × ProbabilityMeasure Ω)}
    {Y₀ : X → F} {Y₁ : X × Ω → G} {early : X → ℝ} {late : X × Ω → ℝ}
    (hD : IsMeasurableAnalytic 𝒟) (hY₀ : Measurable Y₀) (hY₁ : Measurable Y₁)
    (he : Measurable early) (hl : Measurable late) {C : ℝ}
    (heC : ∀ a, |early a| ≤ C) (hlC : ∀ p, |late p| ≤ C)
    (hne₀ : priors.Nonempty)
    (hdir₀ : DirectedOn (fun P R : ProbabilityMeasure X ↦ (P : Measure X) ≪ (R : Measure X)) priors)
    (hNA₀ : Nondominated.NoArbitrage priors Y₀)
    (hne₁ : ∀ a, ({R | (a, R) ∈ 𝒟} : Set (ProbabilityMeasure Ω)).Nonempty)
    (hdir₁ : ∀ a, DirectedOn (fun P R : ProbabilityMeasure Ω ↦ (P : Measure Ω) ≪ (R : Measure Ω))
      {R | (a, R) ∈ 𝒟})
    (hNA₁ : ∀ a, Nondominated.NoArbitrage {R | (a, R) ∈ 𝒟} (fun ω ↦ Y₁ (a, ω))) {x : ℝ} :
    let Z₁ (p : (X × Fin 2) × Ω) := Y₁ (p.1.1, p.2)
    let D := twoStepPriorGraph 2 𝒟
    let P := liftedPriors 2 priors
    let f := twoStepExercisePayoff early late
    TwoStepSuperhedges P D (lift Y₀) Z₁ f x ↔
      ∀ Q ∈ twoStepPricingMeasures P D (lift Y₀) Z₁, ∫ p, f p ∂(Q : Measure _) ≤ x := by
  intro Z₁ D P f
  have hT : 0 < (2 : ℕ) := by decide
  have hf : Measurable f := by
    change Measurable (fun p : (X × Fin 2) × Ω ↦
      if p.1.2.val + 1 = 1 then early p.1.1 else late (p.1.1, p.2))
    exact Measurable.ite ((Measurable.of_discrete (f := fun k : Fin 2 ↦ k.val + 1)).comp
      (measurable_snd.comp measurable_fst) (measurableSet_singleton 1))
      (he.comp (measurable_fst.comp measurable_fst)) (hl.comp (by fun_prop))
  have hfC (p : (X × Fin 2) × Ω) : |f p| ≤ C := by
    change |if p.1.2.val + 1 = 1 then early p.1.1 else late (p.1.1, p.2)| ≤ C
    split
    · exact heC _
    · exact hlC _
  have hP : P.Nonempty := by
    obtain ⟨R, hR⟩ := hne₀
    let U := Measure.dirac (0 : Fin 2)
    let S : ProbabilityMeasure (X × Fin 2) := ⟨(R : Measure X).prod U, inferInstance⟩
    have hS : S.map Prod.fst = R := by
      apply ProbabilityMeasure.toMeasure_injective
      change ((R : Measure X).prod U).fst = _
      exact Measure.fst_prod
    refine ⟨S, ?_⟩
    change S.map Prod.fst ∈ priors
    rwa [hS]
  refine twoStepSuperhedges_iff_forall_integral_le (𝒟 := D) (Y₁ := Z₁)
    (hD.preimage (f := fun p : (X × Fin 2) × ProbabilityMeasure Ω ↦ (p.1.1, p.2)) (by fun_prop))
    (hY₀.comp measurable_fst) (hY₁.comp (by fun_prop)) hf.isUpperSemianalytic hfC hP
    (directedOn_liftedPriors hT hdir₀) (noArbitrage_liftedPriors hT hNA₀)
    (fun a ↦ hne₁ a.1) (fun a ↦ hdir₁ a.1) (fun a ↦ hNA₁ a.1)

end DynamicDual

variable {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- Embedding a native pricing product at a fixed exercise date preserves both conditional
centering and domination by an admissible product. This allows different native laws at
different exercise dates without imposing the same conditional law on their mixture. -/
theorem twoStepPricingMeasures_map_section {T : ℕ} (d : Fin T)
    {priors : Set (ProbabilityMeasure X)} {𝒟 : Set (X × ProbabilityMeasure Ω)}
    {Y₀ : X → F} {Y₁ : X × Ω → G} (hY₀ : StronglyMeasurable Y₀)
    {S : ProbabilityMeasure (X × Ω)} (hS : S ∈ twoStepPricingMeasures priors 𝒟 Y₀ Y₁) :
    (S.map (fun p ↦ ((p.1, d), p.2))) ∈
      twoStepPricingMeasures (liftedPriors T priors) (twoStepPriorGraph T 𝒟) (lift Y₀)
        (fun p ↦ Y₁ (p.1.1, p.2)) := by
  let i : X → X × Fin T := fun a ↦ (a, d)
  let j : X × Ω → (X × Fin T) × Ω := fun p ↦ (i p.1, p.2)
  have hi : MeasurableEmbedding i := measurableEmbedding_prod_mk_right d
  have hj : Measurable j := (hi.measurable.comp measurable_fst).prodMk measurable_snd
  have hproj (P : ProbabilityMeasure X) : (P.map i).map Prod.fst = P := by
    apply ProbabilityMeasure.toMeasure_injective
    change Measure.map Prod.fst (Measure.map i (P : Measure X)) = (P : Measure X)
    rw [Measure.map_map measurable_fst hi.measurable]
    exact Measure.map_id
  have hlift (P : ProbabilityMeasure X) (hP : P ∈ priors) : P.map i ∈ liftedPriors T priors := by
    change (P.map i).map Prod.fst ∈ priors
    rwa [hproj]
  let extend (κ : Kernel X Ω) : Kernel (X × Fin T) Ω := κ.comap Prod.fst measurable_fst
  have hprod (P : ProbabilityMeasure X) (κ : Kernel X Ω) [IsMarkovKernel κ] :
      ((P.map i : ProbabilityMeasure (X × Fin T)) : Measure (X × Fin T)) ⊗ₘ extend κ =
        (((P : Measure X) ⊗ₘ κ).map j) := by
    change Measure.map i (P : Measure X) ⊗ₘ extend κ = _
    ext A hA
    rw [Measure.compProd_apply hA, Measure.map_apply hj hA, Measure.compProd_apply (hj hA),
      lintegral_map (Kernel.measurable_kernel_prodMk_left hA) hi.measurable]
    rfl
  obtain ⟨Q, hQ, κ, _, hκ, hS, P, hP, η, _, hη, hdom⟩ := hS
  have hmeas : StronglyMeasurable (lift (T := T) Y₀) := hY₀.comp_measurable measurable_fst
  have hQ' : Q.map i ∈ pricingMeasures (liftedPriors T priors) (lift Y₀) := by
    obtain ⟨P₀, hP₀, hQP₀⟩ := hQ.2.2
    refine ⟨?_, ?_, P₀.map i, hlift P₀ hP₀, hQP₀.map hi.measurable⟩
    · exact (integrable_map_measure hmeas.aestronglyMeasurable hi.measurable.aemeasurable).2 hQ.1
    · change (∫ z, lift Y₀ z ∂Measure.map i (Q : Measure X)) = 0
      rw [integral_map hi.measurable.aemeasurable hmeas.aestronglyMeasurable]
      exact hQ.2.1
  refine ⟨Q.map i, hQ', extend κ, inferInstance, ?_, ?_, P.map i, hlift P hP, extend η,
    inferInstance, ?_, ?_⟩
  · exact hi.ae_map_iff.2 hκ
  · change (S : Measure (X × Ω)).map j = _
    rw [hprod, hS]
  · exact hi.ae_map_iff.2 hη
  · change (S : Measure (X × Ω)).map j ≪ _
    rw [hprod]
    exact hdom.map hj

end MathFinLib.Exercise
