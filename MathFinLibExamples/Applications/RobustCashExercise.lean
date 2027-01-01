/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# An exercise claim with an interior cash maximum

The cash numéraire is one. The exercise amount rises from one to two, then falls to one
by maturity. The family completion admits a hedge at two, with no smaller admissible
initial capital.

## Main results

* `cash_exercise_minimum`: exact superhedging capital in the completed market.

## Tags

American exercise, robust Snell envelope, optional decomposition, cash settlement
-/

@[expose] public section

namespace MathFinLib.Examples.RobustCashExercise

open MeasureTheory ProbabilityTheory Set Contracts
open scoped NNReal MeasureTheory.Filtration

/-- The law of a deterministic underlying state. -/
noncomputable def rawLaw : Measure Unit := Measure.dirac ()

instance : IsProbabilityMeasure rawLaw := Measure.dirac.isProbabilityMeasure

/-- The raw deterministic information. -/
def information : Filtration ℝ≥0 (inferInstance : MeasurableSpace Unit) := ⊥

/-- The raw information is countably generated at each date. -/
theorem countablyGenerated_information (t : ℝ≥0) :
    @MeasurableSpace.CountablyGenerated Unit (information t) := by
  change @MeasurableSpace.CountablyGenerated Unit ⊥
  infer_instance

/-- A single law and its conditional laws on the raw filtration. -/
noncomputable def family : ConditionalLaws information :=
  .ofMeasure rawLaw countablyGenerated_information

private theorem raw_mem : rawLaw ∈ family.laws := by simp [family, ConditionalLaws.ofMeasure]

/-- A market of cash alone, on the family completion. -/
noncomputable def cashMarket :
    letI : MeasurableSpace Unit := familyCompletion family.laws
    Market Empty Unit := by
  let law := family.completedLaw
    (show rawLaw ∈ family.laws by simp [family, ConditionalLaws.ofMeasure])
  let F := family.completedFiltration₊
  let ambient : MeasurableSpace Unit := familyCompletion family.laws
  exact {
    P := law
    𝓕 := F
    asset := Empty.elim
    numeraire := fun _ _ ↦ 1
    numeraire_pos := fun _ _ ↦ one_pos
    asset_adapted := fun i ↦ i.elim
    numeraire_adapted := fun _ ↦ stronglyMeasurable_const }

/-- The cash amount paid at exercise. -/
noncomputable def amount (t : ℝ≥0) : ℝ := max (2 - |(t : ℝ) - 1|) 0

/-- The cash exercise stream. -/
noncomputable def exercise (t : ℝ≥0) : Payoff Empty := .const (amount t)

private theorem hcash :
    letI : MeasurableSpace Unit := familyCompletion family.laws
    cashMarket.exerciseValue exercise = fun t _ ↦ amount t := by
  let ambient : MeasurableSpace Unit := familyCompletion family.laws
  funext t a
  simp [cashMarket, Market.exerciseValue, Market.deflator, exercise, Payoff.eval]

private theorem amount_continuous : Continuous amount := by
  unfold amount
  fun_prop

private theorem amount_le (t : ℝ≥0) : amount t ≤ 2 :=
  max_le (sub_le_self _ (abs_nonneg _)) (by norm_num)

private theorem reward : family.IsReward 2 (fun t _ ↦ amount t) := by
  refine ⟨isOptionalProcess_of_measurable_time _ amount_continuous.measurable, ?_, ?_⟩
  · intro Q hQ τ hτ
    have := family.isProbabilityMeasure hQ
    exact Integrable.of_bound ((amount_continuous.measurable.comp
      (measurable_of_isStoppingTime hτ.1)).aestronglyMeasurable) 2
      (.of_forall fun a ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        exact amount_le _)
  · refine ⟨2, ?_⟩
    rintro _ ⟨Q, hQ, τ, hτ, rfl⟩
    have := family.isProbabilityMeasure hQ
    have hi : (fun a ↦ amount (τ a)) = fun _ ↦ amount (τ ()) := by
      funext a
      cases a
      rfl
    rw [hi, integral_const, probReal_univ, one_smul]
    exact amount_le _

private theorem value_eq : family.value 2 (fun t _ ↦ amount t) = 2 := by
  have hw : 2 ∈ family.expectedRewards 2 (fun t _ ↦ amount t) := by
    exact ⟨rawLaw, raw_mem, fun _ ↦ 1,
      const_mem_stoppingTimes information₊ zero_le (by norm_num), by norm_num [amount]⟩
  refine le_antisymm (csSup_le ⟨_, hw⟩ ?_) (le_csSup reward.bddAbove hw)
  rintro _ ⟨Q, hQ, τ, _, rfl⟩
  have := family.isProbabilityMeasure hQ
  have hi : (fun a ↦ amount (τ a)) = fun _ ↦ amount (τ ()) := by
    funext a
    cases a
    rfl
  rw [hi, integral_const, probReal_univ, one_smul]
  exact amount_le _

/-- Two units of capital are necessary and sufficient for this American cash exercise stream. -/
theorem cash_exercise_minimum :
    letI : MeasurableSpace Unit := familyCompletion family.laws
    IsLeast {x : ℝ | ∃ a Y, IsAdmissibleIntegral cashMarket.𝓕 cashMarket.P
      (cashMarket.priceGain 2) 2 a Y ∧
      ∀ᵐ ω ∂cashMarket.P, ∀ t ≤ 2, amount t ≤ x + Y t ω} 2 := by
  let extensions := completedFamily family.laws
  have rawEq {R : Measure Unit} (hR : R ∈ family.laws) : R = rawLaw := by
    simpa [family, ConditionalLaws.ofMeasure] using hR
  have hdual := Market.robustAmericanPrice_isLeast_admissible_hedge (ι := Empty) (T := 2)
    family ⟨_, raw_mem⟩ countablyGenerated_information
  have hprob := isProbabilityMeasure_extendMeasure (m' := familyCompletion family.laws)
    (P := rawLaw) (fun _ hs ↦ measurableSet_familyCompletion.1 hs rawLaw raw_mem)
  let ambient : MeasurableSpace Unit := familyCompletion family.laws
  have : IsProbabilityMeasure cashMarket.P := hprob
  change IsLeast _ 2
  have hsets (s : Set Unit) : s = ∅ ∨ s = univ := by
    rcases s.eq_empty_or_nonempty with hs | ⟨a, ha⟩
    · exact Or.inl hs
    · right
      exact eq_univ_of_forall fun b ↦ (Subsingleton.elim a b) ▸ ha
  have : cashMarket.𝓕.IsComplete cashMarket.P := by
    constructor
    intro s hs t
    rcases hsets s with he | he
    · rw [he]
      exact @MeasurableSet.empty _ (cashMarket.𝓕 t)
    · rw [he, measure_univ] at hs
      exact (one_ne_zero hs).elim
  have hEq : cashMarket.localPricingLaws 2 = extensions := by
    ext Q
    rw [cashMarket.mem_localPricingLaws_iff (fun i ↦ i.elim)]
    refine ⟨fun h ↦ ?_, ?_⟩
    · have := h.1.isProb
      have he : Q = cashMarket.P := by
        refine Measure.ext fun s _ ↦ ?_
        rcases hsets s with hs | hs <;> simp [hs]
      exact ⟨rawLaw, raw_mem, he⟩
    · rintro ⟨R, hR, rfl⟩
      have he := rawEq hR
      subst R
      exact ⟨⟨inferInstance, .rfl, .rfl⟩, fun i ↦ i.elim⟩
  have hInit (f : Unit → ℝ) (_ : StronglyMeasurable[cashMarket.𝓕 0] f) :
      ∃ x, f =ᵐ[cashMarket.P] fun _ ↦ x :=
    ⟨f (), .of_forall fun a ↦ by cases a; rfl⟩
  have H := hdual cashMarket rfl hEq (fun i ↦ i.elim) hInit
    (g := exercise) (by rw [hcash]; exact reward) (fun _ _ ↦ .of_forall fun _ _ _ ↦
      by rw [hcash]; exact amount_continuous.continuousAt.continuousWithinAt)
    (b := 0) (.of_forall fun _ t _ ↦ by rw [hcash]; exact le_max_right _ _)
  simpa only [hcash, value_eq] using H

end MathFinLib.Examples.RobustCashExercise
