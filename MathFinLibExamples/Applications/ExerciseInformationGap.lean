/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# An exercise information gap from one static quote

The discounted stock starts at zero, stays there at date one, and finishes at one of
`−2, −1, 1, 2`. A terminal digital on the two inner states costs one half. Exercise pays one
if selected at date one, and twice the digital if selected at date two, with settlement at date two.
On the stock filtration either exercise date is worth one under every calibrated equivalent law.
The least initial capital for hedging all exercises is three halves: pay one half for a digital
and retain one in cash.

On the canonical state/date space, three halves is the supremum over equivalent calibrated laws,
not a maximum. On the original four states with the magnitude (not the sign) revealed at date one,
the uniform law remains a calibrated martingale law; early exercise on the outer branch and late
exercise on the inner branch attain three halves.

## Main results

* `strongExerciseValues_eq_singleton` computes all original-filtration calibrated exercise values.
* `least_exercise_capital` and `augmented_value` give the exact pathwise and augmented dual prices.
* `augmented_approximation` gives equivalent laws arbitrarily close to the boundary value.
* `augmented_value_not_attained` separates the equivalent-law supremum from attainment.
* `signal_recovers_value` gives a martingale-compatible revelation and exercise rule.

## References

* [A. Aksamit, S. Deng, J. Obłój and X. Tan, *Robust pricing–hedging duality for American options
  in discrete time financial markets*][AksamitDengOblojTan2019], Example 0.1 and §1.2
  (<https://arxiv.org/abs/1604.05517>).

## Tags

American exercise, information gap, static digital, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.Examples.ExerciseInformationGap

open MeasureTheory
open scoped ENNReal

/-- The first Boolean is true for the inner branch; the second is true for a positive stock. -/
abbrev State := Bool × Bool

local notation "𝓜" => (@Prod.instMeasurableSpace Bool Bool inferInstance inferInstance)

/-- Trivial information at date zero, `M` at date one, and the entire state at date two. -/
def twoStepInformation (M : MeasurableSpace State) (hM : M ≤ 𝓜) : Filtration ℕ 𝓜 where
  seq n := if n < 1 then ⊥ else if n < 2 then M else 𝓜
  mono' i j hij := by
    by_cases hi : i < 1
    · simp [hi]
    · have hj : ¬j < 1 := by omega
      by_cases hj' : j < 2
      · have hi' : i < 2 := by omega
        simp [hi, hj, hi', hj']
      · by_cases hi' : i < 2
        · simpa [hi, hj, hi', hj'] using hM
        · simp [hi, hj, hi', hj']
  le' n := by
    by_cases hn : n < 1
    · simp [hn]
    · by_cases hn' : n < 2
      · simpa [hn, hn'] using hM
      · simp [hn, hn']

/-- The stock filtration is trivial until the terminal stock distinguishes all four states. -/
def information : Filtration ℕ (inferInstance : MeasurableSpace State) :=
  twoStepInformation ⊥ bot_le

/-- At date one there is no stock information on which to base exercise. -/
theorem information_one : information 1 = ⊥ :=
  rfl

/-- The enlarged market signals just the magnitude at date one and the full state at date two. -/
def signalInformation : Filtration ℕ 𝓜 :=
  twoStepInformation (MeasurableSpace.comap (Prod.fst : State → Bool) inferInstance)
    measurable_fst.comap_le

/-- In the signal market neither the branch nor the sign is visible at date zero. -/
theorem signalInformation_zero : signalInformation 0 = ⊥ :=
  rfl

/-- Exactly the magnitude branch is known at date one. -/
theorem signalInformation_one : signalInformation 1 =
    MeasurableSpace.comap (Prod.fst : State → Bool) inferInstance :=
  rfl

/-- Discounted stock levels: zero on dates zero and one, followed by `±1` or `±2`. -/
noncomputable def stock (n : ℕ) (ω : State) : ℝ :=
  if n < 2 then 0 else (if ω.2 then 1 else -1) * (if ω.1 then 1 else 2)

/-- The only statically quoted contract is the terminal inner-branch digital. -/
noncomputable def digital (_ : Unit) (ω : State) : ℝ := if ω.1 then 1 else 0

/-- A single inner digital costs one half at inception. -/
noncomputable def quote (_ : Unit) : ℝ := 1 / 2

/-- Date-one exercise pays one; date-two exercise pays twice the inner digital. -/
noncomputable def reward (n : ℕ) (ω : State) : ℝ := if n = 1 then 1 else 2 * digital () ω

/-- The reference law is uniform on the four stock states. -/
noncomputable def physical : Measure State := Measure.ofWeights Finset.univ (fun _ ↦ 1 / 4)

noncomputable instance : IsProbabilityMeasure physical :=
  Measure.isProbabilityMeasure_ofWeights (fun _ _ ↦ by norm_num)
    (by norm_num [Fintype.sum_prod_type, Fintype.sum_bool])

private theorem integral_physical (f : State → ℝ) :
    (∫ ω, f ω ∂physical) = ∑ ω : State, (1 / 4 : ℝ) * f ω :=
  Measure.integral_ofWeights _ (fun _ _ ↦ by norm_num) f

private theorem stock_adapted (M : MeasurableSpace State) (hM : M ≤ 𝓜) (n : ℕ) :
    StronglyMeasurable[twoStepInformation M hM n] (stock n) := by
  by_cases hn : n < 2
  · have h : stock n = fun _ ↦ 0 := by
      funext ω
      simp [stock, hn]
    rw [h]
    exact stronglyMeasurable_const
  · have hn' : ¬n < 1 := by omega
    have hspace : twoStepInformation M hM n = 𝓜 := by
      change (if n < 1 then ⊥ else if n < 2 then M else 𝓜) = 𝓜
      simp [hn', hn]
    rw [hspace]
    let _ : MeasurableSpace State := 𝓜
    have hf : Measurable (stock n) := measurable_of_finite _
    exact hf.stronglyMeasurable

private theorem stock_adapted_original (n : ℕ) : StronglyMeasurable[information n] (stock n) :=
  stock_adapted ⊥ bot_le n

private theorem stock_adapted_signal (n : ℕ) : StronglyMeasurable[signalInformation n] (stock n) :=
  stock_adapted (MeasurableSpace.comap (Prod.fst : State → Bool) inferInstance)
    measurable_fst.comap_le n

private theorem holding_const {f : State → ℝ} (hf : StronglyMeasurable[information 1] f)
    (ω ω' : State) : f ω = f ω' := by
  rw [information_one] at hf
  obtain ⟨a, ha⟩ := stronglyMeasurable_bot_iff.mp hf
  rw [ha]

private theorem holding_sign_eq {f : State → ℝ} (hf : StronglyMeasurable[signalInformation 1] f)
    (b : Bool) : f (b, false) = f (b, true) := by
  have hA := hf.measurable (measurableSet_singleton (f (b, false)))
  rw [signalInformation_one] at hA
  obtain ⟨A, _, hA⟩ := MeasurableSpace.measurableSet_comap.mp hA
  have hb : (b, false) ∈ f ⁻¹' {f (b, false)} := Set.mem_singleton _
  rw [← hA] at hb
  have hbt : (b, true) ∈ f ⁻¹' {f (b, false)} := by
    rw [← hA]
    exact hb
  exact (Set.mem_singleton_iff.mp hbt).symm

private theorem transform_stock (φ : ℕ → State → ℝ) (ω : State) :
    martingaleTransform φ stock 2 ω = φ 2 ω * stock 2 ω := by
  simp [martingaleTransform_real, Finset.sum_range_succ, stock]

private theorem uniform_calibrated {J : Filtration ℕ (inferInstance : MeasurableSpace State)}
    (hS : ∀ n ≤ 2, StronglyMeasurable[J n] (stock n))
    (hsign : ∀ f : State → ℝ, StronglyMeasurable[J 1] f →
      ∀ b : Bool, f (b, false) = f (b, true)) :
    physical ∈ quoteCalibratedMartingaleMeasures J physical stock 2 digital quote := by
  refine ⟨⟨⟨inferInstance, Measure.AbsolutelyContinuous.rfl, Measure.AbsolutelyContinuous.rfl⟩, ?_⟩,
    fun k ↦ ⟨Integrable.of_finite, ?_⟩⟩
  · apply martingale_min_of_integral_tradedGainsSubmodule_eq_zero hS
    rintro g ⟨φ, hφ, _, rfl⟩
    have hs := hsign (φ 2) (hφ 1 (by omega))
    rw [integral_physical]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, transform_stock, hs]
    norm_num [stock]
  · rw [integral_physical]
    norm_num [Fintype.sum_prod_type, Fintype.sum_bool, digital, quote]

/-- The original calibrated equivalent-law set is nonempty: the uniform law is a witness. -/
theorem original_calibrated :
    physical ∈ quoteCalibratedMartingaleMeasures information physical stock 2 digital quote :=
  uniform_calibrated (fun n _ ↦ stock_adapted_original n) (fun _ hf _ ↦ holding_const hf _ _)

private theorem early_iff (z : State × Fin 2) :
    Exercise.exerciseTime z ≤ ((1 : ℕ) : WithTop ℕ) ↔ z.2 = 0 := by
  refine (Exercise.exerciseTime_le z 1).trans ?_
  rcases z with ⟨ω, d⟩
  change d.val + 1 ≤ 1 ↔ d = 0
  fin_cases d <;> decide

private theorem native_exercise_constant {τ : State → Fin 2}
    (hτ : IsStoppingTime information (fun ω ↦ Exercise.exerciseTime (ω, τ ω))) :
    τ = (fun _ ↦ 0) ∨ τ = (fun _ ↦ 1) := by
  have hA : MeasurableSet[information 1] {ω | τ ω = 0} := by
    have he : {ω : State | Exercise.exerciseTime (ω, τ ω) ≤ ((1 : ℕ) : WithTop ℕ)} =
        {ω | τ ω = 0} := Set.ext fun ω ↦ early_iff (ω, τ ω)
    exact he ▸ hτ 1
  rw [information_one, MeasurableSpace.measurableSet_bot_iff] at hA
  rcases hA with he | hu
  · right
    funext ω
    have hne : τ ω ≠ 0 := by
      intro h
      have hm : ω ∈ {ω | τ ω = 0} := h
      rw [he] at hm
      exact hm
    have h (d : Fin 2) : d ≠ 0 → d = 1 := by fin_cases d <;> decide
    exact h (τ ω) hne
  · left
    exact funext fun ω ↦ show ω ∈ {ω | τ ω = 0} from hu ▸ Set.mem_univ ω

/-- Every admissible strong exercise policy is worth one under every calibrated law. -/
theorem strongExercise_value {Q : Measure State}
    (hQ : Q ∈ quoteCalibratedMartingaleMeasures information physical stock 2 digital quote)
    {τ : State → Fin 2}
    (hτ : IsStoppingTime information (fun ω ↦ Exercise.exerciseTime (ω, τ ω))) :
    (∫ ω, Exercise.terminalPayoff reward (ω, τ ω) ∂Q) = 1 := by
  have := hQ.1.isProb
  rcases native_exercise_constant hτ with rfl | rfl
  · change (∫ _ : State, (1 : ℝ) ∂Q) = 1
    simp
  · change (∫ ω, (2 : ℝ) * digital () ω ∂Q) = 1
    rw [integral_const_mul, (hQ.2 ()).2]
    norm_num [quote]

/-- Expectations attainable on the original filtration by a calibrated law and a strong rule. -/
def strongExerciseValues : Set ℝ :=
  {v | ∃ Q ∈ quoteCalibratedMartingaleMeasures information physical stock 2 digital quote,
    ∃ τ : State → Fin 2, IsStoppingTime information (fun ω ↦ Exercise.exerciseTime (ω, τ ω)) ∧
      (∫ ω, Exercise.terminalPayoff reward (ω, τ ω) ∂Q) = v}

/-- The original market has maximum exercise value one, with no larger strong value. -/
theorem strongExerciseValues_eq_singleton : strongExerciseValues = {1} := by
  ext v
  constructor
  · rintro ⟨Q, hQ, τ, hτ, rfl⟩
    exact Set.mem_singleton_iff.mpr (strongExercise_value hQ hτ)
  · intro hv
    rcases Set.mem_singleton_iff.mp hv with rfl
    have hτ : IsStoppingTime information (fun ω : State ↦ Exercise.exerciseTime (ω, (0 : Fin 2))) :=
      isStoppingTime_const information 1
    exact ⟨physical, original_calibrated, fun _ ↦ 0, hτ,
      strongExercise_value original_calibrated hτ⟩

/-- Wait until date two on inner states and exercise at date one on outer states. -/
def signalExercise (ω : State) : Fin 2 := if ω.1 then 1 else 0

/-- The branch rule is a stopping time once the magnitude is revealed at date one. -/
theorem signalExercise_isStoppingTime :
    IsStoppingTime signalInformation (fun ω ↦ Exercise.exerciseTime (ω, signalExercise ω)) := by
  intro n
  by_cases h0 : n = 0
  · subst n
    have he : {ω : State | Exercise.exerciseTime (ω, signalExercise ω) ≤ (0 : WithTop ℕ)} =
        ∅ := by
      ext ω
      change Exercise.exerciseTime (ω, signalExercise ω) ≤ ((0 : ℕ) : WithTop ℕ) ↔ False
      refine (Exercise.exerciseTime_le (ω, signalExercise ω) 0).trans ?_
      change (signalExercise ω).val + 1 ≤ 0 ↔ False
      simp
    exact he.symm ▸ @MeasurableSet.empty State (signalInformation 0)
  · by_cases h1 : n = 1
    · subst n
      rw [signalInformation_one]
      refine ⟨{false}, measurableSet_singleton _, ?_⟩
      ext ω
      change ω.1 = false ↔ Exercise.exerciseTime (ω, signalExercise ω) ≤ ((1 : ℕ) : WithTop ℕ)
      refine Iff.trans ?_ (early_iff (ω, signalExercise ω)).symm
      cases h : ω.1 <;> simp [signalExercise, h]
    · have he : {ω : State | Exercise.exerciseTime (ω, signalExercise ω) ≤ (n : WithTop ℕ)} =
          Set.univ := by
        ext ω
        change Exercise.exerciseTime (ω, signalExercise ω) ≤ (n : WithTop ℕ) ↔ True
        refine (Exercise.exerciseTime_le (ω, signalExercise ω) n).trans ?_
        change (signalExercise ω).val + 1 ≤ n ↔ True
        exact iff_true_intro ((signalExercise ω).isLt.trans_le (by omega))
      exact he.symm ▸ @MeasurableSet.univ State (signalInformation n)

/-- The date-one revelation is martingale-compatible: opposite signs have equal mass within
each magnitude branch, and the digital quote remains calibrated. The rule then attains `3/2`. -/
theorem signal_recovers_value :
    physical ∈ quoteCalibratedMartingaleMeasures signalInformation physical stock 2 digital quote ∧
      IsStoppingTime signalInformation (fun ω ↦ Exercise.exerciseTime (ω, signalExercise ω)) ∧
      (∫ ω, Exercise.terminalPayoff reward (ω, signalExercise ω) ∂physical) = 3 / 2 := by
  refine ⟨uniform_calibrated (fun n _ ↦ stock_adapted_signal n) (fun _ hf ↦ holding_sign_eq hf),
    signalExercise_isStoppingTime, ?_⟩
  rw [integral_physical]
  norm_num [Fintype.sum_prod_type, Fintype.sum_bool, Exercise.terminalPayoff, signalExercise,
    reward, digital]

section Augmented

/-- The eight state/date pairs for the canonical exercise augmentation. -/
abbrev AugmentedState := State × Fin 2

/-- Each wrong date has mass `ε` per stock state; the signal-selected date has remaining
mass `1/4 - ε`. The induced stock marginal stays uniform, and neither date reveals the sign. -/
noncomputable def augmentedWeight (ε : ℝ) (z : AugmentedState) : ℝ :=
  if z.2 = signalExercise z.1 then 1 / 4 - ε else ε

private theorem weight_nonneg {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 4) (z : AugmentedState) :
    0 ≤ augmentedWeight ε z := by
  unfold augmentedWeight
  split_ifs <;> linarith

private theorem weight_pos {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 4) (z : AugmentedState) :
    0 < augmentedWeight ε z := by
  unfold augmentedWeight
  split_ifs <;> linarith

private theorem weight_sum (ε : ℝ) : (∑ z : AugmentedState, augmentedWeight ε z) = 1 := by
  norm_num [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_two, augmentedWeight,
    signalExercise]
  ring

/-- Full-support reference law, independent and uniform on stock states and exercise dates. -/
noncomputable def augmentedReference : Measure AugmentedState :=
  Measure.ofWeights Finset.univ (augmentedWeight (1 / 8))

noncomputable instance : IsProbabilityMeasure augmentedReference :=
  Measure.isProbabilityMeasure_ofWeights (fun z _ ↦ weight_nonneg (by norm_num) (by norm_num) z)
    (weight_sum _)

/-- Every state/date pair has positive reference mass. -/
theorem augmentedReference_fullSupport (z : AugmentedState) : 0 < augmentedReference {z} := by
  rw [augmentedReference, Measure.ofWeights_singleton, ENNReal.ofReal_pos]
  exact weight_pos (by norm_num) (by norm_num) z

local notation "𝓖" => Exercise.filtration 2 information
local notation "S̄" => ((fun n ↦ Exercise.lift (stock n)) : ℕ → AugmentedState → ℝ)
local notation "H̄" => ((fun k ↦ Exercise.lift (digital k)) : Unit → AugmentedState → ℝ)
local notation "Y" => (Exercise.terminalPayoff reward : AugmentedState → ℝ)

private theorem transform_augmented (φ : ℕ → AugmentedState → ℝ) (z : AugmentedState) :
    martingaleTransform φ S̄ 2 z = φ 2 z * stock 2 z.1 := by
  simp [martingaleTransform_real, Finset.sum_range_succ, Exercise.lift, stock]

private theorem augmented_pricingWeights {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 4) :
    augmentedWeight ε ∈ pricingProbVectorsForGains (quotedGainsSubmodule 𝓖 S̄ 2 H̄ quote) := by
  refine ⟨weight_nonneg h0 h1, weight_sum ε, ?_⟩
  intro g hg
  obtain ⟨φ, θ, hφ, _, rfl⟩ := mem_quotedGainsSubmodule_iff.mp hg
  have hs (b : Bool) (d : Fin 2) : φ 2 ((b, false), d) = φ 2 ((b, true), d) :=
    holding_const ((Exercise.stronglyMeasurable_iff.mp (hφ 1 (by omega))).1 d) _ _
  have hstatic (ω : State) :
      (∑ k ∈ θ.support, θ k * (digital k ω - quote k)) =
          (∑ k ∈ θ.support, θ k) * (digital () ω - quote ()) := by
    rw [Finset.sum_mul]
  simp only [transform_augmented, Exercise.lift]
  simp_rw [hstatic]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_two, hs]
  norm_num [augmentedWeight, signalExercise, stock, digital, quote]; ring

private theorem weighted_reward (ε : ℝ) :
    (∑ z : AugmentedState, augmentedWeight ε z * Y z) = 3 / 2 - 4 * ε := by
  norm_num [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_two, augmentedWeight,
    signalExercise, Exercise.terminalPayoff, reward, digital]
  ring

/-- Positive weights on the eight pairs give equivalent calibrated laws with values
`3/2 - 4ε`, approaching the boundary value as `ε` decreases to zero. -/
theorem augmented_approximation {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 4) :
    ∃ Q ∈ quoteCalibratedMartingaleMeasures 𝓖 augmentedReference S̄ 2 H̄ quote,
      (∫ z, Y z ∂Q) = 3 / 2 - 4 * ε := by
  have hS (n : ℕ) (_ : n ≤ 2) : StronglyMeasurable[𝓖 n] (S̄ n) :=
    Exercise.stronglyMeasurable_lift (T := 2) (stock_adapted_original n)
  obtain ⟨Q, hQ, hmass⟩ := exists_quoteCalibratedMartingaleMeasures_of_pricingProbVector
    (𝓕 := 𝓖) (P := augmentedReference) (S := S̄) (T := 2) (H := H̄) (p := quote)
    hS augmentedReference_fullSupport (augmented_pricingWeights h0.le h1.le) (weight_pos h0 h1)
  have := hQ.1.isProb
  refine ⟨Q, hQ, ?_⟩
  rw [integral_fintype Integrable.of_finite]
  simp only [smul_eq_mul, hmass, weighted_reward]

/-- With initial capital `3/2`, pay `1/2` for one inner digital and retain `1` in cash.
This portfolio, with no stock holdings, superhedges both exercise dates. -/
theorem cash_and_digital_hedges (z : AugmentedState) :
    Y z ≤ (3 / 2 : ℝ) + (H̄ () z - quote ()) := by
  rcases z with ⟨⟨b, s⟩, d⟩
  cases b <;> fin_cases d <;>
    norm_num [Exercise.lift, Exercise.terminalPayoff, reward, digital, quote]

/-- Every exercise-contingent hedge costs at least `3/2`: average the hedging inequalities
on the two symmetric pairs selected by the signal rule. The boundary weights price all
admissible gains at zero. -/
theorem le_exercise_hedge_capital {x : ℝ}
    (hx : Exercise.IsSuperhedge 2 information stock digital quote reward x) : 3 / 2 ≤ x := by
  obtain ⟨g, hg, hpay⟩ := Exercise.isSuperhedge_iff.mp hx
  simpa only [weighted_reward, mul_zero, sub_zero] using
    gainPricing_le_capital (augmented_pricingWeights (ε := 0) (by norm_num) (by norm_num)) hg hpay

/-- The pathwise cash capital is attained and equals `3/2`. -/
theorem least_exercise_capital :
    IsLeast {x | Exercise.IsSuperhedge 2 information stock digital quote reward x} (3 / 2) :=
  ⟨Exercise.isSuperhedge_iff.mpr ⟨_, quote_sub_price_mem_quotedGainsSubmodule (),
    cash_and_digital_hedges⟩, fun _ ↦ le_exercise_hedge_capital⟩

/-- On the canonical augmentation the equivalent-law supremum recovers the exercise capital. -/
theorem augmented_value :
    IsLUB ((fun Q ↦ ∫ z, Y z ∂Q) ''
      quoteCalibratedMartingaleMeasures 𝓖 augmentedReference S̄ 2 H̄ quote) (3 / 2) := by
  obtain ⟨Q, hQ, _⟩ := augmented_approximation (ε := 1 / 8) (by norm_num) (by norm_num)
  have hleast := Exercise.isLeast_superhedgingCapital augmentedReference_fullSupport hQ reward
  have hprice := hleast.unique least_exercise_capital
  simpa only [hprice] using
    Exercise.superhedgingPrice_isLUB augmentedReference_fullSupport hQ reward

/-- A full-support law must assign positive mass to an exercise date at which the cash/digital
hedge is strictly above the reward; equality in the dual is possible only at the boundary. -/
theorem augmented_value_not_attained {Q : Measure AugmentedState}
    (hQ : Q ∈ quoteCalibratedMartingaleMeasures 𝓖 augmentedReference S̄ 2 H̄ quote) :
    (∫ z, Y z ∂Q) < 3 / 2 := by
  have := hQ.1.isProb
  let W (z : AugmentedState) : ℝ := 3 / 2 + (H̄ () z - quote ())
  have hW : (∫ z, W z ∂Q) = 3 / 2 := by
    change (∫ z, (3 / 2 : ℝ) + (H̄ () z - quote ()) ∂Q) = _
    rw [integral_add (integrable_const _) Integrable.of_finite,
      integral_sub Integrable.of_finite (integrable_const _), (hQ.2 ()).2,
      integral_const, integral_const, probReal_univ, one_smul, one_smul, sub_self, add_zero]
  rw [← hW, integral_fintype Integrable.of_finite, integral_fintype Integrable.of_finite]
  simp only [smul_eq_mul]
  refine Finset.sum_lt_sum (fun z _ ↦ mul_le_mul_of_nonneg_left (cash_and_digital_hedges z)
    measureReal_nonneg) ⟨((true, false), 0), Finset.mem_univ _, ?_⟩
  apply mul_lt_mul_of_pos_left _ (hQ.1.positive_state_weights augmentedReference_fullSupport _)
  norm_num [W, Exercise.lift, Exercise.terminalPayoff, reward, digital, quote]

end Augmented

end MathFinLib.Examples.ExerciseInformationGap
