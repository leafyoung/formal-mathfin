/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib
public import MathFinLibExamples.Applications.FairCoin

/-!
# A two-period scenario family that violates the tower

One scenario raises the first-heads probability to `3/4`
but leaves the second coin fair. The other leaves the first coin fair but raises the chance of
heads after heads to `7/8`. Their closed convex hull prices the both-heads digital at no more
than `7/16`, while the recursive evaluation prices it at no less than `21/32`.

## Main results

* `tower_strict`: the direct upper risk is strictly smaller than the recursive risk.
* `not_mStable`: this closed convex segment of equivalent probability densities is not m-stable.
* `unrestrictedScenarios_stable`: removing the coupling and allowing all probability densities
  gives a stable family containing both original priors.
* `upper_call_price`: a one-date stock market admits both endpoint pricing laws. The upper
  conditional price of a call delivering the same digital loss is exactly `7/16` at issue.

## References

* [F. Delbaen, *The Structure of m-Stable Sets*][Delbaen2006].

## Tags

coherent risk, time consistency, two-coin filtration, m-stability, MSC 91G70
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

namespace MathFinLib.Examples.DynamicRiskPasting

open ScenarioDensities Contracts

/-- The two successive coin outcomes. -/
abbrev State := Bool × Bool

/-- The independent fair-coin reference law. -/
noncomputable def law : Measure State := FairCoin.law.prod FairCoin.law

instance : IsProbabilityMeasure law := by unfold law; infer_instance

/-- The first coin is known at date one; both are known at date two. -/
def information : Filtration ℕ (inferInstance : MeasurableSpace State) where
  seq
    | 0 => ⊥
    | 1 => MeasurableSpace.comap Prod.fst inferInstance
    | _ + 2 => inferInstance
  mono' := monotone_nat_of_le_succ fun
    | 0 => bot_le
    | 1 => measurable_fst.comap_le
    | _ + 2 => le_rfl
  le'
    | 0 => bot_le
    | 1 => measurable_fst.comap_le
    | _ + 2 => le_rfl

/-- A unit liability if both coins are heads. -/
def loss (ω : State) : ℝ := if ω.1 && ω.2 then 1 else 0

private theorem law_real_singleton (ω : State) : law.real {ω} = 1 / 4 := by
  rw [show {ω} = ({ω.1} : Set Bool) ×ˢ {ω.2} from by cases ω; simp, law, measureReal_prod_prod]
  norm_num [FairCoin.real_singleton]

private theorem law_integral (f : State → ℝ) :
    ∫ ω, f ω ∂law = f (true, true) / 4 + f (true, false) / 4 +
      f (false, true) / 4 + f (false, false) / 4 := by
  rw [integral_fintype Integrable.of_finite]
  simp only [law_real_singleton, smul_eq_mul, Fintype.sum_prod_type, Fintype.sum_bool]
  ring

/-- `false` tilts the first toss; `true` tilts the second toss only after heads. -/
noncomputable def weight (kind : Bool) (ω : State) : ℝ :=
  if kind then
    if ω.1 then (if ω.2 then 7 / 4 else 1 / 4) else 1
  else if ω.1 then 3 / 2 else 1 / 2

/-- One of the two scenario weights, viewed as an `L¹` density. -/
noncomputable def density (kind : Bool) : Lp ℝ 1 law :=
  (Integrable.of_finite : Integrable (weight kind) law).toL1 _

private theorem density_ae (kind : Bool) : (density kind : State → ℝ) =ᵐ[law] weight kind :=
  Integrable.coeFn_toL1 _

private theorem density_pos (kind : Bool) : ∀ᵐ ω ∂law, 0 < density kind ω := by
  filter_upwards [density_ae kind] with ω h
  rw [h]
  rcases ω with ⟨i, j⟩
  cases kind <;> cases i <;> cases j <;> norm_num [weight]

private theorem density_nonneg (kind : Bool) : 0 ≤ density kind :=
  (Lp.coeFn_nonneg _).mp ((density_pos kind).mono fun _ h ↦ h.le)

private theorem density_mass (kind : Bool) : (∫ ω, density kind ω ∂law) = 1 := by
  rw [integral_congr_ae (density_ae kind), law_integral]
  cases kind <;> norm_num [weight]

private theorem integral_density (kind : Bool) (f : State → ℝ) :
    ∫ ω, f ω ∂densityLaw (density kind) = ∫ ω, weight kind ω * f ω ∂law := by
  have h := setIntegral_densityLaw (density_nonneg kind) f MeasurableSet.univ
  simp only [setIntegral_univ] at h
  refine h.trans (integral_congr_ae ((density_ae kind).mono fun ω e ↦ ?_))
  change density kind ω * f ω = weight kind ω * f ω
  rw [e]

private theorem density_mix_ae (a b : ℝ) :
    ((a • density false + b • density true : Lp ℝ 1 law) : State → ℝ) =ᵐ[law]
      fun ω ↦ a * density false ω + b * density true ω := by
  filter_upwards [Lp.coeFn_add (a • density false) (b • density true),
    Lp.coeFn_smul a (density false), Lp.coeFn_smul b (density true)] with ω e e₁ e₂
  rw [e, Pi.add_apply, e₁, e₂] <;> rfl

/-- A closed segment of probabilities: uncertainty about the first and second coin is coupled. -/
noncomputable def scenarios : ScenarioDensities law where
  carrier := segment ℝ (density false) (density true)
  nonneg := by
    rintro _ ⟨a, b, ha, hb, _, rfl⟩
    apply (Lp.coeFn_nonneg _).mp
    filter_upwards [density_mix_ae a b, density_pos false, density_pos true] with ω e h₁ h₂
    rw [e]
    exact add_nonneg (mul_nonneg ha h₁.le) (mul_nonneg hb h₂.le)
  integral_eq_one := by
    rintro _ ⟨a, b, _, _, hab, rfl⟩
    rw [integral_congr_ae (density_mix_ae a b), integral_add ((L1.integrable_coeFn _).const_mul a)
      ((L1.integrable_coeFn _).const_mul b), integral_const_mul, integral_const_mul,
      density_mass, density_mass, mul_one, mul_one, hab]
  exists_positive := by
    exact ⟨density false, left_mem_segment ℝ _ _, density_pos false⟩

theorem scenarios_convex : Convex ℝ scenarios.carrier :=
  convex_segment (𝕜 := ℝ) (density false) (density true)

theorem scenarios_closed : IsClosed scenarios.carrier := by
  change IsClosed (segment ℝ (density false) (density true))
  rw [segment_eq_image]
  exact (isCompact_Icc.image (by fun_prop)).isClosed

private theorem density_false_mem : density false ∈ scenarios.carrier :=
  left_mem_segment ℝ (density false) (density true)

private theorem density_true_mem : density true ∈ scenarios.carrier :=
  right_mem_segment ℝ (density false) (density true)

/-- The both-heads digital is a bounded loss. -/
theorem loss_bounded : MemLp loss ∞ law := by
  refine memLp_top_of_bound (measurable_of_finite _).aestronglyMeasurable 1 (ae_of_all _ ?_)
  rintro ⟨i, j⟩
  cases i <;> cases j <;> norm_num [loss]

private theorem integral_loss_eq (kind : Bool) :
    (∫ ω, loss ω ∂densityLaw (density kind)) = if kind then 7 / 16 else 3 / 8 := by
  rw [integral_density, law_integral]
  cases kind <;> norm_num [loss, weight]

private theorem integral_loss_le {u : Lp ℝ 1 law} (hu : u ∈ scenarios.carrier) :
    ∫ ω, loss ω ∂densityLaw u ≤ 7 / 16 := by
  let X := loss_bounded.toLp loss
  let F := Lp.integralPairing law X
  have eq (x : Lp ℝ 1 law) (hx : 0 ≤ x) : F x = ∫ ω, loss ω ∂densityLaw x :=
    (KrepsYan.integral_withDensity_eq_pairing hx X).symm.trans
      (integral_congr_ae ((withDensity_absolutelyContinuous _ _).ae_le loss_bounded.coeFn_toLp))
  have h₀ : F (density false) = 3 / 8 :=
    (eq _ (density_nonneg false)).trans (integral_loss_eq false)
  have h₁ : F (density true) = 7 / 16 :=
    (eq _ (density_nonneg true)).trans (integral_loss_eq true)
  rw [← eq _ (scenarios.nonneg u hu)]
  obtain ⟨a, b, ha, _, hab, rfl⟩ := hu
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, h₀, h₁]
  linarith

private noncomputable def continuation (ω : State) : ℝ := if ω.1 then 7 / 8 else 0

private theorem continuation_measurable : StronglyMeasurable[information 1] continuation := by
  change StronglyMeasurable[MeasurableSpace.comap (Prod.fst : State → Bool) inferInstance]
    ((fun b : Bool ↦ if b then (7 / 8 : ℝ) else 0) ∘ Prod.fst)
  exact (measurable_of_finite _).stronglyMeasurable.comp_measurable (Measurable.of_comap_le le_rfl)

private theorem continuation_eq :
    (densityLaw (density true))[loss | information 1] =ᵐ[law] continuation := by
  classical
  have := isProbabilityMeasure_densityLaw (density_nonneg true) (density_mass true)
  apply ((scenarios.isEquivProbMeasure_densityLaw_iff density_true_mem).2
    (density_pos true)).ac'.ae_eq
  refine (ae_eq_condExp_of_forall_setIntegral_eq (information.le 1) Integrable.of_finite
    (fun _ _ _ ↦ Integrable.of_finite.integrableOn) (fun B hB _ ↦ ?_)
    continuation_measurable.aestronglyMeasurable).symm
  have hBm := information.le 1 _ hB
  have he (f : State → ℝ) : ∫ ω in B, f ω ∂densityLaw (density true) =
      ∫ ω, B.indicator f ω ∂densityLaw (density true) := (integral_indicator hBm).symm
  rw [he continuation, he loss, integral_density, integral_density, law_integral, law_integral]
  change MeasurableSet[MeasurableSpace.comap (Prod.fst : State → Bool) inferInstance] B at hB
  obtain ⟨S, _, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hB
  by_cases h₁ : true ∈ S <;> by_cases h₀ : false ∈ S <;>
    norm_num [Set.mem_preimage, h₀, h₁, continuation, weight, loss]

/-- Even though both priors have full support, updating first and then taking upper risk is
strictly more expensive than direct upper risk: the respective bounds are `21/32` and `7/16`. -/
theorem tower_strict : ∀ᵐ ω ∂law,
    scenarios.conditionalRisk (information.le 0) loss_bounded ω <
      scenarios.conditionalRisk (information.le 0)
        (scenarios.memLp_conditionalRisk (information.le 1) loss_bounded) ω := by
  let v := scenarios.conditionalRisk (information.le 1) loss_bounded
  have hv := scenarios.memLp_conditionalRisk (information.le 1) loss_bounded
  have h₀ : information 0 = ⊥ := rfl
  have hupper : scenarios.conditionalRisk (information.le 0) loss_bounded ≤ᵐ[law]
      fun _ ↦ 7 / 16 := by
    refine (scenarios.isEssSup_conditionalRisk (information.le 0) loss_bounded).least
      _ measurable_const.aemeasurable ?_
    rintro _ ⟨u, ⟨hu, _⟩, rfl⟩
    have := isProbabilityMeasure_densityLaw (scenarios.nonneg u hu) (scenarios.integral_eq_one u hu)
    change (densityLaw u)[loss | information 0] ≤ᵐ[law] fun _ ↦ 7 / 16
    rw [h₀, condExp_bot]
    exact ae_of_all _ fun _ ↦ integral_loss_le hu
  have hcont : continuation ≤ᵐ[law] v := continuation_eq.symm.le.trans
    ((scenarios.isEssSup_conditionalRisk (information.le 1) loss_bounded).le _
      ⟨density true, ⟨density_true_mem, density_pos true⟩, rfl⟩)
  have := isProbabilityMeasure_densityLaw (density_nonneg false) (density_mass false)
  have hmean : 21 / 32 ≤ ∫ ω, v ω ∂densityLaw (density false) := by
    have hcalc : (∫ ω, continuation ω ∂densityLaw (density false)) = 21 / 32 := by
      rw [integral_density, law_integral]
      norm_num [continuation, weight]
    rw [← hcalc]
    exact integral_mono_ae Integrable.of_finite Integrable.of_finite
      (((scenarios.isEquivProbMeasure_densityLaw_iff density_false_mem).2
        (density_pos false)).ac.ae_le hcont)
  have hlower := (scenarios.isEssSup_conditionalRisk (information.le 0) hv).le _
    ⟨density false, ⟨density_false_mem, density_pos false⟩, rfl⟩
  change (densityLaw (density false))[v | information 0] ≤ᵐ[law]
    scenarios.conditionalRisk (information.le 0) hv at hlower
  have heq : (densityLaw (density false))[v | information 0] =
      fun _ ↦ ∫ ω, v ω ∂densityLaw (density false) := by rw [h₀, condExp_bot]
  rw [heq] at hlower
  filter_upwards [hupper, hlower] with ω h₁ h₂
  exact h₁.trans_lt ((by norm_num : (7 : ℝ) / 16 < 21 / 32).trans_le (hmean.trans h₂))

/-- The segment is not m-stable: if it were, its two evaluations would satisfy the tower. -/
theorem not_mStable : ¬ scenarios.IsMStable information 2 := by
  intro hs
  have he := conditionalRisk_tower hs (s := 0) (t := 1) (by decide) (by decide) loss_bounded
  obtain ⟨ω, h₁, h₂⟩ := (tower_strict.and he).exists
  exact h₁.ne h₂.symm

/-- Allow every probability density on the same two-coin space, rather than enforcing the coupling
between the two priors. -/
noncomputable def unrestrictedScenarios : ScenarioDensities law where
  carrier := {z | 0 ≤ z ∧ (∫ ω, z ω ∂law) = 1}
  nonneg _ hz := hz.1
  integral_eq_one _ hz := hz.2
  exists_positive := by
    exact ⟨density false, ⟨density_nonneg false, density_mass false⟩, density_pos false⟩

/-- All densities form a stable family for this filtration, containing two distinct positive
scenarios from the original segment. -/
theorem unrestrictedScenarios_stable :
    unrestrictedScenarios.IsMStable information 2 ∧
      ∃ z ∈ unrestrictedScenarios.carrier, ∃ w ∈ unrestrictedScenarios.carrier, z ≠ w := by
  constructor
  · intro t _ z hz w hw hp A hA
    obtain ⟨u, hu, h₁, h₂⟩ := exists_splice (information.le t) hA hz.1 hz.2 hp hw.2
    exact ⟨u, ⟨h₁, h₂⟩, hu⟩
  · refine ⟨density false, ⟨density_nonneg false, density_mass false⟩,
      density true, ⟨density_nonneg true, density_mass true⟩, ?_⟩
    intro h
    have hz := integral_loss_eq false
    rw [h, integral_loss_eq true] at hz
    norm_num at hz

/-- A terminal stock with the same mean under both scenarios. A call struck at four pays
one only in the both-heads state. -/
def terminalStock (ω : State) : ℝ := if ω.1 then (if ω.2 then 5 else 1) else 0

/-- Before date two the one-date stock market has trivial information and zero rates. -/
noncomputable def market : Market Unit State :=
  Market.oneDate law (X := terminalStock) Measurable.of_discrete (9 / 4) 0 2

/-- Each endpoint scenario prices the same stock up to maturity. -/
theorem endpoint_prices_market (kind : Bool) :
    market.IsPricingMeasure 2 (densityLaw (density kind)) := by
  have hp := (scenarios.isEquivProbMeasure_densityLaw_iff
    (show density kind ∈ scenarios.carrier by
      cases kind
      · exact density_false_mem
      · exact density_true_mem)).2 (density_pos kind)
  let _ := hp.isProb
  refine Market.isPricingMeasure_oneDate hp.ac hp.ac' Integrable.of_finite ?_
  rw [integral_density, law_integral]
  cases kind <;> norm_num [terminalStock, weight]

private theorem call_pv_eq : market.cashflowPV (europeanCall 4 2) = loss := by
  funext ω
  have ha : market.asset () 2 ω = terminalStock ω :=
    Market.asset_oneDate_self law Measurable.of_discrete (9 / 4) 0 2 ω
  have hd : market.deflator 2 ω = 1 := by
    unfold market
    rw [Market.deflator_oneDate]
    norm_num
  rcases ω with ⟨i, j⟩
  cases i <;> cases j <;>
    norm_num [Market.cashflowPV, europeanCall, Contract.pathPV_pay, europeanCallPayoff, Payoff.eval,
      scenarioAt, ha, hd, terminalStock, loss, max_def]

/-- The deflated call payoff is bounded. -/
theorem call_bounded : MemLp (market.cashflowPV (europeanCall 4 2)) ∞ law := by
  rw [call_pv_eq]
  exact loss_bounded

/-- Direct upper valuation of the listed call is `7/16` at issue, not the recursive upper
risk of the same liability on the richer two-coin filtration. -/
theorem upper_call_price : scenarios.conditionalRisk (market.𝓕.le 0) call_bounded
    =ᵐ[law] fun _ ↦ 7 / 16 := by
  have h₀ : market.𝓕 0 = ⊥ := Market.dateFiltration_of_lt (by norm_num : (0 : ℝ≥0) < 2)
  have hprice {z : Lp ℝ 1 law} (hz : z ∈ scenarios.carrier) :
      (fun ω ↦ market.deflator 0 ω * market.priceAt (densityLaw z) 0 (europeanCall 4 2) ω) =
        fun _ ↦ ∫ ω, loss ω ∂densityLaw z := by
    let _ := isProbabilityMeasure_densityLaw (scenarios.nonneg z hz)
      (scenarios.integral_eq_one z hz)
    funext ω
    rw [Market.deflator_mul_priceAt]
    change (densityLaw z)[market.cashflowPV (europeanCall 4 2) | market.𝓕 0] ω = _
    rw [call_pv_eq, h₀, condExp_bot]
  have h := Market.isEssSup_scenario_priceAt market scenarios 0 (europeanCall 4 2) call_bounded
  refine Filter.EventuallyLE.antisymm (h.least _ measurable_const.aemeasurable ?_) ?_
  · rintro _ ⟨z, ⟨hz, _⟩, rfl⟩
    change (fun ω ↦ market.deflator 0 ω * market.priceAt (densityLaw z) 0
      (europeanCall 4 2) ω) ≤ᵐ[law] _
    rw [hprice hz]
    exact .of_forall fun _ ↦ integral_loss_le hz
  · have hb := h.le _ ⟨density true, ⟨density_true_mem, density_pos true⟩, rfl⟩
    change (fun ω ↦ market.deflator 0 ω * market.priceAt (densityLaw (density true)) 0
      (europeanCall 4 2) ω) ≤ᵐ[law] _ at hb
    rw [hprice density_true_mem, integral_loss_eq true] at hb
    exact hb

end MathFinLib.Examples.DynamicRiskPasting
