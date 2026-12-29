/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.RobustAmericanPrice
public import MathFinLib.Pricing.AmericanSuperhedge

/-!
# From a robust Snell envelope to a trading strategy

When the completed family is exactly the market's local pricing laws, the càdlàg envelope of a
right-continuous, bounded-below claim has an optional decomposition in the traded assets.
With deterministic initial information, this produces an admissible hedge at the robust value.

## Main results

* `Market.robustAmericanPrice_isLeast_admissible_hedge`: an attained minimum over admissible gains
  in a continuous-price market with the stated agreement between the filtrations and laws.

## References

* [D. Kramkov, *Optional decomposition of supermartingales*][Kramkov1996]

## Tags

American claim, superhedging, Snell envelope, optional decomposition, MSC 91G20
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set MathFinLib.Contracts
open scoped NNReal ENNReal MeasureTheory.Filtration

namespace MathFinLib

variable {Ω : Type*} {m : MeasurableSpace Ω} {F : Filtration ℝ≥0 m} {T : ℝ≥0}
  {Q : Measure[m] Ω} {V : ℝ≥0 → Ω → ℝ}

/-- A strong supermartingale with adapted values, frozen at the horizon, is an ordinary
supermartingale on the half-line. -/
theorem IsStrongSupermartingale.supermartingale_min [IsFiniteMeasure Q]
    (hV : IsStrongSupermartingale F T V Q) (ha : StronglyAdapted F V) :
    Supermartingale (fun t ↦ V (min t T)) F Q := by
  have hi (t : ℝ≥0) := (hV _ (const_mem_stoppingTimes F zero_le (min_le_right t T))).1
  refine supermartingale_of_setIntegral_le
    (fun t ↦ (ha _).mono (F.mono (min_le_left t T))) hi ?_
  intro s t hst E hE
  rcases le_total T s with hTs | hsT
  · rw [min_eq_right hTs, min_eq_right (hTs.trans hst)]
  · rw [min_eq_left hsT]
    have hτ := const_mem_stoppingTimes F zero_le (min_le_right t T)
    have hσ := const_mem_stoppingTimes F zero_le hsT
    have he : Q[V (min t T) | F s] ≤ᵐ[Q] V s := by
      simpa only [IsStoppingTime.measurableSpace_const] using
        (hV _ hτ).2 _ hσ (fun _ ↦ le_min hst hsT)
    rw [← setIntegral_condExp (F.le s) (hi t) hE]
    exact integral_mono_ae integrable_condExp.integrableOn
      ((hV _ hσ).1.integrableOn) (ae_restrict_of_ae he)

variable {ι : Type*} [Fintype ι] [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
  {𝓕 : Filtration ℝ≥0 mΩ}

/-- If the market uses the right-continuous family completion and its local pricing laws are
exactly the completed family, the robust value is the minimum capital of an admissible hedge.
The exercise stream has a deterministic floor, and measurable initial values are almost surely
constant. The raw standard Borel space is used for aggregation, and trading uses its completion. -/
theorem Market.robustAmericanPrice_isLeast_admissible_hedge (M : ConditionalLaws 𝓕)
    (hne : M.laws.Nonempty) (h𝓕 : ∀ t, @MeasurableSpace.CountablyGenerated Ω (𝓕 t)) :
    let laws := M.laws
    let F := M.completedFiltration₊
    let pricingLaws := completedFamily laws
    let reward := M.IsReward T
    let value := M.value T
    letI : MeasurableSpace Ω := familyCompletion laws
    ∀ (A : Market ι Ω) [IsProbabilityMeasure A.P] [A.𝓕.IsComplete A.P]
      (_ : A.𝓕 = F) (_ : A.localPricingLaws T = pricingLaws)
      (_ : ∀ i ω, ContinuousOn (fun t ↦ A.deflated i t ω) (Icc 0 T))
      (_ : ∀ f : Ω → ℝ, StronglyMeasurable[A.𝓕 0] f → ∃ x, f =ᵐ[A.P] fun _ ↦ x)
      {g : ℝ≥0 → Payoff ι} (_ : reward (A.exerciseValue g))
      (_ : ∀ Q ∈ laws, ∀ᵐ ω ∂Q, ∀ t < T,
        ContinuousWithinAt (fun u ↦ A.exerciseValue g u ω) (Ioi t) t)
      {b : ℝ} (_ : ∀ᵐ ω ∂A.P, ∀ t ≤ T, b ≤ A.exerciseValue g t ω),
      IsLeast {x : ℝ | ∃ a Y, IsAdmissibleIntegral A.𝓕 A.P (A.priceGain T) T a Y ∧
        ∀ᵐ ω ∂A.P, ∀ t ≤ T, A.exerciseValue g t ω ≤ x + Y t ω} (value (A.exerciseValue g)) := by
  let laws := M.laws
  let envelope := M.envelope T
  let rightValue := M.rightValue T
  let value := M.value T
  let extendLaw := fun (Q : Measure Ω) (hq : Q ∈ laws) ↦ M.completedLaw hq
  have hl := le_familyCompletion laws
  have hvCad {ξ : ℝ≥0 → Ω → ℝ} (ω : Ω) : IsCadlag (rightValue ξ · ω) :=
    M.isCadlag_rightValue ω
  have haE {ξ : ℝ≥0 → Ω → ℝ} (hg : M.IsReward T ξ) :=
    M.adapted_rightValue h𝓕 hg
  have heE {ξ : ℝ≥0 → Ω → ℝ} (hg : M.IsReward T ξ) {Q : Measure Ω} (hq : Q ∈ laws)
      (hr : ∀ᵐ ω ∂Q, ∀ t < T, ContinuousWithinAt (ξ · ω) (Ioi t) t) :
      ∀ᵐ ω ∂Q, ∀ t ≤ T, envelope ξ t ω = rightValue ξ t ω :=
    M.ae_envelope_eq_rightValue h𝓕 hg hq hr
  have hsE {ξ : ℝ≥0 → Ω → ℝ} (hg : M.IsReward T ξ) {Q : Measure Ω} (hq : Q ∈ laws) :=
    M.isStrongSupermartingale_envelope h𝓕 hg hq
  have hsc {Q : Measure Ω} (hq : Q ∈ laws) {V : ℝ≥0 → Ω → ℝ} :=
    M.isStrongSupermartingale_completed_iff (T := T) hq (U := V)
  have hcE {ξ : ℝ≥0 → Ω → ℝ} (hg : M.IsReward T ξ) :=
    M.isLUB_integral_envelope h𝓕 hg hne
  have hconst {Q : Measure Ω} (hq : Q ∈ laws) (x : ℝ) : (∫ _ : Ω, x ∂Q) = x := by
    have := M.isProbabilityMeasure hq
    simp
  have hτ {τ : Ω → ℝ≥0} (hτ : τ ∈ stoppingTimes 𝓕₊ 0 T) :=
    M.mem_stoppingTimes_completedFiltration hτ
  have hτEquiv {τ : Ω → ℝ≥0} (hτ : τ ∈ stoppingTimes M.completedFiltration₊ 0 T)
      {Q : Measure Ω} (hq : Q ∈ laws) :=
    exists_mem_stoppingTimes_rightCont_ae_eq (M.completedFiltration_le_of_mem hq) hτ
  have hi {ξ : ℝ≥0 → Ω → ℝ} (hg : M.IsReward T ξ) {Q : Measure Ω} (hq : Q ∈ laws)
      {τ : Ω → ℝ≥0} (hτ : τ ∈ stoppingTimes M.completedFiltration₊ 0 T) :
      Integrable (fun ω ↦ ξ (τ ω) ω) (extendLaw Q hq) := by
    obtain ⟨τ₀, hτ₀, he⟩ := hτEquiv hτ hq
    exact (integrable_extendMeasure_iff hl _).2
      ((hg.integrable Q hq τ₀ hτ₀).congr (he.mono fun ω h ↦ congrArg (ξ · ω) h))
  have hprice (Q : Measure Ω) (hq : Q ∈ laws) (f : Ω → ℝ) :=
    integral_extendMeasure hl (fun _ hs ↦ measurableSet_familyCompletion.1 hs Q hq) f
  have hUpper {ξ : ℝ≥0 → Ω → ℝ} (hg : M.IsReward T ξ) {Q : Measure Ω} (hq : Q ∈ laws)
      {τ : Ω → ℝ≥0} (hτ : τ ∈ stoppingTimes M.completedFiltration₊ 0 T) :
      (letI : MeasurableSpace Ω := familyCompletion laws
       ∫ ω, ξ (τ ω) ω ∂extendLaw Q hq) ≤ value ξ := by
    obtain ⟨τ₀, hτ₀, he⟩ := hτEquiv hτ hq
    rw [hprice Q hq, ← integral_congr_ae (he.mono fun ω h ↦ congrArg (ξ · ω) h)]
    exact hg.integral_le_value hq hτ₀
  have hnonempty (ξ : ℝ≥0 → Ω → ℝ) : (M.expectedRewards T ξ).Nonempty :=
    ⟨_, hne.some, hne.some_mem, _, const_mem_stoppingTimes 𝓕₊ le_rfl zero_le, rfl⟩
  let ambient : MeasurableSpace Ω := familyCompletion laws
  dsimp only
  intro A _ _ hA hQ hc hinit g hg hr b hb
  let ξ := A.exerciseValue g
  let V := rightValue ξ
  have hmem {Q : Measure[mΩ] Ω} (hq : Q ∈ laws) :
      extendLaw Q hq ∈ A.localPricingLaws T := by
    rw [hQ]
    exact ⟨Q, hq, rfl⟩
  have hne' : (A.localPricingLaws T).Nonempty := ⟨_, hmem hne.some_mem⟩
  have ha : StronglyAdapted A.𝓕 V := by
    rw [hA]
    exact (haE hg).stronglyAdapted
  obtain ⟨x, hx⟩ := hinit (V 0) (ha 0)
  have hdom : ∀ᵐ ω ∂A.P, ∀ t ≤ T, ξ t ω ≤ V t ω := by
    refine (hmem hne.some_mem).1.ac'.ae_le ((ae_extendMeasure_iff hl _).2 ?_)
    filter_upwards [heE hg hne.some_mem (hr _ hne.some_mem)] with ω h t ht
    exact (show ξ t ω ≤ envelope ξ t ω from le_max_left _ _).trans_eq (h t ht)
  have hs : ∀ Q ∈ A.localPricingLaws T, Supermartingale (fun t ↦ V (min t T)) A.𝓕 Q := by
    intro Q hq
    rw [hQ] at hq
    obtain ⟨R, hR, rfl⟩ := hq
    have := (hmem hR).1.isProb
    have hcomp := (hsc hR).2 ((hsE hg hR).congr (heE hg hR (hr R hR)))
    rw [← hA] at hcomp
    exact hcomp.supermartingale_min ha
  have hmean {Q : Measure[mΩ] Ω} (hq : Q ∈ laws) :
      (letI : MeasurableSpace Ω := mΩ; ∫ ω, envelope ξ 0 ω ∂Q) = x := by
    have h0 := (ae_extendMeasure_iff hl _).1 ((hmem hq).1.ac.ae_le hx)
    let rawAmbient : MeasurableSpace Ω := mΩ
    rw [integral_congr_ae ((heE hg hq (hr Q hq)).mono fun ω h ↦ h 0 zero_le),
      integral_congr_ae h0]
    exact hconst hq x
  have hval : value ξ = x := by
    have hL := hcE hg
    refine le_antisymm (hL.2 ?_) ((hmean hne.some_mem).symm.le.trans
      (hL.1 ⟨_, hne.some_mem, rfl⟩))
    rintro y ⟨Q, hq, heq⟩
    exact heq.symm.le.trans (hmean hq).le
  change IsLeast _ (value ξ)
  rw [hval]
  constructor
  · have hfloor : ∀ᵐ ω ∂A.P, ∀ t ≤ T, b ≤ V t ω := by
      filter_upwards [hb, hdom] with ω h₁ h₂ t ht
      exact (h₁ t ht).trans (h₂ t ht)
    obtain ⟨Y, hY, hcover⟩ := A.exists_american_hedge_of_supermartingale_majorant
      hc hne' ha (fun ω ↦ (hvCad ω).isRightContinuous) hfloor hx hs hdom
    exact ⟨x - b, Y, hY, hcover⟩
  · rintro z ⟨a, Y, hY, hcover⟩
    have hsep := A.separatingLaws_admissibleGains
      (fun i ω ↦ (A.continuous_deflated_min hc i ω).isCadlag)
      (A.isIntegrator_priceGain_of_continuousOn hc hne')
      (fun i ↦ isLocallyBounded_of_continuous (A.stronglyAdapted_priceGain T i)
        fun ω ↦ continuous_priceGain (A.continuous_deflated_min hc i ω))
    rw [← hval]
    apply csSup_le (hnonempty ξ)
    rintro _ ⟨Q, hq, τ, hτ₀, rfl⟩
    let θ : StoppingRule A.𝓕 T :=
      ⟨τ, hA ▸ (hτ hτ₀).1, fun ω ↦ (hτ₀.2 ω).2⟩
    have hfit := hmem hq
    have hSep : extendLaw Q hq ∈ Payoff.separatingLaws A.P (A.admissibleGains T) := hsep ▸ hfit
    have hint (θ' : StoppingRule A.𝓕 T) : Integrable (fun ω ↦ ξ (θ'.time ω) ω) (extendLaw Q hq) :=
      hi hg hq ⟨hA ▸ θ'.stopping, fun ω ↦ ⟨zero_le, θ'.le_horizon ω⟩⟩
    have hp := A.americanPrice_le_hedge hSep hY hint hcover
    have := hSep.1.isProb
    rw [← hprice Q hq]
    refine (Market.integral_le_americanPrice (C := value ξ) (fun θ' ↦ ?_) θ).trans hp
    exact hUpper hg hq ⟨hA ▸ θ'.stopping, fun ω ↦ ⟨zero_le, θ'.le_horizon ω⟩⟩

end MathFinLib
