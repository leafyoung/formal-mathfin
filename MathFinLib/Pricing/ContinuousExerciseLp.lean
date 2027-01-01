/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.ContinuousExerciseHedge
public import MathFinLib.Probability.Martingales.SnellLp
import MathFinLib.Probability.Analysis.FatouLowerBound
import MathFinLib.Probability.Martingales.DoobLp
import MathFinLib.Probability.Martingales.SnellLpCompensator
import MathFinLib.Probability.Martingales.SnellLpLimits
import MathFinLib.Probability.Martingales.Semimartingale.CommonSupermartingale
import BrownianMotion.StochasticIntegral.DoobMeyerClassDL

/-!
# American superhedging with unbounded exercise rewards

A nonnegative right-continuous exercise stream with finite upper stopping price across all
separating laws has a common càdlàg supermartingale envelope. Optional decomposition gives
an admissible hedge at the upper stopping price.

## Main definitions

* `exerciseSurplusSup`: the pathwise supremum of the reward less the martingale gain.

## Main results

* `stoppingValue_isLeast_admissible_hedge_of_lintegral_le`: the least-capital admissible hedge
  for an arbitrary adapted nonnegative reward with uniformly bounded stopped expectations.
* `stoppingValue_isLeast_integral_hedge_of_lintegral_le`: the same duality for equivalent local
  martingale laws of locally bounded price gains, over all predictable integrable hedges.
* `Market.americanPrice_isLeast_admissible_hedge_of_lintegral_le`: the contract-payoff version
  of the least-capital hedge for continuous deflated prices.
* `stoppingValue_isLeast_exerciseSurplusSup_of_memLp`: attained one-law martingale dual over
  càdlàg martingales with `Lᵖ` running norm supremum.

## References

* [D. O. Kramkov, *Optional decomposition of supermartingales*][Kramkov1996], Theorem 3.3
* [L. C. G. Rogers, *Monte Carlo valuation of American options*][Rogers2002]

## Tags

American exercise, optional decomposition, superhedging, MSC 60G40, MSC 91G20
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology MathFinLib.Contracts
open scoped NNReal ENNReal MeasureTheory.Filtration

namespace MathFinLib

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} {Z N : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}

/-- The pathwise supremum of the exercise reward less the martingale gain. It is finite on
càdlàg paths over `[0,T]`, the setting in which it is used here. -/
noncomputable def exerciseSurplusSup (T : ℝ≥0) (Z N : ℝ≥0 → Ω → ℝ) (ω : Ω) : ℝ :=
  (⨆ t : Iic T, ((Z t ω - N t ω : ℝ) : EReal)).toReal

omit [IsProbabilityMeasure P] in
private theorem exerciseSurplusSup_spec (hZa : StronglyAdapted 𝓕 Z) (hNa : StronglyAdapted 𝓕 N)
    (hZc : ∀ ω, IsCadlag (Z · ω)) (hNc : ∀ ω, IsCadlag (N · ω))
    (hZi : Integrable (fun ω ↦ (supUpTo T Z ω).toReal) P)
    (hNi : Integrable (fun ω ↦ (supUpTo T N ω).toReal) P) :
    Integrable (exerciseSurplusSup T Z N) P ∧
      (∀ ω t, t ≤ T → Z t ω - N t ω ≤ exerciseSurplusSup T Z N ω) ∧
      ∀ {U : Ω → ℝ}, (∀ᵐ ω ∂P, ∀ t ≤ T, Z t ω - N t ω ≤ U ω) →
        exerciseSurplusSup T Z N ≤ᵐ[P] U := by
  let E (ω : Ω) : EReal := ⨆ t : Iic T, ((Z t ω - N t ω : ℝ) : EReal)
  let G (ω : Ω) : ℝ := (supUpTo T Z ω).toReal + (supUpTo T N ω).toReal
  have hs (ω : Ω) (t : ℝ≥0) (ht : t ≤ T) : ‖Z t ω - N t ω‖ ≤ G ω :=
    (norm_sub_le _ _).trans (add_le_add (norm_le_toReal_supUpTo (hZc ω) ht)
      (norm_le_toReal_supUpTo (hNc ω) ht))
  have htop (ω : Ω) : E ω ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top (G ω)) <|
    iSup_le fun t ↦ EReal.coe_le_coe_iff.2 ((Real.le_norm_self _).trans (hs ω t t.2))
  have hbot (ω : Ω) : E ω ≠ ⊥ := by
    let t₀ : Iic T := ⟨0, Set.mem_Iic.2 (zero_le (a := T))⟩
    exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot (Z 0 ω - N 0 ω))
      (le_iSup (fun t : Iic T ↦ ((Z t ω - N t ω : ℝ) : EReal)) t₀)
  have hcoe (ω : Ω) : (exerciseSurplusSup T Z N ω : EReal) = E ω :=
    EReal.coe_toReal (htop ω) (hbot ω)
  have hle (ω : Ω) (t : ℝ≥0) (ht : t ≤ T) : Z t ω - N t ω ≤ exerciseSurplusSup T Z N ω := by
    rw [← EReal.coe_le_coe_iff, hcoe]
    exact le_iSup (fun t : Iic T ↦ ((Z t ω - N t ω : ℝ) : EReal)) ⟨t, ht⟩
  have hu {U : Ω → ℝ} (h : ∀ᵐ ω ∂P, ∀ t ≤ T, Z t ω - N t ω ≤ U ω) :
      exerciseSurplusSup T Z N ≤ᵐ[P] U := by
    filter_upwards [h] with ω hw
    rw [← EReal.coe_le_coe_iff, hcoe]
    exact iSup_le fun t ↦ EReal.coe_le_coe_iff.2 (hw t t.2)
  have he : E = ⨆ t : ℝ≥0, fun ω ↦ ((Z (min t T) ω - N (min t T) ω : ℝ) : EReal) := by
    funext ω
    rw [iSup_apply]
    refine le_antisymm (iSup_le fun t ↦ le_iSup_of_le (t : ℝ≥0) ?_)
      (iSup_le fun t ↦ le_iSup_of_le ⟨min t T, min_le_right _ _⟩ le_rfl)
    rw [min_eq_left (show (t : ℝ≥0) ≤ T from t.2)]
  have hm : Measurable E := by
    rw [he]
    refine measurable_iSup_of_rightContinuous (fun ω ↦ ?_) fun t ↦ ?_
    · exact (((hZc ω).sub (hNc ω)).isRightContinuous.comp_of_monotone_of_continuous
        (monotone_id.min monotone_const) (continuous_id.min continuous_const)).continuous_comp
          continuous_coe_real_ereal
    · exact continuous_coe_real_ereal.measurable.comp
        (((hZa (min t T)).sub (hNa (min t T))).mono (𝓕.le _)).measurable
  refine ⟨(hZi.add hNi).mono' hm.ereal_toReal.aestronglyMeasurable ?_, hle, fun h ↦ hu h⟩
  have hupper : exerciseSurplusSup T Z N ≤ᵐ[P] G := hu (.of_forall fun ω t ht ↦
    (Real.le_norm_self _).trans (hs ω t ht))
  filter_upwards [hupper] with ω hh
  change ‖exerciseSurplusSup T Z N ω‖ ≤ G ω
  rw [Real.norm_eq_abs, abs_le]
  refine ⟨?_, hh⟩
  have h := hs ω 0 zero_le
  rw [Real.norm_eq_abs] at h
  exact ((neg_le_neg h).trans (neg_abs_le _)).trans (hle ω 0 zero_le)

/-- **Attained continuous-time martingale dual in `Lᵖ`.** The Doob–Meyer martingale of the
one-law Snell envelope attains the dual over càdlàg martingales with `Lᵖ` running norm
supremum. Its pathwise exercise surplus supremum equals the stopping price almost surely. -/
theorem stoppingValue_isLeast_exerciseSurplusSup_of_memLp [𝓕.IsComplete P] [𝓕.IsRightContinuous]
    {p : ℝ} (hp : 1 < p) (hZa : StronglyAdapted 𝓕 Z) (hZc : ∀ ω, IsCadlag (Z · ω))
    (hZp : MemLp (fun ω ↦ (supUpTo T Z ω).toReal) (ENNReal.ofReal p) P)
    (hinit : ∀ f : Ω → ℝ, StronglyMeasurable[𝓕 0] f → ∃ x, f =ᵐ[P] fun _ ↦ x) :
    IsLeast {x : ℝ | ∃ N : ℝ≥0 → Ω → ℝ, Martingale N 𝓕 P ∧ (∀ ω, IsCadlag (N · ω)) ∧
      N 0 =ᵐ[P] 0 ∧ MemLp (fun ω ↦ (supUpTo T N ω).toReal) (ENNReal.ofReal p) P ∧
      (∫ ω, exerciseSurplusSup T Z N ω ∂P) = x} (stoppingValue P 𝓕 Z T) ∧
    ∃ V N A : ℝ≥0 → Ω → ℝ, IsSnellEnvelope 𝓕 {P} T Z V ∧ Supermartingale V 𝓕 P ∧
      (∀ ω, IsCadlag (V · ω)) ∧ Martingale N 𝓕 P ∧ (∀ ω, IsCadlag (N · ω)) ∧ N 0 = 0 ∧
      MemLp (fun ω ↦ (supUpTo T N ω).toReal) (ENNReal.ofReal p) P ∧
      IsStronglyPredictable 𝓕 A ∧ A 0 = 0 ∧ (∀ ω, Monotone (A · ω)) ∧
      (∀ t ≤ T, V t = V 0 + N t - A t) ∧
      exerciseSurplusSup T Z N =ᵐ[P] fun _ ↦ stoppingValue P 𝓕 Z T := by
  let v := stoppingValue P 𝓕 Z T
  obtain ⟨V, hVs, hVc, hVp, hVdom, hVe, hVmean⟩ :=
    exists_isSnellEnvelope_of_memLp_supUpTo hp hZa hZc hZp
  have hp₁ := ENNReal.one_le_ofReal.2 hp.le
  have hZi := hZp.integrable hp₁
  have hVi := hVp.integrable hp₁
  have hi (θ : StoppingRule 𝓕 T) : Integrable (fun ω ↦ Z (θ.time ω) ω) P := by
    have hm := stronglyMeasurable_stoppedValue_of_le
      (hZa.isStronglyProgressive_of_rightContinuous fun ω ↦ (hZc ω).isRightContinuous)
      θ.stopping (fun ω ↦ WithTop.coe_le_coe.2 (θ.le_horizon ω))
    change StronglyMeasurable[𝓕 T] (fun ω ↦ Z (θ.time ω) ω) at hm
    exact hZi.mono' (hm.mono (𝓕.le T)).aestronglyMeasurable
      (.of_forall fun ω ↦ norm_le_toReal_supUpTo (hZc ω) (θ.le_horizon ω))
  obtain ⟨x, hx⟩ := hinit (V 0) (hVs.stronglyAdapted 0)
  have hxv : x = v := by
    rwa [integral_congr_ae hx, integral_const, probReal_univ, one_smul] at hVmean
  have hv0 : V 0 =ᵐ[P] fun _ ↦ v := hxv ▸ hx
  let W : ℝ≥0 → Ω → ℝ := fun t ↦ V (min t T)
  have hWa : StronglyAdapted 𝓕 W := fun t ↦
    (hVs.stronglyAdapted _).mono (𝓕.mono (min_le_left _ _))
  have hWc (ω : Ω) : IsCadlag (W · ω) :=
    (hVc ω).comp_of_monotone_of_continuous (monotone_id.min monotone_const)
      (continuous_id.min continuous_const)
  have hWs : Supermartingale W 𝓕 P := by
    refine supermartingale_of_setIntegral_le hWa (fun t ↦ hVs.integrable _) fun s t hst E hE ↦ ?_
    rcases le_total T s with hs | hs
    · simp only [W, min_eq_right hs, min_eq_right (hs.trans hst), le_rfl]
    · simp only [W, min_eq_left hs]
      exact hVs.setIntegral_le (le_min hst hs) hE
  have hClass : ClassDL (-W) 𝓕 P := by
    have hp' := hWa.neg.isStronglyProgressive_of_rightContinuous
      fun ω ↦ ((hWc ω).neg).isRightContinuous
    refine ⟨hp', fun t ↦ uniformIntegrable_of_dominated_singleton
      (Y := fun ω ↦ (supUpTo T V ω).toReal) le_rfl ENNReal.one_ne_top
      (memLp_one_iff_integrable.2 hVi) (fun τ ↦ ?_) fun τ ↦ .of_forall fun ω ↦ ?_⟩
    · exact ((stronglyMeasurable_stoppedValue_of_le hp' τ.2.1 τ.2.2).mono
        (𝓕.le' t)).aestronglyMeasurable
    · simpa only [stoppedValue, Pi.neg_apply, norm_neg, W] using
        norm_le_toReal_supUpTo (hVc ω) (min_le_right (τ.1 ω).untopA T)
  obtain ⟨M, A, hdec, hM, hMc, hAp, hAc, hA, hAbot⟩ :=
    hClass.doob_meyer hWs.neg fun ω ↦ (hWc ω).neg
  have hA0 : A 0 = 0 := hAbot
  have hApos (ω : Ω) (t : ℝ≥0) : 0 ≤ A t ω := by
    simpa only [hA0, Pi.zero_apply] using hA ω (zero_le (a := t))
  let N : ℝ≥0 → Ω → ℝ := fun t ω ↦ M 0 ω - M t ω
  have hN : Martingale N 𝓕 P :=
    (martingale_const_fun 𝓕 P (hM.stronglyMeasurable 0) (hM.integrable 0)).sub hM
  have hNc (ω : Ω) : IsCadlag (N · ω) := continuous_const.isCadlag.sub (hMc ω)
  have hN0 : N 0 = 0 := funext fun ω ↦ sub_self _
  have he (t : ℝ≥0) (ht : t ≤ T) : V t = V 0 + N t - A t := by
    funext ω
    have h₀ : -V 0 ω = M 0 ω + A 0 ω := by
      simpa only [W, Pi.neg_apply, Pi.add_apply, min_eq_left (zero_le (a := T))] using
        congrFun (congrFun hdec 0) ω
    have h₁ : -V t ω = M t ω + A t ω := by
      simpa only [W, Pi.neg_apply, Pi.add_apply, min_eq_left ht] using congrFun (congrFun hdec t) ω
    have h₂ : A 0 ω = 0 := congrFun hA0 ω
    change V t ω = V 0 ω + (M 0 ω - M t ω) - A t ω
    linarith
  have hWM : Martingale (W + A) 𝓕 P := by
    have h : W + A = -M := by
      funext t ω
      have h₁ : -W t ω = M t ω + A t ω := congrFun (congrFun hdec t) ω
      change W t ω + A t ω = -M t ω
      linarith
    rw [h]
    exact hM.neg
  have hWp : MemLp (fun ω ↦ (supUpTo T W ω).toReal) (ENNReal.ofReal p) P := by
    have h : supUpTo T W = supUpTo T V := by
      funext ω
      simp only [supUpTo, W]
      congr 1
      funext t
      rw [min_eq_left (show (t : ℝ≥0) ≤ T from t.2)]
    rwa [h]
  have hAt := memLp_predictableIncreasing_of_add_martingale hp hWM hWa hWc hWp hAp hAc hA hA0
  have hNp : MemLp (fun ω ↦ (supUpTo T N ω).toReal) (ENNReal.ofReal p) P := by
    have hV0p : MemLp (fun ω ↦ ‖V 0 ω‖) (ENNReal.ofReal p) P :=
      hVp.mono' ((hVs.stronglyAdapted 0).norm.mono (𝓕.le 0)).aestronglyMeasurable
        (.of_forall fun ω ↦ by simpa only [norm_norm] using norm_le_toReal_supUpTo (hVc ω) zero_le)
    let G : Ω → ℝ := fun ω ↦ (supUpTo T V ω).toReal + ‖V 0 ω‖ + A T ω
    have hGp : MemLp G (ENNReal.ofReal p) P := (hVp.add hV0p).add hAt
    refine hGp.mono' (((measurable_supUpTo hN.stronglyAdapted (fun ω ↦ (hNc ω).isRightContinuous)
      T).mono (𝓕.le T) le_rfl).ennreal_toReal.aestronglyMeasurable) (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    refine ENNReal.toReal_le_of_le_ofReal ?_ (supUpTo_le_iff.2 fun t ht ↦ ?_)
    · exact add_nonneg (add_nonneg ENNReal.toReal_nonneg (norm_nonneg _)) (hApos ω T)
    · rw [← ofReal_norm]
      apply ENNReal.ofReal_le_ofReal
      have h₁ : N t ω = (V t ω - V 0 ω) + A t ω := by
        have h := congrFun (he t ht) ω
        simp only [Pi.sub_apply, Pi.add_apply] at h
        linarith
      calc
        ‖N t ω‖ ≤ ‖V t ω - V 0 ω‖ + A t ω := by
          rw [h₁]
          simpa only [Real.norm_of_nonneg (hApos ω t)] using
            norm_add_le (V t ω - V 0 ω) (A t ω)
        _ ≤ _ := add_le_add ((norm_sub_le _ _).trans
          (add_le_add (norm_le_toReal_supUpTo (hVc ω) ht) le_rfl)) (hA ω ht)
  have hbound : ∀ᵐ ω ∂P, ∀ t ≤ T, Z t ω - N t ω ≤ v := by
    filter_upwards [hVdom, hv0] with ω hdom h₀ t ht
    have h₁ := congrFun (he t ht) ω
    simp only [Pi.add_apply, Pi.sub_apply] at h₁
    linarith [hdom t ht, hApos ω t]
  have hweak {L : ℝ≥0 → Ω → ℝ} (hL : Martingale L 𝓕 P) (hLc : ∀ ω, IsCadlag (L · ω))
      (hL0 : L 0 =ᵐ[P] 0) (hLi : Integrable (fun ω ↦ (supUpTo T L ω).toReal) P) :
      v ≤ ∫ ω, exerciseSurplusSup T Z L ω ∂P := by
    obtain ⟨hI, hb, -⟩ := exerciseSurplusSup_spec hZa hL.stronglyAdapted hZc hLc hZi hLi
    exact stoppingValue_le_martingale_bound hL (fun ω ↦ (hLc ω).isRightContinuous) hL0 hi hI
      (.of_forall hb)
  have hNi := hNp.integrable hp₁
  obtain ⟨hUi, -, hUle⟩ := exerciseSurplusSup_spec hZa hN.stronglyAdapted hZc hNc hZi hNi
  have hvU := hUle hbound
  have hUmean : (∫ ω, exerciseSurplusSup T Z N ω ∂P) = v := by
    refine le_antisymm ?_ (hweak hN hNc (.of_forall fun ω ↦ congrFun hN0 ω) hNi)
    calc
      _ ≤ ∫ _ : Ω, v ∂P := integral_mono_ae hUi (integrable_const v) hvU
      _ = v := by rw [integral_const, probReal_univ, one_smul]
  have hUeq : exerciseSurplusSup T Z N =ᵐ[P] fun _ ↦ v := by
    have hnon : 0 ≤ᵐ[P] (fun _ : Ω ↦ v) - exerciseSurplusSup T Z N :=
      hvU.mono fun ω h ↦ sub_nonneg.2 h
    have hdiff := (integrable_const v).sub hUi
    have hz : (∫ ω, ((fun _ : Ω ↦ v) - exerciseSurplusSup T Z N) ω ∂P) = 0 := by
      change (∫ ω, v - exerciseSurplusSup T Z N ω ∂P) = 0
      rw [integral_sub (integrable_const v) hUi, hUmean, integral_const, probReal_univ,
        one_smul, sub_self]
    exact ((integral_eq_zero_iff_of_nonneg_ae hnon hdiff).1 hz).mono fun ω h ↦
      (sub_eq_zero.1 h).symm
  refine ⟨?_, ⟨V, N, A, hVe, hVs, hVc, hN, hNc, hN0, hNp, hAp, hA0, hA, he, hUeq⟩⟩
  refine ⟨⟨N, hN, hNc, .of_forall fun ω ↦ congrFun hN0 ω, hNp, hUmean⟩, ?_⟩
  rintro y ⟨L, hL, hLc, hL0, hLp, rfl⟩
  exact hweak hL hLc hL0 (hLp.integrable hp₁)

section Robust

variable {ι : Type*} [Fintype ι] {S : ι → ℝ≥0 → Ω → ℝ}
  [𝓕.IsComplete P] [𝓕.IsRightContinuous]

/-- **Superhedging an unbounded American reward.** For finitely many price integrators and
effectively trivial initial information, a nonnegative adapted right-continuous exercise reward
with a finite bound on extended stopped expectations under all separating laws has an attained
least hedge capital. A single admissible gain covers the reward at every date on a common
full-measure event. This is the separating-law formulation of [Kramkov1996], Theorem 3.3. -/
theorem stoppingValue_isLeast_admissible_hedge_of_lintegral_le
    (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (hne : (Payoff.separatingLaws P (admissibleGains 𝓕 P S T)).Nonempty)
    (hinit : ∀ f : Ω → ℝ, StronglyMeasurable[𝓕 0] f → ∃ x, f =ᵐ[P] fun _ ↦ x)
    (ha : StronglyAdapted 𝓕 Z) (hr : ∀ ω, IsRightContinuous (Z · ω))
    (h0 : ∀ t ≤ T, ∀ ω, 0 ≤ Z t ω) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ Q ∈ Payoff.separatingLaws P (admissibleGains 𝓕 P S T), ∀ θ : StoppingRule 𝓕 T,
      (∫⁻ ω, ENNReal.ofReal (Z (θ.time ω) ω) ∂Q) ≤ ENNReal.ofReal C) :
    IsLeast {x : ℝ | ∃ a Y, IsAdmissibleIntegral 𝓕 P S T a Y ∧
      ∀ᵐ ω ∂P, ∀ t ≤ T, Z t ω ≤ x + Y t ω}
      (sSup ((fun Q ↦ stoppingValue Q 𝓕 Z T) ''
        Payoff.separatingLaws P (admissibleGains 𝓕 P S T))) := by
  let L := Payoff.separatingLaws P (admissibleGains 𝓕 P S T)
  let v := sSup ((fun Q ↦ stoppingValue Q 𝓕 Z T) '' L)
  have hiB (Q : Measure Ω) (hQ : Q ∈ L) (θ : StoppingRule 𝓕 T) :
      Integrable (fun ω ↦ Z (θ.time ω) ω) Q ∧ (∫ ω, Z (θ.time ω) ω ∂Q) ≤ C := by
    have ht := stronglyMeasurable_stoppedValue_of_le
      (ha.isStronglyProgressive_of_rightContinuous hr) θ.stopping
      (fun ω ↦ WithTop.coe_le_coe.2 (θ.le_horizon ω))
    change StronglyMeasurable[𝓕 T] (fun ω ↦ Z (θ.time ω) ω) at ht
    exact (lintegral_ofReal_le_iff ((ht.mono (𝓕.le T)).measurable.aemeasurable)
      (.of_forall fun ω ↦ h0 _ (θ.le_horizon ω) ω) hC).1 (hb Q hQ θ)
  have hbound : BddAbove ((fun Q ↦ stoppingValue Q 𝓕 Z T) '' L) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨Q, hQ, rfl⟩
    exact stoppingValue_le univ_nonempty (fun θ _ ↦ (hiB Q hQ θ).2)
  have hp (Q : Measure Ω) (hQ : Q ∈ L) (θ : StoppingRule 𝓕 T) :
      (∫ ω, Z (θ.time ω) ω ∂Q) ≤ v :=
    (integral_le_stoppingValue (fun η _ ↦ (hiB Q hQ η).2) (mem_univ θ)).trans
      (le_csSup hbound ⟨Q, hQ, rfl⟩)
  have htrunc (n : ℕ) : ∃ V : ℝ≥0 → Ω → ℝ, StronglyAdapted 𝓕 V ∧
      (∀ ω, IsCadlag (V · ω)) ∧
      (∀ Q ∈ L, Supermartingale V 𝓕 Q ∧ (∫ ω, V 0 ω ∂Q) ≤ v) ∧
      (∀ t, 0 ≤ᵐ[P] V t) ∧ (∀ᵐ ω ∂P, ∀ t ≤ T, min (Z t ω) (n : ℝ) ≤ V t ω) ∧
      ∀ t ≤ T, IsEssSup P
        (conditionalExerciseValues 𝓕 L t T (fun t ω ↦ min (Z t ω) n)) (V t) := by
    let B : ℝ≥0 → Ω → ℝ := fun t ω ↦ min (Z t ω) n
    have hBa : StronglyAdapted 𝓕 B := fun t ↦ by
      have hconst : StronglyMeasurable[𝓕 t] (fun _ : Ω ↦ (n : ℝ)) := stronglyMeasurable_const
      exact @StronglyMeasurable.inf Ω ℝ _ _ (𝓕 t) _ _ _ (ha t) hconst
    have hBr (ω : Ω) : IsRightContinuous (B · ω) := fun t ↦
      (hr ω t).min continuous_const.continuousWithinAt
    have hBb (t : ℝ≥0) (ht : t ≤ T) (ω : Ω) : 0 ≤ B t ω ∧ B t ω ≤ (n : ℝ) :=
      ⟨le_min (h0 t ht ω) (Nat.cast_nonneg _), min_le_right _ _⟩
    have hn (t : ℝ≥0) (ht : t ≤ T) (ω : Ω) : ‖B t ω‖ ≤ (n : ℝ) := by
      rw [Real.norm_of_nonneg (hBb t ht ω).1]
      exact (hBb t ht ω).2
    have hi (Q : Measure Ω) (hQ : Q ∈ L) (θ : StoppingRule 𝓕 T) :
        Integrable (fun ω ↦ B (θ.time ω) ω) Q := by
      have := hQ.1.isProb
      exact integrable_stoppingRule_reward hBa hBr hn θ
    have hf {s : ℝ≥0} (hs : s ≤ T) (Q : Measure Ω) (hQ : Q ∈ L)
        (R : Measure Ω) (hR : R ∈ L) (θ : StoppingRule 𝓕 T) (_ : ∀ ω, s ≤ θ.time ω) :
        ∃ W ∈ L, (∀ A, MeasurableSet[𝓕 s] A → W A = Q A) ∧
          W[(fun ω ↦ B (θ.time ω) ω) | 𝓕 s] =ᵐ[P] R[(fun ω ↦ B (θ.time ω) ω) | 𝓕 s] := by
      obtain ⟨W, hW, hagree, hcond⟩ := exists_separatingLaw_paste_condExp hS hs hQ hR
      exact ⟨W, hW, hagree, hcond _ (hi W hW θ) (hi R hR θ)⟩
    have hdir (s : ℝ≥0) (hs : s ≤ T) := conditionalExerciseValues_directed
      (fun Q (hQ : Q ∈ L) ↦ hQ.1) (hf hs)
      (fun _ hQ _ hR _ hA hAgree ↦ separatingLaw_restrict_add_restrict_compl hs hQ hR hA hAgree)
      hBa hBr hn
    obtain ⟨U, hUa, hUc, hU, hUb, hUd, hUe⟩ := exists_bounded_exercise_majorant hne
      (fun Q hQ ↦ hQ.1) hBa hBr hBb hdir (fun _ hs ↦ hf hs) fun Q hQ θ ↦
        (integral_mono (hi Q hQ θ) (hiB Q hQ θ).1 (fun _ ↦ min_le_left _ _)).trans (hp Q hQ θ)
    exact ⟨U, hUa, hUc, hU, fun t ↦ (hUb t).mono fun _ h ↦ h.1, hUd, hUe⟩
  obtain ⟨V, hVa, hVc, hV, hVdom, -⟩ := exists_exercise_majorant_of_truncations hne
    (fun Q hQ ↦ hQ.1) h0 (fun Q hQ θ ↦ (hiB Q hQ θ).1) htrunc
  obtain ⟨x, hx⟩ := hinit (V 0) (hVa 0)
  have hV0 : ∀ᵐ ω ∂P, ∀ t ≤ T, 0 ≤ V t ω :=
    hVdom.mono fun ω hw t ht ↦ (h0 t ht ω).trans (hw t ht)
  have hxv : x ≤ v := by
    obtain ⟨Q, hQ⟩ := hne
    have := hQ.1.isProb
    have h := (hV Q hQ).2
    rw [integral_congr_ae (hQ.1.ac.ae_le hx), integral_const, probReal_univ, one_smul] at h
    exact h
  have hfreeze (Q : Measure Ω) (hQ : Q ∈ L) : Supermartingale (fun t ↦ V (min t T)) 𝓕 Q := by
    have hSQ := (hV Q hQ).1
    have := hQ.1.isProb
    refine supermartingale_of_setIntegral_le (fun t ↦ (hVa _).mono (𝓕.mono (min_le_left _ _)))
      (fun t ↦ hSQ.integrable _) fun s t hst E hE ↦ ?_
    rcases le_total T s with hTs | hs
    · simp only [min_eq_right hTs, min_eq_right (hTs.trans hst), le_rfl]
    · rw [min_eq_left hs]
      exact hSQ.setIntegral_le (le_min hst hs) hE
  refine ⟨?_, ?_⟩
  · obtain ⟨_, H, Y, A, hY, hA, he⟩ :=
      (forall_supermartingale_separatingLaws_iff_exists_optionalDecomposition hS hne hVa
        (fun ω ↦ (hVc ω).isRightContinuous) (fun t ht ↦ hV0.mono fun ω h ↦ h t ht)).1 hfreeze
    have hle : ∀ᵐ ω ∂P, ∀ t ≤ T, V t ω ≤ x + Y t ω := by
      filter_upwards [he, hx] with ω heω hxω t ht
      have hnon : A 0 ω ≤ A t ω := hA.mono ω zero_le
      rw [hA.zero] at hnon
      rw [heω t ht, hxω]
      linarith
    refine ⟨x, Y, ⟨⟨H, hY⟩, ?_⟩, ?_⟩
    · filter_upwards [hV0, hle] with ω hVω hleω t ht
      linarith [hVω t ht, hleω t ht]
    · filter_upwards [hVdom, hle] with ω hdom hleω t ht
      exact (hdom t ht).trans ((hleω t ht).trans (add_le_add hxv le_rfl))
  · rintro y ⟨a, Y, hY, hcover⟩
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨Q, hQ, rfl⟩
    have := hQ.1.isProb
    apply stoppingValue_le univ_nonempty
    intro θ _
    obtain ⟨hI, hmean⟩ := hQ.2 _ (hY.stoppingRule_mem θ)
    have h := integral_mono_ae (hiB Q hQ θ).1 ((integrable_const y).add hI)
      (hQ.1.ac.ae_le (hcover.mono fun ω hw ↦ hw _ (θ.le_horizon ω)))
    simp only [Pi.add_apply, integral_add (integrable_const y) hI, integral_const, probReal_univ,
      one_smul] at h
    linarith

/-- **Local martingale law duality for American exercise.** For locally bounded price gains,
the upper stopping price over the equivalent local martingale laws is the attained least
capital of a predictable integrable hedge. The nonnegative reward forces any covering hedge
to be admissible, so no separate loss bound is imposed on the competitor class. -/
theorem stoppingValue_isLeast_integral_hedge_of_lintegral_le
    (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (hSb : ∀ i, IsLocallyBounded 𝓕 P (Function.uncurry fun t ω ↦ S i t ω - S i 0 ω))
    (hne : (localMartingaleLaws 𝓕 P fun i t ω ↦ S i (min t T) ω - S i 0 ω).Nonempty)
    (hinit : ∀ f : Ω → ℝ, StronglyMeasurable[𝓕 0] f → ∃ x, f =ᵐ[P] fun _ ↦ x)
    (ha : StronglyAdapted 𝓕 Z) (hr : ∀ ω, IsRightContinuous (Z · ω))
    (h0 : ∀ t ≤ T, ∀ ω, 0 ≤ Z t ω) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ Q ∈ localMartingaleLaws 𝓕 P (fun i t ω ↦ S i (min t T) ω - S i 0 ω),
      ∀ θ : StoppingRule 𝓕 T,
        (∫⁻ ω, ENNReal.ofReal (Z (θ.time ω) ω) ∂Q) ≤ ENNReal.ofReal C) :
    IsLeast {x : ℝ | ∃ H Y, IsVectorIntegral 𝓕 P S H Y ∧
      ∀ᵐ ω ∂P, ∀ t ≤ T, Z t ω ≤ x + Y t ω}
      (sSup ((fun Q ↦ stoppingValue Q 𝓕 Z T) ''
        localMartingaleLaws 𝓕 P (fun i t ω ↦ S i (min t T) ω - S i 0 ω))) := by
  rw [← separatingLaws_admissibleGains hS hSb] at hne hb ⊢
  have hset : {x : ℝ | ∃ H Y, IsVectorIntegral 𝓕 P S H Y ∧
        ∀ᵐ ω ∂P, ∀ t ≤ T, Z t ω ≤ x + Y t ω} =
      {x : ℝ | ∃ a Y, IsAdmissibleIntegral 𝓕 P S T a Y ∧
        ∀ᵐ ω ∂P, ∀ t ≤ T, Z t ω ≤ x + Y t ω} := by
    ext x
    constructor
    · rintro ⟨H, Y, hY, hcover⟩
      refine ⟨x, Y, ⟨⟨H, hY⟩, ?_⟩, hcover⟩
      filter_upwards [hcover] with ω hw t ht
      linarith [h0 t ht ω, hw t ht]
    · rintro ⟨_, Y, hY, hcover⟩
      obtain ⟨H, hH⟩ := hY.exists_integrand
      exact ⟨H, Y, hH, hcover⟩
  rw [hset]
  exact stoppingValue_isLeast_admissible_hedge_of_lintegral_le hS hne hinit ha hr h0 hC hb

end Robust

namespace Market

variable {ι : Type*} [Fintype ι] {M : Market ι Ω}
  [IsProbabilityMeasure M.P] [M.𝓕.IsComplete M.P] [M.𝓕.IsRightContinuous]
  {g : ℝ≥0 → Payoff ι}

/-- For continuous deflated prices, the upper American price of a nonnegative contract
exercise stream is the attained least capital of an admissible hedge. -/
theorem americanPrice_isLeast_admissible_hedge_of_lintegral_le
    (hc : ∀ i ω, ContinuousOn (fun t ↦ M.deflated i t ω) (Icc 0 T))
    (hne : (M.localPricingLaws T).Nonempty)
    (hinit : ∀ f : Ω → ℝ, StronglyMeasurable[M.𝓕 0] f → ∃ x, f =ᵐ[M.P] fun _ ↦ x)
    (ha : StronglyAdapted M.𝓕 (M.exerciseValue g))
    (hr : ∀ ω, IsRightContinuous (fun t ↦ M.exerciseValue g t ω))
    (h0 : ∀ t ≤ T, ∀ ω, 0 ≤ M.exerciseValue g t ω)
    {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ Q ∈ M.localPricingLaws T, ∀ θ : StoppingRule M.𝓕 T,
      (∫⁻ ω, ENNReal.ofReal (M.exerciseValue g (θ.time ω) ω) ∂Q) ≤ ENNReal.ofReal C) :
    IsLeast {x : ℝ | ∃ a Y, IsAdmissibleIntegral M.𝓕 M.P (M.priceGain T) T a Y ∧
      ∀ᵐ ω ∂M.P, ∀ t ≤ T, M.exerciseValue g t ω ≤ x + Y t ω}
      (sSup ((fun Q ↦ M.americanPrice Q g T) '' M.localPricingLaws T)) := by
  have hS := M.isIntegrator_priceGain_of_continuousOn hc hne
  have hsep : Payoff.separatingLaws M.P (MathFinLib.admissibleGains M.𝓕 M.P (M.priceGain T) T) =
      M.localPricingLaws T := M.separatingLaws_admissibleGains
    (fun i ω ↦ (M.continuous_deflated_min hc i ω).isCadlag) hS
    (fun i ↦ isLocallyBounded_of_continuous (M.stronglyAdapted_priceGain T i)
      fun ω ↦ M.continuous_priceGain (M.continuous_deflated_min hc i ω))
  simpa only [hsep, americanPrice_eq_stoppingValue] using
    (stoppingValue_isLeast_admissible_hedge_of_lintegral_le hS (hsep.symm ▸ hne) hinit ha hr h0 hC
      (fun Q hQ ↦ hb Q (hsep ▸ hQ)))

end Market

end MathFinLib
