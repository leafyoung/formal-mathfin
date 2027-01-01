/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Martingales.SnellLp
import MathFinLib.Probability.Analysis.MomentBounds
import MathFinLib.Probability.Martingales.Semimartingale.PredictableSection
import MathFinLib.Probability.Martingales.Semimartingale.PredictableProcess
import BrownianMotion.StochasticIntegral.OptionalSampling

/-!
# Moments of the predictable part of a supermartingale

The first passage of a positive level by the predictable increasing part is announced from
below. Optional sampling at the announcing times gives a good-λ estimate: a large increase
is unlikely when the conditional expectation of a path bound is small throughout the horizon.

## Main results

* `memLp_predictableIncreasing_of_add_martingale`: the predictable increasing part of a
  càdlàg supermartingale in `Sᵖ` has a terminal value in `Lᵖ` for `p > 1`.

## References

* [C. Dellacherie and P.-A. Meyer, *Probabilities and Potential B*][DellacherieMeyer1982],
  Chapter VI

## Tags

Doob–Meyer, predictable compensator, good-lambda inequality, optimal stopping, MSC 60G44
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal MeasureTheory.Filtration

namespace MathFinLib

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] [𝓕.IsComplete P]
  {V A : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}

private theorem measure_compensator_level (hM : Martingale (V + A) 𝓕 P)
    (hVa : StronglyAdapted 𝓕 V) (hVc : ∀ ω, IsCadlag (V · ω))
    (hAp : IsStronglyPredictable 𝓕 A) (hAc : ∀ ω, IsCadlag (A · ω))
    (hAm : ∀ ω, Monotone (A · ω)) (hA0 : A 0 = 0)
    {G : Ω → ℝ} (hGi : Integrable G P) (hG : ∀ ω t, t ≤ T → ‖V t ω‖ ≤ G ω)
    {K : ℝ≥0 → Ω → ℝ} (hK : Martingale K 𝓕 P) (hKc : ∀ ω, IsCadlag (K · ω))
    (hKe : K T =ᵐ[P] P[(fun ω ↦ 2 * G ω) | 𝓕 T]) {r d : ℝ≥0} (hr : 0 < r) :
    P {ω | (2 : ℝ≥0∞) * r < ENNReal.ofReal (A T ω) ∧ supUpTo T K ω < (d : ℝ≥0∞) * r} ≤
      (d : ℝ≥0∞) * P {ω | (r : ℝ≥0∞) ≤ ENNReal.ofReal (A T ω)} := by
  classical
  let R : ℝ := r
  let c : ℝ := (d : ℝ) * R
  have hR : 0 < R := hr
  have hc : 0 ≤ c := mul_nonneg d.coe_nonneg r.coe_nonneg
  let B : ℝ≥0 × Ω → Prop := fun z ↦ R ≤ A z.1 z.2
  have hBp : MeasurableSet[𝓕.predictable] {z | B z} :=
    measurableSet_le measurable_const hAp.measurable
  have hBc (ω : Ω) : IsRightClosed {t | B (t, ω)} := fun t ht ↦
    isClosed_Ici.mem_of_frequently_of_tendsto ht ((hAc ω).isRightContinuous t).tendsto
  let τ := debut {z | B z} 0
  obtain ⟨hτp, hτmem⟩ := isPredictableTime_debut (P := P) hBp hBc
  have hτ := hτp.isStoppingTime
  have hτ0 (ω : Ω) : 0 < τ ω := by
    refine bot_lt_iff_ne_bot.2 fun h ↦ hR.not_ge ?_
    have h₁ : R ≤ A 0 ω := hτmem ω 0 h
    simpa only [hA0, Pi.zero_apply] using h₁
  have hτle {t : ℝ≥0} {ω : Ω} : τ ω ≤ t ↔ R ≤ A t ω := by
    refine ⟨fun h ↦ ?_, fun h ↦ debut_le_of_mem zero_le h⟩
    obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top h)
    have hst : s ≤ t := WithTop.coe_le_coe.1 (hs.trans_le h)
    exact (hτmem ω s hs.symm).trans (hAm ω hst)
  obtain ⟨ρ, hρ, -, hρlim⟩ := exists_announcing_of_measurableSet_graph (P := P) hτ hτ0
    ((isPredictableTime_iff_measurableSet_graph hτ).1 hτp)
  let σ (n : ℕ) (ω : Ω) := min (T : WithTop ℝ≥0) (ρ n ω)
  have hσ (n : ℕ) : IsStoppingTime 𝓕 (σ n) := (isStoppingTime_const 𝓕 T).min (hρ n)
  have hσT (n : ℕ) (ω : Ω) : σ n ω ≤ T := min_le_left _ _
  let E (n : ℕ) := {ω | ρ n ω < T}
  let D := {ω | R ≤ A T ω}
  let F := {ω | 2 * R < A T ω ∧ supUpTo T K ω < (d : ℝ≥0∞) * r}
  let L (n : ℕ) := E n ∩ {ω | stoppedValue K (σ n) ω ≤ c}
  have hE (n : ℕ) : MeasurableSet[(hσ n).measurableSpace] (E n) := by
    simpa only [E, σ, min_lt_iff, lt_irrefl, false_or] using (hσ n).measurableSet_lt' T
  have hEm (n : ℕ) := (hσ n).measurableSpace_le _ (hE n)
  have hAtm := ((hAp.stronglyAdapted T).mono (𝓕.le T)).measurable
  have hDm : MeasurableSet D := measurableSet_le measurable_const hAtm
  have hFm : MeasurableSet F := (measurableSet_lt measurable_const hAtm).inter
    (measurableSet_lt
      ((measurable_supUpTo hK.stronglyAdapted (fun ω ↦ (hKc ω).isRightContinuous) T).mono
        (𝓕.le T) le_rfl) measurable_const)
  have hL (n : ℕ) : MeasurableSet[(hσ n).measurableSpace] (L n) := (hE n).inter
    (measurableSet_le (stronglyMeasurable_stoppedValue
      (hK.stronglyAdapted.isStronglyProgressive_of_rightContinuous
        fun ω ↦ (hKc ω).isRightContinuous)
      (fun ω ↦ (hKc ω).isRightContinuous) (hσ n)).measurable measurable_const)
  have hLm (n : ℕ) := (hσ n).measurableSpace_le _ (hL n)
  have hApos (ω : Ω) : 0 ≤ A T ω := by
    simpa only [hA0, Pi.zero_apply] using hAm ω (zero_le (a := T))
  have hVTi : Integrable (V T) P := hGi.mono' ((hVa T).mono (𝓕.le T)).aestronglyMeasurable
    (.of_forall fun ω ↦ hG ω T le_rfl)
  have hATi : Integrable (A T) P := by
    simpa only [Pi.add_apply, Pi.sub_apply, add_sub_cancel_left] using ((hM.integrable T).sub hVTi)
  have hAt (n : ℕ) : ∀ᵐ ω ∂P, ω ∈ L n → stoppedValue A (σ n) ω ≤ R := by
    filter_upwards [hρlim] with ω hω hLn
    have hρT : ρ n ω < T := hLn.1
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 hρT.ne_top
    have hLt : (t : WithTop ℝ≥0) < τ ω := ht.trans_lt (hω.1 n)
    have htval : (σ n ω).untopA = t := by
      simp only [σ, min_eq_right hρT.le, ← ht, WithTop.untopA_coe]
    simpa only [stoppedValue, htval] using (not_le.1
      (mt (hτle (t := t) (ω := ω)).2 hLt.not_ge)).le
  have htest (n : ℕ) : (∫ ω in L n, A T ω - R ∂P) ≤ c * P.real (L n) := by
    let Fₙ := (hσ n).measurableSpace
    have hMstop := hM.stoppedValue_ae_eq_condExp_of_le_const'
      (fun ω ↦ ((hVc ω).add (hAc ω)).isRightContinuous) (hσ n) (hσT n)
    have hKstop := hK.stoppedValue_ae_eq_condExp_of_le_const'
      (fun ω ↦ (hKc ω).isRightContinuous) (hσ n) (hσT n)
    have hnt (ω : Ω) : (σ n ω).untopA ≤ T := WithTop.untopA_le (hσT n ω)
    have hiV : Integrable (stoppedValue V (σ n)) P := hGi.mono'
      (((stronglyMeasurable_stoppedValue (hVa.isStronglyProgressive_of_rightContinuous
        fun ω ↦ (hVc ω).isRightContinuous) (fun ω ↦ (hVc ω).isRightContinuous) (hσ n)).mono
          (hσ n).measurableSpace_le).aestronglyMeasurable) (.of_forall fun ω ↦ hG ω _ (hnt ω))
    have hiA : Integrable (stoppedValue A (σ n)) P := by
      have hi : Integrable (stoppedValue (V + A) (σ n)) P := integrable_condExp.congr hMstop.symm
      convert hi.sub hiV using 1
      funext ω
      simp only [stoppedValue, Pi.add_apply, Pi.sub_apply, add_sub_cancel_left]
    have hKB : stoppedValue K (σ n) =ᵐ[P] P[(fun ω ↦ 2 * G ω) | Fₙ] :=
      hKstop.trans ((condExp_congr_ae hKe).trans (condExp_condExp_of_le
        ((hσ n).measurableSpace_le_of_le_const (hσT n)) (𝓕.le T)))
    calc
      _ = ∫ ω in L n, stoppedValue V (σ n) ω + stoppedValue A (σ n) ω - V T ω - R ∂P := by
        have hset := setIntegral_condExp (hσ n).measurableSpace_le (hM.integrable T) (hL n)
        rw [← integral_congr_ae (ae_restrict_of_ae hMstop)] at hset
        let Y := stoppedValue V (σ n) + stoppedValue A (σ n)
        change (∫ ω in L n, Y ω ∂P) = (∫ ω in L n, V T ω + A T ω ∂P) at hset
        rw [integral_add hVTi.integrableOn hATi.integrableOn] at hset
        have hleft := integral_sub (μ := P.restrict (L n)) hATi.integrableOn
          (integrable_const R)
        have hright := integral_sub (μ := P.restrict (L n))
          ((hiV.add hiA).sub hVTi).integrableOn (integrable_const R)
        have hsplit := integral_sub (μ := P.restrict (L n)) (hiV.add hiA).integrableOn
          hVTi.integrableOn
        change (∫ ω in L n, A T ω - R ∂P) = ∫ ω in L n, (Y - V T) ω - R ∂P
        simp only [Y, Pi.sub_apply, Pi.add_apply] at hleft hright hsplit hset ⊢
        rw [hleft, hright, hsplit, hset]
        ring
      _ ≤ ∫ ω in L n, 2 * G ω ∂P := by
        refine integral_mono_ae (((hiV.add hiA).sub hVTi).sub (integrable_const R)).integrableOn
          (hGi.const_mul 2).integrableOn ?_
        filter_upwards [(ae_restrict_iff' (hLm n)).2 (hAt n)] with ω hω
        have h₁ := (Real.le_norm_self (stoppedValue V (σ n) ω)).trans (hG ω _ (hnt ω))
        have h₂ : -G ω ≤ V T ω := (neg_le_neg (hG ω T le_rfl)).trans (neg_abs_le (V T ω))
        linarith
      _ = ∫ ω in L n, stoppedValue K (σ n) ω ∂P := by
        rw [← setIntegral_condExp (hσ n).measurableSpace_le (hGi.const_mul 2) (hL n)]
        exact integral_congr_ae (ae_restrict_of_ae hKB.symm)
      _ ≤ ∫ _ in L n, c ∂P := integral_mono_ae (integrable_condExp.congr hKstop.symm).integrableOn
        (integrable_const c).integrableOn
        ((ae_restrict_iff' (hLm n)).2 (.of_forall fun _ hw ↦ hw.2))
      _ = _ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
  have hpoint (n : ℕ) : ∀ᵐ ω ∂P, F.indicator (fun _ ↦ R) ω ≤
      (L n).indicator (fun ω ↦ A T ω - R) ω + (E n \ D).indicator (fun _ ↦ R) ω := by
    filter_upwards [hρlim] with ω hω
    by_cases hf : ω ∈ F
    · have hd : ω ∈ D := by change R ≤ A T ω; linarith [hf.1]
      have he : ω ∈ E n := (hω.1 n).trans_le (hτle.2 hd)
      have hk : stoppedValue K (σ n) ω ≤ c := by
        have ht : (σ n ω).untopA ≤ T := WithTop.untopA_le (hσT n ω)
        have hbound := (Real.le_norm_self (stoppedValue K (σ n) ω)).trans
          (norm_le_toReal_supUpTo (hKc ω) ht)
        have hsmall := ENNReal.toReal_mono
          (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top) hf.2.le
        exact hbound.trans
          (by simpa only [c, R, ENNReal.toReal_mul, ENNReal.coe_toReal] using hsmall)
      rw [indicator_of_mem hf, indicator_of_mem (show ω ∈ L n from ⟨he, hk⟩),
        indicator_of_notMem (show ω ∉ E n \ D from fun h ↦ h.2 hd), add_zero]
      linarith [hf.1]
    · rw [indicator_of_notMem hf]
      by_cases hL' : ω ∈ L n
      · rw [indicator_of_mem hL']
        by_cases hD' : ω ∈ D
        · rw [indicator_of_notMem (show ω ∉ E n \ D from fun h ↦ h.2 hD'), add_zero]
          exact sub_nonneg.2 hD'
        · rw [indicator_of_mem (show ω ∈ E n \ D from ⟨hL'.1, hD'⟩), sub_add_cancel]
          exact hApos ω
      · rw [indicator_of_notMem hL', zero_add]
        exact indicator_nonneg (fun _ _ ↦ hR.le) ω
  have hcut (n : ℕ) : R * P.real F ≤ c * P.real D + (c + R) * P.real (E n \ D) := by
    let a := (L n).indicator (fun ω ↦ A T ω - R)
    let b := (E n \ D).indicator (fun _ ↦ R)
    have ha : Integrable a P := (hATi.sub (integrable_const R)).indicator (hLm n)
    have hb : Integrable b P := (integrable_const R).indicator ((hEm n).diff hDm)
    have hne := integral_mono_ae ((integrable_const R).indicator hFm) (ha.add hb) (hpoint n)
    have hadd : (∫ ω, (a + b) ω ∂P) = (∫ ω, a ω ∂P) + ∫ ω, b ω ∂P := integral_add ha hb
    rw [hadd] at hne
    simp only [a, b, integral_indicator hFm, integral_indicator (hLm n),
      integral_indicator ((hEm n).diff hDm), setIntegral_const, smul_eq_mul] at hne
    have hsub : L n ⊆ D ∪ (E n \ D) := fun ω h ↦ by
      by_cases hw : ω ∈ D
      · exact .inl hw
      · exact .inr ⟨h.1, hw⟩
    have hu := (measureReal_mono (μ := P) hsub).trans (measureReal_union_le D (E n \ D))
    nlinarith only [hne, htest n, mul_le_mul_of_nonneg_left hu hc]
  have hlim : Tendsto (fun n ↦ P.real (E n \ D)) atTop (𝓝 0) := by
    have hlim' : Tendsto (fun n ↦ P (E n \ D)) atTop (𝓝 0) := by
      simpa only [measure_empty] using tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure
        (μ := P) atTop MeasurableSet.empty (fun n ↦ (hEm n).diff hDm) (by
          filter_upwards [hρlim] with ω hω
          by_cases hd : ω ∈ D
          · exact .of_forall fun n ↦ by simp [show ω ∉ E n \ D from fun h ↦ h.2 hd]
          · have ht : (T : WithTop ℝ≥0) < τ ω := lt_of_not_ge fun h ↦ hd (hτle.1 h)
            filter_upwards [hω.2.eventually_const_lt ht] with n hn
            simp [show ω ∉ E n \ D from fun h ↦ hn.not_gt h.1])
    have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim'
    rw [ENNReal.toReal_zero] at h
    exact h.congr fun _ ↦ rfl
  have hval : R * P.real F ≤ c * P.real D := by
    have hlim' : Tendsto (fun n ↦ c * P.real D + (c + R) * P.real (E n \ D)) atTop
        (𝓝 (c * P.real D)) := by
      simpa only [mul_zero, add_zero] using (hlim.const_mul (c + R)).const_add (c * P.real D)
    exact ge_of_tendsto' hlim' hcut
  have hreal : P.real F ≤ (d : ℝ) * P.real D := by
    apply (mul_le_mul_iff_right₀ hR).1
    simpa [c, mul_assoc, mul_left_comm, mul_comm] using hval
  have h2r : (2 : ℝ≥0∞) * r = ENNReal.ofReal (2 * R) := by
    simp [R, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have h₁ : {ω | (2 : ℝ≥0∞) * r < ENNReal.ofReal (A T ω) ∧ supUpTo T K ω < (d : ℝ≥0∞) * r} = F := by
    ext ω
    simp only [F, mem_ofPred_eq, h2r, ENNReal.ofReal_lt_ofReal_iff_of_nonneg
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hR.le)]
  have h₂ : {ω | (r : ℝ≥0∞) ≤ ENNReal.ofReal (A T ω)} = D := by
    ext ω
    simp only [D, mem_ofPred_eq, R]
    rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_le_ofReal_iff (hApos ω)]
  rw [h₁, h₂]
  have h := ENNReal.ofReal_le_ofReal hreal
  rwa [ENNReal.ofReal_mul d.coe_nonneg, ENNReal.ofReal_coe_nnreal, measureReal_def, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_toReal (measure_ne_top _ _)] at h

/-- The predictable increasing part of a càdlàg supermartingale with `Lᵖ` running norm
supremum has an `Lᵖ` terminal value. Predictability is used to test the martingale before,
not after, the increasing part can jump across a level. -/
theorem memLp_predictableIncreasing_of_add_martingale {p : ℝ} (hp : 1 < p)
    (hM : Martingale (V + A) 𝓕 P) (hVa : StronglyAdapted 𝓕 V)
    (hVc : ∀ ω, IsCadlag (V · ω))
    (hVp : MemLp (fun ω ↦ (supUpTo T V ω).toReal) (ENNReal.ofReal p) P)
    (hAp : IsStronglyPredictable 𝓕 A) (hAc : ∀ ω, IsCadlag (A · ω))
    (hAm : ∀ ω, Monotone (A · ω)) (hA0 : A 0 = 0) : MemLp (A T) (ENNReal.ofReal p) P := by
  let G : Ω → ℝ := fun ω ↦ (supUpTo T V ω).toReal
  let B : Ω → ℝ := fun ω ↦ 2 * G ω
  have hp₀ := zero_lt_one.trans hp
  have hp₁ := ENNReal.one_le_ofReal.2 hp.le
  have hBp : MemLp B (ENNReal.ofReal p) P := hVp.const_mul 2
  let C : ℝ≥0 → Ω → ℝ := fun t ↦ P[B | 𝓕 t]
  have hC : Martingale C 𝓕 P := martingale_condExp B 𝓕 P
  let K := cadlagModifReal C
  have hKa : StronglyAdapted 𝓕 K := stronglyAdapted_cadlagModifReal hC.isRealQuasimartingale
  have hKe (t : ℝ≥0) : K t =ᵐ[P] P[B | 𝓕 t] := hC.cadlagModifReal_ae_eq t
  have hK : Martingale K 𝓕 P := hC.congr hKa fun t ↦ (hKe t).symm
  have hKc (ω : Ω) : IsCadlag (K · ω) := isCadlag_cadlagModifReal ω
  have hKp := memLp_supUpTo_of_martingale (T := T) hp hK hKc
    ((hBp.condExp hp₁).ae_eq (hKe T).symm)
  have hgfin : (∫⁻ ω, supUpTo T K ω ^ p ∂P) < ⊤ := by
    have h := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (ENNReal.ofReal_ne_zero_iff.2 hp₀)
      ENNReal.ofReal_ne_top hKp.eLpNorm_lt_top
    rw [ENNReal.toReal_ofReal hp₀.le] at h
    convert h using 1
    refine lintegral_congr fun ω ↦ ?_
    rw [Real.eNorm_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (supUpTo_lt_top (hKc ω) T).ne]
  let d : ℝ≥0 := 2⁻¹ / (2 : ℝ≥0) ^ p
  have hdp : 0 < d := by dsimp [d]; positivity
  have hd : (2 : ℝ≥0) ^ p * d ≤ 2⁻¹ := by
    dsimp [d]
    rw [mul_div_left_comm, div_self (by positivity : (2 : ℝ≥0) ^ p ≠ 0), mul_one]
  have hAm' := ((hAp.stronglyAdapted T).mono (𝓕.le T)).measurable
  have hg : AEMeasurable (supUpTo T K) P :=
    ((measurable_supUpTo hKa (fun ω ↦ (hKc ω).isRightContinuous) T).mono
      (𝓕.le T) le_rfl).aemeasurable
  have hmoment := lintegral_rpow_le_of_good_lambda (μ := P) hAm'.ennreal_ofReal.aemeasurable hg hp₀
    (β := 2) (by norm_num) hdp hd (fun r hr ↦
      measure_compensator_level hM hVa hVc hAp hAc hAm hA0 (hVp.integrable hp₁)
        (fun ω _ ht ↦ norm_le_toReal_supUpTo (hVc ω) ht) hK hKc (hKe T) hr)
  refine (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
    (ENNReal.ofReal_ne_zero_iff.2 hp₀) ENNReal.ofReal_ne_top hAm'.aestronglyMeasurable).2 ?_
  rw [ENNReal.toReal_ofReal hp₀.le]
  calc
    _ = ∫⁻ ω, ENNReal.ofReal (A T ω) ^ p ∂P := by
      refine lintegral_congr fun ω ↦ ?_
      have ha : 0 ≤ A T ω := by simpa only [hA0, Pi.zero_apply] using hAm ω (zero_le (a := T))
      rw [Real.eNorm_of_nonneg ha]
    _ < ⊤ := hmoment.trans_lt (ENNReal.mul_lt_top
      (ENNReal.mul_lt_top ENNReal.ofNat_lt_top ENNReal.coe_lt_top) hgfin)

end MathFinLib
