/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Martingales.ContinuousSnell
import MathFinLib.Probability.Analysis.FatouLowerBound
import MathFinLib.Probability.Analysis.RightContinuousModification
import MathFinLib.Probability.Martingales.CondExpConvergence
import MathFinLib.Probability.Martingales.DominatedLimit
import MathFinLib.Probability.Martingales.Semimartingale.CommonSupermartingale

/-!
# Increasing limits of bounded exercise envelopes

The bounded envelopes of capped nonnegative rewards have a common càdlàg limit, in the
sense of modification. A uniform bound on their initial means suffices; no uniform
integrability over pricing laws or exercise times is used.

## Main results

* `exists_exercise_majorant_of_truncations`: pass from bounded exercise envelopes to a
  common supermartingale with the original conditional exercise values.

## References

* [D. O. Kramkov, *Optional decomposition of supermartingales*][Kramkov1996]

## Tags

American exercise, Snell envelope, monotone convergence, MSC 60G40, MSC 91G20
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal MeasureTheory.Filtration

namespace MathFinLib

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}
  {T : ℝ≥0} {Z : ℝ≥0 → Ω → ℝ} {𝒬 : Set (Measure Ω)}

/-- The common càdlàg exercise envelope of a nonnegative reward can be constructed by
increasing its cap. The hypotheses on the bounded envelopes are supplied by
`exists_bounded_exercise_majorant`; integrability of each original stopped reward suffices
to recover the conditional values. -/
theorem exists_exercise_majorant_of_truncations [𝓕.IsComplete P] [𝓕.IsRightContinuous]
    (hne : 𝒬.Nonempty) (heq : ∀ Q ∈ 𝒬, IsEquivProbMeasure P Q)
    (hZ : ∀ t ≤ T, ∀ ω, 0 ≤ Z t ω) (hi : ∀ Q ∈ 𝒬, ∀ θ : StoppingRule 𝓕 T,
      Integrable (fun ω ↦ Z (θ.time ω) ω) Q) {v : ℝ}
    (htrunc : ∀ n : ℕ, ∃ V : ℝ≥0 → Ω → ℝ, StronglyAdapted 𝓕 V ∧
      (∀ ω, IsCadlag (V · ω)) ∧
      (∀ Q ∈ 𝒬, Supermartingale V 𝓕 Q ∧ (∫ ω, V 0 ω ∂Q) ≤ v) ∧
      (∀ t, 0 ≤ᵐ[P] V t) ∧ (∀ᵐ ω ∂P, ∀ t ≤ T, min (Z t ω) (n : ℝ) ≤ V t ω) ∧
      ∀ t ≤ T, IsEssSup P
        (conditionalExerciseValues 𝓕 𝒬 t T (fun t ω ↦ min (Z t ω) n)) (V t)) :
    ∃ V : ℝ≥0 → Ω → ℝ, StronglyAdapted 𝓕 V ∧ (∀ ω, IsCadlag (V · ω)) ∧
      (∀ Q ∈ 𝒬, Supermartingale V 𝓕 Q ∧ (∫ ω, V 0 ω ∂Q) ≤ v) ∧
      (∀ᵐ ω ∂P, ∀ t ≤ T, Z t ω ≤ V t ω) ∧
      ∀ t ≤ T, IsEssSup P (conditionalExerciseValues 𝓕 𝒬 t T Z) (V t) := by
  classical
  obtain ⟨Q₀, hQ₀⟩ := hne
  choose Y hYa hYc hY hY0 hYdom hYess using htrunc
  let X (n : ℕ) (t : ℝ≥0) := Y n (min t T)
  have hXa (n : ℕ) : StronglyAdapted 𝓕 (X n) := fun t ↦
    (hYa n _).mono (𝓕.mono (min_le_left _ _))
  have hXc (n : ℕ) (ω : Ω) : IsCadlag (X n · ω) :=
    (hYc n ω).comp_of_monotone_of_continuous (monotone_id.min monotone_const)
      (continuous_id.min continuous_const)
  have hX (n : ℕ) (Q : Measure Ω) (hQ : Q ∈ 𝒬) : Supermartingale (X n) 𝓕 Q := by
    have := (heq Q hQ).isProb
    refine supermartingale_of_setIntegral_le (hXa n) (fun t ↦ (hY n Q hQ).1.integrable _)
      fun s t hst A hA ↦ ?_
    rcases le_total T s with hs | hs
    · simp only [X, min_eq_right hs, min_eq_right (hs.trans hst), le_rfl]
    · simp only [X, min_eq_left hs]
      exact (hY n Q hQ).1.setIntegral_le (le_min hst hs) hA
  have hX0 (n : ℕ) (t : ℝ≥0) : 0 ≤ᵐ[P] X n t := hY0 n (min t T)
  have hXmean (n : ℕ) (Q : Measure Ω) (hQ : Q ∈ 𝒬) (t : ℝ≥0) :
      (∫ ω, X n t ω ∂Q) ≤ v := by
    have := (heq Q hQ).isProb
    have h := (hX n Q hQ).setIntegral_le (zero_le (a := t)) MeasurableSet.univ
    simp only [setIntegral_univ, X, min_eq_left (zero_le (a := T))] at h ⊢
    exact h.trans (hY n Q hQ).2
  have hclip (Q : Measure Ω) (hQ : Q ∈ 𝒬) (θ : StoppingRule 𝓕 T) (n : ℕ) :
      Integrable (fun ω ↦ min (Z (θ.time ω) ω) (n : ℝ)) Q := by
    have := (heq Q hQ).isProb
    exact (hi Q hQ θ).inf (integrable_const _)
  have hXm (n : ℕ) (t : ℝ≥0) : X n t ≤ᵐ[P] X (n + 1) t := by
    apply (hYess n _ (min_le_right t T)).least _
      ((hXa (n + 1) t).mono (𝓕.le t)).measurable.aemeasurable
    rintro _ ⟨Q, hQ, θ, hθ, rfl⟩
    have := (heq Q hQ).isProb
    exact Filter.EventuallyLE.trans
      ((heq Q hQ).ac'.ae_le (condExp_mono (hclip Q hQ θ n) (hclip Q hQ θ (n + 1))
        (.of_forall fun ω ↦ min_le_min_left _ (Nat.cast_le.2 (Nat.le_succ n)))))
      ((hYess (n + 1) _ (min_le_right t T)).le _ ⟨Q, hQ, θ, hθ, rfl⟩)
  let F (t : ℝ≥0) (ω : Ω) : ℝ≥0∞ := ⨆ n, ENNReal.ofReal (X n t ω)
  let W (t : ℝ≥0) (ω : Ω) : ℝ := (F t ω).toReal
  have hFm (t : ℝ≥0) : Measurable[𝓕 t] (F t) :=
    Measurable.iSup fun n ↦ (hXa n t).measurable.ennreal_ofReal
  have hWa : StronglyAdapted 𝓕 W := fun t ↦ (hFm t).ennreal_toReal.stronglyMeasurable
  have hFint (Q : Measure Ω) (hQ : Q ∈ 𝒬) (t : ℝ≥0) :
      (∫⁻ ω, F t ω ∂Q) ≤ ENNReal.ofReal v := by
    have := (heq Q hQ).isProb
    change (∫⁻ ω, ⨆ n, ENNReal.ofReal (X n t ω) ∂Q) ≤ _
    rw [lintegral_iSup_ae (fun n ↦ ((hXa n t).mono (𝓕.le t)).measurable.ennreal_ofReal)
      (fun n ↦ Filter.Eventually.mono
        ((heq Q hQ).ac.ae_le (hXm n t)) fun _ h ↦ ENNReal.ofReal_le_ofReal h)]
    refine iSup_le fun n ↦ ?_
    rw [← ofReal_integral_eq_lintegral_ofReal ((hX n Q hQ).integrable t)
      ((heq Q hQ).ac.ae_le (hX0 n t))]
    exact ENNReal.ofReal_le_ofReal (hXmean n Q hQ t)
  have hFfin (t : ℝ≥0) : ∀ᵐ ω ∂P, F t ω ≠ ⊤ :=
    (heq Q₀ hQ₀).ac'.ae_le ((ae_lt_top ((hFm t).mono (𝓕.le t) le_rfl)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hFint Q₀ hQ₀ t))).mono fun _ h ↦ h.ne)
  have hlim (t : ℝ≥0) : ∀ᵐ ω ∂P, Tendsto (fun n ↦ X n t ω) atTop (𝓝 (W t ω)) := by
    filter_upwards [hFfin t, ae_all_iff.2 fun n ↦ hX0 n t, ae_all_iff.2 fun n ↦ hXm n t]
      with ω hf h0 hmono
    have hS : Tendsto (fun n ↦ ENNReal.ofReal (X n t ω)) atTop (𝓝 (F t ω)) :=
      tendsto_atTop_iSup
        (fun i j hij ↦ ENNReal.ofReal_le_ofReal (monotone_nat_of_le_succ hmono hij))
    exact ((ENNReal.tendsto_toReal hf).comp hS).congr fun n ↦ ENNReal.toReal_ofReal (h0 n)
  have hle (n : ℕ) (t : ℝ≥0) : X n t ≤ᵐ[P] W t := by
    filter_upwards [hFfin t, hX0 n t] with ω hf h0
    simpa only [W, ENNReal.toReal_ofReal h0] using
      ENNReal.toReal_mono hf (le_iSup (fun n ↦ ENNReal.ofReal (X n t ω)) n)
  have hW0 (t : ℝ≥0) : 0 ≤ᵐ[P] W t := .of_forall fun _ ↦ ENNReal.toReal_nonneg
  have hWs (Q : Measure Ω) (hQ : Q ∈ 𝒬) : Supermartingale W 𝓕 Q := by
    have := (heq Q hQ).isProb
    exact supermartingale_of_lower_bounded_limits hWa (fun n ↦ hX n Q hQ)
      (fun n ↦ hXmean n Q hQ 0) (fun t ↦ ⟨0, integrable_zero _ _ _, fun n ↦
        (heq Q hQ).ac.ae_le (hX0 n t)⟩) (fun t ↦ (heq Q hQ).ac.ae_le (hlim t))
  have hWmean (Q : Measure Ω) (hQ : Q ∈ 𝒬) : (∫ ω, W 0 ω ∂Q) ≤ v := by
    have := (heq Q hQ).isProb
    exact (integrable_and_integral_le_of_tendsto (fun n ↦ (hX n Q hQ).integrable 0)
      (integrable_zero _ _ _) (fun n ↦ (heq Q hQ).ac.ae_le (hX0 n 0))
      (.of_forall fun n ↦ hXmean n Q hQ 0) tendsto_const_nhds ((heq Q hQ).ac.ae_le (hlim 0))).2
  have := (heq Q₀ hQ₀).isProb
  have : 𝓕.IsComplete Q₀ := .of_absolutelyContinuous (heq Q₀ hQ₀).ac'
  have hquasi := (hWs Q₀ hQ₀).neg.isRealQuasimartingale
  let U := -cadlagModifReal (-W)
  have hUa : StronglyAdapted 𝓕 U := fun t ↦ (stronglyAdapted_cadlagModifReal hquasi t).neg
  have hUc (ω : Ω) : IsCadlag (U · ω) := (isCadlag_cadlagModifReal ω).neg
  have hUW (t : ℝ≥0) : U t =ᵐ[P] W t := by
    obtain ⟨r, hr, -, hlimr, hVr⟩ := exists_seq_tendsto_rightContModifReal hquasi (lt_add_one t)
    have hlu : ∀ᵐ ω ∂Q₀, Tendsto (fun k ↦ W (r k) ω) atTop (𝓝 (U t ω)) := by
      filter_upwards [hVr, cadlagModifReal_ae_eq_rightContModifReal hquasi] with ω h₁ h₂
      change Tendsto _ _ (𝓝 (-cadlagModifReal (-W) t ω))
      rw [h₂ t]
      simpa only [Pi.neg_apply, neg_neg] using h₁.neg
    have hluP := (heq Q₀ hQ₀).ac'.ae_le hlu
    have hWU : W t ≤ᵐ[P] U t := by
      have hh (n : ℕ) : X n t ≤ᵐ[P] U t := by
        filter_upwards [hluP, ae_all_iff.2 fun k ↦ hle n (r k)] with ω hw hXw
        have hXt := (continuousWithinAt_Ioi_iff_Ici.1 ((hXc n ω).isRightContinuous t)).tendsto.comp
          (tendsto_nhdsWithin_iff.2 ⟨hlimr.mono_right nhdsWithin_le_nhds,
            .of_forall fun k ↦ (hr k).le⟩)
        exact le_of_tendsto_of_tendsto' hXt hw hXw
      filter_upwards [ae_all_iff.2 hh, hlim t] with ω h₁ h₂
      exact le_of_tendsto' h₂ h₁
    have hUi (A : Set Ω) (hA : MeasurableSet[𝓕 t] A) :
        Integrable (U t) (Q₀.restrict A) ∧ (∫ ω in A, U t ω ∂Q₀) ≤ ∫ ω in A, W t ω ∂Q₀ := by
      refine integrable_and_integral_le_of_tendsto
        (fun n ↦ ((hWs Q₀ hQ₀).integrable (r n)).integrableOn)
        (integrable_zero _ _ _) (fun n ↦ ae_restrict_of_ae ((heq Q₀ hQ₀).ac.ae_le (hW0 (r n))))
        (.of_forall fun n ↦ (hWs Q₀ hQ₀).setIntegral_le (hr n).le hA) tendsto_const_nhds
        (ae_restrict_of_ae hlu)
    have hUqi : Integrable (U t) Q₀ := by
      simpa only [Measure.restrict_univ] using (hUi univ .univ).1
    have hUW := condExp_le_of_setIntegral_le (𝓕.le t) hUqi ((hWs Q₀ hQ₀).integrable t)
      (hWa t).aestronglyMeasurable fun A hA ↦ (hUi A hA).2
    rw [condExp_of_stronglyMeasurable (𝓕.le t) (hUa t) hUqi] at hUW
    exact Filter.EventuallyLE.antisymm ((heq Q₀ hQ₀).ac'.ae_le hUW) hWU
  refine ⟨U, hUa, hUc, ?_, ?_, ?_⟩
  · intro Q hQ
    have := (heq Q hQ).isProb
    refine ⟨supermartingale_of_setIntegral_le hUa (fun t ↦ ((hWs Q hQ).integrable t).congr
      ((heq Q hQ).ac.ae_le (hUW t).symm)) fun s t hst A hA ↦ ?_, ?_⟩
    · simp only [integral_congr_ae (ae_restrict_of_ae ((heq Q hQ).ac.ae_le (hUW t))),
        integral_congr_ae (ae_restrict_of_ae ((heq Q hQ).ac.ae_le (hUW s)))]
      exact (hWs Q hQ).setIntegral_le hst hA
    · rw [integral_congr_ae ((heq Q hQ).ac.ae_le (hUW 0))]
      exact hWmean Q hQ
  · have hYU (n : ℕ) : ∀ᵐ ω ∂P, ∀ t ≤ T, Y n t ω ≤ U t ω :=
      ae_forall_mem_le_of_isRightContinuousOn (s := Iic T)
        (.of_forall fun ω ↦ (hYc n ω).isRightContinuous.isRightContinuousOn)
        (.of_forall fun ω ↦ (hUc ω).isRightContinuous.isRightContinuousOn) fun t ht ↦ by
          simpa only [X, min_eq_left (show t ≤ T from ht)] using (hle n t).trans (hUW t).symm.le
    filter_upwards [ae_all_iff.2 hYU, ae_all_iff.2 hYdom] with ω h₁ h₂ t ht
    obtain ⟨n, hn⟩ := exists_nat_ge (Z t ω)
    simpa only [min_eq_left hn] using (h₂ n t ht).trans (h₁ n t ht)
  · intro t ht
    have hUWt := hUW t
    refine ⟨((hUa t).mono (𝓕.le t)).measurable.aemeasurable, ?_, ?_⟩
    · rintro _ ⟨Q, hQ, θ, hθ, rfl⟩
      have := (heq Q hQ).isProb
      apply (heq Q hQ).ac'.ae_le
      refine (condExp_le_of_setIntegral_le (𝓕.le t) (hi Q hQ θ) ((hWs Q hQ).integrable t)
        (hWa t).aestronglyMeasurable fun A hA ↦ ?_).trans
          ((heq Q hQ).ac.ae_le hUWt.symm.le)
      have hlimZ := (integrable_and_tendsto_setIntegral_of_dominated_convergence
        (fun n ↦ (hclip Q hQ θ n).aestronglyMeasurable)
        ⟨_, hi Q hQ θ, fun n ↦ .of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (le_min (hZ _ (θ.le_horizon ω) ω) (Nat.cast_nonneg _))]
          exact min_le_left _ _⟩
        (.of_forall fun ω ↦ tendsto_const_nhds.congr' (by
          obtain ⟨n, hn⟩ := exists_nat_ge (Z (θ.time ω) ω)
          filter_upwards [eventually_ge_atTop n] with k hk using
            (min_eq_left (hn.trans (Nat.cast_le.2 hk))).symm))).2 A
      refine le_of_tendsto' hlimZ fun n ↦ ?_
      rw [← setIntegral_condExp (𝓕.le t) (hclip Q hQ θ n) hA]
      refine integral_mono_ae integrable_condExp.integrableOn ((hWs Q hQ).integrable t).integrableOn
        (ae_restrict_of_ae ((heq Q hQ).ac.ae_le ?_))
      exact ((hYess n t ht).le _ ⟨Q, hQ, θ, hθ, rfl⟩).trans
        (by simpa only [X, min_eq_left ht] using hle n t)
    · intro f hf hupper
      have hy (n : ℕ) : X n t ≤ᵐ[P] f := by
        simp only [X, min_eq_left ht]
        refine (hYess n t ht).least f hf ?_
        rintro _ ⟨Q, hQ, θ, hθ, rfl⟩
        have := (heq Q hQ).isProb
        exact Filter.EventuallyLE.trans
          ((heq Q hQ).ac'.ae_le (condExp_mono (hclip Q hQ θ n) (hi Q hQ θ)
            (.of_forall fun _ ↦ min_le_left _ _))) (hupper _ ⟨Q, hQ, θ, hθ, rfl⟩)
      refine hUWt.le.trans ?_
      filter_upwards [hlim t, ae_all_iff.2 hy] with ω h₁ h₂
      exact le_of_tendsto' h₁ h₂

end MathFinLib
