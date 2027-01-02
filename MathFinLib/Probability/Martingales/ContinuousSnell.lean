/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Martingales.RobustSnell.Envelope
public import MathFinLib.Probability.Martingales.StoppingRule
import MathFinLib.Probability.Analysis.CountableSpanning
import MathFinLib.Probability.Analysis.CondExpAgree
import MathFinLib.Probability.Analysis.RightContinuousModification
import MathFinLib.Probability.Martingales.CondExpConvergence
import MathFinLib.Probability.Martingales.DominatedLimit
import MathFinLib.Probability.Martingales.EquivMeasure
import MathFinLib.Probability.Martingales.Semimartingale.CommonSupermartingale
import MathFinLib.Probability.Martingales.StoppedProcessPaths

/-!
# Bounded continuous-time stopping rewards

Conditional expected rewards of a bounded exercise problem have essential suprema. An upward
directed family of candidates has a sequence approaching its essential supremum almost surely.
This reduces integration of the envelope to integration of stopped rewards.

## Main definitions

* `conditionalExerciseValues`: all conditional expected rewards of rules that wait until a date.

## Main results

* `IsEssSup.exists_tendsto_seq`: approximate a directed essential supremum by a sequence.
* `exists_cadlag_common_majorant`: regularize a bounded common supermartingale above a reward.
* `exists_bounded_exercise_majorant`: construct the envelope of conditional exercise values,
  when these values are directed upwards and the family of equivalent laws can be pasted after a
  date.

## References

* [G. Peskir and A. Shiryaev, *Optimal Stopping and Free-Boundary Problems*][PeskirShiryaev2006]

## Tags

Snell envelope, continuous-time optimal stopping, essential supremum, MSC 60G40, MSC 91G20
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal MeasureTheory.Filtration

namespace MathFinLib

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- An almost surely upward directed family of measurable conditional values admits an almost
surely increasing sequence converging to its essential supremum. -/
theorem IsEssSup.exists_tendsto_seq [SFinite P] {S : Set (Ω → ℝ)} {V : Ω → ℝ}
    (hV : IsEssSup P S V) (hne : S.Nonempty) (hm : ∀ f ∈ S, Measurable f)
    (hdir : ∀ f ∈ S, ∀ g ∈ S, ∃ h ∈ S, f ≤ᵐ[P] h ∧ g ≤ᵐ[P] h) :
    ∃ u : ℕ → Ω → ℝ, (∀ n, u n ∈ S) ∧ (∀ᵐ ω ∂P, Monotone (u · ω)) ∧
      ∀ᵐ ω ∂P, Tendsto (u · ω) atTop (𝓝 (V ω)) := by
  classical
  obtain ⟨f₀, hf₀⟩ := hne
  let f : S → Ω → ℝ := Subtype.val
  obtain ⟨D, hD, hcover⟩ := exists_countable_ae_cover (P.prod volume)
    (fun j : S ↦ {z : Ω × ℝ | z.2 ≤ f j z.1})
    fun j ↦ measurableSet_le measurable_snd ((hm j j.2).comp measurable_fst)
  let C := insert (⟨f₀, hf₀⟩ : S) D
  have : Countable C := (hD.insert _).to_subtype
  have : Nonempty C := ⟨⟨⟨f₀, hf₀⟩, mem_insert _ _⟩⟩
  obtain ⟨e, he⟩ := exists_surjective_nat C
  choose join hjoin hleft hright using fun j k : S ↦ hdir j j.2 k k.2
  let v : ℕ → S := Nat.rec (e 0).1 (fun n j ↦ ⟨join j (e (n + 1)).1, hjoin j (e (n + 1)).1⟩)
  have hv (n : ℕ) : f (v n) ≤ᵐ[P] f (v (n + 1)) := hleft (v n) (e (n + 1)).1
  have heV (n : ℕ) : f (e n).1 ≤ᵐ[P] f (v n) := by
    cases n with
    | zero => exact Filter.EventuallyLE.rfl
    | succ n => exact hright (v n) (e (n + 1)).1
  let u : ℕ → Ω → ℝ := fun n ↦ f (v n)
  let W : Ω → ℝ := fun ω ↦ ⨆ n, u n ω
  have hWm : Measurable W := Measurable.iSup fun n ↦ hm (v n).1 (v n).2
  have hb : ∀ᵐ ω ∂P, ∀ n, u n ω ≤ V ω := ae_all_iff.2 fun n ↦ hV.le _ (v n).2
  have hVW : V ≤ᵐ[P] W := by
    apply hV.least W hWm.aemeasurable
    intro g hg
    filter_upwards [Measure.ae_ae_of_ae_prod (hcover ⟨g, hg⟩), hb, ae_all_iff.2 heV]
      with ω hω hbound hseq
    refine le_of_forall_lt fun y hy ↦ ?_
    have hI : ∃ᵐ x, x ∈ Ioo y (g ω) := frequently_ae_iff.2 (by
      change volume (Ioo y (g ω)) ≠ 0
      simpa using hy)
    obtain ⟨x, ⟨hyx, hxg⟩, hx⟩ := (hI.and_eventually hω).exists
    obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 (hx hxg.le)
    obtain ⟨n, hn⟩ := he ⟨c, mem_insert_of_mem _ hc⟩
    have hs := hseq n
    rw [hn] at hs
    have hxu : x ≤ u n ω := (show x ≤ f c ω from hxc).trans hs
    exact hyx.trans_le (hxu.trans (le_ciSup ⟨V ω, forall_mem_range.2 hbound⟩ n))
  have hmono : ∀ᵐ ω ∂P, Monotone (u · ω) := by
    filter_upwards [ae_all_iff.2 hv] with ω hω using monotone_nat_of_le_succ hω
  refine ⟨u, fun n ↦ (v n).2, hmono, ?_⟩
  filter_upwards [hmono, hb, hVW] with ω hω hbω hVWω
  have heq : W ω = V ω := le_antisymm (ciSup_le hbω) hVWω
  rw [← heq]
  exact tendsto_atTop_ciSup hω ⟨V ω, forall_mem_range.2 hbω⟩

variable {𝓕 : Filtration ℝ≥0 m} {T : ℝ≥0} {Z X : ℝ≥0 → Ω → ℝ}

/-- The right-limit version of a bounded common supermartingale still dominates a right-continuous
reward, and its initial mean under each equivalent law is at most the original initial mean.
The majorization holds on one full-measure set for all exercise dates. At each date the version
lies below the original process almost surely, and its set integrals are right limits. -/
theorem exists_cadlag_common_majorant [𝓕.IsComplete P] [𝓕.IsRightContinuous]
    {𝒬 : Set (Measure Ω)} (hne : 𝒬.Nonempty) (heq : ∀ Q ∈ 𝒬, IsEquivProbMeasure P Q)
    (hX : ∀ Q ∈ 𝒬, Supermartingale X 𝓕 Q) {C : ℝ}
    (hb : ∀ t, ∀ᵐ ω ∂P, 0 ≤ X t ω ∧ X t ω ≤ C)
    (hr : ∀ ω, IsRightContinuous (Z · ω)) (hd : ∀ t, Z (min t T) ≤ᵐ[P] X t) :
    ∃ V : ℝ≥0 → Ω → ℝ, StronglyAdapted 𝓕 V ∧ (∀ ω, IsCadlag (V · ω)) ∧
      (∀ Q ∈ 𝒬, Supermartingale V 𝓕 Q ∧ ∫ ω, V 0 ω ∂Q ≤ ∫ ω, X 0 ω ∂Q) ∧
      (∀ t, ∀ᵐ ω ∂P, 0 ≤ V t ω ∧ V t ω ≤ C) ∧
      (∀ᵐ ω ∂P, ∀ t ≤ T, Z t ω ≤ V t ω) ∧ (∀ t, V t ≤ᵐ[P] X t) ∧
      ∀ t, ∃ w : ℕ → ℝ≥0, (∀ n, t < w n) ∧ Tendsto w atTop (𝓝[>] t) ∧
        ∀ Q ∈ 𝒬, ∀ A : Set Ω, Tendsto (fun n ↦ ∫ ω in A, X (w n) ω ∂Q) atTop
          (𝓝 (∫ ω in A, V t ω ∂Q)) := by
  obtain ⟨Q₀, hQ₀⟩ := hne
  have := (heq Q₀ hQ₀).isProb
  have : 𝓕.IsComplete Q₀ := .of_absolutelyContinuous (heq Q₀ hQ₀).ac'
  have hquasi := (hX Q₀ hQ₀).neg.isRealQuasimartingale
  let V := -cadlagModifReal (-X)
  have hva : StronglyAdapted 𝓕 V := fun t ↦ (stronglyAdapted_cadlagModifReal hquasi t).neg
  have hvc (ω : Ω) : IsCadlag (V · ω) := (isCadlag_cadlagModifReal ω).neg
  have hlim (t : ℝ≥0) : ∃ w : ℕ → ℝ≥0, (∀ n, t < w n) ∧ Tendsto w atTop (𝓝[>] t) ∧
      ∀ᵐ ω ∂P, Tendsto (fun n ↦ X (w n) ω) atTop (𝓝 (V t ω)) := by
    obtain ⟨w, hw, -, hwt, h⟩ := exists_seq_tendsto_rightContModifReal hquasi (lt_add_one t)
    refine ⟨w, hw, hwt, (heq Q₀ hQ₀).ac'.ae_le ?_⟩
    filter_upwards [h, cadlagModifReal_ae_eq_rightContModifReal hquasi] with ω h1 h2
    change Tendsto _ _ (𝓝 (-cadlagModifReal (-X) t ω))
    rw [h2 t]
    simpa only [Pi.neg_apply, neg_neg] using h1.neg
  choose w hw hwt hwv using hlim
  have hvb (t : ℝ≥0) : ∀ᵐ ω ∂P, 0 ≤ V t ω ∧ V t ω ≤ C := by
    filter_upwards [hwv t, ae_all_iff.2 fun n ↦ hb (w t n)] with ω hl hbω
    exact ⟨le_of_tendsto_of_tendsto' tendsto_const_nhds hl fun n ↦ (hbω n).1,
      le_of_tendsto_of_tendsto' hl tendsto_const_nhds fun n ↦ (hbω n).2⟩
  have hdom (t : ℝ≥0) (ht : t ≤ T) : Z t ≤ᵐ[P] V t := by
    filter_upwards [hwv t, ae_all_iff.2 fun n ↦ hd (w t n)] with ω hl hdω
    have hzlim : Tendsto (fun n ↦ Z (min (w t n) T) ω) atTop (𝓝 (Z t ω)) := by
      refine (continuousWithinAt_Ioi_iff_Ici.1 (hr ω t)).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun n ↦ le_min (hw t n).le ht⟩)
      simpa only [min_eq_left ht] using (tendsto_nhdsWithin_iff.1 (hwt t)).1.min
        (tendsto_const_nhds (x := T))
    exact le_of_tendsto_of_tendsto' hzlim hl hdω
  have hQlim (Q : Measure Ω) (hQ : Q ∈ 𝒬) (t : ℝ≥0) : Integrable (V t) Q ∧
      ∀ A : Set Ω, Tendsto (fun n ↦ ∫ ω in A, X (w t n) ω ∂Q) atTop
        (𝓝 (∫ ω in A, V t ω ∂Q)) := by
    have := (heq Q hQ).isProb
    have hbound (t : ℝ≥0) : ∀ᵐ ω ∂Q, ‖X t ω‖ ≤ C := by
      have hbQ : ∀ᵐ ω ∂Q, 0 ≤ X t ω ∧ X t ω ≤ C := (heq Q hQ).ac.ae_le (hb t)
      filter_upwards [hbQ] with ω hω
      simpa only [Real.norm_of_nonneg hω.1] using hω.2
    exact integrable_and_tendsto_setIntegral_of_dominated_convergence
      (fun n ↦ ((hX Q hQ).integrable (w t n)).aestronglyMeasurable)
      ⟨fun _ ↦ C, integrable_const _, fun n ↦ hbound (w t n)⟩
      ((heq Q hQ).ac.ae_le (hwv t))
  refine ⟨V, hva, hvc, ?_, hvb, ?_, ?_, fun t ↦ ⟨w t, hw t, hwt t, fun Q hQ ↦
    (hQlim Q hQ t).2⟩⟩
  · intro Q hQ
    have := (heq Q hQ).isProb
    constructor
    · apply supermartingale_of_setIntegral_le hva (fun t ↦ (hQlim Q hQ t).1)
      intro s t hst E hE
      rcases lt_or_eq_of_le hst with hst | rfl
      · have hle : ∀ᶠ n in atTop, w s n ≤ w t n :=
          (tendsto_order.1 ((hwt s).mono_right nhdsWithin_le_nhds)).2 t hst |>.mono
            (fun n h ↦ h.le.trans (hw t n).le)
        refine le_of_tendsto_of_tendsto ((hQlim Q hQ t).2 E) ((hQlim Q hQ s).2 E) ?_
        filter_upwards [hle] with n h
        exact (hX Q hQ).setIntegral_le h (𝓕.mono (hw s n).le _ hE)
      · exact le_rfl
    · have h0 := (hQlim Q hQ 0).2 univ
      simp only [setIntegral_univ] at h0
      refine le_of_tendsto' h0 fun n ↦ ?_
      simpa only [setIntegral_univ] using
        (hX Q hQ).setIntegral_le (zero_le (a := w 0 n)) MeasurableSet.univ
  · exact ae_forall_mem_le_of_isRightContinuousOn (s := Iic T)
      (.of_forall fun ω ↦ (hr ω).isRightContinuousOn)
      (.of_forall fun ω ↦ (hvc ω).isRightContinuous.isRightContinuousOn) hdom
  · intro t
    apply (heq Q₀ hQ₀).ac'.ae_le
    have hx := (hX Q₀ hQ₀).stronglyMeasurable t
    have h := condExp_le_of_setIntegral_le (𝓕.le t) (hQlim Q₀ hQ₀ t).1
      ((hX Q₀ hQ₀).integrable t) hx.aestronglyMeasurable fun A hA ↦
        le_of_tendsto' ((hQlim Q₀ hQ₀ t).2 A) fun n ↦ (hX Q₀ hQ₀).setIntegral_le (hw t n).le hA
    rwa [condExp_of_stronglyMeasurable (𝓕.le t) (hva t) (hQlim Q₀ hQ₀ t).1] at h

/-- Conditional expectations at the date `s` of the rewards of rules that wait until `s`, under
the laws in `𝒬`. For one law these are the conditional rewards used by the Snell envelope. -/
def conditionalExerciseValues (𝓕 : Filtration ℝ≥0 m) (𝒬 : Set (Measure Ω)) (s T : ℝ≥0)
    (Z : ℝ≥0 → Ω → ℝ) : Set (Ω → ℝ) :=
  {f | ∃ Q ∈ 𝒬, ∃ θ : StoppingRule 𝓕 T, (∀ ω, s ≤ θ.time ω) ∧
    f = Q[(fun ω ↦ Z (θ.time ω) ω) | 𝓕 s]}

/-- A stopping reward is integrable under any probability law if the process is adapted,
right-continuous and bounded on the exercise horizon. -/
theorem integrable_stoppingRule_reward [IsProbabilityMeasure P]
    (ha : StronglyAdapted 𝓕 Z) (hr : ∀ ω, IsRightContinuous (Z · ω)) {C : ℝ}
    (hb : ∀ t ≤ T, ∀ ω, ‖Z t ω‖ ≤ C) (θ : StoppingRule 𝓕 T) :
    Integrable (fun ω ↦ Z (θ.time ω) ω) P := by
  have hm := stronglyMeasurable_stoppedValue_of_le
    (ha.isStronglyProgressive_of_rightContinuous hr) θ.stopping
    (fun ω ↦ WithTop.coe_le_coe.2 (θ.le_horizon ω))
  change StronglyMeasurable[𝓕 T] (fun ω ↦ Z (θ.time ω) ω) at hm
  exact .of_bound (hm.mono (𝓕.le T)).aestronglyMeasurable C
    (.of_forall fun ω ↦ hb _ (θ.le_horizon ω) ω)

/-- **Bounded exercise envelope under equivalent laws.** Suppose continuation rewards are directed
upwards and a law can be changed after a date, keeping its conditional future reward and the
original law on the information at that date. The essential suprema of conditional exercise values
at deterministic dates form a càdlàg common supermartingale. Its initial mean is at most the given
bound on expected exercise rewards. It covers all exercise dates on one full-measure set. -/
theorem exists_bounded_exercise_majorant [IsProbabilityMeasure P]
    [𝓕.IsComplete P] [𝓕.IsRightContinuous]
    {𝒬 : Set (Measure Ω)} (hne : 𝒬.Nonempty) (heq : ∀ Q ∈ 𝒬, IsEquivProbMeasure P Q)
    (ha : StronglyAdapted 𝓕 Z) (hr : ∀ ω, IsRightContinuous (Z · ω)) {C : ℝ}
    (hb : ∀ t ≤ T, ∀ ω, 0 ≤ Z t ω ∧ Z t ω ≤ C)
    (hdir : ∀ s ≤ T, ∀ f ∈ conditionalExerciseValues 𝓕 𝒬 s T Z,
      ∀ g ∈ conditionalExerciseValues 𝓕 𝒬 s T Z,
      ∃ h ∈ conditionalExerciseValues 𝓕 𝒬 s T Z, f ≤ᵐ[P] h ∧ g ≤ᵐ[P] h)
    (hfollow : ∀ s ≤ T, ∀ Q ∈ 𝒬, ∀ R ∈ 𝒬, ∀ θ : StoppingRule 𝓕 T,
      (∀ ω, s ≤ θ.time ω) →
      ∃ W ∈ 𝒬, (∀ A, MeasurableSet[𝓕 s] A → W A = Q A) ∧
        W[(fun ω ↦ Z (θ.time ω) ω) | 𝓕 s] =ᵐ[P]
          R[(fun ω ↦ Z (θ.time ω) ω) | 𝓕 s])
    {v : ℝ} (hval : ∀ Q ∈ 𝒬, ∀ θ : StoppingRule 𝓕 T, ∫ ω, Z (θ.time ω) ω ∂Q ≤ v) :
    ∃ V : ℝ≥0 → Ω → ℝ, StronglyAdapted 𝓕 V ∧ (∀ ω, IsCadlag (V · ω)) ∧
      (∀ Q ∈ 𝒬, Supermartingale V 𝓕 Q ∧ ∫ ω, V 0 ω ∂Q ≤ v) ∧
      (∀ t, ∀ᵐ ω ∂P, 0 ≤ V t ω ∧ V t ω ≤ C) ∧
      (∀ᵐ ω ∂P, ∀ t ≤ T, Z t ω ≤ V t ω) ∧
      ∀ t ≤ T, IsEssSup P (conditionalExerciseValues 𝓕 𝒬 t T Z) (V t) := by
  classical
  let S (s : ℝ≥0) := conditionalExerciseValues 𝓕 𝒬 s T Z
  have hi (Q : Measure Ω) (hQ : Q ∈ 𝒬) (θ : StoppingRule 𝓕 T) :
      Integrable (fun ω ↦ Z (θ.time ω) ω) Q := by
    have := (heq Q hQ).isProb
    refine integrable_stoppingRule_reward ha hr (C := C) (fun t ht ω ↦ ?_) θ
    simpa only [Real.norm_of_nonneg (hb t ht ω).1] using (hb t ht ω).2
  have hCb {s : ℝ≥0} {f : Ω → ℝ} (hf : f ∈ S s) :
      StronglyMeasurable[𝓕 s] f ∧ ∀ᵐ ω ∂P, 0 ≤ f ω ∧ f ω ≤ C := by
    obtain ⟨Q, hQ, θ, -, rfl⟩ := hf
    have := (heq Q hQ).isProb
    have hupper := condExp_mono (m := 𝓕 s) (hi Q hQ θ) (integrable_const C)
      (.of_forall fun ω ↦ (hb _ (θ.le_horizon ω) ω).2)
    rw [condExp_const (𝓕.le s)] at hupper
    exact ⟨stronglyMeasurable_condExp, (heq Q hQ).ac'.ae_le
      ((condExp_nonneg (.of_forall fun ω ↦ (hb _ (θ.le_horizon ω) ω).1)).and hupper)⟩
  have hn (s : ℝ≥0) (hs : s ≤ T) : (S s).Nonempty := by
    obtain ⟨Q, hQ⟩ := hne
    exact ⟨_, Q, hQ, .constant 𝓕 T T le_rfl, fun _ ↦ hs, rfl⟩
  have hex (s : ℝ≥0) (hs : s ≤ T) :
      ∃ V, StronglyMeasurable[𝓕 s] V ∧ IsEssSup P (S s) V := by
    have : Nonempty (S s) := (hn s hs).to_subtype
    have he : (range fun f : S s ↦ f.1) = S s := by
      ext f
      constructor
      · rintro ⟨f', rfl⟩
        exact f'.2
      · intro hf
        exact ⟨⟨f, hf⟩, rfl⟩
    rw [← he]
    exact exists_isEssSup (𝓕.le s) (fun f : S s ↦ f.1)
      (fun f ↦ (hCb f.2).1) (g := fun _ ↦ C) fun f ↦ (hCb f.2).2.mono fun _ h ↦ h.2
  choose! V hVm hV using hex
  let X : ℝ≥0 → Ω → ℝ := fun t ↦ V (min t T)
  have hXad : StronglyAdapted 𝓕 X := fun t ↦
    (hVm _ (min_le_right _ _)).mono (𝓕.mono (min_le_left _ _))
  have hXb (s : ℝ≥0) (hs : s ≤ T) : ∀ᵐ ω ∂P, 0 ≤ V s ω ∧ V s ω ≤ C := by
    obtain ⟨f, hf⟩ := hn s hs
    have h0 : (0 : Ω → ℝ) ≤ᵐ[P] f := (hCb hf).2.mono fun _ h ↦ h.1
    exact (h0.trans ((hV s hs).le f hf)).and
      ((hV s hs).least (fun _ ↦ C) measurable_const.aemeasurable fun _ hg ↦
        (hCb hg).2.mono fun _ h ↦ h.2)
  have hXQ (Q : Measure Ω) (hQ : Q ∈ 𝒬) (s : ℝ≥0) (hs : s ≤ T) : Integrable (V s) Q := by
    have := (heq Q hQ).isProb
    apply Integrable.of_bound ((hVm s hs).mono (𝓕.le s)).aestronglyMeasurable C
    filter_upwards [(heq Q hQ).ac.ae_le (hXb s hs)] with ω h
    simpa only [Real.norm_of_nonneg h.1] using h.2
  have htransfer {s t : ℝ≥0} (hst : s ≤ t) (ht : t ≤ T) (Q : Measure Ω) (hQ : Q ∈ 𝒬)
      {A : Set Ω} (hA : MeasurableSet[𝓕 s] A) {f : Ω → ℝ} (hf : f ∈ S t) :
      ∫ ω in A, f ω ∂Q ≤ ∫ ω in A, V s ω ∂Q := by
    obtain ⟨R, hR, θ, hθ, rfl⟩ := hf
    obtain ⟨W, hW, hEq, he⟩ := hfollow t ht Q hQ R hR θ hθ
    have := (heq W hW).isProb
    have hAt := 𝓕.mono hst _ hA
    have hA' := 𝓕.le s _ hA
    have htest {g : Ω → ℝ} (hg : Measurable[𝓕 t] g) :
        (∫ ω in A, g ω ∂Q) = ∫ ω in A, g ω ∂W := by
      rw [← integral_indicator hA', ← integral_indicator hA']
      exact integral_eq_of_agree (𝓕.le t) (fun B hB ↦ (hEq B hB).symm) (hg.indicator hAt)
    calc
      _ = ∫ ω in A, R[(fun ω ↦ Z (θ.time ω) ω) | 𝓕 t] ω ∂W :=
        htest stronglyMeasurable_condExp.measurable
      _ = ∫ ω in A, W[(fun ω ↦ Z (θ.time ω) ω) | 𝓕 t] ω ∂W :=
        integral_congr_ae (ae_restrict_of_ae ((heq W hW).ac.ae_le he.symm))
      _ = ∫ ω in A, Z (θ.time ω) ω ∂W := setIntegral_condExp (𝓕.le t) (hi W hW θ) hAt
      _ = ∫ ω in A, W[(fun ω ↦ Z (θ.time ω) ω) | 𝓕 s] ω ∂W :=
        (setIntegral_condExp (𝓕.le s) (hi W hW θ) hA).symm
      _ ≤ ∫ ω in A, V s ω ∂W := integral_mono_ae integrable_condExp.integrableOn
        (hXQ W hW s (hst.trans ht)).integrableOn (ae_restrict_of_ae ((heq W hW).ac.ae_le
          ((hV s (hst.trans ht)).le _ ⟨W, hW, θ, fun ω ↦ hst.trans (hθ ω), rfl⟩)))
      _ = _ := (htest ((hVm s (hst.trans ht)).measurable.mono (𝓕.mono hst) le_rfl)).symm
  have hstep {t : ℝ≥0} (ht : t ≤ T) (Q : Measure Ω) (hQ : Q ∈ 𝒬) :
      ∃ u : ℕ → Ω → ℝ, (∀ n, u n ∈ S t) ∧ ∀ A : Set Ω,
        Tendsto (fun n ↦ ∫ ω in A, u n ω ∂Q) atTop (𝓝 (∫ ω in A, V t ω ∂Q)) := by
    have := (heq Q hQ).isProb
    obtain ⟨u, hu, -, huv⟩ := (hV t ht).exists_tendsto_seq (hn t ht)
      (fun _ hf ↦ ((hCb hf).1.mono (𝓕.le t)).measurable) (hdir t ht)
    have hbound (n : ℕ) : ∀ᵐ ω ∂Q, ‖u n ω‖ ≤ C := by
      have hbQ : ∀ᵐ ω ∂Q, 0 ≤ u n ω ∧ u n ω ≤ C := (heq Q hQ).ac.ae_le (hCb (hu n)).2
      filter_upwards [hbQ] with ω hω
      simpa only [Real.norm_of_nonneg hω.1] using hω.2
    refine ⟨u, hu, (integrable_and_tendsto_setIntegral_of_dominated_convergence
      (fun n ↦ ((hCb (hu n)).1.mono (𝓕.le t)).aestronglyMeasurable)
      ⟨fun _ ↦ C, integrable_const _, hbound⟩
      ((heq Q hQ).ac.ae_le huv)).2⟩
  have hsuper (Q : Measure Ω) (hQ : Q ∈ 𝒬) : Supermartingale X 𝓕 Q := by
    have := (heq Q hQ).isProb
    apply supermartingale_of_setIntegral_le hXad fun t ↦ hXQ Q hQ _ (min_le_right t T)
    intro s t hst A hA
    rcases le_total T s with hTs | hs
    · simp only [X, min_eq_right hTs, min_eq_right (hTs.trans hst), le_rfl]
    · obtain ⟨u, hu, hlu⟩ := hstep (min_le_right t T) Q hQ
      simp only [X, min_eq_left hs]
      exact le_of_tendsto' (hlu A) fun n ↦ htransfer (le_min hst hs) (min_le_right t T) Q hQ
        hA (hu n)
  have hmean (Q : Measure Ω) (hQ : Q ∈ 𝒬) : ∫ ω, X 0 ω ∂Q ≤ v := by
    have := (heq Q hQ).isProb
    obtain ⟨u, hu, hlu⟩ := hstep (zero_le (a := T)) Q hQ
    have hu0 := hlu univ
    simp only [setIntegral_univ] at hu0
    simp only [X, min_eq_left (zero_le (a := T))]
    refine le_of_tendsto' hu0 fun n ↦ ?_
    obtain ⟨R, hR, θ, hθ, he⟩ := hu n
    obtain ⟨W, hW, hEq, hw⟩ := hfollow 0 zero_le Q hQ R hR θ hθ
    have := (heq W hW).isProb
    rw [he, integral_eq_of_agree (𝓕.le 0) (fun A hA ↦ (hEq A hA).symm)
      stronglyMeasurable_condExp.measurable,
      integral_congr_ae ((heq W hW).ac.ae_le hw.symm), integral_condExp (𝓕.le 0)]
    exact hval W hW θ
  have hreward (t : ℝ≥0) : Z (min t T) ≤ᵐ[P] X t := by
    obtain ⟨Q, hQ⟩ := hne
    have := (heq Q hQ).isProb
    let θ := StoppingRule.constant 𝓕 T (min t T) (min_le_right t T)
    have hm := condExp_of_stronglyMeasurable (𝓕.le (min t T)) (ha (min t T)) (hi Q hQ θ)
    change Z (min t T) ≤ᵐ[P] V (min t T)
    rw [← hm]
    exact (hV _ (min_le_right t T)).le _ ⟨Q, hQ, θ, fun _ ↦ le_rfl, rfl⟩
  obtain ⟨U, hUa, hUc, hU, hUb, hUd, hUX, hUlim⟩ := exists_cadlag_common_majorant hne heq hsuper
    (fun t ↦ hXb _ (min_le_right t T)) hr hreward
  refine ⟨U, hUa, hUc, fun Q hQ ↦ ⟨(hU Q hQ).1, (hU Q hQ).2.trans (hmean Q hQ)⟩, hUb, hUd, ?_⟩
  intro s hs
  have hle : U s ≤ᵐ[P] V s := by simpa only [X, min_eq_left hs] using hUX s
  refine ⟨((hUa s).mono (𝓕.le s)).measurable.aemeasurable, ?_, fun g hg hupper ↦
    hle.trans ((hV s hs).least g hg hupper)⟩
  rintro _ ⟨Q, hQ, θ, hθ, rfl⟩
  have := (heq Q hQ).isProb
  obtain ⟨w, hw, hwt, hwu⟩ := hUlim s
  let η (n : ℕ) : StoppingRule 𝓕 T := {
    time := fun ω ↦ max (θ.time ω) (min (w n) T)
    stopping := by
      simpa only [WithTop.coe_max] using θ.stopping.max (isStoppingTime_const _ (min (w n) T))
    le_horizon := fun ω ↦ max_le (θ.le_horizon ω) (min_le_right _ _) }
  have hηlim (ω : Ω) : Tendsto (fun n ↦ Z ((η n).time ω) ω) atTop (𝓝 (Z (θ.time ω) ω)) := by
    refine (continuousWithinAt_Ioi_iff_Ici.1 (hr ω (θ.time ω))).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun n ↦ le_max_left _ _⟩)
    simpa only [η, min_eq_left hs, max_eq_left (hθ ω)] using
      (tendsto_const_nhds (x := θ.time ω)).max
        ((hwt.mono_right nhdsWithin_le_nhds).min (tendsto_const_nhds (x := T)))
  have hηC (n : ℕ) : ∀ᵐ ω ∂Q, ‖Z ((η n).time ω) ω‖ ≤ C := .of_forall fun ω ↦ by
    have h := hb _ ((η n).le_horizon ω) ω
    simpa only [Real.norm_of_nonneg h.1] using h.2
  have hZlim := (integrable_and_tendsto_setIntegral_of_dominated_convergence
    (fun n ↦ (hi Q hQ (η n)).aestronglyMeasurable) ⟨fun _ ↦ C, integrable_const _, hηC⟩
    (.of_forall hηlim)).2
  refine (heq Q hQ).ac'.ae_le (condExp_le_of_setIntegral_le (𝓕.le s) (hi Q hQ θ)
    ((hU Q hQ).1.integrable s) (hUa s).aestronglyMeasurable fun A hA ↦ ?_)
  refine le_of_tendsto_of_tendsto' (hZlim A) (hwu Q hQ A) fun n ↦ ?_
  have hA' := 𝓕.mono (le_min (hw n).le hs) _ hA
  rw [← setIntegral_condExp (𝓕.le (min (w n) T)) (hi Q hQ (η n)) hA']
  have hη (ω : Ω) : min (w n) T ≤ (η n).time ω := le_max_right _ _
  exact integral_mono_ae integrable_condExp.integrableOn
    (hXQ Q hQ _ (min_le_right _ _)).integrableOn (ae_restrict_of_ae ((heq Q hQ).ac.ae_le
      ((hV _ (min_le_right (w n) T)).le _ ⟨Q, hQ, η n, hη, rfl⟩)))

end MathFinLib
