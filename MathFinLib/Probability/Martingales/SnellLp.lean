/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Martingales.ContinuousSnell
public import MathFinLib.Probability.Martingales.Semimartingale.PredictableBracket
import MathFinLib.Probability.Analysis.RightContinuousModification
import MathFinLib.Probability.Martingales.CondExpConvergence
import MathFinLib.Probability.Martingales.DoobLp
import MathFinLib.Probability.Analysis.FatouLowerBound
import MathFinLib.Probability.Martingales.DominatedLimit
import MathFinLib.Probability.Martingales.RobustSnell.Aggregation
import MathFinLib.Probability.Martingales.RobustSnell.Restart
import MathFinLib.Probability.Martingales.SnellLpLimits
import MathFinLib.Probability.Martingales.Semimartingale.CommonSupermartingale
import BrownianMotion.StochasticIntegral.OptionalSampling

/-!
# Aggregating continuous exercise values at stopping times

A right-continuous version of the deterministic one-law exercise values also gives the
conditional values at bounded stopping times, when both processes have integrable path bounds.

## Main results

* `isSnellEnvelope_of_conditionalExerciseValues`: deterministic conditional exercise values
  identify the Snell envelope at stopping times.
* `IsSnellEnvelope.ae_le_supermartingale_of_integrable_supUpTo`: the one-law envelope is
  below every càdlàg supermartingale majorant of an integrably bounded reward.
* `exists_isSnellEnvelope_of_memLp_supUpTo`: a signed càdlàg reward whose running norm supremum is
  in `Lᵖ`, `p > 1`, has a càdlàg Snell envelope whose running norm supremum is also in `Lᵖ`.
* `Supermartingale.integrable_and_setIntegral_le_of_finite_stopping`: optional sampling on a
  finite grid without path regularity.
* `Supermartingale.integrableOn_and_setIntegral_le_of_bounded_stopping`: an integrable pathwise
  lower bound suffices to sample from a deterministic date.
* `Supermartingale.stoppedProcess_of_nonneg`: stopping preserves nonnegative supermartingales.

## References

* [G. Peskir and A. Shiryaev, *Optimal Stopping and Free-Boundary Problems*][PeskirShiryaev2006]

## Tags

Snell envelope, stopping time, continuous-time optimal stopping, MSC 60G40, MSC 91G20
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal MeasureTheory.Filtration

namespace MathFinLib

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} {T : ℝ≥0} {Z V : ℝ≥0 → Ω → ℝ}

private theorem stoppedExercise_measurable (ha : StronglyAdapted 𝓕 Z)
    (hr : ∀ ω, IsRightContinuous (Z · ω)) {τ : Ω → ℝ≥0} (hτ : τ ∈ stoppingTimes 𝓕 0 T) :
    StronglyMeasurable[hτ.1.measurableSpace] (fun ω ↦ Z (τ ω) ω) := by
  change StronglyMeasurable[hτ.1.measurableSpace] (stoppedValue Z fun ω ↦ (τ ω : WithTop ℝ≥0))
  exact stronglyMeasurable_stoppedValue (ha.isStronglyProgressive_of_rightContinuous hr) hr hτ.1

omit [IsProbabilityMeasure P] in
private theorem stoppedExercise_integrable (ha : StronglyAdapted 𝓕 Z)
    (hr : ∀ ω, IsRightContinuous (Z · ω)) {G : Ω → ℝ} (hi : Integrable G P)
    (hb : ∀ᵐ ω ∂P, ∀ t ≤ T, ‖Z t ω‖ ≤ G ω) {τ : Ω → ℝ≥0}
    (hτ : τ ∈ stoppingTimes 𝓕 0 T) : Integrable (fun ω ↦ Z (τ ω) ω) P :=
  hi.mono' ((stoppedExercise_measurable ha hr hτ).mono hτ.1.measurableSpace_le).aestronglyMeasurable
    (hb.mono fun ω hω ↦ hω _ (hτ.2 ω).2)

omit [IsProbabilityMeasure P] in
private theorem stoppedExercise_tendsto_setIntegral (ha : StronglyAdapted 𝓕 Z)
    (hr : ∀ ω, IsRightContinuous (Z · ω)) {G : Ω → ℝ} (hi : Integrable G P)
    (hb : ∀ᵐ ω ∂P, ∀ t ≤ T, ‖Z t ω‖ ≤ G ω) {τ : Ω → ℝ≥0} {η : ℕ → Ω → ℝ≥0}
    (hη : ∀ n, η n ∈ stoppingTimes 𝓕 0 T)
    (hlim : ∀ ω, Tendsto (fun n ↦ η n ω) atTop (𝓝[≥] τ ω)) (A : Set Ω) :
    Tendsto (fun n ↦ ∫ ω in A, Z (η n ω) ω ∂P) atTop (𝓝 (∫ ω in A, Z (τ ω) ω ∂P)) :=
  (integrable_and_tendsto_setIntegral_of_dominated_convergence
    (fun n ↦ (stoppedExercise_integrable ha hr hi hb (hη n)).aestronglyMeasurable)
    ⟨G, hi, fun n ↦ hb.mono fun ω hω ↦ hω _ ((hη n).2 ω).2⟩
    (.of_forall fun ω ↦ (continuousWithinAt_Ioi_iff_Ici.1 (hr ω (τ ω))).tendsto.comp
      (hlim ω))).2 A

omit [IsProbabilityMeasure P] in
private theorem oneLaw_deterministic_directed {s : ℝ≥0}
    (hi : ∀ θ : StoppingRule 𝓕 T, Integrable (fun ω ↦ Z (θ.time ω) ω) P) :
    ∀ f ∈ conditionalExerciseValues 𝓕 {P} s T Z, ∀ g ∈ conditionalExerciseValues 𝓕 {P} s T Z,
      ∃ h ∈ conditionalExerciseValues 𝓕 {P} s T Z, f ≤ᵐ[P] h ∧ g ≤ᵐ[P] h := by
  classical
  rintro _ ⟨Q, hQ, θ, hθ, rfl⟩ _ ⟨R, hR, τ, hτ, rfl⟩
  have hQP : Q = P := mem_singleton_iff.1 hQ
  have hRP : R = P := mem_singleton_iff.1 hR
  subst Q R
  let x : Ω → ℝ := fun ω ↦ Z (θ.time ω) ω
  let y : Ω → ℝ := fun ω ↦ Z (τ.time ω) ω
  let B : Set Ω := {ω | P[y | 𝓕 s] ω ≤ P[x | 𝓕 s] ω}
  have hB : MeasurableSet[𝓕 s] B := measurableSet_le stronglyMeasurable_condExp.measurable
    stronglyMeasurable_condExp.measurable
  let ρ : StoppingRule 𝓕 T :=
    { time := B.piecewise θ.time τ.time
      stopping := by
        have h := θ.stopping.piecewise_of_le τ.stopping (i := s)
          (fun ω ↦ WithTop.coe_le_coe.2 (hθ ω)) (fun ω ↦ WithTop.coe_le_coe.2 (hτ ω)) hB
        convert h using 1
        ext ω
        by_cases hω : ω ∈ B
        · simp only [piecewise_eq_of_mem _ _ _ hω]
        · simp only [piecewise_eq_of_notMem _ _ _ hω]
      le_horizon := fun ω ↦ by
        by_cases hω : ω ∈ B <;> simp [Set.piecewise, hω, θ.le_horizon, τ.le_horizon] }
  have hsρ (ω : Ω) : s ≤ ρ.time ω := by
    by_cases hω : ω ∈ B <;> simp [ρ, Set.piecewise, hω, hθ, hτ]
  have he : (fun ω ↦ Z (ρ.time ω) ω) = B.indicator x + Bᶜ.indicator y := by
    funext ω
    by_cases hω : ω ∈ B <;> simp [ρ, Set.piecewise, hω, x, y]
  have hm := 𝓕.le s _ hB
  have hsum := condExp_add ((hi θ).indicator hm) ((hi τ).indicator hm.compl) (𝓕 s)
  have hleft := condExp_indicator (hi θ) hB
  have hright := condExp_indicator (hi τ) hB.compl
  have hmax : P[(fun ω ↦ Z (ρ.time ω) ω) | 𝓕 s] =ᵐ[P]
      fun ω ↦ max (P[x | 𝓕 s] ω) (P[y | 𝓕 s] ω) := by
    rw [he]
    filter_upwards [hsum, hleft, hright] with ω h₁ h₂ h₃
    rw [h₁, Pi.add_apply, h₂, h₃]
    by_cases hω : ω ∈ B
    · have hyx : P[y | 𝓕 s] ω ≤ P[x | 𝓕 s] ω := hω
      simp [hω, max_eq_left hyx, x]
    · have hxy : P[x | 𝓕 s] ω ≤ P[y | 𝓕 s] ω := le_of_not_ge hω
      simp [hω, max_eq_right hxy, y]
  exact ⟨_, ⟨P, mem_singleton P, ρ, hsρ, rfl⟩, hmax.mono fun ω h ↦ h ▸ le_max_left _ _,
    hmax.mono fun ω h ↦ h ▸ le_max_right _ _⟩

private theorem setIntegral_stoppedExercise_le (hZa : StronglyAdapted 𝓕 Z)
    (hZr : ∀ ω, IsRightContinuous (Z · ω)) (hVa : StronglyAdapted 𝓕 V)
    (hVr : ∀ ω, IsRightContinuous (V · ω)) {G : Ω → ℝ} (hG : Integrable G P)
    (hZb : ∀ᵐ ω ∂P, ∀ t ≤ T, ‖Z t ω‖ ≤ G ω) (hVb : ∀ᵐ ω ∂P, ∀ t ≤ T, ‖V t ω‖ ≤ G ω)
    (hV : ∀ t ≤ T, IsEssSup P (conditionalExerciseValues 𝓕 {P} t T Z) (V t))
    {σ τ : Ω → ℝ≥0} (hσ : σ ∈ stoppingTimes 𝓕 0 T) (hτ : τ ∈ stoppingTimes 𝓕 0 T)
    (hfin : (range σ).Finite) (hle : σ ≤ τ) {A : Set Ω}
    (hA : MeasurableSet[hσ.1.measurableSpace] A) :
    (∫ ω in A, Z (τ ω) ω ∂P) ≤ ∫ ω in A, V (σ ω) ω ∂P := by
  classical
  have hAm := hσ.1.measurableSpace_le _ hA
  rw [setIntegral_eq_sum_of_finite_range (measurableSet_eq_const hσ.1) hfin hAm
    (stoppedExercise_integrable hZa hZr hG hZb hτ).integrableOn,
    setIntegral_eq_sum_of_finite_range (measurableSet_eq_const hσ.1) hfin hAm
      (stoppedExercise_integrable hVa hVr hG hVb hσ).integrableOn]
  refine Finset.sum_le_sum fun t ht ↦ ?_
  obtain ⟨ω, rfl⟩ := hfin.mem_toFinset.1 ht
  set t := σ ω
  have htT : t ≤ T := (hσ.2 ω).2
  let ρ : Ω → ℝ≥0 := fun x ↦ max t (τ x)
  have hρ := max_mem_stoppingTimes (const_mem_stoppingTimes 𝓕 zero_le htT) hτ
  have hE := measurableSet_inter_eq hσ.1 hA t
  have hEm := 𝓕.le t _ hE
  have hcond := (hV t htT).le _ ⟨P, mem_singleton P, ⟨ρ, hρ.1, fun x ↦ (hρ.2 x).2⟩,
    fun _ ↦ le_max_left _ _, rfl⟩
  calc
    _ = ∫ x in A ∩ {x | σ x = t}, Z (ρ x) x ∂P := by
      refine setIntegral_congr_fun hEm fun x hx ↦ ?_
      have hx' : t ≤ τ x := (show σ x = t from hx.2) ▸ hle x
      simp [ρ, max_eq_right hx']
    _ = ∫ x in A ∩ {x | σ x = t}, P[(fun x ↦ Z (ρ x) x) | 𝓕 t] x ∂P :=
      (setIntegral_condExp (𝓕.le t) (stoppedExercise_integrable hZa hZr hG hZb hρ) hE).symm
    _ ≤ ∫ x in A ∩ {x | σ x = t}, V t x ∂P :=
      integral_mono_ae integrable_condExp.integrableOn
        (stoppedExercise_integrable hVa hVr hG hVb
          (const_mem_stoppingTimes 𝓕 zero_le htT)).integrableOn
        (ae_restrict_of_ae hcond)
    _ = _ := setIntegral_congr_fun hEm fun x hx ↦ by rw [show σ x = t from hx.2]

private theorem setIntegral_stoppedExercise_le_upper (hZa : StronglyAdapted 𝓕 Z)
    (hZr : ∀ ω, IsRightContinuous (Z · ω)) (hVa : StronglyAdapted 𝓕 V)
    (hVr : ∀ ω, IsRightContinuous (V · ω)) {G : Ω → ℝ} (hG : Integrable G P)
    (hZb : ∀ᵐ ω ∂P, ∀ t ≤ T, ‖Z t ω‖ ≤ G ω) (hVb : ∀ᵐ ω ∂P, ∀ t ≤ T, ‖V t ω‖ ≤ G ω)
    (hV : ∀ t ≤ T, IsEssSup P (conditionalExerciseValues 𝓕 {P} t T Z) (V t))
    {σ : Ω → ℝ≥0} (hσ : σ ∈ stoppingTimes 𝓕 0 T) (hfin : (range σ).Finite)
    {A : Set Ω} (hA : MeasurableSet[hσ.1.measurableSpace] A) {c : ℝ}
    (hc : ∀ τ ∈ stoppingTimes 𝓕 0 T, σ ≤ τ → (∫ ω in A, Z (τ ω) ω ∂P) ≤ c) :
    (∫ ω in A, V (σ ω) ω ∂P) ≤ c := by
  classical
  have hAm := hσ.1.measurableSpace_le _ hA
  have he (t : ℝ≥0) (ht : t ≤ T) : ∃ θ : ℕ → StoppingRule 𝓕 T,
      (∀ n ω, t ≤ (θ n).time ω) ∧ ∀ B : Set Ω, MeasurableSet[𝓕 t] B →
        Tendsto (fun n ↦ ∫ ω in B, Z ((θ n).time ω) ω ∂P) atTop (𝓝 (∫ ω in B, V t ω ∂P)) := by
    have hS : (conditionalExerciseValues 𝓕 {P} t T Z).Nonempty :=
      ⟨_, P, mem_singleton P, .constant 𝓕 T T le_rfl, fun _ ↦ ht, rfl⟩
    have hmeas (f : Ω → ℝ) (hf : f ∈ conditionalExerciseValues 𝓕 {P} t T Z) : Measurable f := by
      obtain ⟨Q, hQ, θ, hθ, rfl⟩ := hf
      exact (stronglyMeasurable_condExp.mono (𝓕.le t)).measurable
    have hiθ (θ : StoppingRule 𝓕 T) : Integrable (fun ω ↦ Z (θ.time ω) ω) P :=
      stoppedExercise_integrable hZa hZr hG hZb ⟨θ.stopping, fun ω ↦ ⟨zero_le, θ.le_horizon ω⟩⟩
    obtain ⟨u, hu, hmono, hlu⟩ := (hV t ht).exists_tendsto_seq hS hmeas
      (oneLaw_deterministic_directed hiθ)
    have hp (n : ℕ) : ∃ θ : StoppingRule 𝓕 T, (∀ ω, t ≤ θ.time ω) ∧
        u n = P[(fun ω ↦ Z (θ.time ω) ω) | 𝓕 t] := by
      obtain ⟨Q, hQ, θ, hθ, hu⟩ := hu n
      have hQP : Q = P := mem_singleton_iff.1 hQ
      subst Q
      exact ⟨θ, hθ, hu⟩
    choose θ hθ huθ using hp
    have hui (n : ℕ) : Integrable (u n) P := by rw [huθ n]; exact integrable_condExp
    have hVi : Integrable (V t) P :=
      stoppedExercise_integrable hVa hVr hG hVb (const_mem_stoppingTimes 𝓕 zero_le ht)
    have hd (n : ℕ) : ∀ᵐ ω ∂P, ‖u n ω‖ ≤ ‖u 0 ω‖ + ‖V t ω‖ := by
      filter_upwards [hmono, (hV t ht).le _ (hu n)] with ω hm hh
      simp only [Real.norm_eq_abs]
      exact abs_le.2 ⟨by linarith [neg_abs_le (u 0 ω), hm (Nat.zero_le n), abs_nonneg (V t ω)],
        by linarith [le_abs_self (V t ω), abs_nonneg (u 0 ω)]⟩
    have hlim := (integrable_and_tendsto_setIntegral_of_dominated_convergence
      (fun n ↦ (hui n).aestronglyMeasurable) ⟨_, (hui 0).norm.add hVi.norm, hd⟩ hlu).2
    refine ⟨θ, hθ, fun B hB ↦ (hlim B).congr fun n ↦ ?_⟩
    rw [huθ n]
    exact setIntegral_condExp (𝓕.le t) (hiθ _) hB
  choose θ hθ hθlim using he
  let ρ (n : ℕ) (ω : Ω) : ℝ≥0 := (θ (σ ω) (hσ.2 ω).2 n).time ω
  have hρle (n : ℕ) : σ ≤ ρ n := fun ω ↦ hθ _ _ _ _
  have hρ (n : ℕ) : ρ n ∈ stoppingTimes 𝓕 0 T := by
    refine ⟨fun r ↦ ?_, fun ω ↦ ⟨zero_le, (θ _ _ n).le_horizon ω⟩⟩
    have heq : {ω | (ρ n ω : WithTop ℝ≥0) ≤ r} =
        ⋃ t ∈ hfin.toFinset, ⋃ ht : t ≤ T, {ω | σ ω = t} ∩
          {ω | ((θ t ht n).time ω : WithTop ℝ≥0) ≤ r} := by
      ext ω
      simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, exists_prop]
      refine ⟨fun h ↦ ⟨σ ω, hfin.mem_toFinset.2 (mem_range_self _), (hσ.2 ω).2, rfl, h⟩, ?_⟩
      rintro ⟨t, _, ht, he, h⟩
      simpa only [ρ, he] using h
    rw [heq]
    refine Finset.measurableSet_biUnion _ fun t _ ↦ MeasurableSet.iUnion fun ht ↦ ?_
    rcases le_or_gt t r with htr | htr
    · have hm : MeasurableSet[𝓕 t] {ω | σ ω = t} := by
        simpa only [WithTop.coe_inj] using hσ.1.measurableSet_eq t
      exact (𝓕.mono htr _ hm).inter ((θ t ht n).stopping r)
    · have he : {ω | σ ω = t} ∩ {ω | ((θ t ht n).time ω : WithTop ℝ≥0) ≤ r} = ∅ :=
        eq_empty_of_forall_notMem fun ω h ↦
          htr.not_ge ((hθ t ht n ω).trans (WithTop.coe_le_coe.1 h.2))
      rw [he]
      exact @MeasurableSet.empty Ω (𝓕 r)
  let S := hfin.toFinset
  have htT (t : ℝ≥0) (ht : t ∈ S) : t ≤ T := by
    obtain ⟨ω, rfl⟩ := hfin.mem_toFinset.1 ht
    exact (hσ.2 ω).2
  have hlim (t : ℝ≥0) (ht : t ∈ S) : Tendsto
      (fun n ↦ ∫ ω in A ∩ {ω | σ ω = t}, Z (ρ n ω) ω ∂P) atTop
      (𝓝 (∫ ω in A ∩ {ω | σ ω = t}, V (σ ω) ω ∂P)) := by
    have hm := measurableSet_inter_eq hσ.1 hA t
    have hEm := 𝓕.le t _ hm
    rw [setIntegral_congr_fun (g := V t) hEm (fun ω hω ↦ by rw [show σ ω = t from hω.2])]
    refine (hθlim t (htT t ht) _ hm).congr fun n ↦ ?_
    exact setIntegral_congr_fun hEm fun ω hω ↦ by simp only [ρ, show σ ω = t from hω.2]
  rw [setIntegral_eq_sum_of_finite_range (measurableSet_eq_const hσ.1) hfin hAm
    (stoppedExercise_integrable hVa hVr hG hVb hσ).integrableOn]
  refine le_of_tendsto' (tendsto_finsetSum S hlim) fun n ↦ ?_
  rw [← setIntegral_eq_sum_of_finite_range (measurableSet_eq_const hσ.1) hfin hAm
    (stoppedExercise_integrable hZa hZr hG hZb (hρ n)).integrableOn]
  exact hc _ (hρ n) (hρle n)

private theorem finite_range_capped_dyadicAfter {τ : Ω → ℝ≥0}
    (hτ : ∀ ω, τ ω ≤ T) (n : ℕ) :
    (range fun ω ↦ min (dyadicAfter n (τ ω)) T).Finite := by
  refine ((finite_range_dyadicAfter hτ n).image fun t ↦ min t T).subset ?_
  rintro _ ⟨ω, rfl⟩
  exact ⟨dyadicAfter n (τ ω), mem_range_self ω, rfl⟩

/-- **Stopping-time Snell aggregation.** A right-continuous adapted version of the deterministic
conditional exercise values identifies the one-law Snell envelope at every stopping time bounded
by `T`, provided the reward and the version are dominated on the horizon by an integrable variable.
No Doob–Meyer decomposition or regularity of the underlying sample space is required. -/
theorem isSnellEnvelope_of_conditionalExerciseValues [𝓕.IsRightContinuous]
    (hZa : StronglyAdapted 𝓕 Z) (hZr : ∀ ω, IsRightContinuous (Z · ω))
    (hVa : StronglyAdapted 𝓕 V) (hVr : ∀ ω, IsRightContinuous (V · ω))
    {G : Ω → ℝ} (hG : Integrable G P)
    (hZb : ∀ᵐ ω ∂P, ∀ t ≤ T, ‖Z t ω‖ ≤ G ω) (hVb : ∀ᵐ ω ∂P, ∀ t ≤ T, ‖V t ω‖ ≤ G ω)
    (hV : ∀ t ≤ T, IsEssSup P (conditionalExerciseValues 𝓕 {P} t T Z) (V t)) :
    IsSnellEnvelope 𝓕 {P} T Z V := by
  classical
  intro Q hQ σ hσ
  have hQP : Q = P := mem_singleton_iff.1 hQ
  subst Q
  rw [conditionalRewards_singleton]
  let K := {f : Ω → ℝ | ∃ τ ∈ stoppingTimes 𝓕 0 T, σ ≤ τ ∧
      f = P[(fun ω ↦ Z (τ ω) ω) | hσ.1.measurableSpace]}
  let σn (n : ℕ) (ω : Ω) : ℝ≥0 := min (dyadicAfter n (σ ω)) T
  have hs' : σ ∈ stoppingTimes 𝓕.rightCont 0 T := by
    rwa [Filtration.IsRightContinuous.eq]
  have hσn (n : ℕ) : σn n ∈ stoppingTimes 𝓕 0 T := by
    refine ⟨?_, fun ω ↦ ⟨zero_le, min_le_right _ _⟩⟩
    simpa only [σn, WithTop.coe_min] using (isStoppingTime_dyadicAfter hs' n).min_const T
  have hfin (n : ℕ) : (range (σn n)).Finite :=
    finite_range_capped_dyadicAfter (fun ω ↦ (hσ.2 ω).2) n
  have hle (n : ℕ) : σ ≤ σn n := fun ω ↦ le_min (lt_dyadicAfter n (σ ω)).le (hσ.2 ω).2
  have hlim (ω : Ω) : Tendsto (fun n ↦ σn n ω) atTop (𝓝[≥] σ ω) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun n ↦ hle n ω⟩
    simpa only [σn, min_eq_left (hσ.2 ω).2] using
      ((tendsto_dyadicAfter (σ ω)).mono_right nhdsWithin_le_nhds).min
        (tendsto_const_nhds (x := T))
  have hAm {A : Set Ω} (hA : MeasurableSet[hσ.1.measurableSpace] A) (n : ℕ) :
      MeasurableSet[(hσn n).1.measurableSpace] A :=
    hσ.1.measurableSpace_mono (hσn n).1 (fun ω ↦ WithTop.coe_le_coe.2 (hle n ω)) _ hA
  have hm := hσ.1.measurableSpace_le
  have hVi := stoppedExercise_integrable hVa hVr hG hVb hσ
  have hupper : ∀ f ∈ K, f ≤ᵐ[P] fun ω ↦ V (σ ω) ω := by
    rintro _ ⟨τ, hτ, hστ, rfl⟩
    refine condExp_le_of_setIntegral_le hm (stoppedExercise_integrable hZa hZr hG hZb hτ) hVi
      (stoppedExercise_measurable hVa hVr hσ).aestronglyMeasurable fun A hA ↦ ?_
    have hτn (n : ℕ) := max_mem_stoppingTimes hτ (hσn n)
    have hτlim (ω : Ω) : Tendsto (fun n ↦ max (τ ω) (σn n ω)) atTop (𝓝[≥] τ ω) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun _ ↦ le_max_left _ _⟩
      simpa only [max_eq_left (hστ ω)] using (tendsto_const_nhds (x := τ ω)).max
        ((hlim ω).mono_right nhdsWithin_le_nhds)
    exact le_of_tendsto_of_tendsto' (stoppedExercise_tendsto_setIntegral hZa hZr hG hZb hτn hτlim A)
      (stoppedExercise_tendsto_setIntegral hVa hVr hG hVb hσn hlim A) fun n ↦
        setIntegral_stoppedExercise_le hZa hZr hVa hVr hG hZb hVb hV (hσn n) (hτn n)
          (hfin n) (fun _ ↦ le_max_right _ _) (hAm hA n)
  have hcn : Nonempty K := ⟨⟨_, σ, hσ, le_rfl, rfl⟩⟩
  have hKm (f : K) : StronglyMeasurable[hσ.1.measurableSpace] f.val := by
    obtain ⟨τ, hτ, hle, he⟩ := f.2
    rw [he]
    exact stronglyMeasurable_condExp
  have hrange : range (fun f : K ↦ f.val) = K := by
    ext f
    exact ⟨fun ⟨g, e⟩ ↦ e ▸ g.2, fun hf ↦ ⟨⟨f, hf⟩, rfl⟩⟩
  let : Nonempty K := hcn
  obtain ⟨W, hWm, hW⟩ := exists_isEssSup hm (fun f : K ↦ f.val) hKm
    (fun f ↦ hupper f.val f.2)
  rw [hrange] at hW
  have hWV := hW.least _ hVi.aemeasurable hupper
  let J := P[(fun ω ↦ Z (σ ω) ω) | hσ.1.measurableSpace]
  have hlow : J ≤ᵐ[P] W := hW.le _ ⟨σ, hσ, le_rfl, rfl⟩
  have hWi : Integrable W P := by
    have hi : Integrable J P := integrable_condExp
    refine (hi.norm.add hVi.norm).mono' (hWm.mono hm).aestronglyMeasurable ?_
    filter_upwards [hWV, hlow] with ω h₁ h₂
    simp only [Pi.add_apply, Real.norm_eq_abs]
    exact abs_le.2 ⟨by linarith [neg_abs_le (J ω), abs_nonneg (V (σ ω) ω)],
      by linarith [le_abs_self (V (σ ω) ω), abs_nonneg (J ω)]⟩
  have hVW : (fun ω ↦ V (σ ω) ω) ≤ᵐ[P] W := by
    have htest (A : Set Ω) (hA : MeasurableSet[hσ.1.measurableSpace] A) :
        (∫ ω in A, V (σ ω) ω ∂P) ≤ ∫ ω in A, W ω ∂P := by
      refine le_of_tendsto' (stoppedExercise_tendsto_setIntegral hVa hVr hG hVb hσn hlim A)
        fun n ↦ ?_
      refine setIntegral_stoppedExercise_le_upper hZa hZr hVa hVr hG hZb hVb hV
        (hσn n) (hfin n) (hAm hA n) fun τ hτ hστ ↦ ?_
      rw [← setIntegral_condExp hm (stoppedExercise_integrable hZa hZr hG hZb hτ) hA]
      exact integral_mono_ae integrable_condExp.integrableOn hWi.integrableOn
        (ae_restrict_of_ae (hW.le _ ⟨τ, hτ, (hle n).trans hστ, rfl⟩))
    have hc := condExp_le_of_setIntegral_le hm hVi hWi hWm.aestronglyMeasurable htest
    rwa [condExp_of_stronglyMeasurable hm (stoppedExercise_measurable hVa hVr hσ) hVi] at hc
  exact hW.congr (hWV.antisymm hVW)

omit [IsProbabilityMeasure P] in
private theorem memLp_supUpTo_of_lintegral {p : ℝ} (hp : 0 < p)
    (ha : StronglyAdapted 𝓕 Z) (hc : ∀ ω, IsCadlag (Z · ω))
    (hi : (∫⁻ ω, supUpTo T Z ω ^ p ∂P) < ⊤) :
    MemLp (fun ω ↦ (supUpTo T Z ω).toReal) (ENNReal.ofReal p) P := by
  have hm : AEStronglyMeasurable (fun ω ↦ (supUpTo T Z ω).toReal) P :=
    ((measurable_supUpTo ha (fun ω ↦ (hc ω).isRightContinuous) T).mono
    (𝓕.le T) le_rfl).ennreal_toReal.aestronglyMeasurable
  refine (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
    (ENNReal.ofReal_ne_zero_iff.2 hp) ENNReal.ofReal_ne_top hm).2 ?_
  rw [ENNReal.toReal_ofReal hp.le]
  calc
    _ = ∫⁻ ω, supUpTo T Z ω ^ p ∂P := by
      refine lintegral_congr fun ω ↦ ?_
      rw [Real.eNorm_of_nonneg ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (supUpTo_lt_top (hc ω) T).ne]
    _ < ⊤ := hi

/-- A càdlàg martingale with an `Lᵖ` terminal value has an `Lᵖ` running norm supremum, `p > 1`. -/
theorem memLp_supUpTo_of_martingale {p : ℝ} (hp : 1 < p)
    (hZ : Martingale Z 𝓕 P) (hc : ∀ ω, IsCadlag (Z · ω)) (hi : MemLp (Z T) (ENNReal.ofReal p) P) :
    MemLp (fun ω ↦ (supUpTo T Z ω).toReal) (ENNReal.ofReal p) P := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  refine memLp_supUpTo_of_lintegral hp0 hZ.stronglyAdapted hc ?_
  have hterm := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top
    (ENNReal.ofReal_ne_zero_iff.2 hp0) ENNReal.ofReal_ne_top hi.eLpNorm_lt_top
  rw [ENNReal.toReal_ofReal hp0.le] at hterm
  have hdoob : (∫⁻ ω, supUpTo T Z ω ^ p ∂P) ≤
      ENNReal.ofReal ((p / (p - 1)) ^ p) * (∫⁻ ω, ‖Z T ω‖ₑ ^ p ∂P) := by
    simpa only [supUpTo, iSup_subtype, mem_Iic] using
      hZ.lintegral_iSup_le_enorm_rpow_le T (fun ω ↦ (hc ω).isRightContinuous) hp
  exact hdoob.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hterm)

/-- **The one-law continuous Snell envelope in `Lᵖ`.** An adapted càdlàg reward whose running
norm supremum has a finite `p`-th moment, `p > 1`, has a càdlàg supermartingale envelope with an
`Lᵖ` running norm supremum. It gives the conditional exercise value at every bounded stopping
time and its initial mean is the stopping value. Initial information need not be trivial here. -/
theorem exists_isSnellEnvelope_of_memLp_supUpTo [𝓕.IsComplete P] [𝓕.IsRightContinuous]
    {p : ℝ} (hp : 1 < p) (hZa : StronglyAdapted 𝓕 Z) (hZc : ∀ ω, IsCadlag (Z · ω))
    (hG : MemLp (fun ω ↦ (supUpTo T Z ω).toReal) (ENNReal.ofReal p) P) :
    ∃ V : ℝ≥0 → Ω → ℝ, Supermartingale V 𝓕 P ∧ (∀ ω, IsCadlag (V · ω)) ∧
      MemLp (fun ω ↦ (supUpTo T V ω).toReal) (ENNReal.ofReal p) P ∧
      (∀ᵐ ω ∂P, ∀ t ≤ T, Z t ω ≤ V t ω) ∧ IsSnellEnvelope 𝓕 {P} T Z V ∧
      (∫ ω, V 0 ω ∂P) = stoppingValue P 𝓕 Z T := by
  let G : Ω → ℝ := fun ω ↦ (supUpTo T Z ω).toReal
  have hp₁ : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.2 hp.le
  have hGi : Integrable G P := hG.integrable hp₁
  have hZr (ω : Ω) := (hZc ω).isRightContinuous
  have hZb (t : ℝ≥0) (ht : t ≤ T) (ω : Ω) : ‖Z t ω‖ ≤ G ω :=
    norm_le_toReal_supUpTo (hZc ω) ht
  let C : ℝ≥0 → Ω → ℝ := fun t ↦ P[G | 𝓕 t]
  have hC : Martingale C 𝓕 P := martingale_condExp G 𝓕 P
  let K := cadlagModifReal C
  have hKa : StronglyAdapted 𝓕 K := stronglyAdapted_cadlagModifReal hC.isRealQuasimartingale
  have hK : Martingale K 𝓕 P := hC.congr hKa fun t ↦ (hC.cadlagModifReal_ae_eq t).symm
  have hKc (ω : Ω) : IsCadlag (K · ω) := isCadlag_cadlagModifReal ω
  have hKr (ω : Ω) := (hKc ω).isRightContinuous
  have hKe (t : ℝ≥0) : K t =ᵐ[P] P[G | 𝓕 t] := hC.cadlagModifReal_ae_eq t
  have hKp : MemLp (fun ω ↦ (supUpTo T K ω).toReal) (ENNReal.ofReal p) P :=
    memLp_supUpTo_of_martingale hp hK hKc ((hG.condExp hp₁).ae_eq (hKe T).symm)
  let H : Ω → ℝ := fun ω ↦ G ω + (supUpTo T K ω).toReal
  have hHp : MemLp H (ENNReal.ofReal p) P := hG.add hKp
  have hHi := hHp.integrable hp₁
  have hKG : ∀ᵐ ω ∂P, ∀ t ≤ T, ‖Z t ω‖ ≤ K t ω := by
    refine ae_forall_mem_le_of_isRightContinuousOn (s := Iic T)
      (.of_forall fun ω ↦ ((hZr ω).continuous_comp continuous_norm).isRightContinuousOn)
      (.of_forall fun ω ↦ (hKr ω).isRightContinuousOn) fun t ht ↦ ?_
    have hZi : Integrable (fun ω ↦ ‖Z t ω‖) P :=
      hGi.mono' ((hZa t).mono (𝓕.le t)).norm.aestronglyMeasurable (.of_forall fun ω ↦ by
        simpa only [norm_norm] using hZb t ht ω)
    have h := condExp_mono (m := 𝓕 t) hZi hGi (.of_forall fun ω ↦ hZb t ht ω)
    rw [condExp_of_stronglyMeasurable (𝓕.le t) (hZa t).norm hZi] at h
    exact h.trans (hKe t).symm.le
  let B : ℝ≥0 → Ω → ℝ := fun t ω ↦ max (Z t ω + K t ω) 0
  have hBa : StronglyAdapted 𝓕 B := fun t ↦ by
    have hconst : StronglyMeasurable[𝓕 t] (fun _ : Ω ↦ (0 : ℝ)) := stronglyMeasurable_const
    exact @StronglyMeasurable.sup Ω ℝ _ _ (𝓕 t) _ _ _ ((hZa t).add (hKa t)) hconst
  have hBr (ω : Ω) : IsRightContinuous (B · ω) := fun t ↦
    ((hZr ω t).add (hKr ω t)).max continuous_const.continuousWithinAt
  have hB0 (t : ℝ≥0) (_ : t ≤ T) (ω : Ω) : 0 ≤ B t ω := le_max_right _ _
  have hBb : ∀ᵐ ω ∂P, ∀ t ≤ T, ‖B t ω‖ ≤ H ω := .of_forall fun ω t ht ↦ by
    rw [Real.norm_of_nonneg (hB0 t ht ω)]
    exact max_le ((Real.le_norm_self _).trans ((norm_add_le _ _).trans
      (add_le_add (hZb t ht ω) (norm_le_toReal_supUpTo (hKc ω) ht)))) (by
      exact add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  have hBsum : ∀ᵐ ω ∂P, ∀ t ≤ T, B t ω = Z t ω + K t ω := by
    filter_upwards [hKG] with ω h t ht
    exact max_eq_left (by linarith [h t ht, neg_abs_le (Z t ω), Real.norm_eq_abs (Z t ω)])
  have hBi (θ : StoppingRule 𝓕 T) : Integrable (fun ω ↦ B (θ.time ω) ω) P :=
    stoppedExercise_integrable hBa hBr hHi hBb ⟨θ.stopping, fun ω ↦ ⟨zero_le, θ.le_horizon ω⟩⟩
  have heq (Q : Measure Ω) (hQ : Q ∈ ({P} : Set (Measure Ω))) : IsEquivProbMeasure P Q := by
    have hQP : Q = P := mem_singleton_iff.1 hQ
    subst Q
    exact ⟨inferInstance, .rfl, .rfl⟩
  have htrunc (n : ℕ) : ∃ U : ℝ≥0 → Ω → ℝ, StronglyAdapted 𝓕 U ∧
      (∀ ω, IsCadlag (U · ω)) ∧
      (∀ Q ∈ ({P} : Set (Measure Ω)), Supermartingale U 𝓕 Q ∧ (∫ ω, U 0 ω ∂Q) ≤ ∫ ω, H ω ∂P) ∧
      (∀ t, 0 ≤ᵐ[P] U t) ∧ (∀ᵐ ω ∂P, ∀ t ≤ T, min (B t ω) (n : ℝ) ≤ U t ω) ∧
      ∀ t ≤ T, IsEssSup P
        (conditionalExerciseValues 𝓕 {P} t T (fun t ω ↦ min (B t ω) n)) (U t) := by
    let D : ℝ≥0 → Ω → ℝ := fun t ω ↦ min (B t ω) n
    have hDa : StronglyAdapted 𝓕 D := fun t ↦ by
      have hconst : StronglyMeasurable[𝓕 t] (fun _ : Ω ↦ (n : ℝ)) := stronglyMeasurable_const
      exact @StronglyMeasurable.inf Ω ℝ _ _ (𝓕 t) _ _ _ (hBa t) hconst
    have hDr (ω : Ω) : IsRightContinuous (D · ω) := fun t ↦
      (hBr ω t).min continuous_const.continuousWithinAt
    have hDb (t : ℝ≥0) (ht : t ≤ T) (ω : Ω) : 0 ≤ D t ω ∧ D t ω ≤ (n : ℝ) :=
      ⟨le_min (hB0 t ht ω) (Nat.cast_nonneg _), min_le_right _ _⟩
    have hi (θ : StoppingRule 𝓕 T) : Integrable (fun ω ↦ D (θ.time ω) ω) P :=
      (hBi θ).inf (integrable_const _)
    have hf (s : ℝ≥0) (Q : Measure Ω) (hQ : Q ∈ ({P} : Set (Measure Ω)))
        (R : Measure Ω) (hR : R ∈ ({P} : Set (Measure Ω))) (θ : StoppingRule 𝓕 T) :
        ∃ W ∈ ({P} : Set (Measure Ω)), (∀ E, MeasurableSet[𝓕 s] E → W E = Q E) ∧
          W[(fun ω ↦ D (θ.time ω) ω) | 𝓕 s] =ᵐ[P]
            R[(fun ω ↦ D (θ.time ω) ω) | 𝓕 s] := by
      have hQP : Q = P := mem_singleton_iff.1 hQ
      have hRP : R = P := mem_singleton_iff.1 hR
      subst Q R
      exact ⟨P, mem_singleton _, fun _ _ ↦ rfl, .rfl⟩
    have hval (Q : Measure Ω) (hQ : Q ∈ ({P} : Set (Measure Ω))) (θ : StoppingRule 𝓕 T) :
        (∫ ω, D (θ.time ω) ω ∂Q) ≤ ∫ ω, H ω ∂P := by
      have hQP : Q = P := mem_singleton_iff.1 hQ
      subst Q
      exact (integral_mono (hi θ) (hBi θ) (fun _ ↦ min_le_left _ _)).trans
        (integral_mono_ae (hBi θ) hHi (hBb.mono fun ω hw ↦
          (Real.le_norm_self _).trans (hw _ (θ.le_horizon ω))))
    obtain ⟨U, hUa, hUc, hU, hUb, hUd, hUe⟩ := exists_bounded_exercise_majorant
      (singleton_nonempty P) heq hDa hDr hDb (fun _ _ ↦ oneLaw_deterministic_directed hi)
      (fun s _ Q hQ R hR θ _ ↦ hf s Q hQ R hR θ) hval
    exact ⟨U, hUa, hUc, hU, fun t ↦ (hUb t).mono fun _ h ↦ h.1, hUd, hUe⟩
  obtain ⟨U, hUa, hUc, hU, hUdom, hUess⟩ := exists_exercise_majorant_of_truncations
    (singleton_nonempty P) heq hB0 (fun Q hQ θ ↦ by
      have hQP : Q = P := mem_singleton_iff.1 hQ
      subst Q
      exact hBi θ) htrunc
  let V := U - K
  have hVs : Supermartingale V 𝓕 P := by
    simpa only [V, sub_eq_add_neg] using (hU P (mem_singleton P)).1.add hK.neg.supermartingale
  have hVc (ω : Ω) : IsCadlag (V · ω) := (hUc ω).sub (hKc ω)
  have hVr (ω : Ω) := (hVc ω).isRightContinuous
  have hVdom : ∀ᵐ ω ∂P, ∀ t ≤ T, Z t ω ≤ V t ω := by
    filter_upwards [hBsum, hUdom] with ω h₁ h₂ t ht
    change Z t ω ≤ U t ω - K t ω
    have h := h₁ t ht
    linarith [h₂ t ht]
  have hZi (θ : StoppingRule 𝓕 T) : Integrable (fun ω ↦ Z (θ.time ω) ω) P :=
    stoppedExercise_integrable hZa hZr hGi (.of_forall fun ω t ht ↦ hZb t ht ω)
      ⟨θ.stopping, fun ω ↦ ⟨zero_le, θ.le_horizon ω⟩⟩
  have hShift (t : ℝ≥0) (θ : StoppingRule 𝓕 T) (htθ : ∀ ω, t ≤ θ.time ω) :
      P[(fun ω ↦ B (θ.time ω) ω) | 𝓕 t] =ᵐ[P]
        P[(fun ω ↦ Z (θ.time ω) ω) | 𝓕 t] + K t := by
    have hθT (ω : Ω) : (θ.time ω : WithTop ℝ≥0) ≤ T := WithTop.coe_le_coe.2 (θ.le_horizon ω)
    have hKi : Integrable (fun ω ↦ K (θ.time ω) ω) P := integrable_condExp.congr
      (hK.stoppedValue_ae_eq_condExp_of_le_const' hKr θ.stopping hθT).symm
    have hKt : P[(fun ω ↦ K (θ.time ω) ω) | 𝓕 t] =ᵐ[P] K t := by
      refine (hK.condExp_stoppedValue_ae_eq_stoppedProcess hKr θ.stopping hθT t).trans
        (.of_forall fun ω ↦ ?_)
      rw [stoppedProcess_coe, min_eq_left (htθ ω)]
    exact (condExp_congr_ae (hBsum.mono fun ω h ↦ h _ (θ.le_horizon ω))).trans
      ((condExp_add (hZi θ) hKi (𝓕 t)).trans (Filter.EventuallyEq.rfl.add hKt))
  have hVess (t : ℝ≥0) (ht : t ≤ T) : IsEssSup P (conditionalExerciseValues 𝓕 {P} t T Z) (V t) := by
    refine ⟨((hVs.stronglyAdapted t).mono (𝓕.le t)).measurable.aemeasurable, ?_, ?_⟩
    · rintro _ ⟨Q, hQ, θ, hθ, rfl⟩
      have hQP : Q = P := mem_singleton_iff.1 hQ
      subst Q
      have h := (hUess t ht).le _ ⟨P, mem_singleton _, θ, hθ, rfl⟩
      filter_upwards [h, hShift t θ hθ] with ω h₁ h₂
      rw [h₂, Pi.add_apply] at h₁
      change P[(fun ω ↦ Z (θ.time ω) ω) | 𝓕 t] ω ≤ U t ω - K t ω
      linarith
    · intro f hf hupper
      have h := (hUess t ht).least (f + K t)
        (hf.add ((hKa t).mono (𝓕.le t)).measurable.aemeasurable)
        (by
          rintro _ ⟨Q, hQ, θ, hθ, rfl⟩
          have hQP : Q = P := mem_singleton_iff.1 hQ
          subst Q
          exact (hShift t θ hθ).le.trans
            ((hupper _ ⟨P, mem_singleton _, θ, hθ, rfl⟩).mono fun _ hw ↦ add_le_add hw le_rfl))
      filter_upwards [h] with ω hw
      change U t ω - K t ω ≤ f ω
      change U t ω ≤ f ω + K t ω at hw
      linarith
  have hVK (t : ℝ≥0) (ht : t ≤ T) : V t ≤ᵐ[P] K t := by
    apply (hVess t ht).least _ ((hKa t).mono (𝓕.le t)).measurable.aemeasurable
    rintro _ ⟨Q, hQ, θ, hθ, rfl⟩
    have hQP : Q = P := mem_singleton_iff.1 hQ
    subst Q
    exact (condExp_mono (hZi θ) hGi (.of_forall fun ω ↦
      (Real.le_norm_self _).trans (hZb _ (θ.le_horizon ω) ω))).trans (hKe t).symm.le
  have hVb : ∀ᵐ ω ∂P, ∀ t ≤ T, ‖V t ω‖ ≤ (supUpTo T K ω).toReal := by
    have hVK' := ae_forall_mem_le_of_isRightContinuousOn (s := Iic T)
      (.of_forall fun ω ↦ (hVr ω).isRightContinuousOn)
      (.of_forall fun ω ↦ (hKr ω).isRightContinuousOn) hVK
    filter_upwards [hVK', hVdom, hKG] with ω h₁ h₂ h₃ t ht
    have ht' := h₃ t ht
    have hnorm : ‖V t ω‖ ≤ K t ω := by
      rw [Real.norm_eq_abs] at ht' ⊢
      exact abs_le.2 ⟨((neg_le_neg ht').trans (neg_abs_le _)).trans (h₂ t ht), h₁ t ht⟩
    exact hnorm.trans ((Real.le_norm_self _).trans (norm_le_toReal_supUpTo (hKc ω) ht))
  have hVp : MemLp (fun ω ↦ (supUpTo T V ω).toReal) (ENNReal.ofReal p) P := by
    refine hKp.mono' (((measurable_supUpTo hVs.stronglyAdapted hVr T).mono
      (𝓕.le T) le_rfl).ennreal_toReal.aestronglyMeasurable) ?_
    filter_upwards [hVb] with ω h
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    have hsup : supUpTo T V ω ≤ supUpTo T K ω := by
      refine supUpTo_le_iff.2 fun t ht ↦ ?_
      rw [← ofReal_norm, ← ENNReal.ofReal_toReal (supUpTo_lt_top (hKc ω) T).ne]
      exact ENNReal.ofReal_le_ofReal (h t ht)
    exact ENNReal.toReal_mono (supUpTo_lt_top (hKc ω) T).ne hsup
  have hZbH : ∀ᵐ ω ∂P, ∀ t ≤ T, ‖Z t ω‖ ≤ H ω := .of_forall fun ω t ht ↦
    (hZb t ht ω).trans (le_add_of_nonneg_right ENNReal.toReal_nonneg)
  have hVbH : ∀ᵐ ω ∂P, ∀ t ≤ T, ‖V t ω‖ ≤ H ω :=
    hVb.mono fun ω h t ht ↦ (h t ht).trans (le_add_of_nonneg_left ENNReal.toReal_nonneg)
  have hVe := isSnellEnvelope_of_conditionalExerciseValues hZa hZr hVs.stronglyAdapted hVr
    hHi hZbH hVbH hVess
  refine ⟨V, hVs, hVc, hVp, hVdom, hVe, le_antisymm ?_ ?_⟩
  · have hσ := const_mem_stoppingTimes (Ω := Ω) 𝓕 le_rfl (zero_le (a := T))
    have hc (τ : Ω → ℝ≥0) (hτ : τ ∈ stoppingTimes 𝓕 0 T) :
        (∫ ω, Z (τ ω) ω ∂P) ≤ stoppingValue P 𝓕 Z T :=
      integral_le_stoppingValue (θ := ⟨τ, hτ.1, fun ω ↦ (hτ.2 ω).2⟩)
        (fun η _ ↦ integral_mono_ae (hZi η) hGi
          (.of_forall fun ω ↦ (Real.le_norm_self _).trans (hZb _ (η.le_horizon ω) ω))) (mem_univ _)
    simpa only [setIntegral_univ] using setIntegral_stoppedExercise_le_upper hZa hZr
      hVs.stronglyAdapted hVr hHi hZbH hVbH hVess hσ finite_range_const MeasurableSet.univ
      (fun τ hτ _ ↦ by simpa only [setIntegral_univ] using hc τ hτ)
  · refine stoppingValue_le univ_nonempty fun θ _ ↦ ?_
    rw [← integral_condExp (𝓕.le 0)]
    exact integral_mono_ae integrable_condExp (hVs.integrable 0)
      ((hVess 0 zero_le).le _ ⟨P, mem_singleton _, θ, fun _ ↦ zero_le, rfl⟩)

/-- At a finite-range stopping time no earlier than `s`, a supermartingale is integrable
and its integral on any event known at `s` is bounded by the integral of its date-`s` value. -/
theorem Supermartingale.integrable_and_setIntegral_le_of_finite_stopping
    (hU : Supermartingale V 𝓕 P) {s : ℝ≥0} {A : Set Ω}
    (hA : MeasurableSet[𝓕 s] A) (S : Finset ℝ≥0) :
    ∀ τ : Ω → ℝ≥0, IsStoppingTime 𝓕 (fun ω ↦ (τ ω : WithTop ℝ≥0)) →
      (∀ ω, s ≤ τ ω) → (∀ ω, τ ω = s ∨ τ ω ∈ S) →
      Integrable (fun ω ↦ V (τ ω) ω) P ∧
        (∫ ω in A, V (τ ω) ω ∂P) ≤ ∫ ω in A, V s ω ∂P := by
  classical
  induction S using Finset.induction_on_max with
  | empty =>
    intro τ hτ hs hS
    have he : τ = fun _ ↦ s := funext fun ω ↦ (hS ω).resolve_right (Finset.notMem_empty _)
    rw [he]
    exact ⟨hU.integrable s, le_rfl⟩
  | insert r S hr ih =>
    intro τ hτ hs hS
    rcases le_or_gt r s with hrs | hsr
    · refine ih τ hτ hs fun ω ↦ ?_
      rcases hS ω with he | h
      · exact .inl he
      rcases Finset.mem_insert.1 h with he | he
      · exact .inl (le_antisymm (he.trans_le hrs) (hs ω))
      · exact .inr he
    have hn : (insert s S).Nonempty := ⟨s, Finset.mem_insert_self _ _⟩
    let b := (insert s S).max' hn
    have hb : b ∈ insert s S := Finset.max'_mem _ _
    have hsb : s ≤ b := Finset.le_max' _ _ (Finset.mem_insert_self _ _)
    have hbr : b ≤ r := by
      refine (Finset.max'_le_iff _ _).2 fun u hu ↦ ?_
      rcases Finset.mem_insert.1 hu with rfl | hu
      · exact hsr.le
      · exact (hr u hu).le
    let η (ω : Ω) := min (τ ω) b
    have hη : IsStoppingTime 𝓕 fun ω ↦ (η ω : WithTop ℝ≥0) := by
      simpa only [η, WithTop.coe_min] using hτ.min_const b
    have hηS (ω : Ω) : η ω = s ∨ η ω ∈ S := by
      rcases hS ω with h | h
      · exact .inl (by simp only [η, h, min_eq_left hsb])
      rcases Finset.mem_insert.1 h with h | h
      · rw [show η ω = b by simp only [η, h, min_eq_right hbr]]
        exact Finset.mem_insert.1 hb
      · have htb : τ ω ≤ b := Finset.le_max' (insert s S) (τ ω) (Finset.mem_insert_of_mem h)
        exact .inr (by simpa only [η, min_eq_left htb] using h)
    obtain ⟨hi, hle⟩ := ih η hη (fun ω ↦ le_min (hs ω) hsb) hηS
    let D := {ω | b < τ ω}
    have hD : MeasurableSet[𝓕 b] D := by
      simpa only [WithTop.coe_lt_coe] using hτ.measurableSet_gt b
    have hDm := 𝓕.le b _ hD
    have hDτ {ω : Ω} (hw : ω ∈ D) : τ ω = r := by
      have hbt : b < τ ω := hw
      rcases hS ω with h | h
      · exact (hbt.not_ge (h.trans_le hsb)).elim
      rcases Finset.mem_insert.1 h with h | h
      · exact h
      · exact (hbt.not_ge (Finset.le_max' _ _ (Finset.mem_insert_of_mem h))).elim
    have hDη {ω : Ω} (hw : ω ∈ D) : η ω = b := min_eq_right (le_of_lt hw)
    have hDc {ω : Ω} (hw : ω ∉ D) : η ω = τ ω := min_eq_left (le_of_not_gt hw)
    have hτi : Integrable (fun ω ↦ V (τ ω) ω) P := by
      refine (((hU.integrable r).indicator hDm).add (hi.indicator hDm.compl)).congr
        (.of_forall fun ω ↦ ?_)
      by_cases hw : ω ∈ D
      · simp [hw, hDτ hw]
      · simp [hw, hDc hw]
    refine ⟨hτi, le_trans ?_ hle⟩
    rw [← integral_inter_add_sdiff (s := A) hDm hτi.integrableOn,
      ← integral_inter_add_sdiff (s := A) hDm hi.integrableOn]
    have hAm := 𝓕.le s _ hA
    have haD := hAm.inter hDm
    rw [setIntegral_congr_fun (f := fun ω ↦ V (τ ω) ω) (g := V r) haD (fun ω hw ↦
        congrArg (fun t ↦ V t ω) (hDτ hw.2)),
      setIntegral_congr_fun (f := fun ω ↦ V (η ω) ω) (g := V b) haD (fun ω hw ↦
        congrArg (fun t ↦ V t ω) (hDη hw.2)),
      setIntegral_congr_fun (f := fun ω ↦ V (η ω) ω) (g := fun ω ↦ V (τ ω) ω)
        (hAm.diff hDm) (fun ω hw ↦ congrArg (fun t ↦ V t ω) (hDc hw.2))]
    exact add_le_add (hU.setIntegral_le hbr ((𝓕.mono hsb _ hA).inter hD)) le_rfl

/-- Optional sampling from a deterministic date for a right-continuous supermartingale with an
integrable lower bound on the finite horizon. Uniform integrability of the stopped values is not
needed. -/
theorem Supermartingale.integrableOn_and_setIntegral_le_of_bounded_stopping
    [𝓕.IsRightContinuous] (hV : Supermartingale V 𝓕 P)
    (hr : ∀ ω, IsRightContinuous (V · ω)) {G : Ω → ℝ} (hGi : Integrable G P)
    (hG : ∀ᵐ ω ∂P, ∀ t ≤ T, G ω ≤ V t ω)
    {s : ℝ≥0} {τ : Ω → ℝ≥0} (hτ : τ ∈ stoppingTimes 𝓕 0 T) (hs : ∀ ω, s ≤ τ ω)
    {A : Set Ω} (hA : MeasurableSet[𝓕 s] A) :
    IntegrableOn (fun ω ↦ V (τ ω) ω) A P ∧
      (∫ ω in A, V (τ ω) ω ∂P) ≤ ∫ ω in A, V s ω ∂P := by
  classical
  let η (n : ℕ) (ω : Ω) := min (dyadicAfter n (τ ω)) T
  have hτ' : τ ∈ stoppingTimes 𝓕.rightCont 0 T := by rwa [Filtration.IsRightContinuous.eq]
  have hη (n : ℕ) : η n ∈ stoppingTimes 𝓕 0 T := by
    refine ⟨?_, fun _ ↦ ⟨zero_le, min_le_right _ _⟩⟩
    simpa only [η, WithTop.coe_min] using (isStoppingTime_dyadicAfter hτ' n).min_const T
  have hle (n : ℕ) (ω : Ω) : τ ω ≤ η n ω :=
    le_min (lt_dyadicAfter n (τ ω)).le (hτ.2 ω).2
  have hfin (n : ℕ) : (range (η n)).Finite :=
    finite_range_capped_dyadicAfter (fun ω ↦ (hτ.2 ω).2) n
  have hηlim (ω : Ω) : Tendsto (fun n ↦ η n ω) atTop (𝓝[≥] τ ω) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun n ↦ hle n ω⟩
    simpa only [η, min_eq_left (hτ.2 ω).2] using
      ((tendsto_dyadicAfter (τ ω)).mono_right nhdsWithin_le_nhds).min (tendsto_const_nhds (x := T))
  have htest (n : ℕ) := Supermartingale.integrable_and_setIntegral_le_of_finite_stopping hV hA
    (hfin n).toFinset (η n) (hη n).1 (fun ω ↦ (hs ω).trans (hle n ω))
    (fun ω ↦ .inr ((hfin n).mem_toFinset.2 (mem_range_self ω)))
  exact integrable_and_integral_le_of_tendsto (fun n ↦ (htest n).1.integrableOn)
    hGi.integrableOn (fun n ↦ ae_restrict_of_ae (hG.mono fun ω hω ↦ hω _ ((hη n).2 ω).2))
    (.of_forall fun n ↦ (htest n).2) tendsto_const_nhds
    (.of_forall fun ω ↦ (continuousWithinAt_Ioi_iff_Ici.1 (hr ω (τ ω))).tendsto.comp (hηlim ω))

/-- A nonnegative right-continuous supermartingale remains a supermartingale when stopped.
At a deterministic starting date, only the paths that have not yet stopped require sampling. -/
theorem Supermartingale.stoppedProcess_of_nonneg [𝓕.IsRightContinuous]
    (hV : Supermartingale V 𝓕 P) (hr : ∀ ω, IsRightContinuous (V · ω))
    (hV₀ : ∀ᵐ ω ∂P, ∀ t, 0 ≤ V t ω) {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime 𝓕 σ) :
    Supermartingale (stoppedProcess V σ) 𝓕 P := by
  let θ (t : ℝ≥0) (ω : Ω) := (min (t : WithTop ℝ≥0) (σ ω)).untopA
  have hθ (t : ℝ≥0) : θ t ∈ stoppingTimes 𝓕 0 t := by
    refine ⟨?_, fun ω ↦ ⟨zero_le, WithTop.coe_le_coe.1 ((coe_untopA_min _ _).trans_le
      (min_le_left _ _))⟩⟩
    have he : (fun ω ↦ (θ t ω : WithTop ℝ≥0)) = fun ω ↦ min (σ ω) (t : WithTop ℝ≥0) :=
      funext fun ω ↦ (coe_untopA_min t (σ ω)).trans (min_comm _ _)
    exact he.symm ▸ hσ.min_const t
  have hi (t : ℝ≥0) : Integrable (stoppedProcess V σ t) P := by
    have h := (Supermartingale.integrableOn_and_setIntegral_le_of_bounded_stopping hV hr
      (G := fun _ ↦ 0) (integrable_const _) (hV₀.mono fun _ hω u _ ↦ hω u)
      (hθ t) (fun _ ↦ zero_le) (A := univ) MeasurableSet.univ).1
    change Integrable (fun ω ↦ V (θ t ω) ω) P
    exact integrableOn_univ.mp h
  refine supermartingale_of_setIntegral_le (stronglyAdapted_stoppedProcess hV.stronglyAdapted
    hr hσ) hi fun s t hst A hA ↦ ?_
  let B := {ω | (s : WithTop ℝ≥0) < σ ω}
  have hB : MeasurableSet[𝓕 s] B := hσ.measurableSet_gt s
  have hBm := 𝓕.le s _ hB
  have hAm := 𝓕.le s _ hA
  let τ (ω : Ω) := max s (θ t ω)
  have hτ : τ ∈ stoppingTimes 𝓕 0 t := by
    refine ⟨?_, fun ω ↦ ⟨zero_le, max_le hst ((hθ t).2 ω).2⟩⟩
    simpa only [τ, WithTop.coe_max] using (isStoppingTime_const 𝓕 s).max (hθ t).1
  have h := (Supermartingale.integrableOn_and_setIntegral_le_of_bounded_stopping hV hr
    (G := fun _ ↦ 0) (integrable_const _) (hV₀.mono fun _ hω u _ ↦ hω u)
    hτ (fun _ ↦ le_max_left _ _) (hA.inter hB)).2
  rw [← integral_inter_add_sdiff hBm (hi t).integrableOn,
    ← integral_inter_add_sdiff hBm (hi s).integrableOn]
  apply add_le_add
  · rw [setIntegral_congr_fun (hAm.inter hBm) (g := fun ω ↦ V (τ ω) ω) (fun ω hω ↦ by
        have hst' : s ≤ θ t ω := WithTop.coe_le_coe.1
          ((le_min (WithTop.coe_le_coe.2 hst) (show _ < σ ω from hω.2).le).trans_eq
            (coe_untopA_min t (σ ω)).symm)
        simp only [τ, max_eq_right hst', θ, stoppedProcess]),
      setIntegral_congr_fun (hAm.inter hBm) (g := V s) (fun ω hω ↦
        stoppedProcess_eq_of_le (show _ < σ ω from hω.2).le)]
    exact h
  · exact (setIntegral_congr_fun (hAm.diff hBm) fun ω hω ↦ by
      have hσs : σ ω ≤ s := not_lt.1 hω.2
      rw [stoppedProcess_eq_of_ge (hσs.trans (WithTop.coe_le_coe.2 hst)),
        stoppedProcess_eq_of_ge hσs]).le

/-- Minimality of the one-law Snell envelope among càdlàg supermartingale majorants. The
competing majorant need not be of class D: a lower bound for its stopped values is supplied
by the integrable running norm supremum of the reward. -/
theorem IsSnellEnvelope.ae_le_supermartingale_of_integrable_supUpTo [𝓕.IsRightContinuous]
    (hV : IsSnellEnvelope 𝓕 {P} T Z V)
    (hVr : ∀ ω, IsRightContinuous (V · ω)) (hZa : StronglyAdapted 𝓕 Z)
    (hZc : ∀ ω, IsCadlag (Z · ω))
    (hGi : Integrable (fun ω ↦ (supUpTo T Z ω).toReal) P)
    {U : ℝ≥0 → Ω → ℝ} (hU : Supermartingale U 𝓕 P)
    (hUr : ∀ ω, IsRightContinuous (U · ω))
    (hUd : ∀ᵐ ω ∂P, ∀ t ≤ T, Z t ω ≤ U t ω) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, V t ω ≤ U t ω := by
  classical
  refine ae_forall_mem_le_of_isRightContinuousOn (s := Iic T)
    (.of_forall fun ω ↦ (hVr ω).isRightContinuousOn)
    (.of_forall fun ω ↦ (hUr ω).isRightContinuousOn) fun s hs ↦ ?_
  have hsT : s ≤ T := hs
  have hσ := const_mem_stoppingTimes (Ω := Ω) 𝓕 zero_le hsT
  have h := hV P (mem_singleton P) (fun _ ↦ s) hσ
  rw [conditionalRewards_singleton] at h
  apply h.least _ ((hU.stronglyAdapted s).mono (𝓕.le s)).measurable.aemeasurable
  rintro _ ⟨τ, hτ, hστ, rfl⟩
  have hτσ : (fun _ : Ω ↦ s) ≤ τ := hστ
  have hsmeas : hσ.1.measurableSpace = 𝓕 s := IsStoppingTime.measurableSpace_const _ _
  rw [hsmeas]
  have hZb : ∀ᵐ ω ∂P, ∀ t ≤ T, ‖Z t ω‖ ≤ (supUpTo T Z ω).toReal := .of_forall
    fun ω t ht ↦ norm_le_toReal_supUpTo (hZc ω) ht
  have hZr (ω : Ω) := (hZc ω).isRightContinuous
  refine condExp_le_of_setIntegral_le (𝓕.le s) (stoppedExercise_integrable hZa hZr hGi hZb hτ)
    (hU.integrable s) (hU.stronglyAdapted s).aestronglyMeasurable fun A hA ↦ ?_
  have hUbd : ∀ᵐ ω ∂P, ∀ t ≤ T, -(supUpTo T Z ω).toReal ≤ U t ω := by
    filter_upwards [hUd, hZb] with ω h₁ h₂ t ht
    have hneg : -‖Z t ω‖ ≤ Z t ω := by simpa only [Real.norm_eq_abs] using neg_abs_le (Z t ω)
    exact (neg_le_neg (h₂ t ht)).trans (hneg.trans (h₁ t ht))
  have hint := Supermartingale.integrableOn_and_setIntegral_le_of_bounded_stopping hU
    hUr hGi.neg hUbd hτ hτσ hA
  exact (integral_mono_ae (stoppedExercise_integrable hZa hZr hGi hZb hτ).integrableOn hint.1
    (ae_restrict_of_ae (hUd.mono fun ω hω ↦ hω _ (hτ.2 ω).2))).trans hint.2

end MathFinLib
