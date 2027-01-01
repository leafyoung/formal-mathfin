/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.AmericanSuperhedge
public import MathFinLib.Probability.Martingales.ContinuousSnell
import MathFinLib.Probability.Analysis.AtomLaws
import MathFinLib.Probability.Analysis.RightContinuousModification
import MathFinLib.Probability.Martingales.DensityConditionalExpectation
import MathFinLib.Probability.Martingales.Semimartingale.CommonSupermartingale
import BrownianMotion.StochasticIntegral.DoobMeyerClassDL

/-!
# American exercise and attainable superhedges in continuous markets

Separating laws can be pasted at a deterministic date, and on an event known at that date.
Pastings make the conditional values of a bounded exercise payoff upward directed. The resulting
càdlàg common supermartingale majorant has an optional decomposition in the traded assets.

## Main results

* `exists_separatingLaw_paste_condExp`: conditioning recovers the continuation law after pasting.
* `separatingLaw_restrict_add_restrict_compl`: switch between agreeing laws on a known event.
* `stoppingValue_isLeast_martingale_bound_of_bounded`: the one-law martingale dual is attained.
* `Market.americanPrice_isLeast_admissible_hedge`: the supremum of exercise prices over local
  pricing laws is the least initial capital of a hedge covering all exercise dates.

## References

* [D. O. Kramkov, *Optional decomposition of supermartingales*][Kramkov1996], Theorem 3.3
* [L. C. G. Rogers, *Monte Carlo valuation of American options*][Rogers2002]

## Tags

American exercise, optional decomposition, optimal stopping, law pasting, MSC 91G20
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set MathFinLib.Contracts
open scoped NNReal ENNReal MeasureTheory.Filtration

namespace MathFinLib

variable {Ω ι : Type*} [Fintype ι] {m : MeasurableSpace Ω}
  {𝓕 : Filtration ℝ≥0 m} {P Q R : Measure Ω} [IsProbabilityMeasure P] [𝓕.IsComplete P]
  {S : ι → ℝ≥0 → Ω → ℝ} {s T : ℝ≥0}

/-- A pasted separating law agrees with the first law at the pasting date and has the same
conditional expectations there as the continuation law. -/
theorem exists_separatingLaw_paste_condExp (hS : ∀ i, IsIntegrator 𝓕 P (S i)) (hs : s ≤ T)
    (hQ : Q ∈ Payoff.separatingLaws P (admissibleGains 𝓕 P S T))
    (hR : R ∈ Payoff.separatingLaws P (admissibleGains 𝓕 P S T)) :
    ∃ W ∈ Payoff.separatingLaws P (admissibleGains 𝓕 P S T),
      (∀ A, MeasurableSet[𝓕 s] A → W A = Q A) ∧
      ∀ f : Ω → ℝ, Integrable f W → Integrable f R → W[f | 𝓕 s] =ᵐ[P] R[f | 𝓕 s] := by
  obtain ⟨Z, hZ, hZ0, hWQ, hW⟩ := exists_separatingLaw_paste hS hs hQ hR
  let W := R.withDensity Z
  let k : Ω → ℝ := fun ω ↦ (Z ω).toReal
  have := hR.1.isProb
  have : IsProbabilityMeasure W := hW.1.isProb
  have hk : StronglyMeasurable[𝓕 s] k := hZ.ennreal_toReal.stronglyMeasurable
  have hkm := (hk.mono (𝓕.le s)).measurable
  have hk0 (ω : Ω) : 0 ≤ k ω := ENNReal.toReal_nonneg
  have hk' : ∀ᵐ ω ∂R, 0 < k ω := hZ0.mono fun _ h ↦ ENNReal.toReal_pos h.1 h.2
  have hkW : W = R.withDensity (fun ω ↦ ENNReal.ofReal (k ω)) :=
    withDensity_congr_ae (hZ0.mono fun _ h ↦ (ENNReal.ofReal_toReal h.2).symm)
  have hki : Integrable k R := by
    refine integrable_toReal_of_lintegral_ne_top (hZ.mono (𝓕.le s) le_rfl).aemeasurable ?_
    have hu := withDensity_apply (μ := R) Z MeasurableSet.univ
    rw [Measure.restrict_univ, show R.withDensity Z = W from rfl, measure_univ] at hu
    rw [← hu]
    exact ENNReal.one_ne_top
  refine ⟨W, hW, hWQ, fun f hf hfR ↦ hR.1.ac'.ae_le ?_⟩
  have hbayes := condExp_mul_density_ae_eq (𝓕.le s) hkm hk0 hki hkW hf
  rw [condExp_of_stronglyMeasurable (𝓕.le s) hk hki] at hbayes
  have hprod : Integrable (fun ω ↦ k ω * f ω) R := by
    have hf' := (integrable_withDensity_iff_integrable_smul₀' hkm.aemeasurable.ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).1 (hkW ▸ hf)
    simpa only [ENNReal.toReal_ofReal (hk0 _), smul_eq_mul] using hf'
  have hpull := condExp_mul_of_stronglyMeasurable_left hk hprod hfR
  filter_upwards [hbayes, hpull, hk'] with ω h₁ h₂ hω
  exact mul_left_cancel₀ hω.ne' (h₁.symm.trans h₂)

/-- An event at `s` can choose between two separating laws that agree at `s`. The conditional
gain after that date has nonpositive mean on each of the two parts of the event partition. -/
theorem separatingLaw_restrict_add_restrict_compl (hs : s ≤ T)
    (hQ : Q ∈ Payoff.separatingLaws P (admissibleGains 𝓕 P S T))
    (hR : R ∈ Payoff.separatingLaws P (admissibleGains 𝓕 P S T))
    {A : Set Ω} (hA : MeasurableSet[𝓕 s] A)
    (hQR : ∀ B, MeasurableSet[𝓕 s] B → Q B = R B) :
    Q.restrict A + R.restrict Aᶜ ∈ Payoff.separatingLaws P (admissibleGains 𝓕 P S T) := by
  have := hQ.1.isProb
  have := hR.1.isProb
  have hAm := 𝓕.le s _ hA
  let D := Q.restrict A + R.restrict Aᶜ
  have hD : IsProbabilityMeasure D := by
    constructor
    change (Q.restrict A + R.restrict Aᶜ) univ = 1
    rw [add_apply, Measure.restrict_apply MeasurableSet.univ,
      Measure.restrict_apply MeasurableSet.univ, univ_inter, univ_inter, ← hQR _ hA.compl,
      measure_add_measure_compl hAm, measure_univ]
  have hDQ : Q.restrict A ≪ P := Measure.restrict_le_self.absolutelyContinuous.trans hQ.1.ac
  have hDR : R.restrict Aᶜ ≪ P := Measure.restrict_le_self.absolutelyContinuous.trans hR.1.ac
  have hPDQ : P.restrict A ≪ D := (hQ.1.ac'.restrict A).trans
    (Measure.le_add_right le_rfl).absolutelyContinuous
  have hPDR : P.restrict Aᶜ ≪ D := (hR.1.ac'.restrict Aᶜ).trans
    (Measure.le_add_left le_rfl).absolutelyContinuous
  have hDP : D ≪ P := by
    intro E hE
    simp only [D, add_apply, hDQ hE, hDR hE, add_zero]
  refine ⟨⟨hD, hDP, ?_⟩, ?_⟩
  · intro E hE
    rw [← Measure.restrict_add_restrict_compl hAm (μ := P), add_apply,
      hPDQ hE, hPDR hE, add_zero]
  rintro _ ⟨a, Y, hY, rfl⟩
  have hYQ := hY.supermartingale hQ
  have hYR := hY.supermartingale hR
  have hiQ : Integrable (Y T) Q := by simpa only [min_self] using hYQ.integrable T
  have hiR : Integrable (Y T) R := by simpa only [min_self] using hYR.integrable T
  have hiQa : Integrable (Y T) (Q.restrict A) := hiQ.integrableOn
  have hiRa : Integrable (Y T) (R.restrict Aᶜ) := hiR.integrableOn
  refine ⟨hiQa.add_measure hiRa, ?_⟩
  have hqA := hYQ.setIntegral_le hs hA
  have hrAc := hYR.setIntegral_le hs hA.compl
  simp only [min_self, min_eq_left hs] at hqA hrAc
  have hYs : Integrable (Y s) Q := by simpa only [min_eq_left hs] using hYQ.integrable s
  have he := setIntegral_eq_of_forall_measurableSet (𝓕.le s) hQR (hY.stronglyMeasurable s) hA.compl
  have hmean := hYQ.setIntegral_le (zero_le (a := s)) MeasurableSet.univ
  simp only [setIntegral_univ, min_eq_left hs, min_eq_left (zero_le (a := T))] at hmean
  have hY0 : ∫ ω, Y 0 ω ∂Q = 0 := integral_eq_zero_of_ae
    (hQ.1.ac.ae_le hY.exists_integrand.choose_spec.zero_ae_eq)
  rw [← he] at hrAc
  have hle := add_le_add hqA hrAc
  rw [integral_add_compl hAm hYs] at hle
  rw [integral_add_measure hiQa hiRa]
  exact hle.trans (hmean.trans_eq hY0)

variable {Z : ℝ≥0 → Ω → ℝ}

omit [IsProbabilityMeasure P] [𝓕.IsComplete P] in
/-- Two conditional exercise values under separating laws can be improved on simultaneously.
Choose both the continuation law and the exercise rule on the event where the first value is
greater, using only information available at `s`. -/
theorem conditionalExerciseValues_directed {L : Set (Measure Ω)}
    (heq : ∀ Q ∈ L, IsEquivProbMeasure P Q)
    (hfollow : ∀ Q ∈ L, ∀ R ∈ L, ∀ θ : StoppingRule 𝓕 T, (∀ ω, s ≤ θ.time ω) →
      ∃ W ∈ L, (∀ A, MeasurableSet[𝓕 s] A → W A = Q A) ∧
        W[(fun ω ↦ Z (θ.time ω) ω) | 𝓕 s] =ᵐ[P] R[(fun ω ↦ Z (θ.time ω) ω) | 𝓕 s])
    (hchoose : ∀ Q ∈ L, ∀ R ∈ L, ∀ B, MeasurableSet[𝓕 s] B →
      (∀ A, MeasurableSet[𝓕 s] A → Q A = R A) → Q.restrict B + R.restrict Bᶜ ∈ L)
    (ha : StronglyAdapted 𝓕 Z) (hr : ∀ ω, IsRightContinuous (Z · ω)) {C : ℝ}
    (hb : ∀ t ≤ T, ∀ ω, ‖Z t ω‖ ≤ C) :
    let K := conditionalExerciseValues 𝓕 L s T Z
    ∀ f ∈ K, ∀ g ∈ K, ∃ h ∈ K, f ≤ᵐ[P] h ∧ g ≤ᵐ[P] h := by
  classical
  let payoff (θ : StoppingRule 𝓕 T) : Ω → ℝ := fun ω ↦ Z (θ.time ω) ω
  have hi (Q : Measure Ω) (hQ : Q ∈ L) (θ : StoppingRule 𝓕 T) : Integrable (payoff θ) Q := by
    have := (heq Q hQ).isProb
    exact integrable_stoppingRule_reward ha hr hb θ
  dsimp only
  rintro _ ⟨Q, hQ, θ, hθ, rfl⟩ _ ⟨R, hR, τ, hτ, rfl⟩
  have := (heq Q hQ).isProb
  obtain ⟨R', hR', hAgree, hCond⟩ := hfollow Q hQ R hR τ hτ
  have := (heq R' hR').isProb
  let B : Set Ω := {ω | R[payoff τ | 𝓕 s] ω ≤ Q[payoff θ | 𝓕 s] ω}
  have hB : MeasurableSet[𝓕 s] B := measurableSet_le stronglyMeasurable_condExp.measurable
    stronglyMeasurable_condExp.measurable
  have hBm := 𝓕.le s _ hB
  let W := Q.restrict B + R'.restrict Bᶜ
  have hW : W ∈ L := hchoose Q hQ R' hR' B hB fun _ hA ↦ (hAgree _ hA).symm
  have := (heq W hW).isProb
  let η : StoppingRule 𝓕 T := {
    time := B.piecewise θ.time τ.time
    stopping := by
      have h := θ.stopping.piecewise_of_le τ.stopping (i := s)
        (fun ω ↦ WithTop.coe_le_coe.mpr (hθ ω)) (fun ω ↦ WithTop.coe_le_coe.mpr (hτ ω)) hB
      convert h using 1
      ext ω
      by_cases hω : ω ∈ B
      · simp only [piecewise_eq_of_mem _ _ _ hω]
      · simp only [piecewise_eq_of_notMem _ _ _ hω]
    le_horizon := fun ω ↦ by
      by_cases hω : ω ∈ B
      · simpa only [piecewise_eq_of_mem _ _ _ hω] using θ.le_horizon ω
      · simpa only [piecewise_eq_of_notMem _ _ _ hω] using τ.le_horizon ω }
  have hη (ω : Ω) : s ≤ η.time ω := by
    change s ≤ B.piecewise θ.time τ.time ω
    by_cases hω : ω ∈ B <;> simp [hω, hθ, hτ]
  have hleft : W.restrict B = Q.restrict B := by
    simp [W, Measure.restrict_add, Measure.restrict_restrict hBm]
  have hright : W.restrict Bᶜ = R'.restrict Bᶜ := by
    simp [W, Measure.restrict_add, hBm.compl, Measure.restrict_restrict]
  have h1 : W[payoff η | 𝓕 s] =ᵐ[P.restrict B] Q[payoff θ | 𝓕 s] := by
    have hW' := condExp_restrict_ae_eq_restrict (𝓕.le s) hB (hi W hW η)
    rw [hleft] at hW'
    have hpay : payoff η =ᵐ[Q.restrict B] payoff θ := by
      filter_upwards [ae_restrict_mem hBm] with ω hω
      simp [payoff, η, hω]
    exact ((heq Q hQ).ac'.restrict B).ae_le ((hW'.symm.trans (condExp_congr_ae hpay)).trans
      (condExp_restrict_ae_eq_restrict (𝓕.le s) hB (hi Q hQ θ)))
  have h2 : W[payoff η | 𝓕 s] =ᵐ[P.restrict Bᶜ] R'[payoff τ | 𝓕 s] := by
    have hW' := condExp_restrict_ae_eq_restrict (𝓕.le s) hB.compl (hi W hW η)
    rw [hright] at hW'
    have hpay : payoff η =ᵐ[R'.restrict Bᶜ] payoff τ := by
      filter_upwards [ae_restrict_mem hBm.compl] with ω hω
      simp [payoff, η, show ω ∉ B from hω]
    exact ((heq R' hR').ac'.restrict Bᶜ).ae_le ((hW'.symm.trans (condExp_congr_ae hpay)).trans
      (condExp_restrict_ae_eq_restrict (𝓕.le s) hB.compl (hi R' hR' τ)))
  have h3 : R'[payoff τ | 𝓕 s] =ᵐ[P] R[payoff τ | 𝓕 s] := hCond
  have hmax : W[payoff η | 𝓕 s] =ᵐ[P]
      fun ω ↦ max (Q[payoff θ | 𝓕 s] ω) (R[payoff τ | 𝓕 s] ω) := by
    filter_upwards [(ae_restrict_iff' hBm).1 h1, (ae_restrict_iff' hBm.compl).1 h2, h3]
      with ω h1ω h2ω h3ω
    by_cases hω : ω ∈ B
    · rw [max_eq_left (show R[payoff τ | 𝓕 s] ω ≤ Q[payoff θ | 𝓕 s] ω from hω)]
      exact h1ω hω
    · rw [max_eq_right (le_of_lt (show R[payoff τ | 𝓕 s] ω > Q[payoff θ | 𝓕 s] ω from
        lt_of_not_ge hω))]
      exact (h2ω hω).trans h3ω
  exact ⟨_, ⟨W, hW, η, hη, rfl⟩, hmax.mono fun ω h ↦ h ▸ le_max_left _ _,
    hmax.mono fun ω h ↦ h ▸ le_max_right _ _⟩

/-- **Attained one-law martingale dual.** For a bounded nonnegative adapted right-continuous
reward, the stopping value is the smallest expected bound on all rewards minus a zero-initial
martingale. The attaining bound is the initial value of a càdlàg exercise majorant. -/
theorem stoppingValue_isLeast_martingale_bound_of_bounded [𝓕.IsRightContinuous]
    (ha : StronglyAdapted 𝓕 Z) (hr : ∀ ω, IsRightContinuous (Z · ω)) {C : ℝ}
    (hb : ∀ t ≤ T, ∀ ω, 0 ≤ Z t ω ∧ Z t ω ≤ C) :
    IsLeast {v : ℝ | ∃ (N : ℝ≥0 → Ω → ℝ) (U : Ω → ℝ), Martingale N 𝓕 P ∧
      (∀ ω, IsRightContinuous (N · ω)) ∧ N 0 =ᵐ[P] 0 ∧ Integrable U P ∧
      (∀ᵐ ω ∂P, ∀ t ≤ T, Z t ω - N t ω ≤ U ω) ∧ (∫ ω, U ω ∂P) = v}
      (stoppingValue P 𝓕 Z T) := by
  let L : Set (Measure Ω) := {P}
  have heq (Q : Measure Ω) (hQ : Q ∈ L) : IsEquivProbMeasure P Q := by
    have hQP : Q = P := mem_singleton_iff.1 hQ
    subst Q
    exact ⟨inferInstance, .rfl, .rfl⟩
  have hf (s : ℝ≥0) (Q : Measure Ω) (hQ : Q ∈ L) (R : Measure Ω) (hR : R ∈ L)
      (θ : StoppingRule 𝓕 T) (_ : ∀ ω, s ≤ θ.time ω) :
      ∃ W ∈ L, (∀ A, MeasurableSet[𝓕 s] A → W A = Q A) ∧
        W[(fun ω ↦ Z (θ.time ω) ω) | 𝓕 s] =ᵐ[P]
          R[(fun ω ↦ Z (θ.time ω) ω) | 𝓕 s] := by
    have hQP : Q = P := mem_singleton_iff.1 hQ
    have hRP : R = P := mem_singleton_iff.1 hR
    subst Q R
    exact ⟨P, mem_singleton _, fun _ _ ↦ rfl, .rfl⟩
  have hb' (t : ℝ≥0) (ht : t ≤ T) (ω : Ω) : ‖Z t ω‖ ≤ C := by
    rw [Real.norm_of_nonneg (hb t ht ω).1]
    exact (hb t ht ω).2
  have hi (θ : StoppingRule 𝓕 T) := integrable_stoppingRule_reward (P := P) ha hr hb' θ
  have hval (Q : Measure Ω) (hQ : Q ∈ L) (θ : StoppingRule 𝓕 T) :
      ∫ ω, Z (θ.time ω) ω ∂Q ≤ stoppingValue P 𝓕 Z T := by
    have hQP : Q = P := mem_singleton_iff.1 hQ
    subst Q
    refine integral_le_stoppingValue (C := C) (fun η _ ↦ ?_) (mem_univ θ)
    simpa using integral_mono (hi η) (integrable_const C) fun ω ↦ (hb _ (η.le_horizon ω) ω).2
  have hdir (s : ℝ≥0) (_ : s ≤ T) := conditionalExerciseValues_directed heq (hf s)
    (fun Q hQ R hR B hB _ ↦ by
      have hQP : Q = P := mem_singleton_iff.1 hQ
      have hRP : R = P := mem_singleton_iff.1 hR
      subst Q R
      rw [Measure.restrict_add_restrict_compl (𝓕.le s B hB)]
      exact mem_singleton P) ha hr hb'
  obtain ⟨V, hVa, hVc, hV, hVb, hVdom, -⟩ := exists_bounded_exercise_majorant
    (singleton_nonempty P) heq ha hr hb hdir (fun s _ ↦ hf s) hval
  obtain ⟨hVs, hVmean⟩ := hV P (mem_singleton P)
  have hbound : ∀ᵐ ω ∂P, ∀ t, 0 ≤ V t ω ∧ V t ω ≤ C := by
    have hrc : ∀ᵐ ω ∂P, IsRightContinuousOn (V · ω) univ :=
      .of_forall fun ω ↦ (hVc ω).isRightContinuous.isRightContinuousOn
    have hc (x : ℝ) : ∀ᵐ _ω ∂P, IsRightContinuousOn (fun _ : ℝ≥0 ↦ x) univ :=
      .of_forall fun _ ↦ continuous_const.isRightContinuous.isRightContinuousOn
    have hl := ae_forall_mem_le_of_isRightContinuousOn (hc 0) hrc
      fun t _ ↦ (hVb t).mono fun _ h ↦ h.1
    have hu := ae_forall_mem_le_of_isRightContinuousOn hrc (hc C)
      fun t _ ↦ (hVb t).mono fun _ h ↦ h.2
    filter_upwards [hl, hu] with ω hlω huω t
    exact ⟨hlω t (mem_univ t), huω t (mem_univ t)⟩
  have hClass : ClassDL (-V) 𝓕 P := by
    have hp := hVa.neg.isStronglyProgressive_of_rightContinuous
      fun ω ↦ ((hVc ω).neg).isRightContinuous
    refine ⟨hp, fun t ↦ uniformIntegrable_of_dominated_singleton (Y := fun _ ↦ C) le_rfl
      ENNReal.one_ne_top (memLp_const C) (fun θ ↦
        ((stronglyMeasurable_stoppedValue_of_le hp θ.2.1 θ.2.2).mono
          (𝓕.le' t)).aestronglyMeasurable) fun θ ↦ ?_⟩
    filter_upwards [hbound] with ω hω
    have h := hω (θ.1 ω).untopA
    simpa only [stoppedValue, Pi.neg_apply, norm_neg, Real.norm_of_nonneg h.1,
      Real.norm_of_nonneg (h.1.trans h.2)] using h.2
  obtain ⟨M, A, hdec, hM, hMc, -, -, hA, hA0⟩ :=
    hClass.doob_meyer hVs.neg fun ω ↦ (hVc ω).neg
  let N : ℝ≥0 → Ω → ℝ := fun t ω ↦ M 0 ω - M t ω
  have hN : Martingale N 𝓕 P :=
    (martingale_const_fun 𝓕 P (hM.stronglyMeasurable 0) (hM.integrable 0)).sub hM
  have hNr (ω : Ω) : IsRightContinuous (N · ω) :=
    continuous_const.isRightContinuous.sub (hMc ω).isRightContinuous
  have hN0 : N 0 =ᵐ[P] 0 := .of_forall fun ω ↦ sub_self (M 0 ω)
  have hupper : ∀ᵐ ω ∂P, ∀ t ≤ T, Z t ω - N t ω ≤ V 0 ω := by
    filter_upwards [hVdom] with ω hdom t ht
    have h₀ : -V 0 ω = M 0 ω + A 0 ω := congrFun (congrFun hdec 0) ω
    have h₁ : -V t ω = M t ω + A t ω := congrFun (congrFun hdec t) ω
    have h₂ : A 0 ω = 0 := congrFun hA0 ω
    change Z t ω - (M 0 ω - M t ω) ≤ V 0 ω
    linarith [hA ω (zero_le (a := t)), hdom t ht]
  refine ⟨⟨N, V 0, hN, hNr, hN0, hVs.integrable 0, hupper, le_antisymm hVmean
    (stoppingValue_le_martingale_bound hN hNr hN0 hi (hVs.integrable 0) hupper)⟩, ?_⟩
  rintro v ⟨N', U, hN', hNr', hN0', hU, h, rfl⟩
  exact stoppingValue_le_martingale_bound hN' hNr' hN0' hi hU h

namespace Market

variable {M : Market ι Ω} [IsProbabilityMeasure M.P] [M.𝓕.IsComplete M.P]
  [M.𝓕.IsRightContinuous] {g : ℝ≥0 → Payoff ι}

/-- **Superhedging an American claim.** For a bounded nonnegative right-continuous exercise
stream, the supremum of stopping prices across equivalent local pricing laws is the least hedge
capital. The hedge is attained by one predictable trading strategy covering the reward at every
time through the horizon, almost surely. -/
theorem americanPrice_isLeast_admissible_hedge
    (hc : ∀ i ω, ContinuousOn (fun t ↦ M.deflated i t ω) (Icc 0 T))
    (hne : (M.localPricingLaws T).Nonempty)
    (hinit : ∀ f : Ω → ℝ, StronglyMeasurable[M.𝓕 0] f → ∃ x, f =ᵐ[M.P] fun _ ↦ x)
    (ha : StronglyAdapted M.𝓕 (M.exerciseValue g))
    (hr : ∀ ω, IsRightContinuous (fun t ↦ M.exerciseValue g t ω)) {C : ℝ}
    (hb : ∀ t ≤ T, ∀ ω, 0 ≤ M.exerciseValue g t ω ∧ M.exerciseValue g t ω ≤ C) :
    IsLeast {x : ℝ | ∃ a Y, IsAdmissibleIntegral M.𝓕 M.P (M.priceGain T) T a Y ∧
      ∀ᵐ ω ∂M.P, ∀ t ≤ T, M.exerciseValue g t ω ≤ x + Y t ω}
      (sSup ((fun Q ↦ M.americanPrice Q g T) '' M.localPricingLaws T)) := by
  let Z := M.exerciseValue g
  let L := Payoff.separatingLaws M.P (M.admissibleGains T)
  let v := sSup ((fun Q ↦ M.americanPrice Q g T) '' M.localPricingLaws T)
  have hS := M.isIntegrator_priceGain_of_continuousOn hc hne
  have hsep : L = M.localPricingLaws T := M.separatingLaws_admissibleGains
    (fun i ω ↦ (M.continuous_deflated_min hc i ω).isCadlag) hS
    (fun i ↦ isLocallyBounded_of_continuous (M.stronglyAdapted_priceGain T i)
      fun ω ↦ M.continuous_priceGain (M.continuous_deflated_min hc i ω))
  have hbel (Q : Measure Ω) (hQ : Q ∈ L) : Q ∈ M.localPricingLaws T := hsep ▸ hQ
  have hmem (Q : Measure Ω) (hQ : Q ∈ M.localPricingLaws T) : Q ∈ L := hsep.symm ▸ hQ
  have hb' (t : ℝ≥0) (ht : t ≤ T) (ω : Ω) : ‖Z t ω‖ ≤ C := by
    rw [Real.norm_of_nonneg (hb t ht ω).1]
    exact (hb t ht ω).2
  have hi {Q : Measure Ω} (hQ : Q ∈ L) (θ : StoppingRule M.𝓕 T) :
      Integrable (fun ω ↦ Z (θ.time ω) ω) Q := by
    have := hQ.1.isProb
    exact integrable_stoppingRule_reward ha hr hb' θ
  have hB (Q : Measure Ω) (hQ : Q ∈ L) (θ : StoppingRule M.𝓕 T) :
      ∫ ω, Z (θ.time ω) ω ∂Q ≤ C := by
    have := hQ.1.isProb
    simpa using integral_mono (hi hQ θ) (integrable_const C) fun ω ↦ (hb _ (θ.le_horizon ω) ω).2
  have hbound : BddAbove ((fun Q ↦ M.americanPrice Q g T) '' M.localPricingLaws T) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨Q, hQ, rfl⟩
    exact M.americanPrice_le (hB Q (hmem Q hQ))
  have hp (Q : Measure Ω) (hQ : Q ∈ L) (θ : StoppingRule M.𝓕 T) :
      ∫ ω, Z (θ.time ω) ω ∂Q ≤ v :=
    (M.integral_le_americanPrice (hB Q hQ) θ).trans (le_csSup hbound ⟨Q, hbel Q hQ, rfl⟩)
  have hf {s : ℝ≥0} (hs : s ≤ T) (Q : Measure Ω) (hQ : Q ∈ L)
      (R : Measure Ω) (hR : R ∈ L) (θ : StoppingRule M.𝓕 T) (_ : ∀ ω, s ≤ θ.time ω) :
      ∃ W ∈ L, (∀ A, MeasurableSet[M.𝓕 s] A → W A = Q A) ∧
        W[(fun ω ↦ Z (θ.time ω) ω) | M.𝓕 s] =ᵐ[M.P]
          R[(fun ω ↦ Z (θ.time ω) ω) | M.𝓕 s] := by
    obtain ⟨W, hW, hagree, hcond⟩ := exists_separatingLaw_paste_condExp hS hs hQ hR
    exact ⟨W, hW, hagree, hcond _ (hi hW θ) (hi hR θ)⟩
  have hdir (s : ℝ≥0) (hs : s ≤ T) := conditionalExerciseValues_directed
    (fun Q (hQ : Q ∈ L) ↦ hQ.1) (hf hs)
    (fun _ hQ _ hR _ hB hAgree ↦ separatingLaw_restrict_add_restrict_compl hs hQ hR hB hAgree)
    ha hr hb'
  have hneL : L.Nonempty := hsep ▸ hne
  obtain ⟨U, hUa, hUc, hU, -, hUd, -⟩ := exists_bounded_exercise_majorant hneL
    (fun Q hQ ↦ hQ.1) ha hr hb hdir (fun _ hs ↦ hf hs) hp
  obtain ⟨x, hx⟩ := hinit (U 0) (hUa 0)
  have hUb' : ∀ᵐ ω ∂M.P, ∀ t ≤ T, 0 ≤ U t ω := by
    filter_upwards [hUd] with ω h t ht using (hb t ht ω).1.trans (h t ht)
  have hFreeze (Q : Measure Ω) (hQ : Q ∈ M.localPricingLaws T) :
      Supermartingale (fun t ↦ U (min t T)) M.𝓕 Q := by
    have hSQ := (hU Q (hmem Q hQ)).1
    have := hQ.1.isProb
    refine supermartingale_of_setIntegral_le
      (fun t ↦ (hUa _).mono (M.𝓕.mono (min_le_left _ _)))
      (fun t ↦ hSQ.integrable _) fun s t hst E hE ↦ ?_
    rcases le_total T s with hTs | hs
    · simp only [min_eq_right hTs, min_eq_right (hTs.trans hst), le_rfl]
    · rw [min_eq_left hs]
      exact hSQ.setIntegral_le (le_min hst hs) hE
  have hxv : x ≤ v := by
    obtain ⟨Q, hQ⟩ := hneL
    have := hQ.1.isProb
    have hprice := (hU Q hQ).2
    rw [integral_congr_ae (hQ.1.ac.ae_le hx), integral_const, probReal_univ, one_smul] at hprice
    exact hprice
  refine ⟨?_, ?_⟩
  · obtain ⟨Y, hY, hcover⟩ := M.exists_american_hedge_of_supermartingale_majorant
      hc hne hUa (fun ω ↦ (hUc ω).isRightContinuous) hUb' hx hFreeze hUd
    exact ⟨x - 0, Y, hY, hcover.mono fun ω h t ht ↦ (h t ht).trans
      (add_le_add hxv le_rfl)⟩
  · rintro c ⟨a, Y, hY, hcover⟩
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨Q, hQ, rfl⟩
    exact M.americanPrice_le_hedge (hmem Q hQ) hY (hi (hmem Q hQ)) hcover

end Market

end MathFinLib
