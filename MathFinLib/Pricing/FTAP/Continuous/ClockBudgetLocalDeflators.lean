/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.FTAP.Continuous.ClockFinancingDeflators
import MathFinLib.Pricing.FTAP.Continuous.LocalOptionalDecompositionGlue
import MathFinLib.Probability.Martingales.Semimartingale.DeflatedFatouLimit
import MathFinLib.Probability.Martingales.SnellLp

/-!
# Financing finite-horizon consumption using local deflators

With trivial initial information and a positive càdlàg reference deflator, the budget against
all local martingale deflators is necessary and sufficient to finance an increasing stream of
withdrawals. The market need not have locally bounded gains or an equivalent pricing law.
Local funding gives nonnegative wealth through stops reaching the horizon. Deflated Fatou
compactness gives one common majorant. Stopped sigma-martingale laws extend to deflators, so
optional decomposition applies to that majorant at every stop. Stitching the stopped gains
gives one trading strategy.

## Main results

* `IsClockDeflator.financesConsumption_iff_localDeflators`: the exact finite-horizon budget.

## References

* [H. N. Chau, A. Cosso, C. Fontana and O. Mostovyi, *Optimal investment with intermediate
  consumption under no unbounded profit with bounded risk*][ChauCossoFontanaMostovyi2017],
  Lemma 3.1. Here the horizon is finite and existence of a deflator is an input.

## Tags

stochastic clock, consumption, local martingale deflator, optional decomposition, MSC 91G10
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped NNReal ENNReal

namespace MathFinLib

variable {Ω ι : Type*} [Fintype ι] {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] [𝓕.IsComplete P] [𝓕.IsRightContinuous]
  {S : ι → ℝ≥0 → Ω → ℝ} {A Z : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {x : ℝ}

/-- With trivial initial information and one local martingale deflator, a plan is financed
exactly when its full clock-weighted cost is at most the capital under every local martingale
deflator. The asset prices, reference deflator and payments may jump. -/
theorem IsClockDeflator.financesConsumption_iff_localDeflators
    (hZ : IsClockDeflator 𝓕 P S T Z) (hT : 0 < T) (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (h₀ : ∀ f : Ω → ℝ, StronglyMeasurable[𝓕 0] f → ∃ a : ℝ, f =ᵐ[P] fun _ ↦ a)
    (hA : IsCadlagIncreasing 𝓕 A) (hx : 0 ≤ x) :
    FinancesConsumption 𝓕 P S T x A ↔ ∀ R, IsClockDeflator 𝓕 P S T R →
      ∫⁻ ω, ∫⁻ t, ENNReal.ofReal (R t ω) ∂hA.pathMeasure T ω ∂P ≤ ENNReal.ofReal x := by
  refine ⟨fun h R hR ↦ hR.lintegral_le_of_financesConsumption hA h, fun hbudget ↦ ?_⟩
  obtain ⟨τ, hτ, hτbounds, hτmono, hτreach, hM, hf⟩ :=
    hZ.exists_localizing_financesConsumption hT hS h₀ hA hx hbudget
  choose H G hG hGA using hf
  let X (n : ℕ) (t : ℝ≥0) (ω : Ω) := x + G n t ω
  have hXnonneg (n : ℕ) : ∀ᵐ ω ∂P, ∀ t ≤ T, 0 ≤ X n t ω :=
    (hGA n).mono fun ω hω t ht ↦ (hA.nonneg _ _).trans (hω t ht)
  have hXA : ∀ᵐ ω ∂P, ∃ N : ℕ, ∀ n ≥ N, ∀ t ≤ T, A t ω ≤ X n t ω := by
    filter_upwards [ae_all_iff.2 hGA] with ω hω
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hτreach ω)
    refine ⟨N, fun n hn t ht ↦ ?_⟩
    have hle : (t : WithTop ℝ≥0) ≤ τ n ω := (WithTop.coe_le_coe.2 ht).trans_eq (hN n hn).symm
    exact (stoppedProcess_eq_of_le hle).symm.trans_le (hω n t ht)
  let D : Set (ℝ≥0 → Ω → ℝ) := {R | IsClockDeflator 𝓕 P S T R}
  have hX₀ (n : ℕ) : X n 0 =ᵐ[P] fun _ ↦ x :=
    (hG n).zero_ae_eq.mono fun ω hω ↦ by simp only [X, hω, add_zero]
  have hXD (n : ℕ) (R : ℝ≥0 → Ω → ℝ) (hR : R ∈ D) :
      Supermartingale (fun t ω ↦ R (min t T) ω * X n (min t T) ω) 𝓕 P ∧
        (∫ ω, R 0 ω * X n 0 ω ∂P) ≤ x := by
    have hR' : IsClockDeflator 𝓕 P S T R := hR
    have hGa : IsAdmissibleIntegral 𝓕 P S T x (G n) :=
      ⟨⟨H n, hG n⟩, (hXnonneg n).mono fun ω hω t ht ↦ by
        linarith only [show 0 ≤ x + G n t ω from hω t ht]⟩
    have hL : IsLocalMartingale (fun t ω ↦ R (min t T) ω * X n (min t T) ω) 𝓕 P := by
      simpa only [X, mul_comm] using hR'.wealth x (G n) hGa
    have hinit : (fun ω ↦ R 0 ω * X n 0 ω) =ᵐ[P] fun _ ↦ x := by
      filter_upwards [hR'.one, hX₀ n] with ω hr hg
      simp only [hr, hg, one_mul]
    refine ⟨supermartingale_of_isLocalMartingale_of_integrable_le hL ?_ ?_ ?_, ?_⟩
    · intro t
      exact ((hR'.adapted _).mul (stronglyMeasurable_const.add ((hG n).adapted _))).mono
        (𝓕.mono (min_le_left t T))
    · simpa only [zero_min] using (integrable_const x).congr hinit.symm
    · intro t
      refine ⟨fun _ ↦ 0, integrable_const _, ?_⟩
      filter_upwards [hR'.pos, hXnonneg n] with ω hr hg u _
      exact mul_nonneg (hr _).le (hg _ (min_le_right u T))
    · rw [integral_congr_ae hinit, integral_const, probReal_univ, one_smul]
  have hZinv := hZ.ae_isCadlag_reciprocal_frozen_of_localizers
    (fun n ω ↦ (hτbounds n ω).2) hτreach hM
  obtain ⟨V, hVa, hVc, hVpos, hVA, hVD⟩ := exists_cadlag_deflated_fatou_majorant
    (𝒵 := D) (Z₀ := Z) (A := A) (X := X) hZ
    (fun _ hR ↦ hR.adapted) (fun _ hR ↦ .of_forall fun ω ↦ (hR.cadlag ω).isRightContinuous)
    (fun _ hR ↦ hR.pos.mono fun _ hω t _ ↦ hω t) hZinv hXnonneg
    hXD (.of_forall hA.rightContinuous) hXA
  have hV₀ : V 0 ≤ᵐ[P] fun _ ↦ x := by
    obtain ⟨v, hv⟩ := h₀ (V 0) (hVa 0)
    have h : (fun ω ↦ Z 0 ω * V 0 ω) =ᵐ[P] fun _ ↦ v := by
      filter_upwards [hZ.one, hv] with ω h1 h2
      simp only [h1, h2, one_mul]
    have hl := (hVD Z hZ).2
    rw [integral_congr_ae h, integral_const, probReal_univ, one_smul] at hl
    exact hv.mono fun ω hω ↦ hω.trans_le hl
  have hVr (ω : Ω) := (hVc ω).isRightContinuous
  have hdec (n : ℕ) : ∃ H G C, IsVectorIntegral 𝓕 P S H G ∧ IsCadlagIncreasing 𝓕 C ∧
      ∀ᵐ ω ∂P, ∀ t ≤ T, stoppedProcess V (τ n) t ω =
        V 0 ω + stoppedProcess G (τ n) t ω - C t ω := by
    let Sₙ (i : ι) := stoppedProcess (S i) (τ n)
    let Vₙ := stoppedProcess V (τ n)
    have hSa (i : ι) : IsIntegrator 𝓕 P (Sₙ i) := (hS i).stoppedProcess (hτ n)
    have hVₙa := stronglyAdapted_stoppedProcess hVa hVr (hτ n)
    have hVₙr (ω : Ω) := ((hVc ω).stoppedProcess (τ n)).isRightContinuous
    have hne := hZ.exists_sigmaMartingaleLaw_stoppedProcess hS (hτ n)
      (fun ω ↦ (hτbounds n ω).2) (hM n)
    have hQV (Q) (hQ : Q ∈ sigmaMartingaleLaws 𝓕 P fun i t ↦ Sₙ i (min t T)) :
        Supermartingale Vₙ 𝓕 Q := by
      have := hQ.1.isProb
      obtain ⟨M, R, hQd, hR, he⟩ := hZ.exists_splice_for_sigmaMartingaleLaw (hτ n)
        (fun ω ↦ (hτbounds n ω).1) (fun ω ↦ (hτbounds n ω).2) h₀ hQ
      let F (t : ℝ≥0) (ω : Ω) := R (min t T) ω * V (min t T) ω
      have hFr (ω : Ω) : IsRightContinuous (F · ω) :=
        (((hR.cadlag ω).mul (hVc ω)).comp_of_monotone_of_continuous
          (fun _ _ h ↦ min_le_min_right T h) (continuous_id.min continuous_const)).isRightContinuous
      have hF₀ : ∀ᵐ ω ∂P, ∀ t, 0 ≤ F t ω := hR.pos.mono fun ω hw t ↦
        mul_nonneg (hw _).le (hVpos ω _)
      have hF := Supermartingale.stoppedProcess_of_nonneg (hVD R hR).1 hFr hF₀ (hτ n)
      refine (hQd.supermartingale_stoppedProcess_iff hVa hVr (hτ n)).2 ?_
      have hEQ (t : ℝ≥0) : stoppedProcess F (τ n) t =ᵐ[P] stoppedProcess (V * M) (τ n) t := by
        filter_upwards [he] with ω hω
        let s := (min (t : WithTop ℝ≥0) (τ n ω)).untopA
        have hs : (s : WithTop ℝ≥0) ≤ τ n ω :=
          (coe_untopA_min t (τ n ω)).trans_le (min_le_right _ _)
        have hsT : s ≤ T := WithTop.coe_le_coe.1 (hs.trans (hτbounds n ω).2)
        change R (min s T) ω * V (min s T) ω = V s ω * M s ω
        rw [min_eq_left hsT, hω s hs, mul_comm]
      have hVMa := stronglyAdapted_stoppedProcess (fun t ↦ (hVa t).mul (hQd.adapted t))
        (fun ω ↦ ((hVc ω).mul (hQd.cadlag ω)).isRightContinuous) (hτ n)
      refine supermartingale_of_setIntegral_le hVMa (fun t ↦ (hF.integrable t).congr (hEQ t))
        fun s t hst E hE ↦ ?_
      rw [← setIntegral_congr_ae (𝓕.le t E (𝓕.mono hst E hE))
        ((hEQ t).mono fun _ hw _ ↦ hw),
        ← setIntegral_congr_ae (𝓕.le s E hE) ((hEQ s).mono fun _ hw _ ↦ hw)]
      exact hF.setIntegral_le hst hE
    obtain ⟨_, K, Y, C, hY, hC, hYV⟩ :=
      (forall_supermartingale_sigmaMartingaleLaws_iff_exists_optionalDecomposition hSa hne hVₙa
        hVₙr (b := 0) (fun t _ ↦ .of_forall fun ω ↦ hVpos ω _)).1 (by
          intro Q hQ
          have he : (fun t ↦ Vₙ (min t T)) = Vₙ := by
            funext t ω
            simp only [Vₙ, stoppedProcess, WithTop.coe_min, min_assoc,
              min_eq_right (hτbounds n ω).2]
          rw [he]
          exact hQV Q hQ)
    have hY' := (isVectorIntegral_stoppedProcess_iff hS hY.predictable (hτ n)).1 hY
    have hcut : (fun i ↦ cutIoc (τ n) (cutIoc (τ n) (K i))) = fun i ↦ cutIoc (τ n) (K i) :=
      funext fun i ↦ cutIoc_congr fun ω t ht hs ↦ cutIoc_of_le ht hs
    have hYeq := (hcut ▸ hY'.stoppedProcess (hτ n)).ae_eq hY'
    refine ⟨_, Y, C, hY', hC, ?_⟩
    filter_upwards [hYV, hYeq] with ω hVω hYω t ht
    simpa only [Vₙ, hYω t, stoppedProcess_eq_of_le (show (0 : WithTop ℝ≥0) ≤ τ n ω from zero_le)]
      using hVω t ht
  obtain ⟨J, W, hW, hWV⟩ := exists_vectorIntegral_majorant_of_stoppedDecompositions
    hτ (fun n ω ↦ (hτbounds n ω).2) hτmono (.of_forall hτreach) hdec
  refine ⟨J, W, hW, ?_⟩
  filter_upwards [hWV, hVA, hV₀] with ω hw ha h₀ω t ht
  exact (ha t ht).trans ((hw t ht).trans (add_le_add h₀ω le_rfl))

end MathFinLib
