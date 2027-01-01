/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module
public import MathFinLib.Pricing.FTAP.Continuous.ClockDeflatorHorizon
public import MathFinLib.Pricing.FTAP.Continuous.ClockBudgetLocalDeflators
import MathFinLib.Pricing.FTAP.Continuous.LocalOptionalDecompositionGlue
import MathFinLib.Probability.Martingales.Semimartingale.DeflatedFatouLimit
import MathFinLib.Probability.Martingales.SnellLp

/-!
# Financing cumulative withdrawals on the whole half-line

The expected deflated budgets for all finite prefixes determine whether one vector stochastic
integral can finance all withdrawals. True-density stops supply finite hedges, then a common
Fatou majorant and the stopped decompositions give a single gain on all finite dates.

## Main results

* `IsClockDeflator.financesConsumption_allDates_iff_localDeflators`: exact budget for one
  admissible gain financing every date.

## References

* [H. N. Chau, A. Cosso, C. Fontana and O. Mostovyi, *Optimal investment with intermediate
  consumption under no unbounded profit with bounded risk*][ChauCossoFontanaMostovyi2017],
  Lemma 3.1.

## Tags

stochastic clock, local martingale deflator, optional decomposition, MSC 91G10
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped NNReal ENNReal Topology

namespace MathFinLib

variable {Ω ι : Type*} [Fintype ι] {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] [𝓕.IsComplete P] [𝓕.IsRightContinuous]
  {S : ι → ℝ≥0 → Ω → ℝ} {A Z : ℝ≥0 → Ω → ℝ} {x : ℝ}

omit [𝓕.IsRightContinuous] in
private theorem IsClockDeflator.ae_isCadlag_reciprocal_allDates
    (hZ : ∀ T : ℝ≥0, IsClockDeflator 𝓕 P S T Z)
    (h₀ : ∀ f : Ω → ℝ, StronglyMeasurable[𝓕 0] f → ∃ a : ℝ, f =ᵐ[P] fun _ ↦ a) :
    ∀ᵐ ω ∂P, IsCadlag (fun t ↦ (Z t ω)⁻¹) := by
  have h (n : ℕ) : ∀ᵐ ω ∂P, IsCadlag (fun t ↦ (Z (min t (↑(n + 1) : ℝ≥0)) ω)⁻¹) := by
    let U : ℝ≥0 := ↑(n + 1)
    have hu : 0 < U := Nat.cast_pos.2 (Nat.succ_pos n)
    obtain ⟨τ, _, hb, _, hr, hM⟩ := (hZ U).localMartingale.exists_positive_stops_reaching_horizon
      (hZ U).adapted (hZ U).cadlag hu h₀
    exact (hZ U).ae_isCadlag_reciprocal_frozen_of_localizers (fun k ω ↦ (hb k ω).2) hr hM
  filter_upwards [ae_all_iff.2 h] with ω hω
  have hagree (t : ℝ≥0) : ∃ n : ℕ, t < (↑(n + 1) : ℝ≥0) ∧
      (fun s ↦ (Z s ω)⁻¹) =ᶠ[𝓝 t] fun s ↦ (Z (min s (↑(n + 1) : ℝ≥0)) ω)⁻¹ := by
    obtain ⟨n, hn⟩ := exists_nat_ge t
    have hu : t < (↑(n + 1) : ℝ≥0) := hn.trans_lt (Nat.cast_lt.2 (Nat.lt_succ_self n))
    refine ⟨n, hu, ?_⟩
    filter_upwards [Iio_mem_nhds hu] with s hs
    have hs' : s < (↑(n + 1) : ℝ≥0) := hs
    rw [min_eq_left hs'.le]
  constructor
  · intro t
    obtain ⟨n, hn, he⟩ := hagree t
    exact ((hω n).isRightContinuous t).congr_of_eventuallyEq
      (he.filter_mono nhdsWithin_le_nhds) (by rw [min_eq_left hn.le])
  · intro t
    obtain ⟨n, _, he⟩ := hagree t
    obtain ⟨l, hl⟩ := (hω n).tendsto_nhdsLT t
    exact ⟨l, hl.congr' (he.symm.filter_mono nhdsWithin_le_nhds)⟩

/-- Financing all finite dates simultaneously is equivalent to the local-deflator budgets for
all finite prefixes, using deflators on the whole half-line. The output is a single trading
strategy, not a separately chosen strategy for each horizon. The withdrawal process may jump. -/
theorem IsClockDeflator.financesConsumption_allDates_iff_localDeflators
    (hZ : ∀ T : ℝ≥0, IsClockDeflator 𝓕 P S T Z) (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (h₀ : ∀ f : Ω → ℝ, StronglyMeasurable[𝓕 0] f → ∃ a : ℝ, f =ᵐ[P] fun _ ↦ a)
    (hA : IsCadlagIncreasing 𝓕 A) (hx : 0 ≤ x) :
    (∃ H G, IsVectorIntegral 𝓕 P S H G ∧ ∀ᵐ ω ∂P, ∀ t, A t ω ≤ x + G t ω) ↔
    ∀ R, (∀ T : ℝ≥0, IsClockDeflator 𝓕 P S T R) → ∀ T : ℝ≥0,
      ∫⁻ ω, ∫⁻ t, ENNReal.ofReal (R t ω) ∂hA.pathMeasure T ω ∂P ≤ ENNReal.ofReal x := by
  refine ⟨?_, fun hbudget ↦ ?_⟩
  · rintro ⟨H, G, hG, hGA⟩ R hR T
    exact (hR T).lintegral_le_of_financesConsumption hA
      ⟨H, G, hG, hGA.mono fun ω h t _ ↦ h t⟩
  have hprefix (T : ℝ≥0) (R) (hR : IsClockDeflator 𝓕 P S T R) :
      ∫⁻ ω, ∫⁻ t, ENNReal.ofReal (R t ω) ∂hA.pathMeasure T ω ∂P ≤ ENNReal.ofReal x := by
    obtain ⟨R', hR', he⟩ := hR.exists_global_extension (fun U ↦ ⟨Z, hZ U⟩)
    refine le_trans (le_of_eq (lintegral_congr fun ω ↦ ?_)) (hbudget R' hR' T)
    exact lintegral_congr_ae ((hA.ae_mem_Ioc_pathMeasure T ω).mono fun s hs ↦
      congrArg ENNReal.ofReal (he s hs.2 ω).symm)
  let b (n : ℕ) : ℝ≥0 := ↑(n + 1)
  have hb (n : ℕ) : 0 < b n := Nat.cast_pos.2 (Nat.succ_pos n)
  have hbm : Monotone b := fun _ _ h ↦ Nat.cast_le.2 (Nat.succ_le_succ h)
  obtain ⟨τ, hτ, hτb, hτm, hτreach, hM⟩ := (hZ 0).localMartingale.exists_positive_stops_with_bounds
    (hZ 0).adapted (hZ 0).cadlag hb hbm h₀
  have hreach (ω : Ω) (T : ℝ≥0) : ∀ᶠ n in atTop, (T : WithTop ℝ≥0) ≤ τ n ω := by
    obtain ⟨k, hk⟩ := exists_nat_ge T
    filter_upwards [hτreach ω T, eventually_ge_atTop k] with n hn hkn
    have ht : T ≤ b n := hk.trans (Nat.cast_le.2 (hkn.trans (Nat.le_succ n)))
    rwa [min_eq_left ht] at hn
  have hfin (n : ℕ) : FinancesConsumption 𝓕 P S (b n) x (stoppedProcess A (τ n)) :=
    (hZ (b n)).financesConsumption_stoppedProcess hS (hτ n)
      (fun ω ↦ (hτb n ω).1) (fun ω ↦ (hτb n ω).2) (hM n) h₀ hA hx (hprefix (b n))
  choose H G hG hGA using hfin
  let G' (n : ℕ) (t : ℝ≥0) := G n (min t (b n))
  have hG' (n : ℕ) : IsVectorIntegral 𝓕 P S
      (fun i ↦ cutIoc (fun _ ↦ (b n : WithTop ℝ≥0)) (H n i)) (G' n) := by
    simpa only [G', stoppedProcess_coe_const] using
      (hG n).stoppedProcess (isStoppingTime_const 𝓕 (b n))
  let X (n : ℕ) (t : ℝ≥0) (ω : Ω) := x + G' n t ω
  have hXp (n : ℕ) : ∀ᵐ ω ∂P, ∀ t, 0 ≤ X n t ω :=
    (hGA n).mono fun ω hw t ↦
      ((hA.stoppedProcess (hτ n)).nonneg _ ω).trans (hw _ (min_le_right t (b n)))
  have hXA : ∀ᵐ ω ∂P, ∀ t, ∀ᶠ n in atTop, A t ω ≤ X n t ω := by
    filter_upwards [ae_all_iff.2 hGA] with ω hω t
    filter_upwards [hreach ω t] with n hn
    have ht := WithTop.coe_le_coe.1 (hn.trans (hτb n ω).2)
    simpa only [X, G', min_eq_left ht, stoppedProcess_eq_of_le hn] using hω n t ht
  let 𝒵 : Set (ℝ≥0 → Ω → ℝ) := {R | ∀ T : ℝ≥0, IsClockDeflator 𝓕 P S T R}
  have hXR (n : ℕ) (R : ℝ≥0 → Ω → ℝ) (hR : R ∈ 𝒵) :
      Supermartingale (fun t ω ↦ R t ω * X n t ω) 𝓕 P ∧
        (∫ ω, R 0 ω * X n 0 ω ∂P) ≤ x := by
    have hRm : ∀ T : ℝ≥0, IsClockDeflator 𝓕 P S T R := hR
    have hL : IsLocalMartingale (fun t ω ↦ R t ω * X n t ω) 𝓕 P := by
      simpa only [X, mul_comm] using IsClockDeflator.isLocalMartingale_mul_wealth_of_forall_horizon
        hRm (Y := G' n) (fun T ↦ ⟨⟨_, hG' n⟩, (hXp n).mono fun ω hw t _ ↦
          by linarith only [show 0 ≤ x + G' n t ω from hw t]⟩)
    have hinit : (fun ω ↦ R 0 ω * X n 0 ω) =ᵐ[P] fun _ ↦ x := by
      filter_upwards [(hRm 0).one, (hG' n).zero_ae_eq] with ω hr hg
      simp only [X, hr, hg, add_zero, one_mul]
    refine ⟨supermartingale_of_isLocalMartingale_of_integrable_le hL ?_ ?_ ?_, ?_⟩
    · exact fun t ↦ ((hRm 0).adapted t).mul
        (stronglyMeasurable_const.add ((hG' n).adapted t))
    · exact (integrable_const x).congr hinit.symm
    · intro t
      refine ⟨fun _ ↦ 0, integrable_const _, ?_⟩
      filter_upwards [(hRm 0).pos, hXp n] with ω hr hg u _
      exact mul_nonneg (hr _).le (hg _)
    · rw [integral_congr_ae hinit, integral_const, probReal_univ, one_smul]
  obtain ⟨V, hVa, hVc, hVp, hVA, hVR⟩ := exists_cadlag_deflated_fatou_majorant_halfLine
    (𝒵 := 𝒵) (Z₀ := Z) (A := A) (X := X) hZ
    (fun R hR ↦ (hR 0).adapted) (fun R hR ↦ .of_forall fun ω ↦ ((hR 0).cadlag ω).isRightContinuous)
    (fun R hR ↦ (hR 0).pos) (IsClockDeflator.ae_isCadlag_reciprocal_allDates hZ h₀)
    hXp hXR (.of_forall hA.rightContinuous) hXA
  have hV₀ : V 0 ≤ᵐ[P] fun _ ↦ x := by
    obtain ⟨v, hv⟩ := h₀ (V 0) (hVa 0)
    have h : (fun ω ↦ Z 0 ω * V 0 ω) =ᵐ[P] fun _ ↦ v := by
      filter_upwards [(hZ 0).one, hv] with ω h1 h2
      simp only [h1, h2, one_mul]
    have hl := (hVR Z hZ).2
    rw [integral_congr_ae h, integral_const, probReal_univ, one_smul] at hl
    exact hv.mono fun ω hw ↦ hw.trans_le hl
  have hVr (ω : Ω) := (hVc ω).isRightContinuous
  have hdec (n : ℕ) : ∃ H G C, IsVectorIntegral 𝓕 P S H G ∧ IsCadlagIncreasing 𝓕 C ∧
      ∀ᵐ ω ∂P, ∀ t, stoppedProcess V (τ n) t ω =
        V 0 ω + stoppedProcess G (τ n) t ω - C t ω := by
    let Sₙ (i : ι) := stoppedProcess (S i) (τ n)
    let Vₙ := stoppedProcess V (τ n)
    have hSa (i : ι) : IsIntegrator 𝓕 P (Sₙ i) := (hS i).stoppedProcess (hτ n)
    have hVₙa := stronglyAdapted_stoppedProcess hVa hVr (hτ n)
    have hVₙr (ω : Ω) := ((hVc ω).stoppedProcess (τ n)).isRightContinuous
    have hne := (hZ (b n)).exists_sigmaMartingaleLaw_stoppedProcess hS (hτ n)
      (fun ω ↦ (hτb n ω).2) (hM n)
    have hfreeze (L : ℝ≥0 → Ω → ℝ) :
        (fun t ↦ stoppedProcess L (τ n) (min t (b n))) = stoppedProcess L (τ n) := by
      funext t ω
      simp only [stoppedProcess, WithTop.coe_min, min_assoc, min_eq_right (hτb n ω).2]
    have hQV (Q) (hQ : Q ∈ sigmaMartingaleLaws 𝓕 P fun i t ↦ Sₙ i (min t (b n))) :
        Supermartingale Vₙ 𝓕 Q := by
      have := hQ.1.isProb
      obtain ⟨M, R, hQd, hR, he⟩ := (hZ (b n)).exists_splice_for_sigmaMartingaleLaw (hτ n)
        (fun ω ↦ (hτb n ω).1) (fun ω ↦ (hτb n ω).2) h₀ hQ
      obtain ⟨R', hR', he'⟩ := hR.exists_global_extension (fun U ↦ ⟨Z, hZ U⟩)
      let F (t : ℝ≥0) (ω : Ω) := R' t ω * V t ω
      have hFr (ω : Ω) : IsRightContinuous (F · ω) :=
        (((hR' 0).cadlag ω).mul (hVc ω)).isRightContinuous
      have hF₀ : ∀ᵐ ω ∂P, ∀ t, 0 ≤ F t ω := (hR' 0).pos.mono fun ω hw t ↦
        mul_nonneg (hw t).le (hVp ω t)
      have hF := Supermartingale.stoppedProcess_of_nonneg (hVR R' hR').1 hFr hF₀ (hτ n)
      refine (hQd.supermartingale_stoppedProcess_iff hVa hVr (hτ n)).2 ?_
      have hEQ (t : ℝ≥0) : stoppedProcess F (τ n) t =ᵐ[P] stoppedProcess (V * M) (τ n) t := by
        filter_upwards [he] with ω hω
        let s := (min (t : WithTop ℝ≥0) (τ n ω)).untopA
        have hs : (s : WithTop ℝ≥0) ≤ τ n ω :=
          (coe_untopA_min t (τ n ω)).trans_le (min_le_right _ _)
        have hsT : s ≤ b n := WithTop.coe_le_coe.1 (hs.trans (hτb n ω).2)
        change R' s ω * V s ω = V s ω * M s ω
        rw [he' s hsT ω, hω s hs, mul_comm]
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
        hVₙr (b := 0) (fun t _ ↦ .of_forall fun ω ↦ hVp ω _)).1 (by
          intro Q hQ
          rw [show (fun t ↦ Vₙ (min t (b n))) = Vₙ from hfreeze V]
          exact hQV Q hQ)
    have hY' := (isVectorIntegral_stoppedProcess_iff hS hY.predictable (hτ n)).1 hY
    have hcut : (fun i ↦ cutIoc (τ n) (cutIoc (τ n) (K i))) = fun i ↦ cutIoc (τ n) (K i) :=
      funext fun i ↦ cutIoc_congr fun ω t ht hs ↦ cutIoc_of_le ht hs
    have hYeq := (hcut ▸ hY'.stoppedProcess (hτ n)).ae_eq hY'
    refine ⟨_, Y, (fun t ↦ C (min t (b n))), hY', hC.min_const _ (fun t ↦
      (hC.adapted _).mono (𝓕.mono (min_le_left t (b n)))), ?_⟩
    filter_upwards [hYV, hYeq] with ω hv hy t
    have h := hv (min t (b n)) (min_le_right _ _)
    change stoppedProcess V (τ n) (min t (b n)) ω =
      stoppedProcess V (τ n) 0 ω + Y (min t (b n)) ω - C (min t (b n)) ω at h
    rw [congrFun (hfreeze V) t, ← hy (min t (b n)), congrFun (hfreeze Y) t,
      stoppedProcess_eq_of_le (show (0 : WithTop ℝ≥0) ≤ τ n ω from zero_le)] at h
    exact h
  obtain ⟨K, W, hW, hWV⟩ := exists_vectorIntegral_majorant_of_stoppedDecompositions_halfLine hτ
    (fun n ω ↦ ((hτb n ω).2.trans_lt (WithTop.coe_lt_top (b n))).ne) hτm
    (fun T ↦ .of_forall fun ω ↦ hreach ω T) hdec
  refine ⟨K, W, hW, ?_⟩
  filter_upwards [hVA, hWV, hV₀] with ω hAω hWω h₀ω t
  exact (hAω t).trans ((hWω t).trans (add_le_add h₀ω le_rfl))

end MathFinLib
