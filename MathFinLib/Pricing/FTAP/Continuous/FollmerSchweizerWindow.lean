/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.FTAP.Continuous.FollmerSchweizerContraction
public import MathFinLib.Probability.Martingales.Semimartingale.StoppedBracketInterval
public import MathFinLib.Probability.Martingales.Semimartingale.StoppedL2
public import MathFinLib.Probability.Martingales.Semimartingale.VectorIntegralWindow

/-!
# A backward quadratic hedge on a stochastic window

A market trades on `(σ, τ]`, after the earlier stopping time and through the later one. If the
risk bracket increases by less than one on the window, solve the small-energy hedge for a claim
known at `τ`. Its initial term for this window is known at `σ`. Its gain is against the original
market with holdings restricted to the window, and its residual is orthogonal to the original
traded martingales, not only to the stopped differences of those martingales.

## Main results

* `exists_follmerSchweizer_on_window`: the one-window backward step.

## References

* [H. Föllmer and M. Schweizer, *Hedging of Contingent Claims*][FollmerSchweizer1991].

## Tags

Föllmer–Schweizer decomposition, local risk minimization, stochastic interval, MSC 91G20
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace MathFinLib

variable {Ω ι : Type*} [Fintype ι] {m : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous] {T c : ℝ≥0}
  {S C : ι → ℝ≥0 → Ω → ℝ} {L D : ℝ≥0 → Ω → ℝ} {σ τ : Ω → WithTop ℝ≥0}

omit [F.IsRightContinuous] in
/-- An integral gain stops whenever all its integrators have stopped. -/
private theorem gain_stopped_ae {H : ι → ℝ≥0 × Ω → ℝ} {Y : ℝ≥0 → Ω → ℝ}
    (hY : IsVectorIntegral F P S H Y) (hτ : IsStoppingTime F τ)
    (hS : ∀ i, stoppedProcess (S i) τ = S i) :
    ∀ᵐ ω ∂P, ∀ t, Y t ω = stoppedProcess Y τ t ω := by
  have he : (fun i ↦ stoppedProcess (S i) τ) = S := funext hS
  exact ((isVectorIntegral_stoppedProcess_iff hY.integrator hY.predictable hτ).1
    (he.symm ▸ hY)).ae_eq (hY.stoppedProcess hτ)

/-- For a claim known at the right endpoint, a bracket cap strictly below one on the window
suffices for a hedge using only that time window. At the left endpoint the claim is reduced to
a square-integrable random amount known then. The residual martingale and the two gains are for
the original market; the integrand vanishes outside the window. -/
theorem exists_follmerSchweizer_on_window (hS : ∀ i, IsLocallySquareIntegrable (S i) F P)
    (hSa : ∀ i, StronglyAdapted F (S i)) (hSc : ∀ i ω, IsCadlag (S i · ω))
    (hL : IsLocallySquareIntegrable L F P) (hLa : StronglyAdapted F L)
    (hLc : ∀ ω, IsCadlag (L · ω)) (hD : IsPredictableBracket F P L L D)
    (hC : ∀ i, IsPredictableBracket F P (S i) L (C i)) (hσ : IsStoppingTime F σ)
    (hτ : IsStoppingTime F τ) (hστ : σ ≤ τ) (hτT : ∀ ω, τ ω ≤ T)
    (hcap : ∀ᵐ ω ∂P, stoppedValue D τ ω - stoppedValue D σ ω ≤ c) (hc : c < 1)
    (ξ : Lp ℝ 2 P) (hξ : AEStronglyMeasurable[hτ.measurableSpace] (ξ : Ω → ℝ) P) :
    ∃ (a : Ω → ℝ) (H : ι → ℝ≥0 × Ω → ℝ) (Y B N : ℝ≥0 → Ω → ℝ),
      StronglyMeasurable[hσ.measurableSpace] a ∧ MemLp a 2 P ∧
      (∀ i (t : ℝ≥0) ω, ¬(σ ω < (t : WithTop ℝ≥0) ∧ (t : WithTop ℝ≥0) ≤ τ ω) → H i (t, ω) = 0) ∧
      IsVectorIntegral F P S H Y ∧ IsSquareIntegrable Y F P ∧
      IsVectorIntegral F P C H B ∧ MemLp (B T) 2 P ∧
      IsSquareIntegrable N F P ∧ (∀ᵐ ω ∂P, N 0 ω = 0) ∧
      (∀ i, IsLocalMartingale (fun t ω ↦ N t ω * S i t ω) F P) ∧
      ∀ᵐ ω ∂P, ξ ω = a ω + Y T ω + B T ω + N T ω := by
  let W (X : ℝ≥0 → Ω → ℝ) := stoppedProcess X τ - stoppedProcess X σ
  have hσT (ω) : σ ω ≤ T := (hστ ω).trans (hτT ω)
  have hWτ (X : ℝ≥0 → Ω → ℝ) : stoppedProcess (W X) τ = W X := by
    simp only [W, stoppedProcess_sub, stoppedProcess_stoppedProcess', min_self,
      min_eq_right (hστ _)]
  have hWT (X : ℝ≥0 → Ω → ℝ) : stoppedProcess (W X) (fun _ ↦ (T : WithTop ℝ≥0)) = W X := by
    simp only [W, stoppedProcess_sub, stoppedProcess_stoppedProcess',
      min_eq_right (hτT _), min_eq_right (hσT _)]
  have hT (X : ℝ≥0 → Ω → ℝ) : W X T = stoppedValue X τ - stoppedValue X σ := by
    funext ω
    simp only [W, Pi.sub_apply, stoppedProcess_eq_of_ge (hτT ω), stoppedProcess_eq_of_ge (hσT ω),
      stoppedValue]
  have hloc {X : ℝ≥0 → Ω → ℝ} (hX : IsLocallySquareIntegrable X F P) :
      IsLocalMartingale X F P := hX.mono fun _ h ↦ ⟨h.martingale, h.cadlag⟩
  have hD' : IsPredictableBracket F P (W L) (W L) (W D) :=
    hD.stoppedProcess_sub (hloc hL) hLa hLc (hloc hL) hLa hLc hσ hτ hστ
  have hC' (i : ι) : IsPredictableBracket F P (W (S i)) (W L) (W (C i)) :=
    (hC i).stoppedProcess_sub (hloc (hS i)) (hSa i) (hSc i) (hloc hL) hLa hLc hσ hτ hστ
  have hsτ {X : ℝ≥0 → Ω → ℝ} (hX : IsSquareIntegrable X F P) :=
    isSquareIntegrable_stoppedProcess_of_le_const hX hτ (.of_forall hτT)
  have hsσ {X : ℝ≥0 → Ω → ℝ} (hX : IsSquareIntegrable X F P) :=
    isSquareIntegrable_stoppedProcess_of_le_const hX hσ (.of_forall hσT)
  have hws {X : ℝ≥0 → Ω → ℝ} (hX : IsLocallySquareIntegrable X F P) :
      IsLocallySquareIntegrable (W X) F P :=
    hX.stoppedProcess_sub_of_le_const hσ hτ (.of_forall hσT) (.of_forall hτT)
  have hwa {X : ℝ≥0 → Ω → ℝ} (ha : StronglyAdapted F X) (hc : ∀ ω, IsCadlag (X · ω)) :
      StronglyAdapted F (W X) :=
    (stronglyAdapted_stoppedProcess ha (fun ω ↦ (hc ω).isRightContinuous) hτ).sub
      (stronglyAdapted_stoppedProcess ha (fun ω ↦ (hc ω).isRightContinuous) hσ)
  have hwc {X : ℝ≥0 → Ω → ℝ} (hc : ∀ ω, IsCadlag (X · ω)) (ω : Ω) :
      IsCadlag (W X · ω) := ((hc ω).stoppedProcess τ).sub ((hc ω).stoppedProcess σ)
  have hsi (i : ι) : IsIntegrator F P (S i) :=
    isIntegrator_of_isLocalMartingale (hloc (hS i)) (hSa i) (hSc i)
  have hwi (i : ι) : IsIntegrator F P (W (S i)) :=
    isIntegrator_of_isLocalMartingale (hloc (hws (hS i))) (hwa (hSa i) (hSc i)) (hwc (hSc i))
  have hσmeas : hσ.measurableSpace ≤ F T := by
    simpa only [IsStoppingTime.measurableSpace_const] using
      hσ.measurableSpace_mono (isStoppingTime_const F T) hσT
  have hτmeas : hτ.measurableSpace ≤ F T := by
    simpa only [IsStoppingTime.measurableSpace_const] using
      hτ.measurableSpace_mono (isStoppingTime_const F T) hτT
  have hinitial : F 0 ≤ hσ.measurableSpace := by
    simpa only [IsStoppingTime.measurableSpace_const] using
      (isStoppingTime_const F (0 : ℝ≥0)).measurableSpace_mono hσ (fun ω ↦ zero_le)
  have hcap' : ∀ᵐ ω ∂P, W D T ω ≤ c := by
    rw [hT D]
    exact hcap
  obtain ⟨a, H, Y, B, N, ha, ha₂, hY, hmY, hB, _, _, hB₂, hmN, _, hN, he⟩ :=
    exists_follmerSchweizer_of_smallEnergy hwi (hws hL) (hwa hLa hLc) (hwc hLc) hD' hcap' hC'
      (fun i ↦ hws (hS i)) (fun i ↦ hWT (S i)) hc ξ (hξ.mono hτmeas)
  have hzs (i : ι) : IsIntegrator F P (C i) := (hC i).finiteVariation.isIntegrator
  have hY' := (isVectorIntegral_stoppedProcess_sub_iff hsi hY.predictable hσ hτ).1 hY
  have hB' := (isVectorIntegral_stoppedProcess_sub_iff hzs hB.predictable hσ hτ).1 hB
  have hmτ (X : ℝ≥0 → Ω → ℝ) (ha : StronglyAdapted F X) (hc : ∀ ω, IsCadlag (X · ω)) :
      StronglyMeasurable[hτ.measurableSpace] (stoppedValue X τ) :=
    stronglyMeasurable_stoppedValue
      (ha.isStronglyProgressive_of_rightContinuous fun ω ↦ (hc ω).isRightContinuous)
      (fun ω ↦ (hc ω).isRightContinuous) hτ
  have hmσ : StronglyMeasurable[hσ.measurableSpace] (stoppedValue N σ) :=
    stronglyMeasurable_stoppedValue
      (hmN.martingale.stronglyAdapted.isStronglyProgressive_of_rightContinuous
        fun ω ↦ (hmN.cadlag ω).isRightContinuous) (fun ω ↦ (hmN.cadlag ω).isRightContinuous) hσ
  have hL2σ : MemLp (stoppedValue N σ) 2 P := by
    have h : MemLp (stoppedProcess N σ T) 2 P := (hsσ hmN).memLp_two T
    exact (memLp_congr_ae (.of_forall fun ω ↦ stoppedProcess_eq_of_ge (hσT ω))).1 h
  have hfreeze {X : ℝ≥0 → Ω → ℝ} (he : ∀ᵐ ω ∂P, ∀ t, X t ω = stoppedProcess X τ t ω) :
      stoppedValue X τ =ᵐ[P] X T :=
    he.mono fun ω hw ↦ ((hw T).trans (stoppedProcess_eq_of_ge (hτT ω))).symm
  have hYτ : AEStronglyMeasurable[hτ.measurableSpace] (Y T) P :=
    (hmτ Y hY.adapted hY.cadlag).aestronglyMeasurable.congr
      (hfreeze (gain_stopped_ae hY hτ (fun i ↦ hWτ (S i))))
  have hBτ : AEStronglyMeasurable[hτ.measurableSpace] (B T) P :=
    (hmτ B hB.adapted hB.cadlag).aestronglyMeasurable.congr
      (hfreeze (gain_stopped_ae hB hτ (fun i ↦ hWτ (C i))))
  have hNm : AEStronglyMeasurable[hτ.measurableSpace] (N T) P := by
    have hle : hσ.measurableSpace ≤ hτ.measurableSpace := hσ.measurableSpace_mono hτ hστ
    refine (((hξ.sub (ha.mono (hinitial.trans hle)).aestronglyMeasurable).sub hYτ).sub hBτ).congr
      (he.mono fun ω hw ↦ ?_)
    simp only [Pi.sub_apply]
    linarith only [hw]
  have hNτ : stoppedValue N τ =ᵐ[P] N T :=
    (hmN.martingale.stoppedValue_ae_eq_condExp_of_le_const'
      (fun ω ↦ (hmN.cadlag ω).isRightContinuous)
      hτ hτT).trans (condExp_of_aestronglyMeasurable' hτ.measurableSpace_le hNm
        (hmN.martingale.integrable T))
  have hNw : IsSquareIntegrable (W N) F P := (hsτ hmN).sub (hsσ hmN)
  have hz0 (X : ℝ≥0 → Ω → ℝ) (ω : Ω) : W X 0 ω = 0 := by simp [W, stoppedProcess]
  have horth (i : ι) : IsLocalMartingale (fun t ω ↦ W N t ω * S i t ω) F P := by
    have hNl : IsLocalMartingale N F P := .of_prop ⟨hmN.martingale, hmN.cadlag⟩
    obtain ⟨A, hA⟩ := exists_isPredictableBracket hmN.isLocallySquareIntegrable
      hmN.martingale.stronglyAdapted hmN.cadlag (hS i) (hSa i) (hSc i)
    have h₁ : IsPredictableBracket F P N (W (S i)) (W A) :=
      (hA.swap.stoppedProcess_sub_left (hloc (hS i)) (hSa i) (hSc i)
        hNl hmN.martingale.stronglyAdapted hmN.cadlag hσ hτ).swap
    have h₂ : IsPredictableBracket F P N (W (S i)) 0 :=
      (isPredictableBracket_zero_iff
        ((hmN.martingale.stronglyAdapted 0).mul ((hwi i).adapted 0))).2 (hN i)
    have h₃ := hA.stoppedProcess_sub_left hNl hmN.martingale.stronglyAdapted hmN.cadlag
      (hloc (hS i)) (hSa i) (hSc i) hσ hτ
    refine isLocalMartingale_congr_ae h₃.isLocalMartingale
      (fun t ↦ (hNw.martingale.stronglyAdapted t).mul (hSa i t))
      (fun ω ↦ (hNw.cadlag ω).mul (hSc i ω)) ?_
    filter_upwards [h₁.ae_eq h₂] with ω hw t
    change W N t ω * S i t ω - W N 0 ω * S i 0 ω - W A t ω = _
    simp only [hz0 N ω, hw t, Pi.zero_apply, zero_mul, sub_zero]
  refine ⟨a + stoppedValue N σ, (fun i ↦ cutIoc τ (H i) - cutIoc σ (H i)), Y, B, W N,
    (ha.mono hinitial).add hmσ, ha₂.add hL2σ, ?_, hY', hmY, hB', hB₂, hNw,
    .of_forall (hz0 N), horth, ?_⟩
  · intro i t ω hout
    change cutIoc τ (H i) (t, ω) - cutIoc σ (H i) (t, ω) = 0
    by_cases h : (t : WithTop ℝ≥0) ≤ σ ω
    · rcases eq_zero_or_pos t with rfl | ht
      · simp [cutIoc]
      · rw [cutIoc_of_le ht (h.trans (hστ ω)), cutIoc_of_le ht h, sub_self]
    · have hf : τ ω < t := lt_of_not_ge (fun ht ↦ hout ⟨lt_of_not_ge h, ht⟩)
      rw [cutIoc_of_lt hf, cutIoc_of_lt (lt_of_not_ge h), sub_self]
  · filter_upwards [he, hNτ] with ω hw hn
    rw [show W N T ω = stoppedValue N τ ω - stoppedValue N σ ω from congrFun (hT N) ω,
      hn, Pi.add_apply]
    linarith only [hw]

end MathFinLib
