/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.FTAP.Continuous.FollmerSchweizerBoundedEnergy

/-!
# Uniqueness of the components of a Föllmer–Schweizer value process

Two hedges with indistinguishable value processes on `[0,T]` have the same capital, traded gain,
and residual there. The proof uses predictable finite variation of the price drifts, not continuity
of the traded martingales or a small-energy hypothesis. The strategies themselves need not coincide.

## Main results

* `IsFollmerSchweizerHedge.ae_eq_on_of_value_ae_eq_on`: uniqueness of the capital, integral against
  the traded price, and orthogonal residual on the common time interval.

## References

* [H. Föllmer and M. Schweizer, *Hedging of Contingent Claims*][FollmerSchweizer1991].

## Tags

Föllmer–Schweizer decomposition, quadratic hedging, uniqueness, MSC 91G20
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

variable {Ω ι : Type*} [Fintype ι] {m : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous] {T : ℝ≥0}
  {S C : ι → ℝ≥0 → Ω → ℝ} {H H' : ι → ℝ≥0 × Ω → ℝ}
  {Y Y' B B' N N' : ℝ≥0 → Ω → ℝ} {ξ ξ' a a' : Ω → ℝ}

omit [F.IsRightContinuous] in
/-- A vector integral against predictable finite variation integrators cannot be a nonzero local
martingale. A bounded strictly positive normalizer reduces the claim to the finite sum of
bounded-integrand Stieltjes integrals, without requiring componentwise pathwise integrability
of the original vector strategy. -/
private theorem ae_eq_zero_of_isLocalMartingale_driftIntegral
    (hC : ∀ i, IsCadlagFiniteVariation F (C i)) (hCp : ∀ i, IsStronglyPredictable F (C i))
    (hB : IsVectorIntegral F P C H B) (hBl : IsLocalMartingale B F P) :
    ∀ᵐ ω ∂P, ∀ t, B t ω = 0 := by
  classical
  let φ := normalizer H
  have hp : StronglyMeasurable[F.predictable] φ := stronglyMeasurable_normalizer hB.predictable
  have hb : IsLocallyBounded F P φ := isLocallyBounded_of_bounded (abs_normalizer_le H)
  have hpH (i : ι) := hp.mul (hB.predictable i)
  have hbH (i : ι) : IsLocallyBounded F P (φ * H i) :=
    isLocallyBounded_of_bounded (abs_normalizer_mul_le H i)
  let J : ι → ℝ≥0 → Ω → ℝ := fun i ↦ (hC i).stieltjesOperator (φ * H i)
  have hJ (s : Finset ι) : IsCadlagFiniteVariation F (∑ i ∈ s, J i) ∧
      IsStronglyPredictable F (∑ i ∈ s, J i) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact ⟨⟨fun _ ↦ stronglyMeasurable_zero, fun _ ↦ .const, fun _ ↦ rfl,
        fun _ ↦ (monotone_const.monotoneOn _).locallyBoundedVariationOn⟩, stronglyMeasurable_zero⟩
    | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact ⟨((hC i).isCadlagFiniteVariation_stieltjesOperator (hpH i) (hbH i)).add ih.1,
        ((hC i).isStronglyPredictable_stieltjesOperator (hCp i) (hpH i) (hbH i)).add ih.2⟩
  have hI := hB.isIntegrator.isIntegralOperator_stochInt
  have he : ∀ᵐ ω ∂P, ∀ t, stochInt F P B φ t ω = (∑ i, J i) t ω := by
    filter_upwards [hB.stochInt_ae_eq hp hb hbH, ae_all_iff.2 fun i ↦
      (hB.integrator i).isIntegralOperator_stochInt.ae_eq (hC i).isIntegralOperator (hpH i) (hbH i)]
        with ω h1 h2 t
    rw [h1 t]
    simp only [sumInt, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ ↦ h2 i t
  have hz := ae_eq_zero_of_isLocalMartingale_of_isStronglyPredictable
    (isLocalMartingale_congr_ae (hI.isLocalMartingale hBl hp hb) (hJ Finset.univ).1.adapted
      (hJ Finset.univ).1.cadlag he) (hJ Finset.univ).2 (hJ Finset.univ).1
  have hzero := he.mp (hz.mono fun ω h2 h1 t ↦ (h1 t).trans (h2 t))
  have hI₀ : IsIntegralOperator F P (0 : ℝ≥0 → Ω → ℝ) (fun _ ↦ 0) := by
    simpa only [zero_smul] using hI.const_smul 0
  have hX₀ : IsIntegrator F P (0 : ℝ≥0 → Ω → ℝ) :=
    isIntegrator_const stronglyMeasurable_zero
  have hInt₀ : IsVectorIntegral F P C H (0 : ℝ≥0 → Ω → ℝ) := by
    refine (isVectorIntegral_iff_of_ne_zero hB.integrator hB.predictable hp
      (fun z ↦ (normalizer_pos H z).ne') hb hbH).2 ⟨hX₀, .of_forall fun _ ↦ rfl, ?_⟩
    filter_upwards [hX₀.isIntegralOperator_stochInt.ae_eq hI₀ hp hb,
      hB.stochInt_ae_eq hp hb hbH, hzero] with ω h1 h2 h3 t
    rw [h1 t, ← h2 t, h3 t]
    rfl
  exact hB.ae_eq hInt₀

/-- Hedges with the same value process on `[0,T]` have indistinguishable gains and residuals and
almost surely equal time-zero capitals. This also identifies the martingale and drift parts of the
price integral separately. No uniqueness of integrands is asserted. -/
theorem IsFollmerSchweizerHedge.ae_eq_on_of_value_ae_eq_on
    (h : IsFollmerSchweizerHedge F P S C T ξ a H Y B N)
    (h' : IsFollmerSchweizerHedge F P S C T ξ' a' H' Y' B' N')
    (hS : ∀ i, IsLocallySquareIntegrable (S i) F P)
    (hC : ∀ i, IsCadlagFiniteVariation F (C i)) (hCp : ∀ i, IsStronglyPredictable F (C i))
    (hval : ∀ᵐ ω ∂P, ∀ t ≤ T, a ω + Y t ω + B t ω + N t ω = a' ω + Y' t ω + B' t ω + N' t ω) :
    a =ᵐ[P] a' ∧ ∀ᵐ ω ∂P, ∀ t ≤ T,
      (Y + B) t ω = (Y' + B') t ω ∧ Y t ω = Y' t ω ∧ B t ω = B' t ω ∧ N t ω = N' t ω := by
  have ha : a =ᵐ[P] a' := by
    filter_upwards [hval, h.martingaleIntegral.zero_ae_eq, h'.martingaleIntegral.zero_ae_eq,
      h.driftIntegral.zero_ae_eq, h'.driftIntegral.zero_ae_eq, h.residual_zero, h'.residual_zero]
        with ω hv hy hy' hb hb' hn hn'
    simpa only [hy, hy', hb, hb', hn, hn', add_zero] using hv 0 zero_le
  let D := Y - Y'
  let A := B - B'
  let R := N - N'
  let G := H + (-1 : ℝ) • H'
  have hD : IsVectorIntegral F P S G D := by
    simpa only [D, G, sub_eq_add_neg, neg_one_smul] using
      h.martingaleIntegral.add_smul h'.martingaleIntegral (-1)
  have hA : IsVectorIntegral F P C G A := by
    simpa only [A, G, sub_eq_add_neg, neg_one_smul] using
      h.driftIntegral.add_smul h'.driftIntegral (-1)
  have hDs := h.squareIntegrable_gain.sub h'.squareIntegrable_gain
  have hRs := h.squareIntegrable_residual.sub h'.squareIntegrable_residual
  have he : ∀ᵐ ω ∂P, ∀ t ≤ T, (-(D + R)) t ω = A t ω := by
    filter_upwards [ha, hval] with ω hcap hv t ht
    simp only [D, R, A, Pi.neg_apply, Pi.add_apply, Pi.sub_apply]
    linarith only [hv t ht, hcap]
  let τ : Ω → WithTop ℝ≥0 := fun _ ↦ T
  have hτ : IsStoppingTime F τ := isStoppingTime_const F T
  have hV := hDs.add hRs
  have hVl : IsLocalMartingale (-(D + R)) F P := by
    convert isLocalMartingale_sub
      (isLocalMartingale_const (P := P) (ξ := fun _ : Ω ↦ (0 : ℝ)) stronglyMeasurable_zero)
      (show IsLocalMartingale (D + R) F P from .of_prop ⟨hV.martingale, hV.cadlag⟩) using 1
    funext t ω
    simp only [Pi.neg_apply, zero_sub]
  have hAl : IsLocalMartingale (stoppedProcess A τ) F P :=
    isLocalMartingale_stoppedProcess_congr hτ
      (isLocalMartingale_stoppedProcess hVl (hV.martingale.stronglyAdapted 0).neg hτ)
      hA.adapted hA.cadlag (he.mono fun ω hw t ht ↦ hw t (WithTop.coe_le_coe.1 ht))
  have hAz : ∀ᵐ ω ∂P, ∀ t ≤ T, A t ω = 0 := by
    filter_upwards [ae_eq_zero_of_isLocalMartingale_driftIntegral hC hCp (hA.stoppedProcess hτ) hAl]
      with ω hw t ht
    simpa only [τ, stoppedProcess_coe_const, min_eq_left ht] using hw t
  have hSl (i : ι) : IsLocalMartingale (S i) F P :=
    (hS i).mono fun _ hw ↦ ⟨hw.martingale, hw.cadlag⟩
  have hRS (i : ι) : IsLocalMartingale (fun t ω ↦ R t ω * S i t ω) F P := by
    convert isLocalMartingale_sub (h.orthogonal i) (h'.orthogonal i) using 1
    funext t ω
    exact sub_mul (N t ω) (N' t ω) (S i t ω)
  have hRD := martingale_mul_of_isLocalMartingale hRs hDs
    (hD.isLocalMartingale_mul hDs.isLocallySquareIntegrable hSl (fun i ↦ (hD.integrator i).adapted)
      (fun i ↦ (hD.integrator i).cadlag) hRs.isLocallySquareIntegrable
      hRs.martingale.stronglyAdapted hRs.cadlag hRS)
  have hDz (t : ℝ≥0) (ht : t ≤ T) : D t =ᵐ[P] (0 : Ω → ℝ) := by
    have hm := hRD.setIntegral_eq (zero_le (a := t)) MeasurableSet.univ
    simp only [setIntegral_univ] at hm
    have hm0 : (∫ ω, R 0 ω * D 0 ω ∂P) = 0 :=
      integral_eq_zero_of_ae (hD.zero_ae_eq.mono fun ω hw ↦ by simp [hw])
    have hsq : (∫ ω, D t ω ^ 2 ∂P) = 0 := by
      rw [← neg_zero, ← hm0, hm, ← integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [he, hAz] with ω h1 h2
      have hR : R t ω = -D t ω := by
        have h3 := (h1 t ht).trans (h2 t ht)
        simp only [Pi.neg_apply, Pi.add_apply] at h3
        linarith only [h3]
      change D t ω ^ 2 = -(R t ω * D t ω)
      simp only [hR, neg_mul, neg_neg, sq]
    exact ((integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) (hDs.memLp_two t).integrable_sq).1
      hsq).mono fun ω hw ↦ pow_eq_zero_iff two_ne_zero |>.1 hw
  have hDall : ∀ᵐ ω ∂P, ∀ t ∈ Iic T, D t ω = 0 :=
    ae_forall_mem_eq_of_isRightContinuousOn (s := Iic T) (Y := fun _ _ ↦ 0)
      (.of_forall fun ω ↦ (hDs.cadlag ω).isRightContinuous.isRightContinuousOn)
      (.of_forall fun _ _ _ ↦ continuousWithinAt_const) hDz
  refine ⟨ha, ?_⟩
  filter_upwards [he, hDall, hAz] with ω h1 h2 h3 t ht
  have hY : Y t ω = Y' t ω := sub_eq_zero.1 (h2 t ht)
  have hB : B t ω = B' t ω := sub_eq_zero.1 (h3 t ht)
  refine ⟨by simp only [Pi.add_apply, hY, hB], hY, hB, ?_⟩
  have h4 := h1 t ht
  simp only [D, A, R, Pi.neg_apply, Pi.add_apply, Pi.sub_apply, hY, hB, sub_self, zero_add] at h4
  exact sub_eq_zero.1 (neg_eq_zero.1 h4)

end MathFinLib
