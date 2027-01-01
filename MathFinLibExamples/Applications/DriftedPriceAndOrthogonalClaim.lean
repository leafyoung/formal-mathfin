/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# A drifted equity-linked claim with untraded insurance risk

Take a two-driver Brownian family in the pricing filtration. The discounted equity gain is
`W₀(t) + c t` through maturity `T`. The claim pays `k + W₀(T) + b W₁(T)`: fixed cash,
traded Brownian exposure, and a signed insurance shock of size `b`. Holding one share covers
the equity exposure, and the hedge needs cash `k - c T` to remove the equity's accumulated
physical drift. Varying `b` leaves initial cash unchanged, but every Föllmer–Schweizer hedge
leaves the same insurance residual, with physical second moment `b² T`.

The Brownian inputs are continuous and start at zero pathwise. The market is additive, not a
positive stock-price model; the insurance payoff need not be nonnegative. No predictable
representation assumption is needed. Processes are frozen at maturity to meet the hedge's
uniform-in-time `L²` requirement; all prices and uniqueness conclusions concern `[0, T]`.

## Main results

* `driftedPriceAndOrthogonalClaim`: construct the unit hedge, compute its conditional value under
  the canonical equivalent law at each date, and identify the capital, gains and residual of any
  other hedge for the same claim.

## References

* [H. Föllmer and M. Schweizer, *Hedging of Contingent Claims*][FollmerSchweizer1991].

## Tags

Föllmer–Schweizer decomposition, equity-linked claim, orthogonal residual, MSC 91G20
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace MathFinLib.Examples

open FilteredIto

/-- A unit equity holding prices the affine claim explicitly. The orthogonal driver remains
in the residual of every hedge, while the time-zero capital depends only on cash and equity drift. -/
theorem driftedPriceAndOrthogonalClaim {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {W : Fin 2 → ℝ≥0 → Ω → ℝ} (hW : IsBrownianFamily W F P)
    (hWc : ∀ j ω, Continuous (W j · ω)) (hW₀ : ∀ j ω, W j 0 ω = 0)
    (T : ℝ≥0) (c k b : ℝ) :
    let M (t : ℝ≥0) := W 0 (min t T)
    let A (t : ℝ≥0) (_ : Ω) := c * (min t T : ℝ≥0)
    let N (t : ℝ≥0) (ω : Ω) := b * W 1 (min t T) ω
    let S : Unit → ℝ≥0 → Ω → ℝ := fun _ ↦ M
    let C : Unit → ℝ≥0 → Ω → ℝ := fun _ ↦ A
    let ξ (ω : Ω) := k + W 0 T ω + b * W 1 T ω
    let Q := P.withDensity (fun ω ↦ ENNReal.ofReal (Real.exp (-(c * W 0 T ω) - c ^ 2 * T / 2)))
    IsFollmerSchweizerHedge F P S C T ξ (fun _ ↦ k - c * T) (Pi.single () 1) M A N ∧
      IsEquivProbMeasure P Q ∧
      (∀ t ≤ T, Q[ξ | F t] =ᵐ[Q] fun ω ↦ k + W 0 t ω + b * W 1 t ω - c * ((T : ℝ) - t)) ∧
      (∀ {a H Y B R}, IsFollmerSchweizerHedge F P S C T ξ a H Y B R →
        a =ᵐ[P] (fun _ ↦ k - c * T) ∧
          ∀ᵐ ω ∂P, ∀ t ≤ T, Y t ω = M t ω ∧ B t ω = A t ω ∧ R t ω = N t ω) ∧
      (∫ ω, N T ω ^ 2 ∂P) = b ^ 2 * T := by
  intro M A N S C ξ Q
  let clock (t : ℝ≥0) (_ : Ω) : ℝ := (min t T : ℝ≥0)
  let L : ℝ≥0 → Ω → ℝ := c • M
  let D (t : ℝ≥0) (ω : Ω) := c ^ 2 * clock t ω
  have hfrozen (j : Fin 2) (ω : Ω) : Continuous fun t ↦ W j (min t T) ω :=
    (hWc j ω).comp (continuous_id.min continuous_const)
  have freezeL2 {X : ℝ≥0 → Ω → ℝ} (hm : Martingale X F P)
      (hc : ∀ ω, Continuous (X · ω)) (hT : MemLp (X T) 2 P) :
      IsSquareIntegrable (fun t ↦ X (min t T)) F P := by
    refine isSquareIntegrable_of_ae_eq_condExp hT
      (martingale_min_of_martingale hm T).stronglyAdapted
      (fun ω ↦ ((hc ω).comp (continuous_id.min continuous_const)).isCadlag) fun t ↦ ?_
    rcases le_total t T with ht | ht
    · simpa only [min_eq_left ht] using (hm.condExp_ae_eq ht).symm
    · rw [min_eq_right ht, condExp_of_stronglyMeasurable (F.le t)
        ((hm.stronglyAdapted T).mono (F.mono ht)) (hm.integrable T)]
  have hM : IsSquareIntegrable M F P :=
    freezeL2 (hW.filtered 0).isMarkovMartingale.martingale (hWc 0) (hW.memLp 0 T)
  have hN : IsSquareIntegrable N F P :=
    freezeL2 ((hW.filtered 1).isMarkovMartingale.martingale.smul b)
      (fun ω ↦ (hWc 1 ω).const_mul b) ((hW.memLp 1 T).const_smul b)
  have hMl : IsLocalMartingale M F P := .of_prop ⟨hM.martingale, hM.cadlag⟩
  have hclock : IsBracket F P M clock := by
    simpa only [stoppedProcess_coe_const] using
      (isBracket_brownian (hW.filtered 0)).stoppedProcess (hWc 0) (hW₀ 0) (isStoppingTime_const F T)
  have hClockLocal := hclock.isLocalBracket (hfrozen 0)
  have hMM := ((isLocalBracket_iff_isPredictableBracket (hM.martingale.stronglyAdapted 0)).1
    hClockLocal).2
  have hMzero : IsPredictableBracket F P M 0 0 := by
    refine (isPredictableBracket_zero_iff
      ((hM.martingale.stronglyAdapted 0).mul stronglyMeasurable_zero)).2 ?_
    simp only [Pi.zero_apply, mul_zero]
    exact isLocalMartingale_const stronglyMeasurable_const
  have hC (i : Unit) : IsPredictableBracket F P (S i) L (C i) := by
    change IsPredictableBracket F P M (c • M) (c • clock)
    simpa only [zero_add] using hMzero.add_smul_right hMM c
  have hD : IsLocalBracket F P L D := hClockLocal.const_mul c
  have hGain : IsVectorIntegral F P S (Pi.single () 1) M := by
    simpa only [S, M, min_eq_left (zero_le (a := T)), hW₀, sub_zero] using
      (isVectorIntegral_single (S := S)
        (fun _ ↦ isIntegrator_of_isLocalMartingale hMl hM.martingale.stronglyAdapted hM.cadlag) ())
  have hDrift : IsVectorIntegral F P C (Pi.single () 1) A := by
    simpa only [C, A, min_eq_left (zero_le (a := T)), NNReal.coe_zero, mul_zero, sub_zero] using
      (isVectorIntegral_single (S := C) (fun i ↦ (hC i).finiteVariation.isIntegrator) ())
  obtain ⟨ϑ, hRisk⟩ := hGain.exists_smul c
  have hLc (ω : Ω) : Continuous (L · ω) := (hfrozen 0 ω).const_mul c
  have hLl : IsLocalMartingale L F P :=
    .of_prop ⟨hM.martingale.smul c, fun ω ↦ (hLc ω).isCadlag⟩
  have hLs := isLocallySquareIntegrable_of_continuous hLl hRisk.adapted hLc
  have hS (i : Unit) : IsLocallySquareIntegrable (S i) F P := hM.isLocallySquareIntegrable
  have hL₀ (ω : Ω) : L 0 ω = 0 := by simp [L, M, hW₀]
  let K : ℝ≥0 := ⟨c ^ 2 * T, mul_nonneg (sq_nonneg c) T.coe_nonneg⟩
  have hK : ∀ᵐ ω ∂P, D T ω ≤ K := .of_forall fun _ ↦ by
    change c ^ 2 * (min T T : ℝ≥0) ≤ c ^ 2 * T
    rw [min_self]
  have hedge : IsFollmerSchweizerHedge F P S C T ξ
      (fun _ ↦ k - c * T) (Pi.single () 1) M A N :=
    { adapted_capital := stronglyMeasurable_const
      squareIntegrable_capital := memLp_const _
      martingaleIntegral := hGain
      squareIntegrable_gain := hM
      driftIntegral := hDrift
      squareIntegrable_drift := memLp_const _
      squareIntegrable_residual := hN
      residual_zero := .of_forall fun ω ↦ by simp [N, hW₀]
      orthogonal := fun _ ↦ .of_prop
        ⟨by
          simp only [N, S, M, mul_assoc]
          exact (martingale_min_of_martingale (hW.martingale_mul (j := 1) (k := 0) (by decide)) T).smul b,
          fun ω ↦ (((hfrozen 1 ω).const_mul b).mul (hfrozen 0 ω)).isCadlag⟩
      terminal := .of_forall fun ω ↦ by
        simp only [ξ, M, A, N, min_self]
        ring }
  have hQ : P.withDensity (fun ω ↦ ENNReal.ofReal (Real.exp (-L T ω - D T ω / 2))) = Q := by
    simp only [Q, D, clock, L, M, min_self, Pi.smul_apply, smul_eq_mul]
  obtain ⟨he, hv⟩ := hedge.condExp_of_boundedEnergy hRisk hS hLs hLc hL₀ hD hC hK
  rw [hQ] at he hv
  refine ⟨hedge, he, fun t ht ↦ (hv t ht).symm.trans (.of_forall fun ω ↦ ?_), ?_, ?_⟩
  · simp only [M, A, N, min_eq_left ht]
    ring
  · intro a H Y B R h
    obtain ⟨ha, heq⟩ := h.ae_eq_of_boundedEnergy hedge hRisk hS hLs hLc hL₀ hD hC hK
    exact ⟨ha, heq.mono fun ω hw t ht ↦ (hw t ht).2⟩
  · have hsecond : (∫ ω, W 1 T ω ^ 2 ∂P) = (T : ℝ) := by
      simpa only [hW₀, sub_zero, NNReal.coe_zero] using
        (ItoIsometryAdapted.integral_increment_sq (hW.law 1) (zero_le : 0 ≤ T))
    simp only [N, min_self, mul_pow, integral_const_mul, hsecond]

end MathFinLib.Examples
