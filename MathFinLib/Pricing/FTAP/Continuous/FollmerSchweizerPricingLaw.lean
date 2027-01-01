/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Martingales.BoundedBracketDensity
public import MathFinLib.Probability.Martingales.Semimartingale.ExponentialBracketChange
public import MathFinLib.Probability.Martingales.Semimartingale.KunitaWatanabe
public import MathFinLib.Probability.Martingales.Semimartingale.StoppedBracketInterval

/-!
# The minimal martingale law for a bounded trade-risk clock

On a finite horizon, let `L` be the stochastic integral of the risk price against the traded
martingales. With a bounded quadratic-variation clock, the exponential of `−L` gives an equivalent
probability law with a square-integrable density. Under this law the prices with drift
`⟨Sⁱ,L⟩` are local martingales. Any locally square-integrable martingale orthogonal to all the
traded martingales stays local under this law, which is the minimality property.

## Main results

* `exists_boundedEnergyRiskLaw`: the normalized exponential tilt and its bracket drift correction.
* `exists_boundedEnergyMinimalLaw`: the correction for drifted assets and preservation of
  orthogonal local martingales when the risk driver is a traded integral.

## References

* [H. Föllmer and M. Schweizer, *Hedging of Contingent Claims*][FollmerSchweizer1991].

## Tags

minimal martingale measure, Föllmer–Schweizer decomposition, bounded mean oscillation, MSC 91G20
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace MathFinLib

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} [F.IsComplete P] {L D : ℝ≥0 → Ω → ℝ} {T K : ℝ≥0}

/-- Tilting by the exponential of the negative continuous risk driver removes exactly the
opposite predictable bracket. Thus adding `⟨X,L⟩` gives a local martingale in the new law.
The driver and its bracket are frozen at the selected maturity. -/
private theorem exists_boundedEnergyRiskLaw_of_stopped
    (hL : IsLocalMartingale L F P) (hLa : StronglyAdapted F L)
    (hLc : ∀ ω, Continuous (L · ω)) (hL₀ : ∀ ω, L 0 ω = 0) (hD : IsLocalBracket F P L D)
    (hK : ∀ᵐ ω ∂P, D T ω ≤ K) (hLstop : ∀ t, L (min t T) = L t)
    (hDstop : ∀ t, D (min t T) = D t) :
    ∃ (Q : Measure Ω) (Z : ℝ≥0 → Ω → ℝ),
      (∀ t ω, Z t ω = Real.exp (-L t ω - D t ω / 2)) ∧
      Q = P.withDensity (fun ω ↦ ENNReal.ofReal (Z T ω)) ∧ IsEquivProbMeasure P Q ∧
      IsDensityProcess F P Q Z ∧ MemLp (Z T) 2 P ∧
      ∀ X B : ℝ≥0 → Ω → ℝ, IsLocalMartingale X F P → StronglyAdapted F X →
        (∀ ω, IsCadlag (X · ω)) → IsPredictableBracket F P X L B →
          IsLocalMartingale (X + B) F Q := by
  let W (t : ℝ≥0) (ω : Ω) := -L t ω
  have hneg : -L = W := funext₂ fun _ _ ↦ by simp only [Pi.neg_apply, W]
  have hW : IsLocalMartingale W F P := by
    simpa only [W, neg_one_mul] using
      hL.mul_of_measurable_bot (g := fun _ ↦ -1) measurable_const
  have hWa : StronglyAdapted F W := fun t ↦ (hLa t).neg
  have hWc (ω : Ω) : Continuous (W · ω) := (hLc ω).neg
  have hW₀ (ω : Ω) : W 0 ω = 0 := by simp [W, hL₀]
  have hDA : IsLocalBracket F P W D := by
    simpa only [W, neg_one_mul, show (-1 : ℝ) ^ 2 = 1 by norm_num, one_mul] using
      hD.const_mul (-1)
  let Z (t : ℝ≥0) (ω : Ω) := Real.exp (W (min t T) ω - D (min t T) ω / 2)
  let Q : Measure Ω := P.withDensity (fun ω ↦ ENNReal.ofReal (Z T ω))
  have hZt (t : ℝ≥0) (ω : Ω) : Z t ω = Real.exp (-L t ω - D t ω / 2) := by
    simp only [Z, W, hLstop, hDstop]
  obtain ⟨hQ, hZ⟩ : IsEquivProbMeasure P Q ∧ IsDensityProcess F P Q Z :=
    hDA.isDensityProcess_exp_of_terminal_le hW hWa hWc hW₀ hK
  let _ : IsProbabilityMeasure Q := hQ.isProb
  have hZI : MemLp (Z T) 2 P := by
    refine (memLp_two_iff_integrable_sq ((hZ.adapted T).mono (F.le T)).aestronglyMeasurable).2 ?_
    simpa only [Z, min_self] using
      (hDA.integral_pow_exp_le_of_terminal_le hW hWa hWc hW₀ hK (n := 2) (by norm_num)).1
  let hWi := isIntegrator_of_isLocalMartingale hW hWa (fun ω ↦ (hWc ω).isCadlag)
  let J := hWi.isIntegralOperator_stochInt
  have hExp : ∀ᵐ ω ∂P, ∀ t, Z t ω = Z 0 ω * stochasticExp (stochInt F P W) W t ω := by
    filter_upwards [hDA.stochasticExp_ae_eq hW hWa hWc hW₀ J] with ω hw t
    rw [hw t, hZt t, hZt 0, hL₀, hD.zero]
    simp [W]
  refine ⟨Q, Z, hZt, rfl, hQ, hZ, hZI, ?_⟩
  intro X B hX hXa hXc hB
  have hz : IsPredictableBracket F P X 0 0 :=
    (isPredictableBracket_zero_iff (show StronglyMeasurable[F 0] (fun ω ↦ X 0 ω * (0 : ℝ)) by
      simp only [mul_zero]; exact stronglyMeasurable_const)).2 (by
        simp only [Pi.zero_apply, mul_zero]
        exact isLocalMartingale_const stronglyMeasurable_const)
  have hn : IsPredictableBracket F P X W (-B) := by
    simpa only [zero_add, neg_one_smul, hneg] using hz.add_smul_right hB (-1)
  simpa only [sub_neg_eq_add] using hZ.isLocalMartingale_sub_predictableBracket_of_continuousLog
    hQ.ac' J hWa (fun ω ↦ (hWc ω).isCadlag) (.of_forall hWc) hExp hX hXa hXc hn

/-- An exponential with bounded trade-risk energy gives an equivalent probability law. At
maturity both the density and transformed martingales are stopped. The market itself need not
be constant after maturity. -/
theorem exists_boundedEnergyRiskLaw
    (hL : IsLocalMartingale L F P) (hLa : StronglyAdapted F L)
    (hLc : ∀ ω, Continuous (L · ω)) (hL₀ : ∀ ω, L 0 ω = 0) (hD : IsLocalBracket F P L D)
    (hK : ∀ᵐ ω ∂P, D T ω ≤ K) :
    ∃ (Q : Measure Ω) (Z : ℝ≥0 → Ω → ℝ),
      (∀ t ω, Z t ω = Real.exp (-L (min t T) ω - D (min t T) ω / 2)) ∧
      Q = P.withDensity (fun ω ↦ ENNReal.ofReal (Z T ω)) ∧ IsEquivProbMeasure P Q ∧
      IsDensityProcess F P Q Z ∧ MemLp (Z T) 2 P ∧
      ∀ X B : ℝ≥0 → Ω → ℝ, IsLocalMartingale X F P → StronglyAdapted F X →
        (∀ ω, IsCadlag (X · ω)) → IsPredictableBracket F P X L B →
          IsLocalMartingale (fun t ↦ (X + B) (min t T)) F Q := by
  let σ : Ω → WithTop ℝ≥0 := fun _ ↦ T
  have hσ : IsStoppingTime F σ := isStoppingTime_const F T
  have hstop (X : ℝ≥0 → Ω → ℝ) : stoppedProcess X σ = fun t ↦ X (min t T) := by
    funext t
    simp only [σ, stoppedProcess_coe_const]
  have hLs := isLocalMartingale_stoppedProcess hL (hLa 0) hσ
  have hLas := stronglyAdapted_stoppedProcess hLa
    (fun ω ↦ (hLc ω).isCadlag.isRightContinuous) hσ
  have hLcs (ω : Ω) : Continuous (stoppedProcess L σ · ω) := (hLc ω).stoppedProcess σ
  have hDs : IsLocalBracket F P (stoppedProcess L σ) (stoppedProcess D σ) := by
    refine ⟨hD.toIsIncreasingProcess.stoppedProcess hσ, ?_⟩
    have h₀ : StronglyMeasurable[F 0] (fun ω ↦ L 0 ω ^ 2 - D 0 ω) :=
      ((hLa 0).pow 2).sub (hD.adapted 0)
    simpa only [hstop] using isLocalMartingale_stoppedProcess hD.localMartingale h₀ hσ
  have hfreeze (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) :
      stoppedProcess X σ (min t T) = stoppedProcess X σ t := by
    simp only [hstop, min_assoc, min_self]
  obtain ⟨Q, Z, hZt, hQ, he, hZ, hZ₂, hc⟩ := exists_boundedEnergyRiskLaw_of_stopped
    hLs hLas hLcs (fun ω ↦ by simpa only [hstop, zero_min] using hL₀ ω) hDs
    (by simpa only [hstop, min_self] using hK) (hfreeze L) (hfreeze D)
  refine ⟨Q, Z, fun t ω ↦ by simpa only [hstop] using hZt t ω, hQ, he, hZ, hZ₂, ?_⟩
  intro X B hX hXa hXc hB
  have hb := hB.stoppedProcess_min hX hXa hXc hL hLa (fun ω ↦ (hLc ω).isCadlag) hσ hσ
  simp only [min_self] at hb
  rw [show (fun t ↦ (X + B) (min t T)) = stoppedProcess X σ + stoppedProcess B σ from
    funext₂ fun t ω ↦ by simp only [hstop, Pi.add_apply]]
  exact hc _ _
    (isLocalMartingale_stoppedProcess hX (hXa 0) hσ)
    (stronglyAdapted_stoppedProcess hXa (fun ω ↦ (hXc ω).isRightContinuous) hσ)
    (fun ω ↦ (hXc ω).stoppedProcess σ) hb

variable {ι : Type*} [Fintype ι] [F.IsRightContinuous] {S C : ι → ℝ≥0 → Ω → ℝ}
  {ϑ : ι → ℝ≥0 × Ω → ℝ}

/-- The equivalent law obtained from the traded risk integral is minimal: it turns each drifted
price into a local martingale and preserves local martingales orthogonal to all the traded risks. -/
theorem exists_boundedEnergyMinimalLaw (hRisk : IsVectorIntegral F P S ϑ L)
    (hS : ∀ i, IsLocalMartingale (S i) F P) (hL : IsLocallySquareIntegrable L F P)
    (hLc : ∀ ω, Continuous (L · ω)) (hL₀ : ∀ ω, L 0 ω = 0) (hD : IsLocalBracket F P L D)
    (hC : ∀ i, IsPredictableBracket F P (S i) L (C i)) (hK : ∀ᵐ ω ∂P, D T ω ≤ K) :
    ∃ (Q : Measure Ω) (Z : ℝ≥0 → Ω → ℝ),
      (∀ t ω, Z t ω = Real.exp (-L (min t T) ω - D (min t T) ω / 2)) ∧
      Q = P.withDensity (fun ω ↦ ENNReal.ofReal (Z T ω)) ∧ IsEquivProbMeasure P Q ∧
      IsDensityProcess F P Q Z ∧ MemLp (Z T) 2 P ∧
      (∀ i, IsLocalMartingale (fun t ↦ (S i + C i) (min t T)) F Q) ∧
      ∀ N : ℝ≥0 → Ω → ℝ, IsLocallySquareIntegrable N F P → StronglyAdapted F N →
        (∀ ω, IsCadlag (N · ω)) → (∀ i, IsLocalMartingale (fun t ω ↦ N t ω * S i t ω) F P) →
        IsLocalMartingale (fun t ↦ N (min t T)) F Q := by
  obtain ⟨Q, Z, hZt, hQZ, hQ, hZ, hZ₂, hchange⟩ := exists_boundedEnergyRiskLaw
    (hL.mono fun _ h ↦ ⟨h.martingale, h.cadlag⟩) hRisk.adapted hLc hL₀ hD hK
  refine ⟨Q, Z, hZt, hQZ, hQ, hZ, hZ₂,
    fun i ↦ hchange _ _ (hS i) (hRisk.integrator i).adapted (hRisk.integrator i).cadlag (hC i), ?_⟩
  intro N hN hNa hNc ho
  have hprod := hRisk.isLocalMartingale_mul hL hS (fun i ↦ (hRisk.integrator i).adapted)
    (fun i ↦ (hRisk.integrator i).cadlag) hN hNa hNc ho
  have h0 := (isPredictableBracket_zero_iff ((hNa 0).mul (hRisk.adapted 0))).2 hprod
  simpa only [add_zero] using hchange N 0 (hN.mono fun _ h ↦ ⟨h.martingale, h.cadlag⟩) hNa hNc h0

end MathFinLib
