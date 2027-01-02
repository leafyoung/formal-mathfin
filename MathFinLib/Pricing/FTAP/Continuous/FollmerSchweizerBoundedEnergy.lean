/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.FTAP.Continuous.FollmerSchweizerWindow
public import MathFinLib.Probability.Martingales.ClockLevelStopping

/-!
# Vector Föllmer–Schweizer hedges at finite bounded energy

Partition a continuous trade-risk clock into finitely many stopping-time windows. Solve the
hedge backwards, passing the amount known at the left of each window to the preceding one.
The resulting positions are a single integrand against the original drifted prices; the
orthogonal residuals add to a square-integrable martingale orthogonal to each original asset.
There is no smallness restriction on the terminal clock cap.

## Main definitions

* `IsFollmerSchweizerHedge`: initial capital, the martingale and drift gains of the same integrand,
  and an orthogonal residual, all realizing the actual claim.

## Main results

* `exists_follmerSchweizer_of_boundedEnergy`: existence at a bounded continuous trade-risk clock.

## References

* [H. Föllmer and M. Schweizer, *Hedging of Contingent Claims*][FollmerSchweizer1991].

## Tags

Föllmer–Schweizer decomposition, quadratic hedging, stopping-time partition, MSC 91G20
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace MathFinLib

variable {Ω ι : Type*} [Fintype ι] {m : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous] {T : ℝ≥0}
  {S C : ι → ℝ≥0 → Ω → ℝ} {L D : ℝ≥0 → Ω → ℝ}

/-- A Föllmer–Schweizer hedge records the same predictable strategy against the martingale part
and the drift, with a square-integrable residual orthogonal to each traded martingale. -/
structure IsFollmerSchweizerHedge (F : Filtration ℝ≥0 m) (P : Measure Ω)
    (S C : ι → ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ξ a : Ω → ℝ) (H : ι → ℝ≥0 × Ω → ℝ)
    (Y B N : ℝ≥0 → Ω → ℝ) : Prop where
  /-- The initial capital is known at time zero. -/
  adapted_capital : StronglyMeasurable[F 0] a
  /-- The initial capital is in `L²`. -/
  squareIntegrable_capital : MemLp a 2 P
  /-- `Y` is the martingale-integrated part of the gain. -/
  martingaleIntegral : IsVectorIntegral F P S H Y
  /-- Its time slices have uniformly bounded `L²` norm. -/
  squareIntegrable_gain : IsSquareIntegrable Y F P
  /-- `B` is the drift-integrated part using the same positions. -/
  driftIntegral : IsVectorIntegral F P C H B
  /-- The terminal drift gain is in `L²`. -/
  squareIntegrable_drift : MemLp (B T) 2 P
  /-- The residual is a martingale bounded in `L²`. -/
  squareIntegrable_residual : IsSquareIntegrable N F P
  /-- The residual starts at zero. -/
  residual_zero : ∀ᵐ ω ∂P, N 0 ω = 0
  /-- The residual is orthogonal to each source of traded martingale risk. -/
  orthogonal : ∀ i, IsLocalMartingale (fun t ω ↦ N t ω * S i t ω) F P
  /-- The capital, total gain, and residual together match the claim. -/
  terminal : ∀ᵐ ω ∂P, ξ ω = a ω + Y T ω + B T ω + N T ω

omit [F.IsRightContinuous] in
/-- The sum of the martingale and drift gains is the integral against the actual increments of the
asset prices. This uses the integral's linearity in the integrator, with one common strategy. -/
theorem IsFollmerSchweizerHedge.isPriceIntegral {ξ a : Ω → ℝ} {H : ι → ℝ≥0 × Ω → ℝ}
    {Y B N : ℝ≥0 → Ω → ℝ} (h : IsFollmerSchweizerHedge F P S C T ξ a H Y B N) :
    IsVectorIntegral F P (S + C) H (Y + B) := h.martingaleIntegral.add_integrator h.driftIntegral

/-- The vector hedge exists whenever a continuous trade-risk clock has a finite deterministic
cap at maturity. Only local square integrability is needed for the traded martingales and the
driver of their drift brackets. No bound smaller than one is imposed on the whole horizon. -/
theorem exists_follmerSchweizer_of_boundedEnergy (hS : ∀ i, IsLocallySquareIntegrable (S i) F P)
    (hSa : ∀ i, StronglyAdapted F (S i)) (hSc : ∀ i ω, IsCadlag (S i · ω))
    (hL : IsLocallySquareIntegrable L F P) (hLa : StronglyAdapted F L)
    (hLc : ∀ ω, IsCadlag (L · ω)) (hD : IsPredictableBracket F P L L D)
    (hDinc : IsIncreasingProcess F D) (hC : ∀ i, IsPredictableBracket F P (S i) L (C i))
    {K : ℝ} (hK : ∀ᵐ ω ∂P, D T ω ≤ K) (ξ : Lp ℝ 2 P)
    (hξ : AEStronglyMeasurable[F T] (ξ : Ω → ℝ) P) :
    ∃ (a : Ω → ℝ) (H : ι → ℝ≥0 × Ω → ℝ) (Y B N : ℝ≥0 → Ω → ℝ),
      IsFollmerSchweizerHedge F P S C T (ξ : Ω → ℝ) a H Y B N := by
  let δ : ℝ≥0 := 1 / 2
  have hδ : 0 < (δ : ℝ) := by norm_num [δ]
  have hδ₁ : δ < 1 := by norm_num [δ]
  obtain ⟨n, τ, hn, hτ, hτ₀, hmono, hτT, hend, hcap⟩ := hDinc.exists_levelStopping_partition hδ hK
  let v (j : ℕ) : Ω → WithTop ℝ≥0 := if j < n then τ j else fun _ ↦ T
  have hv (j : ℕ) : IsStoppingTime F (v j) := by
    by_cases hj : j < n
    · simpa [v, hj] using hτ j
    · simpa [v, hj] using isStoppingTime_const F T
  have hvT (j : ℕ) (ω : Ω) : v j ω ≤ T := by
    by_cases hj : j < n
    · simpa only [v, ite_eq_left hj] using hτT j ω
    · simp only [v, ite_eq_right hj, le_rfl]
  have hv₀ : v 0 = fun _ ↦ 0 := by simpa only [v, ite_eq_left hn] using hτ₀
  have hvn : v n = fun _ ↦ (T : WithTop ℝ≥0) := ite_eq_right (lt_irrefl n)
  have hvm (j : ℕ) : v j ≤ v (j + 1) := by
    intro ω
    by_cases hj : j + 1 < n
    · simpa [v, hj, (Nat.lt_succ_self j).trans hj] using hmono ω (Nat.le_succ j)
    · simpa [v, hj] using hvT j ω
  have heq : ∀ᵐ ω ∂P, ∀ j, v j ω = τ j ω := by
    filter_upwards [hend] with ω hω j
    by_cases hj : j < n
    · simp [v, hj]
    · simp only [v, hj, ↓reduceIte]
      exact le_antisymm (hω ▸ hmono ω (le_of_not_gt hj)) (hτT j ω)
  have hb (j : ℕ) : ∀ᵐ ω ∂P, stoppedValue D (v (j + 1)) ω - stoppedValue D (v j) ω ≤ δ := by
    filter_upwards [heq] with ω hω
    simpa only [stoppedValue, hω] using (hcap j ω).2
  have hzero : (hv 0).measurableSpace ≤ F 0 := by
    simpa only [IsStoppingTime.measurableSpace_const] using
      (hv 0).measurableSpace_mono (isStoppingTime_const F (0 : ℝ≥0)) (fun ω ↦ (congrFun hv₀ ω).le)
  have hsolve (j : ℕ) (η : Lp ℝ 2 P)
      (hm : AEStronglyMeasurable[(hv (j + 1)).measurableSpace] (η : Ω → ℝ) P) :
      ∃ (a : Ω → ℝ) (H : ι → ℝ≥0 × Ω → ℝ) (Y B N : ℝ≥0 → Ω → ℝ),
        IsFollmerSchweizerHedge F P S C T (η : Ω → ℝ) a H Y B N := by
    induction j generalizing η with
    | zero =>
      obtain ⟨a, H, Y, B, N, ha, ha₂, _, hY, hmY, hB, hmB, hmN, hN₀, hN, hterm⟩ :=
        exists_follmerSchweizer_on_window hS hSa hSc hL hLa hLc hD hC (hv 0) (hv 1)
          (hvm 0) (hvT 1) (hb 0) hδ₁ η hm
      exact ⟨a, H, Y, B, N, ⟨ha.mono hzero, ha₂, hY, hmY, hB, hmB, hmN, hN₀, hN, hterm⟩⟩
    | succ j ih =>
      obtain ⟨a, H, Y, B, N, ha, ha₂, _, hY, hmY, hB, hmB, hmN, hN₀, hN, hterm⟩ :=
        exists_follmerSchweizer_on_window hS hSa hSc hL hLa hLc hD hC (hv (j + 1)) (hv (j + 2))
          (hvm (j + 1)) (hvT (j + 2)) (hb (j + 1)) hδ₁ η hm
      obtain ⟨a₀, H₀, Y₀, B₀, N₀, h⟩ := ih (ha₂.toLp a)
        (ha.aestronglyMeasurable.congr ha₂.coeFn_toLp.symm)
      refine ⟨a₀, H₀ + H, Y₀ + Y, B₀ + B, N₀ + N, h.adapted_capital, h.squareIntegrable_capital,
        ?_, h.squareIntegrable_gain.add hmY, ?_, h.squareIntegrable_drift.add hmB,
        h.squareIntegrable_residual.add hmN, ?_, ?_, ?_⟩
      · simpa only [one_smul] using h.martingaleIntegral.add_smul hY 1
      · simpa only [one_smul] using h.driftIntegral.add_smul hB 1
      · filter_upwards [h.residual_zero, hN₀] with ω h₀ h₁
        simp only [Pi.add_apply, h₀, h₁, add_zero]
      · intro i
        simpa only [Pi.add_apply, add_mul] using isLocalMartingale_add (h.orthogonal i) (hN i)
      · filter_upwards [hterm, h.terminal, ha₂.coeFn_toLp] with ω h₁ h₂ haω
        simp only [Pi.add_apply]
        rw [haω] at h₂
        linarith only [h₁, h₂]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  refine hsolve j ξ (hξ.mono ?_)
  simpa only [IsStoppingTime.measurableSpace_const] using
    (isStoppingTime_const F T).measurableSpace_mono (hv (j + 1)) (fun ω ↦ (congrFun hvn ω).ge)

end MathFinLib
