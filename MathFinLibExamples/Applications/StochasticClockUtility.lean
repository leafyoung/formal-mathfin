/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# Financing a share-linked withdrawal at a stopping time

An account owes the discounted spot price of one share when a bounded stopping rule triggers.
Buy the share at inception and sell it at the stopping time. The deflator budget rules out cheaper
financing because the physical law is a martingale law in this example. If the payment can fall
below the initial spot, it must also exceed that amount with positive probability, so holding the
same initial capital entirely in cash does not finance the withdrawal.

If the account instead chooses how much to consume at that stopping time and has logarithmic
utility, the optimal value is `log x`. Saving the initial capital `x` in cash and consuming it
at the trigger attains the value.
-/

@[expose] public section

namespace MathFinLib.Examples

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped NNReal ENNReal

/-- A random share-linked withdrawal has least financing capital equal to the initial share price.
The payment genuinely varies: it can fall below the initial price and also exceed it. The result
uses bounded stopping and a locally bounded martingale market, not general NUPBR. -/
theorem stoppedShareWithdrawal_leastCapital {Ω ι : Type*} [Fintype ι]
    {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsComplete P] [𝓕.IsRightContinuous]
    {S : ι → ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0} {T : ℝ≥0} {s₀ : ℝ} (i : ι)
    (hS : ∀ j, IsIntegrator 𝓕 P (S j)) (hM : ∀ j, Martingale (S j) 𝓕 P)
    (hb : ∀ j, IsLocallyBounded 𝓕 P (uncurry fun t ω ↦ S j t ω - S j 0 ω))
    (h₀ : ∀ f : Ω → ℝ, StronglyMeasurable[𝓕 0] f → ∃ a : ℝ, f =ᵐ[P] fun _ ↦ a)
    (hstart : S i 0 =ᵐ[P] fun _ ↦ s₀) (hpos : ∀ t ω, 0 ≤ S i t ω)
    (hτ : IsStoppingTime 𝓕 τ) (hτ₀ : ∀ ω, 0 < τ ω) (hτT : ∀ ω, τ ω ≤ T)
    (hdown : P {ω | stoppedValue (S i) τ ω < s₀} ≠ 0) :
    IsLeast {x | FinancesConsumption 𝓕 P S T x (clockAtom τ (stoppedValue (S i) τ))} s₀ ∧
      P {ω | s₀ < stoppedValue (S i) τ ω} ≠ 0 := by
  let ξ := stoppedValue (S i) τ
  have hrc (j : ι) (ω : Ω) : IsRightContinuous (S j · ω) := ((hS j).cadlag ω).isRightContinuous
  have hξ : StronglyMeasurable[hτ.measurableSpace] ξ :=
    stronglyMeasurable_stoppedValue ((hM i).stronglyAdapted.isStronglyProgressive_of_rightContinuous
      (hrc i)) (hrc i) hτ
  have hξ₀ (ω : Ω) : 0 ≤ ξ ω := hpos _ ω
  have hstop : stoppedProcess (S i) τ T = ξ :=
    funext fun ω ↦ stoppedProcess_eq_of_ge (hτT ω)
  have hξi : Integrable ξ P := hstop ▸ ((hM i).stoppedProcess (hrc i) hτ).integrable T
  have hmean := (hM i).integral_stoppedProcess (hrc i) hτ T
  rw [hstop, integral_congr_ae hstart, integral_const, probReal_univ, one_smul] at hmean
  have hP : P ∈ localMartingaleLaws 𝓕 P fun j t ω ↦ S j (min t T) ω - S j 0 ω := by
    refine ⟨⟨inferInstance, Measure.AbsolutelyContinuous.rfl, Measure.AbsolutelyContinuous.rfl⟩, ?_⟩
    intro j
    have hj : Martingale (fun t ↦ S j (min t T)) 𝓕 P := by
      simpa only [stoppedProcess_coe_const] using
        (hM j).stoppedProcess (hrc j) (isStoppingTime_const 𝓕 T)
    have hjc (ω : Ω) : IsCadlag (fun t ↦ S j (min t T) ω) :=
      ((hS j).cadlag ω).comp_of_monotone_of_continuous (fun _ _ h ↦ min_le_min_right T h)
        (continuous_id.min continuous_const)
    exact isLocalMartingale_sub (Martingale.IsLocalMartingale hj hjc)
      (isLocalMartingale_const ((hS j).adapted 0))
  have hD : IsDensityProcess 𝓕 P P (fun _ _ ↦ 1) := by
    refine ⟨fun _ ↦ stronglyMeasurable_const, fun _ ↦ IsCadlag.const,
      fun _ ↦ .of_forall fun _ ↦ zero_le_one, fun t ↦ ?_⟩
    simp only [ENNReal.ofReal_one]
    change P.trim (𝓕.le t) = (P.withDensity (1 : Ω → ℝ≥0∞)).trim (𝓕.le t)
    rw [withDensity_one]
  have hZ := hD.isClockDeflator h₀ hP
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · classical
    let Y := stoppedProcess (fun t ω ↦ S i t ω - S i 0 ω) τ
    refine ⟨_, Y, (isVectorIntegral_single hS i).stoppedProcess hτ, ?_⟩
    filter_upwards [hstart] with ω hω t _
    dsimp only [Y]
    by_cases ht : τ ω ≤ t
    · rw [clockAtom, ite_eq_left ht, stoppedProcess_eq_of_ge ht]
      change S i (τ ω).untopA ω ≤ s₀ + (S i (τ ω).untopA ω - S i 0 ω)
      linarith
    · rw [clockAtom, ite_eq_right ht, stoppedProcess_eq_of_le (le_of_not_ge ht)]
      linarith [hpos t ω]
  · intro x hx
    have hbudget := (financesConsumption_clockAtom_iff_deflators hS hb ⟨P, hP⟩ h₀ hτ hτ₀
      hτT hξ hξ₀).mp hx _ hZ
    have hle : (∫ ω, ξ ω ∂P) ≤ x := by
      simpa only [stoppedValue, mul_one] using hbudget.2
    rwa [hmean] at hle
  · intro h
    have hle : ∀ᵐ ω ∂P, ξ ω ≤ s₀ := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp h] with ω hω
      exact le_of_not_gt hω
    have hzero : ∫ ω, s₀ - ξ ω ∂P = 0 := by
      rw [integral_sub (integrable_const s₀) hξi, integral_const, probReal_univ, one_smul,
        hmean, sub_self]
    have he := (integral_eq_zero_iff_of_nonneg_ae (hle.mono fun _ hω ↦ sub_nonneg.mpr hω)
      ((integrable_const s₀).sub hξi)).mp hzero
    apply hdown
    refine measure_eq_zero_iff_ae_notMem.mpr ?_
    filter_upwards [he] with ω hω
    change s₀ - ξ ω = 0 at hω
    exact fun hlt ↦ (ne_of_gt (sub_pos.mpr hlt)) hω

/-- In a physical martingale market, optimal log utility on the clock with one unit jump at
a bounded stopping time is `log x`. Consuming the full capital at the trigger is financed.
The claim is about the optional clock measure, so rates can vary with the path and the date. -/
theorem logUtility_unitClockAtom {Ω ι : Type*} [Fintype ι]
    {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsComplete P]
    {S : ι → ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0} {T : ℝ≥0} {x : ℝ}
    (hS : ∀ j, IsIntegrator 𝓕 P (S j)) (hM : ∀ j, Martingale (S j) 𝓕 P)
    (hτ : IsStoppingTime 𝓕 τ) (hτ₀ : ∀ ω, 0 < τ ω) (hτT : ∀ ω, τ ω ≤ T) (hx : 0 < x) :
    letI : MeasurableSpace (ℝ≥0 × Ω) := optionalSigmaAlgebra 𝓕
    let hκ := isCadlagIncreasing_clockAtom (ξ := fun _ ↦ 1) hτ hτ₀
      stronglyMeasurable_const (fun _ ↦ zero_le_one)
    let μ := hκ.optionalClockMeasure T P
    let C := polarL0 μ (lawDensities μ (hκ.clockPricingMeasures P S T))
    primalUtilityValue μ Real.log C x = (Real.log x : EReal) ∧
      hκ.FinancesRate P S T x (fun _ ↦ x) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := optionalSigmaAlgebra 𝓕
  let κ := clockAtom τ (fun _ ↦ 1)
  have hκ : IsCadlagIncreasing 𝓕 κ :=
    isCadlagIncreasing_clockAtom hτ hτ₀ stronglyMeasurable_const (fun _ ↦ zero_le_one)
  let μ := hκ.optionalClockMeasure T P
  let 𝒬 := hκ.clockPricingMeasures P S T
  let C := polarL0 μ (lawDensities μ 𝒬)
  let D := polarL0 μ C
  have hκT (ω : Ω) : κ T ω = 1 := ite_eq_left (hτT ω)
  have hmass (Q : Measure Ω) [IsProbabilityMeasure Q] :
      hκ.optionalClockMeasure T Q univ = 1 := by
    rw [hκ.optionalClockMeasure_univ]
    calc
      ∫⁻ ω, ENNReal.ofReal (κ T ω) ∂Q = ∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂Q :=
        lintegral_congr fun ω ↦ (congrArg ENNReal.ofReal (hκT ω)).trans ENNReal.ofReal_one
      _ = 1 := by rw [lintegral_one, measure_univ]
  have : IsProbabilityMeasure μ := ⟨hmass P⟩
  have hPP : IsEquivProbMeasure P P :=
    ⟨inferInstance, Measure.AbsolutelyContinuous.rfl, Measure.AbsolutelyContinuous.rfl⟩
  have hP : P ∈ Payoff.separatingLaws P (admissibleGains 𝓕 P S T) :=
    ⟨hPP, fun _ hg ↦ integral_admissibleGains_nonpos hPP
      (fun j ↦ isSigmaMartingale_of_isLocalMartingale
        (Martingale.IsLocalMartingale (hM j) (hS j).cadlag) (hS j).adapted (hS j).cadlag) hg⟩
  have hCD : IsUtilityDualPair μ C D :=
    hκ.isUtilityDualPair_clockPricingMeasures (.of_forall fun ω ↦ (hκT ω).le) ⟨P, hP⟩
  have hμprice : μ ∈ 𝒬 := ⟨P, hP, rfl⟩
  have hOne : (fun _ : ℝ≥0 × Ω ↦ (1 : ℝ)) ∈ lawDensities μ 𝒬 :=
    ⟨⟨aemeasurable_const, .of_forall fun _ ↦ zero_le_one⟩, by
      simp only [ENNReal.ofReal_one]
      change μ.withDensity (1 : (ℝ≥0 × Ω) → ℝ≥0∞) ∈ 𝒬
      rwa [withDensity_one]⟩
  have hOneD : (fun _ ↦ (1 : ℝ)) ∈ D := subset_polarL0_polarL0 lawDensities_subset hOne
  let y := deriv Real.log x
  have hy : 0 < y := isInadaUtility_log.deriv_pos hx
  have hV : utilityConjugate Real.log y = ((Real.log x - x * y : ℝ) : EReal) := by
    rw [isInadaUtility_log.utilityConjugate_eq hy, isInadaUtility_log.inverseMarginal_deriv hx]
  change primalUtilityValue μ Real.log C x = (Real.log x : EReal) ∧
    hκ.FinancesRate P S T x (fun _ ↦ x)
  constructor
  · refine le_antisymm ?_ (hCD.coe_le_primalUtilityValue hx)
    calc
      primalUtilityValue μ Real.log C x ≤ dualUtilityValue μ Real.log D y + ((x * y : ℝ) : EReal) :=
        hCD.primalUtilityValue_le_add hx hy
      _ ≤ erealIntegral μ (fun _ ↦ utilityConjugate Real.log (y * 1)) + ((x * y : ℝ) : EReal) :=
        add_le_add (dualUtilityValue_le hOneD y) le_rfl
      _ = (Real.log x : EReal) := by
        simp only [mul_one, erealIntegral_const, hV, ← EReal.coe_add, sub_add_cancel]
  · have hcx : IsOptionalProcess 𝓕 (curry (fun _ ↦ x)) :=
      show Measurable[optionalSigmaAlgebra 𝓕] (fun _ ↦ x) from measurable_const
    refine (hκ.financesRate_iff_separatingLaws hcx hx.le hS ⟨P, hP⟩).mpr fun Q hQ ↦ ?_
    have := hQ.1.isProb
    rw [lintegral_const, hmass Q, mul_one]

end MathFinLib.Examples
