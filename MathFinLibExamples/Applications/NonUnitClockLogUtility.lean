/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# Log utility on a clock of deterministic mass

When the physical unit process is a deflator and the optional clock has deterministic terminal
mass `c ∈ (0, 1]`, an investor with capital `x > 0` consumes at rate `x / c`. The clock can have
random timing and jumps. Cash pays the resulting withdrawals and the physical budget is exact.
Log utility is `c * log (x / c)`, with marginal dual price `c / x`.

This example uses the general local-deflator utility theorem, but the specified reference
and budget-certifying deflator is the unit process, not a strict local martingale.

## Main results

* `logUtility_of_deterministicClockMass`: exact value, optimal financing and marginal price.
* `logUtility_twoClockPayments`: the case of two ordered payments with clock mass `3 / 4`.

## References

* [O. Mostovyi, *Necessary and sufficient conditions in the problem of optimal investment with
  intermediate consumption*][Mostovyi2015IntermediateConsumption], Theorem 3.2.

## Tags

stochastic clock, consumption, logarithmic utility, local martingale deflator, MSC 91G10
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Function Set
open scoped NNReal ENNReal Topology

namespace MathFinLib.Examples.NonUnitClockLogUtility

variable {Ω ι : Type*} [Fintype ι] {m : MeasurableSpace Ω} {P : Measure Ω}
  [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsComplete P]
  {S : ι → ℝ≥0 → Ω → ℝ} {κ : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {c x : ℝ}

private theorem financesRate_inv_mass (hκ : IsCadlagIncreasing 𝓕 κ)
    (hmass : κ T =ᵐ[P] fun _ ↦ c) (hc : 0 < c) (hS : ∀ i, IsIntegrator 𝓕 P (S i)) :
    hκ.FinancesRate P S T 1 (fun _ ↦ c⁻¹) := by
  have hr := (inv_pos.mpr hc).le
  have hA := hκ.const_smul hr
  refine ⟨c⁻¹ • κ, hA, .of_forall fun ω t _ ↦ ?_, ?_⟩
  · rw [withDensity_const]
    refine Measure.ext_of_Iic _ _ fun s ↦ ?_
    rw [smul_apply, hA.pathMeasure_Iic, hκ.pathMeasure_Iic, smul_eq_mul, ← ENNReal.ofReal_mul hr]
    rfl
  · obtain ⟨K, hK⟩ := (isAdmissibleIntegral_zero hS T).exists_integrand
    refine ⟨K, 0, hK, ?_⟩
    filter_upwards [hmass] with ω hω t ht
    change c⁻¹ * κ t ω ≤ 1 + 0
    calc
      _ ≤ c⁻¹ * κ T ω := mul_le_mul_of_nonneg_left (hκ.mono ω ht) hr
      _ = _ := by rw [hω, inv_mul_cancel₀ hc.ne', add_zero]

variable [𝓕.IsRightContinuous]

/-- The financed constant rate `x / c` attains the random log-utility value and exhausts the
physical budget. The derivative of the value is the positive dual price in the general
clock optimum. Only the terminal mass is deterministic; the clock need not be. -/
theorem logUtility_of_deterministicClockMass (hκ : IsCadlagIncreasing 𝓕 κ)
    (hOne : IsClockDeflator 𝓕 P S T (fun _ _ ↦ 1)) (hT : 0 < T)
    (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (h₀ : ∀ f : Ω → ℝ, StronglyMeasurable[𝓕 0] f → ∃ a : ℝ, f =ᵐ[P] fun _ ↦ a)
    (hmass : κ T =ᵐ[P] fun _ ↦ c) (hc : 0 < c) (hc₁ : c ≤ 1) (hx : 0 < x) :
    letI : MeasurableSpace (ℝ≥0 × Ω) := optionalSigmaAlgebra 𝓕
    let μ := hκ.optionalClockMeasure T P
    let C := polarL0 μ (clockDeflatorRates 𝓕 P S T)
    let u := randomPrimalUtilityValue μ (fun _ ↦ Real.log) C
    u x = ((c * Real.log (x / c) : ℝ) : EReal) ∧
      hκ.FinancesRate P S T x (fun _ ↦ x / c) ∧
      erealIntegral μ (fun _ ↦ extendedUtility Real.log (x / c)) = u x ∧
      (∫ _ : ℝ≥0 × Ω, x / c ∂μ) = x ∧
      deriv (fun a ↦ (u a).toReal) x = c / x ∧
      hκ.HasRandomClockUtilityOptimum P S T x (fun _ ↦ Real.log) C := by
  let : MeasurableSpace (ℝ≥0 × Ω) := optionalSigmaAlgebra 𝓕
  let μ := hκ.optionalClockMeasure T P
  let G := clockDeflatorRates 𝓕 P S T
  let C := polarL0 μ G
  let U : ℝ≥0 × Ω → ℝ → ℝ := fun _ ↦ Real.log
  let u := randomPrimalUtilityValue μ U C
  have hκT : ∀ᵐ ω ∂P, κ T ω ≤ 1 := hmass.mono fun _ he ↦ he.trans_le hc₁
  have hm : μ univ = ENNReal.ofReal c := by
    rw [hκ.optionalClockMeasure_univ]
    have he : (fun ω ↦ ENNReal.ofReal (κ T ω)) =ᵐ[P] fun _ ↦ ENNReal.ofReal c :=
      hmass.mono fun _ hω ↦ congrArg ENNReal.ofReal hω
    rw [lintegral_congr_ae he, lintegral_const, measure_univ, mul_one]
  have hμ : μ ≠ 0 := by
    intro hz
    exact (ENNReal.ofReal_pos.mpr hc).ne' (hm.symm.trans (by simp [hz]))
  have : IsFiniteMeasure μ := hκ.isFiniteMeasure_optionalClockMeasure (hκ.integrable_of_le hκT)
  have hreal : μ.real univ = c := by rw [measureReal_def, hm, ENNReal.toReal_ofReal hc.le]
  have hconst (a : ℝ) : erealIntegral μ (fun _ ↦ (a : EReal)) = ((c * a : ℝ) : EReal) := by
    rw [erealIntegral_coe (integrable_const a), integral_const, hreal, smul_eq_mul]
  have hU : IsRandomInadaUtility U :=
    ⟨fun _ ↦ isInadaUtility_log, fun _ _ ↦ measurable_const⟩
  have hgOpt : IsOptionalProcess 𝓕 (curry (fun _ ↦ c⁻¹)) := measurable_const
  have hg₀ : ∀ _ : ℝ≥0 × Ω, 0 ≤ c⁻¹ := fun _ ↦ (inv_pos.mpr hc).le
  have hg : (fun _ ↦ c⁻¹) ∈ C :=
    (financesRate_inv_mass hκ hmass hc hS).mem_polar_clockDeflatorRates hκ hgOpt hg₀
  have hfinance (a : ℝ) (ha : 0 < a) : hκ.FinancesRate P S T a (fun _ ↦ a / c) := by
    simpa only [div_eq_mul_inv] using
      (hκ.financesRate_mul_iff_mem_polar_clockDeflatorRates hgOpt hg₀ hOne hT hS h₀ ha).2 hg
  have honeG : (fun _ : ℝ≥0 × Ω ↦ (1 : ℝ)) ∈ G := ⟨_, hOne, rfl⟩
  have honeD : (fun _ : ℝ≥0 × Ω ↦ (1 : ℝ)) ∈ polarL0 μ C := by
    refine ⟨⟨aemeasurable_const, .of_forall fun _ ↦ zero_le_one⟩, fun g hg' ↦ ?_⟩
    simpa only [mul_one, one_mul] using hg'.2 _ honeG
  have hlog (a : ℝ) (ha : 0 < a) :
      erealIntegral μ (fun _ ↦ extendedUtility Real.log (a / c)) =
        ((c * Real.log (a / c) : ℝ) : EReal) := by
    simp only [extendedUtility_of_pos _ (div_pos ha hc), hconst]
  have hlower (a : ℝ) (ha : 0 < a) : ((c * Real.log (a / c) : ℝ) : EReal) ≤ u a := by
    rw [← hlog a ha]
    exact le_iSup₂_of_le (fun _ ↦ c⁻¹) hg (by rw [div_eq_mul_inv])
  have hconj (b : ℝ) (hb' : 0 < b) :
      erealIntegral μ (fun _ ↦ utilityConjugate Real.log b) =
        ((c * (Real.log b⁻¹ - 1) : ℝ) : EReal) := by
    rw [isInadaUtility_log.utilityConjugate_eq hb', inverseMarginal_log hb',
      inv_mul_cancel₀ hb'.ne', hconst]
  have hu (a : ℝ) (ha : 0 < a) : ⊥ < u a := (EReal.bot_lt_coe _).trans_le (hlower a ha)
  have hv (b : ℝ) (hb' : 0 < b) : randomDualUtilityValue μ U (polarL0 μ C) b < ⊤ := by
    refine (iInf₂_le _ honeD).trans_lt ?_
    simp only [U, mul_one, hconj b hb', EReal.coe_lt_top]
  have hdual := hκ.randomUtilityDuality_of_localDeflators hOne hT hκT hμ hS h₀ hU hu hv
  have hvalue (a : ℝ) (ha : 0 < a) : u a = ((c * Real.log (a / c) : ℝ) : EReal) := by
    refine le_antisymm ?_ (hlower a ha)
    obtain ⟨_, _, _, _, _, _, _, _, _, r, hrOpt, hr₀, hrF, _, _, hrValue, _⟩ :=
      (hdual.1 a ha).2
    have hprice := div_pos hc ha
    calc
      u a = erealIntegral μ (fun z ↦ extendedUtility Real.log (r z)) := hrValue.symm
      _ ≤ erealIntegral μ (fun _ ↦ utilityConjugate Real.log (c / a)) +
          ((a * (c / a) : ℝ) : EReal) := by
        simpa only [U, mul_one] using
          hrF.erealUtility_le_conjugate_add hκ hrOpt hr₀ hOne ha.le hprice.le hU
      _ = _ := by
        rw [hconj _ hprice, inv_div, mul_comm a, div_mul_cancel₀ _ ha.ne', ← EReal.coe_add]
        congr 1
        ring
  refine ⟨hvalue x hx, hfinance x hx, (hlog x hx).trans (hvalue x hx).symm, ?_, ?_,
    (hdual.1 x hx).2⟩
  · rw [integral_const, hreal, smul_eq_mul, mul_comm c, div_mul_cancel₀ _ hc.ne']
  · have hd := ((Real.hasDerivAt_log hx.ne').sub_const (Real.log c)).const_mul c
    rw [div_eq_mul_inv]
    refine (hd.congr_of_eventuallyEq ?_).deriv
    filter_upwards [Ioi_mem_nhds hx] with a ha
    have ha' : 0 < a := ha
    change (u a).toReal = _
    rw [hvalue a ha', EReal.toReal_coe, Real.log_div ha'.ne' hc.ne']

/-- A quarter of a unit of clock mass arrives at the first stopping time and a half at the
second. At the constant optimal rate the withdrawals together cost exactly the initial capital. -/
theorem logUtility_twoClockPayments {τ₁ τ₂ : Ω → WithTop ℝ≥0}
    (hOne : IsClockDeflator 𝓕 P S T (fun _ _ ↦ 1)) (hT : 0 < T)
    (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (h₀ : ∀ f : Ω → ℝ, StronglyMeasurable[𝓕 0] f → ∃ a : ℝ, f =ᵐ[P] fun _ ↦ a)
    (hτ₁ : IsStoppingTime 𝓕 τ₁) (hτ₂ : IsStoppingTime 𝓕 τ₂)
    (hτ₁₀ : ∀ ω, 0 < τ₁ ω) (hτ₁₂ : ∀ ω, τ₁ ω < τ₂ ω) (hτ₂T : ∀ ω, τ₂ ω ≤ T)
    (hx : 0 < x) :
    let hκ₁ := isCadlagIncreasing_clockAtom (ξ := fun _ ↦ 1 / 4) hτ₁ hτ₁₀
      stronglyMeasurable_const (fun _ ↦ by norm_num)
    let hκ₂ := isCadlagIncreasing_clockAtom (ξ := fun _ ↦ 1 / 2) hτ₂
      (fun ω ↦ (hτ₁₀ ω).trans (hτ₁₂ ω)) stronglyMeasurable_const (fun _ ↦ by norm_num)
    let hκ := hκ₁.add hκ₂
    letI : MeasurableSpace (ℝ≥0 × Ω) := optionalSigmaAlgebra 𝓕
    let μ := hκ.optionalClockMeasure T P
    let C := polarL0 μ (clockDeflatorRates 𝓕 P S T)
    randomPrimalUtilityValue μ (fun _ ↦ Real.log) C x =
        (((3 / 4) * Real.log (x / (3 / 4)) : ℝ) : EReal) ∧
      hκ.FinancesRate P S T x (fun _ ↦ x / (3 / 4)) ∧
      (∫ _ : ℝ≥0 × Ω, x / (3 / 4) ∂μ) = x := by
  intro hκ₁ hκ₂ hκ μ C
  have hmass : (clockAtom τ₁ (fun _ ↦ 1 / 4) + clockAtom τ₂ (fun _ ↦ 1 / 2)) T
      =ᵐ[P] fun _ ↦ (3 / 4 : ℝ) := by
    refine .of_forall fun ω ↦ ?_
    simp only [Pi.add_apply, clockAtom, ite_eq_left ((hτ₁₂ ω).le.trans (hτ₂T ω)),
      ite_eq_left (hτ₂T ω)]
    norm_num
  obtain ⟨hv, hf, _, hs, _, _⟩ := logUtility_of_deterministicClockMass hκ hOne hT hS h₀
    hmass (by norm_num) (by norm_num) hx
  exact ⟨hv, hf, hs⟩

end MathFinLib.Examples.NonUnitClockLogUtility
