/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Choice.Utility.StochasticClockPolar

/-!
# Utility maximisation on a stochastic clock of unit mass

When the clock has unit total mass by the horizon, its optional measure is a probability, so the
existing abstract utility theorem applies. The utility is deterministic and common to all times;
the clock may still be random. The abstract primal optimiser has an optional version financed by
one strategy in the original market.

## Main results

* `IsCadlagIncreasing.exists_optimalRate`: conjugacy and attained primal and dual optima for a
  unit-mass stochastic clock under separating laws, with deterministic Inada utility and finite
  dual values. The dual optimiser is in the pricing-density bipolar.

## References

* [O. Mostovyi, *Necessary and sufficient conditions in the problem of optimal investment with
  intermediate consumption*][Mostovyi2015IntermediateConsumption], Theorem 3.2.

## Tags

consumption utility, stochastic clock, optimal consumption, utility duality, MSC 91G10, MSC 91B16
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped NNReal ENNReal

namespace MathFinLib.IsCadlagIncreasing

variable {Ω ι : Type*} [Fintype ι] {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] [𝓕.IsComplete P]
  {S : ι → ℝ≥0 → Ω → ℝ} {κ : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {x : ℝ} {U : ℝ → ℝ}
  (hκ : IsCadlagIncreasing 𝓕 κ)

/-- Scaling an optional rate by positive capital scales its financing budget by the same amount,
under the separating-law financing criterion. -/
theorem financesRate_mul_iff {g : ℝ≥0 × Ω → ℝ}
    (hg : IsOptionalProcess 𝓕 (curry g)) (hx : 0 < x)
    (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (hne : (Payoff.separatingLaws P (admissibleGains 𝓕 P S T)).Nonempty) :
    hκ.FinancesRate P S T x (fun z ↦ x * g z) ↔ hκ.FinancesRate P S T 1 g := by
  let : MeasurableSpace (ℝ≥0 × Ω) := optionalSigmaAlgebra 𝓕
  have hgm : Measurable g := hg
  have hxm : IsOptionalProcess 𝓕 (curry fun z ↦ x * g z) := hgm.const_mul x
  rw [hκ.financesRate_iff_separatingLaws hxm hx.le hS hne,
    hκ.financesRate_iff_separatingLaws hg zero_le_one hS hne, ENNReal.ofReal_one]
  refine forall₂_congr fun Q hQ ↦ ?_
  simp only [ENNReal.ofReal_mul hx.le]
  rw [lintegral_const_mul _ hgm.ennreal_ofReal]
  let I := ∫⁻ z, ENNReal.ofReal (g z) ∂hκ.optionalClockMeasure T Q
  have hcancel : ENNReal.ofReal x * I ≤ ENNReal.ofReal x * 1 ↔ I ≤ 1 :=
    ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hx).ne' ENNReal.ofReal_ne_top
  simpa only [I, mul_one] using hcancel

/-- A unit-mass stochastic clock admits an optimal financed optional rate under the deterministic
Inada theorem's finite-dual-value condition. The capital multipliers and optimal allocation
satisfy the pointwise marginal-utility relation and exhaust the bipolar budget. -/
theorem exists_optimalRate (hmass : κ T =ᵐ[P] fun _ ↦ 1)
    (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (hne : (Payoff.separatingLaws P (admissibleGains 𝓕 P S T)).Nonempty)
    (hU : IsInadaUtility U) (hx : 0 < x)
    (hv : letI : MeasurableSpace (ℝ≥0 × Ω) := optionalSigmaAlgebra 𝓕
      let μ := hκ.optionalClockMeasure T P
      let C := polarL0 μ (lawDensities μ (hκ.clockPricingMeasures P S T))
      ∀ y, 0 < y → dualUtilityValue μ U (polarL0 μ C) y < ⊤) :
    letI : MeasurableSpace (ℝ≥0 × Ω) := optionalSigmaAlgebra 𝓕
    let μ := hκ.optionalClockMeasure T P
    let C := polarL0 μ (lawDensities μ (hκ.clockPricingMeasures P S T))
    let D := polarL0 μ C
    (primalUtilityValue μ U C x =
      ⨅ y ∈ Ioi (0 : ℝ), dualUtilityValue μ U D y + ((x * y : ℝ) : EReal)) ∧
    ∃ y > 0, ∃ Z ∈ D, (∀ᵐ z ∂μ, 0 < Z z) ∧
      erealIntegral μ (fun z ↦ utilityConjugate U (y * Z z)) = dualUtilityValue μ U D y ∧
      ∃ c : ℝ≥0 × Ω → ℝ, IsOptionalProcess 𝓕 (curry c) ∧ (∀ z, 0 ≤ c z) ∧
        hκ.FinancesRate P S T x c ∧ (∀ᵐ z ∂μ, c z = inverseMarginal U (y * Z z)) ∧
        (∫ z, c z * (y * Z z) ∂μ) = x * y ∧
        erealIntegral μ (fun z ↦ extendedUtility U (c z)) = primalUtilityValue μ U C x ∧
        ∀ c' : ℝ≥0 × Ω → ℝ, IsOptionalProcess 𝓕 (curry c') → (∀ z, 0 ≤ c' z) →
          hκ.FinancesRate P S T x c' →
          erealIntegral μ (fun z ↦ extendedUtility U (c' z)) ≤
            erealIntegral μ (fun z ↦ extendedUtility U (c z)) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := optionalSigmaAlgebra 𝓕
  let μ := hκ.optionalClockMeasure T P
  let C := polarL0 μ (lawDensities μ (hκ.clockPricingMeasures P S T))
  let D := polarL0 μ C
  have : IsProbabilityMeasure μ := ⟨by
    rw [hκ.optionalClockMeasure_univ]
    calc
      ∫⁻ ω, ENNReal.ofReal (κ T ω) ∂P = ∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂P :=
        lintegral_congr_ae (hmass.mono fun ω he ↦
          (congrArg ENNReal.ofReal he).trans ENNReal.ofReal_one)
      _ = 1 := by rw [lintegral_one, measure_univ]⟩
  have hCD : IsUtilityDualPair μ C D := hκ.isUtilityDualPair_clockPricingMeasures hmass.le hne
  have hfin := (hCD.exists_primalUtilityValue_lt_top_iff hU).mpr ⟨1, one_pos, hv 1 one_pos⟩
  let y := deriv (fun z ↦ (primalUtilityValue μ U C z).toReal) x
  have hy := hCD.deriv_primalUtilityValue_pos hU hfin hx
  obtain ⟨Z, hZ, hZpos, hZv, g, hg, hgY, hgu, -, hgm, -⟩ :=
    hCD.exists_optimisers hU hv hx (show y = _ from rfl)
  have hgm' : AEMeasurable g μ := (hCD.left_subset hg).1
  let g₀ : ℝ≥0 × Ω → ℝ := fun z ↦ max (hgm'.mk g z) 0
  have hg₀ : Measurable g₀ := hgm'.measurable_mk.max measurable_const
  have hgopt : IsOptionalProcess 𝓕 (curry g₀) := hg₀
  have h₀ (z) : 0 ≤ g₀ z := le_max_right _ _
  have he : g₀ =ᵐ[μ] g := by
    filter_upwards [hgm'.ae_eq_mk, (hCD.left_subset hg).2] with z hz hpos
    change 0 ≤ g z at hpos
    change max (hgm'.mk g z) 0 = g z
    rw [← hz]
    exact max_eq_left hpos
  let c : ℝ≥0 × Ω → ℝ := fun z ↦ x * g₀ z
  have hce : c =ᵐ[μ] fun z ↦ x * g z := he.fun_comp (x * ·)
  have hval : erealIntegral μ (fun z ↦ extendedUtility U (c z)) = primalUtilityValue μ U C x :=
    (erealIntegral_congr (hce.fun_comp (extendedUtility U))).trans hgu
  refine ⟨hCD.primalUtilityValue_eq_iInf hU hx, y, hy, Z, hZ, hZpos, hZv,
    c, hg₀.const_mul x, fun z ↦ mul_nonneg hx.le (h₀ z), ?_, hce.trans hgY, ?_, hval, ?_⟩
  · apply (hκ.financesRate_mul_iff hgopt hx hS hne).mpr
    exact (hκ.financesRate_one_iff_mem_polar hgopt h₀ hmass.le hS hne).mpr
      (hCD.isConvexSolidClosed_left.congr_ae hg he)
  · rw [← hgm]
    exact integral_congr_ae (hce.mono fun z hz ↦ congrArg (fun a : ℝ ↦ a * (y * Z z)) hz)
  · intro c' hc' h'₀ hF'
    let g' : ℝ≥0 × Ω → ℝ := fun z ↦ c' z / x
    have hc'm : Measurable c' := hc'
    have hgm'' : IsOptionalProcess 𝓕 (curry g') :=
      show Measurable g' from hc'm.div_const x
    have hm (z) : x * g' z = c' z := mul_div_cancel₀ _ hx.ne'
    have hF'' : hκ.FinancesRate P S T x (fun z ↦ x * g' z) := by
      simpa only [hm] using hF'
    have h' := (hκ.financesRate_mul_iff hgm'' hx hS hne).mp hF''
    have hg' := (hκ.financesRate_one_iff_mem_polar hgm'' (fun z ↦ div_nonneg (h'₀ z) hx.le)
      hmass.le hS hne).mp h'
    rw [hval]
    simpa only [hm] using (le_primalUtilityValue (U := U) hg' x)

end MathFinLib.IsCadlagIncreasing
