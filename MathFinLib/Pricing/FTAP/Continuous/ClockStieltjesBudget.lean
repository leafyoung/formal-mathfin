/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.FTAP.Continuous.ClockDeflator
public import MathFinLib.Probability.Martingales.Semimartingale.ProgressiveDensity

/-!
# Deflating cumulative withdrawals

In the product of a deflated wealth and an increasing withdrawal process the clock integral
uses the deflator's current value, not its left limit. The common jumps in integration by
parts account for that difference. Adding the already-paid deflated withdrawals to the
deflated net wealth gives a nonnegative local martingale, so its expected value is bounded
by the initial capital.

## Main results

* `IsClockDeflator.lintegral_le_of_financesConsumption`: the necessary deflator budget for an
  arbitrary adapted increasing withdrawal process, including simultaneous jumps of the
  deflator and the withdrawals. It does not require an equivalent martingale law.

## References

* [O. Mostovyi, *Necessary and sufficient conditions in the problem of optimal investment with
  intermediate consumption*][Mostovyi2015IntermediateConsumption], Proposition 4.4.

## Tags

consumption, stochastic clock, local martingale deflator, integration by parts, MSC 91G10, MSC 91G20
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped NNReal ENNReal

namespace MathFinLib

variable {Ω ι : Type*} [Fintype ι] {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}
  {P : Measure Ω} {S : ι → ℝ≥0 → Ω → ℝ} {A Z : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {x : ℝ}

private theorem integrable_clock_cadlag (hA : IsCadlagIncreasing 𝓕 A)
    (hZa : StronglyAdapted 𝓕 Z) (hZc : ∀ ω, IsCadlag (Z · ω)) (t : ℝ≥0) (ω : Ω) :
    Integrable (fun s ↦ Z s ω) (hA.pathMeasure t ω) := by
  obtain ⟨C, hC⟩ := isPathBounded_of_isCadlag (hZc ω) t
  have hp := hZa.isStronglyProgressive_of_rightContinuous fun ω ↦ (hZc ω).isRightContinuous
  exact Integrable.of_bound (hp.measurable_path (H := uncurry Z) ω).aestronglyMeasurable C
    ((hA.ae_mem_Ioc_pathMeasure t ω).mono fun s hs ↦ hC s hs)

/-- The product of a cumulative withdrawal and an integrator, less the withdrawals valued at
the current integrator, is the stochastic integral of the left limits of the withdrawals. -/
theorem IsCadlagIncreasing.ae_mul_sub_pathIntegral [IsFiniteMeasure P] [𝓕.IsComplete P]
    (hA : IsCadlagIncreasing 𝓕 A) (hZa : StronglyAdapted 𝓕 Z)
    (hZc : ∀ ω, IsCadlag (Z · ω)) {J : (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ}
    (hJ : IsIntegralOperator 𝓕 P Z J) :
    ∀ᵐ ω ∂P, ∀ t, A t ω * Z t ω - hA.pathIntegral (uncurry Z) t ω = J (leftProcess A) t ω := by
  let hV := hA.isCadlagFiniteVariation
  have hI := hV.isIntegralOperator (P := P)
  let K : ℝ≥0 × Ω → ℝ := uncurry Z + (-1 : ℝ) • leftProcess Z
  have hZm := hZa.isStronglyProgressive_of_rightContinuous fun ω ↦ (hZc ω).isRightContinuous
  have hLm := stronglyMeasurable_leftProcess hZa hZc
  filter_upwards [ae_hasSum_covariation hI hJ hA.adapted hA.cadlag
    (.of_forall hV.boundedVariation) hZa hZc] with ω hω t
  have hm := hZm.measurable_path (H := uncurry Z) ω
  have hml : Measurable fun s ↦ leftProcess Z (s, ω) :=
    ((hLm.mono 𝓕.predictable_le_prod).comp_measurable measurable_prodMk_right).measurable
  have hmk : Measurable fun s ↦ K (s, ω) := by
    simpa only [K, Pi.add_apply, Pi.smul_apply, smul_eq_mul, uncurry_apply_pair] using
      hm.fun_add (hml.const_mul (-1 : ℝ))
  have hb := isPathBounded_of_isCadlag (hZc ω)
  have hl := isPathBounded_leftProcess (hZc ω)
  have hc : {s ∈ Ioc 0 t | K (s, ω) ≠ 0}.Countable := by
    refine (countable_leftJumpSet_of_isCadlag (hZc ω)).mono fun s hs ↦ ?_
    change leftProcess Z (s, ω) ≠ Z s ω
    intro he
    exact hs.2 (by simp [K, he])
  have hcov : covariation hV.stieltjesOperator J A Z t ω = hV.integral K t ω :=
    (hω t).unique ((hV.hasSum_integral_of_countable hmk (hb.add (hl.const_smul (-1))) hc
      ).congr_fun fun s ↦ by simp only [K, leftProcess, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, uncurry_apply_pair]; ring)
  have hsplit := hV.integral_add_smul_of_measurable (-1) hm hml hb hl t
  change hV.integral K t ω = hV.integral (uncurry Z) t ω + -1 * hV.integral (leftProcess Z) t ω
    at hsplit
  rw [covariation, hA.zero, zero_mul, sub_zero, hV.stieltjesOperator_of_isPathBounded hl,
    hsplit] at hcov
  simp only [hA.integral_eq_pathIntegral] at hcov
  linarith

variable [IsProbabilityMeasure P] [𝓕.IsComplete P]

/-- Financing cumulative withdrawals implies the expected current-deflator Stieltjes budget.
This direction does not assume that a deflator is a true martingale or comes from a pricing law. -/
theorem IsClockDeflator.lintegral_le_of_financesConsumption (hZ : IsClockDeflator 𝓕 P S T Z)
    (hA : IsCadlagIncreasing 𝓕 A) (hF : FinancesConsumption 𝓕 P S T x A) :
    ∫⁻ ω, ∫⁻ s, ENNReal.ofReal (Z s ω) ∂hA.pathMeasure T ω ∂P ≤ ENNReal.ofReal x := by
  obtain ⟨H, Y, hY, hF⟩ := hF
  have hYa : IsAdmissibleIntegral 𝓕 P S T x Y :=
    ⟨⟨H, hY⟩, hF.mono fun ω h t ht ↦ by linarith [h t ht, hA.nonneg t ω]⟩
  let B : ℝ≥0 → Ω → ℝ := fun t ↦ A (min t T)
  let L : ℝ≥0 → Ω → ℝ := fun t ↦ Z (min t T)
  let U : ℝ≥0 → Ω → ℝ := fun t ω ↦ (x + Y (min t T) ω) * L t ω
  have hm : Monotone (min · T) := fun _ _ h ↦ min_le_min_right T h
  have hmc : Continuous (min · T) := continuous_id.min continuous_const
  have hB : IsCadlagIncreasing 𝓕 B := hA.min_const T fun t ↦
    (hA.adapted _).mono (𝓕.mono (min_le_left t T))
  have hLa : StronglyAdapted 𝓕 L := fun t ↦ (hZ.adapted _).mono (𝓕.mono (min_le_left t T))
  have hLc (ω : Ω) : IsCadlag (L · ω) := (hZ.cadlag ω).comp_of_monotone_of_continuous hm hmc
  have hLl : IsLocalMartingale L 𝓕 P := by
    simpa only [L, stoppedProcess_coe_const] using
      isLocalMartingale_stoppedProcess hZ.localMartingale (hZ.adapted 0) (isStoppingTime_const 𝓕 T)
  obtain ⟨J, hJ⟩ := (isIntegrator_of_isLocalMartingale hLl hLa hLc).exists_isIntegralOperator
  have hBa := stronglyMeasurable_leftProcess hB.adapted hB.cadlag
  have hBb := isLocallyBounded_leftProcess (P := P) hB.adapted hB.cadlag
  let R : ℝ≥0 → Ω → ℝ := U - J (leftProcess B)
  have hR : IsLocalMartingale R 𝓕 P :=
    isLocalMartingale_sub (hZ.wealth x Y hYa) (hJ.isLocalMartingale hLl hBa hBb)
  have hRa : StronglyAdapted 𝓕 R := fun t ↦ ((stronglyMeasurable_const.add
    ((hY.adapted _).mono (𝓕.mono (min_le_left t T)))).mul (hLa t)).sub (hJ.adapted _ hBa hBb t)
  have hR₀ : R 0 =ᵐ[P] fun _ ↦ x := by
    filter_upwards [hY.zero_ae_eq, hZ.one, hJ.zero_ae_eq hBa hBb] with ω h₁ h₂ h₃
    simp [R, U, L, h₁, h₂, h₃]
  have hle : ∀ᵐ ω ∂P, ∀ t, hB.pathIntegral (uncurry L) t ω ≤ R t ω := by
    filter_upwards [hB.ae_mul_sub_pathIntegral hLa hLc hJ, hF, hZ.pos] with ω he hω hp t
    have hU : B t ω * L t ω ≤ U t ω :=
      mul_le_mul_of_nonneg_right (hω _ (min_le_right t T)) (hp _).le
    change hB.pathIntegral (uncurry L) t ω ≤ U t ω - J (leftProcess B) t ω
    linarith [he t]
  have hL₀ : ∀ᵐ ω ∂P, ∀ t, 0 ≤ L t ω := hZ.pos.mono fun ω h t ↦ (h _).le
  have hRpos : ∀ᵐ ω ∂P, ∀ t, 0 ≤ R t ω := by
    filter_upwards [hle, hL₀] with ω h hp t
    exact (integral_nonneg hp).trans (h t)
  have hV := supermartingale_of_isLocalMartingale_of_integrable_le hR hRa
    ((integrable_congr hR₀).2 (integrable_const x)) fun _ ↦
      ⟨fun _ ↦ 0, integrable_zero _ _ _, hRpos.mono fun _ h t _ ↦ h t⟩
  have hmean := hV.setIntegral_le (zero_le : (0 : ℝ≥0) ≤ T) MeasurableSet.univ
  rw [setIntegral_univ, setIntegral_univ, integral_congr_ae hR₀, integral_const,
    probReal_univ, one_smul] at hmean
  have hμ (ω : Ω) : hA.pathMeasure T ω = hB.pathMeasure T ω :=
    hA.pathMeasure_congr T hB fun t ht ↦ (congrArg (fun s ↦ A s ω) (min_eq_left ht)).symm
  calc
    ∫⁻ ω, ∫⁻ s, ENNReal.ofReal (Z s ω) ∂hA.pathMeasure T ω ∂P
        = ∫⁻ ω, ENNReal.ofReal (hB.pathIntegral (uncurry L) T ω) ∂P := by
          refine lintegral_congr_ae ?_
          filter_upwards [hL₀] with ω hω
          rw [hμ, IsCadlagIncreasing.pathIntegral]
          change (∫⁻ s, ENNReal.ofReal (Z s ω) ∂hB.pathMeasure T ω) =
            ENNReal.ofReal (∫ s, L s ω ∂hB.pathMeasure T ω)
          rw [ofReal_integral_eq_lintegral_ofReal (integrable_clock_cadlag hB hLa hLc T ω)
            (.of_forall hω)]
          refine lintegral_congr_ae ((hB.ae_mem_Ioc_pathMeasure T ω).mono fun s hs ↦ ?_)
          simp only [L, min_eq_left hs.2]
    _ ≤ ∫⁻ ω, ENNReal.ofReal (R T ω) ∂P :=
      lintegral_mono_ae (hle.mono fun ω h ↦ ENNReal.ofReal_le_ofReal (h T))
    _ = ENNReal.ofReal (∫ ω, R T ω ∂P) :=
      (ofReal_integral_eq_lintegral_ofReal (hV.integrable T) (hRpos.mono fun _ h ↦ h T)).symm
    _ ≤ ENNReal.ofReal x := ENNReal.ofReal_le_ofReal hmean

end MathFinLib
