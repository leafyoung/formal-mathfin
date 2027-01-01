/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.FTAP.Continuous.ClockStieltjesBudget

/-!
# Change of measure for a withdrawal clock

The density at a stopped time transports the terminal product in the withdrawal product formula.
Localizing the stochastic integral in that formula and then removing the stops transports the
entire Stieltjes integral. The density is evaluated at the current time, including at atoms of
the withdrawal measure. No square-integrability of the density process is needed.

## Main results

* `IsDensityProcess.lintegral_pathMeasure_eq`: change of measure for an increasing càdlàg process
  whose terminal value is integrable under the new measure.
* `IsDensityProcess.lintegral_rate_pathMeasure_eq`: the same transport for bounded nonnegative
  optional rates integrated against the clock.

## References

* [P. Protter, *Stochastic Integration and Differential Equations*][Protter2005], chapter III.
* [O. Mostovyi, *Necessary and sufficient conditions in the problem of optimal investment with
  intermediate consumption*][Mostovyi2015IntermediateConsumption], Proposition 4.4.

## Tags

change of measure, stochastic clock, Stieltjes integral, consumption, MSC 60G44, MSC 91G10
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m} {P Q : Measure Ω}
  {A Z c : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}

namespace IsDensityProcess

variable [IsFiniteMeasure P] [IsFiniteMeasure Q] [𝓕.IsComplete P]
  (hZ : IsDensityProcess 𝓕 P Q Z)
include hZ

/-- Expected withdrawals deflated at the current density equal expected cumulative withdrawals
under the new measure. A bounded terminal withdrawal is sufficient, but integrability under the
new measure suffices. The measures need not be equivalent. -/
theorem lintegral_pathMeasure_eq (hA : IsCadlagIncreasing 𝓕 A) (hAT : Integrable (A T) Q) :
    (∫⁻ ω, ∫⁻ s, ENNReal.ofReal (Z s ω) ∂hA.pathMeasure T ω ∂P) =
      ∫⁻ ω, ENNReal.ofReal (A T ω) ∂Q := by
  let B := hA.pathIntegral (uncurry Z)
  let L := fun t ω ↦ ∫⁻ s, ENNReal.ofReal (Z s ω) ∂hA.pathMeasure t ω
  have hZc ω := (hZ.cadlag ω).isRightContinuous
  have hZp := hZ.adapted.isStronglyProgressive_of_rightContinuous hZc
  have hBL : ∀ᵐ ω ∂P, ∀ t, ENNReal.ofReal (B t ω) = L t ω := by
    filter_upwards [hZ.ae_nonneg] with ω hω t
    obtain ⟨C, hC⟩ := isPathBounded_of_isCadlag (hZ.cadlag ω) t
    have hi : Integrable (Z · ω) (hA.pathMeasure t ω) :=
      .of_bound (hZp.measurable_path (H := uncurry Z) ω).aestronglyMeasurable C
        ((hA.ae_mem_Ioc_pathMeasure t ω).mono fun s hs ↦ hC s hs)
    exact ofReal_integral_eq_lintegral_ofReal hi (.of_forall hω)
  have hB₀ : ∀ᵐ ω ∂P, ∀ t, 0 ≤ B t ω :=
    hZ.ae_nonneg.mono fun ω hω t ↦ integral_nonneg hω
  let H := leftProcess A
  obtain ⟨J, hJ⟩ := (isIntegrator_of_isLocalMartingale hZ.isLocalMartingale hZ.adapted hZ.cadlag
    ).exists_isIntegralOperator
  have hHm := stronglyMeasurable_leftProcess hA.adapted hA.cadlag
  have hHb := isLocallyBounded_leftProcess (P := P) hA.adapted hA.cadlag
  let N := J H
  have hN : IsLocalMartingale N 𝓕 P := hJ.isLocalMartingale hZ.isLocalMartingale hHm hHb
  have hN₀ : N 0 =ᵐ[P] 0 := hJ.zero_ae_eq hHm hHb
  have hprod : ∀ᵐ ω ∂P, ∀ t, A t ω * Z t ω - B t ω = N t ω :=
    hA.ae_mul_sub_pathIntegral hZ.adapted hZ.cadlag hJ
  obtain ⟨τ, hτ, hM⟩ := hN
  let U n := stoppedProcess A (τ n) T
  let V n := stoppedProcess Z (τ n) T
  let F n := stoppedProcess B (τ n) T
  have hUb (n : ℕ) (ω : Ω) : 0 ≤ U n ω ∧ U n ω ≤ A T ω :=
    ⟨hA.nonneg _ ω, hA.mono ω (WithTop.untopA_le (min_le_left _ _))⟩
  have hUm (n : ℕ) :
      StronglyMeasurable[((hτ.isStoppingTime n).min_const T).measurableSpace] (U n) := by
    have e : stoppedValue A (fun ω ↦ min (τ n ω) (T : WithTop ℝ≥0)) = U n := by
      funext ω
      simp only [stoppedValue, stoppedProcess, U, min_comm]
    rw [← e]
    exact stronglyMeasurable_stoppedValue
      (hA.adapted.isStronglyProgressive_of_rightContinuous hA.rightContinuous) hA.rightContinuous
      ((hτ.isStoppingTime n).min_const T)
  have hUi (n : ℕ) : Integrable (U n) Q := hAT.mono_nonneg
    ((hUm n).mono ((hτ.isStoppingTime n).min_const T).measurableSpace_le).aestronglyMeasurable
    (.of_forall fun ω ↦ (hUb n ω).1) (.of_forall fun ω ↦ (hUb n ω).2)
  have hV₀ (n : ℕ) : ∀ᵐ ω ∂P, 0 ≤ V n ω := hZ.ae_nonneg.mono fun ω hω ↦ hω _
  have hVm (n : ℕ) : Measurable (V n) :=
    ((stronglyAdapted_stoppedProcess hZ.adapted hZc (hτ.isStoppingTime n) T).mono
      (𝓕.le T)).measurable
  have hstop (n : ℕ) : Integrable (F n) P ∧
      (∫⁻ ω, ENNReal.ofReal (F n ω) ∂P) = ENNReal.ofReal (∫ ω, U n ω ∂Q) := by
    let W := stoppedProcess (fun t ↦ {ω | ⊥ < τ n ω}.indicator (N t)) (τ n) T
    have hMn := (hM n).1
    have he : F n =ᵐ[P] fun ω ↦ U n ω * V n ω - W ω := by
      filter_upwards [hprod, hN₀] with ω hω h₀
      simp only [F, U, V, W, stoppedProcess]
      by_cases h : ⊥ < τ n ω
      · rw [indicator_of_mem (show ω ∈ {ω | ⊥ < τ n ω} from h)]
        linarith [hω (min (T : WithTop ℝ≥0) (τ n ω)).untopA]
      · have e : τ n ω = ((0 : ℝ≥0) : WithTop ℝ≥0) := not_bot_lt_iff.1 h
        rw [indicator_of_notMem (show ω ∉ {ω | ⊥ < τ n ω} from h), e,
          min_eq_right (WithTop.coe_le_coe.2 zero_le), WithTop.untopA_coe]
        have hb : A 0 ω * Z 0 ω - B 0 ω = 0 := by simpa only [h₀, Pi.zero_apply] using hω 0
        simpa only [Pi.zero_apply, sub_zero] using (sub_eq_zero.1 hb).symm
    have hW : ∫ ω, W ω ∂P = 0 := by
      change (∫ ω, stoppedProcess (fun t ↦ {ω | ⊥ < τ n ω}.indicator (N t)) (τ n) T ω ∂P) = _
      rw [← integral_condExp (𝓕.le 0), integral_congr_ae (hMn.2 0 T zero_le)]
      refine integral_eq_zero_of_ae (hN₀.mono fun ω h₀ ↦ ?_)
      simp only [stoppedProcess, MathFinLib.untopA_min_zero]
      by_cases h : ⊥ < τ n ω
      · rw [indicator_of_mem (show ω ∈ {ω | ⊥ < τ n ω} from h)]
        exact h₀
      · exact indicator_of_notMem (show ω ∉ {ω | ⊥ < τ n ω} from h) _
    have hσ := ((hτ.isStoppingTime n).min_const T).measurableSpace_le
    have htrim := hZ.trim_min_eq (hτ.isStoppingTime n) T
    have hUVi : Integrable (fun ω ↦ U n ω * V n ω) P :=
      (integrable_iff_of_trim_eq_withDensity hσ (hVm n) (hV₀ n) htrim (hUm n)).1 (hUi n)
    have hmean := setIntegral_eq_of_trim_eq_withDensity hσ (hVm n) (hV₀ n) htrim (hUm n)
      (@MeasurableSet.univ _ ((hτ.isStoppingTime n).min_const T).measurableSpace)
    simp only [setIntegral_univ] at hmean
    have hFi := (hUVi.sub (hMn.integrable T)).congr he.symm
    refine ⟨hFi, ?_⟩
    rw [← ofReal_integral_eq_lintegral_ofReal hFi
      (hB₀.mono fun ω hω ↦ hω _), integral_congr_ae he,
      integral_sub hUVi (hMn.integrable T), hW, sub_zero, ← hmean]
  have hev : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, (T : WithTop ℝ≥0) ≤ τ n ω := by
    filter_upwards [hτ.tendsto_top] with ω hω
    exact (hω.eventually (Ioi_mem_nhds (WithTop.coe_lt_top T))).mono fun n hn ↦ hn.le
  have hUT : ∀ᵐ ω ∂Q, Tendsto (fun n ↦ U n ω) atTop (𝓝 (A T ω)) := by
    filter_upwards [hZ.absolutelyContinuous.ae_le hev] with ω hω
    exact tendsto_const_nhds.congr' (hω.mono fun _ hn ↦ (stoppedProcess_eq_of_le hn).symm)
  have hmeanLim := tendsto_integral_of_dominated_convergence (A T) (fun n ↦ (hUi n).1) hAT
    (fun n ↦ .of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hUb n ω).1]
      exact (hUb n ω).2)
    hUT
  have ht : Tendsto (fun n ↦ ∫⁻ ω, ENNReal.ofReal (F n ω) ∂P) atTop
      (𝓝 (∫⁻ ω, ENNReal.ofReal (A T ω) ∂Q)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hAT (.of_forall fun ω ↦ hA.nonneg T ω)]
    exact ((ENNReal.continuous_ofReal.tendsto _).comp hmeanLim).congr fun n ↦ (hstop n).2.symm
  refine le_antisymm ?_ (le_of_tendsto' ht fun n ↦ lintegral_mono_ae ?_)
  · calc
      _ = ∫⁻ ω, liminf (fun n ↦ ENNReal.ofReal (F n ω)) atTop ∂P := by
        refine lintegral_congr_ae ?_
        filter_upwards [hev, hBL] with ω hω hBω
        have he : Tendsto (fun n ↦ ENNReal.ofReal (F n ω)) atTop (𝓝 (L T ω)) := by
          refine tendsto_const_nhds.congr' (hω.mono fun n hn ↦ ?_)
          change L T ω = ENNReal.ofReal (F n ω)
          rw [show F n ω = B T ω from stoppedProcess_eq_of_le hn, hBω]
        exact he.liminf_eq.symm
      _ ≤ liminf (fun n ↦ ∫⁻ ω, ENNReal.ofReal (F n ω) ∂P) atTop :=
        lintegral_liminf_le' fun n ↦ (hstop n).1.aemeasurable.ennreal_ofReal
      _ = _ := ht.liminf_eq
  · filter_upwards [hBL] with ω hω
    rw [show ENNReal.ofReal (F n ω) = L (min (T : WithTop ℝ≥0) (τ n ω)).untopA ω from hω _]
    exact lintegral_mono' (hA.pathMeasure_mono (WithTop.untopA_le (min_le_left _ _)) ω) le_rfl

/-- Integrating a bounded nonnegative optional rate against a clock commutes with changing to
the new measure, when the rate under the original measure is valued at the current density. -/
theorem lintegral_rate_pathMeasure_eq (hA : IsCadlagIncreasing 𝓕 A) (hAT : Integrable (A T) Q)
    (hc : IsOptionalProcess 𝓕 c) {K : ℝ≥0} (hc₀ : ∀ s ω, 0 ≤ c s ω)
    (hcK : ∀ s ω, c s ω ≤ K) :
    (∫⁻ ω, ∫⁻ s, ENNReal.ofReal (c s ω * Z s ω) ∂hA.pathMeasure T ω ∂P) =
      ∫⁻ ω, ∫⁻ s, ENNReal.ofReal (c s ω) ∂hA.pathMeasure T ω ∂Q := by
  let L t ω := ∫⁻ s, ENNReal.ofReal (c s ω) ∂hA.pathMeasure t ω
  have hLb (t : ℝ≥0) (ω : Ω) : L t ω ≤ ENNReal.ofReal ((K : ℝ) * A t ω) := calc
    _ ≤ ∫⁻ _, ENNReal.ofReal (K : ℝ) ∂hA.pathMeasure t ω :=
      lintegral_mono fun s ↦ ENNReal.ofReal_le_ofReal (hcK s ω)
    _ = _ := by rw [lintegral_const, hA.pathMeasure_univ, ← ENNReal.ofReal_mul K.coe_nonneg]
  have hψ := isStronglyProgressive_iff.1 hc.isStronglyProgressive
  obtain ⟨D, hD, hden⟩ := hA.exists_density (P := P) hψ
    (.of_forall fun ω t ↦ ((hLb t ω).trans_lt ENNReal.ofReal_lt_top).ne)
  have hmass : ∀ᵐ ω ∂Q, ENNReal.ofReal (D T ω) = L T ω := hZ.absolutelyContinuous.ae_le
    (hden.mono fun ω hω ↦ by
      rw [← hD.pathMeasure_univ, hω T, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
      rfl)
  have hDT : Integrable (D T) Q := (hAT.const_mul (K : ℝ)).mono_nonneg
    (hD.measurable T).aestronglyMeasurable (.of_forall fun ω ↦ hD.nonneg T ω)
    (hmass.mono fun ω hw ↦ (ENNReal.ofReal_le_ofReal_iff (mul_nonneg K.coe_nonneg
      (hA.nonneg T ω))).1 (hw.trans_le (hLb T ω)))
  have hZp := hZ.adapted.isStronglyProgressive_of_rightContinuous
    fun ω ↦ (hZ.cadlag ω).isRightContinuous
  calc
    _ = ∫⁻ ω, ∫⁻ s, ENNReal.ofReal (Z s ω) ∂hD.pathMeasure T ω ∂P := by
      refine lintegral_congr_ae (hden.mono fun ω hω ↦ ?_)
      change (∫⁻ s, ENNReal.ofReal (c s ω * Z s ω) ∂hA.pathMeasure T ω) =
        ∫⁻ s, ENNReal.ofReal (Z s ω) ∂hD.pathMeasure T ω
      rw [hω T]
      refine (lintegral_congr fun s ↦ ENNReal.ofReal_mul (hc₀ s ω)).trans ?_
      exact (lintegral_withDensity_eq_lintegral_mul (hA.pathMeasure T ω)
        (hc.isStronglyProgressive.measurable_path (H := uncurry c) ω).ennreal_ofReal
        (hZp.measurable_path (H := uncurry Z) ω).ennreal_ofReal).symm
    _ = ∫⁻ ω, ENNReal.ofReal (D T ω) ∂Q := hZ.lintegral_pathMeasure_eq hD hDT
    _ = _ := lintegral_congr_ae hmass

end IsDensityProcess

end MathFinLib
