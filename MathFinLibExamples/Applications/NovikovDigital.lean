/-
Copyright (c) 2026 Félix Alfonso Camacho Moya. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Félix Alfonso Camacho Moya
-/
module

public import MathFinLib

/-!
# Valuing a binary payoff at its observation date

A contract pays one unit of numéraire at T on an event observed at s, and zero otherwise.
Under the terminal Novikov tilt the expected payoff is the integral of the terminal density
over the event. The same value can be computed with the density at s, even if the drift
changes after s. In the worked example, a negative Brownian observation at time 1 turns on a
unit drift after time 1. The event observed at time 2 is a negative Brownian observation, and
the payoff is due at time 4. The density also satisfies the conditional identity from time 3
to time 2, both strictly before maturity. The tilt defines an equivalent probability law;
no traded asset or replication assumption is used.

The density is also the likelihood ratio of the tilted law, under which the Brownian motion drifts
at the rate `-θ`, against the original law, where it does not drift. For a continuous driver the
ratio can be watched at every moment up to time 4. Suppose one decides for the tilted law as soon as
the ratio reaches a level `c`, and for the original law as soon as it falls to `1 / c`. Each of the
two mistakes has probability at most `1 / c` under the law it is made against
(`triggered_likelihood_ratio_bounds`): for `c = 20`, at most one in twenty. The first bound is the
maximal inequality for the density, the second the same inequality for its reciprocal under the
tilted law. Both average over the paths on which the drift is never turned on.
-/

@[expose] public section

namespace MathFinLib.Examples.NovikovDigital

open MeasureTheory ProbabilityTheory
open MathFinLib.ItoIntegralL2 MathFinLib.FilteredIto
open scoped NNReal ENNReal

/-- The terminal tilt assigns the same mass to an observed event as the earlier density. -/
theorem value_at_observation {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsMeasurablePathPreBrownian B P)
    {s T : ℝ≥0} (hs : s ≤ T) {A : Set Ω} (hA : MeasurableSet[natFiltration hB.measurable s] A)
    {θ : ℝ≥0 → Ω → ℝ} (hθ : IsStronglyPredictable (natFiltration hB.measurable) θ)
    (hslice : ∀ᵐ ω ∂P, Integrable (fun u ↦ θ u ω ^ 2) (timeMeasureT T))
    (hNov : ∫⁻ ω, ENNReal.ofReal (Real.exp (2⁻¹ *
      ∫ u in Set.Ioc (0 : ℝ≥0) T, θ u ω ^ 2 ∂timeMeasure)) ∂P ≠ ⊤) :
    let φ := (memLp_trim_of_novikov T hθ hslice hNov).toLp (Function.uncurry θ)
    let I := itoProcessCLM hB.isFilteredPreBrownian_natural T
    (∫ ω in A, contDoleansExp (⇑(I T φ)) θ T ω ∂P) =
      ∫ ω in A, contDoleansExp (⇑(I s φ)) θ s ω ∂P := by
  let hF := hB.isFilteredPreBrownian_natural
  let hf := memLp_trim_of_novikov T hθ hslice hNov
  let φ := hf.toLp (Function.uncurry θ)
  have hi : Integrable (contDoleansExp (⇑(itoProcessCLM hF T T φ)) θ T) P := by
    rw [itoProcessCLM_terminal_eq hF T φ]
    have hm := integral_contDoleansExp_eq_one_of_novikov hF T hθ φ hf.coeFn_toLp hNov
    by_contra h
    rw [integral_undef h] at hm
    exact zero_ne_one hm
  exact (setIntegral_condExp ((natFiltration hB.measurable).le s) hi hA).symm.trans
    (integral_congr_ae (ae_restrict_of_ae
      (novikovDensity_condExp_ae_eq hF T hθ hslice hNov hs le_rfl)))

/-- Turn on a unit drift strictly after time 1 if the Brownian observation at 1 is negative. -/
noncomputable def triggeredDrift {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (u : ℝ≥0) (ω : Ω) : ℝ :=
  (Set.Ioi (1 : ℝ≥0) ×ˢ {ω | B 1 ω < 0}).indicator (fun _ ↦ 1) (u, ω)

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

theorem triggeredDrift_predictable (hB : IsMeasurablePathPreBrownian B P) :
    IsStronglyPredictable (natFiltration hB.measurable) (triggeredDrift B) := by
  have hA : MeasurableSet[natFiltration hB.measurable 1] {ω | B 1 ω < 0} :=
    (hB.isFilteredPreBrownian_natural.stronglyAdapted 1).measurable measurableSet_Iio
  change StronglyMeasurable[(natFiltration hB.measurable).predictable]
    ((Set.Ioi (1 : ℝ≥0) ×ˢ {ω | B 1 ω < 0}).indicator (fun _ ↦ (1 : ℝ)))
  exact stronglyMeasurable_const.indicator
    (measurableSet_predictable_Ioi_prod (𝓕 := natFiltration hB.measurable) hA)

private theorem triggeredDrift_sq_le_one (u : ℝ≥0) (ω : Ω) :
    triggeredDrift B u ω ^ 2 ≤ 1 := by
  classical
  by_cases h : (u, ω) ∈ Set.Ioi (1 : ℝ≥0) ×ˢ {ω | B 1 ω < 0} <;>
    simp [triggeredDrift, Set.indicator, h]

/-- Every path of the switched drift has finite energy on each finite horizon. -/
theorem triggeredDrift_integrable_sq (hB : IsMeasurablePathPreBrownian B P)
    (T : ℝ≥0) (ω : Ω) :
    Integrable (fun u ↦ triggeredDrift B u ω ^ 2) (timeMeasureT T) := by
  have hm := (FilteredIto.IsStronglyPredictable.measurable_path
    (triggeredDrift_predictable hB) ω).pow_const 2
  refine Integrable.mono' (integrable_const (1 : ℝ)) hm.aestronglyMeasurable
    (ae_of_all _ fun u ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact triggeredDrift_sq_le_one u ω

variable [IsProbabilityMeasure P]

/-- The energy is bounded by elapsed time, so the switched drift satisfies Novikov. -/
theorem triggeredDrift_novikov (hB : IsMeasurablePathPreBrownian B P)
    (T : ℝ≥0) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (2⁻¹ *
      ∫ u in Set.Ioc (0 : ℝ≥0) T, triggeredDrift B u ω ^ 2 ∂timeMeasure)) ∂P ≠ ⊤ := by
  have henergy (ω : Ω) :
      (∫ u in Set.Ioc (0 : ℝ≥0) T, triggeredDrift B u ω ^ 2 ∂timeMeasure) ≤ (T : ℝ) := by
    calc
      _ ≤ ∫ u, (1 : ℝ) ∂timeMeasureT T :=
        integral_mono_ae (triggeredDrift_integrable_sq hB T ω) (integrable_const _)
          (ae_of_all _ fun u ↦ triggeredDrift_sq_le_one u ω)
      _ = (T : ℝ) := AdaptedDrift.driftPath_one T ω
  apply ne_of_lt
  calc
    _ ≤ ∫⁻ _ω : Ω, ENNReal.ofReal (Real.exp (2⁻¹ * (T : ℝ))) ∂P :=
      lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (henergy ω) (by positivity)))
    _ < ⊤ := by
      rw [lintegral_const, measure_univ, mul_one]
      exact ENNReal.ofReal_lt_top

/-- The switched drift gives the density identity at interior dates 2 and 3. The equivalent
terminal tilt assigns to the digital event `B 2 < 0` the integral of the density at 2. -/
theorem triggered_digital (hB : IsMeasurablePathPreBrownian B P) :
    let θ := triggeredDrift B
    let φ := (memLp_trim_of_novikov 4 (triggeredDrift_predictable hB)
      (ae_of_all P (triggeredDrift_integrable_sq hB 4))
      (triggeredDrift_novikov hB 4)).toLp (Function.uncurry θ)
    let Z := fun u ↦ contDoleansExp (⇑(itoProcessCLM hB.isFilteredPreBrownian_natural 4 u φ)) θ u
    let Q := P.withDensity fun ω ↦ ENNReal.ofReal (Z 4 ω)
    let A : Set Ω := {ω | B 2 ω < 0}
    (P[Z 3 | natFiltration hB.measurable 2] =ᵐ[P] Z 2) ∧ IsEquivProbMeasure P Q ∧
      Q.real A = ∫ ω in A, Z 2 ω ∂P := by
  let hF := hB.isFilteredPreBrownian_natural
  let hθ := triggeredDrift_predictable hB
  let hslice := ae_of_all P (triggeredDrift_integrable_sq hB 4)
  let hNov := triggeredDrift_novikov hB 4
  let θ := triggeredDrift B
  let hf := memLp_trim_of_novikov 4 hθ hslice hNov
  let φ := hf.toLp (Function.uncurry θ)
  let Z := fun u ↦ contDoleansExp (⇑(itoProcessCLM hF 4 u φ)) θ u
  let Q := P.withDensity fun ω ↦ ENNReal.ofReal (Z 4 ω)
  let A : Set Ω := {ω | B 2 ω < 0}
  change (P[Z 3 | natFiltration hB.measurable 2] =ᵐ[P] Z 2) ∧ IsEquivProbMeasure P Q ∧
    Q.real A = ∫ ω in A, Z 2 ω ∂P
  have hterminal : Z 4 = contDoleansExp (⇑(itoIntegralCLM hF 4 φ)) θ 4 := by
    dsimp only [Z]
    rw [itoProcessCLM_terminal_eq]
  have hm : Measurable (Z 4) := by
    rw [hterminal]
    exact measurable_contDoleansExp hF 4 hθ φ
  have hp (ω : Ω) : 0 < Z 4 ω := contDoleansExp_pos _ _ _ _
  have hQ : IsProbabilityMeasure Q := by
    change IsProbabilityMeasure (P.withDensity fun ω ↦ ENNReal.ofReal (Z 4 ω))
    rw [hterminal]
    exact isProbabilityMeasure_withDensity_of_novikov hF 4 hθ φ hf.coeFn_toLp hNov
  have hA : MeasurableSet[natFiltration hB.measurable 2] A :=
    (hF.stronglyAdapted 2).measurable measurableSet_Iio
  refine ⟨novikovDensity_condExp_ae_eq hF 4 hθ hslice hNov
      (s := 2) (t := 3) (by norm_num) (by norm_num),
    isEquivProbMeasure_withDensity_of_isProbabilityMeasure P hm.aemeasurable
      (ae_of_all P hp) hQ, ?_⟩
  calc
    Q.real A = ∫ ω in A, Z 4 ω ∂P :=
      measureReal_withDensity_ofReal hm.aestronglyMeasurable (fun ω ↦ (hp ω).le)
        ((natFiltration hB.measurable).le 2 A hA)
    _ = ∫ ω in A, Z 2 ω ∂P :=
      value_at_observation hB (by norm_num) hA hθ hslice hNov

/-- **Two error bounds for a monitored likelihood ratio.** Let `Q` be the terminal tilt for the
triggered drift, `Z` its continuous density process, started at one, and `c > 0` a level. Under the
original law `Z` reaches `c` by time 4 with probability at most `1 / c`, and under `Q` it falls to
`1 / c` by time 4 with probability at most `1 / c`. The levels are watched over the whole interval,
including between observation dates. -/
theorem triggered_likelihood_ratio_bounds (hB : IsMeasurablePathPreBrownian B P)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) {c : ℝ} (hc0 : 0 < c) :
    let θ := triggeredDrift B
    let φ := (memLp_trim_of_novikov 4 (triggeredDrift_predictable hB)
      (ae_of_all P (triggeredDrift_integrable_sq hB 4))
      (triggeredDrift_novikov hB 4)).toLp (Function.uncurry θ)
    let Q := P.withDensity fun ω ↦ ENNReal.ofReal
      (contDoleansExp (⇑(itoIntegralCLM hB.isFilteredPreBrownian_natural 4 φ)) θ 4 ω)
    ∃ Z : ℝ≥0 → Ω → ℝ,
      IsDensityProcess (ItoLocalMartingale.nullAugmentation (natFiltration hB.measurable) P)
        P Q Z ∧
      (∀ ω, Continuous (Z · ω)) ∧ (∀ ω, Z 0 ω = 1) ∧
      P {ω | ∃ t ≤ 4, c ≤ Z t ω} ≤ ENNReal.ofReal (1 / c) ∧
      Q {ω | ∃ t ≤ 4, Z t ω ≤ 1 / c} ≤ ENNReal.ofReal (1 / c) := by
  intro θ φ Q
  obtain ⟨hQ, Z, hZ, hc, hp, h0, -, -⟩ := exists_isDensityProcess_of_novikov
    hB.isFilteredPreBrownian_natural hBc 4 (triggeredDrift_predictable hB)
    (ae_of_all P (triggeredDrift_integrable_sq hB 4)) (triggeredDrift_novikov hB 4)
  have := hQ.isProb
  have h0' (ω : Ω) : Z ⊥ ω = 1 := h0 ω
  refine ⟨Z, hZ, hc, h0, ?_, ?_⟩
  · have h := hZ.martingale.supermartingale.measure_exists_le_le
      (fun t ↦ .of_forall fun ω ↦ (hp t ω).le)
      (.of_forall fun ω ↦ (hc ω).isRightContinuous) hc0
    simp only [h0', integral_const, probReal_univ, one_smul] at h
    refine (measure_mono ?_).trans h
    rintro ω ⟨t, _, ht⟩
    exact ⟨t, ht⟩
  · have h := hZ.supermartingale_inv.measure_exists_le_le
      (fun t ↦ .of_forall fun ω ↦ (inv_pos.2 (hp t ω)).le)
      (.of_forall fun ω ↦ ((hc ω).inv₀ fun t ↦ (hp t ω).ne').isRightContinuous) hc0
    simp only [h0', inv_one, integral_const, probReal_univ, one_smul] at h
    refine (measure_mono ?_).trans h
    rintro ω ⟨t, _, ht⟩
    exact ⟨t, (le_inv_comm₀ hc0 (hp t ω)).2 (by simpa using ht)⟩

end MathFinLib.Examples.NovikovDigital
