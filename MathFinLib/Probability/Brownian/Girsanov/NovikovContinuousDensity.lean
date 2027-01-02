/-
Copyright (c) 2026 Félix Alfonso Camacho Moya. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Félix Alfonso Camacho Moya, Raphael Coelho
-/
module

public import MathFinLib.Probability.Brownian.Girsanov.NovikovDensityMartingale
public import MathFinLib.Probability.Brownian.Ito.Filtered.ItoHalfLine
public import MathFinLib.Probability.Martingales.Semimartingale.FrozenDensity

/-!
# The continuous density process under Novikov's condition

Under Novikov's condition the density `exp (-∫₀ᵗ θ dB - ½ ∫₀ᵗ θ² ds)` has a version with positive
continuous paths, which is a martingale on the filtration augmented by the null events. To build it,
take the continuous version of the Itô integral. The energy `∫₀ᵗ θ² ds` is continuous up to `T` on
an event of probability one; set it to zero off this event, which keeps it adapted because the
filtration holds the null events. Then exponentiate, and keep the process constant after `T`.

This version is the density process (`IsDensityProcess`) of the measure `Q` of Girsanov's theorem
under Novikov's condition (`isFilteredPreBrownian_of_novikov`). So a càdlàg `X` adapted to the null
augmentation is a local martingale for `Q` if and only if `X Z` is one for `P`
(`IsDensityProcess.isLocalMartingale_iff`), and `1 / Z` is a supermartingale for `Q`
(`IsDensityProcess.supermartingale_inv`). Since `Q` and `P` are equivalent,
an integral operator for `P` is also one for `Q` (`IsIntegralOperator.of_absolutelyContinuous`). The
drift `θ` need not be locally bounded.

The null augmentation need not be right-continuous. The theorem of Girsanov and Meyer
(`GirsanovMeyer`) asks for a right-continuous filtration, so it does not apply here as it stands.

## Main results

* `exists_continuous_novikovDensity`: a positive continuous martingale, constant after `T`, equal to
  the explicit exponential almost surely at each time up to `T`.
* `exists_isDensityProcess_of_novikov`: the terminal tilt is an equivalent probability measure and
  the continuous version is its density process.

## References

* [Y. F. Saporito, *Stochastic Processes*][Saporito], Theorem 9.1.7 (Novikov condition)
* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  section 3.5
* [J. Jacod and A. N. Shiryaev, *Limit Theorems for Stochastic Processes*][JacodShiryaev2003],
  section III.3

## Tags

Novikov condition, density process, continuous martingale, stochastic exponential, Girsanov theorem,
MSC 60H05, MSC 60G44
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
open ItoIntegralL2 FilteredIto
open ItoLocalMartingale (nullsAlg nullAugmentation condExp_sup_nulls exists_nullsAlg_of_ae
  continuous_indicator_min)

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 m}

/-- For a continuous driver and a predictable drift with almost surely finite energy
and Novikov's exponential bound at T, the density has a strictly positive continuous
martingale version on the null augmentation. It starts at one and is constant after T.
The comparison with the original Itô representatives is for each deterministic time. -/
theorem exists_continuous_novikovDensity (hB : IsFilteredPreBrownian B ℱ P)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω)
    (T : ℝ≥0) {θ : ℝ≥0 → Ω → ℝ}
    (hθ : IsStronglyPredictable ℱ θ)
    (hslice : ∀ᵐ ω ∂P, Integrable (fun u ↦ θ u ω ^ 2) (timeMeasureT T))
    (hNov : ∫⁻ ω, ENNReal.ofReal (Real.exp (2⁻¹ *
      ∫ u in Set.Ioc (0 : ℝ≥0) T, θ u ω ^ 2 ∂timeMeasure)) ∂P ≠ ⊤) :
    let φ := (memLp_trim_of_novikov T hθ hslice hNov).toLp (Function.uncurry θ)
    ∃ Z : ℝ≥0 → Ω → ℝ, Martingale Z (nullAugmentation ℱ P) P ∧
      (∀ ω, Continuous (Z · ω)) ∧ (∀ t ω, 0 < Z t ω) ∧ (∀ ω, Z 0 ω = 1) ∧
      (∀ t, T ≤ t → Z t = Z T) ∧
      ∀ t ≤ T, Z t =ᵐ[P] contDoleansExp (⇑(itoProcessCLM hB T t φ)) θ t := by
  let φ := (memLp_trim_of_novikov T hθ hslice hNov).toLp (Function.uncurry θ)
  let D := fun t ↦ contDoleansExp (⇑(itoProcessCLM hB T t φ)) θ t
  obtain ⟨I, hI, hIc, hI0, hIm⟩ := exists_continuous_martingale_itoProcessCLM hB hBc T φ
  obtain ⟨G, hG, hGc, hgood⟩ := exists_nullsAlg_of_ae hslice
  let E := AdaptedDrift.driftPath (fun v ω ↦ θ v ω ^ 2)
  let R := fun t ω ↦ Real.exp (-I t ω - 2⁻¹ * G.indicator (E t) ω)
  have heq (t : ℝ≥0) : R t =ᵐ[P] D t := by
    filter_upwards [mem_ae_iff.mpr hGc, hI t] with ω hω hi
    simp only [R, D, Set.indicator_of_mem hω, hi, contDoleansExp, E, AdaptedDrift.driftPath]
  have had (t : ℝ≥0) : StronglyMeasurable[nullAugmentation ℱ P t] (R t) := by
    have hsq : IsStronglyPredictable ℱ (fun v ω ↦ θ v ω ^ 2) :=
      (continuous_pow 2).comp_stronglyMeasurable hθ
    have he : StronglyMeasurable[nullAugmentation ℱ P t] (E t) :=
      (AdaptedDrift.stronglyAdapted_driftPath_of_isStronglyPredictable hsq t).mono le_sup_left
    have hg : MeasurableSet[nullAugmentation ℱ P t] G :=
      (le_sup_right : nullsAlg m P ≤ ℱ t ⊔ nullsAlg m P) _ hG
    exact Real.continuous_exp.comp_stronglyMeasurable
      ((hIm.stronglyMeasurable t).neg.sub ((he.indicator hg).const_mul (2⁻¹ : ℝ)))
  have hint (t : ℝ≥0) (ht : t ≤ T) : Integrable (R t) P :=
    integrable_condExp.congr
      ((novikovDensity_condExp_ae_eq hB T hθ hslice hNov le_rfl ht).trans (heq t).symm)
  refine ⟨fun t ↦ R (min t T), martingale_min_iff.mpr ⟨fun t _ ↦ had t, hint, ?_⟩,
    ?_, fun _ _ ↦ Real.exp_pos _, ?_, ?_, ?_⟩
  · intro s t hst ht
    calc R s =ᵐ[P] D s := heq s
      _ =ᵐ[P] P[D t | ℱ s] := (novikovDensity_condExp_ae_eq hB T hθ hslice hNov hst ht).symm
      _ =ᵐ[P] P[R t | ℱ s] := condExp_congr_ae (heq t).symm
      _ =ᵐ[P] P[R t | nullAugmentation ℱ P s] := (condExp_sup_nulls (ℱ.le s) (hint t ht)).symm
  · intro ω
    have hE : ∀ ω ∈ G, ContinuousOn (fun t ↦ E t ω) (Set.Icc 0 T) :=
      fun _ hω ↦ AdaptedDrift.continuousOn_setIntegral_Ioc (hgood _ hω)
    exact Real.continuous_exp.comp
      (((hIc ω).comp (continuous_id.min continuous_const)).neg.sub
        ((continuous_indicator_min hE ω).const_mul (2⁻¹ : ℝ)))
  · intro ω
    simp [R, hI0, E, AdaptedDrift.driftPath, Set.indicator]
  · intro t ht
    simp only [min_eq_right ht, min_self]
  · intro t ht
    simpa only [min_eq_left ht] using heq t

/-- **The density process under Novikov's condition.** For a continuous driver `B` and a predictable
`θ` with almost surely finite energy and `E exp (½∫₀ᵀ θ² ds) < ∞`, let `Q` be the measure with the
density `exp (-∫₀ᵀ θ dB - ½ ∫₀ᵀ θ² ds)`. Then `Q` is a probability measure equivalent to `P`. Its
density process on the null augmentation has a version `Z` with positive continuous paths started at
one, equal to `exp (-∫₀ᵗ θ dB - ½ ∫₀ᵗ θ² ds)` almost surely at each time `t ≤ T`. -/
theorem exists_isDensityProcess_of_novikov (hB : IsFilteredPreBrownian B ℱ P)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (T : ℝ≥0) {θ : ℝ≥0 → Ω → ℝ}
    (hθ : IsStronglyPredictable ℱ θ)
    (hslice : ∀ᵐ ω ∂P, Integrable (fun u ↦ θ u ω ^ 2) (timeMeasureT T))
    (hNov : ∫⁻ ω, ENNReal.ofReal (Real.exp (2⁻¹ *
      ∫ u in Set.Ioc (0 : ℝ≥0) T, θ u ω ^ 2 ∂timeMeasure)) ∂P ≠ ⊤) :
    let φ := (memLp_trim_of_novikov T hθ hslice hNov).toLp (Function.uncurry θ)
    let Q := P.withDensity fun ω ↦
      ENNReal.ofReal (contDoleansExp (⇑(itoIntegralCLM hB T φ)) θ T ω)
    IsEquivProbMeasure P Q ∧ ∃ Z : ℝ≥0 → Ω → ℝ,
      IsDensityProcess (nullAugmentation ℱ P) P Q Z ∧ (∀ ω, Continuous (Z · ω)) ∧
      (∀ t ω, 0 < Z t ω) ∧ (∀ ω, Z 0 ω = 1) ∧ (∀ t, T ≤ t → Z t = Z T) ∧
      ∀ t ≤ T, Z t =ᵐ[P] contDoleansExp (⇑(itoProcessCLM hB T t φ)) θ t := by
  intro φ Q
  obtain ⟨Z, hZ, hc, hp, h0, hT, he⟩ := exists_continuous_novikovDensity hB hBc T hθ hslice hNov
  have hQ : P.withDensity (fun ω ↦ ENNReal.ofReal (Z T ω)) = Q := withDensity_congr_ae <| by
    filter_upwards [he T le_rfl] with ω h
    rw [h, itoProcessCLM_terminal_eq hB T φ]
  obtain ⟨hPQ, hD⟩ := isDensityProcess_of_martingale_frozen hZ (fun ω ↦ (hc ω).isCadlag)
    (ae_of_all _ fun ω t ↦ hp t ω) (ae_of_all _ h0) hT
  exact ⟨hQ ▸ hPQ, Z, hQ ▸ hD, hc, hp, h0, hT, he⟩

end MathFinLib
