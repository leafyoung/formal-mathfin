/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Martingales.MartingaleFrozen

/-!
# The Bayes change-of-measure martingale engine

The abstract heart of Girsanov's theorem, isolated from any stochastic-calculus
machinery. Fix a measure `P`, a `σ`-finite filtration `𝓕` over a preordered time index (discrete
or continuous), and a **density process**
`Z` that is a `P`-martingale with `Z_T ≥ 0`. Let `Q := P.withDensity Z_T` be the
tilted measure. For a `Z` with càdlàg paths in continuous time the predicate is `IsDensityProcess`
(`Semimartingale/DensityProcess.lean`). Then a process `D` is a **`Q`-martingale on `[0, T]`** when
the product `Z · D` agrees up to `T` with a `P`-martingale (one direction). For `Z · D` itself a
martingale:

  `∫_A D_t dQ = ∫_A Z_t D_t dP = ∫_A Z_s D_s dP = ∫_A D_s dQ`  for `A ∈ 𝓕_s`.

The two outer equalities are the **Bayes/pull-out step** — for a set `A ∈ 𝓕_s ⊆ 𝓕_u`
and `D_u` `𝓕_u`-measurable,
`∫_A D_u Z_T dP = ∫_A D_u · P[Z_T | 𝓕_u] dP = ∫_A D_u Z_u dP` since `Z` is a
`P`-martingale (`condExp_mul_of_stronglyMeasurable_left` + `setIntegral_condExp`).
The middle equality is the `Z · D` martingale property (`Martingale.setIntegral_eq`).

This is the reusable engine: a concrete change of measure is one
instance — supply `Z`, `D`, and the two martingale facts.

## Main results

* `MathFinLib.changeOfMeasure_setIntegral_eq_of_ae_martingale`: the `Q`-integrals of `D` over
  `𝓕 s`-sets agree at `s ≤ t ≤ T` when `Z · D` agrees a.e. with a `P`-martingale up to `T`.
* `MathFinLib.martingale_min_withDensity_of_ae_martingale`: over a linearly ordered index, `D`
  frozen at `T` is a `Q`-martingale.
* `MathFinLib.setIntegral_withDensity_ofReal`: `∫_A h dQ = ∫_A h·Z dμ` for `Q = μ.withDensity Z`,
  nonnegative `Z` that is a.e. strongly measurable.
* `MathFinLib.trim_withDensity_ofReal_of_martingale`: a nonnegative density martingale tilts the
  information at `s` the same way at every later date.
* `MeasureTheory.Martingale.integrable_mul_of_le`: a factor known at `s` that is integrable against
  `Z s` is integrable against the later `Z t`.
* `MeasureTheory.Martingale.mul_of_integrable_bot`: a factor known at the initial time keeps a
  nonnegative martingale a martingale, if its product with the initial value is integrable.

## References

* [Y. F. Saporito, *Stochastic Processes*][Saporito], Ch 9
* [S. E. Shreve, *Stochastic Calculus for Finance II: Continuous-Time Models*][ShreveSCFII], Ch 5.2

## Tags

Bayes rule, change of measure, density process, Radon–Nikodym, Girsanov tilt, martingale under Q,
MSC 60G44, MSC 91G20
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ι : Type*}

/-- **The tilted measure on the information at `s` does not depend on which later value of the
density martingale tilts it**: `P` weighted by `Z t` and by `Z s` agree on `𝓕 s`, for `s ≤ t` and
`Z t ≥ 0`. -/
theorem trim_withDensity_ofReal_of_martingale [Preorder ι] {𝓕 : Filtration ι mΩ}
    [SigmaFiniteFiltration P 𝓕] {Z : ι → Ω → ℝ} (hZ : Martingale Z 𝓕 P) {s t : ι} (hst : s ≤ t)
    (ht : 0 ≤ᵐ[P] Z t) :
    (P.withDensity fun ω ↦ ENNReal.ofReal (Z t ω)).trim (𝓕.le s)
      = (P.withDensity fun ω ↦ ENNReal.ofReal (Z s ω)).trim (𝓕.le s) := by
  have hs : 0 ≤ᵐ[P] Z s := (condExp_nonneg ht).trans_eq (hZ.condExp_ae_eq hst)
  refine @Measure.ext _ (𝓕 s) _ _ fun A hA ↦ ?_
  have hA' := 𝓕.le s A hA
  rw [trim_measurableSet_eq _ hA, trim_measurableSet_eq _ hA, withDensity_apply _ hA',
    withDensity_apply _ hA',
    ← ofReal_integral_eq_lintegral_ofReal (hZ.integrable t).integrableOn (ae_restrict_of_ae ht),
    ← ofReal_integral_eq_lintegral_ofReal (hZ.integrable s).integrableOn (ae_restrict_of_ae hs),
    hZ.setIntegral_eq hst hA]

/-- **A factor known at `s` is integrable against `Z t` as soon as it is against `Z s`**, for a
martingale `Z` and `s ≤ t` with `Z t ≥ 0`. No bound is asked of the factor. -/
theorem _root_.MeasureTheory.Martingale.integrable_mul_of_le [Preorder ι] {𝓕 : Filtration ι mΩ}
    [SigmaFiniteFiltration P 𝓕] {Z : ι → Ω → ℝ} (hZ : Martingale Z 𝓕 P) {s t : ι} (hst : s ≤ t)
    (ht : 0 ≤ᵐ[P] Z t) {g : Ω → ℝ} (hg : StronglyMeasurable[𝓕 s] g)
    (hi : Integrable (fun ω ↦ g ω * Z s ω) P) : Integrable (fun ω ↦ g ω * Z t ω) P := by
  have key {u : ι} (hu : 0 ≤ᵐ[P] Z u) :
      Integrable g (P.withDensity fun ω ↦ ENNReal.ofReal (Z u ω)) ↔
        Integrable (fun ω ↦ g ω * Z u ω) P := by
    rw [integrable_withDensity_iff
      ((hZ.stronglyAdapted u).mono (𝓕.le u)).measurable.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    exact integrable_congr (hu.mono fun ω h ↦ by simp only [ENNReal.toReal_ofReal h])
  refine (key ht).1 (integrable_of_integrable_trim (𝓕.le s) ?_)
  rw [trim_withDensity_ofReal_of_martingale hZ hst ht]
  exact ((key ((condExp_nonneg ht).trans_eq (hZ.condExp_ae_eq hst))).2 hi).trim (𝓕.le s) hg

/-- **A factor known at the initial time keeps a nonnegative martingale a martingale** if its
product with the initial value is integrable. The factor need not be bounded. -/
theorem _root_.MeasureTheory.Martingale.mul_of_integrable_bot [Preorder ι] [OrderBot ι]
    {𝓕 : Filtration ι mΩ} [SigmaFiniteFiltration P 𝓕] {Z : ι → Ω → ℝ} (hZ : Martingale Z 𝓕 P)
    (hpos : ∀ t, 0 ≤ᵐ[P] Z t) {g : Ω → ℝ} (hg : StronglyMeasurable[𝓕 ⊥] g)
    (hi : Integrable (fun ω ↦ g ω * Z ⊥ ω) P) : Martingale (fun t ω ↦ g ω * Z t ω) 𝓕 P := by
  have hg' (t : ι) : StronglyMeasurable[𝓕 t] g := hg.mono (𝓕.mono bot_le)
  refine ⟨fun t ↦ (hg' t).mul (hZ.stronglyAdapted t), fun s t hst ↦ ?_⟩
  filter_upwards [condExp_mul_of_stronglyMeasurable_left (hg' s)
    (hZ.integrable_mul_of_le bot_le (hpos t) hg hi) (hZ.integrable t),
    hZ.condExp_ae_eq hst] with ω h1 h2
  exact h1.trans (congrArg (g ω * ·) h2)

/-- **Bayes change-of-measure engine (`[0,T]` form).** Let `Z` be a `P`-martingale with `Z_T ≥ 0`
(the density process), `D` an `𝓕`-adapted process, `M` a `P`-martingale, and suppose the product
`Z · D` agrees with `M` a.e. on `[0, T]` (`Z_u · D_u =ᵐ M_u` for `u ≤ T`). Then `D` is a martingale
under `Q := P.withDensity (Z_T)` on `[0, T]`: for `s ≤ t ≤ T` and `A ∈ 𝓕_s`, the `Q`-integrals of
`D_t` and `D_s` over `A` agree.

`Z · D` itself need not be a martingale, only agree up to `T` with one. In the simple-θ Girsanov
theorem the identity `Z · D =ᵐ E^{a−c}` (`simple_spine_ae`) holds only up to the last date of the
partition. That `D_u Z_T` is integrable is not a hypothesis: `D_u Z_u` is, and `D_u` is known at `u`
(`Martingale.integrable_mul_of_le`). -/
theorem changeOfMeasure_setIntegral_eq_of_ae_martingale
    [Preorder ι] {𝓕 : Filtration ι mΩ} [SigmaFiniteFiltration P 𝓕]
    {Z D M : ι → Ω → ℝ} (T : ι) (hZpos : ∀ ω, 0 ≤ Z T ω)
    (hDsm : ∀ u, StronglyMeasurable[𝓕 u] (D u))
    (hZ : Martingale Z 𝓕 P) (hM : Martingale M 𝓕 P)
    (hZDM : ∀ u ≤ T, (fun ω ↦ Z u ω * D u ω) =ᵐ[P] M u)
    {s t : ι} (hst : s ≤ t) (htT : t ≤ T) {A : Set Ω} (hA : MeasurableSet[𝓕 s] A) :
    ∫ ω in A, D t ω ∂(P.withDensity fun ω ↦ ENNReal.ofReal (Z T ω))
      = ∫ ω in A, D s ω ∂(P.withDensity fun ω ↦ ENNReal.ofReal (Z T ω)) := by
  have hAmΩ : MeasurableSet A := 𝓕.le s A hA
  have hZT := ((hZ.stronglyAdapted T).mono (𝓕.le T)).measurable
  -- `∫_A D_u dQ = ∫_A M_u dP` for `s ≤ u ≤ T` (withDensity conversion and Bayes pull-out)
  have key (u : ι) (hsu : s ≤ u) (huT : u ≤ T) :
      ∫ ω in A, D u ω ∂(P.withDensity fun ω ↦ ENNReal.ofReal (Z T ω)) = ∫ ω in A, M u ω ∂P := by
    have hi : Integrable (fun ω ↦ D u ω * Z T ω) P :=
      hZ.integrable_mul_of_le huT (ae_of_all _ hZpos) (hDsm u)
        ((hM.integrable u).congr ((hZDM u huT).mono fun ω h ↦ h.symm.trans (mul_comm _ _)))
    rw [setIntegral_withDensity_eq_setIntegral_toReal_smul hZT.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) _ hAmΩ]
    simp_rw [ENNReal.toReal_ofReal (hZpos _), smul_eq_mul, mul_comm (Z T _)]
    rw [← setIntegral_condExp (𝓕.le u) hi (𝓕.mono hsu A hA)]
    refine setIntegral_congr_ae hAmΩ ?_
    filter_upwards [condExp_mul_of_stronglyMeasurable_left (hDsm u) hi (hZ.integrable T),
      hZ.condExp_ae_eq huT, hZDM u huT] with ω h1 h2 h3 _
    exact h1.trans <| (congrArg (D u ω * ·) h2).trans <| (mul_comm _ _).trans h3
  rw [key t hst htT, key s le_rfl (hst.trans htT)]
  exact (hM.setIntegral_eq hst hA).symm

/-- **Bayes change-of-measure engine (martingale form).** Under the hypotheses of
`changeOfMeasure_setIntegral_eq_of_ae_martingale`, over a linearly ordered index, `D` frozen at
`T` is a martingale under `Q := P.withDensity (Z_T)`. -/
theorem martingale_min_withDensity_of_ae_martingale
    [LinearOrder ι] {𝓕 : Filtration ι mΩ} [SigmaFiniteFiltration P 𝓕]
    {Z D M : ι → Ω → ℝ} (T : ι) (hZpos : ∀ ω, 0 ≤ Z T ω)
    (hDsm : ∀ u, StronglyMeasurable[𝓕 u] (D u))
    (hZ : Martingale Z 𝓕 P) (hM : Martingale M 𝓕 P)
    (hZDM : ∀ u ≤ T, (fun ω ↦ Z u ω * D u ω) =ᵐ[P] M u) :
    Martingale (fun t ↦ D (min t T)) 𝓕 (P.withDensity fun ω ↦ ENNReal.ofReal (Z T ω)) := by
  have := isFiniteMeasure_withDensity_ofReal (hZ.integrable T).hasFiniteIntegral
  refine martingale_min_of_setIntegral_eq (fun t _ ↦ hDsm t) (fun t ht ↦ ?_)
    (fun _ _ hst ht _ hA ↦ changeOfMeasure_setIntegral_eq_of_ae_martingale T hZpos
      hDsm hZ hM hZDM hst ht hA)
  rw [integrable_withDensity_iff ((hZ.stronglyAdapted T).mono (𝓕.le T)).measurable.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simpa only [ENNReal.toReal_ofReal (hZpos _)] using
    hZ.integrable_mul_of_le ht (ae_of_all _ hZpos) (hDsm t)
      ((hM.integrable t).congr ((hZDM t ht).mono fun ω h ↦ h.symm.trans (mul_comm _ _)))

/-- **The withDensity transport `∫_A h dQ = ∫_A h·Z dμ`** for a nonnegative `AEStronglyMeasurable`
density `Z` (an `Lp`-representative density is only a.e. strongly measurable, so the `AEMeasurable`
variant is needed; a measurable density is a special case, as in
`changeOfMeasure_setIntegral_eq_of_ae_martingale`). -/
lemma setIntegral_withDensity_ofReal {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {Z : Ω → ℝ} (hZ : AEStronglyMeasurable Z μ)
    (hZpos : ∀ ω, 0 ≤ Z ω) (h : Ω → ℝ) {A : Set Ω} (hA : MeasurableSet A) :
    ∫ ω in A, h ω ∂(μ.withDensity fun ω ↦ ENNReal.ofReal (Z ω)) = ∫ ω in A, h ω * Z ω ∂μ := by
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hZ.aemeasurable.ennreal_ofReal.restrict
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) h hA]
  refine setIntegral_congr_ae hA (ae_of_all _ fun ω _ ↦ ?_)
  rw [ENNReal.toReal_ofReal (hZpos ω), smul_eq_mul, mul_comm]

end MathFinLib
