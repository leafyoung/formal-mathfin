/-
Copyright (c) 2026 Félix Alfonso Camacho Moya. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Félix Alfonso Camacho Moya
-/
module

public import MathFinLib.Probability.Brownian.Girsanov.NovikovIto
public import MathFinLib.Probability.Brownian.Ito.Filtered.AdaptedMultiplier

/-!
# The predictable Novikov density martingale

Fix the terminal horizon T. On the complement of an event known at s, switch the drift
off after s. The terminal exponential of the switched drift has unit mean. Taking the
event empty first gives unit mean at s. For a general event, cancel the complementary
integrals to identify the conditional expectation of the terminal density. The tower
property then gives the result at any two times on the same horizon.

For a driver with continuous paths, `NovikovContinuousDensity` gives this martingale a version with
continuous paths, the density process of the tilted law.

## Main results

* `MathFinLib.novikovDensity_condExp_ae_eq` gives the conditional expectation identity
  for the Doléans density of a predictable drift in the Brownian filtration supplied.

## References

* [Y. F. Saporito, *Stochastic Processes*][Saporito], Theorem 9.1.7

## Tags

Novikov condition, Doléans exponential, conditional expectation, martingale, MSC 60H05, 60G44
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
open ItoIntegralL2 FilteredIto
attribute [local instance] Classical.propDecidable

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 m}

/-- Keep the drift through s, and keep it thereafter only on A. -/
private noncomputable def novikovSwitch (θ : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (A : Set Ω) :
    ℝ≥0 → Ω → ℝ :=
  fun u ω ↦ θ u ω - (Set.Ioi s ×ˢ Aᶜ).indicator (Function.uncurry θ) (u, ω)

private lemma novikovSwitch_of_mem (θ : ℝ≥0 → Ω → ℝ) (s u : ℝ≥0) {A : Set Ω} {ω : Ω}
    (h : ω ∈ A) : novikovSwitch θ s A u ω = θ u ω := by
  simp [novikovSwitch, Set.indicator_of_notMem (s := Set.Ioi s ×ˢ Aᶜ)
    (a := (u, ω)) (fun hx ↦ hx.2 h)]

private lemma novikovSwitch_of_notMem (θ : ℝ≥0 → Ω → ℝ) (s u : ℝ≥0) {A : Set Ω} {ω : Ω}
    (h : ω ∉ A) : novikovSwitch θ s A u ω = if s < u then 0 else θ u ω := by
  by_cases hu : s < u <;> simp [novikovSwitch, Set.indicator, hu, h]

private lemma novikovSwitch_predictable {θ : ℝ≥0 → Ω → ℝ}
    (hθ : IsStronglyPredictable ℱ θ) {s : ℝ≥0} {A : Set Ω}
    (hA : MeasurableSet[ℱ s] A) :
    IsStronglyPredictable ℱ (novikovSwitch θ s A) :=
  hθ.sub (hθ.indicator (measurableSet_predictable_Ioi_prod hA.compl))

/-- The switched terminal stochastic integral agrees with the original terminal integral on A,
and with the original process at s on its complement. -/
private theorem itoIntegralCLM_novikovSwitch (hB : IsFilteredPreBrownian B ℱ P)
    {s T : ℝ≥0} (hsT : s ≤ T)
    {A : Set Ω} (hA : MeasurableSet[ℱ s] A) {θ : ℝ≥0 → Ω → ℝ}
    (φ : Lp ℝ 2 (trimMeasureT (μ := P) T ℱ))
    (hφ : φ =ᵐ[trimMeasureT (μ := P) T ℱ] Function.uncurry θ) :
    ∃ ψ : Lp ℝ 2 (trimMeasureT (μ := P) T ℱ),
      (ψ =ᵐ[trimMeasureT (μ := P) T ℱ] Function.uncurry (novikovSwitch θ s A)) ∧
      (⇑(itoIntegralCLM hB T ψ) =ᵐ[P] A.piecewise
        (⇑(itoIntegralCLM hB T φ)) (⇑(itoProcessCLM hB T s φ))) := by
  classical
  let z : Ω → ℝ := Aᶜ.indicator fun _ ↦ 1
  have hz : Measurable[ℱ s] z := measurable_const.indicator hA.compl
  have hb : ∀ ω, |z ω| ≤ 1 := by
    intro ω
    by_cases h : ω ∈ A <;> simp [z, h]
  let tail := restrictAfterCLM T s φ
  let removed := smulAdapted T s z hz 1 hb tail
  have htail := coeFn_restrictAfterCLM T s φ
  have hzero : ∀ᵐ p ∂(trimMeasureT (μ := P) T ℱ),
      p.1 ≤ s → tail p = 0 := by
    filter_upwards [htail] with p hp h
    simp [tail, hp, not_lt.mpr h]
  refine ⟨φ - removed, ?_, ?_⟩
  · filter_upwards [Lp.coeFn_sub φ removed, coeFn_smulAdapted_afterFactor T s z hz 1 hb tail,
      htail, hφ] with p hsub hr ht hp
    change (φ - removed) p = novikovSwitch θ s A p.1 p.2
    rw [hsub]
    change φ p - removed p = _
    change removed p = _ at hr
    change tail p = _ at ht
    rw [hr, ht, hp]
    by_cases h₁ : s < p.1 <;> by_cases h₂ : p.2 ∈ A <;>
      simp [afterFactor, novikovSwitch, z, Set.indicator, Function.uncurry, h₁, h₂]
  · have hr := itoIntegralCLM_smulAdapted hB T s z hz 1 hb tail hzero
    rw [map_sub]
    filter_upwards [Lp.coeFn_sub (itoIntegralCLM hB T φ) (itoIntegralCLM hB T removed),
      hr, Lp.coeFn_sub (itoIntegralCLM hB T φ) (itoProcessCLM hB T s φ)] with ω
      hsub hmul hdiff
    rw [hsub]
    change itoIntegralCLM hB T φ ω - itoIntegralCLM hB T removed ω = _
    change itoIntegralCLM hB T removed ω = _ at hmul
    rw [hmul]
    have htailIntegral : itoIntegralCLM hB T tail =
        itoIntegralCLM hB T φ - itoProcessCLM hB T s φ :=
      itoIntegralCLM_restrictAfterCLM hB T s hsT φ
    rw [htailIntegral, hdiff]
    by_cases h : ω ∈ A <;> simp [z, Set.piecewise, h]

private lemma integral_sq_novikovSwitch_of_notMem (θ : ℝ≥0 → Ω → ℝ) {s T : ℝ≥0}
    (hsT : s ≤ T) {A : Set Ω} {ω : Ω} (h : ω ∉ A) :
    (∫ u in Set.Ioc (0 : ℝ≥0) T, novikovSwitch θ s A u ω ^ 2 ∂timeMeasure) =
      ∫ u in Set.Ioc (0 : ℝ≥0) s, θ u ω ^ 2 ∂timeMeasure := by
  have heq (u : ℝ≥0) : novikovSwitch θ s A u ω ^ 2 =
      (Set.Iic s).indicator (fun v ↦ θ v ω ^ 2) u := by
    rw [novikovSwitch_of_notMem θ s u h]
    by_cases hu : s < u <;> simp [Set.indicator, hu, le_of_not_gt]
  simp_rw [heq]
  rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
  have hset : Set.Iic s ∩ Set.Ioc (0 : ℝ≥0) T = Set.Ioc 0 s := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
    exact ⟨fun h' ↦ ⟨h'.2.1, h'.1⟩, fun h' ↦ ⟨h'.2, h'.1, h'.2.trans hsT⟩⟩
  rw [hset]

/-- The switched density is the terminal density on A and the earlier one elsewhere. -/
private theorem integral_piecewise_novikov (hB : IsFilteredPreBrownian B ℱ P)
    {s T : ℝ≥0} (hsT : s ≤ T)
    {θ : ℝ≥0 → Ω → ℝ} (hpred : IsStronglyPredictable ℱ θ)
    (hf : MemLp (Function.uncurry θ) 2 (trimMeasureT (μ := P) T ℱ))
    (hNov : ∫⁻ ω, ENNReal.ofReal (Real.exp (2⁻¹ *
      ∫ u in Set.Ioc (0 : ℝ≥0) T, θ u ω ^ 2 ∂timeMeasure)) ∂P ≠ ⊤)
    {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
    let φ := hf.toLp (Function.uncurry θ)
    let ZT := contDoleansExp (⇑(itoIntegralCLM hB T φ)) θ T
    let Zs := contDoleansExp (⇑(itoProcessCLM hB T s φ)) θ s
    ∫ ω, A.piecewise ZT Zs ω ∂P = 1 := by
  dsimp only
  classical
  let φ := hf.toLp (Function.uncurry θ)
  let ZT := contDoleansExp (⇑(itoIntegralCLM hB T φ)) θ T
  let Zs := contDoleansExp (⇑(itoProcessCLM hB T s φ)) θ s
  obtain ⟨ψ, hψ, hI⟩ := itoIntegralCLM_novikovSwitch hB hsT hA φ hf.coeFn_toLp
  let Zsw := contDoleansExp (⇑(itoIntegralCLM hB T ψ)) (novikovSwitch θ s A) T
  have henergy : ∀ᵐ ω ∂P,
      (∫ u in Set.Ioc (0 : ℝ≥0) T, novikovSwitch θ s A u ω ^ 2 ∂timeMeasure) ≤
      ∫ u in Set.Ioc (0 : ℝ≥0) T, θ u ω ^ 2 ∂timeMeasure := by
    filter_upwards [ae_integrable_sq_slice T φ hf.coeFn_toLp] with ω hω
    by_cases ha : ω ∈ A
    · simp [novikovSwitch_of_mem θ s _ ha]
    · rw [integral_sq_novikovSwitch_of_notMem θ hsT ha]
      exact setIntegral_mono_set hω (ae_of_all _ fun u ↦ sq_nonneg (θ u ω))
        (ae_of_all _ fun _ hu ↦ Set.Ioc_subset_Ioc_right hsT hu)
  have hn : ∫⁻ ω, ENNReal.ofReal (Real.exp (2⁻¹ *
      ∫ u in Set.Ioc (0 : ℝ≥0) T, novikovSwitch θ s A u ω ^ 2 ∂timeMeasure)) ∂P ≠ ⊤ := by
    refine ne_of_lt (lt_of_le_of_lt (lintegral_mono_ae ?_) (lt_top_iff_ne_top.mpr hNov))
    filter_upwards [henergy] with ω hw
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hw (by positivity)))
  have hmassSw : ∫ ω, Zsw ω ∂P = 1 :=
    integral_contDoleansExp_eq_one_of_novikov hB T
      (novikovSwitch_predictable hpred hA) ψ hψ hn
  have hmix : Zsw =ᵐ[P] A.piecewise ZT Zs := by
    filter_upwards [hI] with ω hw
    by_cases ha : ω ∈ A
    · rw [Set.piecewise_eq_of_mem A ZT Zs ha]
      simp [Zsw, ZT, contDoleansExp, hw, Set.piecewise_eq_of_mem A _ _ ha,
        novikovSwitch_of_mem θ s _ ha]
    · rw [Set.piecewise_eq_of_notMem A ZT Zs ha]
      simp [Zsw, Zs, contDoleansExp, hw, Set.piecewise_eq_of_notMem A _ _ ha,
        integral_sq_novikovSwitch_of_notMem θ hsT ha]
  exact (integral_congr_ae hmix.symm).trans hmassSw

/-- The Doléans exponential of minus the Itô integral of a predictable drift satisfies
the martingale identity for each deterministic pair of times on the Novikov horizon. -/
theorem novikovDensity_condExp_ae_eq (hB : IsFilteredPreBrownian B ℱ P)
    (T : ℝ≥0) {θ : ℝ≥0 → Ω → ℝ}
    (hθ : IsStronglyPredictable ℱ θ)
    (hslice : ∀ᵐ ω ∂P, Integrable (fun u ↦ θ u ω ^ 2) (timeMeasureT T))
    (hNov : ∫⁻ ω, ENNReal.ofReal (Real.exp (2⁻¹ *
      ∫ u in Set.Ioc (0 : ℝ≥0) T, θ u ω ^ 2 ∂timeMeasure)) ∂P ≠ ⊤)
    {s t : ℝ≥0} (hst : s ≤ t) (htT : t ≤ T) :
    let φ := (memLp_trim_of_novikov T hθ hslice hNov).toLp (Function.uncurry θ)
    let Z := fun u ↦ contDoleansExp (⇑(itoProcessCLM hB T u φ)) θ u
    P[Z t | ℱ s] =ᵐ[P] Z s := by
  let hf := memLp_trim_of_novikov T hθ hslice hNov
  let φ := hf.toLp (Function.uncurry θ)
  let Z := fun u ↦ contDoleansExp (⇑(itoProcessCLM hB T u φ)) θ u
  change P[Z t | ℱ s] =ᵐ[P] Z s
  let ZT := contDoleansExp (⇑(itoIntegralCLM hB T φ)) θ T
  have hi (f : Ω → ℝ) (h : ∫ ω, f ω ∂P = 1) : Integrable f P := by
    by_contra hn
    rw [integral_undef hn] at h
    exact zero_ne_one h
  have hmass : ∫ ω, ZT ω ∂P = 1 :=
    integral_contDoleansExp_eq_one_of_novikov hB T hθ φ hf.coeFn_toLp hNov
  have hterm {u : ℝ≥0} (hu : u ≤ T) : P[ZT | ℱ u] =ᵐ[P] Z u := by
    have hmix (A : Set Ω) (hA : MeasurableSet[ℱ u] A) :
        ∫ ω, A.piecewise ZT (Z u) ω ∂P = 1 :=
      integral_piecewise_novikov hB hu hθ hf hNov hA
    have hmu : ∫ ω, Z u ω ∂P = 1 := by
      simpa using hmix ∅ (@MeasurableSet.empty Ω (ℱ u))
    have hiu := hi (Z u) hmu
    have ha := itoProcessCLM_aeStronglyMeasurable hB T u φ
    have hsq : IsStronglyPredictable ℱ (fun v ω ↦ θ v ω ^ 2) :=
      (continuous_pow 2).comp_stronglyMeasurable hθ
    have he : AEStronglyMeasurable[ℱ u]
        (fun ω ↦ ∫ v in Set.Ioc (0 : ℝ≥0) u, θ v ω ^ 2 ∂timeMeasure) P := by
      change AEStronglyMeasurable[ℱ u] (AdaptedDrift.driftPath (fun v ω ↦ θ v ω ^ 2) u) P
      have hξ := AdaptedDrift.stronglyAdapted_driftPath_of_isStronglyPredictable hsq
      exact (hξ u).aestronglyMeasurable
    have hm : AEStronglyMeasurable[ℱ u] (Z u) P :=
      Real.continuous_exp.comp_aestronglyMeasurable (ha.neg.sub (he.const_mul (2⁻¹ : ℝ)))
    refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le u) (hi ZT hmass)
      (fun _ _ _ ↦ hiu.integrableOn) (fun A hA _ ↦ ?_) hm).symm
    have h := hmix A hA
    rw [integral_piecewise (ℱ.le u A hA) (hi ZT hmass).integrableOn hiu.integrableOn] at h
    exact add_right_cancel ((integral_add_compl (ℱ.le u A hA) hiu).trans (hmu.trans h.symm))
  exact (condExp_congr_ae (m := ℱ s) (hterm htT).symm).trans
    ((condExp_condExp_of_le (ℱ.mono hst) (ℱ.le t)).trans (hterm (hst.trans htT)))

end MathFinLib
