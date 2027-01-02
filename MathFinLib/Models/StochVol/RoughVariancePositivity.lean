/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.StochVol.RoughVarianceApproximation
public import MathFinLib.Probability.Brownian.Ito.Filtered.LocalItoWindow
public import MathFinLib.Probability.Brownian.SDE.FractionalDeconvolution
public import MathFinLib.Probability.Brownian.SDE.FractionalLocalItoResolvent

/-!
# Nonnegative paths of the cutoff rough variance

Applying the first-kind resolvent to a solution of the cutoff variance equation gives a
semimartingale identity, on one event for all times. Below the cutoff its noise is constant and
its drift is `κθ`, so the fractional sign criterion applies: the paths stay nonnegative when
`0 ≤ v₀` and `0 ≤ κθ`.

## Main results

* `roughVarianceApprox_deconvolution`: `L * (V - v₀)` equals the drift integral plus the Itô
  integral of the loading, simultaneously in time.
* `roughVarianceApprox_nonneg`: the solutions at a positive cutoff with bounded second moments on
  `[0, T]` are nonnegative there.

## References

* [E. Abi Jaber, M. Larsson and S. Pulido, *Affine Volterra processes*][AbiJaberLarssonPulido2019],
  Lemma 2.6 and the boundary argument of Theorem 3.6.

## Tags

rough Heston, square-root variance, invariance, resolvent of the first kind, MSC 60H10,
MSC 91G20, JEL G13
-/

@[expose] public section

noncomputable section

namespace MathFinLib.Heston

open MeasureTheory ProbabilityTheory FilteredIto Set
open MathFinLib.ItoIntegralL2 (timeMeasure timeMeasure_Ioc)
open MathFinLib.FilteredIto.LocalIto (localItoMod PathwiseSquareIntegrable)
open scoped NNReal ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Unit → ℝ≥0 → Ω → ℝ} {H δ κ θ ξ v₀ : ℝ}
  {X : ℝ≥0 → Ω → Unit → ℝ} {T : ℝ≥0} {M : ℝ≥0}

/-- The resolved cutoff equation, for a solution with bounded second moments on `[0, T]`. Almost
surely, for every `t ≤ T`,
`∫_(0,t] (V (t - u) - v₀) L(du) = ∫₀ᵗ b(V s) ds + ∫₀ᵗ σ(V s) dB s`. -/
theorem roughVarianceApprox_deconvolution (hB : IsBrownianFamily B ℱ μ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hH : 0 < H) (hH₂ : H < 1 / 2) (hδ : 0 < δ)
    (hX : IsVolterraSolution hB
      (convCoeff (roughVarianceKernel H) (fun _ x _ ↦ roughVarianceDriftApprox κ θ δ (x ())))
      (convCoeff (roughVarianceKernel H) (fun _ x _ _ ↦ roughVarianceDiffusionApprox ξ δ (x ())))
      T (fun _ _ _ ↦ v₀) X)
    (hM : ∀ s ≤ T, ∫⁻ ω, ‖X s ω ()‖ₑ ^ 2 ∂μ ≤ M)
    (hσ : PathwiseSquareIntegrable ℱ T
      fun s ω ↦ roughVarianceDiffusionApprox ξ δ (X s ω ())) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T,
      (∫ u in Ioc 0 t, (X (t - u) ω () - v₀) ∂fractionalResolventMeasure (H + 1 / 2)) =
        (∫ s in Ioc 0 t, roughVarianceDriftApprox κ θ δ (X s ω ()) ∂timeMeasure) +
          localItoMod (hB.filtered ()) hσ t ω := by
  have hα : 1 / 2 < H + 1 / 2 := by linarith only [hH]
  have hα₁ : H + 1 / 2 < 1 := by linarith only [hH₂]
  have hα₀ : 0 < H + 1 / 2 := by linarith only [hH]
  let b (s : ℝ≥0) (ω : Ω) := roughVarianceDriftApprox κ θ δ (X s ω ())
  let σ (z : ℝ≥0 × Ω) := roughVarianceDiffusionApprox ξ δ (X z.1 z.2 ())
  let D (t : ℝ≥0) (ω : Ω) :=
    ∫ s in Ioc 0 t, fractionalKernel (H + 1 / 2) (t - s) * b s ω ∂timeMeasure
  let Z (t : ℝ≥0) (ω : Ω) := X t ω () - v₀ - D t ω
  have hVm (s : ℝ≥0) : Measurable (fun ω ↦ X s ω ()) :=
    (measurable_pi_apply ()).comp (((hX.adapted s).mono (ℱ.le s)).measurable)
  have hVc (ω : Ω) : Continuous fun s ↦ X s ω () := (continuous_apply ()).comp (hX.continuous ω)
  have hVj : Measurable (Function.uncurry fun s ω ↦ X s ω ()) :=
    measurable_uncurry_of_continuous_of_measurable hVc hVm
  have hbc (ω : Ω) : Continuous fun s ↦ b s ω :=
    (lipschitzWith_roughVarianceDriftApprox κ θ δ).continuous.comp (hVc ω)
  have hb : Measurable (Function.uncurry b) :=
    (lipschitzWith_roughVarianceDriftApprox κ θ δ).continuous.measurable.comp hVj
  have hDc (ω : Ω) : Continuous fun t ↦ D t ω :=
    Volterra.continuous_kernel_integral (measurable_fractionalKernel _)
      (integrableOn_fractionalKernel hα₀) (hbc ω)
  have hZc (ω : Ω) : Continuous fun t ↦ Z t ω := ((hVc ω).sub continuous_const).sub (hDc ω)
  have hZm (t : ℝ≥0) : Measurable (Z t) :=
    ((hVm t).sub measurable_const).sub
      ((measurable_volterra_convolution (measurable_fractionalKernel _) hb).comp
        measurable_prodMk_left)
  have hg : Measurable[ℱ.predictable] σ := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact hσ.predictable.measurable
  let L := ENNReal.ofReal |ξ|
  let C : ℝ≥0∞ := L ^ 2 * 2 * ((M : ℝ≥0∞) + 1)
  have hC : C ≠ ∞ := by dsimp [C, L]; finiteness
  have hσM : ∀ s ∈ Ioc 0 T, ∫⁻ ω, ‖σ (s, ω)‖ₑ ^ 2 ∂μ ≤ C.toNNReal := by
    intro s hs
    rw [ENNReal.coe_toNNReal hC]
    have hgr (ω : Ω) : ‖σ (s, ω)‖ₑ ≤ L * (‖X s ω ()‖ₑ + 1) := by
      have h : ‖σ (s, ω)‖ ≤ |ξ| * (‖X s ω ()‖ + 1) := by
        simpa only [σ, Real.norm_eq_abs] using (roughVarianceApprox_growth κ θ ξ
          (X s ω ()) hδ.le).2
      simpa only [ENNReal.ofReal_mul (abs_nonneg ξ), ENNReal.ofReal_add (norm_nonneg _) zero_le_one,
        ENNReal.ofReal_one, ofReal_norm, L] using ENNReal.ofReal_le_ofReal h
    have hm := lintegral_rpow_le_of_eNorm_growth (μ := μ) (p := 2) (by norm_num) (hVm s) hgr
    simp only [ENNReal.rpow_two, show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.rpow_one] at hm
    exact hm.trans (mul_le_mul' le_rfl (add_le_add (hM s hs.2) le_rfl))
  have hP (t : ℝ≥0) (ht : t ≤ T) : PathwiseSquareIntegrable ℱ t
      fun s ω ↦ fractionalKernel (H + 1 / 2) (t - s) * σ (s, ω) := hX.diffusion t ht () ()
  have hZ (t : ℝ≥0) (ht : t ≤ T) : Z t =ᵐ[μ] localItoMod (hB.filtered ()) (hP t ht) t := by
    filter_upwards [hX.equation t ht] with ω he
    have he' := he ()
    simp only [Fintype.sum_unique, convCoeff, Pi.smul_apply, smul_eq_mul] at he'
    change X t ω () = v₀ + D t ω + localItoMod (hB.filtered ()) (hP t ht) t ω at he'
    change X t ω () - v₀ - D t ω = _
    linarith only [he']
  filter_upwards [ae_forall_integral_fractionalResolvent_eq_localItoMod (hB.filtered ()) (hBc ())
    hα hα₁ hg hσM hZm hZc hσ hP hZ] with ω h t ht
  have : IsFiniteMeasure ((fractionalResolventMeasure (H + 1 / 2)).restrict (Ioc 0 t)) :=
    isFiniteMeasure_fractionalResolventMeasure_Ioc hα₁ t
  have hi {f : ℝ≥0 → ℝ} (hf : Continuous f) :
      IntegrableOn (fun u ↦ f (t - u)) (Ioc 0 t) (fractionalResolventMeasure (H + 1 / 2)) := by
    obtain ⟨N, hN⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_bound_of_continuousOn
      hf.continuousOn
    exact .of_bound (C := N) (by
        rw [← Measure.restrict_apply_univ]
        exact measure_lt_top _ _)
      (hf.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioc).mono fun u _ ↦ hN _ ⟨zero_le, tsub_le_self⟩)
  have hdrift := integral_fractionalResolvent_drift_convolution (α := H + 1 / 2) hα₀ hα₁
    (t := t) (hbc ω).measurable
    (((hbc ω).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self)
  have hsplit : (fun u ↦ X (t - u) ω () - v₀) = fun u ↦ Z (t - u) ω + D (t - u) ω := by
    funext u
    simp only [Z]
    ring
  rw [hsplit, integral_add (hi (hZc ω)) (hi (hDc ω)), h t ht, add_comm]
  exact congrArg (· + _) hdrift

/-- **The cutoff rough variance is nonnegative.** For `0 < H < 1/2`, `0 ≤ v₀` and `0 ≤ κθ`,
almost every path of a solution at a positive cutoff with bounded second moments on `[0, T]` is
nonnegative there. -/
theorem roughVarianceApprox_nonneg (hB : IsBrownianFamily B ℱ μ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hH : 0 < H) (hH₂ : H < 1 / 2) (hδ : 0 < δ)
    (hv₀ : 0 ≤ v₀) (hκθ : 0 ≤ κ * θ)
    (hX : IsVolterraSolution hB
      (convCoeff (roughVarianceKernel H) (fun _ x _ ↦ roughVarianceDriftApprox κ θ δ (x ())))
      (convCoeff (roughVarianceKernel H) (fun _ x _ _ ↦ roughVarianceDiffusionApprox ξ δ (x ())))
      T (fun _ _ _ ↦ v₀) X)
    (hM : ∀ s ≤ T, ∫⁻ ω, ‖X s ω ()‖ₑ ^ 2 ∂μ ≤ M) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, 0 ≤ X t ω () := by
  have hVc (ω : Ω) : Continuous fun s ↦ X s ω () := (continuous_apply ()).comp (hX.continuous ω)
  have hVa : StronglyAdapted ℱ fun s ω ↦ X s ω () := fun s ↦
    ((measurable_pi_apply ()).comp (hX.adapted s).measurable).stronglyMeasurable
  have hσc := (lipschitzWith_roughVarianceDiffusionApprox ξ hδ).continuous
  have hσ : PathwiseSquareIntegrable ℱ T
      fun s ω ↦ roughVarianceDiffusionApprox ξ δ (X s ω ()) :=
    .ofContinuous (fun s ↦ hσc.comp_stronglyMeasurable (hVa s)) fun ω ↦ hσc.comp (hVc ω)
  filter_upwards [roughVarianceApprox_deconvolution hB hBc hH hH₂ hδ hX hM hσ,
    LocalIto.localItoMod_eq_of_zero_window (hB.filtered ()) (hBc ()) hσ hVa hVc (c := δ / 2)
      (fun s ω h ↦ (roughVarianceApprox_boundary (κ := κ) (θ := θ) (ξ := ξ)
        (h.trans (by linarith only [hδ]))).2),
    hX.zero_ae hBc] with ω hd hw h0
  have hx0 : X 0 ω () = v₀ := congrFun h0 ()
  refine nonneg_of_monotone_fractionalDeconvolution (α := H + 1 / 2) (by linarith only [hH])
    (by linarith only [hH₂]) (hVc ω) (hx0 ▸ hv₀) (δ := δ / 4) (by positivity)
    fun a c hac hc hlow ↦ ?_
  have hnoise := hw a c hac hc fun s hs ↦ (hlow s hs).trans_lt (by linarith only [hδ])
  let b (s : ℝ≥0) := roughVarianceDriftApprox κ θ δ (X s ω ())
  have hbi (r : ℝ≥0) : IntegrableOn b (Ioc 0 r) timeMeasure :=
    (((lipschitzWith_roughVarianceDriftApprox κ θ δ).continuous.comp
      (hVc ω)).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hdrift : (∫ s in Ioc 0 a, b s ∂timeMeasure) ≤ ∫ s in Ioc 0 c, b s ∂timeMeasure := by
    rw [← Ioc_union_Ioc_eq_Ioc zero_le hac, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
      measurableSet_Ioc (hbi a) ((hbi c).mono_set (Ioc_subset_Ioc_left zero_le))]
    refine le_add_of_nonneg_right (setIntegral_nonneg measurableSet_Ioc fun s hs ↦ ?_)
    have hs' : X s ω () ≤ δ := (hlow s (Ioc_subset_Icc_self hs)).trans (by linarith only [hδ])
    simp only [b, (roughVarianceApprox_boundary (ξ := ξ) hs').1]
    exact hκθ
  rw [hx0, hd a (hac.trans hc), hd c hc, hnoise]
  exact add_le_add hdrift le_rfl

end MathFinLib.Heston
