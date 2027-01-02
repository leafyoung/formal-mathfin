/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Brownian.SDE.FractionalDeconvolution
public import MathFinLib.Probability.Brownian.SDE.FractionalStochasticResolvent
import MathFinLib.Probability.Analysis.LpContinuity
public import MathFinLib.Probability.Brownian.Ito.Filtered.PredictableItoFormula

/-!
# Fractional resolvent recovery for local Itô versions

A jointly measurable version of the fractional stochastic convolution at its varying local
horizons can be resolved pointwise in the sample coordinate at any fixed terminal time. This uses
zero extension to compare the original local Itô terms with the fractions in one predictable
`L²` space, then stochastic Fubini. Continuity
of both sides then gives the identity on one event for all horizons, for continuous versions.

## Main results

* `pathwiseSquareIntegrable_fractionalKernel_mul`: the kernel times a predictable process dominated
  by a continuous one is pathwise square integrable, for `α > 1/2`.
* `ae_integral_fractionalResolvent_eq_ito_of_localIto`: applying the resolvent to the supplied
  versions at their local horizons recovers the unweighted Itô integral almost surely.
* `ae_forall_integral_fractionalResolvent_eq_localItoMod`: for a continuous version, the same
  identity on one event for all times up to `T`.
* `ae_eq_localItoMod_of_integral_fractionalResolvent`: the converse, which recovers the
  stochastic convolution equation from the resolved identity.

## References

* [E. Abi Jaber, M. Larsson and S. Pulido, *Affine Volterra processes*][AbiJaberLarssonPulido2019],
  Lemma 2.6.

## Tags

stochastic convolution, local Itô integral, fractional resolvent, stochastic Fubini, MSC 60H05
-/

@[expose] public section

noncomputable section

namespace MathFinLib.FilteredIto

open MeasureTheory ProbabilityTheory Set Filter LocalIto
open MathFinLib.ItoIntegralL2 (timeMeasure timeMeasure_Ioc measurePreserving_sub_left_timeMeasure)
open scoped NNReal ENNReal Topology

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
  {g : ℝ≥0 × Ω → ℝ} {M : ℝ≥0} {α : ℝ}

/-- For `α > 1/2`, the fractional kernel times a predictable process dominated by a process with
continuous paths is pathwise square integrable. -/
theorem pathwiseSquareIntegrable_fractionalKernel_mul (hα : 1 / 2 < α) (t : ℝ≥0)
    {f Y : ℝ≥0 → Ω → ℝ} (hf : StronglyMeasurable[ℱ.predictable] (Function.uncurry f))
    (hY : ∀ ω, Continuous fun s ↦ Y s ω) (hfY : ∀ ω s, |f s ω| ≤ |Y s ω|) :
    PathwiseSquareIntegrable ℱ t fun s ω ↦ fractionalKernel α (t - s) * f s ω := by
  have hK2 : Integrable (fun s ↦ fractionalKernel α (t - s) ^ 2) (timeMeasureT t) := by
    have h := integrableOn_sq_rpow_kernel (H := α - 1 / 2) (by linarith only [hα])
      (Real.Gamma α)⁻¹ t
    have he : (fun s : ℝ≥0 ↦ ((Real.Gamma α)⁻¹ * (s : ℝ) ^ (α - 1 / 2 - 1 / 2)) ^ 2) =
        fun s ↦ fractionalKernel α s ^ 2 := by
      funext s
      rw [fractionalKernel, inv_mul_eq_div, show α - 1 / 2 - 1 / 2 = α - 1 by ring]
    rw [he] at h
    exact (measurePreserving_sub_left_timeMeasure t).integrable_comp_of_integrable h
  refine ⟨?_, fun ω ↦ ?_⟩
  · let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    have hk : Measurable fun p : ℝ≥0 × Ω ↦ fractionalKernel α (t - p.1) :=
      ((measurable_fractionalKernel α).comp (measurable_const.sub measurable_id)).comp
        (WienerIntegralIto.measurable_fst_predictable ℱ)
    exact hk.stronglyMeasurable.mul hf
  · obtain ⟨N, hN⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_bound_of_continuousOn
      ((hY ω).pow 2).continuousOn
    have hfm : Measurable fun s ↦ f s ω := by
      have h : Measurable[ℱ.predictable] (Function.uncurry f) := hf.measurable
      exact (h.mono ℱ.predictable_le_prod le_rfl).comp (measurable_id.prodMk measurable_const)
    simp only [mul_pow]
    refine hK2.mul_bdd (c := N) (hfm.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (sq_le_sq.2 (hfY ω s)).trans ((le_abs_self _).trans (hN s (Ioc_subset_Icc_self hs)))

/-- The local Itô integral at the horizon `T - u` is the Itô integral on `[0, T]` of the
weighted loading with cutoff `T - u`. -/
theorem localItoMod_ae_eq_ito_volterraLoading (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hα : 1 / 2 < α) (hα₁ : α < 1)
    (hg : Measurable[ℱ.predictable] g)
    (hM : ∀ s ∈ Ioc 0 T, ∫⁻ ω, ‖g (s, ω)‖ₑ ^ 2 ∂μ ≤ M) (u : ℝ≥0)
    (hP : PathwiseSquareIntegrable ℱ (T - u) fun s ω ↦ fractionalKernel α (T - u - s) * g (s, ω)) :
    localItoMod hB hP (T - u) =ᵐ[μ]
      ItoIntegralCovariation.itoIsometry hB T
        (volterraLoading (isVolterraKernel_fractionalKernel hα hα₁.le)
          (fractionalKernel_zero_of_lt_one hα₁) hg hM u) := by
  let s := T - u
  have hs : s ≤ T := tsub_le_self
  let hK := isVolterraKernel_fractionalKernel hα hα₁.le
  have h₀ := fractionalKernel_zero_of_lt_one hα₁
  let φ := volterraLoading hK h₀ hg hM u
  let ψ := restrictKernel hs φ
  let F (z : ℝ≥0 × Ω) := fractionalKernel α (s - z.1) * g z
  have hφ : ⇑φ =ᵐ[trimMeasureT (μ := μ) T ℱ] F := coeFn_volterraLoading hK h₀ hg hM u
  have hψ : ⇑ψ =ᵐ[trimMeasureT (μ := μ) s ℱ] F :=
    (coeFn_restrictKernel hs φ).trans (hφ.filter_mono (ae_mono (trimMeasureT_mono hs)))
  have hF : MemLp F 2 (trimMeasureT (μ := μ) s ℱ) := (memLp_congr_ae hψ).1 (Lp.memLp ψ)
  have hto : hF.toLp F = ψ := Lp.ext (hF.coeFn_toLp.trans hψ.symm)
  have hExt : extendKernel hs ψ = φ := by
    apply Lp.ext
    filter_upwards [coeFn_extendKernel hs ψ, indicator_ae_congr hs hψ, hφ,
      ae_fst_mem_Ioc_trimMeasureT (μ := μ) T ℱ] with z he hz hf hT
    rw [he, hz, hf]
    by_cases hu : z.1 ≤ s
    · have hz' : z ∈ band0 s := ⟨⟨hT.1, hu⟩, mem_univ _⟩
      exact indicator_of_mem hz' _
    · have hz' : z ∉ band0 s := fun hb ↦ hu hb.1.2
      rw [indicator_of_notMem hz']
      change 0 = fractionalKernel α (s - z.1) * g z
      rw [tsub_eq_zero_of_le (le_of_not_ge hu), h₀, zero_mul]
  have hlocal := localItoMod_ae_eq_itoProcessCLM hB hBc hP hF le_rfl
  change localItoMod hB hP s =ᵐ[μ] itoProcessCLM hB s s (hF.toLp F) at hlocal
  rw [itoProcessCLM_terminal_eq, hto, itoIntegralCLM_extend hB hs ψ,
    extendCLM_apply, hExt] at hlocal
  exact hlocal

/-- At time `T`, the path integral of a jointly measurable fractional stochastic convolution
against the first-kind resolvent recovers the unweighted Itô integral. Each supplied slice
`X t` need only agree almost surely with its own local convolution, not simultaneously in time.
The square moment assumption is on the original loading. -/
theorem ae_integral_fractionalResolvent_eq_ito_of_localIto (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hα : 1 / 2 < α) (hα₁ : α < 1)
    (hg : Measurable[ℱ.predictable] g)
    (hM : ∀ s ∈ Ioc 0 T, ∫⁻ ω, ‖g (s, ω)‖ₑ ^ 2 ∂μ ≤ M)
    {X : ℝ≥0 → Ω → ℝ} (hXm : Measurable (Function.uncurry X))
    (hP : ∀ t ≤ T, PathwiseSquareIntegrable ℱ t fun s ω ↦ fractionalKernel α (t - s) * g (s, ω))
    (hX : ∀ t (ht : t ≤ T), X t =ᵐ[μ] localItoMod hB (hP t ht) t) :
    (fun ω ↦ ∫ u in Ioc 0 T, X (T - u) ω ∂fractionalResolventMeasure α) =ᵐ[μ]
      ItoIntegralCovariation.itoIsometry hB T
        ((memLp_loading_of_lintegral_sq_le hg hM).toLp g) := by
  let ν := (fractionalResolventMeasure α).restrict (Ioc 0 T)
  let : IsFiniteMeasure ν := isFiniteMeasure_fractionalResolventMeasure_Ioc hα₁ T
  let I := (ItoIntegralCovariation.itoIsometry hB T).toContinuousLinearMap
  let φ := volterraLoading (isVolterraKernel_fractionalKernel hα hα₁.le)
    (fractionalKernel_zero_of_lt_one hα₁) hg hM
  let χ (u : ℝ≥0) := I (φ u)
  let F (u : ℝ≥0) (ω : Ω) := X (T - u) ω
  have hχ : Integrable χ ν :=
    I.integrable_comp (integrableOn_volterraLoading_fractionalKernel hα hα₁ hg hM)
  have hFm : Measurable (Function.uncurry F) :=
    hXm.comp ((measurable_const.sub measurable_fst).prodMk measurable_snd)
  have hrep : ∀ᵐ u ∂ν, ⇑(χ u) =ᵐ[μ] F u := ae_of_all _ fun u ↦
    ((hX (T - u) tsub_le_self).trans
      (localItoMod_ae_eq_ito_volterraLoading hB hBc hα hα₁ hg hM u (hP (T - u) tsub_le_self))).symm
  have hj := StochasticFubini.jointIntegrable_of_integrable_lp χ hχ F hFm.aestronglyMeasurable hrep
  have hcoe := StochasticFubini.coeFn_integral_ae_eq χ hχ F hj hrep
  have he : (∫ u, χ u ∂ν) = I ((memLp_loading_of_lintegral_sq_le hg hM).toLp g) :=
    integral_ito_fractionalKernel_resolvent_of_lintegral_sq_le hB hα hα₁ hg hM
  rw [he] at hcoe
  exact hcoe.symm

/-- The resolvent identity for the stochastic convolution, simultaneously in time. Let
`1/2 < α < 1`, let `g` be predictable with bounded second moments on `(0, T]`, and let `X` have
continuous paths and agree, at each time `t ≤ T`, almost surely with the local Itô integral of
`K_α (t - ·) g`. Then almost surely, for every `t ≤ T`, the resolvent applied to `X` is the local
Itô integral of `g`. -/
theorem ae_forall_integral_fractionalResolvent_eq_localItoMod (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hα : 1 / 2 < α) (hα₁ : α < 1)
    (hg : Measurable[ℱ.predictable] g)
    (hM : ∀ s ∈ Ioc 0 T, ∫⁻ ω, ‖g (s, ω)‖ₑ ^ 2 ∂μ ≤ M)
    {X : ℝ≥0 → Ω → ℝ} (hXm : ∀ t, Measurable (X t)) (hXc : ∀ ω, Continuous fun t ↦ X t ω)
    (hg' : PathwiseSquareIntegrable ℱ T fun s ω ↦ g (s, ω))
    (hP : ∀ t ≤ T, PathwiseSquareIntegrable ℱ t fun s ω ↦ fractionalKernel α (t - s) * g (s, ω))
    (hX : ∀ t (ht : t ≤ T), X t =ᵐ[μ] localItoMod hB (hP t ht) t) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T,
      (∫ u in Ioc 0 t, X (t - u) ω ∂fractionalResolventMeasure α) = localItoMod hB hg' t ω := by
  have hJ : Measurable (Function.uncurry X) :=
    measurable_uncurry_of_continuous_of_measurable hXc hXm
  have hX0 : ∀ᵐ ω ∂μ, X 0 ω = 0 := by
    filter_upwards [hX 0 zero_le, localItoMod_zero_ae hB hBc (hP 0 zero_le)] with ω h1 h2
    exact h1.trans h2
  have hfix (t : ℝ≥0) (ht : t ≤ T) :
      (fun ω ↦ ∫ u in Ioc 0 t, X (t - u) ω ∂fractionalResolventMeasure α) =ᵐ[μ]
        localItoMod hB hg' t := by
    have hM' : ∀ s ∈ Ioc 0 t, ∫⁻ ω, ‖g (s, ω)‖ₑ ^ 2 ∂μ ≤ M := fun s hs ↦
      hM s (Ioc_subset_Ioc_right ht hs)
    have h1 := ae_integral_fractionalResolvent_eq_ito_of_localIto hB hBc hα hα₁ hg hM' hJ
      (fun s hs ↦ hP s (hs.trans ht)) (fun s hs ↦ hX s (hs.trans ht))
    have h2 := localItoMod_ae_eq_itoProcessCLM hB hBc (hg'.mono_horizon ht)
      (memLp_loading_of_lintegral_sq_le hg hM') le_rfl
    rw [itoProcessCLM_terminal_eq] at h2
    filter_upwards [h1, h2, localItoMod_eq_of_le_horizon hB hBc (hg'.mono_horizon ht) hg' ht]
      with ω e1 e2 e3
    exact e1.trans (e2.symm.trans (e3 t le_rfl))
  exact ae_forall_eq_fractionalResolvent_path hα₁
    (hX0.mono fun ω h ↦ ⟨(hXc ω).continuousOn, h⟩) (localItoMod_continuousOn hB hBc hg') hfix

/-- **The converse of the resolvent identity.** Let `1/2 < α < 1`, let `g` be predictable with
bounded second moments on `(0, T]`, and let `X` have continuous paths, vanish at time zero and have
bounded fourth moments on `[0, T]`. If for every `t ≤ T` the resolvent applied to `X` is almost
surely the Itô integral of `g`, then for every `t ≤ T`, almost surely, `X t` is the local Itô
integral of `K_α (t - ·) g`. -/
theorem ae_eq_localItoMod_of_integral_fractionalResolvent (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hα : 1 / 2 < α) (hα₁ : α < 1)
    (hg : Measurable[ℱ.predictable] g)
    (hM : ∀ s ∈ Ioc 0 T, ∫⁻ ω, ‖g (s, ω)‖ₑ ^ 2 ∂μ ≤ M)
    {X : ℝ≥0 → Ω → ℝ} (hXm : ∀ t, Measurable (X t)) (hXc : ∀ ω, Continuous fun t ↦ X t ω)
    (hX0 : X 0 =ᵐ[μ] 0) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (h4 : ∀ t ≤ T, ∫⁻ ω, ‖X t ω‖ₑ ^ (4 : ℝ) ∂μ ≤ C)
    (hg' : PathwiseSquareIntegrable ℱ T fun s ω ↦ g (s, ω))
    (hP : ∀ t ≤ T, PathwiseSquareIntegrable ℱ t fun s ω ↦ fractionalKernel α (t - s) * g (s, ω))
    (hres : ∀ t ≤ T,
      (fun ω ↦ ∫ u in Ioc 0 t, X (t - u) ω ∂fractionalResolventMeasure α) =ᵐ[μ]
        localItoMod hB hg' t) :
    ∀ t (ht : t ≤ T), X t =ᵐ[μ] localItoMod hB (hP t ht) t := by
  intro t₀ ht₀
  have hα0 : 0 < α := one_half_pos.trans hα
  have hJ : Measurable (Function.uncurry X) :=
    measurable_uncurry_of_continuous_of_measurable hXc hXm
  have hC' : C ^ (1 / 4 : ℝ) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hC
  have h4' (u : ℝ≥0) : eLpNorm (X (min u t₀)) 4 μ ≤ C ^ (1 / 4 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      (hXm _).aestronglyMeasurable]
    exact ENNReal.rpow_le_rpow (h4 _ ((min_le_right _ _).trans ht₀)) (by norm_num)
  have h2 (u : ℝ≥0) : MemLp (X (min u t₀)) 2 μ :=
    MemLp.mono_exponent (q := 4) ((h4' u).trans_lt hC'.lt_top) (by norm_num)
  let Xc (u : ℝ≥0) : Lp ℝ 2 μ := (h2 u).toLp (X (min u t₀))
  have hXae (u : ℝ≥0) (hu : u ≤ t₀) : ⇑(Xc u) =ᵐ[μ] X u :=
    (h2 u).coeFn_toLp.trans (Eventually.of_forall fun ω ↦ by rw [min_eq_left hu])
  have hXcc : Continuous Xc :=
    continuous_toLp_of_eLpNorm_le ENNReal.ofNat_ne_top (by norm_num)
      (fun ω ↦ (hXc ω).comp (continuous_id.min continuous_const)) hC' h4' h2
  let hK := isVolterraKernel_fractionalKernel hα hα₁.le
  have h₀ := fractionalKernel_zero_of_lt_one hα₁
  have hMt (s : ℝ≥0) (hs : s ≤ T) : ∀ r ∈ Ioc 0 s, ∫⁻ ω, ‖g (r, ω)‖ₑ ^ 2 ∂μ ≤ M := fun r hr ↦
    hM r (Ioc_subset_Ioc_right hs hr)
  -- the stochastic convolution in `L²`, on the horizon `t₀`
  let I (u : ℝ≥0) : Lp ℝ 2 μ := ItoIntegralCovariation.itoIsometry hB t₀
    (volterraLoading hK h₀ hg (hMt t₀ ht₀) (t₀ - u))
  have hIc : Continuous I :=
    (ItoIntegralCovariation.itoIsometry hB t₀).continuous.comp
      ((continuous_volterraLoading hK h₀ hg (hMt t₀ ht₀)).comp
        (continuous_const.sub continuous_id))
  have hI (u : ℝ≥0) (hu : u ≤ t₀) : ⇑(I u) =ᵐ[μ] localItoMod hB (hP u (hu.trans ht₀)) u := by
    have key (v : ℝ≥0) (hv : t₀ - v = u)
        (hPv : PathwiseSquareIntegrable ℱ (t₀ - v)
          fun s ω ↦ fractionalKernel α (t₀ - v - s) * g (s, ω)) :
        localItoMod hB hPv (t₀ - v) =ᵐ[μ] ItoIntegralCovariation.itoIsometry hB t₀
          (volterraLoading hK h₀ hg (hMt t₀ ht₀) v) :=
      localItoMod_ae_eq_ito_volterraLoading hB hBc hα hα₁ hg (hMt t₀ ht₀) v hPv
    have hv := tsub_tsub_cancel_of_le hu
    have hPv : PathwiseSquareIntegrable ℱ (t₀ - (t₀ - u))
        fun s ω ↦ fractionalKernel α (t₀ - (t₀ - u) - s) * g (s, ω) := by
      rw [hv]
      exact hP u (hu.trans ht₀)
    have h := key (t₀ - u) hv hPv
    have e : ∀ (a : ℝ≥0) (ha : a = u)
        (h₁ : PathwiseSquareIntegrable ℱ a fun s ω ↦ fractionalKernel α (a - s) * g (s, ω)),
        localItoMod hB h₁ a = localItoMod hB (hP u (hu.trans ht₀)) u := by
      intro a ha h₁
      subst ha
      rfl
    rw [e _ hv hPv] at h
    exact h.symm
  let R (u : ℝ≥0) : Lp ℝ 2 μ := Xc u - I u
  have hRc : Continuous R := hXcc.sub hIc
  -- the resolvent annihilates the difference
  have hzero (r : ℝ≥0) (hr : r ≤ t₀) :
      (∫ u in Ioc 0 r, R (r - u) ∂fractionalResolventMeasure α) = 0 := by
    let ν := (fractionalResolventMeasure α).restrict (Ioc 0 r)
    have : IsFiniteMeasure ν := isFiniteMeasure_fractionalResolventMeasure_Ioc hα₁ r
    have hint {Φ : ℝ≥0 → Lp ℝ 2 μ} (hΦ : Continuous Φ) : Integrable (fun u ↦ Φ (r - u)) ν := by
      obtain ⟨N, hN⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := r)).exists_bound_of_continuousOn
        hΦ.continuousOn
      exact .of_bound (hΦ.comp (continuous_const.sub continuous_id)).aestronglyMeasurable N
        (ae_of_all _ fun u ↦ hN _ ⟨zero_le, tsub_le_self⟩)
    have hrT := hr.trans ht₀
    let J := (ItoIntegralCovariation.itoIsometry hB r).toContinuousLinearMap
    let G := J ((memLp_loading_of_lintegral_sq_le hg (hMt r hrT)).toLp g)
    -- the convolution part
    have hIint : (∫ u, I (r - u) ∂ν) = G := by
      have he : (fun u ↦ I (r - u)) =ᵐ[ν]
          fun u ↦ J (volterraLoading hK h₀ hg (hMt r hrT) u) := by
        refine ae_of_all _ fun u ↦ Lp.ext ?_
        have hru : r - u ≤ r := tsub_le_self
        have hP' : PathwiseSquareIntegrable ℱ (r - u)
            fun s ω ↦ fractionalKernel α (r - u - s) * g (s, ω) := hP _ (hru.trans hrT)
        exact (hI _ (hru.trans hr)).trans
          (localItoMod_ae_eq_ito_volterraLoading hB hBc hα hα₁ hg (hMt r hrT) u hP')
      rw [integral_congr_ae he]
      exact integral_ito_fractionalKernel_resolvent_of_lintegral_sq_le hB hα hα₁ hg (hMt r hrT)
    -- the process part
    have hXint : (∫ u, Xc (r - u) ∂ν) = G := by
      let F (u : ℝ≥0) (ω : Ω) := X (r - u) ω
      have hχ := hint hXcc
      have hFm : Measurable (Function.uncurry F) :=
        hJ.comp ((measurable_const.sub measurable_fst).prodMk measurable_snd)
      have hrep : ∀ᵐ u ∂ν, ⇑(Xc (r - u)) =ᵐ[μ] F u := ae_of_all _ fun u ↦
        hXae _ (tsub_le_self.trans hr)
      have hj := StochasticFubini.jointIntegrable_of_integrable_lp _ hχ F
        hFm.aestronglyMeasurable hrep
      have hcoe := StochasticFubini.coeFn_integral_ae_eq _ hχ F hj hrep
      have h₁ := localItoMod_ae_eq_itoProcessCLM hB hBc (hg'.mono_horizon hrT)
        (memLp_loading_of_lintegral_sq_le hg (hMt r hrT)) le_rfl
      rw [itoProcessCLM_terminal_eq] at h₁
      refine Lp.ext (hcoe.trans ((hres r hrT).trans ?_))
      filter_upwards [h₁, localItoMod_eq_of_le_horizon hB hBc (hg'.mono_horizon hrT) hg' hrT]
        with ω e1 e2
      exact (e2 r le_rfl).symm.trans e1
    change (∫ u, Xc (r - u) - I (r - u) ∂ν) = 0
    rw [integral_sub (hint hXcc) (hint hIc), hXint, hIint, sub_self]
  -- hence so does it
  have h00 : R 0 = 0 := by
    have hX' : ⇑(Xc 0) =ᵐ[μ] 0 := (hXae 0 zero_le).trans hX0
    have hI' : ⇑(I 0) =ᵐ[μ] 0 :=
      (hI 0 zero_le).trans (localItoMod_zero_ae hB hBc (hP 0 zero_le))
    exact sub_eq_zero.2 (Lp.ext (hX'.trans hI'.symm))
  have hR0 : R t₀ = 0 :=
    eq_zero_of_integral_fractionalResolvent_eq_zero hα0 hα₁ hRc h00 hzero
  have hXI : Xc t₀ = I t₀ := sub_eq_zero.1 hR0
  refine (hXae t₀ le_rfl).symm.trans ?_
  rw [hXI]
  exact hI t₀ le_rfl

end MathFinLib.FilteredIto
