/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Probability.Analysis.ExponentialDiscount
public import MathFinLib.Probability.Brownian.Girsanov.NovikovIto
public import MathFinLib.Probability.Brownian.Ito.Filtered.ItoProcess
public import MathFinLib.Probability.Brownian.Ito.TimeMeasureIntegral
public import MathFinLib.Probability.Brownian.SDE.SquareRootDiffusion

/-!
# Moments of the square-root diffusion

Let `dV = κ (θ - V) dt + √V ∑ⱼ βⱼ dBʲ` on `[0, T]` from a constant `v₀`. The noise has mean zero, so
the mean of `V` solves `m' = κ (θ - m)`, whatever the sign of `κ`:

  `E V_t = θ + (v₀ - θ) e^{-κt}`,  `E ∫₀ᵗ V ds = θ t + (v₀ - θ) (1 - e^{-κt}) / κ` (`κ ≠ 0`).

The volatilities `βⱼ` do not occur in either. For one Brownian motion, `β = ξ ≠ 0`, `κ ≥ 0`,
`κ θ ≥ 0` and `v₀ ≥ 0`, the integral also has an exponential moment on every horizon:

  `E exp(½ (κ/ξ)² ∫₀ᵀ V ds) ≤ exp((κ/ξ²) (v₀ + κ θ T))`.

The stochastic exponential of `(κ/ξ) ∫ √V dB` has mean at most one, and the equation turns its
exponent into `(κ/ξ²) (V_T - v₀ - κ θ T) + ½ (κ/ξ)² ∫₀ᵀ V ds`, where `V_T ≥ 0`.

Throughout, the paths of the Brownian motions are continuous, and times are at most `T`.

## Main results

* `IsSquareRootDiffusion.isItoProcess`: the solution is an Itô process with square-integrable drift
  and integrands, for a square-integrable start.
* `IsSquareRootDiffusion.integral_eq`: the mean of `V_t`.
* `IsSquareRootDiffusion.integral_driftPath_eq_intervalIntegral`: the mean of `∫₀ᵗ V ds` as the
  integral of the mean, for every `κ`.
* `IsSquareRootDiffusion.integral_driftPath`: its closed form, for `κ ≠ 0`.
* `IsSquareRootDiffusion.integral_driftPath_lt`: at a fixed `κ θ ≥ 0`, from `v₀ > 0`
  and for `T > 0`, a smaller `κ` raises that mean.
* `IsSquareRootDiffusion.lintegral_exp_driftPath_le`: the exponential moment of `∫₀ᵀ V ds`, for one
  Brownian motion, `ξ ≠ 0` and `κ, κ θ, v₀ ≥ 0`.

## References

* [J. C. Cox, J. E. Ingersoll and S. A. Ross, *A theory of the term structure of interest
  rates*][CoxIngersollRoss1985]
* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  §3.5

## Tags

square-root diffusion, CIR process, Heston variance, integrated variance, mean reversion,
exponential moment, MSC 60H10, MSC 60J60
-/

@[expose] public section

noncomputable section

namespace MathFinLib.IsSquareRootDiffusion

open MeasureTheory ProbabilityTheory Set Filter Topology
open MathFinLib.AdaptedDrift MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto
open MathFinLib.ItoIntegralL2 (timeMeasure timeMeasure_Ioc)
open MathFinLib.ItoIsometryAdapted MathFinLib.ItoIntegralBrownian
open scoped NNReal ENNReal

variable {Ω J : Type*} [Fintype J] [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ} {hB : IsBrownianFamily B ℱ μ} {κ θ : ℝ} {β : J → ℝ}
  {T : ℝ≥0} {y : Ω → ℝ} {v₀ : ℝ} {V : ℝ≥0 → Ω → ℝ}

/-- A process whose square is at most `C (1 + V²)` has finite mean energy. -/
private theorem energy_lt_top (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (h : IsSquareRootDiffusion hB κ θ β T y V) (hy : MemLp y 2 μ) {f : ℝ≥0 → Ω → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ s ω, f s ω ^ 2 ≤ C * (1 + V s ω ^ 2)) :
    ∫⁻ ω, ∫⁻ s in Ioc 0 T, ENNReal.ofReal (f s ω ^ 2) ∂timeMeasure ∂μ < ∞ := by
  have h1 := (holderCoeff_squareRoot κ θ β T).lintegral_runningSup_sq_ne_top hBc h hy
  have h2 (ω : Ω) : ∫⁻ s in Ioc 0 T, ENNReal.ofReal (f s ω ^ 2) ∂timeMeasure
      ≤ ENNReal.ofReal C * (1 + runningSup (fun s ↦ V s ω) T ^ 2) * T := by
    refine (setLIntegral_mono measurable_const fun s hs ↦ ?_).trans_eq
      (by rw [setLIntegral_const, timeMeasure_Ioc, NNReal.coe_zero, sub_zero,
        ENNReal.ofReal_coe_nnreal])
    refine (ENNReal.ofReal_le_ofReal (hf s ω)).trans ?_
    rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_add zero_le_one (sq_nonneg _), ENNReal.ofReal_one,
      ← sq_abs, ENNReal.ofReal_pow (abs_nonneg _), ← Real.norm_eq_abs, ofReal_norm]
    gcongr
    exact enorm_le_runningSup (fun s ↦ V s ω) hs.2
  refine (lintegral_mono h2).trans_lt ?_
  rw [lintegral_mul_const' _ _ ENNReal.coe_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
  finiteness

/-- **The square-root diffusion is an Itô process with finite mean energy**, for a square-integrable
start: its drift `κ (θ - V)` and its integrands `βⱼ √V` are square-integrable in time and
probability. -/
theorem isItoProcess (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (h : IsSquareRootDiffusion hB κ θ β T y V) (hy : MemLp y 2 μ) :
    IsItoProcess hB T y (fun s ω ↦ κ * (θ - V s ω)) (fun j s ω ↦ β j * √(V s ω)) V where
  drift :=
    { measurable := measurable_const.mul (measurable_const.sub
        (h.isStronglyPredictable.mono ℱ.predictable_le_prod).measurable)
      adapted := fun s ↦ measurable_const.mul (measurable_const.sub
        (IsScalarSDESolution.adapted h s).measurable)
      integrableOn := fun ω t ↦ ItoIntegralL2.integrableOn_Ioc_of_continuousOn
        (continuous_const.mul (continuous_const.sub
          (IsScalarSDESolution.continuous h ω))).continuousOn
      lintegral_sq_lt_top := h.energy_lt_top hBc hy (C := 2 * κ ^ 2 * (1 + θ ^ 2)) (by positivity)
        fun s ω ↦ by
          nlinarith [sq_nonneg (κ * (θ + V s ω)), sq_nonneg (κ * (θ * V s ω)), sq_nonneg κ] }
  integrand j := IsSDESolution.diffusion h () j
  energy j := h.energy_lt_top hBc hy (sq_nonneg (β j)) fun s ω ↦ by
    rw [mul_pow, Real.sq_sqrt']
    exact mul_le_mul_of_nonneg_left
      (max_le (by nlinarith [sq_nonneg (V s ω - 1)]) (by positivity)) (sq_nonneg (β j))
  eq t ht := by
    filter_upwards [IsSDESolution.equation h] with ω hω
    exact hω t ht ()

/-- **The mean of the square-root diffusion** from a constant start:
`E V_t = θ + (v₀ - θ) e^{-κt}`, for every real `κ` and every volatility. -/
theorem integral_eq (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (h : IsSquareRootDiffusion hB κ θ β T (fun _ ↦ v₀) V) {t : ℝ≥0} (ht : t ≤ T) :
    ∫ ω, V t ω ∂μ = θ + (v₀ - θ) * Real.exp (-(κ * t)) := by
  have hI := h.isItoProcess hBc (memLp_const v₀)
  have hVi (s : ℝ≥0) (hs : s ≤ T) : Integrable (V s) μ :=
    (memLp_itoProcess hB hBc hI.integrand hI.energy hI.drift.measurable
      hI.drift.lintegral_sq_lt_top hs (hI.eq s hs)).integrable one_le_two
  -- the mean is continuous, by the integral equation
  have hdi : IntegrableOn (fun s ↦ ∫ ω, κ * (θ - V s ω) ∂μ) (Ioc 0 T) timeMeasure :=
    ((memLp_prod_of_energy_lt_top hI.drift.measurable.stronglyMeasurable
      hI.drift.lintegral_sq_lt_top).integrable one_le_two).integral_prod_left
  have hgc : Continuous fun x : ℝ ↦ ∫ ω, V (min x.toNNReal T) ω ∂μ :=
    ((continuousOn_const.add (continuousOn_setIntegral_Ioc hdi)).congr fun s hs ↦
      hI.integral_eq hBc hs.2).comp_continuous
      (continuous_real_toNNReal.min continuous_const) fun _ ↦ ⟨zero_le, min_le_right _ _⟩
  set g : ℝ → ℝ := fun x ↦ ∫ ω, V (min x.toNNReal T) ω ∂μ
  have hg (s : ℝ≥0) (hs : s ≤ T) : g s = ∫ ω, V s ω ∂μ := by
    simp only [g, Real.toNNReal_coe, min_eq_left hs]
  have hac : Continuous fun x ↦ κ * (θ - g x) := by fun_prop
  let m : ℝ → ℝ := fun x ↦ v₀ + ∫ u in (0 : ℝ)..x, κ * (θ - g u)
  have hm (s : ℝ≥0) (hs : s ≤ T) : ∫ ω, V s ω ∂μ = m s := by
    have h1 := ItoIntegralL2.setIntegral_timeMeasure_Ioc_eq_intervalIntegral (zero_le (a := s))
      fun x ↦ κ * (θ - g x)
    rw [hI.integral_eq hBc hs]
    simp only [m]
    rw [← NNReal.coe_zero, ← h1]
    refine congrArg (v₀ + ·) (setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_)
    have hu' := hu.2.trans hs
    rw [integral_const_mul, integral_sub (integrable_const _) (hVi u hu'), integral_const,
      probReal_univ, one_smul, hg u hu']
  have hd (x : ℝ) (hx : x ∈ uIcc 0 (t : ℝ)) :
      HasDerivAt (fun x ↦ Real.exp (κ * x) * (m x - θ)) 0 x := by
    rw [uIcc_of_le t.coe_nonneg] at hx
    have hx' : g x = m x := by
      lift x to ℝ≥0 using hx.1
      exact (hg x ((NNReal.coe_le_coe.1 hx.2).trans ht)).trans
        (hm x ((NNReal.coe_le_coe.1 hx.2).trans ht))
    have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp (κ * x)) (Real.exp (κ * x) * κ) x := by
      simpa using ((hasDerivAt_id x).const_mul κ).exp
    refine (h1.mul (((hac.integral_hasStrictDerivAt 0 x).hasDerivAt.const_add v₀).sub_const
      θ)).congr_deriv ?_
    linear_combination -(Real.exp (κ * x) * κ) * hx'
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd intervalIntegrable_const
  have h0 : m 0 = v₀ := by simp [m]
  simp only [intervalIntegral.integral_zero, mul_zero, Real.exp_zero, one_mul, h0] at he
  have hexp : Real.exp (-(κ * t)) * Real.exp (κ * t) = 1 := by rw [← Real.exp_add]; simp
  rw [hm t ht]
  linear_combination -Real.exp (-(κ * t)) * he - (m t - θ) * hexp

/-- The mean of `∫₀ᵗ V ds` is the integral of the mean, for every real `κ`. -/
theorem integral_driftPath_eq_intervalIntegral (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (h : IsSquareRootDiffusion hB κ θ β T (fun _ ↦ v₀) V) {t : ℝ≥0} (ht : t ≤ T) :
    ∫ ω, driftPath V t ω ∂μ = ∫ s in (0 : ℝ)..t, (θ + (v₀ - θ) * Real.exp (-(κ * s))) := by
  have hm := (h.isStronglyPredictable.mono ℱ.predictable_le_prod)
  have hp : Integrable (Function.uncurry V) ((timeMeasure.restrict (Ioc 0 t)).prod μ) :=
    ((memLp_prod_of_energy_lt_top hm (h.energy_lt_top hBc (memLp_const v₀) zero_le_one
      fun s ω ↦ by linarith)).integrable one_le_two).mono_measure
      (Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc_right ht) le_rfl) le_rfl)
  rw [← NNReal.coe_zero, ← ItoIntegralL2.setIntegral_timeMeasure_Ioc_eq_intervalIntegral zero_le]
  simp only [driftPath]
  rw [← integral_integral_swap hp]
  exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ h.integral_eq hBc (hs.2.trans ht)

/-- **The mean of the integral of the square-root diffusion** from a constant start:
`E ∫₀ᵗ V ds = θ t + (v₀ - θ) (1 - e^{-κt}) / κ` for `κ ≠ 0`. -/
theorem integral_driftPath (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (h : IsSquareRootDiffusion hB κ θ β T (fun _ ↦ v₀) V) (hκ : κ ≠ 0) {t : ℝ≥0} (ht : t ≤ T) :
    ∫ ω, driftPath V t ω ∂μ = θ * t + (v₀ - θ) * ((1 - Real.exp (-(κ * t))) / κ) := by
  rw [h.integral_driftPath_eq_intervalIntegral hBc ht, intervalIntegral.integral_add
    intervalIntegrable_const ((by fun_prop : Continuous fun s : ℝ ↦
      (v₀ - θ) * Real.exp (-(κ * s))).intervalIntegrable _ _), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, intervalIntegral_exp_neg_mul hκ, sub_zero, smul_eq_mul,
    mul_comm]

/-- **A slower reversion raises the mean of the integral, at a fixed `κ θ`.** Let `V` and `V'` be
square-root diffusions from one start `v₀ > 0`, each with its own law and drivers, with
`κ' θ' = κ θ ≥ 0` and `κ' < κ`. Then `E ∫₀ᵀ V ds < E' ∫₀ᵀ V' ds` for `T > 0`. -/
theorem integral_driftPath_lt (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (h : IsSquareRootDiffusion hB κ θ β T (fun _ ↦ v₀) V)
    {Ω' J' : Type*} [Fintype J'] [MeasurableSpace Ω'] {ν : Measure Ω'} [IsProbabilityMeasure ν]
    {𝒢 : Filtration ℝ≥0 ‹MeasurableSpace Ω'›} {B' : J' → ℝ≥0 → Ω' → ℝ}
    {hB' : IsBrownianFamily B' 𝒢 ν} {κ' θ' : ℝ} {β' : J' → ℝ} {V' : ℝ≥0 → Ω' → ℝ}
    (hBc' : ∀ j ω, Continuous fun t ↦ B' j t ω)
    (h' : IsSquareRootDiffusion hB' κ' θ' β' T (fun _ ↦ v₀) V') (hT : 0 < T) (hv₀ : 0 < v₀)
    (hκθ : 0 ≤ κ * θ) (he : κ' * θ' = κ * θ) (hκ : κ' < κ) :
    ∫ ω, driftPath V T ω ∂μ < ∫ ω, driftPath V' T ω ∂ν := by
  rw [h.integral_driftPath_eq_intervalIntegral hBc le_rfl,
    h'.integral_driftPath_eq_intervalIntegral hBc' le_rfl]
  -- `θ (1 - e^{-κx}) = κ θ ∫₀ˣ e^{-κs} ds`, which falls in `κ` at a fixed `κ θ`
  have hk (k l x : ℝ) : l + (v₀ - l) * Real.exp (-(k * x))
      = v₀ * Real.exp (-(k * x)) + k * l * ∫ s in (0 : ℝ)..x, Real.exp (-(k * s)) := by
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · rw [intervalIntegral_exp_neg_mul hk]
      field_simp
      ring
  have hlt (x : ℝ) (hx : 0 < x) :
      θ + (v₀ - θ) * Real.exp (-(κ * x)) < θ' + (v₀ - θ') * Real.exp (-(κ' * x)) := by
    rw [hk κ θ x, hk κ' θ' x, he]
    refine add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (by nlinarith)) hv₀)
      (mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on hx.le
        ((by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-(κ * s))).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-(κ' * s))).intervalIntegrable _ _)
        fun s hs ↦ Real.exp_le_exp.2 (by nlinarith [hs.1])) hκθ)
  have hT' : (0 : ℝ) < T := NNReal.coe_pos.2 hT
  exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hT'
    (by fun_prop) (by fun_prop) (fun x hx ↦ (hlt x hx.1).le)
    ⟨T, right_mem_Icc.2 hT'.le, hlt T hT'⟩

/-- The integral of the drift along a path: `∫₀ᵗ κ (θ - V) ds = κ θ t - κ ∫₀ᵗ V ds`. -/
private theorem setIntegral_drift (h : IsSquareRootDiffusion hB κ θ β T y V) (t : ℝ≥0) (ω : Ω) :
    ∫ s in Ioc 0 t, κ * (θ - V s ω) ∂timeMeasure = κ * θ * t - κ * driftPath V t ω := by
  rw [driftPath, integral_const_mul, integral_sub (integrableOn_const (by simp [timeMeasure_Ioc]))
    (IsScalarSDESolution.integrableOn h t ω), setIntegral_const]
  simp only [Measure.real, timeMeasure_Ioc, NNReal.coe_zero, sub_zero, ENNReal.toReal_ofReal,
    NNReal.coe_nonneg, smul_eq_mul]
  ring

/-- The stochastic exponential of an integrand in `L²(dt ⊗ P)` has mean at most one. -/
private theorem lintegral_exp_itoIntegral_le_one {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownian W ℱ μ) {σ : ℝ≥0 → Ω → ℝ} (hσ : IsStronglyPredictable ℱ σ)
    (hL : MemLp (Function.uncurry σ) 2 (trimMeasureT (μ := μ) T ℱ)) (c : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (c * -(itoIntegralCLM hW T (hL.toLp _) ω)
      - c ^ 2 / 2 * ∫ s in Ioc 0 T, σ s ω ^ 2 ∂timeMeasure)) ∂μ ≤ 1 := by
  obtain ⟨ns, -, h1, h2⟩ := exists_subseq_ae_tendsto_clip hW T hσ (hL.toLp _) hL.coeFn_toLp
  exact lintegral_limit_le_one (fun _ ↦ (Lp.stronglyMeasurable _).measurable.neg)
    (fun k ↦ measurable_integral_sq (stronglyMeasurable_uncurry_of_predictable
      (clip_isStronglyPredictable hσ (ns k))) T)
    (fun k ↦ lintegral_exp_scaled_eq_one hW T (clip_isStronglyPredictable hσ (ns k))
      (abs_clip_le (ns k) σ)) (h1.mono fun _ h ↦ h.neg) h2 c

/-- **The exponential moment of the integral of the square-root diffusion.** Let
`dV = κ (θ - V) dt + ξ √V dB` on `[0, T]` from `v₀ ≥ 0`, with `κ ≥ 0`, `κ θ ≥ 0` and `ξ ≠ 0`. Then
`E exp(½ (κ/ξ)² ∫₀ᵀ V ds) ≤ exp((κ/ξ²) (v₀ + κ θ T))`, for every horizon `T`. -/
theorem lintegral_exp_driftPath_le {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownian W ℱ μ) {ξ : ℝ}
    (hWc : ∀ ω, Continuous fun t ↦ W t ω) (hκ : 0 ≤ κ) (hκθ : 0 ≤ κ * θ) (hξ : ξ ≠ 0)
    (hv₀ : 0 ≤ v₀)
    (h : IsSquareRootDiffusion (.singleton hW) κ θ (fun _ : Unit ↦ ξ) T (fun _ ↦ v₀) V) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (2⁻¹ * (κ / ξ) ^ 2 * driftPath V T ω)) ∂μ
      ≤ ENNReal.ofReal (Real.exp (κ / ξ ^ 2 * (v₀ + κ * θ * T))) := by
  have hI := h.isItoProcess (fun _ ↦ hWc) (memLp_const v₀)
  have hp := (hI.integrand ()).predictable
  have hL := memLp_trimMeasureT_of_energy_lt_top hp (hI.energy ())
  refine (lintegral_mono_ae (g := fun ω ↦ ENNReal.ofReal (Real.exp (κ / ξ ^ 2 * (v₀ + κ * θ * T)))
    * ENNReal.ofReal (Real.exp (-(κ / ξ ^ 2) * -(itoIntegralCLM hW T (hL.toLp _) ω)
      - (-(κ / ξ ^ 2)) ^ 2 / 2 * ∫ s in Ioc 0 T, (ξ * √(V s ω)) ^ 2 ∂timeMeasure))) ?_).trans ?_
  · filter_upwards [hI.eq T le_rfl, localItoMod_ae_eq_itoProcessCLM hW hWc (hI.integrand ()) hL
      le_rfl, h.ae_forall_nonneg (fun _ ↦ hWc) hκθ (ae_of_all _ fun _ ↦ hv₀)] with ω e1 e2 e3
    rw [itoProcessCLM_terminal_eq] at e2
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have e4 : ∫ s in Ioc 0 T, (ξ * √(V s ω)) ^ 2 ∂timeMeasure = ξ ^ 2 * driftPath V T ω := by
      rw [driftPath, ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
        simp only [mul_pow, Real.sq_sqrt (e3 s hs.2)]
    simp only [Finset.univ_unique, Finset.sum_singleton] at e1
    have e6 : (itoIntegralCLM hW T (hL.toLp _) : Ω → ℝ) ω
        = V T ω - v₀ - κ * θ * T + κ * driftPath V T ω := by
      have e1' : V T ω = v₀ + (κ * θ * T - κ * driftPath V T ω)
        + localItoMod hW (hI.integrand ()) T ω := by rw [← h.setIntegral_drift]; exact e1
      linarith
    rw [e4, e6]
    have h1 : 0 ≤ κ / ξ ^ 2 * V T ω := mul_nonneg (by positivity) (e3 T le_rfl)
    have h2 : κ / ξ ^ 2 * (v₀ + κ * θ * T) + (-(κ / ξ ^ 2) * -(V T ω - v₀ - κ * θ * T
        + κ * driftPath V T ω) - (-(κ / ξ ^ 2)) ^ 2 / 2 * (ξ ^ 2 * driftPath V T ω))
        = 2⁻¹ * (κ / ξ) ^ 2 * driftPath V T ω + κ / ξ ^ 2 * V T ω := by
      field_simp
      ring
    linarith
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_of_le_one_right' (lintegral_exp_itoIntegral_le_one hW hp hL _)

end MathFinLib.IsSquareRootDiffusion
