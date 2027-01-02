/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, Yang Ye
-/
module

public import MathFinLib.Probability.Brownian.SDE.OUHermite
public import MathFinLib.Models.Rates.VasicekOUSemigroup
public import MathFinLib.Probability.Brownian.SDE.OUHermiteExpansion
public import MathFinLib.Probability.Brownian.Wiener.WienerIntegralIndep

/-!
# The OU Hermite modes decay at their eigenvalues under the Vasicek law

`Probability/Brownian/SDE/OUSpectral.lean` proves, as polynomial algebra, that the scaled Hermite
polynomials `q_n(x) = He_n(x/s)` are eigenfunctions of the OU generator
`L p = −κx·p' + (σ²/2)·p''` at the stationary scale `2κs² = σ²`, with eigenvalue `−nκ`
(`ouGen_scaledHermite`); no process appears there. The semigroup statement that the eigenvalue
predicts is `𝔼[q_n(X_T)] = e^{−nκT}·q_n(x₀)` for the OU process `X` started at `x₀`.

This file checks that statement against the library's OU process: the centred Vasicek short rate
`X_T = r_T − θ`, with `r_T` in the Wiener representation whose Gaussian law
`N(vasicekSDEMean, vasicekSDEVariance)` is derived in `vasicekShortRate_hasLaw_gaussian`
(`Models/Rates/VasicekSDEGaussian.lean`), started at `x₀ = r₀ − θ`. For every degree `n`, the
expectation of `q_n(r_T − θ)` is `e^{−nκT}·q_n(r₀ − θ)`. The variance `s²(1 − e^{−2κT})` supplies
exactly the stationary scaling in `integral_hermiteReal_affine`. This argument uses
the transition law directly. It does not identify the domain of the infinitesimal generator.

When the starting rate is drawn from the stationary law `N(θ, s²)`, independently of the Brownian
motion, the rate at `T` has that law again, and the Hermite expansion of
`Probability/Brownian/SDE/OUHermiteExpansion.lean` gives the covariance of `f(r₀ − θ)` with
`f(r_T − θ)` for a square-integrable `f`.

## Main results

* `integral_scaledHermite_vasicekShortRate` — `𝔼[q_n(r_T − θ)] = e^{−nκT}·q_n(r₀ − θ)` for
  every `n`, `κ > 0`, `s ≠ 0`, `2κs² = σ²`.
* `hasLaw_vasicekShortRate_stationary` — a rate started from `N(θ, s²)`, independently of the
  Brownian motion, has the law `N(θ, s²)` at `T`.
* `hasSum_autocovariance_vasicekShortRate` — for the rate started from its stationary law,
  `Cov(f(r₀ − θ), f(r_T − θ)) = ∑_{n ≥ 1} e^{−nκT} c_n(f)²`, with `c_n` the Hermite coefficients.
* `autocovariance_vasicekShortRate_mem_Icc` — that covariance lies between `0` and
  `e^{−κT} Var(f(r₀ − θ))`.

## References

* [G. A. Pavliotis, *Stochastic Processes and Applications*][Pavliotis2014], §4.4
* [O. Vasicek, *An equilibrium characterization of the term structure*][Vasicek1977]
* [S. Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], ch. 14, §14.5

## Tags

Ornstein–Uhlenbeck, Hermite polynomials, Vasicek model, generator eigenfunctions, mean reversion,
stationary law, autocovariance,
MSC 91G30, MSC 60J60, JEL E43
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Polynomial OUSpectral
open scoped NNReal
open WienerIntegralL2

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ}

/-- The diffusion part `σ ∫₀ᵀ e^{−κ(T−u)} dB_u` of the Vasicek short rate has law
`N(0, vasicekSDEVariance σ κ T)`: `vasicekShortRate_hasLaw_gaussian` shifted by its mean. -/
private theorem vasicekNoise_hasLaw (hB : IsPreBrownianReal B μ) (σ : ℝ) {κ : ℝ} (hκ : 0 < κ)
    (T : ℝ≥0) :
    HasLaw (fun ω ↦ σ * wienerIntegralLp B hB T (ouKernelLp κ T) ω)
      (gaussianReal 0 (vasicekSDEVariance σ κ T).toNNReal) μ := by
  have h := gaussianReal_sub_const (vasicekShortRate_hasLaw_gaussian hB 0 0 σ hκ.ne' T)
    (vasicekSDEMean 0 0 κ T)
  rw [sub_self] at h
  convert h using 1
  funext ω
  ring

/-- **The OU Hermite modes decay at their eigenvalues under the Vasicek law**. For the
Vasicek short rate `r_T` started at `r₀`, in its Wiener representation, and the stationary scale
`s` (`2κs² = σ²`, `s ≠ 0`), the scaled Hermite mode `q_n(x) = He_n(x/s)` of the centred rate
satisfies `𝔼[q_n(r_T − θ)] = e^{−nκT}·q_n(r₀ − θ)` for every `n`: the semigroup form of the
eigenidentity `ouGen κ σ q_n = −nκ·q_n` (`ouGen_scaledHermite`). -/
theorem integral_scaledHermite_vasicekShortRate (hB : IsPreBrownianReal B μ) (r₀ θ σ : ℝ)
    {κ : ℝ} (hκ : 0 < κ) (T : ℝ≥0) {s : ℝ} (hs : s ≠ 0) (h : 2 * κ * s ^ 2 = σ ^ 2) (n : ℕ) :
    ∫ ω, (scaledHermite s n).eval
        (vasicekSDEMean r₀ θ κ T + σ * wienerIntegralLp B hB T (ouKernelLp κ T) ω - θ)
        ∂μ
      = Real.exp (-(n * κ * T)) * (scaledHermite s n).eval (r₀ - θ) := by
  have hcomp := (vasicekNoise_hasLaw hB σ hκ T).integral_comp
    (f := fun x ↦ (scaledHermite s n).eval (vasicekSDEMean r₀ θ κ T - θ + x))
    (by fun_prop : Continuous fun x : ℝ ↦
      (scaledHermite s n).eval (vasicekSDEMean r₀ θ κ T - θ + x)).aestronglyMeasurable
  simp only [Function.comp_def] at hcomp
  simp only [add_sub_right_comm _ _ θ]
  rw [hcomp]
  have hc : vasicekSDEMean r₀ θ κ T - θ = (r₀ - θ) * Real.exp (-(κ * T)) := by
    unfold vasicekSDEMean
    ring
  have hκ0 : κ ≠ 0 := hκ.ne'
  have hV : ((vasicekSDEVariance σ κ T).toNNReal : ℝ) = s ^ 2 * (1 - Real.exp (-(2 * κ * T))) := by
    rw [Real.coe_toNNReal _ (vasicekSDEVariance_nonneg σ _ T.coe_nonneg), vasicekSDEVariance, ← h]
    field_simp
  have hE : Real.exp (-(2 * κ * T)) = Real.exp (-(κ * T)) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hE] at hV
  have hv : ((vasicekSDEVariance σ κ T).toNNReal : ℝ) * (s⁻¹) ^ 2 =
      1 - Real.exp (-(κ * T)) ^ 2 := by
    rw [hV]
    field_simp
  have he : Real.exp (-(n * κ * T)) = Real.exp (-(κ * T)) ^ n := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  simp only [scaledHermite_eval, hc, he]
  have harg : ∀ x : ℝ, ((r₀ - θ) * Real.exp (-(κ * T)) + x) / s =
      Real.exp (-(κ * T)) * ((r₀ - θ) / s) + s⁻¹ * x := fun x ↦ by ring
  simp_rw [harg]
  exact integral_hermiteReal_affine _ _ _ _ hv n

/-! ### The rate started from its stationary law -/

section Stationary

open OUSemigroup

variable {κ σ θ : ℝ} {s : ℝ≥0} {r₀ : Ω → ℝ}

/-- The laws of the centred start and of the noise, and their independence, for `κ > 0` and a start
`r₀ ~ N(θ, s²)` independent of the Brownian motion, whose coordinates are measurable. -/
private theorem stationary_start (hB : IsMeasurablePathPreBrownian B μ)
    (hκ : 0 < κ) (T : ℝ≥0) (hr₀ : HasLaw r₀ (gaussianReal θ (s ^ 2)) μ)
    (hind : IndepFun r₀ (fun ω u ↦ B u ω) μ) :
    HasLaw (fun ω ↦ r₀ ω - θ) (gaussianReal 0 (s ^ 2)) μ ∧
      HasLaw (fun ω ↦ σ * wienerIntegralLp B hB.toIsPreBrownianReal T (ouKernelLp κ T) ω)
        (gaussianReal 0 (ouVar σ κ T).toNNReal) μ ∧
      IndepFun (fun ω ↦ r₀ ω - θ) (fun ω ↦ σ * wienerIntegralLp B hB.toIsPreBrownianReal T
        (ouKernelLp κ T) ω) μ := by
  refine ⟨by simpa using gaussianReal_sub_const hr₀ θ,
    ouVar_eq_vasicekSDEVariance σ κ T ▸ vasicekNoise_hasLaw hB.toIsPreBrownianReal σ hκ T, ?_⟩
  obtain ⟨p, hpm, hpe⟩ :=
    aestronglyMeasurable_wienerIntegral_processSigma hB T (ouKernelLp κ T)
  obtain ⟨q, hqm, hqc⟩ := hpm.exists_eq_measurable_comp
  refine (hind.comp (measurable_id.sub_const θ) (hqm.measurable.const_mul σ)).congr .rfl ?_
  filter_upwards [hpe] with ω hω
  simp [hω, hqc]

private theorem centred_rate_eq (r₀ w : ℝ) (θ κ T : ℝ) :
    vasicekSDEMean r₀ θ κ T + w - θ = Real.exp (-(κ * T)) * (r₀ - θ) + w := by
  unfold vasicekSDEMean
  ring

/-- **The stationary law of the Vasicek short rate**: if the starting rate has the law `N(θ, s²)`
and is independent of the Brownian motion, the rate at `T` has the law `N(θ, s²)`, for `κ > 0` and
`2κs² = σ²`. The coordinates of the motion are assumed measurable. -/
theorem hasLaw_vasicekShortRate_stationary (hB : IsMeasurablePathPreBrownian B μ)
    (hκ : 0 < κ) (h : 2 * κ * s ^ 2 = σ ^ 2) (T : ℝ≥0)
    (hr₀ : HasLaw r₀ (gaussianReal θ (s ^ 2)) μ) (hind : IndepFun r₀ (fun ω u ↦ B u ω) μ) :
    HasLaw (fun ω ↦ vasicekSDEMean (r₀ ω) θ κ T
        + σ * wienerIntegralLp B hB.toIsPreBrownianReal T (ouKernelLp κ T) ω)
        (gaussianReal θ (s ^ 2)) μ := by
  obtain ⟨hX, hW, hXW⟩ := stationary_start (σ := σ) hB hκ T hr₀ hind
  have := gaussianReal_add_const (hasLaw_stationary_step hκ h T.coe_nonneg hX hW hXW) θ
  rw [zero_add] at this
  convert this using 1
  funext ω
  rw [← centred_rate_eq]
  ring

/-- **The autocovariance of a function of the stationary Vasicek rate**:
`Cov(f(r₀ − θ), f(r_T − θ)) = ∑_{n ≥ 1} e^{−nκT} c_n(f)²`, where `c_n(f)` is the coefficient of `f`
on the normalised Hermite polynomial `He_n(x/s)/√n!` under `N(0, s²)`. Here `r₀ ~ N(θ, s²)` is
independent of the Brownian motion, whose coordinates are measurable, `f` is in `L²(N(0, s²))`,
`κ > 0`, `s ≠ 0` and `2κs² = σ²`. -/
theorem hasSum_autocovariance_vasicekShortRate (hB : IsMeasurablePathPreBrownian B μ)
    (hκ : 0 < κ) (hs : s ≠ 0) (h : 2 * κ * s ^ 2 = σ ^ 2) (T : ℝ≥0)
    (hr₀ : HasLaw r₀ (gaussianReal θ (s ^ 2)) μ) (hind : IndepFun r₀ (fun ω u ↦ B u ω) μ)
    {f : ℝ → ℝ} (hf : MemLp f 2 (gaussianReal 0 (s ^ 2))) :
    HasSum (fun n : ℕ ↦ Real.exp (-((n + 1) * κ * T)) * hermiteCoeff s f (n + 1) ^ 2)
      cov[fun ω ↦ f (r₀ ω - θ), fun ω ↦ f (vasicekSDEMean (r₀ ω) θ κ T
        + σ * wienerIntegralLp B hB.toIsPreBrownianReal T (ouKernelLp κ T) ω - θ); μ] := by
  obtain ⟨hX, hW, hXW⟩ := stationary_start (σ := σ) hB hκ T hr₀ hind
  simp only [centred_rate_eq, sq]
  exact hasSum_covariance_stationary hκ hs h T.coe_nonneg hf hf hX hW hXW

/-- **No function of the stationary Vasicek rate is remembered longer than the rate**:
`0 ≤ Cov(f(r₀ − θ), f(r_T − θ)) ≤ e^{−κT} Var(f(r₀ − θ))`, with `r₀ ~ N(θ, s²)` independent of the
Brownian motion, whose coordinates are measurable, `f` in `L²(N(0, s²))`, `κ > 0`, `s ≠ 0` and
`2κs² = σ²`. -/
theorem autocovariance_vasicekShortRate_mem_Icc (hB : IsMeasurablePathPreBrownian B μ)
    (hκ : 0 < κ) (hs : s ≠ 0) (h : 2 * κ * s ^ 2 = σ ^ 2) (T : ℝ≥0)
    (hr₀ : HasLaw r₀ (gaussianReal θ (s ^ 2)) μ) (hind : IndepFun r₀ (fun ω u ↦ B u ω) μ)
    {f : ℝ → ℝ} (hf : MemLp f 2 (gaussianReal 0 (s ^ 2))) :
    cov[fun ω ↦ f (r₀ ω - θ), fun ω ↦ f (vasicekSDEMean (r₀ ω) θ κ T
        + σ * wienerIntegralLp B hB.toIsPreBrownianReal T (ouKernelLp κ T) ω - θ); μ]
      ∈ Set.Icc 0 (Real.exp (-(κ * T)) * Var[fun ω ↦ f (r₀ ω - θ); μ]) := by
  have hsum := hasSum_autocovariance_vasicekShortRate hB hκ hs h T hr₀ hind hf
  have hX := (stationary_start (σ := σ) hB hκ T hr₀ hind).1
  refine ⟨hsum.nonneg fun n ↦ by positivity, ?_⟩
  have hvar := (hasSum_covariance hs hf hf).mul_left (Real.exp (-(κ * T)))
  have hfm := hf.aestronglyMeasurable.aemeasurable
  rw [← hX.covariance_fun_comp hfm hfm,
    covariance_self ((hX.map_eq ▸ hfm).comp_aemeasurable hX.aemeasurable)] at hvar
  refine hasSum_le (fun n ↦ ?_) hsum hvar
  rw [← sq]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (sq_nonneg _)
  have : 0 ≤ n * (κ * (T : ℝ)) := by positivity
  linarith

end Stationary

end MathFinLib
