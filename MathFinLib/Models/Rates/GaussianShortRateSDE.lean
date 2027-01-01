/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye, Raphael Coelho, Huishu Xue
-/
module

public import MathFinLib.Models.Rates.AffineShortRate
public import MathFinLib.Models.Rates.AffineTermStructurePDE
public import MathFinLib.Models.Rates.HoLeeBondPrice
public import MathFinLib.Models.Rates.HullWhiteBond
public import MathFinLib.Probability.Brownian.BrownianDoobMaximal
public import MathFinLib.Probability.Brownian.Wiener.ExponentialWienerIntegral

/-!
# The Gaussian short rate and its bond price as processes

The Gaussian short rate `dr = (θ(t) − κ r) dt + σ dB` with a continuous forcing `θ` has an explicit
solution on every continuous path of the Brownian motion,

  `r_t = α(t) + e^{−κt} X_t`,  `X_t = ∫₀ᵗ σ e^{κs} dB_s`,

with `α` the deterministic part `HullWhite.deterministic θ κ r₀` and `X` the Wiener integral by
parts `WienerByParts.expWienerIntegral`. This is `gaussRatePath`. It covers Hull–White (`κ > 0`),
Vasicek (`θ ≡ κ·θ_v`) and Ho–Lee (`κ = 0`).

The equation holds on each path as an integral equation, so `gaussRatePath` is a solution of the
stochastic differential equation, and by the Lipschitz theorem it is the only one. The other modules
on Gaussian rates define the short rate at a fixed time, and the integrated rate up to a fixed time,
as Wiener integrals of deterministic kernels. Here both are identified: at each time those random
variables are the value of the solution and its integral over `[0, T]`, almost surely.

The solution is a short rate of the affine model `AffineShortRate.hullWhite θ κ σ`, so its bond
price with the discount factor `exp(−∫₀ᵗ r_s ds)` is the exponential of the bond loadings, on any
filtration for which `B` is a Brownian motion. The integrable variable that the general theorem asks
for exists because the maximum of `|B|` over `[0, T]` has all exponential moments. In closed form,
at the current short rate, the price is
`HullWhite.bondFormula` for `κ ≠ 0`, with Vasicek as the constant forcing, and the Ho–Lee price for
`κ = 0`. For `κ ≠ 0` Itô's formula for the exponential of an affine function
(`HasItoDifferential.exp_affine`) gives the equation of that formula along the solution,

  `dP = r P dt − B(T − t) σ P dB`.

## Main definitions

* `gaussRatePath θ κ σ r₀ B`: the short rate `α(t) + e^{−κt} X_t` on the paths of `B`.

## Main results

* `gaussRatePath_eq_add_integral`: `r_t = r₀ + ∫₀ᵗ (θ(s) − κ r_s) ds + σ (B_t − B_0)` on every
  continuous path of `B`.
* `isScalarSDESolution_gaussRatePath`, `ae_forall_eq_gaussRatePath`: the short rate solves its
  stochastic differential equation, and every solution agrees with it.
* `shortRate_ae_eq_gaussRatePath`, `hasLaw_gaussRatePath`: at a fixed time it is
  `HullWhite.shortRate`, with a normal law.
* `setIntegral_gaussRatePath_ae_eq_integratedRate`,
  `setIntegral_gaussRatePath_ae_eq_bondRate`: its integral over `[0, T]` is
  `HullWhite.integratedRate` for `κ > 0`, and `HoLee.bondRate` for `κ = 0`.
* `hasDerivAt_hullWhiteLoadings`, `hasDerivAt_hoLeeLoading`: the closed-form loadings solve the
  Riccati equations at every real `t`, for `κ ≠ 0` and for `κ = 0`.
* `isBondLoading_hullWhite`, `isBondLoading_hoLee`: they are the bond loadings of the affine model.
* `hoLee_bondA_shift_mul_exp`: the Ho–Lee price is the exponential of an affine function of the
  rate.
* `hullWhite_bondFormula_solves_pde`, `hoLee_bondFormula_solves_pde`: the bond prices solve the
  term-structure equation with the time-dependent forcing.
* `isSolution_gaussRatePath`, `bondPrice_gaussRatePath_eq_exp`: the solution is an affine short
  rate, and its bond price is the exponential of the loadings, for every `κ`.
* `bondPrice_gaussRatePath_of_ne_zero`, `bondPrice_gaussRatePath_vasicek`,
  `bondPrice_gaussRatePath_hoLee`: the closed forms on any Brownian filtration.
* `hasItoDifferential_bondFormula`, `hasItoDifferential_vasicekBondFormula`: the stochastic
  differential of the bond price, for `κ ≠ 0`.

## References

* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], ch. 31, §31.3, eq. (31.11)
  (the bond price process of the Vasicek model)
* [S. Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], ch. 8, eq. (8.1)
  (the bond price process with drift `r`), and §8.3 (the short-rate diffusion)
* [O. Vasicek, *An equilibrium characterization of the term structure*][Vasicek1977], §5, p. 185
  (the Ornstein–Uhlenbeck short rate)
* [D. Brigo and F. Mercurio, *Interest Rate Models --- Theory and Practice*][BrigoMercurio2006],
  §3.2.4 (affine term-structure models) and §3.3 (the Hull–White extended Vasicek model)

## Tags

Gaussian short rate, Vasicek model, Hull–White model, Ho–Lee model, short-rate SDE, bond-price SDE,
integrated short rate, Itô formula, MSC 91G30, MSC 60H10, JEL E43
-/

@[expose] public section

namespace MathFinLib.Rates

open MeasureTheory ProbabilityTheory Set
open MathFinLib.AdaptedDrift (driftPath)
open MathFinLib.FilteredIto
open MathFinLib.ItoIntegralL2 (timeMeasure
  setIntegral_timeMeasure_Ioc_eq_intervalIntegral)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open MathFinLib.WienerByParts
open scoped NNReal

variable {Ω : Type*} {B : ℝ≥0 → Ω → ℝ} {θ : ℝ → ℝ} {ω : Ω}

/-- **The Gaussian short rate on each path**: `r_t = α(t) + e^{−κt} X_t`, where
`α = HullWhite.deterministic θ κ r₀` solves `α' = θ − κ α` from `r₀` and `X_t = ∫₀ᵗ σ e^{κs} dB_s`
is the Wiener integral by parts. For `κ = 0` it is the Ho–Lee rate `r₀ + ∫₀ᵗ θ + σ (B_t − B_0)`. -/
noncomputable def gaussRatePath (θ : ℝ → ℝ) (κ σ r₀ : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  HullWhite.deterministic θ κ r₀ t + Real.exp (-(κ * t)) * expWienerIntegral κ σ B t ω

/-! ### The equation on each path -/

theorem continuous_gaussRatePath (hθ : Continuous θ) (κ σ r₀ : ℝ)
    (hc : Continuous fun t ↦ B t ω) : Continuous fun t ↦ gaussRatePath θ κ σ r₀ B t ω :=
  ((HullWhite.continuous_deterministic θ hθ κ r₀).comp NNReal.continuous_coe).add
    ((by fun_prop : Continuous fun t : ℝ≥0 ↦ Real.exp (-(κ * t))).mul
      (continuous_expWienerIntegral κ σ hc))

private lemma continuous_noise (κ σ : ℝ) (hc : Continuous fun t ↦ B t ω) :
    Continuous fun x : ℝ ↦ Real.exp (-(κ * x)) * expWienerIntegral κ σ B x.toNNReal ω :=
  (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-(κ * x))).mul
    ((continuous_expWienerIntegral κ σ hc).comp continuous_real_toNNReal)

/-- **The equation of the short rate on a path**: on every continuous path of `B`,
`r_t = r₀ + ∫₀ᵗ (θ(s) − κ r_s) ds + σ (B_t − B_0)`. The noise is additive, so no stochastic integral
is needed to state it. -/
theorem gaussRatePath_eq_add_integral (hθ : Continuous θ) (κ σ r₀ : ℝ)
    (hc : Continuous fun t ↦ B t ω) (t : ℝ≥0) :
    gaussRatePath θ κ σ r₀ B t ω
      = r₀ + ∫ s in Ioc 0 t, (θ s - κ * gaussRatePath θ κ σ r₀ B s ω) ∂timeMeasure
        + σ * (B t ω - B 0 ω) := by
  have hα : Continuous fun x ↦ θ x - κ * HullWhite.deterministic θ κ r₀ x :=
    hθ.sub ((HullWhite.continuous_deterministic θ hθ κ r₀).const_mul κ)
  have h1 : ∫ s in Ioc 0 t, (θ s - κ * gaussRatePath θ κ σ r₀ B s ω) ∂timeMeasure
      = ∫ x in (0 : ℝ)..t, (θ x - κ * HullWhite.deterministic θ κ r₀ x)
        - κ * (Real.exp (-(κ * x)) * expWienerIntegral κ σ B x.toNNReal ω) := by
    refine (integral_congr_ae (ae_of_all _ fun s ↦ ?_)).trans
      ((setIntegral_timeMeasure_Ioc_eq_intervalIntegral (zero_le (a := t)) fun x ↦
        (θ x - κ * HullWhite.deterministic θ κ r₀ x)
          - κ * (Real.exp (-(κ * x)) * expWienerIntegral κ σ B x.toNNReal ω)).trans
        (by rw [NNReal.coe_zero]))
    simp only [gaussRatePath, Real.toNNReal_coe]
    ring
  have h2 : ∫ x in (0 : ℝ)..t, (θ x - κ * HullWhite.deterministic θ κ r₀ x)
      = HullWhite.deterministic θ κ r₀ t - r₀ := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ HullWhite.deterministic_solves_ODE θ hθ κ r₀ x) (hα.intervalIntegrable _ _),
      HullWhite.deterministic_at_zero]
  rw [h1, intervalIntegral.integral_sub (hα.intervalIntegrable _ _)
    (((continuous_noise κ σ hc).const_mul κ).intervalIntegrable _ _), h2,
    intervalIntegral.integral_const_mul, gaussRatePath, exp_neg_mul_expWienerIntegral κ σ hc]
  ring

/-- Without mean reversion the integrated Hull–White mean is the integrated Ho–Lee mean. -/
lemma integratedMean_zero (θ : ℝ → ℝ) (r₀ t : ℝ) :
    HullWhite.integratedMean θ 0 r₀ t = HoLee.integratedMean θ r₀ t := by
  simp only [HullWhite.integratedMean, HoLee.integratedMean, HullWhite.deterministic, zero_mul,
    neg_zero, Real.exp_zero, one_mul]

/-- The integral of the short rate over `[0, t]`: the integrated mean and the integral of the
noise. -/
private lemma setIntegral_gaussRatePath (hθ : Continuous θ) (κ σ r₀ : ℝ)
    (hc : Continuous fun t ↦ B t ω) (t : ℝ≥0) :
    ∫ s in Ioc 0 t, gaussRatePath θ κ σ r₀ B s ω ∂timeMeasure
      = HullWhite.integratedMean θ κ r₀ t
        + ∫ x in (0 : ℝ)..t, Real.exp (-(κ * x)) * expWienerIntegral κ σ B x.toNNReal ω := by
  rw [HullWhite.integratedMean, ← intervalIntegral.integral_add
    ((HullWhite.continuous_deterministic θ hθ κ r₀).intervalIntegrable _ _)
    ((continuous_noise κ σ hc).intervalIntegrable _ _)]
  refine (integral_congr_ae (ae_of_all _ fun s ↦ ?_)).trans
    ((setIntegral_timeMeasure_Ioc_eq_intervalIntegral (zero_le (a := t)) fun x ↦
      HullWhite.deterministic θ κ r₀ x
        + Real.exp (-(κ * x)) * expWienerIntegral κ σ B x.toNNReal ω).trans
      (by rw [NNReal.coe_zero]))
  simp only [gaussRatePath, Real.toNNReal_coe]

variable [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-! ### The stochastic differential equation -/

section Equation

variable {ℱ : Filtration ℝ≥0 mΩ}

/-- The short rate at time `t` is known from the path of `B` up to `t`. -/
theorem stronglyAdapted_gaussRatePath (θ : ℝ → ℝ) (κ σ r₀ : ℝ) (hB : StronglyAdapted ℱ B)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) : StronglyAdapted ℱ (gaussRatePath θ κ σ r₀ B) :=
  fun t ↦ (((measurable_expWienerIntegral (m := ℱ t)
    (fun s hs ↦ ((hB s).mono (ℱ.mono hs)).measurable) hBc κ σ).const_mul
      (Real.exp (-(κ * t)))).const_add (HullWhite.deterministic θ κ r₀ t)).stronglyMeasurable

/-- **The Gaussian short rate solves its stochastic differential equation**
`dr = (θ(t) − κ r) dt + σ dB`, `r_0 = r₀`, on every `[0, T]`, for a continuous forcing `θ` and every
real `κ` and `σ`. The filtration is any on which `B` is a Brownian motion. -/
theorem isScalarSDESolution_gaussRatePath (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hθ : Continuous θ) (κ σ r₀ : ℝ) (T : ℝ≥0) :
    IsScalarSDESolution (.singleton hB) (fun t r ↦ θ t - κ * r) (fun _ _ _ ↦ σ) T (fun _ ↦ r₀)
      (gaussRatePath θ κ σ r₀ B) := by
  have hc : IsPathIntegrableCoeff (fun (t : ℝ≥0) (x : Unit → ℝ) (_ : Unit) ↦ θ t - κ * x ())
      fun _ _ _ (_ : Unit) ↦ σ :=
    .of_continuous (by simp only [Function.uncurry_def]; fun_prop)
      (by simp only [Function.uncurry_def]; fun_prop)
  have hr := stronglyAdapted_gaussRatePath θ κ σ r₀ hB.stronglyAdapted hBc
  have hd (ω : Ω) : Continuous fun s : ℝ≥0 ↦ θ s - κ * gaussRatePath θ κ σ r₀ B s ω :=
    (hθ.comp NNReal.continuous_coe).sub ((continuous_gaussRatePath hθ κ σ r₀ (hBc ω)).const_mul κ)
  have hx : Measurable[ℱ 0] fun ω ↦ r₀ - σ * B 0 ω :=
    ((hB.stronglyAdapted 0).measurable.const_mul σ).const_sub r₀
  refine (isScalarSDESolution_iff_hasItoDifferential (b := fun t r ↦ θ t - κ * r)
    (σ := fun _ _ _ ↦ σ) (fun _ ↦ hBc) (hc T)).2 ⟨hr, fun ω ↦
      continuous_gaussRatePath hθ κ σ r₀ (hBc ω), ae_of_all _ fun ω ↦ ?_, ?_⟩
  · rw [gaussRatePath_eq_add_integral hθ κ σ r₀ (hBc ω)]
    simp
  · have h1 := HasItoDifferential.of_driftPath (T := T) (.singleton hB) (fun _ ↦ hBc) hx
      (a := fun s ω ↦ θ s - κ * gaussRatePath θ κ σ r₀ B s ω)
      (.of_continuousOn (StronglyAdapted.isStronglyPredictable_of_leftContinuous
        (fun t ↦ ((hr t).measurable.const_mul κ).const_sub (θ t) |>.stronglyMeasurable)
        fun ω _ ↦ (hd ω).continuousWithinAt) fun ω ↦ (hd ω).continuousOn)
      (ae_of_all _ fun _ _ _ ↦ rfl)
    refine (h1.add (HasItoDifferential.drift_add_brownian (.singleton hB) (fun _ ↦ hBc) T 0
      fun _ ↦ σ) (fun _ ↦ hBc)).congr (ae_of_all _ fun ω t _ ↦ ?_)
      (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ add_zero _)
      fun _ ↦ ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ zero_add _
    rw [gaussRatePath_eq_add_integral hθ κ σ r₀ (hBc ω) t]
    simp only [driftPath, Fintype.sum_unique]
    ring

/-- **The Gaussian short rate is the only solution**: every solution of
`dr = (θ(t) − κ r) dt + σ dB` from `r₀` on `[0, T]` is `gaussRatePath`, almost surely, at all times
of `[0, T]`. -/
theorem ae_forall_eq_gaussRatePath {hB : IsFilteredPreBrownian B ℱ μ}
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hθ : Continuous θ) {κ σ r₀ : ℝ} {T : ℝ≥0}
    {X : ℝ≥0 → Ω → ℝ} (hX : IsScalarSDESolution (.singleton hB) (fun t r ↦ θ t - κ * r)
      (fun _ _ _ ↦ σ) T (fun _ ↦ r₀) X) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, X t ω = gaussRatePath θ κ σ r₀ B t ω := by
  refine hX.ae_forall_eq_of_lipschitzWith (K := ‖κ‖₊) (fun _ ↦ hBc)
    (fun t _ ↦ LipschitzWith.of_dist_le_mul fun x y ↦ ?_)
    (fun _ _ ↦ LipschitzWith.const' fun _ ↦ σ)
    (isScalarSDESolution_gaussRatePath hB hBc hθ κ σ r₀ T) .rfl
  simp only [Real.dist_eq, coe_nnnorm, Real.norm_eq_abs]
  rw [← abs_mul, abs_sub_comm]
  exact (congrArg abs (by ring)).le

end Equation

/-! ### The affine model -/

section Affine

variable {ℱ : Filtration ℝ≥0 mΩ}

/-- **The Hull–White loadings solve the Riccati equations in calendar time**, for a continuous
forcing `θ` and `κ ≠ 0`: at every real `t`, `L(t) = B(T − t)` satisfies `L' = −1 + κ L`, and
`A(t) = −∫_t^T θ(s) B(T − s) ds + σ² V(T − t)/2` satisfies `A' = θ(t) L − ½ σ² L²`. -/
theorem hasDerivAt_hullWhiteLoadings (hθ : Continuous θ) {κ : ℝ} (hκ : κ ≠ 0) (σ T t : ℝ) :
    HasDerivAt (fun t ↦ vasicekBondB κ (T - t)) (-(1 - κ * vasicekBondB κ (T - t))) t ∧
      HasDerivAt (fun t ↦ -(∫ s in t..T, θ s * vasicekBondB κ (T - s))
          + σ ^ 2 * vasicekBondV κ (T - t) / 2)
        (θ t * vasicekBondB κ (T - t) - σ ^ 2 * vasicekBondB κ (T - t) ^ 2 / 2) t := by
  have hBd (t : ℝ) := (hasDerivAt_vasicekBondB hκ (T - t)).comp_const_sub T t
  have hf : Continuous fun s : ℝ ↦ θ s * vasicekBondB κ (T - s) :=
    hθ.mul (continuous_iff_continuousAt.2 fun t ↦ (hBd t).continuousAt)
  exact ⟨hBd t, ((intervalIntegral.integral_hasDerivAt_left (hf.intervalIntegrable t T)
    (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt).neg.add
      ((((hasDerivAt_vasicekBondV hκ (T - t)).comp_const_sub T t).const_mul
        (σ ^ 2)).div_const 2)).congr_deriv (by ring)⟩

/-- **The Ho–Lee level loading solves its Riccati equation in calendar time**, for a continuous
forcing `θ`: at every real `t`, `A(t) = −∫_t^T θ(s) (T − s) ds + σ² (T − t)³/6` satisfies
`A' = θ(t) (T − t) − ½ σ² (T − t)²`. The other loading is `T − t`. -/
theorem hasDerivAt_hoLeeLoading (hθ : Continuous θ) (σ T t : ℝ) :
    HasDerivAt (fun t ↦ -(∫ s in t..T, θ s * (T - s)) + σ ^ 2 * (T - t) ^ 3 / 6)
      (θ t * (T - t) - σ ^ 2 * (T - t) ^ 2 / 2) t := by
  have hf : Continuous fun s : ℝ ↦ θ s * (T - s) := by fun_prop
  exact ((intervalIntegral.integral_hasDerivAt_left (hf.intervalIntegrable t T)
    (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt).neg.add
      (((((hasDerivAt_id' t).const_sub T).pow 3).const_mul (σ ^ 2)).div_const 6)).congr_deriv
        (by push_cast; ring)

/-- The bond loadings of the Hull–White model with a continuous forcing `θ` and `κ ≠ 0` are
`−∫_t^T θ(s) B(T − s) ds + σ² V(T − t)/2` and `B(T − t)`. -/
theorem isBondLoading_hullWhite (hθ : Continuous θ) {κ : ℝ} (hκ : κ ≠ 0) (σ T : ℝ) :
    (AffineShortRate.hullWhite θ κ σ).IsBondLoading T
      (fun t ↦ -(∫ s in t..T, θ s * vasicekBondB κ (T - s)) + σ ^ 2 * vasicekBondV κ (T - t) / 2)
      fun t ↦ vasicekBondB κ (T - t) where
  level t _ := (hasDerivAt_hullWhiteLoadings hθ hκ σ T t).2.hasDerivWithinAt.congr_deriv
    (by simp only [AffineShortRate.hullWhite]; ring)
  slope t _ := (hasDerivAt_hullWhiteLoadings hθ hκ σ T t).1.hasDerivWithinAt.congr_deriv
    (by simp only [AffineShortRate.hullWhite]; ring)
  level_end := by simp [vasicekBondV]
  slope_end := by simp [vasicekBondB]

/-- The bond loadings of the Ho–Lee model, `κ = 0`, with a continuous forcing `θ` are
`−∫_t^T θ(s) (T − s) ds + σ² (T − t)³/6` and `T − t`. -/
theorem isBondLoading_hoLee (hθ : Continuous θ) (σ T : ℝ) :
    (AffineShortRate.hullWhite θ 0 σ).IsBondLoading T
      (fun t ↦ -(∫ s in t..T, θ s * (T - s)) + σ ^ 2 * (T - t) ^ 3 / 6) fun t ↦ T - t where
  level t _ := (hasDerivAt_hoLeeLoading hθ σ T t).hasDerivWithinAt.congr_deriv
    (by simp only [AffineShortRate.hullWhite]; ring)
  slope t _ := ((hasDerivAt_id' t).const_sub T).hasDerivWithinAt.congr_deriv
    (by simp only [AffineShortRate.hullWhite]; ring)
  level_end := by simp
  slope_end := sub_self T

/-- **The Hull–White bond price solves the term-structure equation.** For a continuous forcing `θ`
and `κ ≠ 0`, `u(t, r) = HullWhite.bondFormula θ σ κ T t r` satisfies
`∂_t u + (θ(t) − κ r) ∂_r u + ½ σ² ∂²_r u − r u = 0` at all real `t`, `r`. -/
theorem hullWhite_bondFormula_solves_pde (hθ : Continuous θ) {κ : ℝ} (hκ : κ ≠ 0)
    (σ T t r : ℝ) :
    deriv (fun s ↦ HullWhite.bondFormula θ σ κ T s r) t
      + (θ t - κ * r) * deriv (HullWhite.bondFormula θ σ κ T t) r
      + σ ^ 2 / 2 * deriv (deriv (HullWhite.bondFormula θ σ κ T t)) r
      - r * HullWhite.bondFormula θ σ κ T t r = 0 := by
  obtain ⟨hL, hA⟩ := hasDerivAt_hullWhiteLoadings hθ hκ σ T t
  have h := (AffineShortRate.hullWhite θ κ σ).exp_affine_solves_pde
    (hA.congr_deriv (by simp only [AffineShortRate.hullWhite]; ring))
    (hL.congr_deriv (by simp only [AffineShortRate.hullWhite]; ring)) r
  simp only [sub_eq_add_neg (_ + _ / 2 : ℝ), ← neg_mul, ← HullWhite.bondFormula_eq_exp] at h
  simpa only [AffineShortRate.drift, AffineShortRate.rateVariance, AffineShortRate.hullWhite,
    neg_mul, zero_mul, add_zero, ← sub_eq_add_neg] using h

/-- The Ho–Lee price `A_t(T − t) exp(−(T − t) r)`, with `A_t = HoLee.bondA (θ(t + ·))` the
coefficient of the forcing seen from `t`, is the exponential of an affine function of the rate. -/
theorem hoLee_bondA_shift_mul_exp (θ : ℝ → ℝ) (σ T t r : ℝ) :
    HoLee.bondA (fun s ↦ θ (t + s)) σ (T - t) * Real.exp (-((T - t) * r))
      = Real.exp (-(∫ s in t..T, θ s * (T - s)) + σ ^ 2 * (T - t) ^ 3 / 6 - (T - t) * r) := by
  have h := intervalIntegral.integral_comp_add_left (a := 0) (b := T - t)
    (fun s ↦ θ s * (T - s)) t
  rw [add_zero, add_sub_cancel] at h
  simp only [HoLee.bondA, sub_sub, h, ← Real.exp_add, ← sub_eq_add_neg]

/-- **The Ho–Lee bond price solves the term-structure equation.** For a continuous forcing `θ`,
`u(t, r) = A_t(T − t) exp(−(T − t) r)`, with `A_t = HoLee.bondA (θ(t + ·))`, satisfies
`∂_t u + θ(t) ∂_r u + ½ σ² ∂²_r u − r u = 0` at all real `t`, `r`. -/
theorem hoLee_bondFormula_solves_pde (hθ : Continuous θ) (σ T t r : ℝ) :
    let u := fun t r ↦
      HoLee.bondA (fun s ↦ θ (t + s)) σ (T - t) * Real.exp (-((T - t) * r))
    deriv (fun s ↦ u s r) t + θ t * deriv (u t) r + σ ^ 2 / 2 * deriv (deriv (u t)) r
      - r * u t r = 0 := by
  have h := (AffineShortRate.hullWhite θ 0 σ).exp_affine_solves_pde (B := fun t ↦ T - t)
    ((hasDerivAt_hoLeeLoading hθ σ T t).congr_deriv
      (by simp only [AffineShortRate.hullWhite]; ring))
    (((hasDerivAt_id' t).const_sub T).congr_deriv
      (by simp only [AffineShortRate.hullWhite]; ring)) r
  simp only [hoLee_bondA_shift_mul_exp]
  simpa only [AffineShortRate.drift, AffineShortRate.rateVariance, AffineShortRate.hullWhite,
    neg_zero, zero_mul, add_zero] using h

/-- **The Gaussian short rate is an affine short rate**, for a Brownian motion with continuous
paths, a continuous forcing `θ` and every real `κ` and `σ`: `gaussRatePath` is a short rate of the
Hull–White model on every `[0, T]`. -/
theorem isSolution_gaussRatePath (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hθ : Continuous θ) (κ σ r₀ : ℝ) (T : ℝ≥0) :
    (AffineShortRate.hullWhite θ κ σ).IsSolution (.singleton hB) T (gaussRatePath θ κ σ r₀ B)
      fun _ _ _ ↦ σ where
  adapted := stronglyAdapted_gaussRatePath θ κ σ r₀ hB.stronglyAdapted hBc
  continuous ω := continuous_gaussRatePath hθ κ σ r₀ (hBc ω)
  hasItoDifferential := by
    simpa only [AffineShortRate.drift, AffineShortRate.hullWhite, neg_mul, ← sub_eq_add_neg] using
      (isScalarSDESolution_gaussRatePath hB hBc hθ κ σ r₀ T).hasItoDifferential (fun _ ↦ hBc)
        (by simp only [Function.uncurry_def]; fun_prop)
  sum_sq := ae_of_all _ fun _ _ _ ↦ by
    simp [AffineShortRate.rateVariance, AffineShortRate.hullWhite]

omit mΩ in
/-- For a continuous forcing, the short rate on `[0, T]` grows at most linearly in a bound for the
path of `B`. -/
private lemma exists_abs_gaussRatePath_le (hθ : Continuous θ) (κ σ r₀ : ℝ) (T : ℝ≥0) :
    ∃ K, 0 ≤ K ∧ ∀ (ω : Ω) (S : ℝ), (∀ s ≤ T, |B s ω| ≤ S) →
      ∀ t ≤ T, |gaussRatePath θ κ σ r₀ B t ω| ≤ K * (1 + S) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    (HullWhite.continuous_deterministic θ hθ κ r₀).continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, T.coe_nonneg⟩)
  set E := Real.exp (|κ| * T)
  have hE {x : ℝ} (h0 : 0 ≤ x) (hx : x ≤ T) : Real.exp (κ * x) ≤ E ∧ Real.exp (-(κ * x)) ≤ E := by
    have h1 : |κ * x| ≤ |κ| * T := by
      rw [abs_mul, abs_of_nonneg h0]
      exact mul_le_mul_of_nonneg_left hx (abs_nonneg κ)
    exact ⟨Real.exp_le_exp.2 ((le_abs_self _).trans h1),
      Real.exp_le_exp.2 ((neg_le_abs _).trans h1)⟩
  refine ⟨C + 2 * |σ| + |κ| * (E * (E * (|σ| * 2) * T)), by positivity, fun ω S hS t ht ↦ ?_⟩
  have hS0 : 0 ≤ S := (abs_nonneg _).trans (hS 0 zero_le)
  have hN {s : ℝ≥0} (hs : s ≤ T) : |σ * (B s ω - B 0 ω)| ≤ |σ| * (2 * S) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
      (by linarith [hS s hs, hS 0 zero_le])) (abs_nonneg σ)
  have ht' : (t : ℝ) ≤ T := NNReal.coe_le_coe.2 ht
  have hI : |∫ s in (0 : ℝ)..t, Real.exp (κ * s) * (σ * (B s.toNNReal ω - B 0 ω))|
      ≤ E * (|σ| * (2 * S)) * T := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := E * (|σ| * (2 * S)))
      (E := ℝ) fun s hs ↦ ?_).trans ?_
    · rw [uIoc_of_le t.coe_nonneg] at hs
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp]
      exact mul_le_mul (hE hs.1.le (hs.2.trans ht')).1
        (hN ((Real.toNNReal_le_iff_le_coe.2 hs.2).trans ht)) (abs_nonneg _) (Real.exp_pos _).le
    · rw [sub_zero, abs_of_nonneg t.coe_nonneg]
      exact mul_le_mul_of_nonneg_left ht' (by positivity)
  rw [gaussRatePath, exp_neg_mul_expWienerIntegral_eq_sub]
  calc |HullWhite.deterministic θ κ r₀ t + (σ * (B t ω - B 0 ω) - κ * (Real.exp (-(κ * t))
        * ∫ s in (0 : ℝ)..t, Real.exp (κ * s) * (σ * (B s.toNNReal ω - B 0 ω))))|
      ≤ C + (|σ| * (2 * S) + |κ| * (E * (E * (|σ| * (2 * S)) * T))) := by
        refine (abs_add_le _ _).trans (add_le_add (hC t ⟨t.coe_nonneg, ht'⟩)
          ((abs_sub _ _).trans (add_le_add (hN ht) ?_)))
        rw [abs_mul, abs_mul, Real.abs_exp]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (hE t.coe_nonneg ht').2 hI (abs_nonneg _)
          (Real.exp_pos _).le) (abs_nonneg κ)
    _ ≤ _ := by
        have h1 : 0 ≤ C * S := mul_nonneg hC0 hS0
        have h2 : 0 ≤ 2 * |σ| + |κ| * (E * (E * (|σ| * 2) * T)) := by positivity
        linarith

/-- **The discounted exponential of a Gaussian rate is dominated on `[0, T]`**, for a Brownian
motion with continuous paths, a continuous forcing and loadings that are continuous on `[0, T]`. -/
private lemma exists_integrable_discount_le (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hθ : Continuous θ) (κ σ r₀ : ℝ) (T : ℝ≥0) {A L : ℝ → ℝ}
    (hA : ContinuousOn A (Icc 0 T)) (hL : ContinuousOn L (Icc 0 T)) :
    ∃ G : Ω → ℝ, Integrable G μ ∧ ∀ᵐ ω ∂μ, ∀ t ≤ T,
      Real.exp (-driftPath (gaussRatePath θ κ σ r₀ B) t ω)
        * Real.exp (A t - L t * gaussRatePath θ κ σ r₀ B t ω) ≤ G ω := by
  obtain ⟨K, hK, hr⟩ := exists_abs_gaussRatePath_le (B := B) hθ κ σ r₀ T
  obtain ⟨a, ha⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  obtain ⟨l, hl⟩ := isCompact_Icc.exists_bound_of_continuousOn hL
  have hl0 : 0 ≤ l := (norm_nonneg _).trans (hl 0 ⟨le_rfl, T.coe_nonneg⟩)
  set c := (T + l) * K + 1
  have hc : 0 < c := by positivity
  obtain ⟨G, hG, hBG⟩ := hB.exists_integrable_exp_mul_abs_le hBc c T
  refine ⟨fun ω ↦ Real.exp (a + c) * G ω, hG.const_mul _, hBG.mono fun ω h t ht ↦ ?_⟩
  have hG0 : 0 < G ω := (Real.exp_pos _).trans_le (h 0 zero_le)
  set S := Real.log (G ω) / c
  have hS (s : ℝ≥0) (hs : s ≤ T) : |B s ω| ≤ S :=
    (le_div_iff₀' hc).2 ((Real.le_log_iff_exp_le hG0).2 (h s hs))
  have hS0 : 0 ≤ S := (abs_nonneg _).trans (hS 0 zero_le)
  have hR := hr ω S hS
  have ht' : (t : ℝ) ∈ Icc 0 (T : ℝ) := ⟨t.coe_nonneg, NNReal.coe_le_coe.2 ht⟩
  have h1 : |driftPath (gaussRatePath θ κ σ r₀ B) t ω| ≤ T * (K * (1 + S)) := by
    refine (norm_setIntegral_le_of_norm_le_const (s := Ioc 0 t) (C := K * (1 + S))
      (f := fun s ↦ gaussRatePath θ κ σ r₀ B s ω)
      (by rw [ItoIntegralL2.timeMeasure_Ioc]; exact ENNReal.ofReal_lt_top)
      fun s hs ↦ hR s (hs.2.trans ht)).trans ?_
    rw [mul_comm, measureReal_def, ItoIntegralL2.timeMeasure_Ioc, NNReal.coe_zero, sub_zero,
      ENNReal.toReal_ofReal t.coe_nonneg]
    exact mul_le_mul_of_nonneg_right ht'.2 (by positivity)
  have h2 : |L t * gaussRatePath θ κ σ r₀ B t ω| ≤ l * (K * (1 + S)) := by
    rw [abs_mul]
    exact mul_le_mul (hl t ht') (hR t ht) (abs_nonneg _) hl0
  have h3 : Real.exp (c * S) = G ω := by rw [mul_div_cancel₀ _ hc.ne', Real.exp_log hG0]
  beta_reduce
  rw [← Real.exp_add, ← h3, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h4 : c * (1 + S) = T * (K * (1 + S)) + l * (K * (1 + S)) + (1 + S) := by ring
  linarith [neg_le_of_abs_le h1, neg_le_of_abs_le h2, (Real.le_norm_self _).trans (ha t ht')]

/-- **The bond price of a Gaussian short rate is its affine price.** For `r = gaussRatePath` with a
continuous forcing `θ`, every real `κ`, `σ`, and the bond loadings `A`, `L` of maturity `T` of the
Hull–White model, the bond price with the discount factor `exp(−∫₀ᵗ r ds)` is `exp(A(t) − L(t) r_t)`
for `t ≤ T`, almost surely. The filtration is any for which `B` is a Brownian motion, the paths of
`B` are continuous, and `μ` is read as the pricing measure. It is
`AffineShortRate.IsSolution.bondPrice_eq`, whose domination hypothesis holds because the maximum of
`|B|` has all exponential moments. -/
theorem bondPrice_gaussRatePath_eq_exp (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hθ : Continuous θ) (κ σ r₀ : ℝ) {t T : ℝ≥0}
    {A L : ℝ → ℝ} (hl : (AffineShortRate.hullWhite θ κ σ).IsBondLoading T A L) (htT : t ≤ T) :
    Contracts.bondPrice μ ℱ (Contracts.shortRateDiscount
        (driftPath (gaussRatePath θ κ σ r₀ B))) t T
      =ᵐ[μ] fun ω ↦ Real.exp (A t - L t * gaussRatePath θ κ σ r₀ B t ω) := by
  obtain ⟨G, hG, h⟩ := exists_integrable_discount_le hB hBc hθ κ σ r₀ T
    (fun s hs ↦ (hl.level s hs).continuousWithinAt) fun s hs ↦ (hl.slope s hs).continuousWithinAt
  exact (isSolution_gaussRatePath hB hBc hθ κ σ r₀ T).bondPrice_eq (fun _ ↦ hBc) hl
    hθ.continuousOn continuousOn_const hG h htT

/-- **The Hull–White bond price on any Brownian filtration**, for continuous paths of `B`, a
continuous forcing `θ` and `κ ≠ 0`: the bond price with the discount factor `exp(−∫₀ᵗ r ds)` of the
solution `r` is `HullWhite.bondFormula` at the current short rate, for `t ≤ T`, almost surely. -/
theorem bondPrice_gaussRatePath_of_ne_zero (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hθ : Continuous θ) {κ : ℝ} (hκ : κ ≠ 0) (σ r₀ : ℝ)
    {t T : ℝ≥0} (htT : t ≤ T) :
    Contracts.bondPrice μ ℱ (Contracts.shortRateDiscount
        (driftPath (gaussRatePath θ κ σ r₀ B))) t T
      =ᵐ[μ] fun ω ↦ HullWhite.bondFormula θ σ κ T t (gaussRatePath θ κ σ r₀ B t ω) := by
  simpa only [HullWhite.bondFormula_eq_exp, neg_mul, ← sub_eq_add_neg] using
    bondPrice_gaussRatePath_eq_exp hB hBc hθ κ σ r₀ (isBondLoading_hullWhite hθ hκ σ T) htT

/-- **The Vasicek bond price on any Brownian filtration**, for continuous paths of `B` and `κ ≠ 0`:
along the solution `r` of `dr = κ(θ − r) dt + σ dB` the bond price is
`vasicekBondFormula θ σ κ (T − t) r_t` for `t ≤ T`, almost surely. -/
theorem bondPrice_gaussRatePath_vasicek (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) {κ : ℝ} (hκ : κ ≠ 0) (θ σ r₀ : ℝ) {t T : ℝ≥0}
    (htT : t ≤ T) :
    Contracts.bondPrice μ ℱ (Contracts.shortRateDiscount
        (driftPath (gaussRatePath (fun _ ↦ κ * θ) κ σ r₀ B))) t T
      =ᵐ[μ] fun ω ↦
        vasicekBondFormula θ σ κ (T - t) (gaussRatePath (fun _ ↦ κ * θ) κ σ r₀ B t ω) := by
  simpa only [HullWhite.bondFormula_const θ σ hκ] using
    bondPrice_gaussRatePath_of_ne_zero hB hBc (continuous_const (y := κ * θ)) hκ σ r₀ htT

/-- **The Ho–Lee bond price at a time `t`**: along the solution `r` of `dr = θ(t) dt + σ dB` with a
continuous `θ` and continuous paths of `B`, the bond price is `A_t(T − t) exp(−(T − t) r_t)` for
`t ≤ T`, almost surely, with `A_t = HoLee.bondA (θ(t + ·))` the coefficient of the time-`0` price
(`HoLee.bondPrice_affine`) for the forcing seen from `t`. -/
theorem bondPrice_gaussRatePath_hoLee (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hθ : Continuous θ) (σ r₀ : ℝ) {t T : ℝ≥0}
    (htT : t ≤ T) :
    Contracts.bondPrice μ ℱ (Contracts.shortRateDiscount
        (driftPath (gaussRatePath θ 0 σ r₀ B))) t T
      =ᵐ[μ] fun ω ↦ HoLee.bondA (fun s ↦ θ (t + s)) σ (T - t)
        * Real.exp (-((T - t) * gaussRatePath θ 0 σ r₀ B t ω)) := by
  simpa only [hoLee_bondA_shift_mul_exp] using
    bondPrice_gaussRatePath_eq_exp hB hBc hθ 0 σ r₀ (isBondLoading_hoLee hθ σ T) htT

end Affine

/-! ### The rate at a time and its integral, as Wiener integrals -/

section Wiener

variable (hB : IsMeasurablePathPreBrownian B μ)
  (hBc : ∀ ω, Continuous fun s ↦ B s ω)
include hBc

/-- **`HullWhite.shortRate` is the value of the solution.** At each time `t` the Wiener
representation `α(t) + σ ∫₀ᵗ e^{−κ(t−u)} dB_u` is almost surely the solution of the short-rate
equation at `t`. -/
theorem shortRate_ae_eq_gaussRatePath (θ : ℝ → ℝ) (κ σ r₀ : ℝ) (t : ℝ≥0) :
    HullWhite.shortRate hB.toIsPreBrownianReal θ κ σ r₀ t =ᵐ[μ] gaussRatePath θ κ σ r₀ B t := by
  filter_upwards [exp_neg_mul_expWienerIntegral_ae_eq hB hBc κ σ t] with ω h
  exact congrArg (HullWhite.deterministic θ κ r₀ t + ·) h.symm

include hB in
/-- **The law of the solution**: `r_t` is normal with mean `α(t)` and variance
`σ² (1 − e^{−2κt}) / (2κ)`, for `κ ≠ 0`. -/
theorem hasLaw_gaussRatePath (θ : ℝ → ℝ) (κ σ r₀ : ℝ) (hκ : κ ≠ 0) (t : ℝ≥0) :
    HasLaw (gaussRatePath θ κ σ r₀ B t)
      (gaussianReal (HullWhite.deterministic θ κ r₀ t) (vasicekSDEVariance σ κ t).toNNReal) μ :=
  (HullWhite.shortRate_hasLaw_gaussian hB.toIsPreBrownianReal θ κ σ r₀ hκ t).congr
    (shortRate_ae_eq_gaussRatePath hB hBc θ κ σ r₀ t).symm

/-- **`HullWhite.integratedRate` is the integral of the short rate**: for `κ > 0`, almost surely
`∫₀ᵀ r_s ds = ∫₀ᵀ α + σ ∫₀ᵀ (1 − e^{−κ(T−u)})/κ dB_u`. This is the exchange of the time integral
with the Wiener integral, proved by integrating by parts on each path. -/
theorem setIntegral_gaussRatePath_ae_eq_integratedRate (hθ : Continuous θ) (κ σ r₀ : ℝ)
    (hκ : 0 < κ) (T : ℝ≥0) :
    (fun ω ↦ ∫ s in Ioc 0 T, gaussRatePath θ κ σ r₀ B s ω ∂timeMeasure)
      =ᵐ[μ] HullWhite.integratedRate hB.toIsPreBrownianReal θ κ σ r₀ hκ T := by
  have hd (u : ℝ) : HasDerivAt (vasicekIntegratedKernel κ T) (-Real.exp (-(κ * (T - u)))) u :=
    (((hasDerivAt_neg_mul_sub κ T u).exp.const_sub 1).div_const κ).congr_deriv
      (by rw [neg_div, mul_div_cancel_right₀ _ hκ.ne'])
  filter_upwards [integral_exp_neg_mul_expWienerIntegral_ae_eq hB hBc κ σ T
    (continuous_iff_continuousAt.2 fun u ↦ (hd u).continuousAt) hd
    (by simp [vasicekIntegratedKernel])] with ω h
  rw [setIntegral_gaussRatePath hθ κ σ r₀ (hBc ω), h]
  rfl

/-- **`HoLee.bondRate` is the integral of the short rate without mean reversion**: for `κ = 0`,
almost surely `∫₀ᵀ r_s ds = ∫₀ᵀ (r₀ + ∫₀ˢ θ) ds + σ ∫₀ᵀ (T − u) dB_u`. -/
theorem setIntegral_gaussRatePath_ae_eq_bondRate (hθ : Continuous θ) (σ r₀ : ℝ) (T : ℝ≥0) :
    (fun ω ↦ ∫ s in Ioc 0 T, gaussRatePath θ 0 σ r₀ B s ω ∂timeMeasure)
      =ᵐ[μ] HoLee.bondRate hB.toIsPreBrownianReal θ σ r₀ T := by
  have hd (u : ℝ) : HasDerivAt (fun u : ℝ ↦ (T : ℝ) - u) (-Real.exp (-(0 * (T - u)))) u :=
    ((hasDerivAt_id u).const_sub (T : ℝ)).congr_deriv (by simp)
  filter_upwards [integral_exp_neg_mul_expWienerIntegral_ae_eq hB hBc 0 σ T
    (continuous_iff_continuousAt.2 fun u ↦ (hd u).continuousAt) hd (sub_self _)] with ω h
  rw [setIntegral_gaussRatePath hθ 0 σ r₀ (hBc ω), h, integratedMean_zero]
  rfl

end Wiener

/-! ### The stochastic differential of the bond price -/

section Bond

variable {ℱ : Filtration ℝ≥0 mΩ}

/-- **The bond-price equation of the Gaussian short rate**: along the short rate `r` with a
continuous forcing `θ`, for `κ ≠ 0`, the bond price `P_t = A_t(T − t) exp(−B(T − t) r_t)` satisfies

  `dP = r P dt − B(T − t) σ P dB`  on `[0, T]`.

Under the measure for which `B` is a Brownian motion the price grows at the short rate, whatever the
forcing. The filtration contains the null sets. -/
theorem hasItoDifferential_bondFormula (hB : IsFilteredPreBrownian B ℱ μ) (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hθ : Continuous θ) {κ : ℝ} (hκ : κ ≠ 0) (σ r₀ : ℝ)
    (T : ℝ≥0) :
    HasItoDifferential (.singleton hB) T
      (fun t ω ↦ HullWhite.bondFormula θ σ κ T t (gaussRatePath θ κ σ r₀ B t ω))
      (fun t ω ↦ gaussRatePath θ κ σ r₀ B t ω
        * HullWhite.bondFormula θ σ κ T t (gaussRatePath θ κ σ r₀ B t ω))
      fun _ t ω ↦ -(vasicekBondB κ (T - t) * σ)
        * HullWhite.bondFormula θ σ κ T t (gaussRatePath θ κ σ r₀ B t ω) := by
  have hl (t : ℝ) := hasDerivAt_hullWhiteLoadings hθ hκ σ T t
  have hBcont : Continuous fun t : ℝ ↦ vasicekBondB κ (T - t) :=
    continuous_iff_continuousAt.2 fun t ↦ (hl t).1.continuousAt
  have hf : Continuous fun s : ℝ ↦ θ s * vasicekBondB κ (T - s) := hθ.mul hBcont
  have hr := (isScalarSDESolution_gaussRatePath hB hBc hθ κ σ r₀ T).hasItoDifferential
    (fun _ ↦ hBc) (by simp only [Function.uncurry_def]; fun_prop)
  have h := HasItoDifferential.exp_affine (ι := Unit) (I := univ)
    (ψ := fun _ t ↦ -vasicekBondB κ (T - t)) (ψ' := fun _ t ↦ 1 - κ * vasicekBondB κ (T - t))
    (fun _ ↦ hBc) h0 (fun _ ↦ hr) isOpen_univ (subset_univ _) (fun t _ ↦ (hl t).2)
    (fun _ t _ ↦ (hl t).1.neg.congr_deriv (neg_neg _))
    ((hf.sub (((hBcont.pow 2).const_mul (σ ^ 2)).div_const 2)).continuousOn)
    fun _ ↦ (continuous_const.sub (hBcont.const_mul κ)).continuousOn
  simp only [Fintype.sum_unique, ← HullWhite.bondFormula_eq_exp] at h
  refine h.congr (ae_of_all _ fun _ _ _ ↦ rfl) (ae_of_all _ fun ω ↦ ae_of_all _ fun t ↦ ?_)
    fun _ ↦ ae_of_all _ fun ω ↦ ae_of_all _ fun t ↦ ?_
  · ring
  · ring

/-- **The Vasicek bond-price equation**, `dP = r P dt − B(T − t) σ P dB`, for the constant forcing
`θ ≡ κ·θ_v` and `κ ≠ 0`: the bond price is `vasicekBondFormula` at the remaining maturity. -/
theorem hasItoDifferential_vasicekBondFormula (hB : IsFilteredPreBrownian B ℱ μ)
    (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hBc : ∀ ω, Continuous fun t ↦ B t ω) {κ : ℝ} (hκ : κ ≠ 0)
    (θ σ r₀ : ℝ) (T : ℝ≥0) :
    HasItoDifferential (.singleton hB) T
      (fun t ω ↦ vasicekBondFormula θ σ κ (T - t) (gaussRatePath (fun _ ↦ κ * θ) κ σ r₀ B t ω))
      (fun t ω ↦ gaussRatePath (fun _ ↦ κ * θ) κ σ r₀ B t ω
        * vasicekBondFormula θ σ κ (T - t) (gaussRatePath (fun _ ↦ κ * θ) κ σ r₀ B t ω))
      fun _ t ω ↦ -(vasicekBondB κ (T - t) * σ)
        * vasicekBondFormula θ σ κ (T - t) (gaussRatePath (fun _ ↦ κ * θ) κ σ r₀ B t ω) := by
  simpa only [HullWhite.bondFormula_const θ σ hκ] using
    hasItoDifferential_bondFormula hB h0 hBc (continuous_const (y := κ * θ)) hκ σ r₀ T

end Bond

end MathFinLib.Rates
