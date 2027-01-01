/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Init
public import Mathlib.Probability.Distributions.Gaussian.Real
public import MathFinLib.Probability.Gaussian.FeynmanKacHeatEquation
public import MathFinLib.Probability.Gaussian.GaussianMoments
public import MathFinLib.Probability.Brownian.SDE.OUSpectral

/-!
# The OU semigroup: the heat flow in moving coordinates

The Ornstein–Uhlenbeck process `dX = -κX dt + σ dW` started at `x` has, in its Wiener
representation, the terminal value `e^{-κt}·x + σ∫₀ᵗ e^{-κ(t-s)} dB_s`: a Gaussian variable with
mean `e^{-κt}·x` and variance `σ²(1 − e^{-2κt})/(2κ)`. Its semigroup `P_t f(x) = 𝔼[f(X_t)]` is
therefore the heat flow `feynmanU` of `Probability/Gaussian/FeynmanKacHeatEquation.lean`, taken
at the OU-intrinsic time `ouVar σ κ t` and started at the moving coordinate `e^{-κt}·x`.
This file develops that semigroup: the kernel and expectation forms, the identity at time
zero, the contraction, the semigroup law, and the first rungs of the polynomial moment ladder,
with `eval_ouGen_X_pow` the action of the generator on monomials. Its derivatives, the backward
equation and the generator on the payoff are in `OUSemigroupGenerator.lean`. The polynomial side
(`ouGen`, the Hermite eigenfunctions) stays in `OUSpectral.lean`.

Junk values. `ouHeatTime κ t = (1 - e^{-2κt})/(2κ)` returns `0` at `κ = 0`, and is negative for
`t < 0` whenever `κ ≠ 0`, where it is not a variance: the statements assume `0 < κ`.
`ouSemigroup f σ κ t x` is the heat-kernel integral for `t ≠ 0`, which is junk for `t < 0`: the
statements that use the kernel assume `0 < t`. With `0 < κ`, `0 < t` and `σ ≠ 0` the variance
is positive.

The terminal variance `ouVar σ κ t` is the number `vasicekSDEVariance σ κ t` of
`Models/Rates/VasicekSDE.lean`; `ouHeatTime` is the integral of the squared kernel
`s ↦ e^{−κ(t−s)}` over `(0, t]` (`ouKernel_integral_sq`), and the second moment
`ouSemigroup_sq_eq` is the closed form of `ouProcess_integral_sq`
(`Models/Rates/CIRSquaredOU.lean`) under its κ = k/2 parametrization. This module sits below
the `Models/` layer and cannot import these; the join is `Models/Rates/VasicekOUSemigroup.lean`
(`ouVar_eq_vasicekSDEVariance`, and `𝔼[f(r_T − θ)] = ouSemigroup f σ κ T (r₀ − θ)` for the
Vasicek short rate).

## Main definitions

* `ouHeatTime`, `ouVar`: the OU-intrinsic time `(1 - e^{-2κt})/(2κ)` and the terminal
  variance `σ²·ouHeatTime κ t`.
* `ouSemigroup`: `P_t f(x)`, equal to `f x` at `t = 0` and to the heat-kernel integral
  `feynmanU f (ouVar σ κ t) (e^{-κt}·x)` otherwise.

## Main results

* `ouSemigroup_zero`, `ouSemigroup_eq_integral`, `ouSemigroup_eq_integral_gaussianReal`,
  `ouSemigroup_eq_expectation_of_hasLaw`, `integral_gaussianReal_shift_eq_ouSemigroup`: the
  identity at time zero, the kernel form, the integral against the normal terminal law, and the
  expectation form `P_t f(x) = 𝔼[f(X)]` for any `X` with the OU terminal law. The mass of
  the shifted kernel is `FeynmanKacHeatEquation.integral_heatKernel_shift_eq_one`.
* `ouVar_pos`: the terminal variance is positive for `σ ≠ 0`, `0 < κ`, `0 < t`.
* `abs_ouSemigroup_le`: `|P_t f| ≤ C` when `f` is measurable with `|f| ≤ C`, at `t > 0`;
  `integrable_bdd_mul_shift`: a measurable bounded payoff times the shifted kernel is
  integrable.
* `ouSemigroup_comp`: the semigroup law `P_{t+s} f = P_s (P_t f)` (proposition 3.5), for
  bounded measurable `f` and `s, t ≥ 0`.
* `eval_ouGen_X_pow`: `L(xⁿ) = -nκ·xⁿ + (σ²/2)·n(n-1)·xⁿ⁻²` for every `n` (calculation 14.4).
* `ouSemigroup_id_eq`, `ouSemigroup_sq_eq`: the first two moments.

## Scope

Not proved in this file or in `OUSemigroupGenerator.lean`: the generator as a limit,
`(P_t f - f)/t → Lf`; Dynkin's formula in expectation, `P_t f(x) - f(x) = ∫₀ᵗ P_s (Lf)(x) ds`;
the moment ladder `d/dt 𝔼[Xⁿ] = -nκ·𝔼[Xⁿ] + (σ²/2)·n(n-1)·𝔼[Xⁿ⁻²]` beyond its first two rungs
(the monomials are unbounded, and the derivative results assume a bounded payoff); and the
`L²(π)` theory.

## References

* [S. Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], ch. 3 (proposition 3.5,
  the semigroup law; proposition 3.6 and eq. (3.6), the backward equation), ch. 14
  (calculation 14.4, eqs. (14.1)–(14.2)).

## Tags

Ornstein–Uhlenbeck process, Markov semigroup, infinitesimal generator, backward equation,
Chapman–Kolmogorov, moment ladder, Vasicek model, mean reversion, MSC 60J60, MSC 91G30,
JEL E43
-/
@[expose] public section

namespace MathFinLib.OUSemigroup

open MeasureTheory ProbabilityTheory Polynomial Real FeynmanKacHeatEquation OUSpectral Filter
open scoped NNReal ENNReal Topology

/-! ### The OU time, variance and semigroup -/

/-- **The OU-intrinsic time**: `(1 - e^{-2κt})/(2κ)`. The variance of the OU noise
`σ∫₀ᵗ e^{-κ(t-s)} dB_s` divided by `σ²`, and the heat-flow time of the semigroup below.
Junk at `κ = 0` (the formula returns the `0/0` value `0`) and for `t < 0` (negative, not a
variance); every statement using it gates on `κ ≠ 0` (for the algebra) or `0 < κ` (for the
positivity). -/
noncomputable def ouHeatTime (κ t : ℝ) : ℝ := (1 - Real.exp (-(2 * κ * t))) / (2 * κ)

/-- **The OU terminal variance** `σ²·ouHeatTime κ t` — the variance of
`σ∫₀ᵗ e^{-κ(t-s)} dB_s`. For `0 < κ`, `0 < t` and `σ ≠ 0` it is positive; at `t = 0` it is `0`,
the point mass at the start. -/
noncomputable def ouVar (σ κ t : ℝ) : ℝ := σ ^ 2 * ouHeatTime κ t

/-- **The OU semigroup**: for `t ≠ 0`, `P_t f(x) = feynmanU f (ouVar σ κ t) (e^{-κt}·x)` — the
heat flow at the OU-intrinsic time started at the moving coordinate `e^{-κt}·x`; at `t = 0`
it is `f x`, the identity (`ouSemigroup_zero`). It is `𝔼[f(X_t)]` for any variable carrying
the OU terminal law (`ouSemigroup_eq_expectation_of_hasLaw`); that the process itself carries
that law is recorded in `Models/Rates/VasicekSDEGaussian.lean`. For `t < 0`, `κ = 0` or
`σ = 0` the kernel
representation is junk (at `σ = 0` the variance is `0`, and the kernel form there is not the
deterministic flow): the statements gate on `σ ≠ 0`, `0 < κ`, `0 < t`. -/
noncomputable def ouSemigroup (f : ℝ → ℝ) (σ κ t x : ℝ) : ℝ :=
  if t = 0 then f x else feynmanU f (ouVar σ κ t) (Real.exp (-(κ * t)) * x)

/-- The identity of the semigroup: `P_0 f = f`. -/
theorem ouSemigroup_zero (f : ℝ → ℝ) (σ κ x : ℝ) : ouSemigroup f σ κ 0 x = f x := by
  simp [ouSemigroup]

/-- The kernel form of the semigroup for `t > 0`:
`P_t f(x) = ∫ y, f y · K(ouVar σ κ t, y - e^{-κt}x)`. -/
theorem ouSemigroup_eq_integral (f : ℝ → ℝ) (σ κ t x : ℝ) (ht : 0 < t) :
    ouSemigroup f σ κ t x
      = ∫ y, f y * heatKernel (ouVar σ κ t) (y - Real.exp (-(κ * t)) * x) ∂volume := by
  simp [ouSemigroup, ht.ne', feynmanU]

/-- The OU variance is positive for `σ ≠ 0`, `0 < κ`, `0 < t`. -/
theorem ouVar_pos {σ κ t : ℝ} (hσ : σ ≠ 0) (hκ : 0 < κ) (ht : 0 < t) : 0 < ouVar σ κ t := by
  have h1 : (0 : ℝ) < 1 - Real.exp (-(2 * κ * t)) := by
    have h2 : Real.exp (-(2 * κ * t)) < 1 :=
      Real.exp_lt_one_iff.mpr
        (by have h3 := mul_pos hκ ht; nlinarith)
    linarith
  unfold ouVar ouHeatTime
  positivity

/-! ### The expectation form: `P_t f(x) = 𝔼[f(X_t)]` -/

/-- **The semigroup integrates against the terminal law**:
`P_t f(x) = ∫ y, f y ∂N(e^{-κt}·x, ouVar σ κ t)` for `σ ≠ 0`, `0 < κ` and `0 < t`. The heat
kernel is the density of that normal law, so no measurability of `f` is needed; for a measurable
bounded `f` the integral converges, since the law is a probability. Junk edge: where `f` is not
integrable, both sides are the Bochner integral's default `0`. -/
theorem ouSemigroup_eq_integral_gaussianReal (f : ℝ → ℝ) {σ κ t : ℝ} (x : ℝ) (hσ : σ ≠ 0)
    (hκ : 0 < κ) (ht : 0 < t) :
    ouSemigroup f σ κ t x
      = ∫ y, f y ∂(gaussianReal (Real.exp (-(κ * t)) * x) (ouVar σ κ t).toNNReal) := by
  have hv := ouVar_pos hσ hκ ht
  rw [ouSemigroup_eq_integral (ht := ht),
    integral_gaussianReal_eq_integral_smul (Real.toNNReal_pos.mpr hv).ne']
  simp_rw [heatKernel_shift_eq_gaussianPDFReal hv, smul_eq_mul, mul_comm]

/-- **The expectation form against the terminal law.** Let `X` carry the OU terminal law
`N(e^{-κt}·x, ouVar σ κ t)` under `μ`, on a measure space `(Ω, μ)`. Then it integrates like
the semigroup: `∫ f(X) ∂μ = P_t f(x)` for `f` measurable under that law. This is the bridge
from the kernel representation to the process: the Wiener-representation terminal value
`e^{-κt}·x + σ∫₀ᵗ e^{-κ(t-s)} dB_s` has exactly this Gaussian law, so its expectation is
`P_t f(x)`. Junk edge: `f` carries no growth bound, and where the integral does not exist, both
sides are the Bochner integral's default `0`. -/
theorem ouSemigroup_eq_expectation_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {f : ℝ → ℝ} {σ κ t x : ℝ}
    (hf : AEStronglyMeasurable f (gaussianReal (Real.exp (-(κ * t)) * x) (ouVar σ κ t).toNNReal))
    (hσ : σ ≠ 0) (hκ : 0 < κ) (ht : 0 < t)
    (hX : HasLaw X (gaussianReal (Real.exp (-(κ * t)) * x) (ouVar σ κ t).toNNReal) μ) :
    ∫ ω, f (X ω) ∂μ = ouSemigroup f σ κ t x := by
  rw [ouSemigroup_eq_integral_gaussianReal f x hσ hκ ht]
  exact hX.integral_comp hf

/-- **The centred form**: `P_t f(x) = ∫ f(e^{-κt}·x + w) dN(0, ouVar σ κ t)(w)` for every `f`. The
variable `e^{-κt}·x + W` with `W ~ N(0, ouVar σ κ t)` has the OU terminal law, by Mathlib's
`gaussianReal_map_const_add`, and a translation needs no measurability of `f`. -/
theorem integral_gaussianReal_shift_eq_ouSemigroup (f : ℝ → ℝ) {σ κ t x : ℝ} (hσ : σ ≠ 0)
    (hκ : 0 < κ) (ht : 0 < t) :
    ∫ w, f (Real.exp (-(κ * t)) * x + w) ∂(gaussianReal 0 (ouVar σ κ t).toNNReal)
      = ouSemigroup f σ κ t x := by
  rw [ouSemigroup_eq_integral_gaussianReal f x hσ hκ ht,
    ← (measurableEmbedding_addLeft (Real.exp (-(κ * t)) * x)).integral_map,
    gaussianReal_map_const_add, zero_add]

/-! ### The contraction -/

/-- A measurable bounded payoff times the shifted heat kernel is integrable (`v > 0`).
Public because `OUSemigroupGenerator.lean` and `OUDynkin.lean` also use it. -/
theorem integrable_bdd_mul_shift {f : ℝ → ℝ} (hfc : Measurable f) {C : ℝ}
    (hf : ∀ z, |f z| ≤ C) {v x : ℝ} (hv : 0 < v) :
    Integrable (fun z ↦ f z * heatKernel v (z - x)) volume :=
  ((integrable_heatKernel hv).comp_sub_right x).bdd_mul hfc.aestronglyMeasurable
    (ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs]; exact hf z)

/-- **The contraction.** The semigroup is a contraction on the sup norm: if `f` is
measurable with `|f| ≤ C` everywhere, then `|P_t f(x)| ≤ C` at every `t > 0` — averaging
against the (positive, mass-one) Gaussian
kernel cannot overshoot the bound. -/
theorem abs_ouSemigroup_le {f : ℝ → ℝ} (hfc : Measurable f) {C : ℝ} (hf : ∀ y, |f y| ≤ C)
    {σ κ t x : ℝ} (hσ : σ ≠ 0) (hκ : 0 < κ) (ht : 0 < t) :
    |ouSemigroup f σ κ t x| ≤ C := by
  have hpos : 0 < ouVar σ κ t := ouVar_pos hσ hκ ht
  have hC : (0 : ℝ) ≤ C := le_trans (abs_nonneg (f 0)) (hf 0)
  have hI1 : Integrable (fun y ↦ f y * heatKernel (ouVar σ κ t)
      (y - Real.exp (-(κ * t)) * x)) volume :=
    integrable_bdd_mul_shift hfc hf hpos
  have hI2 : Integrable (fun y ↦ C * heatKernel (ouVar σ κ t)
      (y - Real.exp (-(κ * t)) * x)) volume :=
    ((integrable_heatKernel hpos).comp_sub_right (Real.exp (-(κ * t)) * x)).const_mul C
  have hK : ∀ y, heatKernel (ouVar σ κ t) (y - Real.exp (-(κ * t)) * x) ≥ 0 :=
    fun y ↦ heatKernel_nonneg hpos _
  calc |ouSemigroup f σ κ t x|
      = |∫ y, f y * heatKernel (ouVar σ κ t) (y - Real.exp (-(κ * t)) * x) ∂volume| :=
        by rw [ouSemigroup_eq_integral (ht := ht)]
    _ ≤ ∫ y, |f y * heatKernel (ouVar σ κ t) (y - Real.exp (-(κ * t)) * x)| ∂volume :=
        abs_integral_le_integral_abs
    _ ≤ ∫ y, C * heatKernel (ouVar σ κ t) (y - Real.exp (-(κ * t)) * x) ∂volume :=
        integral_mono hI1.abs hI2 (fun y ↦ by
          rw [abs_mul, abs_of_nonneg (hK y)]
          exact mul_le_mul (hf y) le_rfl (hK y) hC)
    _ = C := by
        rw [integral_const_mul, integral_heatKernel_shift_eq_one hpos, mul_one]

/-! ### The generator on polynomials (calculation 14.4, eq. (14.1)) -/

/-- **The generator on a monomial, eq. (14.1)** (calculation 14.4):
`(ouGen κ σ (Xⁿ)).eval x = -nκ·xⁿ + (σ²/2)·n(n-1)·xⁿ⁻²`, with `ouGen κ σ` the generator
`ouGenerator` on polynomials (`eval_ouGen_eq_ouGenerator`). The drift term keeps the degree and
the diffusion term lowers it by two, so the identity holds at every `n` (the coefficient
`n(n-1)` vanishes at `n ≤ 1`) and the polynomials are an invariant family: the matrix of the
generator on the polynomials of degree at most `n` is triangular with diagonal `-nκ`, the
eigenvalues that `OUSpectral.lean` reaches by the Hermite route (`ouGen_scaledHermite`). -/
theorem eval_ouGen_X_pow (κ σ : ℝ) (n : ℕ) (x : ℝ) :
    Polynomial.eval x (ouGen κ σ (Polynomial.X ^ n))
      = -(κ * (n : ℝ)) * x ^ n + σ ^ 2 / 2 * ((n : ℝ) * ((n : ℝ) - 1)) * x ^ ((n - 2 : ℕ)) := by
  rcases n with _ | k
  · rw [ouGen]
    simp
  · have e1 : ((k + 1 : ℕ) - 1 : ℕ) = k := by omega
    have e2 : ((k + 1 : ℕ) - 2 : ℕ) = k - 1 := by omega
    have h1 : (((k + 1 : ℕ) : ℝ) - 1) = ((k : ℕ) : ℝ) := by push_cast; ring
    have d1 : (Polynomial.X ^ (k + 1) : Polynomial ℝ).derivative
        = Polynomial.C ((k + 1 : ℕ) : ℝ) * Polynomial.X ^ k := by
      rw [Polynomial.derivative_X_pow, e1]
    have d2 := Polynomial.derivative_C_mul_X_pow ((k + 1 : ℕ) : ℝ) k
    rw [ouGen, d1, d2, e2]
    have hp1 : x ^ (k + 1) = x ^ k * x := pow_succ x k
    simp only [Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_smul, smul_eq_mul]
    rw [h1, hp1]
    ring

/-! ### The monomial cases and the first rungs of the moment ladder (eq. (14.2)) -/

/-- The semigroup on the identity: `P_t (fun y ↦ y) (x) = e^{-κt}·x` — the first rung of the
moment ladder (14.2): the mean decays at `κ`. -/
theorem ouSemigroup_id_eq {σ κ t x : ℝ} (hσ : σ ≠ 0) (hκ : 0 < κ) (ht : 0 < t) :
    ouSemigroup (fun y ↦ y) σ κ t x = Real.exp (-(κ * t)) * x := by
  rw [ouSemigroup_eq_integral_gaussianReal _ x hσ hκ ht, integral_id_gaussianReal]

/-- The semigroup on the square: `P_t (fun y ↦ y²) (x) = (e^{-κt}·x)² + ouVar σ κ t` — the
second rung: the second moment `x₀² e^{-2κt} + (σ²/2κ)(1 - e^{-2κt})` of calculation 14.4. -/
theorem ouSemigroup_sq_eq {σ κ t x : ℝ} (hσ : σ ≠ 0) (hκ : 0 < κ) (ht : 0 < t) :
    ouSemigroup (fun y ↦ y ^ 2) σ κ t x
      = (Real.exp (-(κ * t)) * x) ^ 2 + ouVar σ κ t := by
  rw [ouSemigroup_eq_integral_gaussianReal _ x hσ hκ ht]
  exact (integral_sq_of_hasLaw_gaussianReal HasLaw.id).trans
    (by rw [Real.coe_toNNReal _ (ouVar_pos hσ hκ ht).le])

/-! ### The semigroup law (proposition 3.5) -/

/-- The OU variance composes like a variance: `ouVar σ κ s + e^{-2κs}·ouVar σ κ t
= ouVar σ κ (t + s)` — the deterministic bookkeeping behind Chapman–Kolmogorov. -/
private lemma ouVar_add {σ κ t s : ℝ} (hκ : κ ≠ 0) :
    ouVar σ κ s + Real.exp (-(κ * s)) ^ 2 * ouVar σ κ t = ouVar σ κ (t + s) := by
  unfold ouVar ouHeatTime
  have hexp : Real.exp (-(2 * κ * (t + s)))
      = Real.exp (-(2 * κ * s)) * Real.exp (-(2 * κ * t)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp]
  have he2 : Real.exp (-(κ * s)) ^ 2 = Real.exp (-(κ * s * 2)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [he2]
  field_simp
  ring

/-- **The semigroup law** (proposition 3.5): `P_{t+s} f(x) = P_s (P_t f)(x)` for bounded
measurable `f` and `s, t ≥ 0`. This is the source's `P_{t+s} = P_s P_t`, the Chapman–Kolmogorov
identity of the OU kernel; no process appears in the statement. For positive times both sides
integrate `f` against the law of `e^{-κt}·Z + W`, with `Z` of the terminal law at `s` started at
`x` and `W ~ N(0, ouVar σ κ t)` independent of `Z`: it is the convolution of two normal laws,
and `ouVar_add` adds their variances. -/
theorem ouSemigroup_comp {f : ℝ → ℝ} {C : ℝ} (hfc : Measurable f) (hf : ∀ y, |f y| ≤ C)
    {σ κ t s x : ℝ} (hσ : σ ≠ 0) (hκ : 0 < κ) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    ouSemigroup f σ κ (t + s) x = ouSemigroup (fun z ↦ ouSemigroup f σ κ t z) σ κ s x := by
  rcases ht.eq_or_lt with rfl | ht
  · simp only [zero_add, ouSemigroup_zero]
  rcases hs.eq_or_lt with rfl | hs
  · simp only [add_zero, ouSemigroup_zero]
  have hvt := ouVar_pos hσ hκ ht
  have hvs := ouVar_pos hσ hκ hs
  simp_rw [← integral_gaussianReal_shift_eq_ouSemigroup f hσ hκ ht]
  rw [ouSemigroup_eq_integral_gaussianReal f x hσ hκ (add_pos ht hs),
    ouSemigroup_eq_integral_gaussianReal _ x hσ hκ hs,
    ← (measurableEmbedding_mulLeft₀ (Real.exp_pos (-(κ * t))).ne').integral_map
      (g := fun u ↦ ∫ w, f (u + w) ∂(gaussianReal 0 (ouVar σ κ t).toNNReal)),
    ← integral_conv (.of_bound hfc.aestronglyMeasurable C (ae_of_all _ hf)),
    gaussianReal_map_const_mul, gaussianReal_conv_gaussianReal, add_zero]
  congr 2
  · rw [← mul_assoc, ← Real.exp_add]
    ring_nf
  · refine NNReal.eq ?_
    rw [Real.coe_toNNReal _ (ouVar_pos hσ hκ (add_pos ht hs)).le, NNReal.coe_add, NNReal.coe_mul,
      Real.coe_toNNReal _ hvt.le, Real.coe_toNNReal _ hvs.le, NNReal.coe_mk, add_comm t s,
      ← ouVar_add hκ.ne', add_comm]

end MathFinLib.OUSemigroup
