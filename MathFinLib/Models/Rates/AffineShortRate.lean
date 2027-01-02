/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Models.Rates.ShortRate
public import MathFinLib.Pricing.BondPrice
public import MathFinLib.Probability.Brownian.SDE.ExponentialAffine
public import MathFinLib.Probability.Brownian.SDE.ScalarSolution

/-!
# Affine short rates with time-dependent coefficients

A short rate is affine when its drift and its variance are affine functions of the rate,

  `dr = (b₀(t) + b₁ r) dt + √(a₀(t) + a₁ r) dW`,

where the levels `b₀`, `a₀` may depend on time and the slopes `b₁`, `a₁` are constant. For a
maturity `T`, let the bond loadings `A`, `B` solve the Riccati system on `[0, T]`

  `A' = b₀ B − ½ a₀ B²`,  `B' = −1 − b₁ B + ½ a₁ B²`,  `A(T) = B(T) = 0`.

This file proves that `u(t, r) = exp(A(t) − B(t) r)` solves the term-structure equation. For
Brownian motions with continuous paths and levels `b₀`, `a₀` continuous on `[0, T]`, it proves that
the discounted `exp(−∫₀ᵗ r ds) u(t, r_t)` moves by a local martingale, on a filtration that contains
the null sets at time zero, and that `u(t, r_t)` is the bond price

  `𝔼[exp(−∫₀ᵀ r ds) | ℱ_t] / exp(−∫₀ᵗ r ds) = exp(A(t) − B(t) r_t)`

when the discounted process is dominated on `[0, T]` by an integrable variable. The domination is a
hypothesis: a local martingale need not be a martingale. It holds when `r` is bounded below by a
constant and `B` is nonnegative (`IsSolution.condExp_discount_of_le`).

Time is calendar time `t`, not the time to maturity `T − t`, because `b₀` and `a₀` depend on `t`.
The variance of a solution is stated as `∑ⱼ σⱼ² = a₀(t) + a₁ r_t`, for any finite number of
independent Brownian motions of the filtration; so `a₀(t) + a₁ r_t ≥ 0` along the solution. The
equation with the square root is the case of `isSolution_of_sqrt`.

The instances are in the modules of the models: Hull–White, Vasicek and Ho–Lee in
`Models/Rates/GaussianShortRateSDE.lean`, and Cox–Ingersoll–Ross in
`Models/Rates/CIRBondPrice.lean`.

## Main definitions

* `AffineShortRate`: the coefficients `b₀`, `b₁`, `a₀`, `a₁`, with `drift` and `rateVariance`.
* `AffineShortRate.IsBondLoading`: `A`, `B` solve the Riccati system on `[0, T]`.
* `AffineShortRate.IsSolution`: `r` is a short rate of the model on `[0, T]`.
* `AffineShortRate.hullWhite`, `AffineShortRate.cir`: the coefficients of the two models.

## Main results

* `AffineShortRate.exp_affine_solves_pde`: the Riccati equations at `t` give the term-structure
  equation at `t`.
* `AffineShortRate.isSolution_of_sqrt`: a solution of the equation with the square root.
* `AffineShortRate.IsSolution.exists_isLocalMartingale`: the discounted exponential moves by a local
  martingale.
* `AffineShortRate.IsSolution.condExp_discount`, `AffineShortRate.IsSolution.bondPrice_eq`: the bond
  price, under domination.
* `AffineShortRate.IsSolution.condExp_discount_of_le`,
  `AffineShortRate.IsSolution.bondPrice_eq_of_le`: the bond price for a rate bounded below, with no
  domination hypothesis.

## References

* [S. Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], §12.3, Theorem 12.10 (the
  Riccati system in calendar time, for constant coefficients and with `−B` for `B`)
* [D. Brigo and F. Mercurio, *Interest Rate Models --- Theory and Practice*][BrigoMercurio2006],
  §3.2.4 (affine term-structure models)
* [D. Duffie and R. Kan, *A yield-factor model of interest rates*][DuffieKan1996]

## Tags

affine term structure, short-rate model, Riccati equation, term-structure equation,
zero-coupon bond, time-dependent coefficients, local martingale, MSC 91G30, MSC 60H30, JEL E43
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Set
open MathFinLib.AdaptedDrift (driftPath)
open MathFinLib.FilteredIto
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open scoped NNReal

/-- **The coefficients of an affine short rate** `dr = (b₀(t) + b₁ r) dt + √(a₀(t) + a₁ r) dW`: the
levels `b₀`, `a₀` depend on time, the slopes `b₁`, `a₁` do not. -/
structure AffineShortRate where
  /-- The level `b₀(t)` of the drift. -/
  driftLevel : ℝ → ℝ
  /-- The slope `b₁` of the drift in the rate. -/
  driftSlope : ℝ
  /-- The level `a₀(t)` of the variance. -/
  varLevel : ℝ → ℝ
  /-- The slope `a₁` of the variance in the rate. -/
  varSlope : ℝ

namespace AffineShortRate

/-- The drift `b₀(t) + b₁ r`. -/
noncomputable def drift (m : AffineShortRate) (t r : ℝ) : ℝ := m.driftLevel t + m.driftSlope * r

/-- The variance `a₀(t) + a₁ r`. -/
noncomputable def rateVariance (m : AffineShortRate) (t r : ℝ) : ℝ := m.varLevel t + m.varSlope * r

/-- The Hull–White model `dr = (θ(t) − κ r) dt + σ dW`. Vasicek is `θ ≡ κ θ_v`, and Ho–Lee is
`κ = 0`. -/
noncomputable def hullWhite (θ : ℝ → ℝ) (κ σ : ℝ) : AffineShortRate :=
  ⟨θ, -κ, fun _ ↦ σ ^ 2, 0⟩

/-- The Cox–Ingersoll–Ross model `dr = κ(θ − r) dt + ξ √r dW`. -/
noncomputable def cir (κ θ ξ : ℝ) : AffineShortRate := ⟨fun _ ↦ κ * θ, -κ, fun _ ↦ 0, ξ ^ 2⟩

/-- **The bond loadings of maturity `T`**: `A` and `B` solve the Riccati system
`A' = b₀ B − ½ a₀ B²`, `B' = −1 − b₁ B + ½ a₁ B²` on `[0, T]`, with one-sided derivatives at the
ends, and `A(T) = B(T) = 0`. -/
structure IsBondLoading (m : AffineShortRate) (T : ℝ) (A B : ℝ → ℝ) : Prop where
  level : ∀ t ∈ Icc 0 T, HasDerivWithinAt A
    (m.driftLevel t * B t - m.varLevel t / 2 * B t ^ 2) (Icc 0 T) t
  slope : ∀ t ∈ Icc 0 T, HasDerivWithinAt B
    (-1 - m.driftSlope * B t + m.varSlope / 2 * B t ^ 2) (Icc 0 T) t
  level_end : A T = 0
  slope_end : B T = 0

/-! ### The term-structure equation -/

/-- **The Riccati equations give the term-structure equation.** If `A' = b₀ B − ½ a₀ B²` and
`B' = −1 − b₁ B + ½ a₁ B²` at `t`, then `u(t, r) = exp(A(t) − B(t) r)` satisfies
`∂_t u + (b₀(t) + b₁ r) ∂_r u + ½ (a₀(t) + a₁ r) ∂²_r u − r u = 0` at `(t, r)`, for every real `r`.
Nothing is assumed of the coefficients. -/
theorem exp_affine_solves_pde (m : AffineShortRate) {A B : ℝ → ℝ} {t : ℝ}
    (hA : HasDerivAt A (m.driftLevel t * B t - m.varLevel t / 2 * B t ^ 2) t)
    (hB : HasDerivAt B (-1 - m.driftSlope * B t + m.varSlope / 2 * B t ^ 2) t) (r : ℝ) :
    deriv (fun s ↦ Real.exp (A s - B s * r)) t
      + m.drift t r * deriv (fun x ↦ Real.exp (A t - B t * x)) r
      + m.rateVariance t r / 2 * deriv (deriv fun x ↦ Real.exp (A t - B t * x)) r
      - r * Real.exp (A t - B t * r) = 0 := by
  have hx (x : ℝ) : HasDerivAt (fun y ↦ Real.exp (A t - B t * y))
      (Real.exp (A t - B t * x) * -B t) x :=
    (((hasDerivAt_id' x).const_mul (B t)).const_sub (A t)).exp.congr_deriv (by ring)
  have ht : HasDerivAt (fun s ↦ Real.exp (A s - B s * r)) (Real.exp (A t - B t * r)
      * ((m.driftLevel t * B t - m.varLevel t / 2 * B t ^ 2)
        - (-1 - m.driftSlope * B t + m.varSlope / 2 * B t ^ 2) * r)) t :=
    (hA.sub (hB.mul_const r)).exp
  rw [ht.deriv, (hx r).deriv, funext fun y ↦ (hx y).deriv, ((hx r).mul_const (-B t)).deriv, drift,
    rateVariance]
  ring

/-! ### Solutions -/

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} [Fintype J] {W : J → ℝ≥0 → Ω → ℝ} {hW : IsBrownianFamily W ℱ μ}
  {m : AffineShortRate} {T : ℝ≥0} {r : ℝ≥0 → Ω → ℝ} {σ : J → ℝ≥0 → Ω → ℝ} {A B : ℝ → ℝ}

/-- **`r` is a short rate of the model on `[0, T]`**: it is adapted and continuous,
`dr = (b₀(t) + b₁ r) dt + ∑ⱼ σⱼ dWʲ` for independent Brownian motions `Wʲ`, and almost surely
`∑ⱼ σⱼ² = a₀(t) + a₁ r_t` for `t ≤ T`. The last equation makes the variance `a₀(t) + a₁ r_t`
nonnegative along the solution. -/
structure IsSolution (m : AffineShortRate) (hW : IsBrownianFamily W ℱ μ) (T : ℝ≥0)
    (r : ℝ≥0 → Ω → ℝ) (σ : J → ℝ≥0 → Ω → ℝ) : Prop where
  adapted : StronglyAdapted ℱ r
  continuous : ∀ ω, Continuous fun t ↦ r t ω
  hasItoDifferential : HasItoDifferential hW T r (fun t ω ↦ m.drift t (r t ω)) σ
  sum_sq : ∀ᵐ ω ∂μ, ∀ t ≤ T, ∑ j, σ j t ω ^ 2 = m.rateVariance t (r t ω)

/-- **The equation with the square root.** Let `r` solve
`dr = (b₀(t) + b₁ r) dt + √(a₀(t) + a₁ r) dW` on `[0, T]`, for one Brownian motion with continuous
paths and a measurable `b₀`, and let `a₀(t) + a₁ r_t ≥ 0` for all `t ≤ T`, almost surely. Then `r`
is a short rate of the model. -/
theorem isSolution_of_sqrt {W : ℝ≥0 → Ω → ℝ} {hW : IsFilteredPreBrownian W ℱ μ}
    (hWc : ∀ ω, Continuous fun t ↦ W t ω) (hb : Measurable m.driftLevel) {y : Ω → ℝ}
    (hr : IsScalarSDESolution (.singleton hW) (fun t x ↦ m.drift t x)
      (fun t x _ ↦ √(m.rateVariance t x)) T y r)
    (h0 : ∀ᵐ ω ∂μ, ∀ t ≤ T, 0 ≤ m.rateVariance t (r t ω)) :
    m.IsSolution (.singleton hW) T r fun _ t ω ↦ √(m.rateVariance t (r t ω)) where
  adapted := hr.adapted
  continuous := hr.continuous
  hasItoDifferential := hr.hasItoDifferential (fun _ ↦ hWc) (by
    simp only [Function.uncurry_def, drift]
    exact (hb.comp (measurable_coe_nnreal_real.comp measurable_fst)).add
      (measurable_snd.const_mul _))
  sum_sq := h0.mono fun ω h t ht ↦ by rw [Fintype.sum_unique, Real.sq_sqrt (h t ht)]

namespace IsSolution

variable (hWc : ∀ j ω, Continuous fun t ↦ W j t ω) (hr : m.IsSolution hW T r σ)
  (hl : m.IsBondLoading T A B) (hb : ContinuousOn m.driftLevel (Icc 0 T))
  (ha : ContinuousOn m.varLevel (Icc 0 T))
include hWc hr hl hb ha

/-- **The discounted exponential moves by a local martingale.** Let `r` be a short rate of the model
on `[0, T]` for Brownian motions with continuous paths, let `b₀` and `a₀` be continuous on `[0, T]`,
and let `A`, `B` be the bond loadings of maturity `T`. On a filtration that contains the null sets
at time zero there is a continuous local martingale `M` with `M₀ = 0` and, almost surely for all `t
≤ T`, `exp(−∫₀ᵗ r ds) exp(A(t) − B(t) r_t) = exp(A(0) − B(0) r₀) + M_t`. Nothing is asked of the
size of the left side. -/
theorem exists_isLocalMartingale (h0 : nullsAlg mΩ μ ≤ ℱ 0) :
    ∃ M : ℝ≥0 → Ω → ℝ, IsLocalMartingale M ℱ μ ∧ StronglyAdapted ℱ M ∧
      (∀ ω, Continuous fun t ↦ M t ω) ∧ (∀ ω, M 0 ω = 0) ∧
      ∀ᵐ ω ∂μ, ∀ t ≤ T, Real.exp (-driftPath r t ω) * Real.exp (A t - B t * r t ω)
        = Real.exp (A 0 - B 0 * r 0 ω) + M t ω := by
  have hBc : ContinuousOn B (Icc 0 T) := fun t ht ↦ (hl.slope t ht).continuousWithinAt
  obtain ⟨M, h1, h2, h3, h4, h5⟩ := HasItoDifferential.exists_isLocalMartingale_affineExp
    (ι := Unit) (X := fun _ ↦ r) (φ := fun t ↦ (A t : ℂ)) (ψ := fun _ t ↦ ((-B t : ℝ) : ℂ))
    (φ' := fun t ↦ ((m.driftLevel t * B t - m.varLevel t / 2 * B t ^ 2 : ℝ) : ℂ))
    (ψ' := fun _ t ↦ ((-(-1 - m.driftSlope * B t + m.varSlope / 2 * B t ^ 2) : ℝ) : ℂ))
    hWc h0 (fun _ ↦ hr.hasItoDifferential)
    (.of_continuousOn (hr.adapted.isStronglyPredictable_of_leftContinuous
      fun ω _ ↦ (hr.continuous ω).continuousWithinAt) fun ω ↦ (hr.continuous ω).continuousOn)
    (fun t ht ↦ (hl.level t ht).ofReal_comp) (fun _ t ht ↦ (hl.slope t ht).neg.ofReal_comp)
    (Complex.continuous_ofReal.comp_continuousOn (by fun_prop))
    (fun _ ↦ Complex.continuous_ofReal.comp_continuousOn (by fun_prop)) (by
      filter_upwards [hr.sum_sq] with ω h
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      simp only [Fintype.sum_unique, ← sq, h s hs.2]
      simp only [drift, rateVariance]
      push_cast
      ring) Complex.reCLM
  have hE (t : ℝ) (x : ℝ) : Complex.reCLM (affineExp (fun t ↦ (A t : ℂ))
      (fun (_ : Unit) t ↦ ((-B t : ℝ) : ℂ)) (t, fun _ ↦ x)) = Real.exp (A t - B t * x) := by
    rw [affineExp, Fintype.sum_unique, Complex.reCLM_apply, ← Complex.ofReal_mul,
      ← Complex.ofReal_add, ← Complex.ofReal_exp, Complex.ofReal_re, neg_mul, ← sub_eq_add_neg]
  refine ⟨M, h1, h2, h3, h4, h5.mono fun ω h t ht ↦ ?_⟩
  simpa only [hE] using h t ht

/-- **The conditional discount factor of an affine short rate.** Let `r` be a short rate of the
model on `[0, T]` for Brownian motions with continuous paths, let `b₀` and `a₀` be continuous on
`[0, T]`, and let `A`, `B` be the bond loadings of maturity `T`. If an integrable variable `G`
dominates `exp(−∫₀ᵗ r ds) exp(A(t) − B(t) r_t)` for all `t ≤ T`, almost surely, then for `t ≤ T`,
almost surely, `𝔼[exp(−∫₀ᵀ r ds) | ℱ_t] = exp(−∫₀ᵗ r ds) exp(A(t) − B(t) r_t)`. -/
theorem condExp_discount {G : Ω → ℝ} (hG : Integrable G μ)
    (hrG : ∀ᵐ ω ∂μ, ∀ t ≤ T, Real.exp (-driftPath r t ω) * Real.exp (A t - B t * r t ω) ≤ G ω)
    {t : ℝ≥0} (ht : t ≤ T) :
    μ[fun ω ↦ Real.exp (-driftPath r T ω) | ℱ t]
      =ᵐ[μ] fun ω ↦ Real.exp (-driftPath r t ω) * Real.exp (A t - B t * r t ω) := by
  have hBc : ContinuousOn B (Icc 0 T) := fun t ht ↦ (hl.slope t ht).continuousWithinAt
  obtain ⟨Φ, Φ', hΦ, hΦ', eΦ, eΦ'⟩ :=
    exists_hasDerivAt_eqOn T.coe_nonneg hl.level (by fun_prop)
  obtain ⟨Ψ, Ψ', hΨ, hΨ', eΨ, eΨ'⟩ :=
    exists_hasDerivAt_eqOn T.coe_nonneg hl.slope (by fun_prop)
  have hmem {s : ℝ≥0} (hs : s ≤ T) : (s : ℝ) ∈ Icc 0 (T : ℝ) :=
    ⟨s.coe_nonneg, NNReal.coe_le_coe.2 hs⟩
  have hE {s : ℝ≥0} (hs : s ≤ T) (ω : Ω) :
      Φ s + ∑ _i : Unit, -Ψ s * r s ω = A s - B s * r s ω := by
    rw [Fintype.sum_unique, eΦ (hmem hs), eΨ (hmem hs), neg_mul, ← sub_eq_add_neg]
  have h := HasItoDifferential.condExp_exp_affine (ι := Unit) (I := univ) (X := fun _ ↦ r)
    (φ := Φ) (φ' := Φ') (ψ := fun _ s ↦ -Ψ s) (ψ' := fun _ s ↦ -Ψ' s) (G := G) hWc
    (fun _ ↦ hr.hasItoDifferential) (fun _ s _ ↦ hr.adapted s)
    (hr.adapted.isStronglyPredictable_of_leftContinuous
      fun ω _ ↦ (hr.continuous ω).continuousWithinAt)
    (ae_of_all _ fun ω ↦ ((hr.continuous ω).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Ioc_subset_Icc_self)
    isOpen_univ (subset_univ _) (fun s _ ↦ hΦ s) (fun _ s _ ↦ (hΨ s).neg) hΦ'.continuousOn
    (fun _ ↦ hΨ'.neg.continuousOn) (hΦ T).continuousAt.continuousWithinAt
    (fun _ ↦ (hΨ T).neg.continuousAt.continuousWithinAt) (by
      filter_upwards [hr.sum_sq] with ω h
      refine ae_of_all _ fun s hs ↦ ?_
      simp only [Fintype.sum_unique, ← sq, h s hs.le, eΦ' (hmem hs.le), eΨ' (hmem hs.le),
        eΨ (hmem hs.le), drift, rateVariance]
      ring) hG (hrG.mono fun ω h s hs ↦ by rw [hE hs]; exact h s hs) ht
  simp only [hE ht, hE le_rfl, hl.level_end, hl.slope_end, zero_mul, sub_zero, Real.exp_zero,
    mul_one] at h
  exact h

/-- **The bond price of an affine short rate**: under the conditions of `condExp_discount`, the
zero-coupon bond price `𝔼[exp(−∫₀ᵀ r ds) | ℱ_t] / exp(−∫₀ᵗ r ds)` is `exp(A(t) − B(t) r_t)` for
`t ≤ T`, almost surely. The measure `μ`, for which the `Wʲ` are Brownian motions, is read as the
pricing measure. -/
theorem bondPrice_eq {G : Ω → ℝ} (hG : Integrable G μ)
    (hrG : ∀ᵐ ω ∂μ, ∀ t ≤ T, Real.exp (-driftPath r t ω) * Real.exp (A t - B t * r t ω) ≤ G ω)
    {t : ℝ≥0} (ht : t ≤ T) :
    Contracts.bondPrice μ ℱ (Contracts.shortRateDiscount (driftPath r)) t T
      =ᵐ[μ] fun ω ↦ Real.exp (A t - B t * r t ω) :=
  (hr.condExp_discount hWc hl hb ha hG hrG ht).mono fun ω h ↦ by
    change (μ[fun ω ↦ Real.exp (-driftPath r T ω) | ℱ t]) ω / Real.exp (-driftPath r t ω) = _
    rw [h, mul_div_cancel_left₀ _ (Real.exp_pos _).ne']

omit hWc hb ha in
private theorem exists_discounted_le {c : ℝ} (hrc : ∀ᵐ ω ∂μ, ∀ t ≤ T, c ≤ r t ω)
    (hB0 : ∀ t ∈ Icc 0 (T : ℝ), 0 ≤ B t) :
    ∃ C, ∀ᵐ ω ∂μ, ∀ t ≤ T,
      Real.exp (-driftPath r t ω) * Real.exp (A t - B t * r t ω) ≤ Real.exp C := by
  have hAc : ContinuousOn A (Icc 0 T) := fun t ht ↦ (hl.level t ht).continuousWithinAt
  have hBc : ContinuousOn B (Icc 0 T) := fun t ht ↦ (hl.slope t ht).continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    (f := fun t ↦ A t - B t * c) (hAc.sub (hBc.mul continuousOn_const))
  refine ⟨|c| * T + C, hrc.mono fun ω h s hs ↦ ?_⟩
  have hs' : (s : ℝ) ∈ Icc 0 (T : ℝ) := ⟨s.coe_nonneg, NNReal.coe_le_coe.2 hs⟩
  have h1 : c * s ≤ driftPath r s ω := by
    rw [driftPath, ItoIntegralL2.timeMeasure_Ioc_eq_interval (g := fun u ↦ r u ω)]
    simpa [mul_comm] using intervalIntegral.integral_mono_on (μ := volume) s.coe_nonneg
      (intervalIntegrable_const (c := c))
      (((hr.continuous ω).comp continuous_real_toNNReal).intervalIntegrable _ _)
      fun x hx ↦ h _ ((Real.toNNReal_le_iff_le_coe.2 hx.2).trans hs)
  have h2 : -driftPath r s ω ≤ |c| * T := by
    refine (neg_le_neg h1).trans ?_
    rw [← neg_mul]
    exact mul_le_mul (neg_le_abs c) hs'.2 s.coe_nonneg (abs_nonneg c)
  have h3 : A s - B s * r s ω ≤ C :=
    (sub_le_sub_left (mul_le_mul_of_nonneg_left (h s hs) (hB0 s hs')) _).trans
      ((Real.le_norm_self _).trans (hC s hs'))
  rw [← Real.exp_add]
  exact Real.exp_le_exp.2 (add_le_add h2 h3)

/-- **A rate bounded below needs no domination hypothesis.** Let `r` be a short rate of the model on
`[0, T]`, for Brownian motions with continuous paths, with `c ≤ r_t` for all `t ≤ T` almost surely
and a constant `c`, let `b₀` and `a₀` be continuous on `[0, T]`, and let `A`, `B` be the bond
loadings of maturity `T` with `B ≥ 0` on `[0, T]`. Then for `t ≤ T`, almost surely,
`𝔼[exp(−∫₀ᵀ r ds) | ℱ_t] = exp(−∫₀ᵗ r ds) exp(A(t) − B(t) r_t)`: the discounted exponential is
bounded by a constant. -/
theorem condExp_discount_of_le {c : ℝ} (hrc : ∀ᵐ ω ∂μ, ∀ t ≤ T, c ≤ r t ω)
    (hB0 : ∀ t ∈ Icc 0 (T : ℝ), 0 ≤ B t) {t : ℝ≥0} (ht : t ≤ T) :
    μ[fun ω ↦ Real.exp (-driftPath r T ω) | ℱ t]
      =ᵐ[μ] fun ω ↦ Real.exp (-driftPath r t ω) * Real.exp (A t - B t * r t ω) :=
  have ⟨C, hC⟩ := hr.exists_discounted_le hl hrc hB0
  hr.condExp_discount hWc hl hb ha (integrable_const (Real.exp C)) hC ht

/-- **The bond price of a rate bounded below**: under the conditions of `condExp_discount_of_le`,
the zero-coupon bond price is `exp(A(t) − B(t) r_t)` for `t ≤ T`, almost surely. -/
theorem bondPrice_eq_of_le {c : ℝ} (hrc : ∀ᵐ ω ∂μ, ∀ t ≤ T, c ≤ r t ω)
    (hB0 : ∀ t ∈ Icc 0 (T : ℝ), 0 ≤ B t) {t : ℝ≥0} (ht : t ≤ T) :
    Contracts.bondPrice μ ℱ (Contracts.shortRateDiscount (driftPath r)) t T
      =ᵐ[μ] fun ω ↦ Real.exp (A t - B t * r t ω) :=
  have ⟨_, hC⟩ := hr.exists_discounted_le hl hrc hB0
  hr.bondPrice_eq hWc hl hb ha (integrable_const _) hC ht

end IsSolution

end AffineShortRate

end MathFinLib
