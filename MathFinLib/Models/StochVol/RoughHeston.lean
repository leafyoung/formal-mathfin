/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.StochVol.Heston.LaplaceRiccati
public import MathFinLib.Models.StochVol.Heston.State
public import MathFinLib.Pricing.Market
public import MathFinLib.Probability.Analysis.TimeClamp
public import MathFinLib.Probability.Brownian.Girsanov.NovikovDensityMartingale
public import MathFinLib.Probability.Brownian.Ito.Filtered.CorrelatedIntegral
public import MathFinLib.Probability.Brownian.SDE.FractionalResolventMeasure
public import MathFinLib.Probability.Brownian.SDE.VolterraKernel
public import MathFinLib.Probability.Brownian.SDE.VolterraPath

import MathFinLib.Probability.Brownian.SDE.FractionalStochasticResolvent

/-!
# The fractional Heston equation: mean variance and stock martingality

The log-spot has kernel `1`. The variance uses `K_H(t) = t^(H − 1/2) / Γ(H + 1/2)` and the
square-root coefficient of Heston, with no restriction on the volatility of variance in the
results below. The rough regime is `0 < H < 1/2`.

The stochastic claims start from a solution of the stochastic Volterra equation. Under moment
hypotheses, the variance equation identifies its mean by a deterministic linear equation. The
log-spot equation identifies the carry-adjusted stock with the stochastic exponential of the
correlated Brownian integral; finiteness of the Novikov moment makes it a true martingale. The real
Riccati–Volterra equation also has a unique local solution, using the same polynomial as the
ordinary Heston transform. These results do not provide nonnegative weak existence (for the variance
alone it is in `MathFinLib.Models.StochVol.RoughVarianceExistence`), a global Riccati solution on
the complex strip, identification with the Fourier–Laplace transform of [El Euch and
Rosenbaum](https://arxiv.org/abs/1609.02108), or pathwise uniqueness of the stochastic equation.

## Main definitions

* `roughVarianceKernel`, `roughHestonKernel`: the fractional kernel and the pair of state kernels.
* `IsRoughHestonState`: the existing Volterra solution predicate with Heston coefficients.
* `normalizedRoughStock`: the stock in units of its initial price and with carry removed.

## Main results

* `isVolterraKernel_roughVarianceKernel`, `roughVarianceKernel_integrableOn_sq`: the fractional
  kernel's `L²` increment estimates and square integrability on bounded maturities.
* `roughVarianceKernel_has_boundary_resolvent`: the rough kernel and its first-kind resolvent
  meet the deterministic kernel conditions for the nonnegative variance boundary.
* `roughVarianceKernel_shifted_memory`: the shifted first-kind weight in the variance boundary
  argument increases continuously from zero and is bounded by one.
* `integral_eq_volterra_of_sqrt_noise`, `IsVolterraSolution.mean_roughVariance_volterra`,
  `IsRoughHestonState.mean_variance_volterra`: the deterministic equation for mean variance, which
  does not contain the loadings of the noise.
* `IsRoughHestonState.exists_mean_variance_profile`: that equation has a continuous profile, and
  it agrees with any continuous mean of an admissible stochastic solution.
* `IsRoughHestonState.martingale_normalizedRoughStock_of_novikov`: the stopped carry-adjusted stock
  is a true martingale under the integrated-variance Novikov condition, for `|ρ| ≤ 1` and a
  solution whose variance is almost surely nonnegative.
* `exists_roughRiccatiVolterra_real`: local existence and uniqueness for the real Riccati equation
  with fractional memory, using `laplaceRhs`.

## References

* [E. Abi Jaber, M. Larsson and S. Pulido, *Affine Volterra processes*][AbiJaberLarssonPulido2019],
  §7, Theorems 7.1 and 7.2.

## Tags

rough Heston, fractional kernel, stochastic Volterra equation, square-root variance,
martingale, MSC 60H10, MSC 91G20, JEL G13
-/

@[expose] public section

noncomputable section

namespace MathFinLib.Heston

open MeasureTheory ProbabilityTheory Set Filter FilteredIto FilteredIto.LocalIto
open ItoIntegralL2 (timeMeasure setIntegral_timeMeasure_Ioc_eq_intervalIntegral
  integrableOn_Ioc_of_continuousOn measurePreserving_sub_left_timeMeasure)
open scoped NNReal ENNReal Topology

/-- The normalized fractional kernel for variance, with order `H + 1/2`. -/
def roughVarianceKernel (H : ℝ) : ℝ≥0 → ℝ := fractionalKernel (H + 1 / 2)

/-- The log-spot uses the constant kernel, and the variance uses the fractional kernel. -/
def roughHestonKernel (H : ℝ) (t : ℝ≥0) : Fin 2 → ℝ := ![1, roughVarianceKernel H t]

/-- At the nonrough endpoint both rows have the constant kernel. -/
theorem roughHestonKernel_one_half (t : ℝ≥0) : roughHestonKernel (1 / 2) t = 1 := by
  funext i
  fin_cases i <;> norm_num [roughHestonKernel, roughVarianceKernel]

private theorem measurable_roughVarianceKernel (H : ℝ) : Measurable (roughVarianceKernel H) :=
  measurable_fractionalKernel (H + 1 / 2)

/-- The two rows of the Heston kernel are measurable. -/
theorem measurable_roughHestonKernel (H : ℝ) : Measurable (roughHestonKernel H) :=
  measurable_pi_iff.2 (Fin.forall_fin_two.2 ⟨measurable_const, measurable_roughVarianceKernel H⟩)

/-- The variance kernel has Hölder increments in `L²` of exponent `2H`, for `0 < H ≤ 1/2`. -/
theorem isVolterraKernel_roughVarianceKernel {H : ℝ} (hH : 0 < H) (hH₂ : H ≤ 1 / 2) :
    IsVolterraKernel (roughVarianceKernel H) (2 * H) := by
  have h := isVolterraKernel_fractionalKernel (α := H + 1 / 2) (by linarith) (by linarith)
  rwa [show 2 * (H + 1 / 2) - 1 = 2 * H by ring] at h

/-- The normalized fractional kernel is locally square integrable for `H > 0`. -/
theorem roughVarianceKernel_integrableOn_sq {H : ℝ} (hH : 0 < H) (t : ℝ≥0) :
    IntegrableOn (fun s ↦ roughVarianceKernel H s ^ 2) (Ioc 0 t) timeMeasure :=
  integrableOn_sq_fractionalKernel (α := H + 1 / 2) (by linarith) t

/-- In the rough regime the kernel of order `1/2 - H` gives a first-kind resolvent density
for the variance kernel. These identities concern the deterministic kernel, not the existence
of a stochastic variance process. -/
theorem roughVarianceKernel_resolvent {H : ℝ} (hH : 0 < H) (hH₂ : H < 1 / 2)
    {t : ℝ≥0} (ht : 0 < t) :
    (∫ s in Ioc 0 t, roughVarianceKernel H (t - s) *
      fractionalKernel (1 / 2 - H) s ∂timeMeasure) = 1 ∧
    (∫ s in Ioc 0 t, fractionalKernel (1 / 2 - H) (t - s) *
      roughVarianceKernel H s ∂timeMeasure) = 1 := by
  simpa only [roughVarianceKernel, show 1 - (H + 1 / 2) = 1 / 2 - H by ring] using
    integral_fractionalKernel_complement (α := H + 1 / 2) (by linarith) (by linarith) ht

/-- The rough variance kernel has the quantitative `L²` increments, positive continuous
decreasing kernel, and nonnegative first-kind measure with decreasing closed-window mass
used in the nonnegative-orthant argument. This checks the deterministic inputs only. -/
theorem roughVarianceKernel_has_boundary_resolvent {H : ℝ} (hH : 0 < H) (hH₂ : H < 1 / 2) :
    IsVolterraKernel (roughVarianceKernel H) (2 * H) ∧
      (∀ t : ℝ≥0, 0 < t → 0 < roughVarianceKernel H t) ∧
      ContinuousOn (roughVarianceKernel H) (Ioi 0) ∧
      AntitoneOn (roughVarianceKernel H) (Ioi 0) ∧
      ∃ L : Measure ℝ≥0, NullSingletonClass L ∧ (∀ T, L (Icc 0 T) < ∞) ∧
        (∀ h, Antitone fun s : ℝ≥0 ↦ L (Icc s (s + h))) ∧
        ∀ t > 0, IntegrableOn (fun s ↦ roughVarianceKernel H (t - s)) (Ioc 0 t) L ∧
          (∫ s in Ioc 0 t, roughVarianceKernel H (t - s) ∂L) = 1 := by
  have hα : 0 < H + 1 / 2 := by linarith
  have hα₁ : H + 1 / 2 < 1 := by linarith
  have hc : ContinuousOn (roughVarianceKernel H) (Ioi 0) := by
    refine (ContinuousOn.rpow_const (f := fun t : ℝ≥0 ↦ (t : ℝ)) continuous_subtype_val.continuousOn
      (fun t ht ↦ Or.inl (NNReal.coe_pos.2 ht).ne')).div_const _
  exact ⟨isVolterraKernel_roughVarianceKernel hH hH₂.le,
    fun _ ht ↦ fractionalKernel_pos hα ht, hc, fractionalKernel_antitoneOn hα hα₁.le,
    fractionalResolventMeasure (H + 1 / 2), by unfold fractionalResolventMeasure; infer_instance,
    fractionalResolventMeasure_Icc_lt_top hα₁,
    fractionalResolventMeasure_antitone_window hα hα₁,
    fun _ ht ↦ integral_fractionalKernel_resolventMeasure hα hα₁ ht⟩

/-- The shifted rough variance kernel against its first-kind resolvent gives the weight of
the past in the scalar boundary argument. It is continuous, nondecreasing, zero at time zero,
and strictly positive and at most `1` at positive times. Its complement is the integrable tail
against the translated density of order `1/2 - H`. -/
theorem roughVarianceKernel_shifted_memory {H : ℝ} (hH : 0 < H) (hH₂ : H < 1 / 2)
    {h : ℝ≥0} (hh : 0 < h) :
    let L := fractionalResolventMeasure (H + 1 / 2)
    let q (t : ℝ≥0) := ∫ s in Icc 0 t, roughVarianceKernel H (t + h - s) ∂L
    Monotone q ∧ Continuous q ∧ q 0 = 0 ∧
      ∀ t, q t ∈ Icc 0 1 ∧ (0 < t → 0 < q t) ∧
        IntegrableOn (fun s ↦ roughVarianceKernel H (t + h - s)) (Icc 0 t) L ∧
        IntegrableOn (fun u ↦ roughVarianceKernel H (h - u) * fractionalKernel (1 / 2 - H) (t + u))
          (Ioc 0 h) timeMeasure ∧
        q t = 1 - ∫ u in Ioc 0 h, roughVarianceKernel H (h - u) *
          fractionalKernel (1 / 2 - H) (t + u) ∂timeMeasure := by
  have hα : 0 < H + 1 / 2 := by linarith
  have hα₁ : H + 1 / 2 < 1 := by linarith
  refine ⟨fractionalShiftedMemoryWeight_monotone hα hα₁ hh,
    continuous_fractionalShiftedMemoryWeight hα hα₁ hh, fractionalShiftedMemoryWeight_zero _ _,
    fun t ↦ ⟨fractionalShiftedMemoryWeight_mem_Icc hα hα₁ hh t,
      fractionalShiftedMemoryWeight_pos hα hα₁ hh, ?_⟩⟩
  simpa only [roughVarianceKernel, fractionalShiftedMemoryWeight,
    show 1 - (H + 1 / 2) = 1 / 2 - H by ring] using
    fractionalShiftedMemoryWeight_resolvent hα hα₁ hh t

/-- Both rows of the Heston kernel are locally square integrable. -/
theorem roughHestonKernel_integrableOn_sq {H : ℝ} (hH : 0 < H) (t : ℝ≥0) :
    ∀ i, IntegrableOn (fun s ↦ roughHestonKernel H s i ^ 2) (Ioc 0 t) timeMeasure := by
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · simpa [roughHestonKernel] using
      (integrableOn_Ioc_of_continuousOn (g := fun _ : ℝ≥0 ↦ (1 : ℝ)) (t := t) continuousOn_const)
  · simpa [roughHestonKernel] using roughVarianceKernel_integrableOn_sq hH t

private theorem roughVarianceKernel_integrableOn {H : ℝ} (hH : 0 < H) (t : ℝ≥0) :
    IntegrableOn (roughVarianceKernel H) (Ioc 0 t) timeMeasure :=
  integrableOn_fractionalKernel (α := H + 1 / 2) (by linarith) t

/-- Taking expectations in a fractional square-root equation eliminates its noise. Here `V` is a
scalar process with continuous paths and a uniform first absolute moment on `[0, t]` which solves
the equation at `t` with any finite number of loadings `c j` of `√V` on independent Brownian
motions. The noise has finite mean energy, since the fractional kernel is in `L²` and
`(√v)² ≤ |v|`. -/
theorem integral_eq_volterra_of_sqrt_noise {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    {Q : Measure Ω} [IsProbabilityMeasure Q] {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    {B : J → ℝ≥0 → Ω → ℝ} (hB : IsBrownianFamily B ℱ Q)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) {H : ℝ} (hH : 0 < H) {V : ℝ≥0 → Ω → ℝ}
    (hVc : ∀ ω, Continuous fun t ↦ V t ω) (hVm : ∀ t, Measurable (V t)) {t : ℝ≥0}
    (hi : ∀ s ≤ t, Integrable (V s) Q) {C : ℝ} (hb : ∀ s ≤ t, (∫ ω, ‖V s ω‖ ∂Q) ≤ C)
    (κ θ v₀ : ℝ) (c : J → ℝ)
    (hσ : ∀ j, PathwiseSquareIntegrable ℱ t
      fun s ω ↦ roughVarianceKernel H (t - s) * (c j * √(V s ω)))
    (he : ∀ᵐ ω ∂Q, V t ω = v₀
      + (∫ s in Ioc 0 t, roughVarianceKernel H (t - s) * (κ * (θ - V s ω)) ∂timeMeasure)
      + ∑ j, localItoMod (hB.filtered j) (hσ j) t ω) :
    (∫ ω, V t ω ∂Q) = v₀ + ∫ s in Ioc 0 t, roughVarianceKernel H (t - s) *
      (κ * (θ - ∫ ω, V s ω ∂Q)) ∂timeMeasure := by
  let ν := timeMeasureT t
  let k (s : ℝ≥0) := roughVarianceKernel H (t - s)
  have hν : ∀ᵐ s ∂ν, s ∈ Ioc 0 t := ae_restrict_mem measurableSet_Ioc
  have hkm : Measurable k :=
    (measurable_roughVarianceKernel H).comp (measurable_const.sub measurable_id)
  have hki : Integrable k ν :=
    (measurePreserving_sub_left_timeMeasure t).integrable_comp_of_integrable
      (roughVarianceKernel_integrableOn hH t)
  have hk2 : Integrable (fun s ↦ k s ^ 2) ν :=
    (measurePreserving_sub_left_timeMeasure t).integrable_comp_of_integrable
      (roughVarianceKernel_integrableOn_sq hH t)
  have hVm : Measurable fun z : ℝ≥0 × Ω ↦ V z.1 z.2 :=
    measurable_uncurry_of_continuous_of_measurable
      hVc hVm
  have hweight {a : ℝ≥0 → ℝ} (ham : Measurable a) (hai : Integrable a ν) :
      Integrable (fun z : ℝ≥0 × Ω ↦ a z.1 * V z.1 z.2) (ν.prod Q) := by
    have hm := ((ham.comp measurable_fst).mul hVm).aestronglyMeasurable
      (μ := ν.prod Q)
    refine (integrable_prod_iff hm).2 ⟨hν.mono fun s hs ↦
      (hi s hs.2).const_mul (a s), ?_⟩
    refine (hai.norm.mul_const C).mono' hm.norm.integral_prod_right' ?_
    filter_upwards [hν] with s hs
    change ‖∫ ω, ‖a s * V s ω‖ ∂Q‖ ≤ ‖a s‖ * C
    have hpos : 0 ≤ ∫ ω, ‖a s * V s ω‖ ∂Q := integral_nonneg fun _ ↦ norm_nonneg _
    rw [Real.norm_of_nonneg hpos]
    simp only [norm_mul, integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hb s hs.2) (norm_nonneg _)
  let d (s : ℝ≥0) (ω : Ω) := k s * (κ * (θ - V s ω))
  have hdi : Integrable (Function.uncurry d) (ν.prod Q) := by
    refine ((hki.mul_prod (integrable_const (κ * θ))).sub
      ((hweight hkm hki).const_mul κ)).congr (ae_of_all _ fun z ↦ ?_)
    dsimp only [d, Function.uncurry, Pi.sub_apply]
    ring
  have hD : (∫ ω, (∫ s, d s ω ∂ν) ∂Q) =
      ∫ s in Ioc 0 t, k s * (κ * (θ - ∫ ω, V s ω ∂Q)) ∂timeMeasure := by
    calc
      _ = ∫ s, (∫ ω, d s ω ∂Q) ∂ν := (integral_integral_swap hdi).symm
      _ = _ := by
        refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
        dsimp only [d]
        rw [integral_const_mul, integral_const_mul, integral_sub (integrable_const _)
          (hi s hs.2), integral_const, probReal_univ, one_smul]
  let σ (j : J) (s : ℝ≥0) (ω : Ω) := k s * (c j * √(V s ω))
  let N (j : J) := localItoMod (hB.filtered j) (hσ j) t
  have hNoise (j : J) : Integrable (N j) Q ∧ (∫ ω, N j ω ∂Q) = 0 := by
    let a (s : ℝ≥0) := k s ^ 2 * c j ^ 2
    have ha : Measurable a := (hkm.pow_const 2).mul_const _
    have hai : Integrable a ν := hk2.mul_const _
    have hp := (hσ j).predictable
    have hsq : Integrable (fun z : ℝ≥0 × Ω ↦ (Function.uncurry (σ j) z) ^ 2) (ν.prod Q) := by
      refine (hweight ha hai).norm.mono'
        ((hp.pow 2).mono ℱ.predictable_le_prod).aestronglyMeasurable
        (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      change (k z.1 * (c j * √(V z.1 z.2))) ^ 2 ≤ ‖a z.1 * V z.1 z.2‖
      rw [← mul_assoc, mul_pow, mul_pow, Real.sq_sqrt', norm_mul, Real.norm_of_nonneg
        (show 0 ≤ a z.1 from mul_nonneg (sq_nonneg _) (sq_nonneg _)), Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (max_le (le_abs_self _) (abs_nonneg _))
        (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    have hLp : MemLp (Function.uncurry (σ j)) 2 (trimMeasureT (μ := Q) t ℱ) :=
      (memLp_two_iff_integrable_sq hp.aestronglyMeasurable).2
        (hsq.trim ℱ.predictable_le_prod (hp.pow 2))
    let φ := hLp.toLp (Function.uncurry (σ j))
    have he : N j =ᵐ[Q] itoProcessCLM (hB.filtered j) t t φ := by
      filter_upwards [localItoMod_eq_continuousMod (hB.filtered j) (hBc j) (hσ j) φ
        hLp.coeFn_toLp, itoContinuousMod_modification (hB.filtered j) t (hBc j) φ le_rfl]
        with ω hm hmod
      exact (hm t le_rfl).trans hmod
    exact ⟨((Lp.memLp (itoProcessCLM (hB.filtered j) t t φ)).integrable one_le_two).congr he.symm,
      (integral_congr_ae he).trans (integral_itoProcessCLM (hB.filtered j) t t φ)⟩
  have hDi : Integrable (fun ω ↦ ∫ s, d s ω ∂ν) Q := hdi.swap.integral_prod_left
  have hsumD : Integrable (fun ω ↦ v₀ + ∫ s, d s ω ∂ν) Q := (integrable_const v₀).add hDi
  have hsumN : Integrable (fun ω ↦ ∑ j, N j ω) Q :=
    integrable_finsetSum _ (fun j _ ↦ (hNoise j).1)
  have hzero (j : J) : (∫ ω, N j ω ∂Q) = 0 := (hNoise j).2
  calc
    _ = ∫ ω, v₀ + (∫ s, d s ω ∂ν) + ∑ j, N j ω ∂Q := integral_congr_ae he
    _ = (∫ ω, v₀ + (∫ s, d s ω ∂ν) ∂Q) + ∫ ω, ∑ j, N j ω ∂Q :=
      integral_add hsumD hsumN
    _ = _ := by
      rw [integral_add (integrable_const v₀) hDi, integral_const, probReal_univ, one_smul, hD,
        integral_finsetSum _ (fun j _ ↦ (hNoise j).1)]
      simp only [hzero, Finset.sum_const_zero, add_zero, k]

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 2 → ℝ≥0 → Ω → ℝ} {hB : IsBrownianFamily B ℱ Q}
  {T : ℝ≥0} {H x₀ v₀ : ℝ} {p : Parameters} {Z : ℝ≥0 → Ω → Fin 2 → ℝ}

/-- The Heston log-spot/variance pair from `(x₀, v₀)`, with fractional memory in the variance row.
Nonnegativity of the variance is not part of the underlying Volterra solution predicate. -/
abbrev IsRoughHestonState (H : ℝ) (p : Parameters) (hB : IsBrownianFamily B ℱ Q) (T : ℝ≥0)
    (x₀ v₀ : ℝ) (Z : ℝ≥0 → Ω → Fin 2 → ℝ) : Prop :=
  IsVolterraSolution hB (fun t s x i ↦ roughHestonKernel H (t - s) i * hestonDrift p x i)
    (fun t s x i j ↦ roughHestonKernel H (t - s) i * hestonDiffusion p x i j) T
    (fun _ _ ↦ ![x₀, v₀]) Z

/-- Spot divided by its initial value and by the deterministic carry factor `e^{(r-q)t}`. -/
def normalizedRoughStock (p : Parameters) (x₀ : ℝ) (Z : ℝ≥0 → Ω → Fin 2 → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  Real.exp (Z t ω 0 - x₀ - (p.r - p.q) * (t : ℝ))

/-- The log-spot equation gives the Brownian stochastic exponential with energy `∫₀ᵀ V ds`.
If the variance is nonnegative on the horizon and `E exp(½∫₀ᵀ V ds) < ∞`, the carry-adjusted stock
is a true martingale up to `T`, extended constantly after `T`. The condition is on the variance,
not on the expectation of the stock. -/
theorem IsRoughHestonState.martingale_normalizedRoughStock_of_novikov
    (hZ : IsRoughHestonState H p hB T x₀ v₀ Z)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hρ : |p.rho| ≤ 1)
    (hn : ∀ᵐ ω ∂Q, ∀ t ≤ T, 0 ≤ Z t ω 1)
    (hNov : ∫⁻ ω, ENNReal.ofReal (Real.exp (2⁻¹ *
      ∫ u in Ioc 0 T, Z u ω 1 ∂timeMeasure)) ∂Q ≠ ∞) :
    Martingale (fun t ↦ normalizedRoughStock p x₀ Z (min t T)) ℱ Q := by
  let c : Fin 2 → ℝ := hestonLoading p 0
  have hc : ∑ j, c j ^ 2 = 1 := by
    rw [Fin.sum_univ_two]
    exact sq_add_orthogonalWeight_sq hρ
  let hW := hB.linearCombination c hc
  let θ (s : ℝ≥0) (ω : Ω) : ℝ := -Real.sqrt (Z s ω 1)
  have hθc (ω : Ω) : Continuous fun s ↦ θ s ω :=
    (Real.continuous_sqrt.comp ((continuous_apply 1).comp (hZ.continuous ω))).neg
  have hθm : StronglyAdapted ℱ θ := fun s ↦
    (Real.continuous_sqrt.comp_stronglyMeasurable
      ((continuous_apply 1).comp_stronglyMeasurable (hZ.adapted s))).neg
  have hθ := hθm.isStronglyPredictable_of_leftContinuous fun ω _ ↦ (hθc ω).continuousWithinAt
  have hs : ∀ᵐ ω ∂Q, Integrable (fun u ↦ θ u ω ^ 2) (timeMeasureT T) :=
    ae_of_all _ fun ω ↦ integrableOn_Ioc_of_continuousOn ((hθc ω).pow 2).continuousOn
  have henergy {u : ℝ≥0} (hu : u ≤ T) : ∀ᵐ ω ∂Q,
      (∫ s in Ioc 0 u, θ s ω ^ 2 ∂timeMeasure) = ∫ s in Ioc 0 u, Z s ω 1 ∂timeMeasure :=
    hn.mono fun ω hω ↦ setIntegral_congr_fun measurableSet_Ioc fun s hsu ↦ by
      dsimp only [θ]
      rw [neg_sq, Real.sq_sqrt (hω s (hsu.2.trans hu))]
  have hNovθ : ∫⁻ ω, ENNReal.ofReal (Real.exp (2⁻¹ *
      ∫ u in Ioc 0 T, θ u ω ^ 2 ∂timeMeasure)) ∂Q ≠ ∞ := by
    calc
      _ = ∫⁻ ω, ENNReal.ofReal (Real.exp (2⁻¹ *
          ∫ u in Ioc 0 T, Z u ω 1 ∂timeMeasure)) ∂Q :=
        lintegral_congr_ae ((henergy le_rfl).mono fun _ e ↦ by rw [e])
      _ ≠ ∞ := hNov
  let hf := memLp_trim_of_novikov T hθ hs hNovθ
  let φ := hf.toLp (Function.uncurry θ)
  let D (t : ℝ≥0) := contDoleansExp (⇑(itoProcessCLM hW T t φ)) θ t
  have hD {s t : ℝ≥0} (hst : s ≤ t) (ht : t ≤ T) : Q[D t | ℱ s] =ᵐ[Q] D s :=
    novikovDensity_condExp_ae_eq hW T hθ hs hNovθ hst ht
  have hrot (u : ℝ≥0) : itoProcessCLM hW T u φ =
      ∑ j, c j • itoProcessCLM (hB.filtered j) T u φ := by
    rw [itoProcessCLM_eq_condExpL2, hB.itoIntegralCLM_linearCombination c hc]
    simp only [Fin.sum_univ_two, map_add, map_smul, Submodule.coe_add, Submodule.coe_smul,
      itoProcessCLM_eq_condExpL2]
  have hmatch (u : ℝ≥0) (hu : u ≤ T) : normalizedRoughStock p x₀ Z u =ᵐ[Q] D u := by
    have hloc (j : Fin 2) : localItoMod (hB.filtered j) (hZ.diffusion u hu 0 j) u =ᵐ[Q]
        fun ω ↦ -(c j * itoProcessCLM (hB.filtered j) T u φ ω) := by
      let f (s : ℝ≥0) (ω : Ω) := (1 : ℝ) * hestonDiffusion p (Z s ω) 0 j
      have hfu : PathwiseSquareIntegrable ℱ u f := hZ.diffusion u hu 0 j
      have hfT : PathwiseSquareIntegrable ℱ T f := hZ.diffusion T le_rfl 0 j
      let φj := (-(c j)) • φ
      have hφj : ⇑φj =ᵐ[trimMeasureT (μ := Q) T ℱ] Function.uncurry f := by
        filter_upwards [Lp.coeFn_smul (-(c j)) φ, hf.coeFn_toLp] with z hj hz
        rw [hj, Pi.smul_apply, smul_eq_mul, hz]
        change -(c j) * -Real.sqrt (Z z.1 z.2 1) = 1 * (c j * Real.sqrt (Z z.1 z.2 1))
        ring
      have hhor := localItoMod_eq_of_le_horizon (hB.filtered j) (hBc j) hfu hfT hu
      have hmod := localItoMod_eq_continuousMod (hB.filtered j) (hBc j) hfT φj hφj
      have hlin : itoProcessCLM (hB.filtered j) T u φj =
          (-(c j)) • itoProcessCLM (hB.filtered j) T u φ := by
        exact map_smul (itoProcessCLM (hB.filtered j) T u) _ _
      filter_upwards [hhor, hmod,
        itoContinuousMod_modification (hB.filtered j) T (hBc j) φj hu,
        Lp.coeFn_smul (-(c j)) (itoProcessCLM (hB.filtered j) T u φ)] with ω h₁ h₂ h₃ h₄
      change localItoMod (hB.filtered j) hfu u ω = _
      calc
        _ = localItoMod (hB.filtered j) hfT u ω := h₁ u le_rfl
        _ = itoContinuousMod T (B j) φj u ω := h₂ u hu
        _ = itoProcessCLM (hB.filtered j) T u φj ω := h₃
        _ = _ := by rw [hlin, h₄, Pi.smul_apply, smul_eq_mul, neg_mul]
    have hsum : ∀ᵐ ω ∂Q,
        (∑ j, localItoMod (hB.filtered j) (hZ.diffusion u hu 0 j) u ω)
          = -(itoProcessCLM hW T u φ ω) := by
      have he := Lp.coeFn_finsetSum Finset.univ fun j ↦ c j • itoProcessCLM (hB.filtered j) T u φ
      filter_upwards [ae_all_iff.2 hloc, he, ae_all_iff.2 (fun j ↦
        Lp.coeFn_smul (c j) (itoProcessCLM (hB.filtered j) T u φ))] with ω hl he hj
      rw [hrot u, he, Finset.sum_apply, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hl j, hj j, Pi.smul_apply, smul_eq_mul]
    filter_upwards [hZ.equation u hu, hsum, henergy hu] with ω hω hsum hE
    have hVi : Integrable (fun s ↦ Z s ω 1) (timeMeasureT u) :=
      integrableOn_Ioc_of_continuousOn ((continuous_apply 1).comp (hZ.continuous ω)).continuousOn
    have hconst : (∫ _ : ℝ≥0, (p.r - p.q) ∂timeMeasureT u) = (p.r - p.q) * (u : ℝ) := by
      change (∫ _ in Ioc 0 u, p.r - p.q ∂timeMeasure) = _
      rw [setIntegral_timeMeasure_Ioc_eq_intervalIntegral zero_le (fun _ ↦ p.r - p.q),
        intervalIntegral.integral_const, NNReal.coe_zero, sub_zero, smul_eq_mul, mul_comm]
    have hdrift : (∫ s in Ioc 0 u, roughHestonKernel H (u - s) 0 * hestonDrift p (Z s ω) 0
        ∂timeMeasure) = (p.r - p.q) * (u : ℝ) - (∫ s in Ioc 0 u, Z s ω 1 ∂timeMeasure) / 2 := by
      change (∫ s, (1 : ℝ) * (p.r - p.q - Z s ω 1 / 2) ∂timeMeasureT u) =
        (p.r - p.q) * (u : ℝ) - (∫ s, Z s ω 1 ∂timeMeasureT u) / 2
      simp only [one_mul, div_eq_mul_inv]
      rw [integral_sub (integrable_const _) (hVi.mul_const _), hconst, integral_mul_const]
    change Real.exp (Z u ω 0 - x₀ - (p.r - p.q) * (u : ℝ)) =
      contDoleansExp (⇑(itoProcessCLM hW T u φ)) θ u ω
    rw [contDoleansExp, hE, hω 0, hdrift, hsum]
    simp only [Matrix.cons_val_zero]
    congr 1
    ring
  have ha (t : ℝ≥0) : StronglyMeasurable[ℱ t] (normalizedRoughStock p x₀ Z t) :=
    Real.continuous_exp.comp_stronglyMeasurable
      ((((continuous_apply 0).comp_stronglyMeasurable (hZ.adapted t)).sub
        stronglyMeasurable_const).sub stronglyMeasurable_const)
  refine ⟨fun t ↦ (ha (min t T)).mono (ℱ.mono (min_le_left _ _)), fun s t hst ↦ ?_⟩
  change Q[normalizedRoughStock p x₀ Z (min t T) | ℱ s] =ᵐ[Q]
    normalizedRoughStock p x₀ Z (min s T)
  by_cases hstT : s ≤ T
  · rw [min_eq_left hstT]
    exact (condExp_congr_ae (hmatch _ (min_le_right t T))).trans
      ((hD (le_min hst hstT) (min_le_right t T)).trans (hmatch s hstT).symm)
  · have hTs : T ≤ s := le_of_not_ge hstT
    rw [min_eq_right hTs, min_eq_right (hTs.trans hst)]
    have hi : Integrable (normalizedRoughStock p x₀ Z T) Q :=
      integrable_condExp.congr ((hD (s := T) (t := T) le_rfl le_rfl).trans (hmatch T le_rfl).symm)
    rw [condExp_of_stronglyMeasurable (ℱ.le s) ((ha T).mono (ℱ.mono hTs)) hi]

/-- Taking expectations in the fractional variance equation eliminates its square-root noise.
A uniform first absolute moment on `[0,T]` is enough: the noise has finite mean energy because
the fractional kernel is in `L²` and `(√v)² ≤ |v|`. No distributional hypothesis or continuity
of the mean is needed for this identity. -/
theorem IsRoughHestonState.mean_variance_volterra
    (hZ : IsRoughHestonState H p hB T x₀ v₀ Z)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hH : 0 < H)
    (hi : ∀ s ≤ T, Integrable (fun ω ↦ Z s ω 1) Q)
    (hb : ∃ C : ℝ, ∀ s ≤ T, (∫ ω, ‖Z s ω 1‖ ∂Q) ≤ C)
    {t : ℝ≥0} (ht : t ≤ T) :
    (∫ ω, Z t ω 1 ∂Q) = v₀ + ∫ s in Ioc 0 t, roughVarianceKernel H (t - s) *
      (p.kappa * (p.theta - ∫ ω, Z s ω 1 ∂Q)) ∂timeMeasure := by
  obtain ⟨C, hC⟩ := hb
  exact integral_eq_volterra_of_sqrt_noise (V := fun s ω ↦ Z s ω 1) hB hBc hH
    (fun ω ↦ (continuous_apply 1).comp (hZ.continuous ω))
    (fun s ↦ (measurable_pi_apply 1).comp ((hZ.adapted s).mono (ℱ.le s)).measurable)
    (fun s hs ↦ hi s (hs.trans ht)) (fun s hs ↦ hC s (hs.trans ht)) p.kappa p.theta v₀
    (hestonLoading p 1) (hZ.diffusion t ht 1) ((hZ.equation t ht).mono fun _ e ↦ e 1)

/-- The same equation for the mean of a rough variance alone: drift `κ (θ - v)` and diffusion
`ξ √v` on one Brownian motion. The volatility of variance `ξ` does not occur in it. -/
theorem _root_.MathFinLib.FilteredIto.IsVolterraSolution.mean_roughVariance_volterra
    {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {B : Unit → ℝ≥0 → Ω → ℝ}
    {hB : IsBrownianFamily B ℱ Q} {H κ θ ξ v₀ : ℝ} {T t : ℝ≥0} {V : ℝ≥0 → Ω → Unit → ℝ}
    (hV : IsVolterraSolution hB
      (convCoeff (roughVarianceKernel H) (fun _ v _ ↦ κ * (θ - v ())))
      (convCoeff (roughVarianceKernel H) (fun _ v _ _ ↦ ξ * Real.sqrt (v ())))
      T (fun _ _ _ ↦ v₀) V)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hH : 0 < H)
    (hi : ∀ s ≤ T, Integrable (fun ω ↦ V s ω ()) Q)
    (hb : ∃ C : ℝ, ∀ s ≤ T, (∫ ω, ‖V s ω ()‖ ∂Q) ≤ C) (ht : t ≤ T) :
    (∫ ω, V t ω () ∂Q) = v₀ + ∫ s in Ioc 0 t, roughVarianceKernel H (t - s) *
      (κ * (θ - ∫ ω, V s ω () ∂Q)) ∂timeMeasure := by
  obtain ⟨C, hC⟩ := hb
  exact integral_eq_volterra_of_sqrt_noise (V := fun s ω ↦ V s ω ()) hB hBc hH
    (fun ω ↦ (continuous_apply ()).comp (hV.continuous ω))
    (fun s ↦ (measurable_pi_apply ()).comp ((hV.adapted s).mono (ℱ.le s)).measurable)
    (fun s hs ↦ hi s (hs.trans ht)) (fun s hs ↦ hC s (hs.trans ht)) κ θ v₀ (fun _ ↦ ξ)
    (hV.diffusion t ht ()) ((hV.equation t ht).mono fun _ e ↦ e ())

/-- The continuous deterministic mean profile is obtained by Volterra iteration, and any
stochastic rough Heston solution with continuous mean and bounded first absolute moment must
have that profile up to `T`. Only the deterministic equation is asserted to have a solution. -/
theorem IsRoughHestonState.exists_mean_variance_profile
    (hZ : IsRoughHestonState H p hB T x₀ v₀ Z)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hH : 0 < H)
    (hi : ∀ s ≤ T, Integrable (fun ω ↦ Z s ω 1) Q)
    (hb : ∃ C : ℝ, ∀ s ≤ T, (∫ ω, ‖Z s ω 1‖ ∂Q) ≤ C)
    (hm : Continuous fun t ↦ ∫ ω, Z t ω 1 ∂Q) :
    ∃ m : ℝ≥0 → ℝ, Continuous m ∧
      (∀ t, m t = v₀ + ∫ s in Ioc 0 t, roughVarianceKernel H (t - s) *
        (p.kappa * (p.theta - m s)) ∂timeMeasure) ∧
      ∀ t ≤ T, (∫ ω, Z t ω 1 ∂Q) = m t := by
  let g (_ : ℝ≥0) (v : ℝ) := p.kappa * (p.theta - v)
  have hg : Continuous (Function.uncurry g) := by
    dsimp only [Function.uncurry, g]
    fun_prop
  have hL (s : ℝ≥0) (a b : ℝ) : |g s a - g s b| ≤ |p.kappa| * |a - b| := by
    dsimp only [g]
    rw [show p.kappa * (p.theta - a) - p.kappa * (p.theta - b) = p.kappa * (b - a) by ring,
      abs_mul, abs_sub_comm b a]
  obtain ⟨m, hmc, hme, -⟩ := Volterra.exists_volterra (p := fun _ ↦ v₀)
    (measurable_roughVarianceKernel H) (roughVarianceKernel_integrableOn hH)
    continuous_const hg (fun R ↦ ⟨|p.kappa|, abs_nonneg _, fun s _ ↦ hL s⟩)
  exact ⟨m, hmc, hme, Volterra.eq_of_volterra (p := fun _ ↦ v₀)
    (measurable_roughVarianceKernel H) (roughVarianceKernel_integrableOn hH) hg
    (abs_nonneg _) (fun s _ ↦ hL s) hm hmc
    (fun _ ht ↦ IsRoughHestonState.mean_variance_volterra hZ hBc hH hi hb ht)
    (fun t _ ↦ hme t)⟩

private theorem re_laplaceRhs_real (p : Parameters) (u z : ℝ) :
    (laplaceRhs p (u : ℂ) (z : ℂ)).re =
      laplaceA p * z ^ 2 + (p.rho * p.xi * u - p.kappa) * z + (u ^ 2 - u) / 2 := by
  have h : laplaceRhs p (u : ℂ) (z : ℂ) =
      ((laplaceA p * z ^ 2 + (p.rho * p.xi * u - p.kappa) * z + (u ^ 2 - u) / 2 : ℝ) : ℂ) := by
    unfold laplaceRhs laplaceB laplaceConstant
    push_cast
    rfl
  rw [h, Complex.ofReal_re]

private theorem roughRiccati_clipped_lipschitz (p : Parameters) (u : ℝ) {A : ℝ} (hA : 0 ≤ A) :
    ∀ x y : ℝ, |(laplaceRhs p (u : ℂ) (clampM A x : ℂ)).re
      - (laplaceRhs p (u : ℂ) (clampM A y : ℂ)).re|
        ≤ (|p.rho * p.xi * u - p.kappa| + |laplaceA p| * (A + A)) * |x - y| := by
  intro x y
  rw [re_laplaceRhs_real, re_laplaceRhs_real]
  let b := p.rho * p.xi * u - p.kappa
  let a := laplaceA p
  let v := clampM A x
  let w := clampM A y
  change |(a * v ^ 2 + b * v + _) - (a * w ^ 2 + b * w + _)| ≤ (|b| + |a| * (A + A)) * _
  rw [show (a * v ^ 2 + b * v + (u ^ 2 - u) / 2) - (a * w ^ 2 + b * w + (u ^ 2 - u) / 2) =
      (b + a * (v + w)) * (v - w) by ring, abs_mul]
  refine mul_le_mul ?_ (abs_clampM_sub_le A x y) (abs_nonneg _) (by positivity)
  calc
    |b + a * (v + w)| ≤ |b| + |a| * |v + w| := by
      simpa only [abs_mul] using abs_add_le b (a * (v + w))
    _ ≤ |b| + |a| * (A + A) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left
        ((abs_add_le v w).trans (add_le_add (clampM_abs_le hA x) (clampM_abs_le hA y)))
        (abs_nonneg _))

/-- The real Heston Riccati polynomial, convolved with the fractional kernel, has a continuous
solution on a positive horizon. Any two continuous solutions agree on their common interval
here. The proof first solves a clipped equation with the globally Lipschitz Picard theorem,
then uses continuity at zero to remove the clipping on a short interval. -/
theorem exists_roughRiccatiVolterra_real (p : Parameters) (u : ℝ) {H : ℝ} (hH : 0 < H) :
    ∃ R : ℝ≥0, 0 < R ∧ ∃ ψ : ℝ≥0 → ℝ, Continuous ψ ∧
      (∀ t ≤ R, ψ t = ∫ s in Ioc 0 t, roughVarianceKernel H (t - s) *
        (laplaceRhs p (u : ℂ) (ψ s : ℂ)).re ∂timeMeasure) ∧
      ∀ φ : ℝ≥0 → ℝ, Continuous φ →
        (∀ t ≤ R, φ t = ∫ s in Ioc 0 t, roughVarianceKernel H (t - s) *
          (laplaceRhs p (u : ℂ) (φ s : ℂ)).re ∂timeMeasure) → ∀ t ≤ R, ψ t = φ t := by
  let g (A : ℝ) (_ : ℝ≥0) (z : ℝ) := (laplaceRhs p (u : ℂ) (clampM A z : ℂ)).re
  let L (A : ℝ) := |p.rho * p.xi * u - p.kappa| + |laplaceA p| * (A + A)
  have hg (A : ℝ) : Continuous (Function.uncurry (g A)) := by
    dsimp only [Function.uncurry, g]
    simp_rw [re_laplaceRhs_real]
    have hm : Continuous fun z : ℝ≥0 × ℝ ↦ clampM A z.2 :=
      (continuous_clampM A).comp continuous_snd
    fun_prop
  have hL (A : ℝ) (hA : 0 ≤ A) : 0 ≤ L A :=
    add_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) (add_nonneg hA hA))
  have hcon (A : ℝ) (hA : 0 ≤ A) (s : ℝ≥0) (a b : ℝ) :
      |g A s a - g A s b| ≤ L A * |a - b| := roughRiccati_clipped_lipschitz p u hA a b
  obtain ⟨ψ, hψc, hψ, -⟩ := Volterra.exists_volterra (p := fun _ ↦ 0)
    (measurable_roughVarianceKernel H) (roughVarianceKernel_integrableOn hH) continuous_const
    (hg 1) (fun _ ↦ ⟨L 1, hL 1 zero_le_one, fun s _ ↦ hcon 1 zero_le_one s⟩)
  have hψ₀ : ψ 0 = 0 := by simpa using hψ 0
  have hnear : ∀ᶠ s in 𝓝 (0 : ℝ≥0), |ψ s| < 1 :=
    hψc.abs.continuousAt.eventually (Iio_mem_nhds (by simp [hψ₀]))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hnear
  let R : ℝ≥0 := ⟨ε / 2, (half_pos hε).le⟩
  have hsmall (s : ℝ≥0) (hs : s ≤ R) : |ψ s| ≤ 1 := by
    refine (hball ?_).le
    rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg (NNReal.coe_nonneg s)]
    exact (NNReal.coe_le_coe.2 hs).trans_lt (half_lt_self hε)
  have hform {A : ℝ} {f : ℝ≥0 → ℝ} {t : ℝ≥0} (hf : ∀ s ≤ t, |f s| ≤ A) :
      (∫ s in Ioc 0 t, roughVarianceKernel H (t - s) * g A s (f s) ∂timeMeasure) =
      ∫ s in Ioc 0 t, roughVarianceKernel H (t - s) *
        (laplaceRhs p (u : ℂ) (f s : ℂ)).re ∂timeMeasure :=
    setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
      dsimp only [g]
      rw [clampM_eq_self (hf s hs.2)]
  have hsol (t : ℝ≥0) (ht : t ≤ R) :
      ψ t = ∫ s in Ioc 0 t, roughVarianceKernel H (t - s) *
        (laplaceRhs p (u : ℂ) (ψ s : ℂ)).re ∂timeMeasure := by
    rw [hψ t, zero_add, hform (fun s hs ↦ hsmall s (hs.trans ht))]
  refine ⟨R, NNReal.coe_pos.1 (half_pos hε), ψ, hψc, hsol, fun φ hφc hφ ↦ ?_⟩
  obtain ⟨A, hA⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := R)).exists_bound_of_continuousOn
    hφc.continuousOn
  let M := max 1 A
  have hM : 0 ≤ M := (zero_le_one : (0 : ℝ) ≤ 1).trans (le_max_left _ _)
  have hψm (s : ℝ≥0) (hs : s ≤ R) : |ψ s| ≤ M := (hsmall s hs).trans (le_max_left _ _)
  have hφm (s : ℝ≥0) (hs : s ≤ R) : |φ s| ≤ M :=
    (hA s ⟨zero_le, hs⟩).trans (le_max_right _ _)
  refine Volterra.eq_of_volterra (p := fun _ ↦ 0) (R := R)
    (measurable_roughVarianceKernel H) (roughVarianceKernel_integrableOn hH)
    (hg M) (hL M hM) (fun s _ ↦ hcon M hM s) hψc hφc (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · rw [zero_add, hform (fun s hs ↦ hψm s (hs.trans ht))]
    exact hsol t ht
  · rw [zero_add, hform (fun s hs ↦ hφm s (hs.trans ht))]
    exact hφ t ht

/-- In a market quoting the spot of a given fractional Heston solution, with zero dividends
and its constant-rate cash account, the variance Novikov condition certifies the equivalent
candidate law as a pricing measure. -/
theorem IsRoughHestonState.isPricingMeasure_of_novikov {M : Market Unit Ω}
    {hBM : IsBrownianFamily B M.𝓕 Q} (hZ : IsRoughHestonState H p hBM T x₀ v₀ Z)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hρ : |p.rho| ≤ 1)
    (hn : ∀ᵐ ω ∂Q, ∀ t ≤ T, 0 ≤ Z t ω 1)
    (hNov : ∫⁻ ω, ENNReal.ofReal (Real.exp (2⁻¹ *
      ∫ u in Ioc 0 T, Z u ω 1 ∂timeMeasure)) ∂Q ≠ ∞)
    (hQ : IsEquivProbMeasure M.P Q) (hq : p.q = 0) (hN : M.IsMoneyMarket p.r)
    (hS : ∀ t ≤ T, M.asset () t =ᵐ[Q] fun ω ↦ Real.exp (Z t ω 0)) :
    M.IsPricingMeasure T Q := by
  refine .of_isEquivProbMeasure hQ fun i ↦ ?_
  cases i
  refine ((hZ.martingale_normalizedRoughStock_of_novikov hBc hρ hn hNov).smul (Real.exp x₀)).congr
    (fun t ↦ (M.stronglyAdapted_deflated () (min t T)).mono (M.𝓕.mono (min_le_left _ _)))
    fun t ↦ ?_
  filter_upwards [hS _ (min_le_right t T)] with ω he
  change Real.exp x₀ * normalizedRoughStock p x₀ Z (min t T) ω = M.deflated () (min t T) ω
  rw [Market.deflated, hN.numeraire_eq, he, normalizedRoughStock, ← Real.exp_add,
    ← Real.exp_sub, hq, sub_zero]
  congr 1
  ring

end MathFinLib.Heston
