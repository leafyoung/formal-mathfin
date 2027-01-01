/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.StochVol.RoughHeston
public import MathFinLib.Probability.Analysis.ContinuousPathTightness
public import MathFinLib.Probability.Brownian.SDE.FractionalDriftResolvent
public import MathFinLib.Probability.Brownian.SDE.ScalarSolution
public import MathFinLib.Probability.Brownian.SDE.VolterraExistence

/-!
# Lipschitz approximations of rough Heston variance

Below the cutoff `δ` the approximating drift is `κ * θ` and the approximating diffusion
vanishes. In particular the drift is inward there when `κ * θ ≥ 0`. These are coefficient
boundary conditions, not a proof that the approximating paths are nonnegative. The bounds
on deterministic-time moments and increments use common growth, not the cutoff-dependent
Lipschitz constants. They give tightness on continuous path space, not identification of a
limiting weak solution.

## Main definitions

* `roughVarianceDriftApprox`, `roughVarianceDiffusionApprox`: the shifted drift and square root.

## Main results

* `roughVarianceApprox_boundary`: the values of both coefficients below the cutoff.
* `roughVarianceDriftApprox_error`, `roughVarianceDiffusionApprox_error`: uniform errors against
  the positive-part coefficients.
* `roughVarianceApprox_error_heston`: the same bounds for the actual Heston variance row on
  nonnegative states.
* `lipschitzWith_roughVarianceDriftApprox`, `lipschitzWith_roughVarianceDiffusionApprox`:
  global Lipschitz bounds.
* `exists_roughVarianceApprox`: a solution for the normalized variance kernel on the given
  Brownian filtration, with all nonnegative moments bounded on each finite time interval.
* `exists_roughVarianceApprox_family`: solutions at all positive cutoffs whose deterministic-time
  moments of order at least two have one bound per horizon, uniform in the cutoff.
* `roughVarianceApprox_family_increment_bound`: moments of increments for the same families,
  with a cutoff-independent bound proportional to `(t - s) ^ ((2 * H) * (p / 2))`.
* `roughVarianceApprox_drift_recovery`: applying the first-kind resolvent to the drift term of
  an actual cutoff solution recovers the unweighted drift pathwise.
* `roughVarianceApprox_family_tight`: the continuous path laws of the cutoff family are tight
  on every compact horizon.

## References

* [E. Abi Jaber, M. Larsson and S. Pulido, *Affine Volterra processes*][AbiJaberLarssonPulido2019],
  the Lipschitz existence theorem (Theorem 3.3) and the boundary conditions (Theorem 3.6).

## Tags

rough Heston, square-root variance, Lipschitz approximation, stochastic Volterra equation,
MSC 60H10, MSC 91G20, JEL G13
-/

@[expose] public section

noncomputable section

namespace MathFinLib.Heston

open MeasureTheory ProbabilityTheory FilteredIto Set
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open scoped NNReal ENNReal

/-- Shift the positive part in the variance drift by `δ`. -/
def roughVarianceDriftApprox (κ θ δ v : ℝ) : ℝ := κ * (θ - max (v - δ) 0)

/-- Clip the square root at `δ` and subtract its value at the cutoff. -/
def roughVarianceDiffusionApprox (ξ δ v : ℝ) : ℝ := ξ * (Real.sqrt (max δ v) - Real.sqrt δ)

/-- Below the cutoff the volatility is zero and the drift is constant. -/
theorem roughVarianceApprox_boundary {κ θ ξ δ v : ℝ} (hv : v ≤ δ) :
    roughVarianceDriftApprox κ θ δ v = κ * θ ∧ roughVarianceDiffusionApprox ξ δ v = 0 := by
  simp [roughVarianceDriftApprox, roughVarianceDiffusionApprox,
    max_eq_right (sub_nonpos.mpr hv), max_eq_left hv]

/-- The drift differs from the positive-part Heston drift by at most `|κ| δ`. -/
theorem roughVarianceDriftApprox_error (κ θ v : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    |roughVarianceDriftApprox κ θ δ v - κ * (θ - max v 0)| ≤ |κ| * δ := by
  rw [roughVarianceDriftApprox, show κ * (θ - max (v - δ) 0) - κ * (θ - max v 0) =
    κ * (max v 0 - max (v - δ) 0) by ring, abs_mul]
  have h := abs_max_sub_max_le_abs v (v - δ) (0 : ℝ)
  rw [show v - (v - δ) = δ by ring, abs_of_nonneg hδ] at h
  exact mul_le_mul_of_nonneg_left h (abs_nonneg κ)

/-- The diffusion differs from the positive-part square root by at most `|ξ| √δ`. -/
theorem roughVarianceDiffusionApprox_error (ξ v : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    |roughVarianceDiffusionApprox ξ δ v - ξ * Real.sqrt (max v 0)| ≤ |ξ| * Real.sqrt δ := by
  by_cases hv : v ≤ δ
  · rw [(roughVarianceApprox_boundary (κ := 0) (θ := 0) (ξ := ξ) hv).2,
      zero_sub, abs_neg, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (max_le hv hδ)) (abs_nonneg ξ)
  · have hv' := le_of_not_ge hv
    rw [roughVarianceDiffusionApprox, max_eq_right hv', max_eq_left (hδ.trans hv'),
      show ξ * (Real.sqrt v - Real.sqrt δ) - ξ * Real.sqrt v = -(ξ * Real.sqrt δ) by ring,
      abs_neg, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]

/-- On a nonnegative variance state, the scalar cutoff approximates the actual Heston variance
drift and its loading on the first Brownian motion. The second loading is zero in Heston. -/
theorem roughVarianceApprox_error_heston (p : Parameters) (z : Fin 2 → ℝ) {δ : ℝ}
    (hδ : 0 ≤ δ) (hz : 0 ≤ z 1) :
    |roughVarianceDriftApprox p.kappa p.theta δ (z 1) - hestonDrift p z 1| ≤ |p.kappa| * δ ∧
    |roughVarianceDiffusionApprox p.xi δ (z 1) - hestonDiffusion p z 1 0| ≤
      |p.xi| * Real.sqrt δ := by
  constructor
  · simpa [hestonDrift, max_eq_left hz] using
      roughVarianceDriftApprox_error p.kappa p.theta (z 1) hδ
  · simpa [hestonDiffusion, hestonLoading, max_eq_left hz] using
      roughVarianceDiffusionApprox_error p.xi (z 1) hδ

/-- The drift approximation is globally Lipschitz with constant `|κ|`. -/
theorem lipschitzWith_roughVarianceDriftApprox (κ θ δ : ℝ) :
    LipschitzWith ‖κ‖₊ (roughVarianceDriftApprox κ θ δ) := by
  refine LipschitzWith.of_dist_le_mul fun v w ↦ ?_
  simp only [Real.dist_eq, coe_nnNorm, Real.norm_eq_abs, roughVarianceDriftApprox]
  rw [show κ * (θ - max (v - δ) 0) - κ * (θ - max (w - δ) 0) =
    κ * (max (w - δ) 0 - max (v - δ) 0) by ring, abs_mul, abs_sub_comm v w]
  have h := abs_max_sub_max_le_abs (w - δ) (v - δ) (0 : ℝ)
  rw [show w - δ - (v - δ) = w - v by ring] at h
  exact mul_le_mul_of_nonneg_left h (abs_nonneg κ)

/-- The diffusion approximation is globally Lipschitz with constant `|ξ| / (2 √δ)`. -/
theorem lipschitzWith_roughVarianceDiffusionApprox (ξ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    LipschitzWith (Real.toNNReal (|ξ| / (2 * Real.sqrt δ))) (roughVarianceDiffusionApprox ξ δ) := by
  have hpos := Real.sqrt_pos.2 hδ
  have hk : 0 ≤ |ξ| / (2 * Real.sqrt δ) := by positivity
  refine LipschitzWith.of_dist_le_mul fun v w ↦ ?_
  simp only [Real.dist_eq, Real.coe_toNNReal _ hk, roughVarianceDiffusionApprox]
  rw [show ξ * (Real.sqrt (max δ v) - Real.sqrt δ) -
    ξ * (Real.sqrt (max δ w) - Real.sqrt δ) =
    ξ * (Real.sqrt (max δ v) - Real.sqrt (max δ w)) by ring, abs_mul]
  have hd : 0 < 2 * Real.sqrt δ := by positivity
  have hden : 2 * Real.sqrt δ ≤ Real.sqrt (max δ v) + Real.sqrt (max δ w) := by
    rw [two_mul]
    exact add_le_add (Real.sqrt_le_sqrt (le_max_left δ v))
      (Real.sqrt_le_sqrt (le_max_left δ w))
  have habs : |Real.sqrt (max δ v) - Real.sqrt (max δ w)| ≤ |v - w| / (2 * Real.sqrt δ) := by
    apply (le_div_iff₀ hd).2
    calc
      _ ≤ |Real.sqrt (max δ v) - Real.sqrt (max δ w)| *
          (Real.sqrt (max δ v) + Real.sqrt (max δ w)) :=
        mul_le_mul_of_nonneg_left hden (abs_nonneg _)
      _ = |max δ v - max δ w| := by
        rw [← abs_of_nonneg (hd.le.trans hden), ← abs_mul]
        congr 1
        rw [show (Real.sqrt (max δ v) - Real.sqrt (max δ w)) *
            (Real.sqrt (max δ v) + Real.sqrt (max δ w)) =
            Real.sqrt (max δ v) ^ 2 - Real.sqrt (max δ w) ^ 2 by ring,
          Real.sq_sqrt (hδ.le.trans (le_max_left δ v)),
          Real.sq_sqrt (hδ.le.trans (le_max_left δ w))]
      _ ≤ |v - w| := by
        simpa only [max_comm δ v, max_comm δ w] using abs_max_sub_max_le_abs v w δ
  exact (mul_le_mul_of_nonneg_left habs (abs_nonneg ξ)).trans_eq (by ring)

/-- A cutoff-independent growth bound for the scalar coefficients, valid at every nonnegative
cutoff. This is a deterministic estimate, not a bound on stochastic moments. -/
theorem roughVarianceApprox_growth (κ θ ξ v : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    |roughVarianceDriftApprox κ θ δ v| ≤ |κ| * (|θ| + |v|) ∧
    |roughVarianceDiffusionApprox ξ δ v| ≤ |ξ| * (|v| + 1) := by
  have hv : max v 0 ≤ |v| := max_le (le_abs_self v) (abs_nonneg v)
  have hs : Real.sqrt (max v 0) ≤ |v| + 1 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, hv.trans ?_⟩
    nlinarith [abs_nonneg v, sq_nonneg |v|]
  constructor
  · rw [roughVarianceDriftApprox, abs_mul, sub_eq_add_neg]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg κ)
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_neg, abs_of_nonneg (le_max_right (v - δ) 0)]
    exact (max_le_max (sub_le_self v hδ) le_rfl).trans hv
  · by_cases hvδ : v ≤ δ
    · rw [(roughVarianceApprox_boundary (κ := κ) (θ := θ) (ξ := ξ) hvδ).2, abs_zero]
      positivity
    · have hvδ' := le_of_not_ge hvδ
      rw [roughVarianceDiffusionApprox, max_eq_right hvδ', abs_mul,
        abs_of_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt hvδ'))]
      exact mul_le_mul_of_nonneg_left
        ((sub_le_self _ (Real.sqrt_nonneg δ)).trans
          ((Real.sqrt_le_sqrt (le_max_left v 0)).trans hs)) (abs_nonneg ξ)

/-- The two scalar approximants, expressed on the one-coordinate state and driven by one
Brownian coordinate, meet the jointly measurable Lipschitz coefficient conditions. -/
theorem isLipschitzCoeff_roughVarianceApprox (κ θ ξ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    IsLipschitzCoeff
      (fun _ (x : Unit → ℝ) (_ : Unit) ↦ roughVarianceDriftApprox κ θ δ (x ()))
      (fun _ x (_ _ : Unit) ↦ roughVarianceDiffusionApprox ξ δ (x ())) :=
  isLipschitzCoeff_scalar (lipschitzWith_roughVarianceDriftApprox κ θ δ)
    (fun _ ↦ lipschitzWith_roughVarianceDiffusionApprox ξ hδ)

/-- The common growth bound in the norms of the one-coordinate equation. -/
private theorem roughVarianceApprox_enorm_growth (κ θ ξ : ℝ) (δ : {δ : ℝ // 0 < δ})
    (x : Unit → ℝ) :
    ‖fun _ : Unit ↦ roughVarianceDriftApprox κ θ δ.1 (x ())‖ₑ +
      ‖fun _ _ : Unit ↦ roughVarianceDiffusionApprox ξ δ.1 (x ())‖ₑ ≤
      ENNReal.ofReal (|κ| * max |θ| 1 + |ξ|) * (‖x‖ₑ + 1) := by
  let L : ℝ := |κ| * max |θ| 1 + |ξ|
  have hL : 0 ≤ L := by dsimp [L]; positivity
  let v := x ()
  obtain ⟨hd, hs⟩ := roughVarianceApprox_growth κ θ ξ v δ.2.le
  have hmul := mul_le_mul_of_nonneg_right (le_max_right |θ| (1 : ℝ)) (abs_nonneg v)
  rw [one_mul] at hmul
  have hθ : |θ| + |v| ≤ max |θ| 1 * (|v| + 1) :=
    (add_le_add (le_max_left |θ| 1) hmul).trans_eq (by ring)
  have h : |roughVarianceDriftApprox κ θ δ.1 v| + |roughVarianceDiffusionApprox ξ δ.1 v|
      ≤ L * (|v| + 1) :=
    (add_le_add (hd.trans (mul_le_mul_of_nonneg_left hθ (abs_nonneg κ))) hs).trans_eq (by
      dsimp [L]
      ring)
  have he := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _), ENNReal.ofReal_mul hL,
    ENNReal.ofReal_add (abs_nonneg _) zero_le_one, ENNReal.ofReal_one] at he
  have hσ : ‖fun _ _ : Unit ↦ roughVarianceDiffusionApprox ξ δ.1 (x ())‖ₑ =
      ‖roughVarianceDiffusionApprox ξ δ.1 (x ())‖ₑ := by
    simp only [← ofReal_norm, pi_norm_const]
  rw [enorm_unit (fun _ : Unit ↦ roughVarianceDriftApprox κ θ δ.1 (x ())), enorm_unit x, hσ]
  simpa only [v, L, ← ofReal_norm, Real.norm_eq_abs] using he

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Unit → ℝ≥0 → Ω → ℝ}

/-- Each positive cutoff gives an actual solution of the scalar variance equation with the
normalized fractional kernel. The state is read at its sole coordinate `()`. The solution
is continuous and adapted, starts from `v₀` almost surely, and has bounded moments on finite
horizons for this cutoff. Nonnegativity of its paths is not asserted. -/
theorem exists_roughVarianceApprox (hB : IsBrownianFamily B ℱ μ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    {H δ : ℝ} (hH : 0 < H) (hH₂ : H ≤ 1 / 2) (hδ : 0 < δ) (κ θ ξ v₀ : ℝ) :
    ∃ X : ℝ≥0 → Ω → Unit → ℝ,
      (∀ T, IsVolterraSolution hB
        (convCoeff (roughVarianceKernel H) (fun _ x _ ↦ roughVarianceDriftApprox κ θ δ (x ())))
        (convCoeff (roughVarianceKernel H) (fun _ x _ _ ↦ roughVarianceDiffusionApprox ξ δ (x ())))
        T (fun _ _ _ ↦ v₀) X) ∧
      (∀ᵐ ω ∂μ, X 0 ω () = v₀) ∧
      ∀ q : ℝ, 0 ≤ q → ∀ T : ℝ≥0, ∃ M : ℝ≥0∞, M ≠ ∞ ∧
        ∀ t ≤ T, ∫⁻ ω, ‖X t ω ()‖ₑ ^ q ∂μ ≤ M := by
  obtain ⟨X, hX, hM⟩ := exists_isVolterraSolution_of_isLipschitzCoeff hB hBc h0
    (isVolterraKernel_roughVarianceKernel hH hH₂) (isLipschitzCoeff_roughVarianceApprox κ θ ξ hδ)
    (g := fun _ _ ↦ v₀) continuous_const
  refine ⟨X, hX, ((hX 0).zero_ae hBc).mono (fun ω h ↦ congrFun h ()), ?_⟩
  simpa only [enorm_unit] using hM

/-- On one Brownian basis there are cutoff solutions for all `δ > 0`, with a bound on each
moment of order at least two uniform over both the cutoff and deterministic times in a compact
horizon. The estimate does not use a uniform Lipschitz constant or assume path nonnegativity. -/
theorem exists_roughVarianceApprox_family (hB : IsBrownianFamily B ℱ μ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    {H : ℝ} (hH : 0 < H) (hH₂ : H ≤ 1 / 2) (κ θ ξ v₀ : ℝ) :
    ∃ X : {δ : ℝ // 0 < δ} → ℝ≥0 → Ω → Unit → ℝ,
      (∀ δ T, IsVolterraSolution hB
        (convCoeff (roughVarianceKernel H) (fun _ x _ ↦ roughVarianceDriftApprox κ θ δ.1 (x ())))
        (convCoeff (roughVarianceKernel H) (fun _ x _ _ ↦
          roughVarianceDiffusionApprox ξ δ.1 (x ()))) T (fun _ _ _ ↦ v₀) (X δ)) ∧
      (∀ δ, ∀ᵐ ω ∂μ, X δ 0 ω () = v₀) ∧
      ∀ p : ℝ, 2 ≤ p → ∀ T : ℝ≥0, ∃ M : ℝ≥0∞, M ≠ ∞ ∧
        ∀ δ t, t ≤ T → ∫⁻ ω, ‖X δ t ω ()‖ₑ ^ p ∂μ ≤ M := by
  choose X hX hzero hM using fun δ : {δ : ℝ // 0 < δ} ↦
    exists_roughVarianceApprox hB hBc h0 hH hH₂ δ.2 κ θ ξ v₀
  refine ⟨X, hX, hzero, fun p hp T ↦ ?_⟩
  have hc (δ : {δ : ℝ // 0 < δ}) := (isLipschitzCoeff_roughVarianceApprox κ θ ξ δ.2 0).choose_spec
  have hK := isVolterraKernel_roughVarianceKernel hH hH₂
  obtain ⟨M, hMfin, hbound⟩ := IsVolterraSolution.exists_uniform_moment_bound (hB := hB)
    hBc hp hK.measurable (hK.lintegral_sq_ne_top T)
    (fun δ ↦ (hc δ).measurable_drift) (fun δ ↦ (hc δ).measurable_diffusion)
    ENNReal.ofReal_ne_top (fun δ _ x ↦ roughVarianceApprox_enorm_growth κ θ ξ δ x)
    (fun δ ↦ hX δ T) (fun δ ↦ by simpa only [enorm_unit] using hM δ p (zero_le_two.trans hp) T)
  exact ⟨M, hMfin, fun δ t ht ↦ by simpa only [enorm_unit] using hbound δ t ht⟩

/-- Any family of cutoff solutions sharing a deterministic-time moment bound of order `p ≥ 2`
on `[0, T]` also shares an increment moment bound of order `p` on that horizon. In particular
this applies to the very same processes from `exists_roughVarianceApprox_family`. -/
theorem roughVarianceApprox_family_increment_bound (hB : IsBrownianFamily B ℱ μ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    {H : ℝ} (hH : 0 < H) (hH₂ : H ≤ 1 / 2) (κ θ ξ v₀ : ℝ)
    {X : {δ : ℝ // 0 < δ} → ℝ≥0 → Ω → Unit → ℝ} {T : ℝ≥0} {p : ℝ} (hp : 2 ≤ p)
    (hX : ∀ δ, IsVolterraSolution hB
      (convCoeff (roughVarianceKernel H) (fun _ x _ ↦ roughVarianceDriftApprox κ θ δ.1 (x ())))
      (convCoeff (roughVarianceKernel H) (fun _ x _ _ ↦ roughVarianceDiffusionApprox ξ δ.1 (x ())))
      T (fun _ _ _ ↦ v₀) (X δ))
    {M : ℝ≥0∞} (hMfin : M ≠ ∞) (hM : ∀ δ t, t ≤ T → ∫⁻ ω, ‖X δ t ω ()‖ₑ ^ p ∂μ ≤ M) :
    ∃ C : ℝ≥0, ∀ δ s t, s ≤ t → t ≤ T →
      ∫⁻ ω, ‖X δ t ω () - X δ s ω ()‖ₑ ^ p ∂μ
        ≤ C * ((t - s : ℝ≥0) : ℝ≥0∞) ^ ((2 * H) * (p / 2)) := by
  have hc (δ : {δ : ℝ // 0 < δ}) := (isLipschitzCoeff_roughVarianceApprox κ θ ξ δ.2 0).choose_spec
  obtain ⟨C, hC⟩ := IsVolterraSolution.exists_uniform_increment_bound (hB := hB)
    hBc hp (isVolterraKernel_roughVarianceKernel hH hH₂)
    (fun δ ↦ (hc δ).measurable_drift) (fun δ ↦ (hc δ).measurable_diffusion)
    ENNReal.ofReal_ne_top (fun δ _ _ x ↦ roughVarianceApprox_enorm_growth κ θ ξ δ x)
    hX hMfin (fun δ t ht ↦ by simpa only [enorm_unit] using hM δ t ht)
  exact ⟨C, fun δ s t hst ht ↦ by simpa only [enorm_unit, Pi.sub_apply] using hC δ s t hst ht⟩

/-- For each path of a rough cutoff solution, the resolvent removes the memory kernel from its
drift term. The inner drift integral is integrable at every observation time; the identity
does not interchange the resolvent with the noise term. -/
theorem roughVarianceApprox_drift_recovery (hB : IsBrownianFamily B ℱ μ)
    {H : ℝ} (hH : 0 < H) (hH₂ : H < 1 / 2) (κ θ ξ δ v₀ : ℝ)
    {X : ℝ≥0 → Ω → Unit → ℝ} {T t : ℝ≥0} (ht : t ≤ T)
    (hX : IsVolterraSolution hB
      (convCoeff (roughVarianceKernel H) (fun _ x _ ↦ roughVarianceDriftApprox κ θ δ (x ())))
      (convCoeff (roughVarianceKernel H) (fun _ x _ _ ↦ roughVarianceDiffusionApprox ξ δ (x ())))
      T (fun _ _ _ ↦ v₀) X) (ω : Ω) :
    let b (s : ℝ≥0) := roughVarianceDriftApprox κ θ δ (X s ω ())
    let L := fractionalResolventMeasure (H + 1 / 2)
    (∀ u ≤ t, IntegrableOn (fun s ↦ roughVarianceKernel H (t - u - s) * b s)
      (Ioc 0 (t - u)) timeMeasure) ∧
    (∫ u in Ioc 0 t,
      (∫ s in Ioc 0 (t - u), roughVarianceKernel H (t - u - s) * b s ∂timeMeasure) ∂L) =
      ∫ s in Ioc 0 t, b s ∂timeMeasure := by
  intro b L
  have hb₀ : Continuous (fun s ↦ X s ω ()) := (continuous_apply ()).comp (hX.continuous ω)
  have hb : Continuous b := by
    change Continuous (fun s ↦ κ * (θ - max (X s ω () - δ) 0))
    exact continuous_const.mul (continuous_const.sub ((hb₀.sub continuous_const).max
      continuous_const))
  refine ⟨fun u _ ↦ ?_, ?_⟩
  · simpa only [convCoeff, Pi.smul_apply, smul_eq_mul] using
      hX.drift (t - u) (tsub_le_self.trans ht) () ω
  · exact integral_fractionalResolvent_drift_convolution (α := H + 1 / 2)
      (by linarith only [hH]) (by linarith only [hH₂]) hb.measurable
      ((hb.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self)

/-- The laws of a family of cutoff variance solutions are tight on `C([0,T], ℝ)` if the
family has uniform deterministic-time moments of order `2/H`. This order makes the common
increment exponent exactly `2`. The tightness applies to the original continuous paths. -/
theorem roughVarianceApprox_family_tight (hB : IsBrownianFamily B ℱ μ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    {H : ℝ} (hH : 0 < H) (hH₂ : H ≤ 1 / 2) (κ θ ξ v₀ : ℝ)
    {X : {δ : ℝ // 0 < δ} → ℝ≥0 → Ω → Unit → ℝ} {T : ℝ≥0}
    (hX : ∀ δ, IsVolterraSolution hB
      (convCoeff (roughVarianceKernel H) (fun _ x _ ↦ roughVarianceDriftApprox κ θ δ.1 (x ())))
      (convCoeff (roughVarianceKernel H) (fun _ x _ _ ↦ roughVarianceDiffusionApprox ξ δ.1 (x ())))
      T (fun _ _ _ ↦ v₀) (X δ))
    {M : ℝ≥0∞} (hMfin : M ≠ ∞) (hM : ∀ δ t, t ≤ T → ∫⁻ ω, ‖X δ t ω ()‖ₑ ^ (2 / H) ∂μ ≤ M) :
    ∃ U : {δ : ℝ // 0 < δ} → Ω → C(Icc (0 : ℝ≥0) T, ℝ),
      (∀ δ ω t, U δ ω t = X δ t.1 ω ()) ∧ IsTightMeasureSet (range fun δ ↦ μ.map (U δ)) := by
  have hp : 2 ≤ 2 / H := (le_div_iff₀ hH).2 (by linarith only [hH₂])
  have he : 2 * H * ((2 / H) / 2) = 2 := by field_simp [hH.ne']
  obtain ⟨C, hC⟩ := roughVarianceApprox_family_increment_bound hB hBc hH hH₂ κ θ ξ v₀
    hp hX hMfin hM
  let U (δ : {δ : ℝ // 0 < δ}) (ω : Ω) : C(Icc (0 : ℝ≥0) T, ℝ) :=
    ⟨fun t ↦ X δ t.1 ω (), ((continuous_apply ()).comp ((hX δ).continuous ω)).comp
      continuous_subtype_val⟩
  refine ⟨U, fun _ _ _ ↦ rfl, ?_⟩
  refine MathFinLib.isTightMeasureSet_map_continuousPath_of_increment_moment
    (X := U) (M := C) (zero_lt_two.trans_le hp) (by norm_num : 1 < (2 : ℝ))
    (fun δ t ↦ (measurable_pi_apply ()).comp (((hX δ).adapted t.1).mono (ℱ.le _)).measurable)
    hMfin (fun δ ↦ hM δ 0 zero_le) (fun δ s t ↦ ?_)
  have hordered (s t : Icc (0 : ℝ≥0) T) (hst : s.1 ≤ t.1) :
      ∫⁻ ω, ‖U δ ω t - U δ ω s‖ₑ ^ (2 / H) ∂μ ≤ C * edist s t ^ (2 : ℝ) := by
    change (∫⁻ ω, ‖X δ t.1 ω () - X δ s.1 ω ()‖ₑ ^ (2 / H) ∂μ) ≤ C * edist s.1 t.1 ^ (2 : ℝ)
    rw [edist_nndist, NNReal.nndist_eq, tsub_eq_zero_of_le hst, max_eq_right zero_le]
    simpa only [he] using hC δ s.1 t.1 hst t.2.2
  rcases le_total s.1 t.1 with hst | hts
  · have hs (ω : Ω) : ‖U δ ω s - U δ ω t‖ₑ = ‖U δ ω t - U δ ω s‖ₑ := by
      rw [← eDist_eq_eNorm_sub, edist_comm, eDist_eq_eNorm_sub]
    simpa only [hs] using hordered s t hst
  · simpa only [edist_comm t s] using hordered t s hts

end MathFinLib.Heston
