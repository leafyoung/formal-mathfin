/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Models.Rates.GaussianShortRateSDE
public import MathFinLib.Models.Rates.VasicekSDE
public import MathFinLib.Probability.Brownian.Ito.Filtered.ExitDynkin
public import MathFinLib.Probability.Brownian.SDE.UnitBallUniqueness
public import MathFinLib.Probability.Gaussian.NormalTail

/-!
# The mean time for a Vasicek rate to reach its mean

The half-life `log 2 / κ` of the Ornstein–Uhlenbeck process `dX = (κθ − κX) dt + σ dB` is the time
in which the mean of `X` covers half the distance to `θ`. The time after which a path itself first
touches `θ` is another quantity: the first passage `τ = inf {t ≥ 0 : X_t = θ}`. For `κ > 0`,
`σ ≠ 0`, a constant start `X_0 = r₀` and continuous Brownian paths, this module proves that `τ` is
finite almost surely and integrable, with

  `E[τ] = (1 / κ) ∫₀ᶻ (1 − Φ(y)) / φ(y) dy`,  `z = |r₀ − θ| / √(σ² / (2κ))`,

where `z` is the distance of the start from the mean in standard deviations of the stationary law.
The integral `ouPassageMean z` is strictly increasing and concave in `z`. At a fixed `z` the mean
first passage is inversely proportional to `κ`, so it is a multiple of the half-life that depends on
`z` alone.

The proof is Dynkin's formula for the standardized process `Z = (X − θ) / s`, `s² = σ² / (2κ)`, with
the sign of `s` such that `Z_0 = z ≥ 0`. A solution `w` of `w'' − y w' = −1`, `w(0) = 0` gives
`κ E[τₙ ∧ T] = w(z) − E[w(Z)]` at the exit `τₙ` from `(0, n)`, capped at `T`. The solution
`ouPassageMean` is nonnegative, which bounds `E[τ]` from above. The solution that also vanishes at
`n` bounds it from below, and tends to `ouPassageMean` as `n → ∞`.

## Main definitions

* `ouPassageMean z`: `∫₀ᶻ (1 − Φ(y)) / φ(y) dy`, the mean first passage in units of `1 / κ`.

## Main results

For `κ > 0`, `σ ≠ 0`, a constant start and continuous Brownian paths:

* `ae_hittingAfter_mean_ne_top`: the rate reaches its mean almost surely.
* `integral_hittingAfter_mean`: the first passage is integrable, with mean
  `ouPassageMean (|r₀ − θ| / √(σ² / (2κ))) / κ`, for every solution of the equation.
* `integral_hittingAfter_gaussRatePath`: for the explicit solution, the same mean as a multiple of
  `meanReversionHalfLife κ`.

The dependence on the distance:

* `ouPassageMean_zero`, `strictMono_ouPassageMean`, `concaveOn_ouPassageMean`: the mean is zero at
  the target, strictly increasing and concave.

## References

* [R. J. Martin, M. J. Kearney and R. V. Craster, *Long- and short-time asymptotics of the
  first-passage time of the Ornstein–Uhlenbeck and other mean-reverting
  processes*][MartinKearneyCraster2019], §1.6, Theorem 2 and eq. (28): in the time `κt` and with a
  start `y` below the boundary `y₊`, the mean is `∫_y^{y₊} Φ(u) / φ(u) du`. Here `y₊ = 0` and
  `y = −z`. Equation numbers are those of arXiv:1810.13010v1.
* [S. Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], ch. 22, §22.3, eq. (22.1):
  the first passage of a mean-reverting spread as the holding time of a relative-value trade

## Tags

Vasicek model, Ornstein–Uhlenbeck, first-passage time, hitting time, mean reversion, half-life,
Dynkin formula, relative value, MSC 91G30, MSC 60J60, MSC 60G40, JEL E43
-/

@[expose] public section

noncomputable section

namespace MathFinLib.Rates

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto
open MathFinLib.ItoIntegralL2 (timeMeasure timeMeasure_Ioc)
open scoped NNReal ENNReal

/-! ### The mean first passage in units of the relaxation time -/

/-- `∫₀ᶻ (1 − Φ(y)) / φ(y) dy = √(2π) ∫₀ᶻ e^{y²/2} (1 − Φ(y)) dy`. By `integral_hittingAfter_mean`
with `κ = 1`, `σ = √2` and `θ = 0`, it is for `z ≥ 0` the mean first passage from `z` to zero of
`dZ = −Z dt + √2 dB`, whose stationary law is standard normal. -/
def ouPassageMean (z : ℝ) : ℝ := ∫ y in (0 : ℝ)..z, (1 - Phi y) / gaussianPDFReal 0 1 y

/-- The derivative of the solution of `w'' − z w' = −1`, `w(0) = 0` with
`w'(0) = (1 / 2 − c) / φ(0)`. -/
private def passageSlope (c y : ℝ) : ℝ := (1 - Phi y - c) / gaussianPDFReal 0 1 y

private def passageSol (c z : ℝ) : ℝ := ∫ y in (0 : ℝ)..z, passageSlope c y

private lemma hasDerivAt_passageSlope (c y : ℝ) :
    HasDerivAt (passageSlope c) (y * passageSlope c y - 1) y := by
  have h : gaussianPDFReal 0 1 y ≠ 0 := (gaussianPDFReal_pos 0 1 y one_ne_zero).ne'
  refine ((((hasDerivAt_Phi y).const_sub 1).sub_const c).div
    (hasDerivAt_gaussianPDFReal_zero_one y) h).congr_deriv ?_
  simp only [passageSlope]
  field_simp
  ring

private lemma continuous_passageSlope (c : ℝ) : Continuous (passageSlope c) :=
  continuous_iff_continuousAt.2 fun y ↦ (hasDerivAt_passageSlope c y).continuousAt

private lemma hasDerivAt_passageSol (c z : ℝ) :
    HasDerivAt (passageSol c) (passageSlope c z) z :=
  intervalIntegral.integral_hasDerivAt_right
    ((continuous_passageSlope c).intervalIntegrable _ _)
    ((continuous_passageSlope c).stronglyMeasurableAtFilter _ _)
    (continuous_passageSlope c).continuousAt

private lemma passageSol_zero_left (z : ℝ) : passageSol 0 z = ouPassageMean z := by
  simp only [passageSol, passageSlope, ouPassageMean, sub_zero]

/-- The solution of the homogeneous equation `w'' = z w'`, `w(0) = 0`: the scale function. -/
private def passageScale (z : ℝ) : ℝ := ∫ y in (0 : ℝ)..z, 1 / gaussianPDFReal 0 1 y

private lemma passageSol_eq (c z : ℝ) :
    passageSol c z = ouPassageMean z - c * passageScale z := by
  have h : Continuous fun y ↦ 1 / gaussianPDFReal 0 1 y :=
    continuous_const.div (continuous_gaussianPDFReal 0 1) fun y ↦
      (gaussianPDFReal_pos 0 1 y one_ne_zero).ne'
  rw [← passageSol_zero_left, passageSol, passageSol, passageScale,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
      ((continuous_passageSlope 0).intervalIntegrable _ _) ((h.const_mul c).intervalIntegrable _ _)]
  exact intervalIntegral.integral_congr fun y _ ↦ by simp only [passageSlope]; ring

private lemma passageSlope_zero_pos (y : ℝ) : 0 < passageSlope 0 y := by
  rw [passageSlope, sub_zero, ← Phi_neg]
  exact div_pos (Phi_pos _) (gaussianPDFReal_pos 0 1 y one_ne_zero)

private lemma antitone_passageSlope_zero : Antitone (passageSlope 0) := by
  refine antitone_of_hasDerivAt_nonpos (hasDerivAt_passageSlope 0) fun y ↦ ?_
  have h := neg_mul_Phi_le_gaussianPDFReal (-y)
  rw [neg_neg, gaussianPDFReal_zero_one_neg, Phi_neg] at h
  rw [Pi.zero_apply, passageSlope, sub_zero, ← mul_div_assoc, sub_nonpos]
  exact div_le_one_of_le₀ h (gaussianPDFReal_nonneg 0 1 y)

/-- The mean first passage is zero at the target. -/
@[simp] lemma ouPassageMean_zero : ouPassageMean 0 = 0 := by simp [ouPassageMean]

private lemma hasDerivAt_ouPassageMean (z : ℝ) : HasDerivAt ouPassageMean (passageSlope 0 z) z :=
  funext passageSol_zero_left ▸ hasDerivAt_passageSol 0 z

/-- **The passage takes longer from farther away.** -/
theorem strictMono_ouPassageMean : StrictMono ouPassageMean :=
  strictMono_of_hasDerivAt_pos hasDerivAt_ouPassageMean passageSlope_zero_pos

/-- **Each further unit of distance adds no more time than the one before**: the mean first passage
is concave in the distance. The Mills bound `y (1 − Φ(y)) ≤ φ(y)` is the sign of the second
derivative. -/
theorem concaveOn_ouPassageMean : ConcaveOn ℝ univ ouPassageMean := by
  have hd := hasDerivAt_ouPassageMean
  refine AntitoneOn.concaveOn_of_deriv convex_univ
    (fun z _ ↦ (hd z).continuousAt.continuousWithinAt)
    (fun z _ ↦ (hd z).differentiableAt.differentiableWithinAt) ?_
  rw [funext fun z ↦ (hd z).deriv]
  exact antitone_passageSlope_zero.antitoneOn _

private lemma ouPassageMean_le {z : ℝ} (hz : 0 ≤ z) :
    ouPassageMean z ≤ passageSlope 0 0 * z := by
  rw [← passageSol_zero_left]
  refine (intervalIntegral.integral_mono_on (g := fun _ ↦ passageSlope 0 0) hz
    ((continuous_passageSlope 0).intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _)
    fun y hy ↦ antitone_passageSlope_zero hy.1).trans_eq ?_
  simp [mul_comm]

private lemma cube_le_passageScale {z : ℝ} (hz : 0 ≤ z) : z ^ 3 / 6 ≤ passageScale z := by
  have h : ∫ y in (0 : ℝ)..z, y ^ 2 / 2 = z ^ 3 / 6 := by
    rw [intervalIntegral.integral_div, integral_pow]
    norm_num
    ring
  rw [← h]
  refine intervalIntegral.integral_mono_on hz
    ((by fun_prop : Continuous fun y : ℝ ↦ y ^ 2 / 2).intervalIntegrable _ _)
    ((continuous_const.div (continuous_gaussianPDFReal 0 1) fun y ↦
      (gaussianPDFReal_pos 0 1 y one_ne_zero).ne').intervalIntegrable _ _) fun y _ ↦ ?_
  have h1 : 1 ≤ √(2 * Real.pi) := Real.one_le_sqrt.2 (by linarith [Real.pi_gt_three])
  have h2 : 1 / gaussianPDFReal 0 1 y = √(2 * Real.pi) * Real.exp (y ^ 2 / 2) := by
    simp [gaussianPDFReal_def, neg_div, Real.exp_neg, mul_comm]
  rw [h2]
  nlinarith [Real.add_one_le_exp (y ^ 2 / 2), Real.exp_pos (y ^ 2 / 2)]

/-- The constant for which the solution vanishes at `n` as well as at zero. -/
private def exitSlope (n : ℝ) : ℝ := ouPassageMean n / passageScale n

private lemma passageSol_exitSlope {n : ℝ} (hn : 0 < n) : passageSol (exitSlope n) n = 0 := by
  have h : 0 < passageScale n :=
    (by positivity : 0 < n ^ 3 / 6).trans_le (cube_le_passageScale hn.le)
  rw [passageSol_eq, exitSlope, div_mul_cancel₀ _ h.ne', sub_self]

private lemma tendsto_exitSlope : Tendsto exitSlope atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℝ ↦ 6 * passageSlope 0 0 * (n⁻¹) ^ 2) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.pow 2).const_mul (6 * passageSlope 0 0)
  have h2 := (passageSlope_zero_pos 0).le
  refine squeeze_zero' ?_ ?_ h1
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact div_nonneg (ouPassageMean_zero ▸ strictMono_ouPassageMean.monotone hn.le)
      ((by positivity : 0 ≤ n ^ 3 / 6).trans (cube_le_passageScale hn.le))
  · filter_upwards [eventually_gt_atTop 0] with n hn
    refine (div_le_div₀ (by positivity) (ouPassageMean_le hn.le) (by positivity)
      (cube_le_passageScale hn.le)).trans_eq ?_
    field_simp

/-! ### Dynkin's formula up to the exit from a bounded interval -/

section Process

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B X : ℝ≥0 → Ω → ℝ} {hB : IsFilteredPreBrownian B ℱ μ}
  {κ θ σ r₀ s n c : ℝ} {T : ℝ≥0}

/-- Dynkin's formula for the solution `w = passageSol c` of `w'' − z w' = −1`, `w(0) = 0`, at the
exit of the standardized process from `(0, n)`, capped at `T`, from a start in `[0, n]`. -/
private lemma integral_exitCap_eq (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hκ : 0 < κ) (hs : s ≠ 0)
    (hσ : σ ^ 2 = 2 * κ * s ^ 2) (hz : (r₀ - θ) / s ∈ Icc 0 n)
    (hX : IsScalarSDESolution (.singleton hB) (fun _ r ↦ κ * θ - κ * r) (fun _ _ _ ↦ σ) T
      (fun _ ↦ r₀) X) (c : ℝ) :
    ∫ ω, (exitCap T (fun t ω ↦ (X t ω - θ) / s) (Ioo 0 n) ω : ℝ) ∂μ
      = (passageSol c ((r₀ - θ) / s) - ∫ ω, passageSol c
        ((X (exitCap T (fun t ω ↦ (X t ω - θ) / s) (Ioo 0 n) ω) ω - θ) / s) ∂μ) / κ := by
  set Z : ℝ≥0 → Ω → ℝ := fun t ω ↦ (X t ω - θ) / s with hZ
  set τ := exitCap T Z (Ioo 0 n)
  have hZa : StronglyAdapted ℱ Z := fun t ↦
    ((hX.adapted t).measurable.sub_const θ |>.div_const s).stronglyMeasurable
  have hZc (ω : Ω) : Continuous fun t ↦ Z t ω :=
    ((hX.continuous ω).sub continuous_const).div_const s
  have hslope := continuous_passageSlope c
  have hsol : Continuous (passageSol c) :=
    continuous_iff_continuousAt.2 fun z ↦ (hasDerivAt_passageSol c z).continuousAt
  -- the test function, with its derivatives
  have hζ (x : ℝ) : HasDerivAt (fun x ↦ (x - θ) / s) (1 / s) x :=
    ((hasDerivAt_id x).sub_const θ).div_const s
  have hC := HasC12On.of_scalar (f := fun _ x ↦ passageSol c ((x - θ) / s)) (f_t := fun _ _ ↦ 0)
    (f_x := fun _ x ↦ passageSlope c ((x - θ) / s) * (1 / s))
    (f_xx := fun _ x ↦
      ((x - θ) / s * passageSlope c ((x - θ) / s) - 1) * (1 / s) * (1 / s)) (U := univ)
    (fun p _ ↦ hasDerivAt_const p.1 _)
    (fun p _ ↦ (hasDerivAt_passageSol c _).comp p.2 (hζ p.2))
    (fun p _ ↦ ((hasDerivAt_passageSlope c _).comp p.2 (hζ p.2)).mul_const _)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have hH : PathwiseSquareIntegrable ℱ T fun t ω ↦ passageSlope c (Z t ω) * (1 / s) * σ :=
    .ofContinuous (fun t ↦ ((hslope.comp_stronglyMeasurable (hZa t)).mul_const _).mul_const _)
      fun ω ↦ ((hslope.comp (hZc ω)).mul_const _).mul_const _
  have hIto := ito_formula_predictable (ι := Unit) (J := Unit) (.singleton hB) (fun _ ↦ hBc)
    (isOpen_univ.preimage (by fun_prop)) hC (fun _ ↦ measurable_const) (isStop_const T)
    (fun _ ↦ le_rfl) (IsSDESolution.isItoProcessUntil (by fun_prop) hX) (g := fun _ _ ↦ _)
    (fun _ _ ↦ hH) (ae_of_all _ fun ω ↦ ae_of_all _ fun t _ _ _ _ ↦ rfl)
  -- the stochastic integral has mean zero at the exit
  have hstop : IsStop ℱ τ := isStop_exitCap isOpen_Ioo hZa hZc
  have hmem : ∀ᵐ ω ∂μ, ∀ t ≤ τ ω, Z t ω ∈ Icc 0 n := by
    filter_upwards [hX.zero_ae fun _ ↦ hBc] with ω h0 t ht
    exact mem_of_le_exitCap (hZc ω) isClosed_Icc Ioo_subset_Icc_self
      (by simpa only [hZ, h0] using hz) ht
  obtain ⟨C, hCb⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := n)).exists_bound_of_continuousOn
    hslope.continuousOn
  obtain ⟨hMi, hM0⟩ := integral_localItoMod_stop hB hBc hH hstop (exitCap_le Z _)
    (C := C * |1 / s| * |σ|) fun ω t h0 ht ↦ by
      rw [abs_mul, abs_mul]
      gcongr
      exact hCb _ (mem_of_pos_of_le_exitCap (hZc ω) isClosed_Icc Ioo_subset_Icc_self h0 ht)
  have hpath : ∀ᵐ ω ∂μ, (τ ω : ℝ) = (passageSol c ((r₀ - θ) / s) - passageSol c (Z (τ ω) ω)
      + localItoMod hB hH (τ ω) ω) / κ := by
    filter_upwards [hIto] with ω h
    have h1 := h (τ ω) (exitCap_le Z _ ω) fun _ _ ↦ mem_univ _
    have h2 : ∫ t in Ioc 0 (τ ω), (-κ) ∂timeMeasure = -κ * τ ω := by
      rw [setIntegral_const, measureReal_def, timeMeasure_Ioc, ENNReal.toReal_ofReal (by simp)]
      simp [mul_comm]
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton] at h1
    rw [setIntegral_congr_fun (g := fun _ ↦ -κ) measurableSet_Ioc fun t _ ↦ ?_, h2] at h1
    · rw [eq_div_iff hκ.ne']
      linear_combination h1
    · simp only [itoDriftND, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
      field_simp
      linear_combination ((X t ω - θ) * passageSlope c ((X t ω - θ) / s) - s) * hσ
  obtain ⟨D, hD⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := n)).exists_bound_of_continuousOn
    hsol.continuousOn
  have hsi : Integrable (fun ω ↦ passageSol c (Z (τ ω) ω)) μ :=
    Integrable.of_bound (hsol.measurable.comp
      (measurable_apply_exitCap hZa hZc isOpen_Ioo)).aestronglyMeasurable D
      (hmem.mono fun ω h ↦ hD _ (h _ le_rfl))
  rw [integral_congr_ae hpath, integral_div, integral_add (f := fun ω ↦ passageSol c ((r₀ - θ) / s)
    - passageSol c (Z (τ ω) ω)) ((integrable_const _).sub hsi) hMi, hM0,
    integral_sub (integrable_const _) hsi]
  simp [hZ]

/-! ### The first passage -/

/-- The first passage of the mean, for a standardization by `s` with `σ² = 2κs²`, of either sign,
for which the start is not negative. -/
private lemma hittingAfter_aux (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hκ : 0 < κ) (hs : s ≠ 0)
    (hσ : σ ^ 2 = 2 * κ * s ^ 2) (hz : 0 ≤ (r₀ - θ) / s)
    (hX : ∀ T, IsScalarSDESolution (.singleton hB) (fun _ r ↦ κ * θ - κ * r) (fun _ _ _ ↦ σ) T
      (fun _ ↦ r₀) X) :
    (∀ᵐ ω ∂μ, hittingAfter X {θ} 0 ω ≠ ⊤) ∧
      Integrable (fun ω ↦ ((hittingAfter X {θ} 0 ω).untopA : ℝ)) μ ∧
      ∫ ω, ((hittingAfter X {θ} 0 ω).untopA : ℝ) ∂μ = ouPassageMean ((r₀ - θ) / s) / κ := by
  set Z : ℝ≥0 → Ω → ℝ := fun t ω ↦ (X t ω - θ) / s with hZ
  set z := (r₀ - θ) / s
  have hhit : hittingAfter X {θ} 0 = hittingAfter Z {0} 0 := by
    funext ω
    have h (t : ℝ≥0) : X t ω ∈ ({θ} : Set ℝ) ↔ Z t ω ∈ ({0} : Set ℝ) := by
      simp [hZ, hs, sub_eq_zero]
    simp only [hittingAfter, h]
    classical exact if_congr (exists_congr fun t ↦ and_congr_right' (h t)) rfl rfl
  rw [hhit]
  have hZa : StronglyAdapted ℱ Z := fun t ↦
    (((hX 0).adapted t).measurable.sub_const θ |>.div_const s).stronglyMeasurable
  have hZc (ω : Ω) : Continuous fun t ↦ Z t ω :=
    (((hX 0).continuous ω).sub continuous_const).div_const s
  have hZ0 : ∀ᵐ ω ∂μ, Z 0 ω = z := by
    filter_upwards [(hX 0).zero_ae fun _ ↦ hBc] with ω h
    simp only [hZ, h, z]
  have hcm (T : ℝ≥0) (n : ℝ) : Measurable (exitCap T Z (Ioo 0 n)) :=
    measurable_of_Iic fun r ↦ ℱ.le r _ (isStop_exitCap isOpen_Ioo hZa hZc r)
  have hci (T : ℝ≥0) (n : ℝ) : Integrable (fun ω ↦ (exitCap T Z (Ioo 0 n) ω : ℝ)) μ :=
    Integrable.of_bound (hcm T n).coe_nnreal_real.aestronglyMeasurable T (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
      exact NNReal.coe_le_coe.2 (exitCap_le Z _ ω))
  have hu0 {x : ℝ} (hx : 0 ≤ x) : 0 ≤ ouPassageMean x :=
    ouPassageMean_zero ▸ strictMono_ouPassageMean.monotone hx
  have hmono : Monotone fun (n : ℕ) ω ↦ (exitCap n Z (Ioo 0 (n : ℝ)) ω : ℝ≥0∞) := fun m n h ω ↦
    ENNReal.coe_le_coe.2 (exitCap_mono (Nat.cast_le.2 h)
      (Ioo_subset_Ioo_right (Nat.cast_le.2 h)) Z ω)
  -- the capped exits have means at most `ouPassageMean z / κ`
  have hup : ∫⁻ ω, ⨆ n : ℕ, (exitCap n Z (Ioo 0 (n : ℝ)) ω : ℝ≥0∞) ∂μ
      ≤ ENNReal.ofReal (ouPassageMean z / κ) := by
    rw [lintegral_iSup (fun n ↦ (hcm n n).coe_nnreal_ennreal) hmono]
    refine iSup_le fun m ↦ ?_
    obtain ⟨k, hk⟩ := exists_nat_ge z
    refine (lintegral_mono (hmono (le_max_left m k))).trans ?_
    set n := max m k
    have hzn : z ∈ Icc 0 (n : ℝ) := ⟨hz, hk.trans (Nat.cast_le.2 (le_max_right m k))⟩
    have h1 := integral_exitCap_eq (hB := hB) hBc hκ hs hσ hzn (hX n) 0
    simp only [passageSol_zero_left] at h1
    have h2 : 0 ≤ ∫ ω, ouPassageMean (Z (exitCap n Z (Ioo 0 (n : ℝ)) ω) ω) ∂μ :=
      integral_nonneg_of_ae (hZ0.mono fun ω h ↦ hu0 (mem_of_le_exitCap (K := Ici 0) (hZc ω)
        isClosed_Ici (fun x (hx : x ∈ Ioo _ _) ↦ hx.1.le) (h ▸ hz) le_rfl))
    calc ∫⁻ ω, (exitCap n Z (Ioo 0 (n : ℝ)) ω : ℝ≥0∞) ∂μ
        = ENNReal.ofReal (∫ ω, (exitCap n Z (Ioo 0 (n : ℝ)) ω : ℝ) ∂μ) := by
          rw [ofReal_integral_eq_lintegral_ofReal (hci _ _)
            (ae_of_all _ fun ω ↦ NNReal.coe_nonneg _)]
          simp only [ENNReal.ofReal_coe_nnreal]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (h1.trans_le (by gcongr; linarith))
  have hpass : ∀ᵐ ω ∂μ, ∃ t : ℝ≥0, hittingAfter Z {0} 0 ω = t ∧
      ∀ᶠ n : ℕ in atTop, exitCap n Z (Ioo 0 (n : ℝ)) ω = t := by
    filter_upwards [hZ0, ae_lt_top (.iSup fun n : ℕ ↦ (hcm n n).coe_nnreal_ennreal)
      (hup.trans_lt ENNReal.ofReal_lt_top).ne] with ω h1 h2
    exact exists_hittingAfter_eq (hZc ω) (h1 ▸ hz) h2.ne
  have hnn : 0 ≤ᵐ[μ] fun ω ↦ ((hittingAfter Z {0} 0 ω).untopA : ℝ) :=
    ae_of_all _ fun ω ↦ NNReal.coe_nonneg _
  have hmeas : AEStronglyMeasurable (fun ω ↦ ((hittingAfter Z {0} 0 ω).untopA : ℝ)) μ := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (fun n : ℕ ↦ (hci n n).aestronglyMeasurable) ?_
    filter_upwards [hpass] with ω ⟨t, h1, h2⟩
    rw [h1]
    exact tendsto_const_nhds.congr' (h2.mono fun n hn ↦ congrArg NNReal.toReal hn.symm)
  have hle : ∫⁻ ω, ENNReal.ofReal ((hittingAfter Z {0} 0 ω).untopA : ℝ) ∂μ
      ≤ ENNReal.ofReal (ouPassageMean z / κ) := by
    refine (lintegral_mono_ae ?_).trans hup
    filter_upwards [hpass] with ω ⟨t, h1, h2⟩
    obtain ⟨n, hn⟩ := h2.exists
    rw [h1, ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.coe_le_coe.2 hn.ge).trans
      (le_iSup (fun n : ℕ ↦ (exitCap n Z (Ioo 0 (n : ℝ)) ω : ℝ≥0∞)) n)
  have hint : Integrable (fun ω ↦ ((hittingAfter Z {0} 0 ω).untopA : ℝ)) μ :=
    (lintegral_ofReal_ne_top_iff_integrable hmeas hnn).1
      (hle.trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨hpass.mono fun ω ⟨t, h, _⟩ ↦ h ▸ WithTop.coe_ne_top, hint, le_antisymm ?_ ?_⟩
  · rw [integral_eq_lintegral_of_nonneg_ae hnn hmeas]
    exact ENNReal.toReal_le_of_le_ofReal (div_nonneg (hu0 hz) hκ.le) hle
  -- the exit from `(0, n)` has the mean `w(z) / κ`, for the solution `w` that vanishes at `n`
  have hlow {n : ℝ} (hn : 0 < n) (hzn : z ≤ n) : passageSol (exitSlope n) z / κ
      ≤ ∫ ω, ((hittingAfter Z {0} 0 ω).untopA : ℝ) ∂μ := by
    have hsol : Continuous (passageSol (exitSlope n)) :=
      continuous_iff_continuousAt.2 fun z ↦ (hasDerivAt_passageSol _ z).continuousAt
    obtain ⟨D, hD⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := n)).exists_bound_of_continuousOn
      hsol.continuousOn
    have hmem : ∀ᵐ ω ∂μ, ∀ m : ℕ, Z (exitCap m Z (Ioo 0 n) ω) ω ∈ Icc 0 n :=
      hZ0.mono fun ω h m ↦ mem_of_le_exitCap (hZc ω) isClosed_Icc Ioo_subset_Icc_self
        (h ▸ ⟨hz, hzn⟩) le_rfl
    have hlim : Tendsto (fun m : ℕ ↦ ∫ ω, passageSol (exitSlope n)
        (Z (exitCap m Z (Ioo 0 n) ω) ω) ∂μ) atTop (𝓝 0) := by
      suffices h : Tendsto (fun m : ℕ ↦ ∫ ω, passageSol (exitSlope n)
          (Z (exitCap m Z (Ioo 0 n) ω) ω) ∂μ) atTop (𝓝 (∫ _, (0 : ℝ) ∂μ)) by
        rwa [integral_zero] at h
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ D)
        (fun m ↦ (hsol.measurable.comp
          (measurable_apply_exitCap hZa hZc isOpen_Ioo)).aestronglyMeasurable)
        (integrable_const _) (fun m ↦ hmem.mono fun ω h ↦ hD _ (h m)) ?_
      filter_upwards [hpass, hmem] with ω ⟨t, h1, _⟩ h2
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop t] with m hm
      have h3 : Z t ω = 0 := hittingAfter_mem_of_isClosed isClosed_singleton (hZc ω) h1
      have h4 : Z (exitCap m Z (Ioo 0 n) ω) ω ∉ Ioo 0 n :=
        (exitCap_cases isOpen_Ioo (hZc ω)).resolve_left fun h ↦ (h.2 t hm).1.ne' h3
      rcases (h2 m).1.eq_or_lt with h | h
      · rw [← h]
        simp [passageSol]
      · rw [(h2 m).2.eq_or_lt.resolve_right fun h' ↦ h4 ⟨h, h'⟩, passageSol_exitSlope hn]
    have h5 := (hlim.const_sub (passageSol (exitSlope n) z)).div_const κ
    rw [sub_zero] at h5
    refine le_of_tendsto' h5 fun m ↦ ?_
    rw [← integral_exitCap_eq (hB := hB) hBc hκ hs hσ ⟨hz, hzn⟩ (hX m) (exitSlope n)]
    refine integral_mono_ae (hci m n) hint (hpass.mono fun ω ⟨t, h1, _⟩ ↦ ?_)
    simp only [h1]
    exact NNReal.coe_le_coe.2 (WithTop.coe_le_coe.1
      ((coe_exitCap_le_hittingAfter m Z n ω).trans h1.le))
  have hlim : Tendsto (fun n ↦ passageSol (exitSlope n) z / κ) atTop
      (𝓝 (ouPassageMean z / κ)) := by
    simp only [passageSol_eq]
    simpa using ((tendsto_exitSlope.mul_const _).const_sub (ouPassageMean z)).div_const κ
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop z] with n h1 h2 using hlow h1 h2

private lemma hittingAfter_mean_aux (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hκ : 0 < κ) (hσ : σ ≠ 0)
    (hX : ∀ T, IsScalarSDESolution (.singleton hB) (fun _ r ↦ κ * θ - κ * r) (fun _ _ _ ↦ σ) T
      (fun _ ↦ r₀) X) :
    (∀ᵐ ω ∂μ, hittingAfter X {θ} 0 ω ≠ ⊤) ∧
      Integrable (fun ω ↦ ((hittingAfter X {θ} 0 ω).untopA : ℝ)) μ ∧
      ∫ ω, ((hittingAfter X {θ} 0 ω).untopA : ℝ) ∂μ
        = ouPassageMean (|r₀ - θ| / √(σ ^ 2 / (2 * κ))) / κ := by
  have h : 0 < √(σ ^ 2 / (2 * κ)) := by positivity
  have h1 : σ ^ 2 = 2 * κ * √(σ ^ 2 / (2 * κ)) ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  rcases le_total 0 (r₀ - θ) with h0 | h0
  · rw [abs_of_nonneg h0]
    exact hittingAfter_aux (hB := hB) hBc hκ h.ne' h1 (by positivity) hX
  · rw [abs_of_nonpos h0, neg_div, ← div_neg]
    exact hittingAfter_aux (hB := hB) hBc hκ (neg_ne_zero.2 h.ne') (by rwa [neg_sq])
      (div_nonneg_of_nonpos h0 (neg_nonpos.2 h.le)) hX

/-- **A mean-reverting rate reaches its mean**, almost surely. Here `X` solves
`dX = (κθ − κX) dt + σ dB`, `X_0 = r₀`, on every horizon, with `κ > 0`, `σ ≠ 0` and continuous
Brownian paths; the start `r₀` is any real number. -/
theorem ae_hittingAfter_mean_ne_top (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hκ : 0 < κ)
    (hσ : σ ≠ 0) (hX : ∀ T, IsScalarSDESolution (.singleton hB) (fun _ r ↦ κ * θ - κ * r)
      (fun _ _ _ ↦ σ) T (fun _ ↦ r₀) X) : ∀ᵐ ω ∂μ, hittingAfter X {θ} 0 ω ≠ ⊤ :=
  (hittingAfter_mean_aux (hB := hB) hBc hκ hσ hX).1

/-- **The mean first passage of the mean**: for a solution `X` of `dX = (κθ − κX) dt + σ dB`,
`X_0 = r₀`, on every horizon, with `κ > 0`, `σ ≠ 0` and continuous Brownian paths, the first time
`τ` at which `X = θ` is integrable, and

  `E[τ] = (1 / κ) ∫₀ᶻ (1 − Φ(y)) / φ(y) dy`,  `z = |r₀ − θ| / √(σ² / (2κ))`.

`τ` is the hitting time read as a real number; it is finite almost surely by
`ae_hittingAfter_mean_ne_top`. -/
theorem integral_hittingAfter_mean (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hκ : 0 < κ)
    (hσ : σ ≠ 0) (hX : ∀ T, IsScalarSDESolution (.singleton hB) (fun _ r ↦ κ * θ - κ * r)
      (fun _ _ _ ↦ σ) T (fun _ ↦ r₀) X) :
    Integrable (fun ω ↦ ((hittingAfter X {θ} 0 ω).untopA : ℝ)) μ ∧
      ∫ ω, ((hittingAfter X {θ} 0 ω).untopA : ℝ) ∂μ
        = ouPassageMean (|r₀ - θ| / √(σ ^ 2 / (2 * κ))) / κ :=
  (hittingAfter_mean_aux (hB := hB) hBc hκ hσ hX).2

/-- **The mean first passage in half-lives.** For the Vasicek short rate, the explicit solution
`gaussRatePath` with constant forcing `κθ`, on continuous Brownian paths with `κ > 0` and `σ ≠ 0`,
the first passage of the mean is integrable, and its mean is the half-life `log 2 / κ` times a
number that depends only on the distance `z = |r₀ − θ| / √(σ² / (2κ))` in stationary standard
deviations. -/
theorem integral_hittingAfter_gaussRatePath (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hκ : 0 < κ) (hσ : σ ≠ 0) (r₀ θ : ℝ) :
    Integrable (fun ω ↦
        ((hittingAfter (gaussRatePath (fun _ ↦ κ * θ) κ σ r₀ B) {θ} 0 ω).untopA : ℝ)) μ ∧
      ∫ ω, ((hittingAfter (gaussRatePath (fun _ ↦ κ * θ) κ σ r₀ B) {θ} 0 ω).untopA : ℝ) ∂μ
        = ouPassageMean (|r₀ - θ| / √(σ ^ 2 / (2 * κ))) / Real.log 2
          * meanReversionHalfLife κ := by
  have h := integral_hittingAfter_mean (θ := θ) (hB := hB) hBc hκ hσ fun T ↦
    isScalarSDESolution_gaussRatePath hB hBc continuous_const κ σ r₀ T
  refine ⟨h.1, h.2.trans ?_⟩
  have : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [meanReversionHalfLife]
  field_simp

end Process

end MathFinLib.Rates
