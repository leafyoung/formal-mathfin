/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, Yang Ye, Huishu Xue
-/
module

public import MathFinLib.Probability.Gaussian.StandardNormal
public import MathFinLib.Probability.Gaussian.GaussianCDFDeriv
public import MathFinLib.Probability.Gaussian.GaussianMoments
public import MathFinLib.Probability.Gaussian.NormalQuantile
public import MathFinLib.Probability.Gaussian.PolynomialStein

/-!
# Partial moments of the standard normal

The integrals of the standard normal density `ϕ` over a right tail `(a, ∞)` that the closed forms
of the library are built from:

* `integrable_id_mul_gaussianPDFReal_volume`: `z ↦ z·ϕ(z)` is integrable.
* `integral_id_mul_gaussianPDFReal_Ioi`: the truncated first moment `∫_(a,∞) z·ϕ(z) dz = ϕ(a)`,
  by the fundamental theorem of calculus, since `(−ϕ)' = z·ϕ`.
* `integral_gaussianPDFReal_Ioi`: the tail mass `∫_(a,∞) ϕ = 1 − Φ(a)`.
* `integral_max_sub_mul_gaussianPDFReal`: the stop-loss transform
  `E[(Z − z)⁺] = ϕ(z) − z·(1 − Φ(z))` for `Z ~ N(0,1)`.
* `gaussian_call_formula`, `gaussian_put_formula`: the stop-loss transform of an arbitrary
  Gaussian law `N(m, v)`, `v ≠ 0`, at a strike of either sign.
* `integrable_pow_mul_gaussianPDFReal_m_volume`, `integral_gaussianPDFReal_m_Ioi` and the
  centred partial moments of orders two, three and four of `N(m, 1)` over `(a, ∞)`
  (`integral_sub_id_sq_mul_gaussianPDFReal_m_Ioi` and its `cube` and `pow_four` siblings).
* `integrable_eval_mul_gaussianPDFReal`: a polynomial times a normal density is integrable.
* `integral_he3_gaussianPDFReal_Ioi`, `integral_he4_gaussianPDFReal_Ioi`: the partial moments of
  the Hermite polynomials of orders three and four.

The Bachelier call (`Models/Bachelier/Bachelier`), the Rockafellar–Uryasev characterisation of
Gaussian CVaR (`Risk/RockafellarUryasev`) and the normal tail bounds
(`Probability/Gaussian/NormalTail`) are all read off these facts.

## Main results

* `integrable_id_mul_gaussianPDFReal_volume`: `z ↦ z·ϕ(z)` is integrable.
* `integral_id_mul_gaussianPDFReal_Ioi`: `∫_(a,∞) z·ϕ(z) dz = ϕ(a)`.
* `integral_sq_mul_gaussianPDFReal_Ioi`: `∫_(a,∞) z²·ϕ(z) dz = a·ϕ(a) + 1 − Φ(a)`.
* `integral_gaussianPDFReal_Ioi`: `∫_(a,∞) ϕ = 1 − Φ(a)`.
* `integral_max_sub_mul_gaussianPDFReal`: `∫ max (x − z) 0 · ϕ(x) dx = ϕ(z) − z·(1 − Φ(z))`,
  the stop-loss transform of `N(0, 1)`.
* `gaussian_call_formula`: for `W ~ N(m, v)` with `v ≠ 0`, `E[(W − K)⁺] = (m − K)·Φ(d) + √v·ϕ(d)`,
  `d = (m − K)/√v`; `gaussian_put_formula` is the put mirror.

## Tags

truncated normal moment, stop-loss transform, normal tail, Bachelier model, Gaussian CVaR,
expected shortfall, MSC 60E05, MSC 91G70, JEL G13
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Real Filter
open scoped NNReal ENNReal Topology

/-! ### Integrability of `z ↦ z · ϕ(0, 1, z)` -/

/-- The function `z ↦ z · ϕ(0, 1, z)` is integrable on `ℝ` (against Lebesgue).
Derived by transferring `Integrable id (gaussianReal 0 1)` (the existence of the
first moment of `N(0, 1)`) through the withDensity identification of
`gaussianReal`. -/
lemma integrable_id_mul_gaussianPDFReal_volume :
    Integrable (fun z : ℝ ↦ z * gaussianPDFReal 0 1 z) volume := by
  have h_id_integrable : Integrable (id : ℝ → ℝ) (gaussianReal (0 : ℝ) 1) := by
    have h_memLp : MemLp (id : ℝ → ℝ) 2 (gaussianReal (0 : ℝ) 1) := memLp_id_gaussianReal 2
    exact (h_memLp.mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)).integrable le_rfl
  rw [gaussianReal_of_var_ne_zero (0 : ℝ) (one_ne_zero : (1 : ℝ≥0) ≠ 0)] at h_id_integrable
  have h_pdf_meas : Measurable (gaussianPDF (0 : ℝ) 1) := by
    unfold gaussianPDF; fun_prop
  have h_pdf_lt_top : ∀ᵐ z ∂(volume : Measure ℝ), gaussianPDF (0 : ℝ) 1 z < ∞ := by
    refine ae_of_all _ (fun z ↦ ?_)
    unfold gaussianPDF; exact ENNReal.ofReal_lt_top
  rw [integrable_withDensity_iff_integrable_smul' h_pdf_meas h_pdf_lt_top] at h_id_integrable
  have h_eq : (fun z : ℝ ↦ (gaussianPDF (0 : ℝ) 1 z).toReal • id z)
            = (fun z : ℝ ↦ z * gaussianPDFReal 0 1 z) := by
    funext z
    change (gaussianPDF (0 : ℝ) 1 z).toReal • z = z * gaussianPDFReal 0 1 z
    unfold gaussianPDF
    rw [ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _)]
    simp [smul_eq_mul, mul_comm]
  rwa [h_eq] at h_id_integrable

/-! ### Truncated first moment of the standard normal -/

/-- **Truncated mean** of `N(0, 1)` on `(a, ∞)`:
`∫ z in Ioi a, z · ϕ(z) dz = ϕ(a)`.

Proved via FTC for improper integrals (`integral_Ioi_of_hasDerivAt_of_tendsto`)
using the antiderivative `z ↦ -ϕ(z)` of `z ↦ z · ϕ(z)`, and the fact that
`ϕ(z) → 0` as `z → ∞`. -/
lemma integral_id_mul_gaussianPDFReal_Ioi (a : ℝ) :
    ∫ z in Set.Ioi a, z * gaussianPDFReal 0 1 z = gaussianPDFReal 0 1 a := by
  -- Antiderivative of z · ϕ(0,1,z) is -ϕ(0,1,z)
  have h_deriv : ∀ x ∈ Set.Ioi a,
      HasDerivAt (fun z' ↦ -gaussianPDFReal 0 1 z') (x * gaussianPDFReal 0 1 x) x := by
    intro x _; exact hasDerivAt_neg_gaussianPDFReal_zero_one x
  have h_cont : ContinuousWithinAt (fun z' : ℝ ↦ -gaussianPDFReal 0 1 z') (Set.Ici a) a := by
    have : Continuous fun z' : ℝ ↦ -gaussianPDFReal 0 1 z' := by
      unfold gaussianPDFReal; fun_prop
    exact this.continuousWithinAt
  have h_int : IntegrableOn (fun z' : ℝ ↦ z' * gaussianPDFReal 0 1 z') (Set.Ioi a) volume := by
    have h_full : Integrable (fun z' : ℝ ↦ z' * gaussianPDFReal 0 1 z') volume :=
      integrable_id_mul_gaussianPDFReal_volume
    exact h_full.integrableOn
  have h_lim : Tendsto (fun z' : ℝ ↦ -gaussianPDFReal 0 1 z') atTop (𝓝 0) := by
    rw [show (0 : ℝ) = -0 from neg_zero.symm]
    refine Tendsto.neg ?_
    -- gaussianPDFReal 0 1 z = (sqrt(2π))⁻¹ · exp(-z²/2). Both factors handled separately.
    have h_atBot : Tendsto (fun z : ℝ ↦ -(z - 0)^2/2) atTop atBot := by
      have h_sub : Tendsto (fun z : ℝ ↦ (z - 0)^2) atTop atTop := by simp
      have h_neg : Tendsto (fun z : ℝ ↦ -((z - 0)^2)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp h_sub
      have h_div := h_neg.atBot_div_const (by norm_num : (0 : ℝ) < 2)
      simpa using h_div
    have h_exp : Tendsto (fun z : ℝ ↦ Real.exp (-(z - 0)^2/2)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp h_atBot
    have h_mul := h_exp.const_mul ((Real.sqrt (2 * π))⁻¹ : ℝ)
    rw [mul_zero] at h_mul
    convert h_mul using 1
    funext z; simp [gaussianPDFReal_zero_one_apply]
  have hres := integral_Ioi_of_hasDerivAt_of_tendsto h_cont h_deriv h_int h_lim
  -- hres : ∫ z in Ioi a, z * pdf z = 0 - (-pdf a) = pdf a
  linarith [hres]


/-- The first moment of `z ↦ z·ϕ(m,1,z)` exists against Lebesgue: `Integrable id` under
`N(m,1)`, transferred through the withDensity identification (the general-mean sibling of
`integrable_id_mul_gaussianPDFReal_volume`). -/
lemma integrable_id_mul_gaussianPDFReal_m_volume (m : ℝ) :
    Integrable (fun z : ℝ ↦ z * gaussianPDFReal m 1 z) volume := by
  have h1 : Integrable (id : ℝ → ℝ) (gaussianReal m 1) := by
    have h2 := memLp_id_gaussianReal (2 : ℝ≥0) (μ := m) (v := 1)
    exact h2.mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2) |>.integrable le_rfl
  rw [gaussianReal_of_var_ne_zero m (one_ne_zero : (1 : ℝ≥0) ≠ 0)] at h1
  have hpdfm : Measurable (gaussianPDF m 1) := by
    unfold gaussianPDF; fun_prop
  have htop : ∀ᵐ z ∂(volume : Measure ℝ), gaussianPDF m 1 z < ∞ := by
    refine ae_of_all _ (fun z ↦ ?_)
    unfold gaussianPDF
    exact ENNReal.ofReal_lt_top
  rw [integrable_withDensity_iff_integrable_smul' hpdfm htop] at h1
  have h_eq : (fun z : ℝ ↦ (gaussianPDF m 1 z).toReal • id z)
            = (fun z : ℝ ↦ z * gaussianPDFReal m 1 z) := by
    funext z
    change (gaussianPDF m 1 z).toReal • z = z * gaussianPDFReal m 1 z
    unfold gaussianPDF
    rw [ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _)]
    simp [smul_eq_mul, mul_comm]
  rwa [h_eq] at h1


/-- The centered truncated first moment of `N(m,1)`: `∫_(a,∞) (z−m)·ϕ(m,1,z) dz = ϕ(m,1,a)`,
by the fundamental theorem of calculus with antiderivative `−ϕ(m,1,·)` (the shifted sibling
of `integral_id_mul_gaussianPDFReal_Ioi`). -/
lemma integral_sub_id_mul_gaussianPDFReal_Ioi (m a : ℝ) :
    ∫ z in Set.Ioi a, (z - m) * gaussianPDFReal m 1 z = gaussianPDFReal m 1 a := by
  have hderiv : ∀ x ∈ Set.Ioi a,
      HasDerivAt (fun z' : ℝ ↦ -gaussianPDFReal m 1 z') ((x - m) * gaussianPDFReal m 1 x) x :=
    fun x _ ↦ hasDerivAt_neg_gaussianPDFReal_at m x
  have hcont : ContinuousWithinAt (fun z' : ℝ ↦ -gaussianPDFReal m 1 z') (Set.Ici a) a := by
    have hc : Continuous fun z' : ℝ ↦ -gaussianPDFReal m 1 z' :=
      (continuous_gaussianPDFReal m 1).neg
    exact hc.continuousWithinAt
  have hint : IntegrableOn (fun z' : ℝ ↦ (z' - m) * gaussianPDFReal m 1 z') (Set.Ioi a)
      volume := by
    have h1 : Integrable (fun z : ℝ ↦ z * gaussianPDFReal m 1 z) volume :=
      integrable_id_mul_gaussianPDFReal_m_volume m
    have h2 : Integrable (fun z : ℝ ↦ m * gaussianPDFReal m 1 z) volume :=
      (integrable_gaussianPDFReal m 1).const_mul m
    exact (h1.sub h2).congr (Filter.Eventually.of_forall fun z ↦ by
      simp only [Pi.sub_apply]; ring) |>.integrableOn
  have hlim : Filter.Tendsto (fun z' : ℝ ↦ -gaussianPDFReal m 1 z') atTop (nhds 0) := by
    rw [show (0 : ℝ) = -0 from neg_zero.symm]
    refine Filter.Tendsto.neg ?_
    have h_atBot : Filter.Tendsto (fun z : ℝ ↦ -(z - m) ^ 2 / 2) atTop atBot := by
      have hshift : Filter.Tendsto (fun z : ℝ ↦ z - m) atTop atTop :=
        tendsto_atTop_add_const_right atTop (-m) fun _ a => a
      have hsquare : Filter.Tendsto (fun z : ℝ ↦ (z - m) * (z - m)) atTop atTop :=
        hshift.atTop_mul_atTop₀ hshift
      have hdiv : Filter.Tendsto (fun z : ℝ ↦ (z - m) ^ 2) atTop atTop :=
        hsquare.congr (fun z ↦ by rw [pow_two])
      have hneg : Filter.Tendsto (fun z : ℝ ↦ -((z - m) ^ 2)) atTop atBot :=
        tendsto_neg_atBot_iff.mpr hdiv
      exact hneg.atBot_div_const (show (0 : ℝ) < 2 by norm_num)
    have h_exp : Filter.Tendsto (fun z : ℝ ↦ Real.exp (-(z - m) ^ 2 / 2)) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp h_atBot
    have h_mul := h_exp.const_mul ((Real.sqrt (2 * π))⁻¹ : ℝ)
    rw [mul_zero] at h_mul
    convert h_mul using 1
    funext z
    unfold gaussianPDFReal
    simp [NNReal.coe_one]
  have hres := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint hlim
  linarith [hres]

/-! ### Tail mass and the stop-loss transform -/

/-- **Gaussian tail mass in pdf form**: `∫_{Ioi a} ϕ(x) dx = 1 − Φ(a)`. -/
lemma integral_gaussianPDFReal_Ioi (a : ℝ) :
    ∫ x in Set.Ioi a, gaussianPDFReal 0 1 x = 1 - Phi a := by
  have h_meas : (gaussianReal (0 : ℝ) 1 (Set.Ioi a)).toReal
      = ∫ x in Set.Ioi a, gaussianPDFReal 0 1 x := by
    rw [gaussianReal_apply_eq_integral _ one_ne_zero]
    exact ENNReal.toReal_ofReal <| setIntegral_nonneg measurableSet_Ioi
      (fun _ _ ↦ gaussianPDFReal_nonneg _ _ _)
  rw [← h_meas, gaussianReal_Ioi_toReal, Phi_neg]

/-- The density-weighted second moment of a standard normal is integrable. -/
theorem integrable_sq_mul_gaussianPDFReal_volume :
    Integrable (fun x : ℝ ↦ x ^ 2 * gaussianPDFReal 0 1 x) volume := by
  have h := (integrable_rpow_mul_exp_neg_mul_sq
    (b := (1 : ℝ) / 2) (s := 2) (by norm_num) (by norm_num)).const_mul
      (Real.sqrt (2 * Real.pi))⁻¹
  convert h using 1
  funext x
  simp only [gaussianPDFReal_zero_one_apply, Real.rpow_two]
  rw [show -(x ^ 2) / 2 = -((1 : ℝ) / 2) * x ^ 2 by ring]
  ring

/-- The polynomial factor in the first density-weighted moment still vanishes at infinity. -/
theorem tendsto_id_mul_gaussianPDFReal_atTop :
    Tendsto (fun x : ℝ ↦ x * gaussianPDFReal 0 1 x) atTop (𝓝 0) := by
  have h := (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg
    (by norm_num : (0 : ℝ) < 1 / 2) 1).tendsto_zero_of_tendsto
      (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (by norm_num : -((1 : ℝ) / 2) < 0)))
  have hc := h.const_mul (Real.sqrt (2 * Real.pi))⁻¹
  simp only [mul_zero] at hc
  convert hc using 1
  funext x
  simp only [gaussianPDFReal_zero_one_apply, Real.rpow_one]
  rw [show -(x ^ 2) / 2 = -((1 : ℝ) / 2) * x ^ 2 by ring]
  ring

/-- The second standard-normal tail moment, obtained by differentiating `Φ(x) − xϕ(x)`. -/
theorem integral_sq_mul_gaussianPDFReal_Ioi (a : ℝ) :
    ∫ x in Set.Ioi a, x ^ 2 * gaussianPDFReal 0 1 x =
      a * gaussianPDFReal 0 1 a + 1 - Phi a := by
  have hd (x : ℝ) : HasDerivAt (fun y ↦ Phi y - y * gaussianPDFReal 0 1 y)
      (x ^ 2 * gaussianPDFReal 0 1 x) x := by
    convert (hasDerivAt_Phi x).sub
      ((hasDerivAt_id x).mul (hasDerivAt_gaussianPDFReal_zero_one x)) using 1
    · rfl
    · simp only [id_eq]
      ring
  have hl : Tendsto (fun x : ℝ ↦ Phi x - x * gaussianPDFReal 0 1 x) atTop (𝓝 1) := by
    have hPhi : Tendsto Phi atTop (𝓝 1) :=
      cdf_gaussianReal_zero_one ▸ tendsto_cdf_atTop (gaussianReal 0 1)
    simpa using hPhi.sub tendsto_id_mul_gaussianPDFReal_atTop
  have h := integral_Ioi_of_hasDerivAt_of_tendsto
    ((hd a).continuousAt.continuousWithinAt) (fun x _ ↦ hd x)
    integrable_sq_mul_gaussianPDFReal_volume.integrableOn hl
  linarith [h]

/-- **Standard-normal expected shortfall**: `E[(Z − z)⁺] = ϕ(z) − z·(1 − Φ(z))`.
The positive part localizes the integral to the tail `Ioi z`, where it splits
into the truncated first moment (`= ϕ(z)`) minus `z` times the tail mass. -/
lemma integral_max_sub_mul_gaussianPDFReal (z : ℝ) :
    ∫ x, max (x - z) 0 * gaussianPDFReal 0 1 x
      = gaussianPDFReal 0 1 z - z * (1 - Phi z) := by
  have h_eq : (fun x ↦ max (x - z) 0 * gaussianPDFReal 0 1 x)
      = Set.indicator (Set.Ioi z) (fun x ↦ (x - z) * gaussianPDFReal 0 1 x) := by
    funext x
    by_cases hx : x ∈ Set.Ioi z
    · rw [Set.indicator_of_mem hx, max_eq_left (sub_nonneg.2 (Set.mem_Ioi.1 hx).le)]
    · have hxz : x ≤ z := not_lt.1 (fun h ↦ hx (Set.mem_Ioi.2 h))
      rw [Set.indicator_of_notMem hx, max_eq_right (sub_nonpos.2 hxz), zero_mul]
  rw [h_eq, integral_indicator measurableSet_Ioi]
  have h_int_x : IntegrableOn (fun x ↦ x * gaussianPDFReal 0 1 x) (Set.Ioi z) volume :=
    integrable_id_mul_gaussianPDFReal_volume.integrableOn
  have h_int_pdf : IntegrableOn (fun x ↦ z * gaussianPDFReal 0 1 x) (Set.Ioi z) volume :=
    ((integrable_gaussianPDFReal 0 1).const_mul z).integrableOn
  calc ∫ x in Set.Ioi z, (x - z) * gaussianPDFReal 0 1 x
      = ∫ x in Set.Ioi z,
          (x * gaussianPDFReal 0 1 x - z * gaussianPDFReal 0 1 x) := by
        congr 1; funext x; ring
    _ = (∫ x in Set.Ioi z, x * gaussianPDFReal 0 1 x)
          - ∫ x in Set.Ioi z, z * gaussianPDFReal 0 1 x :=
        integral_sub h_int_x h_int_pdf
    _ = gaussianPDFReal 0 1 z - z * (1 - Phi z) := by
        rw [integral_id_mul_gaussianPDFReal_Ioi, integral_const_mul,
          integral_gaussianPDFReal_Ioi]

/-! ### The stop-loss transform of a general Gaussian law -/

/-- **Call payoff under a Gaussian law**: if `W ~ N(m, v)` with `v ≠ 0`, then for any
strike `K` (of either sign),

    E[(W − K)⁺] = (m − K)·Φ(d) + √v·ϕ(d),   d = (m − K)/√v.

Standardize `W` to `Z = (W − m)/√v ~ N(0, 1)` (`hasLaw_sub_div_of_gaussianReal`), where the
payoff is `√v·(Z + d)⁺`, and read the integral off the standard-normal stop-loss transform
`integral_max_sub_mul_gaussianPDFReal` at `−d`. The Bachelier call
(`Models/Bachelier/Bachelier`) is the instance `W = S_0 + σ√T·Z`. -/
theorem gaussian_call_formula {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {W : Ω → ℝ} {m : ℝ} {v : ℝ≥0}
    (hW : HasLaw W (gaussianReal m v) P) (hv : v ≠ 0) (K : ℝ) :
    ∫ ω, max (W ω - K) 0 ∂P
      = (m - K) * Phi ((m - K) / Real.sqrt (v : ℝ))
        + Real.sqrt (v : ℝ) * gaussianPDFReal 0 1 ((m - K) / Real.sqrt (v : ℝ)) := by
  have hvpos : 0 < (v : ℝ) := NNReal.coe_pos.2 hv.bot_lt
  set s : ℝ := Real.sqrt (v : ℝ)
  have hs : 0 < s := Real.sqrt_pos.2 hvpos
  set d : ℝ := (m - K) / s
  have hsd : s * d = m - K := by simp only [d]; field_simp
  have hZ : HasLaw (fun ω ↦ (W ω - m) / s) (gaussianReal 0 1) P :=
    hasLaw_sub_div_of_gaussianReal hW hs (Real.sq_sqrt v.coe_nonneg).symm
  have hWcomp : (fun ω ↦ max (W ω - K) 0)
      = (fun z ↦ max (m + s * z - K) 0) ∘ (fun ω ↦ (W ω - m) / s) := by
    funext ω
    have hWω : W ω - K = m + s * ((W ω - m) / s) - K := by
      field_simp
      ring
    rw [Function.comp_apply, hWω]
  have h_payoff_meas : Measurable fun z : ℝ ↦ max (m + s * z - K) 0 := by fun_prop
  -- The payoff is `s · (z + d)⁺`, so the integral is `s` times the stop-loss transform.
  have hpt (z : ℝ) : gaussianPDFReal 0 1 z • max (m + s * z - K) 0
      = s * (max (z - -d) 0 * gaussianPDFReal 0 1 z) := by
    have h : m + s * z - K = s * (z - -d) := by linear_combination -hsd
    have hmax := mul_max_of_nonneg (z - -d) 0 hs.le
    rw [mul_zero] at hmax
    rw [smul_eq_mul, h, ← hmax]; ring
  rw [hWcomp, hZ.integral_comp h_payoff_meas.aestronglyMeasurable,
    integral_gaussianReal_eq_integral_smul (one_ne_zero : (1 : ℝ≥0) ≠ 0),
    integral_congr_ae (Filter.Eventually.of_forall hpt), integral_const_mul,
    integral_max_sub_mul_gaussianPDFReal, gaussianPDFReal_zero_one_neg, Phi_neg]
  linear_combination Phi d * hsd

/-- **Put payoff under a Gaussian law**: if `W ~ N(m, v)` with `v ≠ 0`, then for any
strike `K`,

    E[(K − W)⁺] = (K − m)·Φ((K − m)/√v) + √v·ϕ((K − m)/√v),

the put mirror of `gaussian_call_formula`: `(K − W)⁺` is the call `(-W − (-K))⁺` on the
negated Gaussian `−W ~ N(−m, v)`, so the call formula applies verbatim (the normal-model
put-call parity `put = call − forward` in disguise). -/
theorem gaussian_put_formula {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {W : Ω → ℝ} {m : ℝ} {v : ℝ≥0}
    (hW : HasLaw W (gaussianReal m v) P) (hv : v ≠ 0) (K : ℝ) :
    ∫ ω, max (K - W ω) 0 ∂P
      = (K - m) * Phi ((K - m) / Real.sqrt (v : ℝ))
        + Real.sqrt (v : ℝ) * gaussianPDFReal 0 1 ((K - m) / Real.sqrt (v : ℝ)) := by
  have hcall := gaussian_call_formula (gaussianReal_neg hW) hv (-K)
  have hmean : (-m : ℝ) - -K = K - m := by ring
  rw [hmean] at hcall
  have hfun : (fun ω ↦ max (K - W ω) 0) = (fun ω ↦ max (-W ω - -K) 0) := by
    funext ω; congr 1; ring
  rw [hfun]
  exact hcall

/-! ### Centered partial moments of a general Gaussian law -/

/-- `x^j · ϕ(0,1,x)` vanishes at `+∞` for every fixed power `j`: the Gaussian decay dominates
any polynomial. The boundary term of every higher partial moment (the general-power sibling of
`tendsto_id_mul_gaussianPDFReal_atTop`). -/
lemma tendsto_pow_mul_gaussianPDFReal_atTop (j : ℕ) :
    Tendsto (fun x : ℝ ↦ x ^ j * gaussianPDFReal 0 1 x) atTop (𝓝 0) := by
  have h := (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg
    (by norm_num : (0 : ℝ) < 1 / 2) (j : ℝ)).tendsto_zero_of_tendsto
      (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (by norm_num : -((1 : ℝ) / 2) < 0)))
  have hc := h.const_mul (Real.sqrt (2 * Real.pi))⁻¹
  simp only [mul_zero] at hc
  convert hc using 1
  funext x
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, Real.rpow_natCast]
  rw [show -(x ^ 2) / 2 = -((1 : ℝ) / 2) * x ^ 2 by ring]
  ring

/-- `z^j · ϕ(m,1,z)` is integrable on `ℝ` for every power `j` and every mean `m`:
the `j`-th moment of `N(m,1)` exists (`memLp_id_gaussianReal`), transferred through the
withDensity identification of the Gaussian law (the general-power sibling of
`integrable_id_mul_gaussianPDFReal_m_volume`). -/
lemma integrable_pow_mul_gaussianPDFReal_m_volume (m : ℝ) (j : ℕ) :
    Integrable (fun z : ℝ ↦ z ^ j * gaussianPDFReal m 1 z) volume := by
  have h3 : Integrable (fun x : ℝ ↦ x ^ j) (gaussianReal m 1) := by
    simpa using integrable_eval_gaussianReal (Polynomial.X ^ j) m 1
  rw [gaussianReal_of_var_ne_zero m (one_ne_zero : (1 : ℝ≥0) ≠ 0)] at h3
  have hpdfm : Measurable (gaussianPDF m 1) := by
    unfold gaussianPDF; fun_prop
  have htop : ∀ᵐ z ∂(volume : Measure ℝ), gaussianPDF m 1 z < ∞ := by
    refine ae_of_all _ (fun z ↦ ?_)
    unfold gaussianPDF
    exact ENNReal.ofReal_lt_top
  rw [integrable_withDensity_iff_integrable_smul' hpdfm htop] at h3
  have h_eq : (fun z : ℝ ↦ (gaussianPDF m 1 z).toReal • z ^ j)
      = fun z : ℝ ↦ z ^ j * gaussianPDFReal m 1 z := by
    funext z
    unfold gaussianPDF
    rw [ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _)]
    simp [smul_eq_mul, mul_comm]
  rwa [h_eq] at h3

/-- The derivative of the general-mean Gaussian density: `ϕ(m,1,·)' = −(z−m)·ϕ(m,1,z)`, the
composition of `hasDerivAt_gaussianPDFReal_zero_one` with the shift (the un-negged sibling of
`hasDerivAt_neg_gaussianPDFReal_at`). -/
lemma hasDerivAt_gaussianPDFReal_m (m x : ℝ) :
    HasDerivAt (fun z' : ℝ ↦ gaussianPDFReal m 1 z')
      (-(x - m) * gaussianPDFReal m 1 x) x := by
  have h1 := (hasDerivAt_gaussianPDFReal_zero_one (x - m)).comp x
    ((hasDerivAt_id x).sub_const m)
  rw [Function.comp_def] at h1
  simp only [id_eq, mul_one] at h1
  rw [show ((fun z' : ℝ ↦ gaussianPDFReal 0 1 (z' - m))
      = fun z' : ℝ ↦ gaussianPDFReal m 1 z') from by
      funext z'
      rw [gaussianPDFReal_sub (x := z') (y := m) (μ := 0) (v := 1), zero_add],
    show (-((x - m) * gaussianPDFReal 0 1 (x - m))
        = -(x - m) * gaussianPDFReal m 1 x) from by
      rw [gaussianPDFReal_sub (x := x) (y := m) (μ := 0) (v := 1), zero_add]
      ring] at h1
  exact h1

/-- `(z − m)^j · ϕ(m,1,z)` vanishes at `+∞`: the shift of the standard-normal boundary fact. -/
lemma tendsto_sub_id_pow_mul_gaussianPDFReal_m_atTop (m : ℝ) (j : ℕ) :
    Tendsto (fun z : ℝ ↦ (z - m) ^ j * gaussianPDFReal m 1 z) atTop (𝓝 0) := by
  have hshift : (fun z : ℝ ↦ (z - m) ^ j * gaussianPDFReal m 1 z)
      = (fun z : ℝ ↦ (z - m) ^ j * gaussianPDFReal 0 1 (z - m)) := by
    funext z
    rw [gaussianPDFReal_sub (x := z) (y := m) (μ := 0) (v := 1), zero_add]
  have hinner : Tendsto (fun z : ℝ ↦ z - m) atTop atTop := by
    apply tendsto_atTop_atTop.2
    intro b
    exact ⟨b + m, fun x hx => by linarith⟩
  rw [hshift]
  change Tendsto ((fun u : ℝ ↦ u ^ j * gaussianPDFReal 0 1 u)
      ∘ (fun z : ℝ ↦ z - m)) atTop (𝓝 0)
  exact Tendsto.comp (tendsto_pow_mul_gaussianPDFReal_atTop j) hinner

/-- The tail mass of `N(m,1)` over `(a, ∞)` is `Φ(m − a)` (the general-mean sibling of
`integral_gaussianPDFReal_Ioi`). -/
lemma integral_gaussianPDFReal_m_Ioi (m a : ℝ) :
    ∫ z in Set.Ioi a, gaussianPDFReal m 1 z = Phi (m - a) := by
  have htail := gaussianReal_Ioi_eq_ofReal_Phi (T := 1) one_ne_zero m a
  simp only [NNReal.coe_one, Real.sqrt_one, div_one] at htail
  rw [setIntegral_gaussianPDFReal_eq_toReal measurableSet_Ioi m, htail,
    ENNReal.toReal_ofReal (Phi_nonneg _)]

/-- The centered second partial moment of `N(m,1)`: `∫_(a,∞) (z−m)²·ϕ(m,1,z) dz
= (a−m)·ϕ(m,1,a) + Φ(m−a)`, by the fundamental theorem of calculus with antiderivative
`z ↦ −(z−m)·ϕ(m,1,z)`, whose derivative is `(z−m)²·ϕ − ϕ`. -/
lemma integral_sub_id_sq_mul_gaussianPDFReal_m_Ioi (m a : ℝ) :
    ∫ z in Set.Ioi a, (z - m) ^ 2 * gaussianPDFReal m 1 z
      = (a - m) * gaussianPDFReal m 1 a + Phi (m - a) := by
  have hpdfint : Integrable (gaussianPDFReal m 1) volume :=
    integrable_gaussianPDFReal m 1
  have hint1 : IntegrableOn (fun z : ℝ ↦ (z - m) ^ 2 * gaussianPDFReal m 1 z)
      (Set.Ioi a) volume := by
    have hfun : (fun z : ℝ ↦ (z - m) ^ 2 * gaussianPDFReal m 1 z)
        = fun z : ℝ ↦ (z ^ 2 - 2 * m * z + m ^ 2) * gaussianPDFReal m 1 z := by
      funext z; ring
    rw [hfun]
    exact (((integrable_pow_mul_gaussianPDFReal_m_volume m 2).sub
      ((integrable_pow_mul_gaussianPDFReal_m_volume m 1).const_mul (2 * m))).add
      ((integrable_gaussianPDFReal m 1).const_mul (m ^ 2))).congr
      (Filter.Eventually.of_forall fun z ↦ by
        simp only [Pi.sub_apply, Pi.add_apply]; ring) |>.integrableOn
  have hint2 : IntegrableOn (gaussianPDFReal m 1) (Set.Ioi a) volume :=
    hpdfint.integrableOn
  have hint : IntegrableOn (fun z : ℝ ↦ (z - m) ^ 2 * gaussianPDFReal m 1 z
      - gaussianPDFReal m 1 z) (Set.Ioi a) volume := by
    have hfun : (fun z : ℝ ↦ (z - m) ^ 2 * gaussianPDFReal m 1 z
        - gaussianPDFReal m 1 z)
        = fun z : ℝ ↦ (z ^ 2 - 2 * m * z + (m ^ 2 - 1)) * gaussianPDFReal m 1 z := by
      funext z; ring
    rw [hfun]
    exact (((integrable_pow_mul_gaussianPDFReal_m_volume m 2).sub
      ((integrable_pow_mul_gaussianPDFReal_m_volume m 1).const_mul (2 * m))).add
      ((integrable_gaussianPDFReal m 1).const_mul (m ^ 2 - 1))).congr
      (Filter.Eventually.of_forall fun z ↦ by
        simp only [Pi.sub_apply, Pi.add_apply]; ring) |>.integrableOn
  have hderiv : ∀ x : ℝ,
      HasDerivAt (fun z' : ℝ ↦ -((z' - m) * gaussianPDFReal m 1 z'))
        ((x - m) ^ 2 * gaussianPDFReal m 1 x - gaussianPDFReal m 1 x) x := by
    intro x
    have h := ((hasDerivAt_id x).sub_const m).mul (hasDerivAt_gaussianPDFReal_m m x)
    simp only [id_eq] at h
    rw [show ((fun z' : ℝ ↦ z' - m) * (fun z' : ℝ ↦ gaussianPDFReal m 1 z')
        = fun z' : ℝ ↦ (z' - m) * gaussianPDFReal m 1 z') from by
        funext z'; simp only [Pi.mul_apply],
      show (1 * gaussianPDFReal m 1 x + (x - m) * (-(x - m) * gaussianPDFReal m 1 x))
        = (gaussianPDFReal m 1 x - (x - m) ^ 2 * gaussianPDFReal m 1 x) from by ring] at h
    have h2 := h.neg
    rw [show (-(gaussianPDFReal m 1 x - (x - m) ^ 2 * gaussianPDFReal m 1 x))
        = ((x - m) ^ 2 * gaussianPDFReal m 1 x - gaussianPDFReal m 1 x) from by ring] at h2
    exact h2
  have hcont : ContinuousWithinAt (fun z' : ℝ ↦ -((z' - m) * gaussianPDFReal m 1 z'))
      (Set.Ici a) a := by
    refine Continuous.continuousWithinAt (Continuous.neg ?_)
    exact (Continuous.mul (by fun_prop) (continuous_gaussianPDFReal m 1))
  have hl : Tendsto (fun z : ℝ ↦ -((z - m) * gaussianPDFReal m 1 z)) atTop (𝓝 0) := by
    simpa [pow_one] using (tendsto_sub_id_pow_mul_gaussianPDFReal_m_atTop m 1).neg
  have h := integral_Ioi_of_hasDerivAt_of_tendsto hcont (fun x _ ↦ hderiv x) hint hl
  rw [integral_sub hint1 hint2, integral_gaussianPDFReal_m_Ioi] at h
  linarith

/-- The centered third partial moment of `N(m,1)`: `∫_(a,∞) (z−m)³·ϕ(m,1,z) dz
= ((a−m)²+2)·ϕ(m,1,a)` — the third moment of the truncated shifted law, by the fundamental
theorem of calculus with antiderivative `z ↦ −(z−m)²·ϕ(m,1,z)`. -/
lemma integral_sub_id_cube_mul_gaussianPDFReal_m_Ioi (m a : ℝ) :
    ∫ z in Set.Ioi a, (z - m) ^ 3 * gaussianPDFReal m 1 z
      = ((a - m) ^ 2 + 2) * gaussianPDFReal m 1 a := by
  have hpdfint : Integrable (gaussianPDFReal m 1) volume :=
    integrable_gaussianPDFReal m 1
  have hint1 : IntegrableOn (fun z : ℝ ↦ (z - m) ^ 3 * gaussianPDFReal m 1 z)
      (Set.Ioi a) volume := by
    have hfun : (fun z : ℝ ↦ (z - m) ^ 3 * gaussianPDFReal m 1 z)
        = fun z : ℝ ↦ (z ^ 3 - 3 * m * z ^ 2 + 3 * m ^ 2 * z - m ^ 3)
            * gaussianPDFReal m 1 z := by
      funext z; ring
    rw [hfun]
    refine ((((integrable_pow_mul_gaussianPDFReal_m_volume m 3).sub
      ((integrable_pow_mul_gaussianPDFReal_m_volume m 2).const_mul (3 * m))).add
      ((integrable_pow_mul_gaussianPDFReal_m_volume m 1).const_mul (3 * m ^ 2))).sub
      ((integrable_gaussianPDFReal m 1).const_mul (m ^ 3))).congr
      (Filter.Eventually.of_forall fun z ↦ by
        simp only [Pi.sub_apply, Pi.add_apply]; ring) |>.integrableOn
  have hsubint : IntegrableOn (fun z : ℝ ↦ 2 * (z - m) * gaussianPDFReal m 1 z)
      (Set.Ioi a) volume := by
    have hfun : (fun z : ℝ ↦ 2 * (z - m) * gaussianPDFReal m 1 z)
        = fun z : ℝ ↦ (2 * z - 2 * m) * gaussianPDFReal m 1 z := by
      funext z; ring
    rw [hfun]
    exact (((integrable_pow_mul_gaussianPDFReal_m_volume m 1).const_mul 2).sub
      ((integrable_gaussianPDFReal m 1).const_mul (2 * m))).congr
      (Filter.Eventually.of_forall fun z ↦ by
        simp only [Pi.sub_apply]; ring) |>.integrableOn
  have hint : IntegrableOn (fun z : ℝ ↦ (z - m) ^ 3 * gaussianPDFReal m 1 z
      - 2 * (z - m) * gaussianPDFReal m 1 z) (Set.Ioi a) volume := by
    have hfun : (fun z : ℝ ↦ (z - m) ^ 3 * gaussianPDFReal m 1 z
        - 2 * (z - m) * gaussianPDFReal m 1 z)
        = fun z : ℝ ↦ (z ^ 3 - 3 * m * z ^ 2 + (3 * m ^ 2 - 2) * z - m ^ 3 + 2 * m)
            * gaussianPDFReal m 1 z := by
      funext z; ring
    rw [hfun]
    refine ((((integrable_pow_mul_gaussianPDFReal_m_volume m 3).sub
      ((integrable_pow_mul_gaussianPDFReal_m_volume m 2).const_mul (3 * m))).add
      ((integrable_pow_mul_gaussianPDFReal_m_volume m 1).const_mul (3 * m ^ 2 - 2))).sub
      ((integrable_gaussianPDFReal m 1).const_mul (m ^ 3 - 2 * m))).congr
      (Filter.Eventually.of_forall fun z ↦ by
        simp only [Pi.sub_apply, Pi.add_apply]; ring) |>.integrableOn
  have hderiv : ∀ x : ℝ,
      HasDerivAt (fun z' : ℝ ↦ -((z' - m) ^ 2 * gaussianPDFReal m 1 z'))
        ((x - m) ^ 3 * gaussianPDFReal m 1 x
          - 2 * (x - m) * gaussianPDFReal m 1 x) x := by
    intro x
    have hsq : HasDerivAt (fun z' : ℝ ↦ (z' - m) ^ 2) (2 * (x - m)) x := by
      have h := ((hasDerivAt_id x).sub_const m).mul ((hasDerivAt_id x).sub_const m)
      simp only [id_eq] at h
      rw [show ((fun z' : ℝ ↦ z' - m) * (fun z' : ℝ ↦ z' - m)
          = fun z' : ℝ ↦ (z' - m) ^ 2) from by
          funext z'; simp only [Pi.mul_apply]; ring,
        show (1 * (x - m) + (x - m) * 1) = 2 * (x - m) from by ring] at h
      exact h
    have h := hsq.mul (hasDerivAt_gaussianPDFReal_m m x)
    rw [show ((fun z' : ℝ ↦ (z' - m) ^ 2) * (fun z' : ℝ ↦ gaussianPDFReal m 1 z')
        = fun z' : ℝ ↦ (z' - m) ^ 2 * gaussianPDFReal m 1 z') from by
        funext z'; simp only [Pi.mul_apply],
      show (2 * (x - m) * gaussianPDFReal m 1 x
          + (x - m) ^ 2 * (-(x - m) * gaussianPDFReal m 1 x))
        = (2 * (x - m) * gaussianPDFReal m 1 x
          - (x - m) ^ 3 * gaussianPDFReal m 1 x) from by ring] at h
    have h2 := h.neg
    rw [show (-(2 * (x - m) * gaussianPDFReal m 1 x
        - (x - m) ^ 3 * gaussianPDFReal m 1 x))
        = ((x - m) ^ 3 * gaussianPDFReal m 1 x
          - 2 * (x - m) * gaussianPDFReal m 1 x) from by ring] at h2
    exact h2
  have hcont : ContinuousWithinAt (fun z' : ℝ ↦ -((z' - m) ^ 2 * gaussianPDFReal m 1 z'))
      (Set.Ici a) a := by
    refine Continuous.continuousWithinAt (Continuous.neg ?_)
    exact (Continuous.mul (by fun_prop) (continuous_gaussianPDFReal m 1))
  have hl : Tendsto (fun z : ℝ ↦ -((z - m) ^ 2 * gaussianPDFReal m 1 z)) atTop (𝓝 0) := by
    simpa using (tendsto_sub_id_pow_mul_gaussianPDFReal_m_atTop m 2).neg
  have h := integral_Ioi_of_hasDerivAt_of_tendsto hcont (fun x _ ↦ hderiv x) hint hl
  rw [integral_sub hint1 hsubint] at h
  have hsub := integral_sub_id_mul_gaussianPDFReal_Ioi m a
  have h2sub : ∫ z in Set.Ioi a, 2 * (z - m) * gaussianPDFReal m 1 z
      = 2 * gaussianPDFReal m 1 a := by
    rw [show (fun z : ℝ ↦ 2 * (z - m) * gaussianPDFReal m 1 z)
        = fun z : ℝ ↦ 2 * ((z - m) * gaussianPDFReal m 1 z) from by funext z; ring,
      integral_const_mul, integral_sub_id_mul_gaussianPDFReal_Ioi]
  linarith

/-- The centered fourth partial moment of `N(m,1)`: `∫_(a,∞) (z−m)⁴·ϕ(m,1,z) dz
= ((a−m)³+3(a−m))·ϕ(m,1,a) + 3·Φ(m−a)` — the fourth moment of the truncated shifted law,
by the fundamental theorem of calculus with antiderivative `z ↦ −(z−m)³·ϕ(m,1,z)`. -/
lemma integral_sub_id_pow_four_mul_gaussianPDFReal_m_Ioi (m a : ℝ) :
    ∫ z in Set.Ioi a, (z - m) ^ 4 * gaussianPDFReal m 1 z
      = ((a - m) ^ 3 + 3 * (a - m)) * gaussianPDFReal m 1 a + 3 * Phi (m - a) := by
  have hpdfint : Integrable (gaussianPDFReal m 1) volume :=
    integrable_gaussianPDFReal m 1
  have hint1 : IntegrableOn (fun z : ℝ ↦ (z - m) ^ 4 * gaussianPDFReal m 1 z)
      (Set.Ioi a) volume := by
    have hfun : (fun z : ℝ ↦ (z - m) ^ 4 * gaussianPDFReal m 1 z)
        = fun z : ℝ ↦ (z ^ 4 - 4 * m * z ^ 3 + 6 * m ^ 2 * z ^ 2 - 4 * m ^ 3 * z + m ^ 4)
            * gaussianPDFReal m 1 z := by
      funext z; ring
    rw [hfun]
    refine ((((integrable_pow_mul_gaussianPDFReal_m_volume m 4).sub
      ((integrable_pow_mul_gaussianPDFReal_m_volume m 3).const_mul (4 * m))).add
      ((integrable_pow_mul_gaussianPDFReal_m_volume m 2).const_mul (6 * m ^ 2))).sub
      (((integrable_pow_mul_gaussianPDFReal_m_volume m 1).const_mul (4 * m ^ 3)).sub
        ((integrable_gaussianPDFReal m 1).const_mul (m ^ 4)))).congr
      (Filter.Eventually.of_forall fun z ↦ by
        simp only [Pi.sub_apply, Pi.add_apply]; ring) |>.integrableOn
  have hsubint : IntegrableOn (fun z : ℝ ↦ 3 * (z - m) ^ 2 * gaussianPDFReal m 1 z)
      (Set.Ioi a) volume := by
    have hfun : (fun z : ℝ ↦ 3 * (z - m) ^ 2 * gaussianPDFReal m 1 z)
        = fun z : ℝ ↦ (3 * z ^ 2 - 6 * m * z + 3 * m ^ 2) * gaussianPDFReal m 1 z := by
      funext z; ring
    rw [hfun]
    refine (((integrable_pow_mul_gaussianPDFReal_m_volume m 2).const_mul 3).sub
      ((integrable_pow_mul_gaussianPDFReal_m_volume m 1).const_mul (6 * m))).add
      ((integrable_gaussianPDFReal m 1).const_mul (3 * m ^ 2)) |>.congr
      (Filter.Eventually.of_forall fun z ↦ by
        simp only [Pi.sub_apply, Pi.add_apply]; ring) |>.integrableOn
  have hint : IntegrableOn (fun z : ℝ ↦ (z - m) ^ 4 * gaussianPDFReal m 1 z
      - 3 * (z - m) ^ 2 * gaussianPDFReal m 1 z) (Set.Ioi a) volume := by
    have hfun : (fun z : ℝ ↦ (z - m) ^ 4 * gaussianPDFReal m 1 z
        - 3 * (z - m) ^ 2 * gaussianPDFReal m 1 z)
        = fun z : ℝ ↦ (z ^ 4 - 4 * m * z ^ 3 + (6 * m ^ 2 - 3) * z ^ 2
            - 4 * m ^ 3 * z + 6 * m * z + m ^ 4 - 3 * m ^ 2) * gaussianPDFReal m 1 z := by
      funext z; ring
    rw [hfun]
    refine (((((integrable_pow_mul_gaussianPDFReal_m_volume m 4).sub
      ((integrable_pow_mul_gaussianPDFReal_m_volume m 3).const_mul (4 * m))).add
      ((integrable_pow_mul_gaussianPDFReal_m_volume m 2).const_mul (6 * m ^ 2 - 3))).add
      ((integrable_pow_mul_gaussianPDFReal_m_volume m 1).const_mul
        (6 * m - 4 * m ^ 3))).add
      ((integrable_gaussianPDFReal m 1).const_mul (m ^ 4 - 3 * m ^ 2))).congr
      (Filter.Eventually.of_forall fun z ↦ by
        simp only [Pi.sub_apply, Pi.add_apply]; ring) |>.integrableOn
  have hderiv : ∀ x : ℝ,
      HasDerivAt (fun z' : ℝ ↦ -((z' - m) ^ 3 * gaussianPDFReal m 1 z'))
        ((x - m) ^ 4 * gaussianPDFReal m 1 x
          - 3 * (x - m) ^ 2 * gaussianPDFReal m 1 x) x := by
    intro x
    have hcu : HasDerivAt (fun z' : ℝ ↦ (z' - m) ^ 3) (3 * (x - m) ^ 2) x := by
      have h := ((hasDerivAt_id x).sub_const m).mul
        (((hasDerivAt_id x).sub_const m).mul ((hasDerivAt_id x).sub_const m))
      simp only [id_eq, Pi.mul_apply] at h
      rw [show ((fun z' : ℝ ↦ z' - m) * ((fun z' : ℝ ↦ z' - m) * (fun z' : ℝ ↦ z' - m))
          = fun z' : ℝ ↦ (z' - m) ^ 3) from by
          funext z'; simp only [Pi.mul_apply]; ring,
        show (1 * ((x - m) * (x - m)) + (x - m) * (1 * (x - m) + (x - m) * 1))
          = 3 * (x - m) ^ 2 from by ring] at h
      exact h
    have h := hcu.mul (hasDerivAt_gaussianPDFReal_m m x)
    rw [show ((fun z' : ℝ ↦ (z' - m) ^ 3) * (fun z' : ℝ ↦ gaussianPDFReal m 1 z')
        = fun z' : ℝ ↦ (z' - m) ^ 3 * gaussianPDFReal m 1 z') from by
        funext z'; simp only [Pi.mul_apply],
      show (3 * (x - m) ^ 2 * gaussianPDFReal m 1 x
          + (x - m) ^ 3 * (-(x - m) * gaussianPDFReal m 1 x))
        = (3 * (x - m) ^ 2 * gaussianPDFReal m 1 x
          - (x - m) ^ 4 * gaussianPDFReal m 1 x) from by ring] at h
    have h2 := h.neg
    rw [show (-(3 * (x - m) ^ 2 * gaussianPDFReal m 1 x
        - (x - m) ^ 4 * gaussianPDFReal m 1 x))
        = ((x - m) ^ 4 * gaussianPDFReal m 1 x
          - 3 * (x - m) ^ 2 * gaussianPDFReal m 1 x) from by ring] at h2
    exact h2
  have hcont : ContinuousWithinAt (fun z' : ℝ ↦ -((z' - m) ^ 3 * gaussianPDFReal m 1 z'))
      (Set.Ici a) a := by
    refine Continuous.continuousWithinAt (Continuous.neg ?_)
    exact (Continuous.mul (by fun_prop) (continuous_gaussianPDFReal m 1))
  have hl : Tendsto (fun z : ℝ ↦ -((z - m) ^ 3 * gaussianPDFReal m 1 z)) atTop (𝓝 0) := by
    simpa using (tendsto_sub_id_pow_mul_gaussianPDFReal_m_atTop m 3).neg
  have h := integral_Ioi_of_hasDerivAt_of_tendsto hcont (fun x _ ↦ hderiv x) hint hl
  rw [integral_sub hint1 hsubint] at h
  have hsq := integral_sub_id_sq_mul_gaussianPDFReal_m_Ioi m a
  have hmass := integral_gaussianPDFReal_m_Ioi m a
  have h3sub : ∫ z in Set.Ioi a, 3 * (z - m) ^ 2 * gaussianPDFReal m 1 z
      = 3 * ((a - m) * gaussianPDFReal m 1 a + Phi (m - a)) := by
    rw [show (fun z : ℝ ↦ 3 * (z - m) ^ 2 * gaussianPDFReal m 1 z)
        = fun z : ℝ ↦ 3 * ((z - m) ^ 2 * gaussianPDFReal m 1 z) from by funext z; ring,
      integral_const_mul, integral_sub_id_sq_mul_gaussianPDFReal_m_Ioi]
  linarith

/-! ### Polynomial weights against a Gaussian density -/

/-- A polynomial times the density of `N(m, 1)` is integrable. -/
lemma integrable_eval_mul_gaussianPDFReal (p : Polynomial ℝ) (m : ℝ) :
    Integrable (fun z : ℝ ↦ p.eval z * gaussianPDFReal m 1 z) volume := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => exact (hp.add hq).congr (ae_of_all _ fun z ↦ by simp [add_mul])
  | monomial n a =>
    exact ((integrable_pow_mul_gaussianPDFReal_m_volume m n).const_mul a).congr
      (ae_of_all _ fun z ↦ by simp [mul_assoc])

/-- `e^{σz}` times a polynomial times the standard normal density is integrable: completing the
square shifts the mean to `σ`. -/
lemma integrable_exp_mul_eval_mul_gaussianPDFReal (p : Polynomial ℝ) (σ : ℝ) :
    Integrable (fun z : ℝ ↦ Real.exp (σ * z) * (p.eval z * gaussianPDFReal 0 1 z)) volume :=
  ((integrable_eval_mul_gaussianPDFReal p σ).const_mul (Real.exp (σ ^ 2 / 2))).congr
    (ae_of_all _ fun z ↦ by
      linear_combination -(p.eval z) * exp_mul_gaussianPDFReal_zero_one σ z)

/-- A quartic times the density of `N(m, 1)` is integrable. -/
lemma integrable_quartic_gaussianPDFReal_m (m c4 c3 c2 c1 c0 : ℝ) :
    Integrable (fun z : ℝ ↦ (c4 * z ^ 4 + c3 * z ^ 3 + c2 * z ^ 2 + c1 * z + c0)
        * gaussianPDFReal m 1 z) volume :=
  (integrable_eval_mul_gaussianPDFReal (Polynomial.C c4 * Polynomial.X ^ 4
    + Polynomial.C c3 * Polynomial.X ^ 3 + Polynomial.C c2 * Polynomial.X ^ 2
    + Polynomial.C c1 * Polynomial.X + Polynomial.C c0) m).congr
    (ae_of_all _ fun z ↦ by simp)

/-- The shifted density at the threshold: `ϕ(σ,1,σ − d) = ϕ(d)` — the completed square
`(σ − d) − σ = −d` and the evenness of the exponential. -/
lemma gaussianPDFReal_shift_self (σ d : ℝ) :
    gaussianPDFReal σ 1 (σ - d) = gaussianPDFReal 0 1 d := by
  unfold gaussianPDFReal
  simp only [NNReal.coe_one, mul_one, sub_zero]
  rw [show (σ - d - σ) ^ 2 = d ^ 2 from by ring]

/-- `∫_(a,∞) z³·ϕ(z) dz = (a²+2)·ϕ(a)` — the centered third partial moment at mean zero. -/
lemma integral_cube_mul_gaussianPDFReal_Ioi (a : ℝ) :
    ∫ z in Set.Ioi a, z ^ 3 * gaussianPDFReal 0 1 z
      = (a ^ 2 + 2) * gaussianPDFReal 0 1 a := by
  have heq : (fun z : ℝ ↦ (z - 0) ^ 3 * gaussianPDFReal 0 1 z)
      = fun z : ℝ ↦ z ^ 3 * gaussianPDFReal 0 1 z := by
    funext z; simp
  rw [← heq, integral_sub_id_cube_mul_gaussianPDFReal_m_Ioi 0 a]
  simp

/-- `∫_(a,∞) z⁴·ϕ(z) dz = (a³+3a)·ϕ(a) + 3·Φ(−a)` — the centered fourth partial moment at
mean zero. -/
private lemma integral_pow_four_mul_gaussianPDFReal_Ioi (a : ℝ) :
    ∫ z in Set.Ioi a, z ^ 4 * gaussianPDFReal 0 1 z
      = (a ^ 3 + 3 * a) * gaussianPDFReal 0 1 a + 3 * Phi (-a) := by
  have heq : (fun z : ℝ ↦ (z - 0) ^ 4 * gaussianPDFReal 0 1 z)
      = fun z : ℝ ↦ z ^ 4 * gaussianPDFReal 0 1 z := by
    funext z; simp
  rw [← heq, integral_sub_id_pow_four_mul_gaussianPDFReal_m_Ioi 0 a]
  simp

/-- `∫_(a,∞) z²·ϕ(z) dz = a·ϕ(a) + Φ(−a)` — the centered second partial moment at mean zero,
in the tail form. -/
private lemma integral_sq_mul_gaussianPDFReal_Ioi_tail (a : ℝ) :
    ∫ z in Set.Ioi a, z ^ 2 * gaussianPDFReal 0 1 z
      = a * gaussianPDFReal 0 1 a + Phi (-a) := by
  rw [integral_sq_mul_gaussianPDFReal_Ioi, Phi_neg]
  ring

/-- Partial moment of `He₃` against the standard normal: `∫_(a,∞) (z³−3z)·ϕ(z) dz = (a²−1)·ϕ(a)`
(the centered third partial moment at mean zero minus three times the first). -/
lemma integral_he3_gaussianPDFReal_Ioi (a : ℝ) :
    ∫ z in Set.Ioi a, (z ^ 3 - 3 * z) * gaussianPDFReal 0 1 z
      = (a ^ 2 - 1) * gaussianPDFReal 0 1 a := by
  have hfun : (fun z : ℝ ↦ (z ^ 3 - 3 * z) * gaussianPDFReal 0 1 z)
      = fun z : ℝ ↦ z ^ 3 * gaussianPDFReal 0 1 z - 3 * (z * gaussianPDFReal 0 1 z) := by
    funext z; ring
  have hint2 : IntegrableOn (fun z : ℝ ↦ 3 * (z * gaussianPDFReal 0 1 z)) (Set.Ioi a) volume := by
    have h1 : (fun z : ℝ ↦ 3 * (z * gaussianPDFReal 0 1 z))
        = fun z : ℝ ↦ 3 * (z ^ 1 * gaussianPDFReal 0 1 z) := by
      funext z; rw [pow_one]
    rw [h1]
    exact ((integrable_pow_mul_gaussianPDFReal_m_volume 0 1).const_mul 3).integrableOn
  rw [hfun, integral_sub
    ((integrable_pow_mul_gaussianPDFReal_m_volume 0 3).integrableOn) hint2,
    integral_cube_mul_gaussianPDFReal_Ioi, integral_const_mul,
    integral_id_mul_gaussianPDFReal_Ioi]
  ring

/-- Partial moment of `He₄` against the standard normal: `∫_(a,∞) (z⁴−6z²+3)·ϕ(z) dz
= (a³−3a)·ϕ(a)` — the fourth partial moment at mean zero, with the `Φ(−a)` terms cancelling. -/
lemma integral_he4_gaussianPDFReal_Ioi (a : ℝ) :
    ∫ z in Set.Ioi a, (z ^ 4 - 6 * z ^ 2 + 3) * gaussianPDFReal 0 1 z
      = (a ^ 3 - 3 * a) * gaussianPDFReal 0 1 a := by
  have hfun : (fun z : ℝ ↦ (z ^ 4 - 6 * z ^ 2 + 3) * gaussianPDFReal 0 1 z)
      = fun z : ℝ ↦ z ^ 4 * gaussianPDFReal 0 1 z
        - (6 * (z ^ 2 * gaussianPDFReal 0 1 z) - 3 * gaussianPDFReal 0 1 z) := by
    funext z; ring
  have hint1 : IntegrableOn (fun z : ℝ ↦ z ^ 4 * gaussianPDFReal 0 1 z) (Set.Ioi a) volume :=
    (integrable_pow_mul_gaussianPDFReal_m_volume 0 4).integrableOn
  have hintq : IntegrableOn (fun z : ℝ ↦ 6 * (z ^ 2 * gaussianPDFReal 0 1 z)
      - 3 * gaussianPDFReal 0 1 z) (Set.Ioi a) volume := by
    have h2 : (fun z : ℝ ↦ 6 * (z ^ 2 * gaussianPDFReal 0 1 z) - 3 * gaussianPDFReal 0 1 z)
        = fun z : ℝ ↦ (6 * z ^ 2 - 3) * gaussianPDFReal 0 1 z := by
      funext z; ring
    have h3 : (fun z : ℝ ↦ (6 * z ^ 2 - 3) * gaussianPDFReal 0 1 z)
        = fun z : ℝ ↦ (0 * z ^ 4 + 0 * z ^ 3 + 6 * z ^ 2 + 0 * z + -3)
            * gaussianPDFReal 0 1 z := by
      funext z; ring
    rw [h2, h3]
    exact (integrable_quartic_gaussianPDFReal_m 0 0 0 6 0 (-3)).integrableOn
  have hintsq : IntegrableOn (fun z : ℝ ↦ 6 * (z ^ 2 * gaussianPDFReal 0 1 z)) (Set.Ioi a) volume :=
    ((integrable_pow_mul_gaussianPDFReal_m_volume 0 2).const_mul 6).integrableOn
  have hintc : IntegrableOn (fun z : ℝ ↦ 3 * gaussianPDFReal 0 1 z) (Set.Ioi a) volume :=
    ((integrable_gaussianPDFReal 0 1).const_mul 3).integrableOn
  rw [hfun, integral_sub hint1 hintq, integral_sub hintsq hintc,
    integral_pow_four_mul_gaussianPDFReal_Ioi, integral_const_mul,
    integral_sq_mul_gaussianPDFReal_Ioi_tail, integral_const_mul,
    integral_gaussianPDFReal_m_Ioi]
  ring_nf

end MathFinLib
