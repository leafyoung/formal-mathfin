/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import Mathlib
public import MathFin.Foundations.NormalQuantile

/-!
# The noncentral chi-square law, as a Gaussian–Gamma pushforward

Mathlib has the Gamma and Gaussian laws but no chi-square law, central or noncentral. This file
defines the noncentral chi-square law `χ'²_k(λ)` (`k` degrees of freedom, noncentrality `λ`)
through the representation

  `χ'²_k(λ) = law of (Z + √λ)² + G`,  `Z ∼ N(0, 1)` and `G ∼ Gamma((k − 1)/2, rate 1/2)`
  independent,

(Johnson, Kotz and Balakrishnan, *Continuous Univariate Distributions*, vol. 2, 2nd ed. (1995),
ch. 29), i.e. as the pushforward of the product law `N(0, 1) ⊗ Gamma((k − 1)/2, 1/2)` along
`(z, g) ↦ (z + √λ)² + g`. The representation needs real `k > 1`; it uses no Bessel function, no
Poisson-series density and no incomplete gamma function.

## Main results

* `integral_rpow_gammaMeasure`, `integral_id_gammaMeasure`, `integral_sq_gammaMeasure`,
  `variance_id_gammaMeasure`: the Gamma(`a`, `r`) moments `E[G^p] = Γ(a + p)/(Γ(a) r^p)`,
  `E[G] = a/r`, `E[G²] = a(a + 1)/r²`, `Var[G] = a/r²`.
* `integral_add_sq_gaussianReal`: `E[(Z + c)²] = 1 + c²` for `Z ∼ N(0, 1)`.
* `ncChiSqMeasure`, `ncChiSqCDF`: the law and its CDF;
  `isProbabilityMeasure_ncChiSqMeasure`: a probability measure for `k > 1`.
* `integral_id_ncChiSqMeasure`: the mean `E[χ'²_k(λ)] = k + λ` (`k > 1`, `λ ≥ 0`).
* `gaussianReal_real_add_sq_le`: `P((Z + c)² ≤ y) = Φ(√y − c) − Φ(−√y − c)`.
* `ncChiSqCDF_eq_integral`: the CDF as a Gamma mixture of Gaussian legs,
  `P(χ'²_k(λ) ≤ x) = E[Φ(√(x − G) − √λ) − Φ(−√(x − G) − √λ)]`.

## Not proved here

The equivalence with the textbook Poisson-mixture (Bessel-series) definition of `χ'²`, the
reduction to the central `χ²_k = Gamma(k/2, 1/2)` law at `λ = 0` (which needs `Z² ∼
Gamma(1/2, 1/2)` and Gamma additivity), the variance `2(k + 2λ)`, and the `0 < k ≤ 1` range are
not covered.
-/

@[expose] public section

namespace MathFin

open MeasureTheory ProbabilityTheory Real Set

namespace NoncentralChiSquared

/-! ### Gamma moments -/

/-- **Gamma power moments.** For `G ∼ Gamma(a, r)` (shape `a`, rate `r`) and `0 < a + p`,
`E[G ^ p] = Γ(a + p) / (Γ(a) · r ^ p)`. -/
theorem integral_rpow_gammaMeasure {a r p : ℝ} (ha : 0 < a) (hr : 0 < r) (hap : 0 < a + p) :
    ∫ x, x ^ p ∂gammaMeasure a r = Gamma (a + p) / (Gamma a * r ^ p) := by
  have hmeas : Measurable (gammaPDF a r) := (measurable_gammaPDFReal a r).ennreal_ofReal
  rw [gammaMeasure, integral_withDensity_eq_integral_toReal_smul hmeas
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [gammaPDF, ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha hr _), smul_eq_mul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ici 0) (fun x hx ↦ by
      simp [gammaPDFReal, show ¬ 0 ≤ x from hx]),
    integral_Ici_eq_integral_Ioi,
    setIntegral_congr_fun measurableSet_Ioi (g := fun x ↦
      r ^ a / Gamma a * (x ^ ((a + p) - 1) * exp (-(r * x)))) (fun x (hx : 0 < x) ↦ by
      simp only [gammaPDFReal, if_pos hx.le]
      rw [show a + p - 1 = (a - 1) + p by ring, rpow_add hx]
      ring),
    integral_const_mul, integral_rpow_mul_exp_neg_mul_Ioi hap hr,
    div_rpow zero_le_one hr.le, one_rpow, rpow_add hr]
  have hG : (0 : ℝ) < Gamma a := Gamma_pos_of_pos ha
  have hra : 0 < r ^ a := rpow_pos_of_pos hr a
  have hrp : 0 < r ^ p := rpow_pos_of_pos hr p
  field_simp

/-- **Gamma mean.** `E[G] = a / r` for `G ∼ Gamma(a, r)`. -/
theorem integral_id_gammaMeasure {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫ x, x ∂gammaMeasure a r = a / r := by
  have h := integral_rpow_gammaMeasure ha hr (p := 1) (by linarith)
  simp only [rpow_one] at h
  rw [h, Gamma_add_one ha.ne']
  have hG : (0 : ℝ) < Gamma a := Gamma_pos_of_pos ha
  field_simp

/-- **Gamma second moment.** `E[G²] = a (a + 1) / r²` for `G ∼ Gamma(a, r)`. -/
theorem integral_sq_gammaMeasure {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫ x, x ^ 2 ∂gammaMeasure a r = a * (a + 1) / r ^ 2 := by
  have h := integral_rpow_gammaMeasure ha hr (p := 2) (by linarith)
  simp only [rpow_two] at h
  rw [h, show a + 2 = (a + 1) + 1 by ring, Gamma_add_one (by linarith), Gamma_add_one ha.ne']
  have hG : (0 : ℝ) < Gamma a := Gamma_pos_of_pos ha
  field_simp

/-- **Gamma variance.** `Var[G] = a / r²` for `G ∼ Gamma(a, r)`; the input to a Chebyshev
concentration bound on the Gamma component. -/
theorem variance_id_gammaMeasure {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    Var[fun x ↦ x; gammaMeasure a r] = a / r ^ 2 := by
  haveI := isProbabilityMeasure_gammaMeasure ha hr
  have hsq : Integrable (fun x : ℝ ↦ x ^ 2) (gammaMeasure a r) := by
    refine Integrable.of_integral_ne_zero ?_
    rw [integral_sq_gammaMeasure ha hr]
    positivity
  have hL2 : MemLp (fun x : ℝ ↦ x) 2 (gammaMeasure a r) :=
    (memLp_two_iff_integrable_sq (by fun_prop)).2 hsq
  rw [variance_eq_sub hL2]
  simp only [Pi.pow_apply]
  rw [integral_sq_gammaMeasure ha hr, integral_id_gammaMeasure ha hr]
  field_simp
  ring

/-! ### Shifted-Gaussian second moment -/

/-- `E[Z²] = 1` for `Z ∼ N(0, 1)`. -/
theorem integral_sq_gaussianReal_zero_one : ∫ x, x ^ 2 ∂gaussianReal 0 1 = 1 := by
  rw [← variance_of_integral_eq_zero measurable_id'.aemeasurable (by simp)]
  simp

/-- `E[(Z + c)²] = 1 + c²` for `Z ∼ N(0, 1)`. -/
theorem integral_add_sq_gaussianReal (c : ℝ) :
    ∫ x, (x + c) ^ 2 ∂gaussianReal 0 1 = 1 + c ^ 2 := by
  have hsq : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).integrable_sq
  have hid : Integrable (fun x : ℝ ↦ x) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  calc ∫ x, (x + c) ^ 2 ∂gaussianReal 0 1
      = ∫ x, (x ^ 2 + ((2 * c) * x + c ^ 2)) ∂gaussianReal 0 1 := by
        congr 1; funext x; ring
    _ = 1 + c ^ 2 := by
        have hlin : Integrable (fun x : ℝ ↦ (2 * c) * x + c ^ 2) (gaussianReal 0 1) :=
          (hid.const_mul _).add (integrable_const _)
        rw [integral_add hsq hlin,
          integral_add (hid.const_mul _) (integrable_const _), integral_const_mul,
          integral_sq_gaussianReal_zero_one, integral_id_gaussianReal]
        simp

/-! ### The noncentral chi-square law -/

/-- The sample map `(z, g) ↦ (z + √λ)² + g` whose pushforward is the noncentral chi-square law. -/
noncomputable def ncChiSqSample (lam : ℝ) (p : ℝ × ℝ) : ℝ := (p.1 + √lam) ^ 2 + p.2

@[fun_prop]
theorem measurable_ncChiSqSample (lam : ℝ) : Measurable (ncChiSqSample lam) := by
  unfold ncChiSqSample; fun_prop

/-- **The noncentral chi-square law** `χ'²_k(λ)` with `k` degrees of freedom and noncentrality
`λ`, defined as the law of `(Z + √λ)² + G` for independent `Z ∼ N(0, 1)` and
`G ∼ Gamma((k − 1)/2, rate 1/2)` (i.e. a central `χ²_{k−1}`), following Johnson, Kotz and
Balakrishnan, *Continuous Univariate Distributions*, vol. 2, 2nd ed. (1995), ch. 29. This
representation is meaningful for real `k > 1` and `λ ≥ 0`; it needs no Bessel function or
Poisson series. -/
noncomputable def ncChiSqMeasure (k lam : ℝ) : Measure ℝ :=
  ((gaussianReal 0 1).prod (gammaMeasure ((k - 1) / 2) (1 / 2))).map (ncChiSqSample lam)

/-- The CDF `x ↦ P(χ'²_k(λ) ≤ x)` of the noncentral chi-square law. -/
noncomputable def ncChiSqCDF (k lam x : ℝ) : ℝ := (ncChiSqMeasure k lam (Iic x)).toReal

theorem isProbabilityMeasure_gammaMeasure_ncChiSq {k : ℝ} (hk : 1 < k) :
    IsProbabilityMeasure (gammaMeasure ((k - 1) / 2) (1 / 2)) :=
  isProbabilityMeasure_gammaMeasure (by linarith) (by norm_num)

/-- `χ'²_k(λ)` is a probability measure for `k > 1`. -/
theorem isProbabilityMeasure_ncChiSqMeasure {k : ℝ} (hk : 1 < k) (lam : ℝ) :
    IsProbabilityMeasure (ncChiSqMeasure k lam) := by
  haveI := isProbabilityMeasure_gammaMeasure_ncChiSq hk
  exact Measure.isProbabilityMeasure_map (measurable_ncChiSqSample lam).aemeasurable

/-- **Mean of the noncentral chi-square law**: `E[χ'²_k(λ)] = k + λ` for `k > 1`, `λ ≥ 0`. -/
theorem integral_id_ncChiSqMeasure {k lam : ℝ} (hk : 1 < k) (hlam : 0 ≤ lam) :
    ∫ x, x ∂ncChiSqMeasure k lam = k + lam := by
  haveI := isProbabilityMeasure_gammaMeasure_ncChiSq hk
  have hγ : Integrable (fun x : ℝ ↦ x) (gammaMeasure ((k - 1) / 2) (1 / 2)) := by
    refine Integrable.of_integral_ne_zero ?_
    rw [integral_id_gammaMeasure (by linarith) (by norm_num)]
    have : 0 < (k - 1) / 2 / (1 / 2 : ℝ) := by apply div_pos <;> linarith
    exact this.ne'
  have hZ : Integrable (fun x : ℝ ↦ (x + √lam) ^ 2) (gaussianReal 0 1) :=
    ((memLp_id_gaussianReal 2).add (memLp_const _)).integrable_sq
  rw [ncChiSqMeasure, integral_map (f := fun x : ℝ ↦ x)
    (measurable_ncChiSqSample lam).aemeasurable (by fun_prop)]
  simp only [ncChiSqSample]
  rw [integral_add (hZ.comp_fst _) (hγ.comp_snd _), integral_fun_fst (fun x ↦ (x + √lam) ^ 2),
    integral_fun_snd (fun x ↦ x), integral_add_sq_gaussianReal,
    integral_id_gammaMeasure (by linarith) (by norm_num), sq_sqrt hlam]
  simp only [probReal_univ, one_smul]
  ring

/-! ### The CDF through the explicit Gaussian leg -/

/-- **The squared shifted Gaussian leg.** For `Z ∼ N(0, 1)`,
`P((Z + c)² ≤ y) = Φ(√y − c) − Φ(−√y − c)`. For `y < 0` both sides vanish (Lean's `√y = 0`
there), so no case split is needed in the statement. -/
theorem gaussianReal_real_add_sq_le (c y : ℝ) :
    (gaussianReal 0 1).real {z | (z + c) ^ 2 ≤ y} = Phi (√y - c) - Phi (-√y - c) := by
  rcases lt_or_ge y 0 with hy | hy
  · have hempty : {z : ℝ | (z + c) ^ 2 ≤ y} = ∅ := by
      ext z
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
      exact hy.trans_le (sq_nonneg _)
    rw [hempty, measureReal_empty, sqrt_eq_zero'.2 hy.le]
    simp
  · have hset : {z : ℝ | (z + c) ^ 2 ≤ y} = Icc (-√y - c) (√y - c) := by
      ext z
      simp only [mem_ofPred_eq, mem_Icc, Real.sq_le hy]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    have := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
    have hle : -√y - c ≤ √y - c := by linarith [sqrt_nonneg y]
    rw [hset, measureReal_congr Ioc_ae_eq_Icc.symm, ← Iic_sdiff_Iic,
      measureReal_sdiff (Iic_subset_Iic.2 hle) measurableSet_Iic, ← cdf_eq_real, ← cdf_eq_real,
      cdf_gaussianReal_zero_one]

/-- **The noncentral chi-square CDF as a Gamma mixture of Gaussian legs** (Fubini on the
product law): for `k > 1`,
`P(χ'²_k(λ) ≤ x) = E[Φ(√(x − G) − √λ) − Φ(−√(x − G) − √λ)]` with `G ∼ Gamma((k − 1)/2, 1/2)`.
The integrand vanishes for `G > x`, so this is the integral over `G ≤ x`. -/
theorem ncChiSqCDF_eq_integral {k : ℝ} (hk : 1 < k) (lam x : ℝ) :
    ncChiSqCDF k lam x = ∫ g, (Phi (√(x - g) - √lam) - Phi (-√(x - g) - √lam))
      ∂gammaMeasure ((k - 1) / 2) (1 / 2) := by
  haveI := isProbabilityMeasure_gammaMeasure_ncChiSq hk
  have hmeas : MeasurableSet (ncChiSqSample lam ⁻¹' Iic x) :=
    measurable_ncChiSqSample lam measurableSet_Iic
  have hslice : ∀ g : ℝ, gaussianReal 0 1 ((fun z ↦ (z, g)) ⁻¹' (ncChiSqSample lam ⁻¹' Iic x))
      = ENNReal.ofReal (Phi (√(x - g) - √lam) - Phi (-√(x - g) - √lam)) := by
    intro g
    have hpre : (fun z : ℝ ↦ (z, g)) ⁻¹' (ncChiSqSample lam ⁻¹' Iic x)
        = {z | (z + √lam) ^ 2 ≤ x - g} := by
      ext z
      simp [ncChiSqSample, le_sub_iff_add_le]
    rw [hpre, ← gaussianReal_real_add_sq_le, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [ncChiSqCDF, ncChiSqMeasure, Measure.map_apply (measurable_ncChiSqSample lam)
    measurableSet_Iic, Measure.prod_apply_symm hmeas]
  simp_rw [hslice]
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun g ↦ by
      rw [Pi.zero_apply, ← gaussianReal_real_add_sq_le]; exact measureReal_nonneg)
    (by fun_prop)]

end NoncentralChiSquared

end MathFin
