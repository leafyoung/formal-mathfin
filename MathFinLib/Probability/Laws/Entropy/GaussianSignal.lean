/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye, Raphael Coelho
-/
module

public import MathFinLib.Init
public import MathFinLib.Probability.Gaussian.GaussianMoments
public import Mathlib.InformationTheory.KullbackLeibler.Basic

/-!
# The mutual information of a Gaussian signal

A signal `L = f(X) + M` is a function of `X` observed with independent Gaussian noise `M`. If the
signal itself is centred Gaussian, its mutual information with `X`, the relative entropy of the
joint law of `(X, L)` with respect to the product of the two laws, is half the logarithm of the
ratio of the variances of the signal and of the noise. The variable `X` takes values in any
measurable space, for instance a space of paths.

## Main results

* `klDiv_map_prodMk_add_gaussian`: the mutual information is `½ log(c/a)`.

## References

* [T. M. Cover and J. A. Thomas, *Elements of Information Theory*][CoverThomas2006], ch. 9
* [S. Ankirchner, S. Dereich and P. Imkeller, *The Shannon information of filtrations and the
  additional logarithmic utility of insiders*][AnkirchnerDereichImkeller2006], Lemma 6.2

## Tags

mutual information, relative entropy, Gaussian channel, signal and noise, MSC 94A17, MSC 60E05
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory InformationTheory
open scoped NNReal ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **The mutual information of a Gaussian signal.** If `L = f(X) + M` with `M ~ N(0, a)`, `a ≠ 0`,
independent of `X`, and `L ~ N(0, c)`, then the relative entropy of the joint law of `(X, L)` with
respect to the product of its marginals is `½ log(c/a)`. -/
theorem klDiv_map_prodMk_add_gaussian [IsProbabilityMeasure P] {E : Type*}
    [MeasurableSpace E] {X : Ω → E} (hX : Measurable X) {f : E → ℝ} (hf : Measurable f)
    {M L : Ω → ℝ} (hM : Measurable M) (hL : ∀ ω, L ω = f (X ω) + M ω) (hXM : IndepFun X M P)
    {a c : ℝ≥0} (ha : a ≠ 0) (hMl : HasLaw M (gaussianReal 0 a) P)
    (hLl : HasLaw L (gaussianReal 0 c) P) :
    klDiv (P.map fun ω ↦ (X ω, L ω)) ((P.map X).prod (P.map L))
      = ENNReal.ofReal (1 / 2 * Real.log (c / a)) := by
  have hLm : Measurable L := by
    rw [show L = fun ω ↦ f (X ω) + M ω from funext hL]
    exact (hf.comp hX).add hM
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 inferInstance
  have hc : c ≠ 0 := by
    have hM2 := hMl.hasGaussianLaw.memLp_two
    have hfX : MemLp (f ∘ X) 2 P :=
      (hLl.hasGaussianLaw.memLp_two.sub hM2).ae_eq (ae_of_all _ fun ω ↦ by simp [hL])
    have h : Var[f ∘ X + M; P] = Var[f ∘ X; P] + Var[M; P] :=
      (hXM.comp hf measurable_id).variance_add hfX hM2
    rw [show f ∘ X + M = L from funext fun ω ↦ (hL ω).symm, hLl.variance_eq, hMl.variance_eq,
      variance_id_gaussianReal, variance_id_gaussianReal] at h
    have hac : (a : ℝ) ≤ c := by linarith [variance_nonneg (f ∘ X) P]
    exact ((pos_iff_ne_zero.2 ha).trans_le (NNReal.coe_le_coe.1 hac)).ne'
  set μ := P.map X with hμ
  have ha' : (0 : ℝ) < a := by positivity
  have hc' : (0 : ℝ) < c := by positivity
  let r : E × ℝ → ℝ := fun p ↦ gaussianPDFReal 0 a (p.2 - f p.1) / gaussianPDFReal 0 c p.2
  have hrm : Measurable r :=
    ((measurable_gaussianPDFReal 0 a).comp (measurable_snd.sub (hf.comp measurable_fst))).div
      ((measurable_gaussianPDFReal 0 c).comp measurable_snd)
  have hr0 (p : E × ℝ) : 0 < r p :=
    div_pos (gaussianPDFReal_pos 0 a _ ha) (gaussianPDFReal_pos 0 c _ hc)
  have hJ : P.map (fun ω ↦ (X ω, L ω))
      = (μ.prod (gaussianReal 0 c)).withDensity fun p ↦ ENNReal.ofReal (r p) := by
    refine Measure.ext_of_lintegral _ fun g hg ↦ ?_
    have h1 : ∫⁻ p, g p ∂(P.map fun ω ↦ (X ω, L ω))
        = ∫⁻ p, g (p.1, f p.1 + p.2) ∂(μ.prod (gaussianReal 0 a)) := by
      rw [lintegral_map hg (hX.prodMk hLm), ← hMl.map_eq,
        ← (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hM.aemeasurable).1 hXM,
        lintegral_map (by fun_prop) (hX.prodMk hM)]
      simp only [hL]
    rw [h1, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hg,
      lintegral_prod _ (by fun_prop), lintegral_prod _ (by fun_prop)]
    refine lintegral_congr fun x ↦ ?_
    rw [gaussianReal_of_var_ne_zero _ ha, gaussianReal_of_var_ne_zero _ hc,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 a) (by fun_prop),
      lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 c) (by fun_prop),
      ← lintegral_sub_right_eq_self _ (f x)]
    refine lintegral_congr fun l ↦ ?_
    simp only [Pi.mul_apply, add_sub_cancel, ← mul_assoc]
    congr 1
    rw [gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
    congr 1
    exact (mul_div_cancel₀ _ (gaussianPDFReal_pos 0 c l hc).ne').symm
  let F : E × ℝ → ℝ := fun p ↦
    1 / 2 * Real.log (c / a) - (p.2 - f p.1) ^ 2 / (2 * a) + p.2 ^ 2 / (2 * c)
  have hlog {a : ℝ≥0} (ha : a ≠ 0) (x : ℝ) : Real.log (gaussianPDFReal 0 a x)
      = -(Real.log (2 * Real.pi) + Real.log a) / 2 - x ^ 2 / (2 * a) := by
    have ha' : (0 : ℝ) < a := by positivity
    rw [gaussianPDFReal_def]
    simp only [sub_zero]
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, Real.log_inv,
      Real.log_sqrt (by positivity), Real.log_mul (by positivity) ha'.ne']
    ring
  have hFr (p : E × ℝ) : Real.log (r p) = F p := by
    simp only [r, F]
    rw [Real.log_div (gaussianPDFReal_pos 0 a _ ha).ne' (gaussianPDFReal_pos 0 c _ hc).ne',
      hlog ha, hlog hc, Real.log_div hc'.ne' ha'.ne']
    ring
  have hac : P.map (fun ω ↦ (X ω, L ω)) ≪ μ.prod (gaussianReal 0 c) := by
    rw [hJ]; exact withDensity_absolutelyContinuous _ _
  have hllr : llr (P.map fun ω ↦ (X ω, L ω)) (μ.prod (gaussianReal 0 c))
      =ᵐ[P.map fun ω ↦ (X ω, L ω)] F := by
    refine hac.ae_le ?_
    have h := Measure.rnDeriv_withDensity (μ.prod (gaussianReal 0 c)) hrm.ennreal_ofReal
    rw [← hJ] at h
    filter_upwards [h] with p hp
    rw [llr_def]
    simp only [hp, ENNReal.toReal_ofReal (hr0 p).le, hFr]
  have hFm : Measurable F := by fun_prop
  have hM2 : Integrable (fun ω ↦ M ω ^ 2) P := hMl.hasGaussianLaw.memLp_two.integrable_sq
  have hL2 : Integrable (fun ω ↦ L ω ^ 2) P := hLl.hasGaussianLaw.memLp_two.integrable_sq
  have hFω (ω : Ω) : F (X ω, L ω)
      = 1 / 2 * Real.log (c / a) - M ω ^ 2 / (2 * a) + L ω ^ 2 / (2 * c) := by
    simp only [F]
    rw [show L ω - f (X ω) = M ω by rw [hL]; ring]
  have hi1 : Integrable (fun ω ↦ 1 / 2 * Real.log (c / a) - M ω ^ 2 / (2 * a)) P :=
    (integrable_const (1 / 2 * Real.log (c / a))).sub (hM2.div_const (2 * (a : ℝ)))
  have hi2 := hL2.div_const (2 * (c : ℝ))
  have hFi : Integrable F (P.map fun ω ↦ (X ω, L ω)) := by
    rw [integrable_map_measure hFm.aestronglyMeasurable (hX.prodMk hLm).aemeasurable]
    exact (hi1.add hi2).congr (ae_of_all _ fun ω ↦ (hFω ω).symm)
  have : IsProbabilityMeasure (P.map fun ω ↦ (X ω, L ω)) :=
    (Measure.isProbabilityMeasure_map_iff (hX.prodMk hLm).aemeasurable).2 inferInstance
  rw [hLl.map_eq, klDiv_of_ac_of_integrable hac (hFi.congr hllr.symm), integral_congr_ae hllr,
    integral_map (hX.prodMk hLm).aemeasurable hFm.aestronglyMeasurable]
  simp_rw [hFω]
  rw [integral_add hi1 hi2, integral_sub (integrable_const _) (hM2.div_const _), integral_div,
    integral_div, integral_sq_of_hasLaw_gaussianReal hMl, integral_sq_of_hasLaw_gaussianReal hLl,
    integral_const]
  congr 1
  simp only [probReal_univ, smul_eq_mul, one_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_add]
  field_simp
  ring

end MathFinLib
