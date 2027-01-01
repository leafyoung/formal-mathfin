/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Models.Credit.CoxConstruction
public import MathFinLib.Probability.Analysis.MixingJensen

/-!
# Jensen's inequality for the mixed survival

Bagaria ch. 16, Calculation 16.10: under a random intensity the survival curve (16.7),
`Q(0, T) = E[exp(−∫₀ᵀ λₛ ds)]`, is a convex function of the integrated intensity, so
`E[e⁻ˣ] ≥ e⁻ᴱ[ˣ]`, strictly unless `x` is almost surely constant.

The mixing law is a probability measure `μ₁`. In the statements about the mixing integral the random
intensity is a hazard rate `h` jointly measurable in `(s, ω)`, and the integrated intensity is the
lintegral `Λ(ω) = ∫⁻ s in Ioc 0 T, ENNReal.ofReal (h s ω)`, so negative values of `h` count as
zero. `Λ` may be infinite, and the survival `EReal.exp (-Λ)` is then `0`. No integrability is
assumed: Tonelli writes the mean of `Λ` as `∫⁻ s in Ioc 0 T, ∫⁻ ω, ENNReal.ofReal (h s ω) ∂μ₁`, and
`MixingJensen.exp_jensen_lintegral` gives the inequality with its equality case.

For a nonnegative `h` with `0 ≤ T`, paths interval-integrable on `[0, T]` almost surely and an
integrable integrated intensity, the same statements read with the real integrals, and the bound is
`survivalFromIntensity (fun s ↦ ∫ ω, h s ω ∂μ₁) T`.

For the default time `Cox.defaultTime` of a hazard process `Λ`, on the product of the market with a
unit exponential clock, `P(τ > t) = E[e^{−Λ_t}]`, so the same inequality bounds it below by
`EReal.exp` of minus `E[Λ_t]`, with equality exactly when `Λ_t` is almost surely its mean.

Every statement is at a single date. A lower bound on the gap in the strict case is not derived.

## Main definitions

The module adds no definition.

## Main results

* `cox_mixingSurvival_ge_expNeg_meanLIntegral`, `cox_mixingSurvival_gt_or_lintegralConst`: the
  mixed survival is at least the survival at the mean integrated intensity, strictly unless the
  integrated intensity is almost surely its mean.
* `cox_mixingSurvival_ge_meanIntensitySurvival`, `cox_mixingSurvival_gt_or_intensityConst`: the two
  statements against the survival curve of the mean-intensity hazard.
* `IsHazardProcess.exp_neg_mean_le_measure_lt_defaultTime`: the bound and its equality case for the
  default time of a hazard process. An intensity gives one by `IsIntensity.isHazardProcess`.

## References

* [S. Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], ch. 16, eq. 16.7 and
  Calc. 16.10.
* [D. Lando, *Credit Risk Modeling*][Lando2004], ch. 5.

## Tags

mixed survival, stochastic intensity, Jensen's inequality, Cox process, credit spread
convexity, default probability, MSC 91G40, MSC 60G55, JEL G12
-/

@[expose] public section

namespace MathFinLib.Cox

open MeasureTheory ProbabilityTheory Real MathFinLib MathFinLib.MixingJensen
open MathFinLib.AdaptedDrift (driftPath)
open scoped NNReal ENNReal

/-- **Jensen's inequality for the mixed survival, with no integrability hypothesis** (Bagaria
ch. 16, eq. 16.7 and Calc. 16.10): under a probability mixing law `μ₁`, for a hazard rate `h`
jointly measurable in `(s, ω)`, the mean of `EReal.exp (-Λ)`, with
`Λ(ω) = ∫⁻ s in Ioc 0 T, ENNReal.ofReal (h s ω)`, is at least `EReal.exp` of minus the integral
over `(0, T]` of the mean intensity. `EReal.exp` is `0` at `-∞`. -/
theorem cox_mixingSurvival_ge_expNeg_meanLIntegral
    {Ω₁ : Type*} {m₁ : MeasurableSpace Ω₁} {μ₁ : Measure Ω₁} [IsProbabilityMeasure μ₁]
    {h : ℝ → Ω₁ → ℝ} {T : ℝ} (hmeas : Measurable fun p : Ω₁ × ℝ ↦ h p.2 p.1) :
    EReal.exp (-((∫⁻ s in Set.Ioc 0 T, ∫⁻ ω, ENNReal.ofReal (h s ω) ∂μ₁ : ℝ≥0∞) : EReal))
      ≤ ∫⁻ ω, EReal.exp
          (-((∫⁻ s in Set.Ioc 0 T, ENNReal.ofReal (h s ω) : ℝ≥0∞) : EReal)) ∂μ₁ := by
  rw [← lintegral_lintegral_swap (f := fun ω s ↦ ENNReal.ofReal (h s ω))
    hmeas.ennreal_ofReal.aemeasurable]
  exact (exp_jensen_lintegral hmeas.ennreal_ofReal.lintegral_prod_right').1

/-- **The strict dichotomy of Calculation 16.10, with no integrability hypothesis**: either the
integrated intensity `∫⁻ s in Ioc 0 T, ENNReal.ofReal (h s ω)` is almost surely the integral of
the mean intensity, or the inequality of `cox_mixingSurvival_ge_expNeg_meanLIntegral` is strict.
When that mean is infinite, the first branch says that the integrated intensity is almost surely
infinite. -/
theorem cox_mixingSurvival_gt_or_lintegralConst
    {Ω₁ : Type*} {m₁ : MeasurableSpace Ω₁} {μ₁ : Measure Ω₁} [IsProbabilityMeasure μ₁]
    {h : ℝ → Ω₁ → ℝ} {T : ℝ} (hmeas : Measurable fun p : Ω₁ × ℝ ↦ h p.2 p.1) :
    (∀ᵐ ω ∂μ₁, ∫⁻ s in Set.Ioc 0 T, ENNReal.ofReal (h s ω)
        = ∫⁻ s in Set.Ioc 0 T, ∫⁻ ω', ENNReal.ofReal (h s ω') ∂μ₁)
    ∨ EReal.exp (-((∫⁻ s in Set.Ioc 0 T, ∫⁻ ω, ENNReal.ofReal (h s ω) ∂μ₁ : ℝ≥0∞) : EReal))
      < ∫⁻ ω, EReal.exp
          (-((∫⁻ s in Set.Ioc 0 T, ENNReal.ofReal (h s ω) : ℝ≥0∞) : EReal)) ∂μ₁ := by
  rw [← lintegral_lintegral_swap (f := fun ω s ↦ ENNReal.ofReal (h s ω))
    hmeas.ennreal_ofReal.aemeasurable]
  obtain ⟨hle, hiff⟩ :=
    exp_jensen_lintegral (μ := μ₁) (hmeas.ennreal_ofReal.lintegral_prod_right'
      (ν := volume.restrict (Set.Ioc 0 T)))
  exact hle.eq_or_lt.imp_left hiff.1

/-- The two sides of the integrable forms, as the sides of the `lintegral` forms: the mean
integrated intensity is the integral of the mean intensity (`runningIntegral_mean_eq`), and the
pathwise lintegral is the pathwise integral almost surely. -/
private theorem lintegral_forms_of_integrable
    {Ω₁ : Type*} {m₁ : MeasurableSpace Ω₁} {μ₁ : Measure Ω₁} [IsProbabilityMeasure μ₁]
    {h : ℝ → Ω₁ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hmeas : Measurable fun p : Ω₁ × ℝ ↦ h p.2 p.1)
    (hnn : ∀ s ω, 0 ≤ h s ω)
    (hωint : ∀ᵐ ω ∂μ₁, IntervalIntegrable (fun s ↦ h s ω) volume 0 T)
    (hΛint : Integrable (fun ω ↦ ∫ s in (0)..T, h s ω) μ₁) :
    (∀ᵐ ω ∂μ₁, ∫⁻ s in Set.Ioc 0 T, ENNReal.ofReal (h s ω)
        = ENNReal.ofReal (∫ s in (0)..T, h s ω)) ∧
      ∫⁻ s in Set.Ioc 0 T, ∫⁻ ω, ENNReal.ofReal (h s ω) ∂μ₁
        = ENNReal.ofReal (∫ s in (0)..T, ∫ ω, h s ω ∂μ₁) ∧
      ENNReal.ofReal (survivalFromIntensity (fun s ↦ ∫ ω : Ω₁, h s ω ∂μ₁) T)
        = EReal.exp
          (-((∫⁻ s in Set.Ioc 0 T, ∫⁻ ω, ENNReal.ofReal (h s ω) ∂μ₁ : ℝ≥0∞) : EReal)) ∧
      ∫⁻ ω, ENNReal.ofReal (rexp (-(∫ s in (0)..T, h s ω))) ∂μ₁
        = ∫⁻ ω, EReal.exp
          (-((∫⁻ s in Set.Ioc 0 T, ENNReal.ofReal (h s ω) : ℝ≥0∞) : EReal)) ∂μ₁ := by
  have hΛnn : ∀ ω : Ω₁, 0 ≤ ∫ s in (0)..T, h s ω :=
    fun ω ↦ intervalIntegral.integral_nonneg_of_forall hT fun s ↦ hnn s ω
  have hpath : ∀ᵐ ω ∂μ₁, ∫⁻ s in Set.Ioc 0 T, ENNReal.ofReal (h s ω)
      = ENNReal.ofReal (∫ s in (0)..T, h s ω) := by
    filter_upwards [hωint] with ω hω
    rw [intervalIntegral.integral_of_le hT]
    exact (ofReal_integral_eq_lintegral_ofReal hω.1 (ae_of_all _ fun s ↦ hnn s ω)).symm
  have hmean : ∫⁻ s in Set.Ioc 0 T, ∫⁻ ω, ENNReal.ofReal (h s ω) ∂μ₁
      = ENNReal.ofReal (∫ s in (0)..T, ∫ ω, h s ω ∂μ₁) := by
    rw [← lintegral_lintegral_swap (f := fun ω s ↦ ENNReal.ofReal (h s ω))
        hmeas.ennreal_ofReal.aemeasurable, lintegral_congr_ae hpath,
      ← ofReal_integral_eq_lintegral_ofReal hΛint (ae_of_all _ hΛnn),
      runningIntegral_mean_eq hT hmeas hnn hωint hΛint]
  have hexp : ∀ x : ℝ, 0 ≤ x →
      EReal.exp (-(ENNReal.ofReal x : EReal)) = ENNReal.ofReal (rexp (-x)) := fun x hx ↦ by
    rw [EReal.coe_ennreal_ofReal, max_eq_left hx, ← EReal.coe_neg, EReal.exp_coe]
  refine ⟨hpath, hmean, ?_, lintegral_congr_ae (hpath.mono fun ω hω ↦ ?_)⟩
  · rw [hmean, hexp _ (intervalIntegral.integral_nonneg_of_forall hT fun s ↦
      integral_nonneg fun ω ↦ hnn s ω)]
    rfl
  · dsimp only
    rw [hω, hexp _ (hΛnn ω)]

/-- **Jensen's inequality for the mixed survival** (Bagaria ch. 16, eq. 16.7 and Calc. 16.10):
under a probability mixing law `μ₁` at a horizon `T ≥ 0`, for a random hazard rate `h` with
nonnegative sections, jointly measurable in `(s, ω)`, whose paths are interval-integrable on
`[0, T]` almost surely and whose integrated intensity is integrable in the mean, the mixed
survival integral `∫⁻ ω, e^(−∫₀ᵀ h s ω) dμ₁` is at least the survival curve of the
mean-intensity hazard, `survivalFromIntensity (fun s ↦ ∫ ω, h s ω) T`. -/
theorem cox_mixingSurvival_ge_meanIntensitySurvival
    {Ω₁ : Type*} {m₁ : MeasurableSpace Ω₁} {μ₁ : Measure Ω₁} [IsProbabilityMeasure μ₁]
    {h : ℝ → Ω₁ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hmeas : Measurable fun p : Ω₁ × ℝ ↦ h p.2 p.1)
    (hnn : ∀ s ω, 0 ≤ h s ω)
    (hωint : ∀ᵐ ω ∂μ₁, IntervalIntegrable (fun s ↦ h s ω) volume 0 T)
    (hΛint : Integrable (fun ω ↦ ∫ s in (0)..T, h s ω) μ₁) :
    ENNReal.ofReal (survivalFromIntensity (fun s ↦ ∫ ω : Ω₁, h s ω ∂μ₁) T)
      ≤ ∫⁻ ω : Ω₁, ENNReal.ofReal (rexp (-(∫ s in (0)..T, h s ω))) ∂μ₁ := by
  obtain ⟨-, -, hL, hR⟩ := lintegral_forms_of_integrable hT hmeas hnn hωint hΛint
  rw [hL, hR]
  exact cox_mixingSurvival_ge_expNeg_meanLIntegral hmeas

/-- **The strict dichotomy of Calculation 16.10**: under the hypotheses of
`cox_mixingSurvival_ge_meanIntensitySurvival`, either the integrated intensity equals its own
mean almost surely, or the mixed survival integral is strictly greater than the survival curve
of the mean-intensity hazard: an intensity whose integrated value is not almost surely constant
survives strictly better than the mean-intensity hazard. -/
theorem cox_mixingSurvival_gt_or_intensityConst
    {Ω₁ : Type*} {m₁ : MeasurableSpace Ω₁} {μ₁ : Measure Ω₁} [IsProbabilityMeasure μ₁]
    {h : ℝ → Ω₁ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hmeas : Measurable fun p : Ω₁ × ℝ ↦ h p.2 p.1)
    (hnn : ∀ s ω, 0 ≤ h s ω)
    (hωint : ∀ᵐ ω ∂μ₁, IntervalIntegrable (fun s ↦ h s ω) volume 0 T)
    (hΛint : Integrable (fun ω ↦ ∫ s in (0)..T, h s ω) μ₁) :
    (∀ᵐ ω ∂μ₁, (∫ s in (0)..T, h s ω) = ∫ s in (0)..T, ∫ ω' : Ω₁, h s ω' ∂μ₁)
    ∨ ENNReal.ofReal (survivalFromIntensity (fun s ↦ ∫ ω : Ω₁, h s ω ∂μ₁) T)
        < ∫⁻ ω : Ω₁, ENNReal.ofReal (rexp (-(∫ s in (0)..T, h s ω))) ∂μ₁ := by
  obtain ⟨hpath, hmean, hL, hR⟩ := lintegral_forms_of_integrable hT hmeas hnn hωint hΛint
  rw [hL, hR]
  refine (cox_mixingSurvival_gt_or_lintegralConst hmeas).imp_left fun hconst ↦ ?_
  filter_upwards [hconst, hpath] with ω hω hω'
  rwa [hω', hmean, ENNReal.ofReal_eq_ofReal_iff
    (intervalIntegral.integral_nonneg_of_forall hT fun s ↦ hnn s ω)
    (intervalIntegral.integral_nonneg_of_forall hT fun s ↦
      integral_nonneg fun ω' ↦ hnn s ω')] at hω

/-- **A random hazard survives at least as well as its mean.** For a hazard process `Λ` under a
probability mixing law `μ₁`, the default time on the product with a unit exponential clock survives
`t` with probability at least `EReal.exp (-E[Λ_t])`, with equality exactly when `Λ_t` is almost
surely its mean. `EReal.exp` is `0` at `-∞`. -/
theorem IsHazardProcess.exp_neg_mean_le_measure_lt_defaultTime
    {Ω₁ : Type*} {m₁ : MeasurableSpace Ω₁} {μ₁ : Measure Ω₁} [IsProbabilityMeasure μ₁]
    {𝓕₁ : Filtration ℝ≥0 m₁} {Λ : ℝ≥0 → Ω₁ → ℝ} (hΛ : IsHazardProcess μ₁ 𝓕₁ Λ) (t : ℝ≥0) :
    EReal.exp (-((∫⁻ ω, ENNReal.ofReal (Λ t ω) ∂μ₁ : ℝ≥0∞) : EReal))
        ≤ (μ₁.prod (expMeasure 1))
          {p | (t : WithTop ℝ≥0) < defaultTime (fun s p ↦ Λ s p.1) Prod.snd p} ∧
      (EReal.exp (-((∫⁻ ω, ENNReal.ofReal (Λ t ω) ∂μ₁ : ℝ≥0∞) : EReal))
          = (μ₁.prod (expMeasure 1))
            {p | (t : WithTop ℝ≥0) < defaultTime (fun s p ↦ Λ s p.1) Prod.snd p} ↔
        ∀ᵐ ω ∂μ₁, ENNReal.ofReal (Λ t ω) = ∫⁻ ω', ENNReal.ofReal (Λ t ω') ∂μ₁) := by
  have hexp : ∀ᵐ ω ∂μ₁, EReal.exp (-(ENNReal.ofReal (Λ t ω) : EReal))
      = ENNReal.ofReal (rexp (-Λ t ω)) := hΛ.nonneg.mono fun ω h0 ↦ by
    rw [EReal.coe_ennreal_ofReal, max_eq_left (h0 t), ← EReal.coe_neg, EReal.exp_coe]
  rw [measure_lt_defaultTime_prod hΛ t, ← lintegral_congr_ae hexp]
  exact exp_jensen_lintegral ((hΛ.adapted t).mono (𝓕₁.le t)).measurable.ennreal_ofReal

end MathFinLib.Cox
