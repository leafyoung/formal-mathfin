/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Models.StochVol.Heston.State
public import MathFinLib.Probability.Brownian.Girsanov.ItoIntegralGirsanov
public import MathFinLib.Probability.Brownian.Girsanov.NovikovGirsanov
public import MathFinLib.Probability.Brownian.SDE.SquareRootMoments
public import MathFinLib.Probability.Martingales.EquivMeasure

/-!
# The Heston variance under a market price of variance risk

Let `(X, V)` be a Heston state (`IsHestonState`) under `μ`. Its variance solves
`dV = κ (θ - V) dt + ξ √V dB⁰` from `v₀`, where `B⁰` is the first of the two Brownian motions.
Let the market price of variance risk be `λ √V`, for a constant `λ`, and let `Q` have the density
`exp(-λ ∫₀ᵀ √V dB⁰ - ½ λ² ∫₀ᵀ V ds)`. Under `Q` the process `B⁰_t + λ ∫₀^{t∧T} √V ds` is a
Brownian motion of the same filtration, and `V` solves the same equation driven by it, with the
parameters

  `κ^Q = κ + λ ξ`,  `θ^Q = κ θ / κ^Q`  (`κ^Q ≠ 0`)

and the same `ξ`. Call the mean of `(1/T) ∫₀ᵀ V ds` under `Q` the fair variance over `[0, T]`. It
is `θ^Q + (v₀ - θ^Q) (1 - e^{-κ^Q T}) / (κ^Q T)`. For `λ ξ < 0` and `v₀ > 0` it is larger
than the mean of the same average under `μ`: this is the variance premium.

That `Q` is a probability measure is proved here for `|λ ξ| ≤ κ`, on every horizon. There Novikov's
condition `E exp(½ λ² ∫₀ᵀ V ds) < ∞` follows from the exponential moment of the integral of a
square-root diffusion, for `ξ ≠ 0`. Outside this range Novikov's condition is a hypothesis.

The log-price under `Q` is not treated. Under `μ` it drifts at `r - q - V/2`, and `Q` moves `B⁰`
alone, which adds `-ρ λ V` to that drift. So `Q` is not claimed to be a pricing measure for the
asset `e^X`.

Throughout, `κ θ ≥ 0`, `v₀ ≥ 0` and the paths of the Brownian motions are continuous. The equation
of `V` under `Q` and the two results on its mean are for `T > 0`.

## Main definitions

* `varianceRiskKernel`: the market price of variance risk `λ √V`.
* `varianceGirsanovMeasure`: the measure `Q`.

## Main results

* `pathwiseSquareIntegrable_varianceRiskKernel`: the market price of variance risk has an Itô
  integral.
* `novikov_varianceRiskKernel`: Novikov's condition for `|λ ξ| ≤ κ` and `ξ ≠ 0`.
* `isEquivProbMeasure_varianceGirsanovMeasure`: under Novikov's condition, `Q` is a probability
  measure equivalent to `μ`.
* `isFilteredPreBrownian_varianceGirsanovMeasure`: under Novikov's condition, `B⁰ + λ ∫ √V ds` is a
  Brownian motion of the filtration under `Q`.
* `isSquareRootDiffusion_riskAdjusted`: the equation of `V` under `Q`.
* `integral_driftPath_div_riskAdjusted`: the fair variance, for `κ^Q ≠ 0`.
* `integral_driftPath_lt_riskAdjusted`: the variance premium is positive for `λ ξ < 0` and
  `v₀ > 0`.

## References

* [S. Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], ch. 21, §21.7,
  Calculation 21.10 and (21.6)
* [S. Heston, *A closed-form solution for options with stochastic volatility*][Heston1993]
* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  §3.5

## Tags

market price of variance risk, variance risk premium, Heston model, Girsanov theorem,
Novikov condition, square-root diffusion, fair variance, MSC 91G20, MSC 60H10, JEL G13
-/

@[expose] public section

noncomputable section

namespace MathFinLib.Heston

open MeasureTheory ProbabilityTheory Set
open MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto
open MathFinLib.AdaptedDrift
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.ItoIsometryAdapted MathFinLib.ItoIntegralBrownian
open scoped NNReal ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 2 → ℝ≥0 → Ω → ℝ} (hB : IsBrownianFamily B ℱ μ) {T : ℝ≥0}
  {p : Parameters} {lam x₀ v₀ : ℝ} {X V : ℝ≥0 → Ω → ℝ}

/-- The variance of a Heston state is driven by the first Brownian motion alone. -/
private theorem isSquareRootDiffusion_singleton (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (h : IsHestonState hB T p x₀ v₀ X V) :
    IsSquareRootDiffusion (.singleton (hB.filtered 0)) p.kappa p.theta (fun _ : Unit ↦ p.xi) T
      (fun _ ↦ v₀) V := by
  have hV := h.isSquareRootDiffusion
  refine ⟨IsSDESolution.adapted hV, IsSDESolution.continuous hV, IsSDESolution.drift hV,
    fun _ _ ↦ IsSDESolution.diffusion hV () 0, ?_⟩
  have h0 : PathwiseSquareIntegrable ℱ T fun _ _ ↦ (0 : ℝ) :=
    .ofContinuous (fun _ ↦ stronglyMeasurable_const) fun _ ↦ continuous_const
  filter_upwards [IsSDESolution.equation hV, localItoMod_eq_zero (hB.filtered 1) (hBc 1) h0,
    localItoMod_congr (hB.filtered 1) (hBc 1) h0 (IsSDESolution.diffusion hV () 1)
      (ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ zero_mul _)] with ω h1 h2 h3 t ht i
  have h4 := h1 t ht ()
  rw [Fin.sum_univ_two, h3 t ht, h2 t ht, add_zero] at h4
  simp only [Finset.univ_unique, Finset.sum_singleton]
  exact h4

/-! ### The market price of variance risk and its measure -/

/-- **The market price of variance risk** `λ √V`, for a constant `λ`: the kernel of the change of
measure. -/
def varianceRiskKernel (lam : ℝ) (V : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) : ℝ := lam * √(V s ω)

private theorem continuous_varianceRiskKernel (h : IsHestonState hB T p x₀ v₀ X V) (ω : Ω) :
    Continuous fun s ↦ varianceRiskKernel lam V s ω :=
  continuous_const.mul (IsScalarSDESolution.continuous h.isSquareRootDiffusion ω).sqrt

private theorem stronglyAdapted_varianceRiskKernel (h : IsHestonState hB T p x₀ v₀ X V) :
    StronglyAdapted ℱ (varianceRiskKernel lam V) := fun t ↦
  (continuous_const.mul Real.continuous_sqrt).comp_stronglyMeasurable
    (h.measurable_variance t).stronglyMeasurable

/-- The market price of variance risk of a Heston state is square-integrable in time along each
path, so it has an Itô integral. -/
theorem pathwiseSquareIntegrable_varianceRiskKernel (h : IsHestonState hB T p x₀ v₀ X V) :
    PathwiseSquareIntegrable ℱ T (varianceRiskKernel lam V) :=
  .ofContinuous (stronglyAdapted_varianceRiskKernel hB h) (continuous_varianceRiskKernel hB h)

/-- **The measure of the market price of variance risk** `λ √V` on the horizon `T`: its density is
`exp(-λ ∫₀ᵀ √V dB⁰ - ½ λ² ∫₀ᵀ V ds)` for a nonnegative `V`, where `B⁰` drives the variance. -/
def varianceGirsanovMeasure (hL : PathwiseSquareIntegrable ℱ T (varianceRiskKernel lam V)) :
    Measure Ω :=
  μ.withDensity fun ω ↦ ENNReal.ofReal
    (contDoleansExp (localItoMod (hB.filtered 0) hL T) (varianceRiskKernel lam V) T ω)

/-- **Novikov's condition for the market price of variance risk**: `E exp(½ λ² ∫₀ᵀ V ds) < ∞` on
every horizon, if `|λ ξ| ≤ κ`, `ξ ≠ 0`, `κ θ ≥ 0` and `v₀ ≥ 0`. -/
theorem novikov_varianceRiskKernel (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hκθ : 0 ≤ p.kappa * p.theta) (hv₀ : 0 ≤ v₀) (hξ : p.xi ≠ 0)
    (h : IsHestonState hB T p x₀ v₀ X V) (hlam : |lam * p.xi| ≤ p.kappa) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (2⁻¹ *
      ∫ s in Ioc 0 T, varianceRiskKernel lam V s ω ^ 2 ∂timeMeasure)) ∂μ ≠ ∞ := by
  refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((lintegral_mono_ae ?_).trans
    ((isSquareRootDiffusion_singleton hB hBc h).lintegral_exp_driftPath_le (hB.filtered 0) (hBc 0)
      ((abs_nonneg _).trans hlam) hκθ hξ hv₀))
  filter_upwards [h.ae_forall_nonneg hBc hκθ hv₀] with ω h0
  have h1 : ∫ s in Ioc 0 T, varianceRiskKernel lam V s ω ^ 2 ∂timeMeasure
      = lam ^ 2 * driftPath V T ω := by
    rw [driftPath, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
      simp only [varianceRiskKernel, mul_pow, Real.sq_sqrt (h0 s hs.2)]
  have h2 : 0 ≤ driftPath V T ω := setIntegral_nonneg measurableSet_Ioc fun s hs ↦ h0 s hs.2
  have h3 : lam ^ 2 ≤ (p.kappa / p.xi) ^ 2 := by
    rw [div_pow, le_div_iff₀ (by positivity), ← mul_pow, ← sq_abs (lam * p.xi)]
    exact pow_le_pow_left₀ (abs_nonneg _) hlam 2
  rw [h1, mul_assoc]
  gcongr

section Novikov

variable (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
  (hL : PathwiseSquareIntegrable ℱ T (varianceRiskKernel lam V))
  (hN : ∫⁻ ω, ENNReal.ofReal (Real.exp (2⁻¹ *
    ∫ s in Ioc 0 T, varianceRiskKernel lam V s ω ^ 2 ∂timeMeasure)) ∂μ ≠ ∞)
include hBc hN

/-- Under Novikov's condition the local Itô integral in the density is the `L²` one. -/
private theorem varianceGirsanovMeasure_eq :
    ∃ φ : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ),
      φ =ᵐ[trimMeasureT (μ := μ) T ℱ] Function.uncurry (varianceRiskKernel lam V) ∧
      varianceGirsanovMeasure hB hL = μ.withDensity fun ω ↦ ENNReal.ofReal (contDoleansExp
        (itoIntegralCLM (hB.filtered 0) T φ) (varianceRiskKernel lam V) T ω) := by
  have hm := memLp_trim_of_novikov T hL.predictable (ae_of_all _ hL.integrable_sq) hN
  refine ⟨hm.toLp _, hm.coeFn_toLp, withDensity_congr_ae ?_⟩
  filter_upwards [localItoMod_ae_eq_itoProcessCLM (hB.filtered 0) (hBc 0) hL hm le_rfl] with ω h
  rw [itoProcessCLM_terminal_eq] at h
  simp only [contDoleansExp, h]

/-- **Under Novikov's condition, the measure of the market price of variance risk is a probability
measure equivalent to `μ`.** -/
theorem isEquivProbMeasure_varianceGirsanovMeasure :
    IsEquivProbMeasure μ (varianceGirsanovMeasure hB hL) := by
  obtain ⟨φ, hφ, he⟩ := varianceGirsanovMeasure_eq hB hBc hL hN
  rw [he]
  exact isEquivProbMeasure_withDensity_of_isProbabilityMeasure μ
    (measurable_contDoleansExp (hB.filtered 0) T hL.predictable φ).aemeasurable
    (ae_of_all _ fun _ ↦ contDoleansExp_pos _ _ _ _)
    (isProbabilityMeasure_withDensity_of_novikov (hB.filtered 0) T hL.predictable φ hφ hN)

/-- **Girsanov's theorem for the market price of variance risk**: under Novikov's condition,
`B⁰_t + λ ∫₀^{t∧T} √V ds` is a Brownian motion of the filtration under the new measure. -/
theorem isFilteredPreBrownian_varianceGirsanovMeasure :
    IsFilteredPreBrownian (BthetaPred (B 0) (varianceRiskKernel lam V) T) ℱ
      (varianceGirsanovMeasure hB hL) := by
  obtain ⟨φ, hφ, he⟩ := varianceGirsanovMeasure_eq hB hBc hL hN
  rw [he]
  exact isFilteredPreBrownian_of_novikov (hB.filtered 0) T hL.predictable φ hφ hN

end Novikov

/-! ### The variance under the new measure -/

section RiskAdjusted

variable {Q : Measure Ω} [IsProbabilityMeasure Q] (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
  (hT : 0 < T) (hκQ : p.kappa + lam * p.xi ≠ 0) (hκθ : 0 ≤ p.kappa * p.theta)
  (h : IsHestonState hB T p x₀ v₀ X V)
  (hBQ : IsFilteredPreBrownian (BthetaPred (B 0) (varianceRiskKernel lam V) T) ℱ Q) (hQ : Q ≪ μ)
include hBc hT hκQ hκθ h hBQ hQ

/-- **The Heston variance under the new measure.** Let `(X, V)` be a Heston state under `μ` from
a variance `v₀ ≥ 0`, with `κ θ ≥ 0`. Let `Q ≪ μ` be a probability measure under which
`B⁰_t + λ ∫₀^{t∧T} √V ds` is a Brownian motion of the filtration, such as `varianceGirsanovMeasure`.
Then under `Q` the variance `V` solves the square-root equation driven by that Brownian motion, with
the speed `κ + λ ξ`, the level `κ θ / (κ + λ ξ)` and the same volatility `ξ`, for `κ + λ ξ ≠ 0` and
`T > 0`. -/
theorem isSquareRootDiffusion_riskAdjusted (hv₀ : 0 ≤ v₀) :
    IsSquareRootDiffusion (.singleton hBQ) (p.kappa + lam * p.xi)
      (p.kappa * p.theta / (p.kappa + lam * p.xi)) (fun _ : Unit ↦ p.xi) T (fun _ ↦ v₀) V := by
  have hV := isSquareRootDiffusion_singleton hB hBc h
  have hc := IsScalarSDESolution.continuous hV
  have hk (l : ℝ) := continuous_varianceRiskKernel (lam := l) hB h
  have hdr (ω : Ω) : Continuous fun s ↦
      (p.kappa + lam * p.xi) * (p.kappa * p.theta / (p.kappa + lam * p.xi) - V s ω) :=
    continuous_const.mul (continuous_const.sub (hc ω))
  refine ⟨IsSDESolution.adapted hV, IsSDESolution.continuous hV, fun _ ω ↦
    ItoIntegralL2.integrableOn_Ioc_of_continuousOn (hdr ω).continuousOn,
    IsSDESolution.diffusion hV, ?_⟩
  filter_upwards [hQ.ae_le (IsSDESolution.equation hV),
    hQ.ae_le (h.ae_forall_nonneg hBc hκθ hv₀),
    localItoMod_BthetaPred (hB.filtered 0) (hBc 0) hT (hk lam)
      (stronglyAdapted_varianceRiskKernel (lam := p.xi) hB h) (hk p.xi)
      (IsSDESolution.diffusion hV () ()) hBQ hQ] with ω h1 h2 h3 t ht i
  have h4 : ∫ s in Ioc 0 t, p.kappa * (p.theta - V s ω) ∂timeMeasure
      = ∫ s in Ioc 0 t, (p.kappa + lam * p.xi)
          * (p.kappa * p.theta / (p.kappa + lam * p.xi) - V s ω) ∂timeMeasure
        + ∫ s in Ioc 0 t, varianceRiskKernel p.xi V s ω * varianceRiskKernel lam V s ω
          ∂timeMeasure := by
    have hi : IntegrableOn (fun s ↦ varianceRiskKernel p.xi V s ω * varianceRiskKernel lam V s ω)
        (Ioc 0 t) timeMeasure := ItoIntegralL2.integrableOn_Ioc_of_continuousOn
      ((hk p.xi ω).mul (hk lam ω)).continuousOn
    rw [← integral_add (ItoIntegralL2.integrableOn_Ioc_of_continuousOn (hdr ω).continuousOn) hi]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have h5 := Real.mul_self_sqrt (h2 s (hs.2.trans ht))
    simp only [varianceRiskKernel]
    linear_combination -(lam * p.xi) * h5 - mul_div_cancel₀ (p.kappa * p.theta) hκQ
  have h6 := h1 t ht ()
  simp only [Finset.univ_unique, Finset.sum_singleton] at h6 ⊢
  have h7 (a b c l l' : ℝ) (h : l' = l + c) : a + (b + c) + l = a + b + l' := by rw [h]; ring
  exact h6.trans (by rw [h4]; exact h7 _ _ _ _ _ (h3 t ht))

/-- **The fair variance.** In the setting of `isSquareRootDiffusion_riskAdjusted`, the mean of
`(1/T) ∫₀ᵀ V ds` under `Q` is `θ^Q + (v₀ - θ^Q) (1 - e^{-κ^Q T}) / (κ^Q T)`, with `κ^Q = κ + λ ξ`
and `θ^Q = κ θ / κ^Q`. -/
theorem integral_driftPath_div_riskAdjusted (hv₀ : 0 ≤ v₀) :
    (∫ ω, driftPath V T ω ∂Q) / T = p.kappa * p.theta / (p.kappa + lam * p.xi)
      + (v₀ - p.kappa * p.theta / (p.kappa + lam * p.xi))
        * (1 - Real.exp (-((p.kappa + lam * p.xi) * T))) / ((p.kappa + lam * p.xi) * T) := by
  have hT' : (T : ℝ) ≠ 0 := (NNReal.coe_pos.2 hT).ne'
  rw [(isSquareRootDiffusion_riskAdjusted hB hBc hT hκQ hκθ h hBQ hQ hv₀).integral_driftPath
    (fun _ ω ↦ continuous_BthetaPred (hBc 0 ω) (ItoIntegralL2.integrableOn_Ioc_of_continuousOn
      (continuous_varianceRiskKernel hB h ω).continuousOn)) hκQ le_rfl]
  field_simp

/-- **The variance premium.** In the setting of `isSquareRootDiffusion_riskAdjusted`, with `v₀ > 0`
and `λ ξ < 0`, the mean of `∫₀ᵀ V ds` is larger under `Q` than under `μ`, for `T > 0`: the fair
variance exceeds the mean under `μ`. -/
theorem integral_driftPath_lt_riskAdjusted (hv₀ : 0 < v₀) (hlam : lam * p.xi < 0) :
    ∫ ω, driftPath V T ω ∂μ < ∫ ω, driftPath V T ω ∂Q :=
  h.isSquareRootDiffusion.integral_driftPath_lt hBc
    (fun _ ω ↦ continuous_BthetaPred (hBc 0 ω) (ItoIntegralL2.integrableOn_Ioc_of_continuousOn
      (continuous_varianceRiskKernel hB h ω).continuousOn))
    (isSquareRootDiffusion_riskAdjusted hB hBc hT hκQ hκθ h hBQ hQ hv₀.le) hT hv₀ hκθ
    (mul_div_cancel₀ _ hκQ) (by linarith)

end RiskAdjusted

end MathFinLib.Heston
