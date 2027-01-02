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

Let the variance of the Heston model solve `dV = κ (θ - V) dt + ξ √V dB` from `v₀` under the
historical measure `μ`, and let the market price of variance risk be `λ √V`, for a constant `λ`. Let
`Q` have the density `exp(-λ ∫₀ᵀ √V dB - ½ λ² ∫₀ᵀ V ds)`. Under `Q` the process
`B_t + λ ∫₀^{t∧T} √V ds` is a Brownian motion of the same filtration, and `V` solves the same
equation driven by it, with the parameters

  `κ^Q = κ + λ ξ`,  `θ^Q = κ θ / κ^Q`  (`κ^Q ≠ 0`)

and the same `ξ`. The fair variance over `[0, T]` is the mean of `(1/T) ∫₀ᵀ V ds` under `Q`, which
is `θ^Q + (v₀ - θ^Q) (1 - e^{-κ^Q T}) / (κ^Q T)`. For `λ ξ < 0` it is larger than the mean of the
same average under `μ`: this is the variance premium.

That `Q` is a probability measure is proved here for `|λ ξ| ≤ κ`, on every horizon. There Novikov's
condition `E exp(½ λ² ∫₀ᵀ V ds) < ∞` follows from the exponential moment of the integral of a
square-root diffusion, for `ξ ≠ 0`. Outside this range Novikov's condition is a hypothesis.

Throughout, `κ θ ≥ 0`, `v₀ ≥ 0` and the paths of `B` are continuous.

## Main definitions

* `variancePriceOfRisk`: the market price of variance risk `λ √V`.
* `varianceGirsanovMeasure`: the measure `Q`.

## Main results

* `novikov_variancePriceOfRisk`: Novikov's condition for `|λ ξ| ≤ κ`.
* `isEquivProbMeasure_varianceGirsanovMeasure`: under Novikov's condition, `Q` is a probability
  measure equivalent to `μ`.
* `isFilteredPreBrownian_varianceGirsanovMeasure`: under Novikov's condition, `B + λ ∫ √V ds` is a
  Brownian motion of the filtration under `Q`.
* `isSquareRootDiffusion_riskAdjusted`: the equation of `V` under `Q`.
* `integral_driftPath_div_riskAdjusted`: the fair variance.
* `integral_driftPath_lt_riskAdjusted`: the variance premium is positive for `λ ξ < 0`.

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
  {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} (hB : IsFilteredPreBrownian B ℱ μ) {T : ℝ≥0}
  {κ θ ξ lam v₀ : ℝ} {V : ℝ≥0 → Ω → ℝ}

/-! ### The market price of variance risk and its measure -/

/-- **The market price of variance risk** `λ √V`, for a constant `λ`. -/
def variancePriceOfRisk (lam : ℝ) (V : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) : ℝ := lam * √(V s ω)

/-- The market price of variance risk has continuous paths. -/
theorem continuous_variancePriceOfRisk
    (hV : IsSquareRootDiffusion (.singleton hB) κ θ (fun _ : Unit ↦ ξ) T (fun _ ↦ v₀) V) (ω : Ω) :
    Continuous fun s ↦ variancePriceOfRisk lam V s ω :=
  continuous_const.mul (IsScalarSDESolution.continuous hV ω).sqrt

/-- The market price of variance risk is known at each time. -/
theorem stronglyAdapted_variancePriceOfRisk
    (hV : IsSquareRootDiffusion (.singleton hB) κ θ (fun _ : Unit ↦ ξ) T (fun _ ↦ v₀) V) :
    StronglyAdapted ℱ (variancePriceOfRisk lam V) := fun t ↦
  (continuous_const.mul Real.continuous_sqrt).comp_stronglyMeasurable
    (IsScalarSDESolution.adapted hV t)

/-- The market price of variance risk is square-integrable in time along each path, so it has an Itô
integral. -/
theorem pathwiseSquareIntegrable_variancePriceOfRisk
    (hV : IsSquareRootDiffusion (.singleton hB) κ θ (fun _ : Unit ↦ ξ) T (fun _ ↦ v₀) V) :
    PathwiseSquareIntegrable ℱ T (variancePriceOfRisk lam V) :=
  .ofContinuous (stronglyAdapted_variancePriceOfRisk hB hV) (continuous_variancePriceOfRisk hB hV)

/-- **The measure of the market price of variance risk** `λ √V` on the horizon `T`: its density is
`exp(-λ ∫₀ᵀ √V dB - ½ λ² ∫₀ᵀ V ds)`, for a nonnegative `V`. -/
def varianceGirsanovMeasure
    (hL : PathwiseSquareIntegrable ℱ T (variancePriceOfRisk lam V)) : Measure Ω :=
  μ.withDensity fun ω ↦ ENNReal.ofReal
    (contDoleansExp (localItoMod hB hL T) (variancePriceOfRisk lam V) T ω)

/-- **Novikov's condition for the market price of variance risk**: `E exp(½ λ² ∫₀ᵀ V ds) < ∞` on
every horizon, if `|λ ξ| ≤ κ`, `ξ ≠ 0`, `κ θ ≥ 0` and `v₀ ≥ 0`. -/
theorem novikov_variancePriceOfRisk (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hκθ : 0 ≤ κ * θ)
    (hv₀ : 0 ≤ v₀) (hξ : ξ ≠ 0)
    (hV : IsSquareRootDiffusion (.singleton hB) κ θ (fun _ : Unit ↦ ξ) T (fun _ ↦ v₀) V)
    (hlam : |lam * ξ| ≤ κ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (2⁻¹ *
      ∫ s in Ioc 0 T, variancePriceOfRisk lam V s ω ^ 2 ∂timeMeasure)) ∂μ ≠ ∞ := by
  refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((lintegral_mono_ae ?_).trans
    (hV.lintegral_exp_driftPath_le hB hBc ((abs_nonneg _).trans hlam) hκθ hξ hv₀))
  filter_upwards [hV.ae_forall_nonneg (fun _ ↦ hBc) hκθ (ae_of_all _ fun _ ↦ hv₀)] with ω h
  have h1 : ∫ s in Ioc 0 T, variancePriceOfRisk lam V s ω ^ 2 ∂timeMeasure
      = lam ^ 2 * driftPath V T ω := by
    rw [driftPath, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
      simp only [variancePriceOfRisk, mul_pow, Real.sq_sqrt (h s hs.2)]
  have h2 : 0 ≤ driftPath V T ω := setIntegral_nonneg measurableSet_Ioc fun s hs ↦ h s hs.2
  have h3 : lam ^ 2 ≤ (κ / ξ) ^ 2 := by
    rw [div_pow, le_div_iff₀ (by positivity), ← mul_pow, ← sq_abs (lam * ξ)]
    exact pow_le_pow_left₀ (abs_nonneg _) hlam 2
  rw [h1, mul_assoc]
  gcongr

section Novikov

variable (hBc : ∀ ω, Continuous fun t ↦ B t ω)
  (hL : PathwiseSquareIntegrable ℱ T (variancePriceOfRisk lam V))
  (hN : ∫⁻ ω, ENNReal.ofReal (Real.exp (2⁻¹ *
    ∫ s in Ioc 0 T, variancePriceOfRisk lam V s ω ^ 2 ∂timeMeasure)) ∂μ ≠ ∞)
include hBc hN

/-- Under Novikov's condition the local Itô integral in the density is the `L²` one. -/
private theorem varianceGirsanovMeasure_eq :
    ∃ φ : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ),
      φ =ᵐ[trimMeasureT (μ := μ) T ℱ] Function.uncurry (variancePriceOfRisk lam V) ∧
      varianceGirsanovMeasure hB hL = μ.withDensity fun ω ↦ ENNReal.ofReal
        (contDoleansExp (itoIntegralCLM hB T φ) (variancePriceOfRisk lam V) T ω) := by
  have hm := memLp_trim_of_novikov T hL.predictable (ae_of_all _ hL.integrable_sq) hN
  refine ⟨hm.toLp _, hm.coeFn_toLp, withDensity_congr_ae ?_⟩
  filter_upwards [localItoMod_ae_eq_itoProcessCLM hB hBc hL hm le_rfl] with ω h
  rw [itoProcessCLM_terminal_eq] at h
  simp only [contDoleansExp, h]

/-- **Under Novikov's condition, the measure of the market price of variance risk is a probability
measure equivalent to the historical one.** -/
theorem isEquivProbMeasure_varianceGirsanovMeasure :
    IsEquivProbMeasure μ (varianceGirsanovMeasure hB hL) := by
  obtain ⟨φ, hφ, he⟩ := varianceGirsanovMeasure_eq hB hBc hL hN
  rw [he]
  exact isEquivProbMeasure_withDensity_of_isProbabilityMeasure μ
    (measurable_contDoleansExp hB T hL.predictable φ).aemeasurable
    (ae_of_all _ fun _ ↦ contDoleansExp_pos _ _ _ _)
    (isProbabilityMeasure_withDensity_of_novikov hB T hL.predictable φ hφ hN)

/-- **Girsanov's theorem for the market price of variance risk**: under Novikov's condition,
`B_t + λ ∫₀^{t∧T} √V ds` is a Brownian motion of the filtration under the new measure. -/
theorem isFilteredPreBrownian_varianceGirsanovMeasure :
    IsFilteredPreBrownian (BthetaPred B (variancePriceOfRisk lam V) T) ℱ
      (varianceGirsanovMeasure hB hL) := by
  obtain ⟨φ, hφ, he⟩ := varianceGirsanovMeasure_eq hB hBc hL hN
  rw [he]
  exact isFilteredPreBrownian_of_novikov hB T hL.predictable φ hφ hN

end Novikov

/-! ### The variance under the new measure -/

variable {Q : Measure Ω} [IsProbabilityMeasure Q]

/-- **The Heston variance under the pricing measure.** Let `V` solve
`dV = κ (θ - V) dt + ξ √V dB` under `μ` from `v₀ ≥ 0`, with `κ θ ≥ 0`. Let `Q ≪ μ` be a probability
measure under which `B_t + λ ∫₀^{t∧T} √V ds` is a Brownian motion of the filtration, such as
`varianceGirsanovMeasure`. Then under `Q` the process `V` solves the square-root equation driven by
that Brownian motion with the speed `κ + λ ξ`, the level `κ θ / (κ + λ ξ)` and the same volatility
`ξ`, for `κ + λ ξ ≠ 0`. -/
theorem isSquareRootDiffusion_riskAdjusted (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hT : 0 < T)
    (hκQ : κ + lam * ξ ≠ 0) (hκθ : 0 ≤ κ * θ) (hv₀ : 0 ≤ v₀)
    (hV : IsSquareRootDiffusion (.singleton hB) κ θ (fun _ : Unit ↦ ξ) T (fun _ ↦ v₀) V)
    (hBQ : IsFilteredPreBrownian (BthetaPred B (variancePriceOfRisk lam V) T) ℱ Q) (hQ : Q ≪ μ) :
    IsSquareRootDiffusion (.singleton hBQ) (κ + lam * ξ) (κ * θ / (κ + lam * ξ))
      (fun _ : Unit ↦ ξ) T (fun _ ↦ v₀) V := by
  have hc := IsScalarSDESolution.continuous hV
  have hdr (ω : Ω) : Continuous fun s ↦ (κ + lam * ξ) * (κ * θ / (κ + lam * ξ) - V s ω) :=
    continuous_const.mul (continuous_const.sub (hc ω))
  refine ⟨IsSDESolution.adapted hV, IsSDESolution.continuous hV, fun _ ω ↦
    ItoIntegralL2.integrableOn_Ioc_of_continuousOn (hdr ω).continuousOn,
    IsSDESolution.diffusion hV, ?_⟩
  filter_upwards [hQ.ae_le (IsSDESolution.equation hV),
    hQ.ae_le (hV.ae_forall_nonneg (fun _ ↦ hBc) hκθ (ae_of_all _ fun _ ↦ hv₀)),
    localItoMod_BthetaPred hB hBc hT (continuous_variancePriceOfRisk hB hV)
      (stronglyAdapted_variancePriceOfRisk (lam := ξ) hB hV)
      (continuous_variancePriceOfRisk (lam := ξ) hB hV) (IsSDESolution.diffusion hV () ()) hBQ hQ]
    with ω h1 h2 h3 t ht i
  have h4 : ∫ s in Ioc 0 t, κ * (θ - V s ω) ∂timeMeasure
      = ∫ s in Ioc 0 t, (κ + lam * ξ) * (κ * θ / (κ + lam * ξ) - V s ω) ∂timeMeasure
        + ∫ s in Ioc 0 t, variancePriceOfRisk ξ V s ω * variancePriceOfRisk lam V s ω
          ∂timeMeasure := by
    have hi : IntegrableOn (fun s ↦ variancePriceOfRisk ξ V s ω * variancePriceOfRisk lam V s ω)
        (Ioc 0 t) timeMeasure := ItoIntegralL2.integrableOn_Ioc_of_continuousOn
      ((continuous_variancePriceOfRisk hB hV ω).mul
        (continuous_variancePriceOfRisk hB hV ω)).continuousOn
    rw [← integral_add (ItoIntegralL2.integrableOn_Ioc_of_continuousOn (hdr ω).continuousOn) hi]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have h5 := Real.mul_self_sqrt (h2 s (hs.2.trans ht))
    simp only [variancePriceOfRisk]
    linear_combination -(lam * ξ) * h5 - mul_div_cancel₀ (κ * θ) hκQ
  have h6 := h1 t ht ()
  simp only [Finset.univ_unique, Finset.sum_singleton] at h6 ⊢
  have h7 (a b c l l' : ℝ) (h : l' = l + c) : a + (b + c) + l = a + b + l' := by rw [h]; ring
  exact h6.trans (by rw [h4]; exact h7 _ _ _ _ _ (h3 t ht))

/-- **The fair variance.** In the setting of `isSquareRootDiffusion_riskAdjusted`, the mean of
`(1/T) ∫₀ᵀ V ds` under `Q` is `θ^Q + (v₀ - θ^Q) (1 - e^{-κ^Q T}) / (κ^Q T)`, with `κ^Q = κ + λ ξ`
and `θ^Q = κ θ / κ^Q`. -/
theorem integral_driftPath_div_riskAdjusted (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hT : 0 < T)
    (hκQ : κ + lam * ξ ≠ 0) (hκθ : 0 ≤ κ * θ) (hv₀ : 0 ≤ v₀)
    (hV : IsSquareRootDiffusion (.singleton hB) κ θ (fun _ : Unit ↦ ξ) T (fun _ ↦ v₀) V)
    (hBQ : IsFilteredPreBrownian (BthetaPred B (variancePriceOfRisk lam V) T) ℱ Q) (hQ : Q ≪ μ) :
    (∫ ω, driftPath V T ω ∂Q) / T = κ * θ / (κ + lam * ξ) + (v₀ - κ * θ / (κ + lam * ξ))
      * (1 - Real.exp (-((κ + lam * ξ) * T))) / ((κ + lam * ξ) * T) := by
  have hT' : (T : ℝ) ≠ 0 := (NNReal.coe_pos.2 hT).ne'
  rw [(isSquareRootDiffusion_riskAdjusted hB hBc hT hκQ hκθ hv₀ hV hBQ hQ).integral_driftPath
    (fun _ ω ↦ continuous_BthetaPred (hBc ω) (ItoIntegralL2.integrableOn_Ioc_of_continuousOn
      (continuous_variancePriceOfRisk hB hV ω).continuousOn)) hκQ le_rfl]
  field_simp

/-- **The variance premium.** In the setting of `isSquareRootDiffusion_riskAdjusted`, with `v₀ > 0`
and `λ ξ < 0`, the mean of `∫₀ᵀ V ds` is larger under `Q` than under `μ`, for `T > 0`: the fair
variance exceeds the variance expected under the historical measure. -/
theorem integral_driftPath_lt_riskAdjusted (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hT : 0 < T)
    (hκQ : κ + lam * ξ ≠ 0) (hκθ : 0 ≤ κ * θ) (hv₀ : 0 < v₀) (hlam : lam * ξ < 0)
    (hV : IsSquareRootDiffusion (.singleton hB) κ θ (fun _ : Unit ↦ ξ) T (fun _ ↦ v₀) V)
    (hBQ : IsFilteredPreBrownian (BthetaPred B (variancePriceOfRisk lam V) T) ℱ Q) (hQ : Q ≪ μ) :
    ∫ ω, driftPath V T ω ∂μ < ∫ ω, driftPath V T ω ∂Q :=
  hV.integral_driftPath_lt (fun _ ↦ hBc)
    (fun _ ω ↦ continuous_BthetaPred (hBc ω) (ItoIntegralL2.integrableOn_Ioc_of_continuousOn
      (continuous_variancePriceOfRisk hB hV ω).continuousOn))
    (isSquareRootDiffusion_riskAdjusted hB hBc hT hκQ hκθ hv₀.le hV hBQ hQ) hT hv₀ hκθ
    (mul_div_cancel₀ _ hκQ) (by linarith)

end MathFinLib.Heston
