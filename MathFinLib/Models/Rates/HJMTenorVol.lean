/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Models.Rates.HJMDriftCondition
public import MathFinLib.Probability.Brownian.Wiener.WienerIntegralByParts
public import MathFinLib.Probability.Brownian.Wiener.WienerIntegralProcess

/-!
# HJM models whose volatility depends on the time to maturity

For a continuously differentiable `g : ℝ → ℝ` this file builds the Heath–Jarrow–Morton model with
forward volatility `σ(s,u) = g(u - s)` and the drift `g(u - s) ∫₀^{u-s} g` of the drift condition,
over a Brownian motion with continuous paths and from a continuous deterministic initial curve. The
stochastic term `∫₀ᵗ g(u - s) dB_s` is integrated by parts, so that it is defined path by path. The
measure under which `B` is a Brownian motion is the one given; no change of measure is made.

`HJM.hoLee` (constant `g`) and `HJM.expVol` (exponential `g`) are this model with the forward curve
and the drift written in closed form (`HJM.hoLee_eq_tenorVol`, `HJM.expVol_eq_tenorVol`). The
model is regular (`HJM.tenorVol_isRegular`) and the given measure prices its bond markets
(`HJM.tenorVol_isPricingMeasure`).

## Main definitions

* `tenorVolFwd`, `tenorVol`: the HJM model with forward volatility `g(u - s)`.

## Main results

* `continuous_tenorVolFwd`: the forward curve is continuous in date and maturity together.
* `tenorVol_starVol`: `σ*(s,T) = ∫₀^{T-s} g`.
* `tenorVol_starDrift_eq`: `α*(s,T) = ½σ*(s,T)²`.

## References

* [Heath–Jarrow–Morton, *Bond pricing and the term structure*][HeathJarrowMorton1992], §3
* [S. Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], §12.2

## Tags

Heath–Jarrow–Morton, time to maturity, time-homogeneous volatility, forward curve, JEL E43,
MSC 91G30
-/

@[expose] public section

open MathFinLib.FilteredIto (itoProcessCLM)
open MathFinLib.ItoIntegralL2 (natFiltration)
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

namespace MathFinLib
namespace HJM

open ItoIntegralL2 WienerByParts WienerIntegralL2

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} (hB : IsMeasurablePathPreBrownian B μ)
  (hBc : ∀ ω, Continuous fun t ↦ B t ω) (H : ℝ≥0)

/-- **The forward curve with volatility `g(u - s)`**: the initial curve, the HJM drift integrated
in closed form, and the stochastic term `∫₀ᵗ g(u - s) dB_s` written by parts with the derivative
`g'` of `g`, so that it is defined path by path. -/
noncomputable def tenorVolFwd (g g' : ℝ → ℝ) (f₀ : ℝ≥0 → ℝ) (B : ℝ≥0 → Ω → ℝ) (t u : ℝ≥0)
    (ω : Ω) : ℝ :=
  f₀ u + ((∫ x in (0 : ℝ)..u, g x) ^ 2 - (∫ x in (0 : ℝ)..((u : ℝ) - t), g x) ^ 2) / 2
    + (g ((u : ℝ) - t) * (B t ω - B 0 ω)
      + ∫ s in (0 : ℝ)..(t : ℝ), g' ((u : ℝ) - s) * (B s.toNNReal ω - B 0 ω))

private lemma integral_tenorVolDrift {g : ℝ → ℝ} (hg : Continuous g) (t u : ℝ≥0) :
    ∫ s in Ioc 0 t, g ((u : ℝ) - s) * (∫ x in (0 : ℝ)..((u : ℝ) - s), g x) ∂timeMeasure
      = ((∫ x in (0 : ℝ)..u, g x) ^ 2 - (∫ x in (0 : ℝ)..((u : ℝ) - t), g x) ^ 2) / 2 := by
  have hG : Continuous fun y : ℝ ↦ ∫ x in (0 : ℝ)..y, g x :=
    intervalIntegral.continuous_primitive (fun _ _ ↦ hg.intervalIntegrable _ _) 0
  rw [setIntegral_timeMeasure_Ioc_eq_intervalIntegral (zero_le (a := t))
    (fun s ↦ g ((u : ℝ) - s) * ∫ x in (0 : ℝ)..((u : ℝ) - s), g x)]
  have hd (s : ℝ) : HasDerivAt (fun s ↦ -((∫ x in (0 : ℝ)..((u : ℝ) - s), g x) ^ 2 / 2))
      (g ((u : ℝ) - s) * ∫ x in (0 : ℝ)..((u : ℝ) - s), g x) s := by
    have h1 : HasDerivAt (fun y ↦ ∫ x in (0 : ℝ)..y, g x) (g ((u : ℝ) - s)) ((u : ℝ) - s) :=
      intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
        (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
    refine (((h1.comp s ((hasDerivAt_id' s).const_sub (u : ℝ))).pow 2).div_const 2
      |>.fun_neg).congr_deriv ?_
    simp only [Function.comp_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
    ((by fun_prop : Continuous _).intervalIntegrable _ _), NNReal.coe_zero, sub_zero]
  ring

/-- For continuous `g`, `g'` and `f₀`, along a continuous path of `B`, the forward curve is
continuous in date and maturity together. -/
theorem continuous_tenorVolFwd {g g' : ℝ → ℝ} (hg : Continuous g) (hg' : Continuous g')
    {f₀ : ℝ≥0 → ℝ} (hf₀ : Continuous f₀) {ω : Ω} (hω : Continuous fun t ↦ B t ω) :
    Continuous fun p : ℝ≥0 × ℝ≥0 ↦ tenorVolFwd g g' f₀ B p.1 p.2 ω := by
  have hG : Continuous fun y : ℝ ↦ ∫ x in (0 : ℝ)..y, g x :=
    intervalIntegral.continuous_primitive (fun _ _ ↦ hg.intervalIntegrable _ _) 0
  have hI : Continuous fun p : ℝ≥0 × ℝ≥0 ↦
      ∫ s in (0 : ℝ)..(p.1 : ℝ), g' ((p.2 : ℝ) - s) * (B s.toNNReal ω - B 0 ω) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (p : ℝ≥0 × ℝ≥0) (s : ℝ) ↦ g' ((p.2 : ℝ) - s) * (B s.toNNReal ω - B 0 ω))
      (by fun_prop) (by fun_prop)
  have h1 : Continuous fun p : ℝ≥0 × ℝ≥0 ↦ ∫ x in (0 : ℝ)..(p.2 : ℝ), g x :=
    hG.comp (by fun_prop)
  have h2 : Continuous fun p : ℝ≥0 × ℝ≥0 ↦ ∫ x in (0 : ℝ)..((p.2 : ℝ) - p.1), g x :=
    hG.comp (by fun_prop)
  unfold tenorVolFwd
  fun_prop

/-- **The HJM model with volatility `g(u - s)`** and the drift `g(u - s) ∫₀^{u-s} g`, over a
Brownian motion with continuous paths, for a `C¹` function `g` with derivative `g'` and a
continuous initial curve `f₀`. -/
noncomputable def tenorVol {g g' : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (g' x) x) (hg' : Continuous g')
    {f₀ : ℝ≥0 → ℝ} (hf₀ : Continuous f₀) : HJMModel μ hB H :=
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun x ↦ (hg x).continuousAt
  have hG : Continuous fun y : ℝ ↦ ∫ x in (0 : ℝ)..y, g x :=
    intervalIntegral.continuous_primitive (fun _ _ ↦ hgc.intervalIntegrable _ _) 0
  have hk (u : ℝ≥0) : Continuous fun s : ℝ ↦ g ((u : ℝ) - s) := by fun_prop
  have hα : Continuous fun p : ℝ≥0 × ℝ≥0 ↦
      g ((p.2 : ℝ) - p.1) * ∫ x in (0 : ℝ)..((p.2 : ℝ) - p.1), g x :=
    (by fun_prop : Continuous fun p : ℝ≥0 × ℝ≥0 ↦ g ((p.2 : ℝ) - p.1)).mul (hG.comp (by fun_prop))
  { fwd := tenorVolFwd g g' f₀ B
    drift := fun s u _ ↦ g ((u : ℝ) - s) * ∫ x in (0 : ℝ)..((u : ℝ) - s), g x
    vol := fun s u _ ↦ g ((u : ℝ) - s)
    volLp := fun u ↦ WienerIntegralIto.detEmbed (μ := μ) H hB.measurable (kernelLp (hk u) H)
    volLp_ae := fun u ↦
      WienerIntegralIto.coeFn_detEmbed (μ := μ) H hB.measurable (memLp_kernel (hk u) H).coeFn_toLp
    fwd_ito := fun u t _ htH ↦ by
      have hI : itoProcessCLM (hB.isFilteredPreBrownian hB.measurable) H t
          (WienerIntegralIto.detEmbed (μ := μ) H hB.measurable (kernelLp (hk u) H))
          = wienerIntegralLp B hB.toIsPreBrownianReal t (kernelLp (hk u) t) := by
        refine WienerIntegralIto.itoProcessCLM_eq_wiener_of_det hB htH _ _ _
          (memLp_kernel (hk u) t).coeFn_toLp ?_
        filter_upwards [WienerIntegralIto.coeFn_detEmbed (μ := μ) H hB.measurable
          (memLp_kernel (hk u) H).coeFn_toLp] with p hp _ using hp
      filter_upwards [wienerIntegralLp_kernelLp_ae_eq hB hBc (hk u)
          (g' := fun s ↦ -g' ((u : ℝ) - s))
          (fun s ↦ ((hg ((u : ℝ) - s)).comp s ((hasDerivAt_id' s).const_sub (u : ℝ))).congr_deriv
            (by ring)) (by fun_prop) t, hB.eval_zero_ae_eq_zero] with ω h1 h0
      rw [hI, h1, integral_tenorVolDrift hgc]
      simp only [tenorVolFwd, h0, sub_zero, NNReal.coe_zero, sub_self, mul_zero, zero_div,
        intervalIntegral.integral_same, add_zero, neg_mul, intervalIntegral.integral_neg,
        sub_neg_eq_add]
    fwd_adapted := fun t u ↦ by
      have hBt (s : ℝ≥0) (hs : s ≤ t) :
          StronglyMeasurable[(natFiltration hB.measurable t : MeasurableSpace Ω)] (B s) :=
        (stronglyAdapted_natFiltration hB.measurable s).mono ((natFiltration hB.measurable).mono hs)
      have hint : StronglyMeasurable[(natFiltration hB.measurable t : MeasurableSpace Ω)] fun ω ↦
          ∫ s in (0 : ℝ)..(t : ℝ), g' ((u : ℝ) - s) * (B s.toNNReal ω - B 0 ω) := by
        let : MeasurableSpace Ω := natFiltration hB.measurable t
        have hm : StronglyMeasurable (Function.uncurry fun (s : ℝ) (ω : Ω) ↦
            g' ((u : ℝ) - s) * (B (min s.toNNReal t) ω - B 0 ω)) := by
          refine stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
            (u := fun (s : ℝ) (ω : Ω) ↦
              g' ((u : ℝ) - s) * (B (min s.toNNReal t) ω - B 0 ω)) (fun ω ↦ ?_) fun s ↦ ?_
          · have := hBc ω
            fun_prop
          · exact ((hBt _ (min_le_right _ _)).sub (hBt 0 zero_le)).const_mul _
        have e : (fun ω ↦ ∫ s in (0 : ℝ)..(t : ℝ), g' ((u : ℝ) - s) * (B s.toNNReal ω - B 0 ω))
            = fun ω ↦ ∫ s in Ioc (0 : ℝ) t,
                g' ((u : ℝ) - s) * (B (min s.toNNReal t) ω - B 0 ω) := by
          funext ω
          rw [intervalIntegral.integral_of_le t.coe_nonneg]
          refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
          rw [min_eq_left (Real.toNNReal_le_iff_le_coe.2 hs.2)]
        rw [e]
        exact hm.integral_prod_left' (μ := volume.restrict (Ioc (0 : ℝ) t))
      exact stronglyMeasurable_const.add
        ((((hBt t le_rfl).sub (hBt 0 zero_le)).const_mul _).add hint)
    drift_meas := fun _ ↦ hα.measurable
    vol_meas := fun _ ↦
      (by fun_prop : Continuous fun p : ℝ≥0 × ℝ≥0 ↦ g ((p.2 : ℝ) - p.1)).measurable
    drift_integrable := fun u _ ↦ integrableOn_Ioc_of_continuousOn
      (hα.comp (continuous_id.prodMk continuous_const)).continuousOn
    fwd_integrable := fun t ω ↦ (((continuous_tenorVolFwd hgc hg' hf₀ (hBc ω)).comp
      (Continuous.prodMk_right t)).integrableOn_Icc (a := t) (b := H)).mono_set Ioc_subset_Icc_self
    shortRate_integrable := fun ω ↦ integrableOn_Ioc_of_continuousOn
      ((continuous_tenorVolFwd hgc hg' hf₀ (hBc ω)).comp
        (continuous_id.prodMk continuous_id)).continuousOn }

/-- The integrated volatility of the model with volatility `g(u - s)`: `σ*(s,T) = ∫₀^{T-s} g`. -/
theorem tenorVol_starVol {g g' : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (g' x) x) (hg' : Continuous g')
    {f₀ : ℝ≥0 → ℝ} (hf₀ : Continuous f₀) {s T : ℝ≥0} (hsT : s ≤ T) (ω : Ω) :
    (tenorVol hB hBc H hg hg' hf₀).starVol s T ω = ∫ x in (0 : ℝ)..((T : ℝ) - s), g x := by
  change ∫ v in Ioc s T, g ((v : ℝ) - s) ∂timeMeasure = _
  rw [setIntegral_timeMeasure_Ioc_eq_intervalIntegral hsT (fun v ↦ g (v - s)),
    intervalIntegral.integral_comp_sub_right (fun v ↦ g v), sub_self]

/-- **The drift condition of the model with volatility `g(u - s)`**: `α*(s,T) = ½σ*(s,T)²` for
every date, maturity and path, for the model `tenorVol` of a `C¹` function `g`, a continuous
initial curve and a Brownian motion with continuous paths. -/
theorem tenorVol_starDrift_eq {g g' : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (g' x) x)
    (hg' : Continuous g') {f₀ : ℝ≥0 → ℝ} (hf₀ : Continuous f₀) (s T : ℝ≥0) (ω : Ω) :
    (tenorVol hB hBc H hg hg' hf₀).starDrift s T ω
      = (tenorVol hB hBc H hg hg' hf₀).starVol s T ω ^ 2 / 2 := by
  set M := tenorVol hB hBc H hg hg' hf₀ with hM
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun x ↦ (hg x).continuousAt
  have hG : Continuous fun y : ℝ ↦ ∫ x in (0 : ℝ)..y, g x :=
    intervalIntegral.continuous_primitive (fun _ _ ↦ hgc.intervalIntegrable _ _) 0
  rcases le_total T s with hTs | hsT
  · rw [M.starDrift_of_ge hTs, M.starVol_of_ge hTs]
    simp
  refine (timeIntegral_eq_half_sq_iff (t := s) (a := fun u ↦ M.drift s u ω)
    (s := fun u ↦ M.vol s u ω) ?_ ?_).2 (fun u hu ↦ ?_) T hsT
  · exact Continuous.continuousOn (show Continuous fun u : ℝ≥0 ↦
      g ((u : ℝ) - s) * ∫ x in (0 : ℝ)..((u : ℝ) - s), g x from
      (by fun_prop : Continuous fun u : ℝ≥0 ↦ g ((u : ℝ) - s)).mul (hG.comp (by fun_prop)))
  · exact Continuous.continuousOn (show Continuous fun u : ℝ≥0 ↦ g ((u : ℝ) - s) by fun_prop)
  · exact congrArg (g ((u : ℝ) - s) * ·) (tenorVol_starVol hB hBc H hg hg' hf₀ hu ω).symm

end HJM
end MathFinLib
