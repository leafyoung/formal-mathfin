/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, Yang Ye
-/
module

public import MathFinLib.Models.Rates.HJMTenorVol
public import MathFinLib.Models.Rates.HJMTrading

/-!
# The Heath–Jarrow–Morton model with exponentially decaying volatility

The forward volatility is `σ e^{-κ(u-t)}`, `κ ≠ 0`, and the drift is the one of the drift condition.
The model is `tenorVol` of `g(x) = σ e^{-κx}` (`expVol_eq_tenorVol`), over a Brownian motion with
continuous paths and from a continuous initial curve, with the forward curve and the drift written
in closed form. The model is regular (`HJMModel.IsRegular`), it satisfies `α* = ½σ*²`, and for the
initial curve induced by a forcing function `θ` it is an exponential-volatility model in the sense
of `HJMModel.HasExponentialVol`, so for `κ > 0` the Vasicek and Hull–White bond formulas apply to
it. The measure under which `B` is a Brownian motion is the one given; no change of measure is made.

## Main definitions

* `expVolFwd`, `expVol`: the HJM model with forward volatility `σ e^{-κ(u-t)}`.

## Main results

* `expVol_eq_tenorVol`: the model is `tenorVol` of `σ e^{-κx}`.
* `expVol_isRegular`: the model is regular.
* `expVol_starDrift_eq`: `α*(s,T) = ½σ*(s,T)²`.
* `expVol_isPricingMeasure`: the measure given prices the market of a bond and the bank account.
* `expVol_hasExponentialVol`: the bond formulas of `HasExponentialVol` apply.

## References

* [Heath–Jarrow–Morton, *Bond pricing and the term structure*][HeathJarrowMorton1992], §3
* [D. Brigo, F. Mercurio, *Interest Rate Models*][BrigoMercurio2006], §5.1

## Tags

Heath–Jarrow–Morton, exponential volatility, Vasicek, Hull–White, forward curve, JEL E43,
MSC 91G30
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace MathFinLib
namespace HJM

open ItoIntegralL2

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} (hB : IsMeasurablePathPreBrownian B μ)
  (hBc : ∀ ω, Continuous fun t ↦ B t ω) (H : ℝ≥0)

/-- **The forward curve with volatility `σ e^{-κ(u-t)}`**: the initial curve, the HJM drift
integrated in closed form, and the stochastic term `σ e^{-κu} ∫₀ᵗ e^{κs} dB_s` written by parts,
so that it is defined path by path. -/
noncomputable def expVolFwd (κ σ : ℝ) (f₀ : ℝ≥0 → ℝ) (B : ℝ≥0 → Ω → ℝ) (t u : ℝ≥0)
    (ω : Ω) : ℝ :=
  f₀ u + σ ^ 2 / (2 * κ ^ 2) * ((1 - Real.exp (-(κ * u))) ^ 2
      - (1 - Real.exp (-(κ * ((u : ℝ) - t)))) ^ 2)
    + σ * Real.exp (-(κ * u)) * (Real.exp (κ * t) * (B t ω - B 0 ω)
      - ∫ s in (0 : ℝ)..(t : ℝ), κ * Real.exp (κ * s) * (B s.toNNReal ω - B 0 ω))

/-- The derivative of the volatility `x ↦ σ e^{-κx}` in the time to maturity. -/
lemma hasDerivAt_expVolKernel (κ σ x : ℝ) :
    HasDerivAt (fun x ↦ σ * Real.exp (-(κ * x))) (-(κ * (σ * Real.exp (-(κ * x))))) x :=
  (((hasDerivAt_id' x).const_mul κ).fun_neg.exp.const_mul σ).congr_deriv (by ring)

/-- `∫₀ʸ σ e^{-κx} dx = σ B(y)`, for `κ ≠ 0`. -/
lemma integral_expVolKernel {κ : ℝ} (hκ : κ ≠ 0) (σ y : ℝ) :
    ∫ x in (0 : ℝ)..y, σ * Real.exp (-(κ * x)) = σ * vasicekBondB κ y := by
  have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := y)
    (fun x ↦ Real.exp (-(κ * x))) y
  simp only [sub_self, sub_zero] at h
  rw [intervalIntegral.integral_const_mul, ← h, integral_exp_neg_mul_sub κ y hκ, vasicekBondB]

/-- The forward curve `expVolFwd` is that of `tenorVol` for `g(x) = σ e^{-κx}`. -/
lemma expVolFwd_eq_tenorVolFwd {κ : ℝ} (hκ : κ ≠ 0) (σ : ℝ) (f₀ : ℝ≥0 → ℝ)
    (B : ℝ≥0 → Ω → ℝ) :
    expVolFwd κ σ f₀ B = tenorVolFwd (fun x ↦ σ * Real.exp (-(κ * x)))
      (fun x ↦ -(κ * (σ * Real.exp (-(κ * x))))) f₀ B := by
  funext t u ω
  have h : ∫ s in (0 : ℝ)..(t : ℝ),
        -(κ * (σ * Real.exp (-(κ * ((u : ℝ) - s))))) * (B s.toNNReal ω - B 0 ω)
      = -(σ * Real.exp (-(κ * u)))
        * ∫ s in (0 : ℝ)..(t : ℝ), κ * Real.exp (κ * s) * (B s.toNNReal ω - B 0 ω) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    change -(κ * (σ * Real.exp (-(κ * ((u : ℝ) - s))))) * (B s.toNNReal ω - B 0 ω)
      = -(σ * Real.exp (-(κ * u))) * (κ * Real.exp (κ * s) * (B s.toNNReal ω - B 0 ω))
    rw [show -(κ * ((u : ℝ) - s)) = -(κ * u) + κ * s by ring, Real.exp_add]
    ring
  have e : Real.exp (-(κ * ((u : ℝ) - t))) = Real.exp (-(κ * u)) * Real.exp (κ * t) := by
    rw [← Real.exp_add]
    ring_nf
  simp only [expVolFwd, tenorVolFwd, integral_expVolKernel hκ, vasicekBondB, h, e]
  field_simp
  ring

/-- **The HJM model with volatility `σ e^{-κ(u-t)}`** under its drift condition, over a
Brownian motion with continuous paths and for a continuous initial curve `f₀`: the model
`tenorVol` of `g(x) = σ e^{-κx}`, with the forward curve and the drift in closed form. -/
noncomputable def expVol {κ : ℝ} (hκ : κ ≠ 0) (σ : ℝ) (f₀ : ℝ≥0 → ℝ) (hf₀ : Continuous f₀) :
    HJMModel μ hB H :=
  (tenorVol hB hBc H (hasDerivAt_expVolKernel κ σ) (by fun_prop) hf₀).copy
    (expVolFwd κ σ f₀ B)
    (fun s u _ ↦ σ ^ 2 / κ * Real.exp (-(κ * ((u : ℝ) - s)))
      * (1 - Real.exp (-(κ * ((u : ℝ) - s)))))
    (expVolFwd_eq_tenorVolFwd hκ σ f₀ B)
    (funext₃ fun s u _ ↦ by
      change _ = σ * Real.exp (-(κ * ((u : ℝ) - s)))
        * ∫ x in (0 : ℝ)..((u : ℝ) - s), σ * Real.exp (-(κ * x))
      rw [integral_expVolKernel hκ, vasicekBondB]
      field_simp)

variable {κ : ℝ} (hκ : κ ≠ 0) (σ : ℝ) (f₀ : ℝ≥0 → ℝ) (hf₀ : Continuous f₀)

/-- **The model with exponentially decaying volatility is the model `tenorVol`** of
`g(x) = σ e^{-κx}`. -/
theorem expVol_eq_tenorVol :
    expVol hB hBc H hκ σ f₀ hf₀
      = tenorVol hB hBc H (hasDerivAt_expVolKernel κ σ) (by fun_prop) hf₀ :=
  HJMModel.copy_eq ..

/-- **The model with exponentially decaying volatility is regular.** -/
theorem expVol_isRegular : (expVol hB hBc H hκ σ f₀ hf₀).IsRegular := by
  rw [expVol_eq_tenorVol]
  exact tenorVol_isRegular ..

/-- **The drift condition of the exponential-volatility model**, `α*(s,T) = ½σ*(s,T)²`. -/
theorem expVol_starDrift_eq (s T : ℝ≥0) (ω : Ω) :
    (expVol hB hBc H hκ σ f₀ hf₀).starDrift s T ω
      = (expVol hB hBc H hκ σ f₀ hf₀).starVol s T ω ^ 2 / 2 := by
  rw [expVol_eq_tenorVol]
  exact tenorVol_starDrift_eq ..

/-- **The measure given is a pricing measure of the bond market**: with volatility
`σ e^{-κ(u-t)}` the discounted `T`-bond is a martingale up to `T`. -/
theorem expVol_isPricingMeasure {T : ℝ≥0} (hT : T ≤ H) :
    ((expVol_isRegular hB hBc H hκ σ f₀ hf₀).bondMarket T).IsPricingMeasure T μ := by
  suffices ∀ (M : HJMModel μ hB H) (h : M.IsRegular),
      M = tenorVol hB hBc H (hasDerivAt_expVolKernel κ σ) (by fun_prop) hf₀ →
        (h.bondMarket T).IsPricingMeasure T μ from
    this _ _ (expVol_eq_tenorVol ..)
  rintro M h rfl
  exact tenorVol_isPricingMeasure hB hBc H _ _ hf₀ hT

/-- **The model is an exponential-volatility model in the sense of `HasExponentialVol`** when its
initial curve is the one induced by the forcing `θ`, so the Vasicek and Hull–White bond formulas
apply to it. -/
theorem expVol_hasExponentialVol (θ : ℝ → ℝ) (r₀ : ℝ)
    (hf : ∀ u : ℝ≥0, f₀ u = HullWhite.deterministic θ κ r₀ u
      - σ ^ 2 / (2 * κ ^ 2) * (1 - Real.exp (-(κ * u))) ^ 2) :
    (expVol hB hBc H hκ σ f₀ hf₀).HasExponentialVol θ κ σ r₀ where
  vol _ _ _ _ := rfl
  continuous s _ := Continuous.continuousOn (show Continuous fun u : ℝ≥0 ↦
    σ ^ 2 / κ * Real.exp (-(κ * ((u : ℝ) - s))) * (1 - Real.exp (-(κ * ((u : ℝ) - s))))
    by fun_prop)
  drift s ω u _ := expVol_starDrift_eq hB hBc H hκ σ f₀ hf₀ s u ω
  initial u ω := by
    change expVolFwd κ σ f₀ B 0 u ω = _
    simp [expVolFwd, hf]

end HJM
end MathFinLib
