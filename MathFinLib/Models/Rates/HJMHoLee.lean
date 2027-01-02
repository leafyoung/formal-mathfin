/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, Huishu Xue
-/
module

public import MathFinLib.Models.Rates.HJMDeterministicVol
public import MathFinLib.Models.Rates.HJMTenorVol
public import MathFinLib.Models.Rates.HoLeeBondPrice

/-!
# The Ho–Lee model as an HJM model

Constant forward-rate volatility `σ(t,u) = σ` is the Ho–Lee model. With the HJM drift
`α(t,u) = σ² (u − t)` (`HJMModel.drift_of_const_vol`) and an initial forward curve `f₀`, the
forward curve is

  `f(t,u) = f₀(u) + σ² t (u − t/2) + σ (B_t − B_0)`.

`hoLee` is the model `tenorVol` of the constant volatility `σ` (`hoLee_eq_tenorVol`), over a
Brownian motion with continuous paths, with the forward curve and the drift written as above. The
bundle therefore has instances, and the hypotheses of `integral_discount_eq` are satisfiable
together:

* the drift condition holds in pointwise and integrated form (`hoLee_drift_condition`,
  `hoLee_starDrift_eq`);
* the expected discount factor is the initial bond price,
  `𝔼[D(t)] = exp(−∫₀ᵗ f₀)` (`hoLee_integral_discount`), with **no** integrability hypothesis
  (the volatility is deterministic and bounded, `integral_discount_eq_of_detVol`), and a coupon
  bond is worth `∑ P(0,tᵢ) cᵢ` (`hoLee_value_fixedFlows`);
* the seam with the short-rate Ho–Lee model: for the initial curve the short-rate model induces,
  `f₀(u) = r₀ + ∫₀ᵘ θ − σ² u²/2`, the HJM bond price at time `0` is the short-rate bond price of
  `Models/Rates/HoLeeBondPrice.lean` (`hoLee_integral_discount_eq_shortRate`), which is stated
  through `HoLee.bondRate`, the Wiener representation of the integrated short rate.

For this induced curve, `hoLee_bond_affine` gives the bond at any `t ≤ T` on every path.
Restarting the drift at `t` makes the forward curve over the remaining maturity a Ho–Lee
curve with initial rate `f(t,t)`. The result concerns the bond defined by integrating that
curve. It does not identify the bond with a conditional expectation. The equation of the short
rate `f(t,t)` is in `MathFinLib.Models.Rates.HJMShortRate`.

## Main definitions

* `hoLeeFwd`: the Ho–Lee forward curve.
* `hoLee`: the Ho–Lee `HJMModel`.
* `hoLeeCurve`: the initial curve induced by a Ho–Lee short-rate drift `θ`.

## Main results

* `hoLee_eq_tenorVol`: the model is `tenorVol` of the constant volatility.
* `hoLee_drift_condition`: `α(s,u) = σ(s,u) σ*(s,u)`.
* `hoLee_integral_discount`: `𝔼[D(t)] = exp(−∫₀ᵗ f₀)`.
* `hoLee_value_fixedFlows`: the coupon bond value.
* `hoLee_integral_discount_eq_shortRate`: the initial HJM and short-rate bond prices agree.
* `hoLee_bond_affine`: the bond at time `t` uses `HoLee.bondA` with drift `s ↦ θ(t+s)`.

## References

* [Heath–Jarrow–Morton, *Bond pricing and the term structure*][HeathJarrowMorton1992], §3
* [T. Ho and S.-B. Lee, *Term structure movements and pricing interest rate contingent
  claims*][HoLee1986]
* [D. Brigo, F. Mercurio, *Interest Rate Models*][BrigoMercurio2006], §5.2

## Tags

Heath–Jarrow–Morton, Ho–Lee model, constant volatility, forward rate, discount factor,
JEL E43, MSC 91G30
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace MathFinLib
namespace HJM

open ItoIntegralL2

/-- **The Ho–Lee forward curve** `f(t,u) = f₀(u) + σ² t (u − t/2) + σ (B_t − B_0)`. -/
noncomputable def hoLeeFwd {Ω : Type*} (σ : ℝ) (f₀ : ℝ≥0 → ℝ) (B : ℝ≥0 → Ω → ℝ)
    (t u : ℝ≥0) (ω : Ω) : ℝ :=
  f₀ u + σ ^ 2 * (t : ℝ) * ((u : ℝ) - t / 2) + σ * (B t ω - B 0 ω)

section Model

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} (hB : IsMeasurablePathPreBrownian B μ)
  (hBc : ∀ ω, Continuous fun t ↦ B t ω) (H : ℝ≥0) (σ : ℝ) (f₀ : ℝ≥0 → ℝ)
  (hf₀ : Continuous f₀)

include hBc hf₀ in
/-- **The Ho–Lee model as an `HJMModel`**: the model `tenorVol` of the constant volatility `σ`, with
the forward curve written as `hoLeeFwd` and the drift as `σ² (u − s)`. -/
noncomputable def hoLee : HJMModel μ hB H :=
  (tenorVol hB hBc H (g := fun _ ↦ σ) (g' := fun _ ↦ 0) (fun x ↦ hasDerivAt_const x σ)
      continuous_const hf₀).copy (hoLeeFwd σ f₀ B) (fun s u _ ↦ σ ^ 2 * ((u : ℝ) - s))
    (funext₃ fun t u ω ↦ by
      change hoLeeFwd σ f₀ B t u ω = tenorVolFwd (fun _ ↦ σ) (fun _ ↦ 0) f₀ B t u ω
      simp only [hoLeeFwd, tenorVolFwd, intervalIntegral.integral_const, smul_eq_mul, zero_mul,
        intervalIntegral.integral_zero, add_zero]
      ring)
    (funext₃ fun s u _ ↦ by
      change σ ^ 2 * ((u : ℝ) - s) = σ * ∫ _ in (0 : ℝ)..((u : ℝ) - s), σ
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring)

include hBc hf₀ in
/-- **The Ho–Lee model is the model `tenorVol` of the constant volatility.** -/
theorem hoLee_eq_tenorVol :
    hoLee hB hBc H σ f₀ hf₀ = tenorVol hB hBc H (g := fun _ ↦ σ) (g' := fun _ ↦ 0)
      (fun x ↦ hasDerivAt_const x σ) continuous_const hf₀ :=
  HJMModel.copy_eq ..

/-- **The Ho–Lee model satisfies the HJM drift condition**, pointwise: for `s ≤ u`,
`α(s,u) = σ(s,u) σ*(s,u)`. -/
theorem hoLee_drift_condition {s u : ℝ≥0} (hsu : s ≤ u) (ω : Ω) :
    (hoLee hB hBc H σ f₀ hf₀).drift s u ω
      = (hoLee hB hBc H σ f₀ hf₀).vol s u ω
        * (hoLee hB hBc H σ f₀ hf₀).starVol s u ω := by
  rw [(hoLee hB hBc H σ f₀ hf₀).starVol_of_const hsu (σ := σ) fun _ _ ↦ rfl]
  change σ ^ 2 * ((u : ℝ) - s) = σ * (σ * ((u : ℝ) - s))
  ring

/-- **The drift condition in its integrated form** `α*(s,t) = ½ σ*(s,t)²`. -/
theorem hoLee_starDrift_eq (s t : ℝ≥0) (ω : Ω) :
    (hoLee hB hBc H σ f₀ hf₀).starDrift s t ω
      = (hoLee hB hBc H σ f₀ hf₀).starVol s t ω ^ 2 / 2 := by
  rw [hoLee_eq_tenorVol]
  exact tenorVol_starDrift_eq ..

private lemma measure_Ioc_sq_ne_top (t : ℝ≥0) :
    (timeMeasure.prod timeMeasure) (Ioc 0 t ×ˢ Ioc 0 t) ≠ ∞ := by
  rw [Measure.prod_prod, timeMeasure_Ioc]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

private lemma hoLee_drift_integrableOn (t : ℝ≥0) :
    IntegrableOn (fun p : ℝ≥0 × ℝ≥0 ↦ σ ^ 2 * ((p.2 : ℝ) - p.1)) (Ioc 0 t ×ˢ Ioc 0 t)
      (timeMeasure.prod timeMeasure) := by
  refine Measure.integrableOn_of_bounded (measure_Ioc_sq_ne_top t)
    (M := σ ^ 2 * t) (by fun_prop : Continuous fun p : ℝ≥0 × ℝ≥0 ↦
      σ ^ 2 * ((p.2 : ℝ) - p.1)).aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem (measurableSet_Ioc.prod measurableSet_Ioc) fun p hp ↦ ?_
  have h1 : (p.1 : ℝ) ≤ t := NNReal.coe_le_coe.2 hp.1.2
  have h2 : (p.2 : ℝ) ≤ t := NNReal.coe_le_coe.2 hp.2.2
  have h3 : (0 : ℝ) ≤ p.1 := p.1.coe_nonneg
  have h4 : (0 : ℝ) ≤ p.2 := p.2.coe_nonneg
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith [mul_nonneg (sq_nonneg σ) (sub_nonneg.2 h1),
    mul_nonneg (sq_nonneg σ) (sub_nonneg.2 h2), mul_nonneg (sq_nonneg σ) h3,
    mul_nonneg (sq_nonneg σ) h4]

include hBc hf₀ in
private lemma hoLee_measurable_stochTerm :
    Measurable fun q : ℝ≥0 × ℝ≥0 × Ω ↦
      (hoLee hB hBc H σ f₀ hf₀).stochTerm q.1 q.2.1 q.2.2 := by
  have hBu : Measurable (Function.uncurry B) :=
    measurable_uncurry_of_continuous_of_measurable hBc hB.measurable
  have hfwd : Measurable fun q : ℝ≥0 × ℝ≥0 × Ω ↦ hoLeeFwd σ f₀ B q.1 q.2.1 q.2.2 := by
    unfold hoLeeFwd
    have h1 : Measurable fun q : ℝ≥0 × ℝ≥0 × Ω ↦ B q.1 q.2.2 :=
      hBu.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
    have h2 : Measurable fun q : ℝ≥0 × ℝ≥0 × Ω ↦ B 0 q.2.2 :=
      (hB.measurable 0).comp (measurable_snd.comp measurable_snd)
    have h3 : Measurable fun q : ℝ≥0 × ℝ≥0 × Ω ↦ f₀ q.2.1 :=
      hf₀.measurable.comp (measurable_fst.comp measurable_snd)
    fun_prop
  have hdrift : Measurable fun q : ℝ≥0 × ℝ≥0 × Ω ↦ σ ^ 2 * ((q.2.1 : ℝ) - q.1) :=
    by fun_prop
  exact (hoLee hB hBc H σ f₀ hf₀).measurable_stochTerm hfwd hdrift

/-- **The initial bond price of the Ho–Lee model**: `P(0,t) = exp(−∫₀ᵗ f₀)` on every path, since
the forward curve at time `0` is `f₀`. -/
theorem hoLee_bond_zero (t : ℝ≥0) (ω : Ω) :
    (hoLee hB hBc H σ f₀ hf₀).bond 0 t ω
      = Real.exp (-∫ u in Ioc 0 t, f₀ u ∂timeMeasure) := by
  change Real.exp (-∫ u in Ioc 0 t, hoLeeFwd σ f₀ B 0 u ω ∂timeMeasure) = _
  simp [hoLeeFwd]

/-- **Ho–Lee in the HJM framework: the expected discount factor is the initial bond price.**
`𝔼[exp(−∫₀ᵗ f(s,s) ds)] = exp(−∫₀ᵗ f₀)` for `t ≤ H`, with no integrability hypothesis: the
volatility is the constant `σ` (`integral_discount_eq_of_detVol`), the drift condition holds
(`hoLee_starDrift_eq`) and the stochastic term is jointly measurable because the Brownian paths
are continuous. -/
theorem hoLee_integral_discount {t : ℝ≥0} (htH : t ≤ H) :
    ∫ ω, (hoLee hB hBc H σ f₀ hf₀).discount t ω ∂μ
      = Real.exp (-∫ u in Ioc 0 t, f₀ u ∂timeMeasure) :=
  (hoLee hB hBc H σ f₀ hf₀).integral_discount_eq_of_detVol htH
    (σ := fun _ _ ↦ σ) (hoLee_bond_zero hB hBc H σ f₀ hf₀ t)
    (ae_of_all _ fun _ ↦ hoLee_drift_integrableOn σ t) (fun _ _ _ ↦ rfl)
    (integrableOn_const (measure_Ioc_sq_ne_top t))
    (hoLee_measurable_stochTerm hB hBc H σ f₀ hf₀)
    (ae_of_all _ fun ω s _ ↦ hoLee_starDrift_eq hB hBc H σ f₀ hf₀ s t ω)

end Model

section Seam

open MathFinLib.HoLee

/-- **The initial forward curve induced by a Ho–Lee short rate**: `f₀(u) = r₀ + ∫₀ᵘ θ − σ² u²/2`,
the curve whose integral `∫₀ᵀ f₀` is the mean `M(T)` of the integrated short rate less the
convexity term `σ² T³/6`. -/
noncomputable def hoLeeCurve (θ : ℝ → ℝ) (σ r₀ : ℝ) (u : ℝ≥0) : ℝ :=
  r₀ + (∫ s in (0 : ℝ)..u, θ s) - σ ^ 2 * (u : ℝ) ^ 2 / 2

lemma continuous_hoLeeCurve {θ : ℝ → ℝ} (hθ : Continuous θ) (σ r₀ : ℝ) :
    Continuous (hoLeeCurve θ σ r₀) :=
  ((continuous_const.add ((intervalIntegral.continuous_primitive
    (fun a b ↦ hθ.intervalIntegrable a b) 0).comp NNReal.continuous_coe)).sub
    (by fun_prop))

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} (hB : IsMeasurablePathPreBrownian B μ)
  (hBc : ∀ ω, Continuous fun t ↦ B t ω) (H : ℝ≥0) {θ : ℝ → ℝ} (hθ : Continuous θ) (σ r₀ : ℝ)

private lemma integral_hoLeeCurve {θ : ℝ → ℝ} (hθ : Continuous θ) (σ r₀ T : ℝ) :
    (∫ x in (0 : ℝ)..T, r₀ + (∫ s in (0 : ℝ)..x, θ s) - σ ^ 2 * x ^ 2 / 2)
      = integratedMean θ r₀ T - σ ^ 2 * T ^ 3 / 6 := by
  have hint1 : IntervalIntegrable (fun x : ℝ ↦ r₀ + ∫ s in (0 : ℝ)..x, θ s) volume 0 T :=
    (continuous_const.add (intervalIntegral.continuous_primitive
      (fun a b ↦ hθ.intervalIntegrable a b) 0)).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun x : ℝ ↦ σ ^ 2 * x ^ 2 / 2) volume 0 T :=
    (by fun_prop : Continuous fun x : ℝ ↦ σ ^ 2 * x ^ 2 / 2).intervalIntegrable _ _
  have h2 : ∫ x in (0 : ℝ)..T, σ ^ 2 * x ^ 2 / 2 = σ ^ 2 * (T : ℝ) ^ 3 / 6 := by
    rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul, integral_pow]
    simp
    ring
  rw [intervalIntegral.integral_sub hint1 hint2, h2]
  rfl

/-- **The Ho–Lee bond at any observation time** on the induced curve. The affine coefficient
uses the drift clock restarted at `t`, and the rate loading is the remaining maturity. -/
theorem hoLee_bond_affine {t T : ℝ≥0} (ht : t ≤ T) (ω : Ω) :
    let M := hoLee hB hBc H σ (hoLeeCurve θ σ r₀) (continuous_hoLeeCurve hθ σ r₀)
    M.bond t T ω = bondA (fun s ↦ θ (t + s)) σ (T - (t : ℝ)) *
      Real.exp (-((T - (t : ℝ)) * M.shortRate t ω)) := by
  let r := hoLeeFwd σ (hoLeeCurve θ σ r₀) B t t ω
  let f := fun u : ℝ ↦ r₀ + (∫ s in (0 : ℝ)..u, θ s) - σ ^ 2 * u ^ 2 / 2 +
    σ ^ 2 * (t : ℝ) * (u - t / 2) + σ * (B t ω - B 0 ω)
  have shift (x : ℝ) : f (t + x) =
      r + (∫ s in (0 : ℝ)..x, θ (t + s)) - σ ^ 2 * x ^ 2 / 2 := by
    dsimp [f, r, hoLeeFwd, hoLeeCurve]
    rw [intervalIntegral.integral_comp_add_left, add_zero,
      ← intervalIntegral.integral_add_adjacent_intervals (hθ.intervalIntegrable 0 t)
        (hθ.intervalIntegrable t (t + x))]
    ring
  have trans := intervalIntegral.integral_comp_add_left (a := 0) (b := (T : ℝ) - t) f (t : ℝ)
  rw [add_zero, add_sub_cancel] at trans
  have hc : Continuous (fun s : ℝ ↦ θ (t + s)) := by fun_prop
  change Real.exp (-∫ u in Ioc t T, f u ∂timeMeasure) = _ * Real.exp (-(((T : ℝ) - t) * r))
  rw [ItoIntegralL2.setIntegral_timeMeasure_Ioc_eq_intervalIntegral ht f, ← trans]
  simp_rw [shift]
  rw [integral_hoLeeCurve hc, integratedMean_eq hc, bondA, ← Real.exp_add]
  congr 1
  ring

/-- **The seam with the short-rate Ho–Lee model.** For the initial curve `hoLeeCurve θ σ r₀` that
the short-rate model `dr = θ dt + σ dB` induces, the expected HJM discount factor of the Ho–Lee
HJM model is the short-rate bond price `𝔼[exp(−bondRate)]` of `HoLee.bondPrice_eq`
(`exp(−M(T) + σ² T³/6)`), where `HoLee.bondRate` is the Wiener representation of `∫₀ᵀ r`. The two
bond prices at time `0` agree. The short rates themselves agree on every path
(`hoLee_shortRate_eq_gaussRatePath`). -/
theorem hoLee_integral_discount_eq_shortRate {T : ℝ≥0} (hT : T ≤ H) :
    ∫ ω, (hoLee hB hBc H σ (hoLeeCurve θ σ r₀) (continuous_hoLeeCurve hθ σ r₀)).discount
        T ω ∂μ
      = ∫ ω, Real.exp (-(bondRate hB.toIsPreBrownianReal θ σ r₀ T ω)) ∂μ := by
  have h1 : ∫ u in Ioc 0 T, hoLeeCurve θ σ r₀ u ∂timeMeasure
      = integratedMean θ r₀ T - σ ^ 2 * (T : ℝ) ^ 3 / 6 := by
    unfold hoLeeCurve
    rw [ItoIntegralL2.setIntegral_timeMeasure_Ioc_eq_intervalIntegral (zero_le (a := T))
      (fun x ↦ r₀ + (∫ s in (0 : ℝ)..x, θ s) - σ ^ 2 * x ^ 2 / 2), NNReal.coe_zero,
      integral_hoLeeCurve hθ]
  rw [hoLee_integral_discount hB hBc H σ _ _ hT, bondPrice_eq hB.toIsPreBrownianReal θ σ r₀ T, h1]
  congr 1
  ring

end Seam

end HJM

namespace Contracts

open HJM ItoIntegralL2

variable {ι : Type*} {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} (hB : IsMeasurablePathPreBrownian B μ)
  (hBc : ∀ ω, Continuous fun t ↦ B t ω) (H : ℝ≥0) (σ : ℝ) (f₀ : ℝ≥0 → ℝ) (hf₀ : Continuous f₀)

/-- **Coupon bond in the Ho–Lee HJM model**: a fixed schedule with payment dates `tᵢ ≤ H` is worth
`∑ᵢ exp(−∫₀^{tᵢ} f₀) cᵢ`, with no pricing and no integrability hypothesis. -/
theorem value_fixedFlows_hoLee (X : ι → ℝ≥0 → Ω → ℝ) (t : ℕ → ℝ≥0) (c : ℕ → ℝ) (n : ℕ)
    (htH : ∀ i < n, t i ≤ H) :
    (fixedFlows t c n : Contract ι).value μ (hoLee hB hBc H σ f₀ hf₀).discount X
      = ∑ i ∈ Finset.range n,
          Real.exp (-∫ u in Ioc 0 (t i), f₀ u ∂timeMeasure) * c i :=
  value_fixedFlows_hjm_of_detVol (hoLee hB hBc H σ f₀ hf₀) X t c n
    (P := fun u ↦ Real.exp (-∫ v in Ioc 0 u, f₀ v ∂timeMeasure)) (σ := fun _ _ ↦ σ) htH
    (fun i _ ω ↦ hoLee_bond_zero hB hBc H σ f₀ hf₀ (t i) ω)
    (fun i _ ↦ ae_of_all _ fun _ ↦ hoLee_drift_integrableOn σ (t i)) (fun _ _ _ ↦ rfl)
    (fun i _ ↦ integrableOn_const (measure_Ioc_sq_ne_top (t i)))
    (hoLee_measurable_stochTerm hB hBc H σ f₀ hf₀)
    (fun i _ ↦ ae_of_all _ fun ω s _ ↦ hoLee_starDrift_eq hB hBc H σ f₀ hf₀ s (t i) ω)

end Contracts
end MathFinLib
