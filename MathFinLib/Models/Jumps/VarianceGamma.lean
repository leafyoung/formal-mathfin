/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Contracts.Instruments.Options
public import MathFinLib.Models.BlackScholes.Formula
public import MathFinLib.Pricing.OneDateMarket
public import MathFinLib.Probability.Laws.GammaPoissonMixturePgf

/-!
# The variance-gamma call as a gamma mixture of Black-Scholes prices

The variance-gamma model of Madan, Carr and Chang: the log return over a horizon `T` is
`rT + ωT + θG + σ√G·Z`, where the clock `G ~ Gamma(T/ν, 1/ν)` (shape `T/ν`, rate `1/ν`,
so `E G = T` and `Var G = νT`), `Z` is standard Gaussian independent of `G`, and
`ω = log(1 − θν − σ²ν/2)/ν` is the compensator that keeps the expected return at the
risk-free rate under the condition `θν + σ²ν/2 < 1`. Conditional on the clock value `g`,
the terminal price is lognormal, so the European call is a gamma mixture of Black-Scholes
prices, as Merton's call is a Poisson mixture of them.

## Main definitions

* `vgOmega θ σ ν`: the compensator rate `log(1 − θν − σ²ν/2)/ν`.
* `vgClock T ν`: the gamma clock `Gamma(T/ν, 1/ν)` as a measure.
* `vgLogReturn r ω θ σ T g z`: the total log return `rT + ωT + θg + σ√g·z`.
* `vgLogReturnLaw r ω θ σ T ν`: its law, the pushforward of the joint clock-Gaussian law.
* `vgSpot S₀ ω θ σ T g`: the conditional spot `S₀ e^{ωT + θg + σ²g/2}`.
* `VarianceGamma.market S₀ r ω θ σ T ν`: the one-date market of the log return.
* `vgCallPrice S₀ K r ω θ σ T ν`: the European call in that market under its reference law.

## Main results

* `integral_exp_vgInner_gaussian`: conditional on the clock value `g ≥ 0`, the exponential
  moment of the Gaussian part is the Black-Scholes forward factor `e^{(θ + σ²/2)g}`.
* `integral_exp_vgJoint`: the exponential moment of `X = θG + σ√G·Z` over the joint law is
  `(1/(1 − θν − σ²ν/2))^{T/ν}` — the gamma moment-generating function at `θ + σ²/2`.
* `integral_exp_vgLogReturnLaw`: the compensator identity `E[e^{rT + ωT + X}] = e^{rT}`.
* `isPricingMeasure_vgMarket`: under the compensator condition the reference law prices the
  one-date variance-gamma market.
* `integral_vgTerminal`: `E[S_T] = S₀e^{rT}` — the expected terminal price is the risk-free
  growth of the spot.
* `vgCallPrice_eq_mixture`: the call value is the expectation over the clock of the
  Black-Scholes price at rate `r` and maturity `T`, at the conditional spot
  `S₀ e^{ωT + θg + σ²g/2}` and conditional volatility `σ√(g/T)` — the total variance over
  the horizon is `σ²g`, and the maturity stays `T` because the formula discounts over it.

The clock value `g = 0` (and `g < 0`) has gamma-measure zero, so the conditional
Black-Scholes parameters are positive where the integrals read them: the mixture identities
hold against the clock measure. The conditional parameters at `g = 0`, the compensator rate
at `θν + σ²ν/2 ≥ 1` (where the logarithm's argument is nonpositive) and the log-return
function's `√g` at `g < 0` are junk values that no theorem reads.

## References

* [D. B. Madan, P. P. Carr, E. C. Chang, *The variance gamma process and option
  pricing*][MadanCarrChang1998], §2 for the model and the compensator; the European call as
  an integral of Black-Scholes prices over the gamma density. The printed forms of this
  module were verified against the open survey [ShenoyKempthorne2025] (the geometric
  process with `ω(t) = (t/ν)log(1 − νθ − νσ²/2)` and the conditional Gaussian form
  `X(t; θ, σ | γt = g) = θg + σW_g`), since the primary is paywalled here.
* [R. C. Merton, *Option pricing when underlying stock returns are discontinuous*][Merton1976],
  the Poisson-mixture template this module parallels.

## Tags

variance gamma, gamma time-change, subordinated Brownian motion, mixture of Black-Scholes
prices, European call, MSC 91G20, MSC 60G51, JEL G13
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Real
open scoped NNReal ENNReal

/-- The variance-gamma compensator rate: with clock rate `ν > 0`, drift `θ` and volatility
`σ`, the drift correction `ω = log(1 − θν − σ²ν/2)/ν` that keeps the expected return of the
compounded terminal price at the risk-free rate. Well defined (and nonpositive) under
`θν + σ²ν/2 < 1`; the value at `θν + σ²ν/2 ≥ 1` is junk (`Real.log` of a nonpositive
number). -/
noncomputable def vgOmega (θ σ ν : ℝ) : ℝ :=
  Real.log (1 - θ * ν - σ ^ 2 * ν / 2) / ν

/-- The variance-gamma clock over a horizon `T`: the gamma law of shape `T/ν` and rate
`1/ν`, so the expected clock value is `T` and its variance is `νT`. A probability measure
only for `0 < T` and `0 < ν`; other parameters give junk. -/
noncomputable def vgClock (T ν : ℝ) : Measure ℝ :=
  gammaMeasure (T / ν) (1 / ν)

/-- The variance-gamma total log return over a horizon `T` at rate `r`, compensator rate
`ω`, drift `θ` and volatility `σ`, at clock value `g` and standard-Gaussian sample `z`:
`rT + ωT + θg + σ√g·z`. The terminal price is `S₀ exp` of this. `√g` vanishes at `g < 0`,
which the clock never visits almost surely. -/
noncomputable def vgLogReturn (r ω θ σ T g z : ℝ) : ℝ :=
  r * T + ω * T + θ * g + σ * Real.sqrt g * z

/-- The joint law of the clock `G` and the standard Gaussian driver `Z`: the product of the
gamma clock and the standard normal law. A probability measure for `0 < T`, `0 < ν`. -/
noncomputable def vgJoint (T ν : ℝ) : Measure (ℝ × ℝ) :=
  (vgClock T ν).prod (gaussianReal 0 1)

/-- The law of the variance-gamma total log return: the pushforward of the joint
clock-Gaussian law under `vgLogReturn`. A probability measure for `0 < T`, `0 < ν`. -/
noncomputable def vgLogReturnLaw (r ω θ σ T ν : ℝ) : Measure ℝ :=
  (vgJoint T ν).map (fun p : ℝ × ℝ ↦ vgLogReturn r ω θ σ T p.1 p.2)

/-- The variance-gamma conditional spot at clock value `g`: the Black-Scholes spot that
makes the conditional terminal price lognormal, `S₀ e^{ωT + θg + σ²g/2}`. Positive
whenever `S₀ > 0`. -/
noncomputable def vgSpot (S_0 ω θ σ T g : ℝ) : ℝ :=
  S_0 * rexp (ω * T + θ * g + σ ^ 2 * g / 2)

/-- The conditional variance of the log return given the clock value is `σ²g`, so at the
maturity `T` the conditional Black-Scholes volatility per unit time is `σ√(g/T)`: the total
volatility over the horizon is `σ√g`. -/
noncomputable def vgCondVol (σ T g : ℝ) : ℝ :=
  σ * Real.sqrt (g / T)

/-- The one-date variance-gamma market: its sample space is the line of log returns with
the variance-gamma log-return law as reference measure, the asset is quoted at `S₀ e^{rt}`
before `T` and is `S₀ e^y` at `T`, and the numéraire is the money market `e^{rt}`. -/
noncomputable def VarianceGamma.market (S_0 r ω θ σ T ν : ℝ) : Market Unit ℝ :=
  Market.oneDate (vgLogReturnLaw r ω θ σ T ν) (X := fun y ↦ S_0 * rexp y)
    (by fun_prop : Measurable fun y : ℝ ↦ S_0 * rexp y) S_0 r T.toNNReal

/-- The European call in the one-date variance-gamma market, valued under its reference
law. The reference-law valuation is an arbitrage-free price when the law prices the
market, which holds under the compensator condition `θν + σ²ν/2 < 1`
(`isPricingMeasure_vgMarket`). -/
noncomputable def vgCallPrice (S_0 K r ω θ σ T ν : ℝ) : ℝ :=
  let M := VarianceGamma.market S_0 r ω θ σ T ν
  M.price M.P (MathFinLib.Contracts.europeanCall K T.toNNReal)

/-- The variance-gamma log return, viewed as a function of the joint sample. -/
lemma measurable_vgLogReturn (r ω θ σ T : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ vgLogReturn r ω θ σ T p.1 p.2) :=
  (by unfold vgLogReturn; fun_prop :
    Continuous fun p : ℝ × ℝ ↦ vgLogReturn r ω θ σ T p.1 p.2).measurable

/-- Conditional on the clock value `g ≥ 0`, the exponential moment of the Gaussian part of
the log return is the Black-Scholes forward factor: `∫ z, e^{θg + σ√g·z} ∂N(0,1)
= e^{(θ + σ²/2)g}` — the Gaussian moment-generating function at `σ√g` with the square
resolved against `g ≥ 0`. -/
private theorem integral_exp_vgInner_gaussian (θ σ g : ℝ) (hg : 0 ≤ g) :
    ∫ z, rexp (θ * g + σ * Real.sqrt g * z) ∂(gaussianReal 0 1) = rexp ((θ + σ ^ 2 / 2) * g) := by
  have hsq : (σ * Real.sqrt g) ^ 2 = σ ^ 2 * g := by
    rw [mul_pow, Real.sq_sqrt hg]
  have step1 : ∫ z, rexp (θ * g + σ * Real.sqrt g * z) ∂(gaussianReal 0 1)
      = rexp (θ * g) * ∫ z, rexp ((σ * Real.sqrt g) * z) ∂(gaussianReal 0 1) := by
    rw [← integral_const_mul (r := rexp (θ * g)) (f := fun z ↦ rexp ((σ * Real.sqrt g) * z))]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    exact Real.exp_add _ _
  have step2 : ∫ z, rexp ((σ * Real.sqrt g) * z) ∂(gaussianReal 0 1)
      = rexp ((σ * Real.sqrt g) ^ 2 / 2) := by
    have h2 := congrFun (mgf_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0))) (σ * Real.sqrt g)
    simp only [mgf, id_eq] at h2
    rw [h2]
    simp
  rw [step1, step2, hsq, ← Real.exp_add]
  congr 1
  ring

/-- The clock is almost surely nonnegative: the gamma density vanishes on the negative
half-line. -/
private theorem ae_vgClock_nonneg (T ν : ℝ) :
    ∀ᵐ g ∂(vgClock T ν), 0 ≤ g := by
  have hmeasf : Measurable (gammaPDF (T / ν) (1 / ν)) :=
    (measurable_gammaPDFReal _ _).ennreal_ofReal
  rw [vgClock, gammaMeasure, ae_withDensity_iff hmeasf]
  refine ae_of_all _ fun g hg ↦ not_lt.1 fun hneg ↦ hg ?_
  rw [gammaPDF_of_neg hneg]

/-- Zero has clock-measure zero: the clock integrates its density over a volume-zero
singleton. -/
private theorem vgClock_singleton_zero (T ν : ℝ) :
    (vgClock T ν) {0} = 0 := by
  rw [vgClock, gammaMeasure, withDensity_apply _ (measurableSet_singleton 0),
    lintegral_singleton' (f := gammaPDF (T / ν) (1 / ν))
      (show Measurable (gammaPDF (T / ν) (1 / ν)) from
        (measurable_gammaPDFReal _ _).ennreal_ofReal) 0,
    Real.volume_singleton]
  simp

/-- The clock is almost surely strictly positive. -/
private theorem ae_vgClock_pos (T ν : ℝ) :
    ∀ᵐ g ∂(vgClock T ν), 0 < g := by
  have hnonzero : ∀ᵐ g ∂(vgClock T ν), g ≠ 0 := by
    rw [MeasureTheory.ae_iff, show {g : ℝ | ¬g ≠ 0} = {0} from by ext g; simp,
      vgClock_singleton_zero T ν]
  filter_upwards [ae_vgClock_nonneg T ν, hnonzero] with g h1 h2
  exact lt_of_le_of_ne h1 (Ne.symm h2)

/-- The gamma-mgf rate condition `s < 1/ν` is the model's compensator condition
`θν + σ²ν/2 < 1` at `s = θ + σ²/2`. -/
private theorem lt_one_div_of_compensator {θ σ ν : ℝ} (hν : 0 < ν)
    (h : θ * ν + σ ^ 2 * ν / 2 < 1) : θ + σ ^ 2 / 2 < 1 / ν := by
  field_simp
  linarith

/-- The exponential of the zero-rate part of the variance-gamma log return is integrable
over the joint clock-Gaussian law. -/
private theorem integrable_exp_vgJoint (θ σ ν T : ℝ) (hν : 0 < ν) (hT : 0 < T)
    (h : θ * ν + σ ^ 2 * ν / 2 < 1) :
    Integrable (fun p : ℝ × ℝ ↦ rexp (θ * p.1 + σ * Real.sqrt p.1 * p.2)) (vgJoint T ν) := by
  have hprobI : IsProbabilityMeasure (vgClock T ν) :=
    isProbabilityMeasure_gammaMeasure (a := T / ν) (r := 1 / ν) (by positivity) (by positivity)
  have hne : NeZero (vgClock T ν) := ⟨by
    intro hh
    have h1 := hprobI.measure_univ
    rw [hh] at h1
    exact absurd h1 (by simp)⟩
  have hsfin : SFinite (vgClock T ν) := by
    simp only [vgClock, gammaMeasure]
    infer_instance
  have hmeas : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ rexp (θ * p.1 + σ * Real.sqrt p.1 * p.2))
      ((vgClock T ν).prod (gaussianReal 0 1)) :=
    (by fun_prop : Measurable fun p : ℝ × ℝ ↦ θ * p.1 + σ * Real.sqrt p.1 * p.2)
      |>.exp.aestronglyMeasurable
  have hintg : Integrable (fun g ↦ rexp ((θ + σ ^ 2 / 2) * g)) (vgClock T ν) := by
    refine (mgf_pos_iff (X := id) (μ := vgClock T ν) (t := θ + σ ^ 2 / 2)).mp ?_
    simp only [vgClock]
    rw [GammaPoissonMixturePgf.mgf_id_gammaMeasure (a := T / ν) (r := 1 / ν) (by positivity)
      (by positivity) (lt_one_div_of_compensator hν h)]
    exact Real.rpow_pos_of_pos
      (div_pos (by positivity) (by linarith [lt_one_div_of_compensator hν h])) _
  have hnorm : (fun g ↦ ∫ z, ‖rexp (θ * g + σ * Real.sqrt g * z)‖ ∂(gaussianReal 0 1))
      =ᵐ[vgClock T ν] (fun g ↦ rexp ((θ + σ ^ 2 / 2) * g)) := by
    filter_upwards [ae_vgClock_nonneg T ν] with g hg
    have heq : ∀ z : ℝ, ‖rexp (θ * g + σ * Real.sqrt g * z)‖
        = rexp (θ * g + σ * Real.sqrt g * z) := fun z ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rw [integral_congr_ae (Filter.Eventually.of_forall heq),
      integral_exp_vgInner_gaussian θ σ g hg]
  simp only [vgJoint]
  rw [integrable_prod_iff hmeas]
  have hnorm' : ∀ᵐ g ∂(vgClock T ν), ‖rexp ((θ + σ ^ 2 / 2) * g)‖
      = ‖∫ z, ‖rexp (θ * g + σ * Real.sqrt g * z)‖ ∂(gaussianReal 0 1)‖ := by
    filter_upwards [hnorm] with g hg
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), hg, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
  have houter : Integrable
      (fun g ↦ ∫ z, ‖rexp (θ * g + σ * Real.sqrt g * z)‖ ∂(gaussianReal 0 1)) (vgClock T ν) := by
    have hout : AEStronglyMeasurable
        (fun g : ℝ ↦ ∫ y, ‖rexp (θ * (g, y).1 + σ * Real.sqrt (g, y).1 * (g, y).2)‖
          ∂(gaussianReal 0 1)) (vgClock T ν) :=
      hmeas.norm.integral_prod_right' (E := ℝ) (μ := vgClock T ν) (ν := gaussianReal 0 1)
    exact hintg.congr' hout hnorm'
  refine ⟨Filter.Eventually.of_forall fun g ↦ ?_, houter⟩
  refine Integrable.congr'
    ((integrable_exp_mul_gaussianReal (t := σ * Real.sqrt g)).const_mul (rexp (θ * g)))
    ((by fun_prop : Measurable fun z : ℝ ↦ θ * g + σ * Real.sqrt g * z)
      |>.exp.aestronglyMeasurable) ?_
  refine Filter.Eventually.of_forall fun z ↦ ?_
  show ‖rexp (θ * g) * rexp ((σ * Real.sqrt g) * z)‖
    = ‖rexp (θ * g + σ * Real.sqrt g * z)‖
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
    abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _), Real.exp_add]

/-- The exponential moment of the zero-rate part `X = θG + σ√G·Z` over the joint
clock-Gaussian law is the gamma moment-generating function at `θ + σ²/2`:
`E[e^X] = (1 / (1 − θν − σ²ν/2))^{T/ν}`. -/
private theorem integral_exp_vgJoint (θ σ ν T : ℝ) (hν : 0 < ν) (hT : 0 < T)
    (h : θ * ν + σ ^ 2 * ν / 2 < 1) :
    ∫ p, rexp (θ * p.1 + σ * Real.sqrt p.1 * p.2) ∂(vgJoint T ν)
      = (1 / (1 - θ * ν - σ ^ 2 * ν / 2)) ^ (T / ν) := by
  have hsfin : SFinite (vgClock T ν) := by
    simp only [vgClock, gammaMeasure]
    infer_instance
  have hprod : ∫ p, rexp (θ * p.1 + σ * Real.sqrt p.1 * p.2)
        ∂((vgClock T ν).prod (gaussianReal 0 1))
      = ∫ g, ∫ z, rexp (θ * g + σ * Real.sqrt g * z) ∂(gaussianReal 0 1)
        ∂(vgClock T ν) :=
    MeasureTheory.integral_prod _ (integrable_exp_vgJoint θ σ ν T hν hT h)
  simp only [vgJoint]
  rw [hprod]
  have hiter : (fun g : ℝ ↦ ∫ z, rexp (θ * g + σ * Real.sqrt g * z) ∂(gaussianReal 0 1))
      =ᵐ[vgClock T ν] (fun g : ℝ ↦ rexp ((θ + σ ^ 2 / 2) * g)) := by
    filter_upwards [ae_vgClock_nonneg T ν] with g hg
    exact integral_exp_vgInner_gaussian θ σ g hg
  rw [MeasureTheory.integral_congr_ae hiter]
  -- the iterated integral reads e^{(θ+σ²/2)g} against the clock; the value is the mgf
  have hval : ∫ g, rexp ((θ + σ ^ 2 / 2) * g) ∂(vgClock T ν)
      = (1 / (1 - θ * ν - σ ^ 2 * ν / 2)) ^ (T / ν) := by
    rw [show (∫ g, rexp ((θ + σ ^ 2 / 2) * g) ∂(vgClock T ν))
        = mgf id (vgClock T ν) (θ + σ ^ 2 / 2) from rfl,
      show (mgf id (vgClock T ν) (θ + σ ^ 2 / 2))
        = mgf id (gammaMeasure (T / ν) (1 / ν)) (θ + σ ^ 2 / 2) from rfl,
      GammaPoissonMixturePgf.mgf_id_gammaMeasure (a := T / ν) (r := 1 / ν) (by positivity)
        (by positivity) (lt_one_div_of_compensator hν h)]
    have hνpos : (0 : ℝ) < ν := hν
    congr 1
    field_simp
    ring
  rw [hval]

/-- The variance-gamma log-return law is a probability measure for `0 < T`, `0 < ν`. -/
private theorem isProbabilityMeasure_vgLogReturnLaw (r ω θ σ T ν : ℝ) (hν : 0 < ν) (hT : 0 < T) :
    IsProbabilityMeasure (vgLogReturnLaw r ω θ σ T ν) := by
  rw [vgLogReturnLaw]
  have hclock : IsProbabilityMeasure (vgClock T ν) :=
    isProbabilityMeasure_gammaMeasure (a := T / ν) (r := 1 / ν) (by positivity) (by positivity)
  have hjoint : IsProbabilityMeasure ((vgClock T ν).prod (gaussianReal 0 1)) :=
    inferInstanceAs (IsProbabilityMeasure ((vgClock T ν).prod (gaussianReal 0 1)))
  exact (Measure.isProbabilityMeasure_map_iff
    (μ := (vgClock T ν).prod (gaussianReal 0 1))
    (f := fun p : ℝ × ℝ ↦ vgLogReturn r ω θ σ T p.1 p.2)
    (measurable_vgLogReturn r ω θ σ T).aemeasurable).mpr hjoint

/-- The compensator rate exponentiates to the reciprocal of the gamma moment-generating
function value: `e^{ωT} = (1 − θν − σ²ν/2)^{T/ν}`. -/
private theorem exp_vgOmega_mul_T (θ σ ν T : ℝ) (h : θ * ν + σ ^ 2 * ν / 2 < 1) :
    rexp (vgOmega θ σ ν * T) = (1 - θ * ν - σ ^ 2 * ν / 2) ^ (T / ν) := by
  have hc : 0 < 1 - θ * ν - σ ^ 2 * ν / 2 := by linarith
  rw [vgOmega, show (Real.log (1 - θ * ν - σ ^ 2 * ν / 2) / ν) * T
      = Real.log (1 - θ * ν - σ ^ 2 * ν / 2) * (T / ν) from by ring,
    Real.exp_mul, Real.exp_log hc]

/-- **The variance-gamma compensator identity**: under the compensator condition
`θν + σ²ν/2 < 1`, the exponential of the total log return has mean the risk-free growth,
`E[e^{rT + ωT + X}] = e^{rT}`: the integral of `e^y` under the variance-gamma log-return
law is `e^{rT}`. -/
theorem integral_exp_vgLogReturnLaw (r θ σ ν T : ℝ) (hν : 0 < ν) (hT : 0 < T)
    (h : θ * ν + σ ^ 2 * ν / 2 < 1) :
    ∫ y, rexp y ∂(vgLogReturnLaw r (vgOmega θ σ ν) θ σ T ν) = rexp (r * T) := by
  have hmap : ∫ y, rexp y ∂(vgLogReturnLaw r (vgOmega θ σ ν) θ σ T ν)
      = ∫ p, rexp (vgLogReturn r (vgOmega θ σ ν) θ σ T p.1 p.2) ∂(vgJoint T ν) :=
    MeasureTheory.integral_map
      (measurable_vgLogReturn r (vgOmega θ σ ν) θ σ T).aemeasurable
      ((by fun_prop : Measurable rexp).aestronglyMeasurable)
  have hsplit : ∫ p, rexp (vgLogReturn r (vgOmega θ σ ν) θ σ T p.1 p.2) ∂(vgJoint T ν)
      = rexp (r * T + vgOmega θ σ ν * T)
        * ∫ p, rexp (θ * p.1 + σ * Real.sqrt p.1 * p.2) ∂(vgJoint T ν) := by
    rw [← integral_const_mul (r := rexp (r * T + vgOmega θ σ ν * T))]
    refine MeasureTheory.integral_congr_ae
      (Filter.Eventually.of_forall fun p ↦ ?_)
    have hadd : r * T + vgOmega θ σ ν * T + θ * p.1 + σ * Real.sqrt p.1 * p.2
        = (r * T + vgOmega θ σ ν * T) + (θ * p.1 + σ * Real.sqrt p.1 * p.2) := by ring
    show rexp (r * T + vgOmega θ σ ν * T + θ * p.1 + σ * Real.sqrt p.1 * p.2)
        = rexp (r * T + vgOmega θ σ ν * T) * rexp (θ * p.1 + σ * Real.sqrt p.1 * p.2)
    rw [hadd, Real.exp_add]
  have hc : 0 < 1 - θ * ν - σ ^ 2 * ν / 2 := by linarith
  rw [hmap, hsplit, Real.exp_add, exp_vgOmega_mul_T θ σ ν T h,
    integral_exp_vgJoint θ σ ν T hν hT h, one_div, Real.inv_rpow hc.le (T / ν),
    mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos hc _).ne', mul_one]

/-- The exponential of the identity is integrable under the variance-gamma log-return
law. -/
private theorem integrable_exp_vgLogReturnLaw (r θ σ ν T : ℝ) (hν : 0 < ν) (hT : 0 < T)
    (h : θ * ν + σ ^ 2 * ν / 2 < 1) :
    Integrable rexp (vgLogReturnLaw r (vgOmega θ σ ν) θ σ T ν) := by
  have hprob : IsProbabilityMeasure (vgLogReturnLaw r (vgOmega θ σ ν) θ σ T ν) :=
    isProbabilityMeasure_vgLogReturnLaw r (vgOmega θ σ ν) θ σ T ν hν hT
  have hne : NeZero (vgLogReturnLaw r (vgOmega θ σ ν) θ σ T ν) := ⟨fun hh => by
    rw [hh] at hprob
    exact absurd hprob.measure_univ (by simp)⟩
  have hcongr : (fun y : ℝ ↦ rexp (1 * id y))
      =ᵐ[vgLogReturnLaw r (vgOmega θ σ ν) θ σ T ν] (fun y : ℝ ↦ rexp y) :=
    Filter.Eventually.of_forall fun y ↦ by simp only [one_mul, id_eq]
  have hval : mgf id (vgLogReturnLaw r (vgOmega θ σ ν) θ σ T ν) 1 = rexp (r * T) := by
    rw [show (mgf id (vgLogReturnLaw r (vgOmega θ σ ν) θ σ T ν) 1)
        = ∫ y, rexp (1 * id y) ∂(vgLogReturnLaw r (vgOmega θ σ ν) θ σ T ν) from rfl,
      MeasureTheory.integral_congr_ae hcongr]
    exact integral_exp_vgLogReturnLaw r θ σ ν T hν hT h
  refine (mgf_pos_iff (X := id) (μ := vgLogReturnLaw r (vgOmega θ σ ν) θ σ T ν) (t := 1)).mp
    (by rw [hval]; positivity) |>.congr'
      ((by fun_prop : Measurable rexp).aestronglyMeasurable) ?_
  refine Filter.Eventually.of_forall fun y ↦ ?_
  show ‖rexp (1 * y)‖ = ‖rexp y‖
  rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul]

/-- The expected variance-gamma terminal price is the risk-free growth of the spot:
`E[S_T] = S₀ e^{rT}`. -/
theorem integral_vgTerminal (S_0 r θ σ ν T : ℝ) (hν : 0 < ν) (hT : 0 < T)
    (h : θ * ν + σ ^ 2 * ν / 2 < 1) :
    ∫ y, S_0 * rexp y ∂(vgLogReturnLaw r (vgOmega θ σ ν) θ σ T ν) = S_0 * rexp (r * T) := by
  rw [integral_const_mul, integral_exp_vgLogReturnLaw r θ σ ν T hν hT h]

/-- Under the compensator condition the reference law of the one-date variance-gamma
market is a pricing measure: the market statement that the compensator identity buys. -/
theorem isPricingMeasure_vgMarket (S_0 r θ σ ν T : ℝ) (hν : 0 < ν)
    (hT : 0 < T) (h : θ * ν + σ ^ 2 * ν / 2 < 1) :
    (VarianceGamma.market S_0 r (vgOmega θ σ ν) θ σ T ν).IsPricingMeasure T.toNNReal
      (vgLogReturnLaw r (vgOmega θ σ ν) θ σ T ν) := by
  have hlaw : IsProbabilityMeasure (vgLogReturnLaw r (vgOmega θ σ ν) θ σ T ν) :=
    isProbabilityMeasure_vgLogReturnLaw r (vgOmega θ σ ν) θ σ T ν hν hT
  have hTnn : 0 < T.toNNReal := by simpa using hT
  have hcoe : (T.toNNReal : ℝ) = T := Real.coe_toNNReal _ hT.le
  simp only [VarianceGamma.market]
  refine Market.isPricingMeasure_oneDate Measure.absolutelyContinuous_rfl Measure.absolutelyContinuous_rfl
    ((integrable_exp_vgLogReturnLaw r θ σ ν T hν hT h).const_mul S_0) ?_
  rw [integral_const_mul, integral_exp_vgLogReturnLaw r θ σ ν T hν hT h, hcoe]

/-- The conditional Black-Scholes terminal price at the variance-gamma conditional spot and
volatility reproduces the variance-gamma terminal price at the clock value `g`. -/
private theorem bsTerminal_eq_vgTerminal (S_0 r ω θ σ T g z : ℝ) (hσ : 0 < σ) (hT : 0 < T)
    (hg : 0 < g) :
    bsTerminal (vgSpot S_0 ω θ σ T g) r (vgCondVol σ T g) T z
      = S_0 * rexp (r * T + ω * T + θ * g + σ * Real.sqrt g * z) := by
  unfold bsTerminal vgSpot vgCondVol
  rw [mul_assoc, ← Real.exp_add]
  have hexp : Real.exp ((ω * T + θ * g + σ ^ 2 * g / 2)
        + ((r - (σ * Real.sqrt (g / T)) ^ 2 / 2) * T
          + σ * Real.sqrt (g / T) * Real.sqrt T * z))
      = Real.exp (r * T + ω * T + θ * g + σ * Real.sqrt g * z) := by
    rw [mul_pow, Real.sq_sqrt (by positivity), sub_mul, div_mul_eq_mul_div,
      mul_assoc σ (Real.sqrt (g / T)) (Real.sqrt T),
      show Real.sqrt (g / T) * Real.sqrt T = Real.sqrt g from by
        rw [← Real.sqrt_mul (by positivity), div_mul_cancel₀ g hT.ne'],
      show σ ^ 2 * (g / T) * T = σ ^ 2 * g from by rw [mul_assoc, div_mul_cancel₀ g hT.ne']]
    congr 1
    ring
  rw [hexp]

/-- **The variance-gamma call price is a gamma mixture of Black-Scholes prices**: the value
of the European call in the one-date variance-gamma market under its reference law is the
expectation over the clock of the Black-Scholes price at rate `r` and maturity `T`, at the
conditional spot `S₀ e^{ωT + θg + σ²g/2}` and the conditional volatility `σ√(g/T)` — the
total variance over the horizon is `σ²g`, and the maturity stays `T` because the formula
discounts over it. -/
theorem vgCallPrice_eq_mixture (S_0 K r ω θ σ ν T : ℝ) (hS_0 : 0 < S_0) (hK : 0 < K)
    (hσ : 0 < σ) (hν : 0 < ν) (hT : 0 < T) (h : θ * ν + σ ^ 2 * ν / 2 < 1) :
    vgCallPrice S_0 K r ω θ σ T ν
      = ∫ g, bsCallFormula K r (vgCondVol σ T g) (vgSpot S_0 ω θ σ T g) T ∂(vgClock T ν) := by
  have hsfin : SFinite (vgClock T ν) := by
    simp only [vgClock, gammaMeasure]
    infer_instance
  have hcoe : (T.toNNReal : ℝ) = T := Real.coe_toNNReal _ hT.le
  have hpaymeas : Measurable
      fun y : ℝ ↦ rexp (-(r * T)) * max (S_0 * rexp y - K) 0 := by
    fun_prop
  have hpayint : Integrable
      (fun p : ℝ × ℝ ↦ rexp (-(r * T)) * max (S_0 * rexp (vgLogReturn r ω θ σ T p.1 p.2) - K) 0)
      ((vgClock T ν).prod (gaussianReal 0 1)) := by
    have hdom := Integrable.const_mul (integrable_exp_vgJoint θ σ ν T hν hT h)
      (S_0 * rexp (ω * T))
    refine hdom.mono'
      ((hpaymeas.comp (measurable_vgLogReturn r ω θ σ T)).aestronglyMeasurable) ?_
    refine Filter.Eventually.of_forall fun p ↦ ?_
    have hnonneg : 0 ≤ S_0 * rexp (vgLogReturn r ω θ σ T p.1 p.2) :=
      mul_nonneg hS_0.le (Real.exp_nonneg _)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (le_max_right _ _)]
    refine le_trans
      (mul_le_mul_of_nonneg_left (max_le (by linarith [hK, hnonneg]) hnonneg)
        (Real.exp_pos _).le) ?_
    rw [mul_left_comm, ← Real.exp_add]
    simp only [vgLogReturn]
    rw [show (-(r * T) + (r * T + ω * T + θ * p.1 + σ * Real.sqrt p.1 * p.2))
        = ω * T + (θ * p.1 + σ * Real.sqrt p.1 * p.2) from by ring,
      Real.exp_add]
    simp only [mul_assoc]
    exact le_rfl
  have hprod : ∫ p, rexp (-(r * T)) * max (S_0 * rexp (vgLogReturn r ω θ σ T p.1 p.2) - K) 0
        ∂((vgClock T ν).prod (gaussianReal 0 1))
      = ∫ g, ∫ z, rexp (-(r * T)) * max (S_0 * rexp (vgLogReturn r ω θ σ T g z) - K) 0
          ∂(gaussianReal 0 1) ∂(vgClock T ν) :=
    MeasureTheory.integral_prod _ hpayint
  have hinner : (fun g : ℝ ↦ ∫ z, rexp (-(r * T))
          * max (S_0 * rexp (vgLogReturn r ω θ σ T g z) - K) 0 ∂(gaussianReal 0 1))
      =ᵐ[vgClock T ν]
      (fun g : ℝ ↦ bsCallFormula K r (vgCondVol σ T g) (vgSpot S_0 ω θ σ T g) T) := by
    filter_upwards [ae_vgClock_pos T ν] with g hg
    have hpt : ∀ z : ℝ, rexp (-(r * T)) * max (S_0 * rexp (vgLogReturn r ω θ σ T g z) - K) 0
        = rexp (-(r * T)) * max
            (bsTerminal (vgSpot S_0 ω θ σ T g) r (vgCondVol σ T g) T (id z) - K) 0 := by
      intro z
      simp only [vgLogReturn, id_eq]
      rw [bsTerminal_eq_vgTerminal S_0 r ω θ σ T g z hσ hT hg]
    rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt),
      show (-(r * T)) = -r * T from by ring]
    exact integral_bsCall_payoff_eq_bsCallFormula
      (Q := gaussianReal 0 1) (S_0 := vgSpot S_0 ω θ σ T g) (K := K) (r := r)
      (σ := vgCondVol σ T g) (T := T)
      ⟨⟨mul_pos hS_0 (Real.exp_pos _), mul_pos hσ (Real.sqrt_pos.2 (by positivity)), hT,
        HasLaw.id⟩, hK⟩
  simp only [vgCallPrice, VarianceGamma.market]
  rw [Market.price_europeanCall_oneDate, hcoe,
    show (-r * T) = -(r * T) from by ring]
  simp only [Market.oneDate, vgLogReturnLaw]
  rw [MeasureTheory.integral_map (measurable_vgLogReturn r ω θ σ T).aemeasurable
    hpaymeas.aestronglyMeasurable]
  simp only [vgJoint]
  rw [hprod]
  rw [MeasureTheory.integral_congr_ae hinner]

end MathFinLib
