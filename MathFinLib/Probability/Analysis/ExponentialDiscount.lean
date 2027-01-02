/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, Yang Ye
-/
module

public import MathFinLib.Init
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.LinearCombination

/-!
# The exponential-discount / cumulative-rate principle

One structural identity covers the first four rows below; the Vasicek rate in the
last row only contains such a factor:

  *quantity*  =  `exp(−H(t))`,        where `H(t) = ∫₀^t rate(u) du`.

The instances:

| object | rate `r(u)` | quantity |
|---|---|---|
| Zero-coupon bond | risk-free rate `r` | `P(t) = exp(−r·(T−t))` |
| Hazard credit | hazard intensity `h` | `S(t) = exp(−h·(T−t))` |
| Survival w/ curve | hazard function `h(u)` | `S(t) = exp(−∫₀^t h(u) du)`  (`HazardCurve`) |
| Force of mortality | force `μ(u)` | survival = `exp(−∫₀^t μ(u) du)` (`Mortality`) |
| Vasicek deterministic | drift toward `θ` | `r(t) = θ + (r₀−θ)·exp(−κt)` (no integral) |

## The dual identity: rate as negative-log-derivative

Given a *quantity* `Q(t) = exp(−H(t))`, the rate can be *recovered*:

  `−d/dt log Q(t) = d/dt H(t) = rate(t)`.

This is the conceptual content of every "rate from term-structure" formula:

* **Forward rate from spot rate**: `f(T) = −d/dT log P(T)` where
  `P(T) = exp(−T · R(T))`. (`ForwardRate.lean`)
* **Force of mortality from survival**: `μ(t) = −d/dt log S(t)`. (`Mortality.lean`)
* **Hazard intensity from survival**: `h(t) = −d/dt log S(t)`. (`HazardCurve.lean`)

The proof is one step: `log(exp(x)) = x` (Mathlib `Real.log_exp`). The
derivative-of-`H` hypothesis carries through unchanged. We record this
identity as `rate_eq_neg_log_deriv` below.

## Main definitions

* `constantRateFactor`: `exp(−r (T − t))`, the flat-rate discount factor and the flat-hazard
  survival probability.
* `cumulativeIntensity`: the cumulative `∫₀ᵗ r(u) du` of a rate `r : ℝ → ℝ`.
* `survivalFromIntensity`: `S(t) = exp(−∫₀ᵗ r(u) du)`, the survival (or discount) factor of a
  rate.

## Main results

* `rate_eq_neg_log_deriv`: if `H` has derivative `H'(t)` at `t`, then
  `-d/dt log(exp(-H(t))) = H'(t)` at `t`. This is the universal
  "rate from quantity" recovery.
* `survivalFromIntensity_zero`, `survivalFromIntensity_pos`,
  `hasDerivAt_neg_log_survivalFromIntensity`: the survival of an
  intensity starts at `1` and the intensity is its negative log-derivative.
* `eqOn_of_survivalFromIntensity_eq`, `exists_survivalFromIntensity_eq`: a continuous intensity is
  determined by its survival curve, and a positive `C¹` nonincreasing curve from `1` is the
  survival curve of a continuous nonnegative intensity.
* `constantRateFactor_self`, `constantRateFactor_pos`, `neg_log_constantRateFactor_div`: the
  constant-rate factor is `1` over no time, positive, and has yield (spread) equal to its rate;
  `survivalFromIntensity_const`: it is the survival of a constant intensity.
* `intervalIntegral_exp_neg_mul`: `∫₀ᵗ e^{−κs} ds = (1 − e^{−κt})/κ`.
* `hasDerivAt_exp_neg_mul_add_integral`: the solution of `y' = f − κ y` by an integrating factor.

## Tags

discount factor, hazard rate, force of mortality, survival probability, forward rate,
cumulative rate, MSC 91G30, JEL E43, JEL G12
-/

@[expose] public section

namespace MathFinLib

open Real MeasureTheory intervalIntegral

/-- **The universal rate-recovery identity**: if `H` is differentiable at
`t` with derivative `H'`, then `−d/dt log(exp(−H(t))) = H'(t)` at `t`.

This is the conceptual reason `forward rate = −d/dT log P` (`ZCB`, `ForwardRate`),
`force of mortality = −d/dt log S` (`Mortality`), and `hazard = −d/dt log S`
(`HazardCurve`) are all *the same identity*: each computes the rate from
the discount/survival, the difference is only in what `H` represents.

The proof: `log(exp(−H s)) = −H s` (logs and exps are inverses), so
`−log(exp(−H s)) = H s`, and the derivative of the LHS equals `H'(t)` by
hypothesis. -/
theorem rate_eq_neg_log_deriv {H : ℝ → ℝ} {H' t : ℝ}
    (hH : HasDerivAt H H' t) :
    HasDerivAt (fun s ↦ -(Real.log (Real.exp (-H s)))) H' t := by
  have h_eq : (fun s : ℝ ↦ -(Real.log (Real.exp (-H s)))) = H := by
    funext s; rw [Real.log_exp, neg_neg]
  rw [h_eq]
  exact hH

/-- **Cumulative intensity** `∫₀ᵗ r(u) du` — the domain-neutral cumulative of a
rate/intensity/force. The single definition that the actuarial cumulative force
(`Mortality.forceCumulative`) and the credit cumulative hazard
(`FixedIncome.HazardCurve.cumHazard`) share. -/
noncomputable def cumulativeIntensity (r : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ u in (0:ℝ)..t, r u

/-- **The constant-rate factor** `exp(−r (T − t))`: the discount factor of a flat short rate `r`
over `[t, T]` and the survival probability of a flat hazard `r`, the instance of
`survivalFromIntensity` at a constant intensity (`survivalFromIntensity_const`). `zcbPrice` and
`survivalProbability` are defined as this function. -/
noncomputable def constantRateFactor (r t T : ℝ) : ℝ := Real.exp (-(r * (T - t)))

/-- Nothing accrues over `[T, T]`: the constant-rate factor is `1`. -/
lemma constantRateFactor_self (r T : ℝ) : constantRateFactor r T T = 1 := by
  rw [constantRateFactor, sub_self, mul_zero, neg_zero, Real.exp_zero]

/-- The constant-rate factor is positive. -/
lemma constantRateFactor_pos (r t T : ℝ) : 0 < constantRateFactor r t T := Real.exp_pos _

/-- **The rate is the negative log of the factor per unit time**: over a nontrivial interval
`−log (exp(−r (T − t))) / (T − t) = r`. It is the yield of a zero-coupon bond at a flat rate and
the credit spread of a flat hazard. -/
lemma neg_log_constantRateFactor_div {r t T : ℝ} (htT : t < T) :
    -Real.log (constantRateFactor r t T) / (T - t) = r := by
  rw [constantRateFactor, Real.log_exp, neg_neg]
  exact mul_div_cancel_right₀ r (sub_ne_zero.mpr htT.ne')

/-- **Survival from an intensity** `S(t) = exp(−∫₀ᵗ r(u) du)` — the domain-neutral
survival function: a force of mortality in insurance, a hazard rate in credit. -/
noncomputable def survivalFromIntensity (r : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-(cumulativeIntensity r t))

/-- `S(0) = 1`: nothing accrues before time `0`. -/
lemma survivalFromIntensity_zero (r : ℝ → ℝ) : survivalFromIntensity r 0 = 1 := by
  rw [survivalFromIntensity, cumulativeIntensity, integral_same, neg_zero, Real.exp_zero]

/-- Survival from an intensity is positive, whatever the sign or the integrability of the
intensity. -/
lemma survivalFromIntensity_pos (r : ℝ → ℝ) (t : ℝ) : 0 < survivalFromIntensity r t :=
  Real.exp_pos _

/-- **The accumulated exponential at a constant rate**: `∫₀ᵗ e^{−κs} ds = (1 − e^{−κt})/κ` for
`κ ≠ 0`, the discounted-annuity integral of a flat rate. The Vasicek coefficient `B`
(`vasicekBondB`, the integrated diffusion kernel) and the risky annuity at constant intensity
(`riskyAnnuity_eq`, at the rate `r + λ`) are two instances. -/
lemma intervalIntegral_exp_neg_mul {κ : ℝ} (hκ : κ ≠ 0) (t : ℝ) :
    ∫ s in (0 : ℝ)..t, Real.exp (-(κ * s)) = (1 - Real.exp (-(κ * t))) / κ := by
  have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := t) Real.exp (neg_ne_zero.2 hκ)
  simp only [neg_mul, mul_zero, neg_zero, smul_eq_mul, integral_exp, Real.exp_zero] at h
  rw [h, inv_neg]
  ring

/-- **The solution of the linear equation `y' = f - κ y`** with `y 0 = y₀` and `f` continuous, by an
integrating factor: `y t = e^{-κt} (y₀ + ∫₀ᵗ e^{κs} f s ds)`. -/
theorem hasDerivAt_exp_neg_mul_add_integral {f : ℝ → ℝ} (hf : Continuous f) (κ y₀ t : ℝ) :
    HasDerivAt (fun t ↦ Real.exp (-(κ * t)) * (y₀ + ∫ s in (0 : ℝ)..t, Real.exp (κ * s) * f s))
      (f t - κ * (Real.exp (-(κ * t)) * (y₀ + ∫ s in (0 : ℝ)..t, Real.exp (κ * s) * f s))) t := by
  have hc : Continuous fun s : ℝ ↦ Real.exp (κ * s) * f s := by fun_prop
  have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp (-(κ * x))) (Real.exp (-(κ * t)) * -κ) t := by
    simpa using ((hasDerivAt_id t).const_mul κ).neg.exp
  refine (h1.mul ((hc.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add y₀)).congr_deriv ?_
  have h2 : Real.exp (-(κ * t)) * Real.exp (κ * t) = 1 := by rw [← Real.exp_add]; simp
  linear_combination f t * h2

/-- **A constant intensity has the constant-rate factor as its survival**:
`S(T) = exp(−r T)`. -/
lemma survivalFromIntensity_const (r T : ℝ) :
    survivalFromIntensity (fun _ ↦ r) T = constantRateFactor r 0 T := by
  simp only [survivalFromIntensity, cumulativeIntensity, constantRateFactor,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  rw [mul_comm]

/-- **An intensity is the negative log-derivative of its survival**: for continuous `r`,
`−d/dt log S(t) = r(t)` — the fundamental theorem of calculus for `cumulativeIntensity`
followed by `rate_eq_neg_log_deriv`. -/
theorem hasDerivAt_neg_log_survivalFromIntensity {r : ℝ → ℝ} (hr : Continuous r) (t : ℝ) :
    HasDerivAt (fun s ↦ -(Real.log (survivalFromIntensity r s))) (r t) t :=
  rate_eq_neg_log_deriv (H := cumulativeIntensity r)
    (intervalIntegral.integral_hasDerivAt_right (hr.intervalIntegrable 0 t)
      (hr.stronglyMeasurableAtFilter _ _) hr.continuousAt)

/-- **A survival curve determines its continuous intensity**: two continuous intensities with the
same survival at every date `T ≥ 0` agree on `[0, ∞)`. -/
theorem eqOn_of_survivalFromIntensity_eq {r r' : ℝ → ℝ} (hr : Continuous r) (hr' : Continuous r')
    (h : ∀ T, 0 ≤ T → survivalFromIntensity r T = survivalFromIntensity r' T) :
    Set.EqOn r r' (Set.Ici 0) := by
  intro t ht
  have hd {w : ℝ → ℝ} (hw : Continuous w) :=
    (hasDerivAt_neg_log_survivalFromIntensity hw t).hasDerivWithinAt (s := Set.Ici 0)
  exact (uniqueDiffOn_Ici (0 : ℝ) t ht).eq_deriv _ (hd hr) ((hd hr').congr
    (fun x hx ↦ congrArg (fun y ↦ -Real.log y) (h x hx))
    (congrArg (fun y ↦ -Real.log y) (h t ht)))

/-- **A survival curve has an intensity**: if `Q` is positive, nonincreasing and continuously
differentiable on `[0, ∞)` with `Q 0 = 1`, there is a continuous nonnegative intensity whose
survival at every date `T ≥ 0` is `Q T`. -/
theorem exists_survivalFromIntensity_eq {Q : ℝ → ℝ} (hQ : ContDiffOn ℝ 1 Q (Set.Ici 0))
    (hpos : ∀ t, 0 ≤ t → 0 < Q t) (h0 : Q 0 = 1) (hanti : AntitoneOn Q (Set.Ici 0)) :
    ∃ r : ℝ → ℝ, Continuous r ∧ (∀ t, 0 ≤ r t) ∧
      ∀ T, 0 ≤ T → survivalFromIntensity r T = Q T := by
  have hL : ContDiffOn ℝ 1 (fun t ↦ Real.log (Q t)) (Set.Ici 0) :=
    hQ.log fun t ht ↦ (hpos t ht).ne'
  have hLa : AntitoneOn (fun t ↦ Real.log (Q t)) (Set.Ici 0) := fun x hx y hy hxy ↦
    Real.log_le_log (hpos y hy) (hanti hx hy hxy)
  have hc := hL.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl
  refine ⟨fun t ↦ -derivWithin (fun t ↦ Real.log (Q t)) (Set.Ici 0) (max t 0),
    (hc.comp_continuous (continuous_id.max continuous_const) fun t ↦ le_max_right t 0).neg,
    fun t ↦ neg_nonneg.2 hLa.derivWithin_nonpos, fun T hT ↦ ?_⟩
  have hsub : Set.Icc 0 T ⊆ Set.Ici 0 := Set.Icc_subset_Ici_self
  have h1 : ∫ t in (0 : ℝ)..T, -derivWithin (fun t ↦ Real.log (Q t)) (Set.Ici 0) (max t 0)
      = ∫ t in (0 : ℝ)..T, -derivWithin (fun t ↦ Real.log (Q t)) (Set.Ici 0) t :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [Set.uIcc_of_le hT] at ht
      simp only [max_eq_left ht.1]
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT
    (hL.continuousOn.mono hsub) (fun x hx ↦
      (hL.differentiableOn one_ne_zero x hx.1.le).hasDerivWithinAt.hasDerivAt
        (Ici_mem_nhds hx.1))
    ((hc.mono (Set.uIcc_of_le hT ▸ hsub)).intervalIntegrable)
  rw [survivalFromIntensity, cumulativeIntensity, h1, intervalIntegral.integral_neg, h2, h0,
    Real.log_one, sub_zero, neg_neg, Real.exp_log (hpos T hT)]

end MathFinLib
