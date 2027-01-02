/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Probability.Discrete.WaldIdentity
public import MathFinLib.Probability.Jumps.ExpMartingaleIndepIncrements
public import MathFinLib.Probability.Laws.Estimation

/-!
# How long a sequential test takes to detect a new variance

The observations are in the new regime from the first one: the theorems are about a test that starts
in that regime, not about the detection of a change at an unknown date.

Let the returns `X₀, X₁, …` be independent. In the old regime `P₀` they are `N(0, v)`, and in the
new regime `P₁` they are `N(0, r·v)`, with `v, r > 0` and `r ≠ 1`. The test adds the logarithms of
the density ratios and declares the new regime when the sum reaches `ln(1/α)`, for `0 < α < 1`:

  `S_n = ∑_{k<n} ln (p₁(X k)/p₀(X k))`,  `τ_α = inf {n : S_n ≥ ln(1/α)}`.

* **False alarms.** `P₀(τ_α < ∞) ≤ α`. Under `P₀` the likelihood ratio `exp S_n` is a martingale of
  mean one, and `measure_firstPassageTime_ne_top_le` bounds the probability that the walk reaches a
  level.
* **Delay.** Under `P₁` the increments have mean `D = (r − 1 − ln r)/2`, the Kullback–Leibler
  divergence of `kl_gaussianReal_var_ratio`. The time `τ_α` is finite almost surely with a finite
  mean, `E₁[τ_α] ≥ ln(1/α)/D`, and `E₁[τ_α] · D/ln(1/α) → 1` as `α → 0`.

So `ln(1/α)/D` is a lower bound for the mean delay of this test at every `α` in `(0, 1)`, and the
two agree to leading order as `α → 0`. The ratio `r` is a ratio of variances, above or below one.
For `r > 1` the increments are not bounded above, and the bounds are those of `WaldIdentity.lean`
for a general walk.

## Main definitions

* `MathFinLib.varianceLogRatio r v x`: the logarithm of the density of `N(0, r·v)` at `x` over that
  of `N(0, v)`.
* `MathFinLib.varianceTestTime r v X α`: the first time the sum of the log ratios is at or above
  `ln(1/α)`, and `⊤` if it never is.

## Main results

* `MathFinLib.measure_varianceTestTime_ne_top_le`: under `N(0, v)` the test ever declares the new
  regime with probability at most `α`.
* `MathFinLib.integrable_varianceTestTime`: under `N(0, r·v)` the test ends almost surely, at a time
  of finite mean.
* `MathFinLib.log_div_le_integral_varianceTestTime`: that mean is at least `ln(1/α)/D`.
* `MathFinLib.tendsto_integral_varianceTestTime_mul_div`: that mean times `D/ln(1/α)` tends to `1`
  as `α` decreases to `0`.

## Scope

Not proved: the delay when the regime changes at an unknown date, the optimality of this test among
all tests with the same false-alarm probability, the exact false-alarm probability, and the size of
`E₁[τ_α] − ln(1/α)/D`. Both variances are known to the test.

## References

* [A. Wald, *Sequential Analysis*][Wald1947], for the test
* [R. Durrett, *Probability: Theory and Examples*][Durrett2019], Theorem 2.6.2 (Wald's identity)
* [S. Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], §21.3, eq. (21.2), which
  states the delay as an approximation, for the detection of a change

## Tags

sequential test, Wald's identity, likelihood ratio, detection delay, false alarm,
Kullback–Leibler divergence, volatility regime, MSC 62L10, MSC 60G40, JEL C58
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ℕ → Ω → ℝ} {r v : ℝ≥0} {α : ℝ}

/-! ### The test -/

/-- The logarithm of the density of `N(0, r·v)` at `x` divided by the density of `N(0, v)` at `x`,
the evidence of one observation for the variance `r·v`. For `r, v ≠ 0` it is
`−(ln r)/2 + x²(r − 1)/(2rv)` (`log_ratio_gaussianPDFReal_eq`). -/
noncomputable def varianceLogRatio (r v : ℝ≥0) (x : ℝ) : ℝ :=
  Real.log (gaussianPDFReal 0 (r * v) x / gaussianPDFReal 0 v x)

/-- The time at which the test of `N(0, v)` against `N(0, r·v)` declares the second law: the first
`n` for which the log ratios of the first `n` observations sum to at least `ln(1/α)`, and `⊤` if
there is none. -/
noncomputable def varianceTestTime (r v : ℝ≥0) (X : ℕ → Ω → ℝ) (α : ℝ) : Ω → WithTop ℕ :=
  firstPassageTime (fun k ω ↦ varianceLogRatio r v (X k ω)) (Real.log (1 / α))

/-- The log ratio is a measurable function of the observation. -/
lemma measurable_varianceLogRatio : Measurable (varianceLogRatio r v) :=
  Real.measurable_log.comp ((measurable_gaussianPDFReal _ _).div (measurable_gaussianPDFReal _ _))

/-- For `v, r ≠ 0` the log ratio is integrable under every centred Gaussian law. -/
lemma integrable_varianceLogRatio (hv : v ≠ 0) (hr : r ≠ 0) (w : ℝ≥0) :
    Integrable (varianceLogRatio r v) (gaussianReal 0 w) := by
  have h : varianceLogRatio r v = fun x ↦ -(Real.log (r : ℝ)) / 2
      + x ^ 2 * (((r : ℝ) - 1) / (2 * (r : ℝ) * (v : ℝ))) :=
    funext fun x ↦ by rw [varianceLogRatio, log_ratio_gaussianPDFReal_eq hv hr, mul_div_assoc]
  rw [h]
  exact (integrable_const _).add ((memLp_id_gaussianReal 2).integrable_sq.mul_const _)

/-- For `v, r ≠ 0` the log ratio has mean `(r − 1 − ln r)/2` under `N(0, r·v)`, by
`kl_gaussianReal_var_ratio`. -/
lemma integral_varianceLogRatio (hv : v ≠ 0) (hr : r ≠ 0) :
    ∫ x, varianceLogRatio r v x ∂(gaussianReal 0 (r * v)) = ((r : ℝ) - 1 - Real.log r) / 2 := by
  rw [← kl_gaussianReal_var_ratio hv hr]
  exact (integral_congr_ae (llr_gaussianReal_var_ratio_ae_eq hv hr)).symm

/-- For `v, r ≠ 0` the density ratio has mean one under `N(0, v)`. -/
lemma integral_exp_varianceLogRatio (hv : v ≠ 0) (hr : r ≠ 0) :
    ∫ x, Real.exp (varianceLogRatio r v x) ∂(gaussianReal 0 v) = 1 := by
  rw [integral_gaussianReal_eq_integral_smul hv,
    ← integral_gaussianPDFReal_eq_one 0 (mul_ne_zero hr hv)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  have h0 := gaussianPDFReal_pos 0 v x hv
  have h1 := gaussianPDFReal_pos 0 (r * v) x (mul_ne_zero hr hv)
  simp only [varianceLogRatio, Real.exp_log (div_pos h1 h0), smul_eq_mul]
  field_simp

/-- The divergence `(r − 1 − ln r)/2` is positive for `r ≠ 0` and `r ≠ 1`. -/
lemma varianceDivergence_pos (hr : r ≠ 0) (hr1 : r ≠ 1) : 0 < ((r : ℝ) - 1 - Real.log r) / 2 := by
  have := Real.log_lt_sub_one_of_pos (NNReal.coe_pos.2 hr.bot_lt) (by exact_mod_cast hr1)
  linarith

/-- **The probability of a false alarm is at most `α`.** Let the observations be independent with
law `N(0, v)`, and `v, r ≠ 0`, `α > 0`. Then the test for the variance `r·v` ever declares it with
probability at most `α`. -/
theorem measure_varianceTestTime_ne_top_le (hv : v ≠ 0) (hr : r ≠ 0) (hX : ∀ k, Measurable (X k))
    (hindep : iIndepFun X P) (hlaw : ∀ k, HasLaw (X k) (gaussianReal 0 v) P) (hα : 0 < α) :
    P {ω | varianceTestTime r v X α ω ≠ ⊤} ≤ ENNReal.ofReal α := by
  have := hindep.isProbabilityMeasure
  have hmean := ((hlaw 0).integral_comp
    measurable_varianceLogRatio.exp.aestronglyMeasurable).trans
      (integral_exp_varianceLogRatio hv hr)
  have h := measure_firstPassageTime_ne_top_le (P := P)
    (fun k ↦ measurable_varianceLogRatio.comp (hX k))
    (hindep.comp (fun _ ↦ varianceLogRatio r v) fun _ ↦ measurable_varianceLogRatio)
    (fun k ↦ ((hlaw k).identDistrib (hlaw 0)).comp measurable_varianceLogRatio)
    (.of_integral_ne_zero (hmean.trans_ne one_ne_zero)) hmean.le (Real.log (1 / α))
  refine h.trans_eq ?_
  rw [one_div, Real.log_inv, neg_neg, Real.exp_log hα]

section Delay

/-- Under `N(0, r·v)` the log ratios are independent, of one law, with mean `(r − 1 − ln r)/2`. -/
private lemma walk_facts (hv : v ≠ 0) (hr : r ≠ 0) (hX : ∀ k, Measurable (X k))
    (hindep : iIndepFun X P) (hlaw : ∀ k, HasLaw (X k) (gaussianReal 0 (r * v)) P) :
    (∀ k, Measurable fun ω ↦ varianceLogRatio r v (X k ω)) ∧
      iIndepFun (fun k ω ↦ varianceLogRatio r v (X k ω)) P ∧
      (∀ k, IdentDistrib (fun ω ↦ varianceLogRatio r v (X k ω))
        (fun ω ↦ varianceLogRatio r v (X 0 ω)) P P) ∧
      Integrable (fun ω ↦ varianceLogRatio r v (X 0 ω)) P ∧
      ∫ ω, varianceLogRatio r v (X 0 ω) ∂P = ((r : ℝ) - 1 - Real.log r) / 2 :=
  ⟨fun k ↦ measurable_varianceLogRatio.comp (hX k),
    hindep.comp (fun _ ↦ varianceLogRatio r v) fun _ ↦ measurable_varianceLogRatio,
    fun k ↦ ((hlaw k).identDistrib (hlaw 0)).comp measurable_varianceLogRatio,
    (hlaw 0).integrable_comp (integrable_varianceLogRatio hv hr _),
    ((hlaw 0).integral_comp measurable_varianceLogRatio.aestronglyMeasurable).trans
      (integral_varianceLogRatio hv hr)⟩

/-- **The test ends.** Let the observations be independent with law `N(0, r·v)`, `v, r ≠ 0`,
`r ≠ 1` and `0 < α < 1`. Then the test declares the variance `r·v` at an almost surely finite time,
which has a finite mean. -/
theorem integrable_varianceTestTime (hv : v ≠ 0) (hr : r ≠ 0) (hr1 : r ≠ 1)
    (hX : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hlaw : ∀ k, HasLaw (X k) (gaussianReal 0 (r * v)) P) (hα : 0 < α) (hα1 : α < 1) :
    (∀ᵐ ω ∂P, varianceTestTime r v X α ω ≠ ⊤) ∧
      Integrable (fun ω ↦ ((varianceTestTime r v X α ω).untopA : ℝ)) P := by
  have := hindep.isProbabilityMeasure
  obtain ⟨h1, h2, h3, h4, h5⟩ := walk_facts hv hr hX hindep hlaw
  exact integrable_firstPassageTime h1 h2 h3 h4 (h5 ▸ varianceDivergence_pos hr hr1)
    (Real.log_pos (one_lt_one_div hα hα1))

/-- **The mean delay is at least `ln(1/α)/D`**, with `D = (r − 1 − ln r)/2`, for independent
observations of law `N(0, r·v)`, `v, r ≠ 0`, `r ≠ 1` and `0 < α < 1`. -/
theorem log_div_le_integral_varianceTestTime (hv : v ≠ 0) (hr : r ≠ 0) (hr1 : r ≠ 1)
    (hX : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hlaw : ∀ k, HasLaw (X k) (gaussianReal 0 (r * v)) P) (hα : 0 < α) (hα1 : α < 1) :
    Real.log (1 / α) / (((r : ℝ) - 1 - Real.log r) / 2)
      ≤ ∫ ω, ((varianceTestTime r v X α ω).untopA : ℝ) ∂P := by
  have := hindep.isProbabilityMeasure
  obtain ⟨h1, h2, h3, h4, h5⟩ := walk_facts hv hr hX hindep hlaw
  have hD := varianceDivergence_pos hr hr1
  rw [div_le_iff₀ hD, ← h5]
  exact le_integral_firstPassageTime_mul h1 h2 h3 h4 (h5 ▸ hD)
    (Real.log_pos (one_lt_one_div hα hα1))

/-- **The mean delay is `ln(1/α)/D` to leading order.** For independent observations of law
`N(0, r·v)`, `v, r ≠ 0` and `r ≠ 1`, the mean time to the declaration times `D/ln(1/α)` tends to `1`
as `α` decreases to `0`, where `D = (r − 1 − ln r)/2`. -/
theorem tendsto_integral_varianceTestTime_mul_div (hv : v ≠ 0) (hr : r ≠ 0) (hr1 : r ≠ 1)
    (hX : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hlaw : ∀ k, HasLaw (X k) (gaussianReal 0 (r * v)) P) :
    Tendsto (fun α : ℝ ↦ (∫ ω, ((varianceTestTime r v X α ω).untopA : ℝ) ∂P)
      * (((r : ℝ) - 1 - Real.log r) / 2) / Real.log (1 / α)) (𝓝[>] 0) (𝓝 1) := by
  have := hindep.isProbabilityMeasure
  obtain ⟨h1, h2, h3, h4, h5⟩ := walk_facts hv hr hX hindep hlaw
  have h := tendsto_integral_firstPassageTime_mul_div h1 h2 h3 h4
    (h5 ▸ varianceDivergence_pos hr hr1)
  rw [h5] at h
  refine h.comp ?_
  simp_rw [one_div]
  exact Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero

end Delay

end MathFinLib
