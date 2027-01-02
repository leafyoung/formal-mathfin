/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib

/-!
# The likelihood-ratio alarm for a doubled volatility needs more than eight returns on average

A desk wants an alarm that sounds when the volatility of an asset is twice its usual level. In a
calm market the alarm may ever sound with probability at most `1/1024`. If the volatility has
already doubled when the alarm is switched on, how many returns does it need on average?

The desk uses the sequential likelihood-ratio test. A doubled volatility is a variance ratio `r =
4`, so one return carries `D = (3 - log 4)/2`, about `0.81`, of evidence. The test needs `log 1024 =
10 log 2`, about `6.93`. The mean delay is at least the quotient, which is about `8.6`, hence more
than eight returns. As a rule of thumb, if the high volatility usually lasts a week of daily
returns, this alarm is too slow.

**Inputs.** Independent centred normal returns, with the usual variance `v` or with `4v`, both
known. The two laws are put on the space of sequences, so the hypotheses of the test hold for them.

**Limits.** The bound is for this test, not for every alarm with the same false-alarm probability.
The volatility is high from the first return on and stays high.

## Main results

* `measure_alarm_le`: at the usual variance the alarm ever sounds with probability at most `1/1024`.
* `eight_lt_mean_delay`: at four times the variance the mean time to the alarm exceeds `8` returns.

## References

* [A. Wald, *Sequential Analysis*][Wald1947]
* [S. Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], §21.3

## Tags

sequential test, volatility regime, detection delay, false alarm, worked example, MSC 62L10, JEL C12
-/

@[expose] public section

open MeasureTheory ProbabilityTheory MathFinLib
open scoped NNReal

namespace MathFinLib.Examples.VolatilityDoublingDelay

/-- Independent centred normal returns of variance `w`, as a law on sequences. -/
noncomputable def returns (w : ℝ≥0) : Measure (ℕ → ℝ) := Measure.infinitePi fun _ ↦ gaussianReal 0 w

/-- The time of the alarm for a variance `4v` in place of `v`, at the false-alarm bound `1/1024`. -/
noncomputable def alarm (v : ℝ≥0) : (ℕ → ℝ) → WithTop ℕ :=
  varianceTestTime 4 v (fun k x ↦ x k) (1 / 1024)

private theorem iIndepFun_returns (w : ℝ≥0) : iIndepFun (fun k (x : ℕ → ℝ) ↦ x k) (returns w) :=
  iIndepFun_infinitePi (X := fun _ (x : ℝ) ↦ x) fun _ ↦ measurable_id

private theorem hasLaw_returns (w : ℝ≥0) (k : ℕ) :
    HasLaw (fun x : ℕ → ℝ ↦ x k) (gaussianReal 0 w) (returns w) :=
  (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ gaussianReal 0 w) k).hasLaw

/-- With returns of the usual variance `v > 0`, the alarm ever sounds with probability at most
`1/1024`. -/
theorem measure_alarm_le {v : ℝ≥0} (hv : v ≠ 0) :
    returns v {x | alarm v x ≠ ⊤} ≤ ENNReal.ofReal (1 / 1024) :=
  measure_varianceTestTime_ne_top_le hv (by norm_num) measurable_pi_apply (iIndepFun_returns v)
    (hasLaw_returns v) (by norm_num)

/-- With returns of variance `4v`, `v > 0`, the mean time to the alarm is more than `8` returns. -/
theorem eight_lt_mean_delay {v : ℝ≥0} (hv : v ≠ 0) :
    8 < ∫ x, ((alarm v x).untopA : ℝ) ∂(returns (4 * v)) := by
  refine lt_of_lt_of_le ?_ (log_div_le_integral_varianceTestTime hv (by norm_num) (by norm_num)
    measurable_pi_apply (iIndepFun_returns _) (hasLaw_returns _) (by norm_num) (by norm_num))
  have h1024 : Real.log (1 / (1 / 1024)) = 10 * Real.log 2 := by
    rw [show (1 / (1 / 1024) : ℝ) = 2 ^ 10 by norm_num, Real.log_pow]
    norm_num
  have h4 : Real.log ((4 : ℝ≥0) : ℝ) = 2 * Real.log 2 := by
    rw [show ((4 : ℝ≥0) : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have h2 := Real.log_two_gt_d9
  have h2' := Real.log_two_lt_d9
  rw [h1024, h4, NNReal.coe_ofNat, lt_div_iff₀ (by linarith)]
  linarith

end MathFinLib.Examples.VolatilityDoublingDelay
