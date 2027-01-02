/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# What happens to a leveraged index fund in the long run

A fund holds an index at the constant leverage `ℓ`, rebalanced continuously. The rate is `2%`, the
index has the expected return `8%` and the volatility `20%`, both a year. The growth-optimal
leverage is `1.5` (`growthOptimalLeverage`), so twice that is `3`.

* At leverage `2` the discounted value tends to infinity almost surely (`tendsto_leverage_two`).
* At leverage `4` it tends to zero almost surely (`tendsto_leverage_four`), although the mean value
  grows at `26%` a year (`integral_leverage_four`). The median falls at `6%` a year
  (`median_leverage_four`).
* At leverage `3` the discounted value is above every level at arbitrarily late dates, and below
  every positive level at arbitrarily late dates (`frequently_leverage_three`).

The model is a geometric Brownian motion with constant parameters. It has no jumps, no trading
costs, no fund fees and no borrowing spread, and the rebalancing is continuous. The limits say
nothing about a given horizon.

## Main results

* `tendsto_leverage_two`, `tendsto_leverage_four`, `frequently_leverage_three`: the long run.
* `integral_leverage_four`, `median_leverage_four`: mean and median at leverage `4`.

## References

* [J. L. Kelly, *A new interpretation of information rate*][Kelly1956]
* [R. C. Merton, *Lifetime portfolio selection under uncertainty: the continuous-time
  case*][Merton1969]

## Tags

leveraged fund, Kelly criterion, over-betting, long-run growth, median wealth, JEL G11, MSC 91G10,
MSC 60F15
-/

@[expose] public section

noncomputable section

namespace MathFinLib.Examples.LeveragedIndexFund

open MeasureTheory ProbabilityTheory Filter Topology
open MathFinLib MathFinLib.MertonPortfolio
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {w : ℝ}

/-- The discounted value at `t` of the fund with leverage `ℓ` and initial value `w`. -/
def discounted (B : ℝ≥0 → Ω → ℝ) (w ℓ : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  Real.exp (-(0.02 * t)) * fractionWealth 0.02 0.08 0.2 0 w B ℓ t ω

/-- The growth-optimal leverage is `1.5`. -/
theorem growthOptimalLeverage : mertonFraction 0.02 0.08 0.2 1 = 1.5 := by
  norm_num [mertonFraction]

/-- **Leverage `2`**: the discounted value tends to infinity. -/
theorem tendsto_leverage_two (hB : IsBrownianReal B μ) (hw : 0 < w) :
    ∀ᵐ ω ∂μ, Tendsto (discounted B w 2 · ω) atTop atTop := by
  filter_upwards [ae_tendsto_discounted_fractionWealth_atTop (r := 0.02) (m := 0.08) (σ := 0.2)
    (t₀ := 0) hB hw (by norm_num)] with ω h
  refine (h 2 (by norm_num) (by rw [growthOptimalLeverage]; norm_num)).congr fun t ↦ ?_
  rw [discounted, tsub_zero]

/-- **Leverage `4`**: the discounted value tends to zero. -/
theorem tendsto_leverage_four (hB : IsBrownianReal B μ) (hw : 0 < w) :
    ∀ᵐ ω ∂μ, Tendsto (discounted B w 4 · ω) atTop (𝓝 0) := by
  filter_upwards [ae_tendsto_discounted_fractionWealth_zero (r := 0.02) (m := 0.08) (σ := 0.2)
    (t₀ := 0) hB hw (by norm_num) (by norm_num)] with ω h
  refine (h 4 (by rw [growthOptimalLeverage]; norm_num)).congr fun t ↦ ?_
  rw [discounted, tsub_zero]

/-- **Leverage `3`**, twice the growth-optimal one: the discounted value exceeds every level and
falls below every positive level, at arbitrarily late dates. -/
theorem frequently_leverage_three (hB : IsBrownianReal B μ) (hw : 0 < w) :
    ∀ᵐ ω ∂μ, (∀ C : ℝ, ∃ᶠ t in atTop, C < discounted B w 3 t ω) ∧
      ∀ ε > 0, ∃ᶠ t in atTop, discounted B w 3 t ω < ε := by
  filter_upwards [ae_frequently_discounted_fractionWealth_twice (r := 0.02) (m := 0.08) (σ := 0.2)
    (t₀ := 0) hB hw (by norm_num) (by norm_num)] with ω h
  rw [growthOptimalLeverage, show (2 : ℝ) * 1.5 = 3 by norm_num] at h
  simp only [tsub_zero] at h
  exact h

/-- **The mean at leverage `4`** grows at `26%` a year. -/
theorem integral_leverage_four [IsProbabilityMeasure μ] (hB : IsPreBrownianReal B μ) (hw : 0 < w)
    (T : ℝ≥0) :
    ∫ ω, fractionWealth 0.02 0.08 0.2 0 w B 4 T ω ∂μ = w * Real.exp (0.26 * T) := by
  have h := (integral_utility_fractionWealth (r := 0.02) (m := 0.08) (σ := 0.2) (γ := 0) (t₀ := 0)
    (T := T) (U := id) (fun z _ ↦ by simpa using hasDerivAt_id z) hB hw zero_le 4).2
  simp only [id_eq] at h
  rw [h]
  norm_num [growthRate]

/-- **The median at leverage `4`** falls at `6%` a year. -/
theorem median_leverage_four (hB : IsPreBrownianReal B μ) (hw : 0 < w) (T : ℝ≥0) :
    quantile (μ.map (fractionWealth 0.02 0.08 0.2 0 w B 4 T)) (1 / 2)
      = w * Real.exp (-0.06 * T) := by
  rw [quantile_fractionWealth_half hB hw zero_le 4]
  norm_num [growthRate]

end MathFinLib.Examples.LeveragedIndexFund
