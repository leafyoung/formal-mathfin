/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# Is it worth waiting for a spread twice as wide?

A trader sells a mean-reverting spread at the distance `d > 0` above its mean `θ` and closes when
it first reaches the mean. The spread solves `dX = κ (θ - X) dt + σ dB`. A second trader waits for
the distance `2d`, which earns twice as much. Does the trade also take twice as long?

The expected holding time from `2d` is longer than from `d`, and at most twice as long
(`holdingTime_two_mul`). So the gain divided by the expected holding time is at least as large from
`2d` as from `d` (`gain_per_time_le`).

The comparison starts when the position is opened. It ignores the time spent waiting for the spread
to reach the entry level, which is longer for `2d`. It ignores costs, funding, the risk of the
position before it closes and the uncertainty about `κ`, `θ` and `σ`. The ratio of the gain to the
expected holding time is not the expectation of the gain divided by the holding time.

## Main results

* `holdingTime_eq`: the expected holding time from the distance `d`.
* `holdingTime_two_mul`: longer from `2d`, at most twice as long.
* `gain_per_time_le`: the gain per unit of expected holding time does not fall.

## References

* [R. J. Martin, M. J. Kearney and R. V. Craster, *Long- and short-time asymptotics of the
  first-passage time of the Ornstein–Uhlenbeck and other mean-reverting
  processes*][MartinKearneyCraster2019]
* [S. Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], §22.3

## Tags

mean reversion, relative value, first-passage time, holding period, pairs trading, JEL G11,
MSC 60J60, MSC 91G10
-/

@[expose] public section

noncomputable section

namespace MathFinLib.Examples.WiderSpreadEntry

open MeasureTheory ProbabilityTheory Set
open MathFinLib MathFinLib.Rates
open scoped NNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {θ κ σ d : ℝ}

/-- The expected time until the spread that starts at `θ + d` first reaches its mean `θ`. -/
def holdingTime (μ : Measure Ω) (B : ℝ≥0 → Ω → ℝ) (θ κ σ d : ℝ) : ℝ :=
  ∫ ω, ((hittingAfter (gaussRatePath (fun _ ↦ κ * θ) κ σ (θ + d) B) {θ} 0 ω).untopA : ℝ) ∂μ

/-- The expected holding time from the distance `d > 0` is the mean first passage from `d` measured
in stationary standard deviations, divided by the speed of reversion. -/
theorem holdingTime_eq (hB : IsFilteredPreBrownian B ℱ μ) (hBc : ∀ ω, Continuous fun t ↦ B t ω)
    (hκ : 0 < κ) (hσ : σ ≠ 0) (hd : 0 < d) :
    holdingTime μ B θ κ σ d = ouPassageMean (d / √(σ ^ 2 / (2 * κ))) / κ := by
  have h := (integral_hittingAfter_mean (θ := θ) (hB := hB) hBc hκ hσ fun T ↦
    isScalarSDESolution_gaussRatePath hB hBc continuous_const κ σ (θ + d) T).2
  rwa [add_sub_cancel_left, abs_of_pos hd] at h

/-- **Twice the distance takes longer, and at most twice as long.** -/
theorem holdingTime_two_mul (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hκ : 0 < κ) (hσ : σ ≠ 0) (hd : 0 < d) :
    0 < holdingTime μ B θ κ σ d ∧
      holdingTime μ B θ κ σ d < holdingTime μ B θ κ σ (2 * d) ∧
      holdingTime μ B θ κ σ (2 * d) ≤ 2 * holdingTime μ B θ κ σ d := by
  rw [holdingTime_eq hB hBc hκ hσ hd, holdingTime_eq hB hBc hκ hσ (by positivity : 0 < 2 * d),
    mul_div_assoc 2 d]
  set z := d / √(σ ^ 2 / (2 * κ)) with hz
  have hz0 : 0 < z := by
    rw [hz]
    positivity
  have hpos : 0 < ouPassageMean z := ouPassageMean_zero ▸ strictMono_ouPassageMean hz0
  have hlt : ouPassageMean z < ouPassageMean (2 * z) := strictMono_ouPassageMean (by linarith)
  have h := concaveOn_ouPassageMean.2 (mem_univ 0) (mem_univ (2 * z))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul, ouPassageMean_zero, mul_zero, zero_add] at h
  rw [show (1 : ℝ) / 2 * (2 * z) = z by ring] at h
  refine ⟨div_pos hpos hκ, div_lt_div_of_pos_right hlt hκ, ?_⟩
  rw [← mul_div_assoc 2 (ouPassageMean z)]
  exact div_le_div_of_nonneg_right (by linarith) hκ.le

/-- **The wider entry earns at least as much per unit of expected holding time.** -/
theorem gain_per_time_le (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hκ : 0 < κ) (hσ : σ ≠ 0) (hd : 0 < d) :
    d / holdingTime μ B θ κ σ d ≤ 2 * d / holdingTime μ B θ κ σ (2 * d) := by
  obtain ⟨h1, h2, h3⟩ := holdingTime_two_mul (θ := θ) hB hBc hκ hσ hd
  rw [div_le_div_iff₀ h1 (h1.trans h2)]
  nlinarith [mul_le_mul_of_nonneg_left h3 hd.le]

end MathFinLib.Examples.WiderSpreadEntry
