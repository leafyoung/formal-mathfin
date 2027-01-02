/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib

/-!
# A price with trends in it

A fractional Brownian motion with Hurst parameter above 1/2 has persistent increments. Take one
with parameter 0.7 for a price. There is such a market. In it the moves over two adjacent periods
of the same length are positively correlated, and on every horizon there is a free lunch with
vanishing risk. So no equivalent law makes the price a local martingale, and the model gives no
pricing law for a claim on it.

The parameter 0.7 is illustrative. The price is the Gaussian process itself, so it can be negative.
There are no trading costs.

## References

* [G. Shevchenko, *Fractional Brownian motion in a nutshell*][Shevchenko2014], §2 for the
  persistence of the increments
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal MathFinLib.Market

namespace MathFinLib.Examples.FractionalPrice

/-- There is a market with one price, which in units of the numéraire is a fractional Brownian
motion with Hurst parameter 0.7 and has continuous paths. The covariance of its moves over two
adjacent periods of the same length `d > 0` is positive. On every horizon `T > 0` it has a free
lunch with vanishing risk and no local pricing law. The statement does not keep the price positive
and has no trading costs. -/
theorem trending_price_has_free_lunch :
    ∃ (M : Market Unit (ℝ≥0 → ℝ)) (_ : IsProbabilityMeasure M.P),
      IsFractionalBrownianMotion (7 / 10) (M.deflated ()) M.P ∧
      (∀ ω, Continuous (M.deflated () · ω)) ∧
      (∀ s d : ℝ≥0, 0 < d → 0 < cov[fun ω ↦ M.deflated () (s + d) ω - M.deflated () s ω,
        fun ω ↦ M.deflated () (s + d + d) ω - M.deflated () (s + d) ω; M.P]) ∧
      ∀ T : ℝ≥0, 0 < T →
        ¬ NoFreeLunchVanishingRisk (M.intervalFiltration T) M.P (M.continuousGains T) ∧
        ¬ (M.localPricingLaws T).Nonempty := by
  obtain ⟨M, hP, hB, hc⟩ := Market.exists_market_isFractionalBrownianMotion (H := 7 / 10)
    (by norm_num) (by norm_num)
  have hcT (T : ℝ≥0) (i : Unit) (ω) : ContinuousOn (fun t ↦ M.deflated i t ω) (Icc 0 T) :=
    (hc ω).continuousOn
  refine ⟨M, hP, hB, hc, fun s d hd ↦ ?_, fun T hT ↦ ?_⟩
  · have hd' : (0 : ℝ) < d := hd
    rw [hB.covariance_sub_sub (by norm_num) hd'.le (by push_cast; ring) (by push_cast; ring)]
    exact mul_pos (sub_pos.2 (Real.one_lt_rpow one_lt_two (by norm_num))) (by positivity)
  · have h := Market.not_noFreeLunchVanishingRisk_of_isFractionalBrownianMotion (hcT T) hB
      (by norm_num) (by norm_num) (by norm_num) hT
    exact ⟨h, fun hQ ↦ h ((Market.localPricingLaws_nonempty_iff (hcT T)).1 hQ)⟩

end MathFinLib.Examples.FractionalPrice
