/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib

/-!
# A market whose log-price has fat tails

The question: Black-Scholes takes the fourth moment of the standardised log-return to be `3`. Take
it to be `4`, with no skew. Is there still a stock-price market, and what does a call cost in it?

The corrected density is nonnegative, so it is a law. With the drift chosen so that the mean
condition holds, `exists_isStockPriceModel_price_eq_edgeworthCallIntegral` builds the market and
`edgeworthCallIntegral_eq` reads its call price: the base term plus the kurtosis term
(`exists_market_fatTailedCall`). The volatility, rate and maturity are inputs. The density is an
assumption about the log-return, not a consequence of any price dynamics.

## References

* [Duan, Gauthier, Sasseville and Simonato (2006)][DuanGauthierSassevilleSimonato2006]

## Tags

Edgeworth expansion, kurtosis, option price, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.Examples.FatTailedCall

open MeasureTheory ProbabilityTheory MathFinLib
open scoped NNReal

/-- With kurtosis `4` and no skew there is a stock-price market in which the call is worth the
base term plus the kurtosis term. The drift `μ` is the one the mean condition forces. -/
theorem exists_market_fatTailedCall {S₀ K σ r : ℝ} {T : ℝ≥0} (hS₀ : 0 < S₀) (hK : 0 < K)
    (hσ : 0 < σ) (hT : 0 < T) :
    ∃ (μ : ℝ) (M : Market Unit (ℝ × ℝ)) (Q : Measure (ℝ × ℝ)),
      M.IsStockPriceModel Q r S₀ ∧
      M.price Q (Contracts.europeanCall K T)
        = edgeworthCallBase S₀ K μ σ r T + edgeworthCallKurtTerm S₀ K μ σ r T := by
  have hc : (0 : ℝ) < 1 + σ ^ 4 / 24 := by positivity
  set μ : ℝ := r * T - σ ^ 2 / 2 - Real.log (1 + σ ^ 4 / 24) with hμ
  have hmean : Real.exp (edgeworthDelta μ r σ T * σ)
      * (1 + 0 * σ ^ 3 / 6 + (4 - 3) * σ ^ 4 / 24) = 1 := by
    rw [edgeworthDelta, div_mul_cancel₀ _ hσ.ne',
      show μ - r * T + σ ^ 2 / 2 = -Real.log (1 + σ ^ 4 / 24) by rw [hμ]; ring,
      Real.exp_neg, Real.exp_log hc]
    field_simp
    ring
  have hw (z : ℝ) : 0 ≤ edgeworthWeight 0 4 z := by
    rw [edgeworthWeight_eq]
    nlinarith [sq_nonneg (z ^ 2 - 3)]
  obtain ⟨M, Q, hM, -, hprice⟩ :=
    exists_isStockPriceModel_price_eq_edgeworthCallIntegral hS₀ hσ hT hw hmean K
  refine ⟨μ, M, Q, hM, ?_⟩
  rw [hprice, edgeworthCallIntegral_eq hS₀ hK hσ]
  ring

end MathFinLib.Examples.FatTailedCall
