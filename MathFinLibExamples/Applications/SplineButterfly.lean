/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# Can a smooth curve through good call quotes contain an arbitrage?

A desk has four call quotes of one maturity, `12`, `4`, `2`, `0` at the strikes `90`, `100`, `110`,
`120`. They do not rise with the strike and their slopes do not fall, so there is no arbitrage among
them (`isArbitrageFreeQuotes_quotes`). The desk wants prices at the strikes in between and draws the
natural cubic spline, which is twice continuously differentiable.

The spline has the second derivative `0.096` at the strike `100` and `-0.024` at `110` (`moments`).
It prices the strikes `105`, `110`, `115` at `2.55`, `2`, `1.15`, so the butterfly on these strikes
costs `-0.30` (`spline_prices`). A butterfly never pays a negative amount. So no market and no
measure give the three calls the prices of the spline (`not_price_eq_spline`). The straight lines
between the quotes are convex and price the three strikes at `3`, `2`, `1`
(`piecewiseLinear_prices`).

The numbers are chosen to show the effect. Other quotes may give a convex spline. The quotes carry
no bid-ask spread, and nothing is said about maturities or about interpolation in implied
volatility.

## Main results

* `moments`: the second derivatives of every twice differentiable natural spline through the quotes.
* `spline_prices`: the three interpolated prices and the butterfly on them.
* `not_price_eq_spline`: no market has these call prices.
* `piecewiseLinear_prices`: the piecewise-linear interpolant is convex.

## References

* [J. Stoer and R. Bulirsch, *Introduction to Numerical Analysis*][StoerBulirsch2002], §2.4.2
* [N. Kahalé, *An arbitrage-free interpolation of volatilities*][Kahale2004]
* [D. Breeden and R. Litzenberger, *Prices of state-contingent claims implicit in option
  prices*][BreedenLitzenberger1978]

## Tags

cubic spline, call quotes, butterfly arbitrage, interpolation, convexity in strike, JEL G13,
MSC 91G20, MSC 91G60
-/

@[expose] public section

namespace MathFinLib.Examples.SplineButterfly

open MeasureTheory Set
open MathFinLib MathFinLib.CubicSpline MathFinLib.Contracts
open scoped NNReal

/-- The call quotes `12`, `4`, `2`, `0` at the strikes `90`, `100`, `110`, `120`. -/
noncomputable def quotes : Knots 3 where
  node i := 90 + 10 * i
  value i := if i = 0 then 12 else if i = 1 then 4 else if i = 2 then 2 else 0
  node_mono := StrictMono.strictMonoOn (fun a b h ↦ by
    have : (a : ℝ) < b := by exact_mod_cast h
    linarith) _

/-- The quotes contain no arbitrage among themselves. -/
theorem isArbitrageFreeQuotes_quotes : IsArbitrageFreeQuotes quotes where
  prices_anti a _ b hb hab := by
    rw [mem_Iic] at hb
    interval_cases b <;> interval_cases a <;> norm_num [quotes]
  no_butterfly i hi := by
    have : i ≤ 1 := by omega
    interval_cases i <;> norm_num [quotes]

/-- There is a twice continuously differentiable natural spline through the quotes. -/
theorem exists_spline : ∃ M : ℕ → ℝ, M 0 = 0 ∧ M 3 = 0 ∧ ContDiff ℝ 2 (gluedSpline quotes M) := by
  obtain ⟨M, h0, h3, hC, -⟩ := exists_contDiff_gluedSpline quotes (by norm_num)
  exact ⟨M, h0, h3, hC⟩

variable {M : ℕ → ℝ}

/-- The second derivatives of the spline at the inner strikes. -/
theorem moments (h0 : M 0 = 0) (h3 : M 3 = 0) (hC : ContDiff ℝ 2 (gluedSpline quotes M)) :
    M 1 = 0.096 ∧ M 2 = -0.024 := by
  have h := (momentMatrix_mulVec_eq_iff_contDiff quotes (by norm_num) M h0 h3).2 hC
  have e1 := congrFun h ⟨0, by norm_num⟩
  have e2 := congrFun h ⟨1, by norm_num⟩
  rw [momentMatrix_mulVec_apply quotes.node M h0 h3] at e1 e2
  norm_num [mu, lam, rhs, gap, quotes, h0, h3] at e1 e2
  constructor <;> linarith

/-- **The spline prices a butterfly below zero**: the strikes `105`, `110`, `115` get the prices
`2.55`, `2`, `1.15`. -/
theorem spline_prices (h0 : M 0 = 0) (h3 : M 3 = 0) (hC : ContDiff ℝ 2 (gluedSpline quotes M)) :
    gluedSpline quotes M 105 = 2.55 ∧ gluedSpline quotes M 110 = 2 ∧
      gluedSpline quotes M 115 = 1.15 ∧
      gluedSpline quotes M 105 - 2 * gluedSpline quotes M 110 + gluedSpline quotes M 115
        = -0.3 := by
  obtain ⟨h1, h2⟩ := moments h0 h3 hC
  have a : gluedSpline quotes M 105 = 2.55 := by
    rw [gluedSpline_eq_interpSpline quotes M (i := 1) (by norm_num) (t := 105)
      (by constructor <;> norm_num [quotes])]
    norm_num [interpSpline, gap, quotes, h1, h2]
  have b : gluedSpline quotes M 110 = 2 := by
    have h := gluedSpline_node quotes (by norm_num : 1 ≤ 3) M (i := 2) (by norm_num)
    norm_num [quotes] at h
    exact h
  have c : gluedSpline quotes M 115 = 1.15 := by
    rw [gluedSpline_eq_interpSpline quotes M (i := 2) (by norm_num) (t := 115)
      (by constructor <;> norm_num [quotes])]
    norm_num [interpSpline, gap, quotes, h2, h3]
  refine ⟨a, b, c, ?_⟩
  rw [a, b, c]
  norm_num

/-- **No market has the prices of the spline**: whatever the market and the measure, the three calls
of one maturity do not all have the spline values as prices. -/
theorem not_price_eq_spline {Ω : Type*} {mΩ : MeasurableSpace Ω} (X : Market Unit Ω)
    (Q : Measure Ω) (T : ℝ≥0) (h0 : M 0 = 0) (h3 : M 3 = 0)
    (hC : ContDiff ℝ 2 (gluedSpline quotes M)) :
    ¬ (X.price Q (europeanCall 105 T) = gluedSpline quotes M 105 ∧
      X.price Q (europeanCall 110 T) = gluedSpline quotes M 110 ∧
      X.price Q (europeanCall 115 T) = gluedSpline quotes M 115) := by
  obtain ⟨a, b, c, -⟩ := spline_prices h0 h3 hC
  rw [a, b, c]
  rintro ⟨p1, p2, p3⟩
  have hint (K v : ℝ) (h : X.price Q (europeanCall K T) = v) (hv : v ≠ 0) :
      Integrable (fun ω ↦ (europeanCall K T).pathPV (fun t ↦ X.deflator t ω)
        (scenarioAt X.asset ω)) Q := by
    refine .of_integral_ne_zero ?_
    rw [← Contract.value_eq_integral, ← Market.price_contract, h]
    exact hv
  have i1 := hint _ _ p1 (by norm_num)
  have i2 := hint _ _ p2 (by norm_num)
  have i3 := hint _ _ p3 (by norm_num)
  have e : X.price Q (butterfly 110 5 T) = X.price Q (europeanCall 105 T)
      + X.price Q (europeanCall 115 T) + -2 * X.price Q (europeanCall 110 T) := by
    simp only [Market.price_contract]
    rw [butterfly, show (110 : ℝ) - 5 = 105 by norm_num, show (110 : ℝ) + 5 = 115 by norm_num,
      Contract.value_both _ _ _ _ _ ?_ ?_, Contract.value_both _ _ _ _ _ i1 i3,
      Contract.value_scale]
    · simpa only [Contract.pathPV_both, Pi.add_def] using i1.add i3
    · simpa only [Contract.pathPV_scale] using i2.const_mul (-2)
  have h := Market.price_butterfly_nonneg X Q 110 5 T
  rw [e, p1, p2, p3] at h
  norm_num at h

/-- The straight lines between the quotes are convex and price the same strikes at `3`, `2`, `1`. -/
theorem piecewiseLinear_prices :
    ConvexOn ℝ (Icc (quotes.node 0) (quotes.node 3)) (piecewiseLinear quotes.node quotes.value 3) ∧
      piecewiseLinear quotes.node quotes.value 3 105 = 3 ∧
      piecewiseLinear quotes.node quotes.value 3 110 = 2 ∧
      piecewiseLinear quotes.node quotes.value 3 115 = 1 := by
  refine ⟨convexOn_piecewiseLinear (by norm_num) isArbitrageFreeQuotes_quotes, ?_, ?_, ?_⟩ <;>
    norm_num [piecewiseLinear, quotes]

end MathFinLib.Examples.SplineButterfly
