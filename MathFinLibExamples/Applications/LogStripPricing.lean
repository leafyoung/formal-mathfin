/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib
public import MathFinLibExamples.Applications.SpxVixDeskData

/-!
# Pricing the log strip in a two-state market

Take the synthetic normalized terminal SPX law with mass `2/3` at `1/2` and `1/3` at
`2`. In cash units the underlying starts at `1` and settles at `1` or `4` in two years.
With rate `log 2 / 2`, its discount is `1/2` and its forward is `2`. The log position costs
`log 2 / 6`, which also equals the full strip of discounted options. Carried to settlement,
the price is `log 2 / 3`, at most the rational checker's `29/125` log ask. These are synthetic
values, not market quotes, and the application checks only the log input, not a VIX mark.

## Main definitions

* `market`: the existing one-date market instantiated with the two-state terminal asset.

## Main results

* `terminalSPXLaw_prices_market`, `forward_and_normalized_law`: the law prices the market;
  normalization by the forward recovers the input law.
* `price_eq_log_two_div_six`, `strip_eq_log_two_div_six`: the exact discounted log price and strip.
* `book_log_input`: the checker's ask bounds the undiscounted price in the same units.

## References

* [P. Carr and D. Madan, *Towards a theory of volatility trading*][CarrMadan1998]
* [J. Guyon, *Dispersion-constrained martingale Schrödinger problems and the exact joint S&P
  500/VIX smile calibration puzzle*][Guyon2024], §§3–4 and §7.

## Tags

log contract, option strip, finite market, SPX, VIX, JEL G13, MSC 91G20
-/

@[expose] public section

open MeasureTheory Set MathFinLib.Contracts MathFinLib.SpxVix
open MathFinLib.Examples.SpxVixQuoteConflict
  (D terminalSPXLaw terminal_support integrable_terminalSPXLaw spx_forward_and_call spx_scaledLog_eq_D)
open scoped NNReal

namespace MathFinLib.Examples.LogStripPricing

/-- The normalized outcome `x` is paid as `2x` at the two-year maturity. -/
noncomputable def market : Market Unit ℝ :=
  Market.oneDate terminalSPXLaw (X := fun x ↦ 2 * x) (by fun_prop) 1 (Real.log 2 / 2) 2

private theorem terminal_asset (x : ℝ) : market.asset () 2 x = 2 * x :=
  Market.asset_oneDate_self _ _ _ _ _ x

private theorem money_market : market.IsMoneyMarket (Real.log 2 / 2) :=
  Market.isMoneyMarket_oneDate _ _ _ _ _

private theorem compounding : Real.exp ((Real.log 2 / 2) * ((2 : ℝ≥0) : ℝ)) = 2 := by
  rw [show (Real.log 2 / 2) * ((2 : ℝ≥0) : ℝ) = Real.log 2 by norm_num,
    Real.exp_log (by norm_num)]

private theorem discount : Real.exp (-(Real.log 2 / 2) * ((2 : ℝ≥0) : ℝ)) = 1 / 2 := by
  simp only [neg_mul, Real.exp_neg, compounding, one_div]

/-- Equivalence holds by taking the reference measure itself; the discounted terminal mean
is the initial spot, so the deflated asset is a martingale up to maturity. -/
theorem terminalSPXLaw_prices_market : market.IsPricingMeasure 2 terminalSPXLaw := by
  refine Market.isPricingMeasure_oneDate Measure.AbsolutelyContinuous.rfl
    Measure.AbsolutelyContinuous.rfl (integrable_terminalSPXLaw _) ?_
  rw [integral_const_mul, spx_forward_and_call.1, compounding, mul_one, one_mul]

/-- The forward is `2` in cash units. Dividing the terminal asset by it recovers the
normalized SPX input and hence its forward of `1`. -/
theorem forward_and_normalized_law :
    (∫ x, market.asset () 2 x ∂terminalSPXLaw) = 2 ∧
      terminalSPXLaw.map (fun x ↦ market.asset () 2 x / 2) = terminalSPXLaw := by
  constructor
  · simp only [terminal_asset]
    rw [integral_const_mul, spx_forward_and_call.1, mul_one]
  · rw [show (fun x ↦ market.asset () 2 x / 2) = id by
          funext x
          rw [terminal_asset, id_eq]
          ring, Measure.map_id]

private theorem asset_pos : ∀ᵐ x ∂terminalSPXLaw, 0 < market.asset () 2 x :=
  terminal_support.mono fun x hx ↦ by
    rw [terminal_asset]
    exact mul_pos (by norm_num) ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hx.1)

private theorem log_integrable : Integrable (fun x ↦ Real.log (market.asset () 2 x)) terminalSPXLaw :=
  integrable_terminalSPXLaw _

/-- The normalized negative-log mean `log 2 / 3` is discounted by `1/2`. The variance
notional `2/τ` at this maturity is `1`. -/
theorem price_eq_log_two_div_six :
    market.price terminalSPXLaw (TerminalClaim.shortLog 2 2 1) = Real.log 2 / 6 := by
  have h := (terminalSPXLaw_prices_market.integral_normalizedAsset_eq_undiscounted_price_shortLog
    money_market asset_pos forward_and_normalized_law.1 log_integrable (2 / 2)).2
  rw [forward_and_normalized_law.2, spx_scaledLog_eq_D, compounding] at h
  norm_num at h
  unfold D at h
  linarith only [h]

/-- The full weighted strip of options in cash units has the same exact present value. -/
theorem strip_eq_log_two_div_six :
    (∫ K in Ioc 0 2, market.price terminalSPXLaw (europeanPut K 2) / K ^ 2) +
      (∫ K in Ioi 2, market.price terminalSPXLaw (europeanCall K 2) / K ^ 2) =
        Real.log 2 / 6 := by
  simpa only [one_mul, price_eq_log_two_div_six] using
    (terminalSPXLaw_prices_market.price_shortLog_eq_strip money_market asset_pos
      forward_and_normalized_law.1 log_integrable 1).symm

/-- The rational log ask `29/125` bounds this market's log value in forward units. Equivalently,
it caps the cash present value at `29/250`; this does not attest to any settlement mark. -/
theorem book_log_input (q : RationalQuoteBook) (ht : q.tenor = 2) (hask : q.logAsk = 29 / 125) :
    (∫ y, -(2 / (q.tenor : ℝ)) * Real.log y
      ∂(terminalSPXLaw.map (fun x ↦ market.asset () 2 x / 2))) ≤ (q.logAsk : ℝ) := by
  apply (q.logAsk_iff_price_shortLog terminalSPXLaw_prices_market money_market asset_pos
    forward_and_normalized_law.1 log_integrable).2
  have hlog2 : Real.log 2 ≤ (87 / 125 : ℝ) := by
    have h := (rationalLogBounds_spec 6 (show (0 : ℚ) < 2 by decide)).2
    have hu : (rationalLogBounds 6 2).2 ≤ (87 / 125 : ℚ) := by decide +kernel
    have hu' : ((rationalLogBounds 6 2).2 : ℝ) ≤ ((87 / 125 : ℚ) : ℝ) := Rat.cast_le.2 hu
    push_cast at hu'
    norm_num only [Rat.cast_ofNat] at h
    exact h.trans hu'
  rw [discount, ht, hask]
  norm_num [price_eq_log_two_div_six]
  linarith only [hlog2]

end MathFinLib.Examples.LogStripPricing
