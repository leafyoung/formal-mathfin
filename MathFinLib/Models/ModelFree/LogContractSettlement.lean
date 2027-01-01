/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.ModelFree.ModelFreeVariance
public import MathFinLib.Models.ModelFree.SpxVix.RationalQuoteCheck

/-!
# Cash settlement of the log contract

The claim pays `scale * log (F / S_T)` at `T`. For positive levels this is a short
position in `log S_T`, with a cash amount fixed at inception; changing `F` changes only
that cash amount. Measurable terminal payoffs accommodate the divergence at zero
without changing the finite payoff syntax.

## Main definitions

* `Contracts.TerminalClaim.shortLog`: a scaled short log position at one date.

## Main results

* `Market.IsPricingMeasure.integrable_pathPV_shortLog`: with the money market as numéraire, a
  positive asset and `log S_T` integrable, the discounted cashflow is integrable.
* `Market.IsPricingMeasure.price_shortLog_eq_strip`: at the forward, unit notional costs the
  strip of discounted puts and calls weighted by `1/K²`.
* `Market.IsPricingMeasure.integral_normalizedAsset_eq_undiscounted_price_shortLog`:
  the scaled negative log in forward units is the undiscounted price of that position.
* `SpxVix.RationalQuoteBook.logAsk_iff_price_shortLog`: the checker's log ask bounds the log mean
  exactly when the discounted ask bounds the price of the claim. It does not supply a pathwise
  settlement mark or a settlement-error bound, and is not inferred from finitely many call quotes.

## References

* [P. Carr and D. Madan, *Towards a theory of volatility trading*][CarrMadan1998]
* [J. Guyon, *Dispersion-constrained martingale Schrödinger problems and the exact joint S&P
  500/VIX smile calibration puzzle*][Guyon2024], §§3–4 and §7.

## Tags

log contract, static replication, SPX, VIX, terminal payoff, JEL G13, MSC 91G20
-/

@[expose] public section

open MeasureTheory Set MathFinLib.Contracts
open scoped NNReal

namespace MathFinLib.Contracts

/-- Pays `scale * log (F / S_T)` at `T`. On positive levels this is `-scale * log S_T`
plus the fixed amount `scale * log F`. Positivity and integrability are pricing hypotheses,
not conditions on the measurable cashflow constructor. -/
noncomputable def TerminalClaim.shortLog (T : ℝ≥0) (F scale : ℝ) : TerminalClaim Unit :=
  onAsset () T (fun s ↦ scale * Real.log (F / s))
    ((Real.measurable_log.comp (measurable_const.div measurable_id)).const_mul scale)

end MathFinLib.Contracts

namespace MathFinLib.Market

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {M : Market Unit Ω} {T : ℝ≥0}
  {Q : Measure Ω} {r F : ℝ}

private theorem integrable_log_forward_div_asset [IsFiniteMeasure Q] (hF : 0 < F)
    (hpos : ∀ᵐ x ∂Q, 0 < M.asset () T x)
    (hlog : Integrable (fun x ↦ Real.log (M.asset () T x)) Q) :
    Integrable (fun x ↦ Real.log (F / M.asset () T x)) Q :=
  ((integrable_const (Real.log F)).sub hlog).congr
    (hpos.mono fun _ hx ↦ (Real.log_div hF.ne' hx.ne').symm)

private theorem price_shortLog_eq_integral (hN : M.IsMoneyMarket r) (scale : ℝ) :
    M.price Q (TerminalClaim.shortLog T F scale) =
      Real.exp (-r * T) * (scale * ∫ x, Real.log (F / M.asset () T x) ∂Q) := by
  simp only [price_terminalClaim, TerminalClaim.shortLog, TerminalClaim.onAsset,
    deflator_of_numeraire_exp hN, integral_const_mul]

/-- Under the money-market numéraire, positive levels and integrability of the bare log
suffice for integrability of the discounted short log cashflow. -/
theorem IsPricingMeasure.integrable_pathPV_shortLog (hQ : M.IsPricingMeasure T Q)
    (hN : M.IsMoneyMarket r) (hF : 0 < F) (hpos : ∀ᵐ x ∂Q, 0 < M.asset () T x)
    (hlog : Integrable (fun x ↦ Real.log (M.asset () T x)) Q) (scale : ℝ) :
    Integrable (fun x ↦ HasCashflows.pathPV (fun t ↦ M.deflator t x) (scenarioAt M.asset x)
      (TerminalClaim.shortLog T F scale)) Q := by
  have := hQ.isProb
  simpa only [TerminalClaim.pathPV_eq, TerminalClaim.shortLog, TerminalClaim.onAsset,
    scenarioAt, deflator_of_numeraire_exp hN] using
    ((integrable_log_forward_div_asset hF hpos hlog).const_mul scale).const_mul (Real.exp (-r * T))

/-- **The short log is priced by the option strip.** At the pricing forward `F`, the
present value of the short log position is its notional times the `K⁻²`-weighted strip of
market put and call prices. The strip is integrable by
`IsPricingMeasure.integrableOn_strip_of_integrable_log`. -/
theorem IsPricingMeasure.price_shortLog_eq_strip (hQ : M.IsPricingMeasure T Q)
    (hN : M.IsMoneyMarket r) (hpos : ∀ᵐ x ∂Q, 0 < M.asset () T x)
    (hF : ∫ x, M.asset () T x ∂Q = F)
    (hlog : Integrable (fun x ↦ Real.log (M.asset () T x)) Q) (scale : ℝ) :
    M.price Q (TerminalClaim.shortLog T F scale) =
      scale * ((∫ K in Ioc 0 F, M.price Q (europeanPut K T) / K ^ 2) +
        ∫ K in Ioi F, M.price Q (europeanCall K T) / K ^ 2) := by
  obtain ⟨hP, hC⟩ := hQ.integrableOn_strip_of_integrable_log hN hpos hF hlog
  rw [price_shortLog_eq_integral hN,
    (hQ.integral_log_eq_strip_of_numeraire_exp hN hpos hF hP hC).2,
    mul_left_comm (Real.exp (-r * T)) scale, ← mul_assoc (Real.exp (-r * T)),
    ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul]

/-- Moving to the law of `S_T / F` preserves log integrability. For notional `2 / τ`, the
mean of the negative log scaled in variance units is the price of the same position carried
forward to `T`, not its time-zero present value. -/
theorem IsPricingMeasure.integral_normalizedAsset_eq_undiscounted_price_shortLog
    (hQ : M.IsPricingMeasure T Q) (hN : M.IsMoneyMarket r)
    (hpos : ∀ᵐ x ∂Q, 0 < M.asset () T x) (hF : ∫ x, M.asset () T x ∂Q = F)
    (hlog : Integrable (fun x ↦ Real.log (M.asset () T x)) Q) (scale : ℝ) :
    Integrable Real.log (Q.map (fun x ↦ M.asset () T x / F)) ∧
      (∫ y, -scale * Real.log y ∂(Q.map (fun x ↦ M.asset () T x / F))) =
        Real.exp (r * T) * M.price Q (TerminalClaim.shortLog T F scale) := by
  have := hQ.isProb
  have hFpos : 0 < F := hF ▸ hQ.integral_asset_pos_of_numeraire_exp hN hpos
  have hm := ((M.measurable_asset () T).div_const F).aemeasurable (μ := Q)
  have hneg (x : Ω) (hx : 0 < M.asset () T x) :
      -Real.log (F / M.asset () T x) = Real.log (M.asset () T x / F) := by
    rw [Real.log_div hFpos.ne' hx.ne', Real.log_div hx.ne' hFpos.ne', neg_sub]
  refine ⟨(integrable_map_measure Real.measurable_log.aestronglyMeasurable hm).2
    ((integrable_log_forward_div_asset hFpos hpos hlog).neg.congr (hpos.mono hneg)), ?_⟩
  rw [integral_map hm (Real.measurable_log.const_mul (-scale)).aestronglyMeasurable,
    price_shortLog_eq_integral hN, ← mul_assoc (Real.exp (r * T)), ← Real.exp_add,
    neg_mul, add_neg_cancel, Real.exp_zero, one_mul, ← integral_const_mul]
  exact integral_congr_ae (hpos.mono fun x hx ↦ by simp only [← hneg x hx, neg_mul_neg])

end MathFinLib.Market

namespace MathFinLib.SpxVix

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {M : Market Unit Ω} {T : ℝ≥0}
  {Q : Measure Ω} {r F : ℝ}

/-- The finite-strike checker's terminal log bound in forward units is exactly a bound on
`Market.price` with the ask discounted at the terminal leg's payment date. The checker still
requires the other quote and settlement inputs independently. -/
theorem RationalQuoteBook.logAsk_iff_price_shortLog (q : RationalQuoteBook)
    (hQ : M.IsPricingMeasure T Q) (hN : M.IsMoneyMarket r)
    (hpos : ∀ᵐ x ∂Q, 0 < M.asset () T x) (hF : ∫ x, M.asset () T x ∂Q = F)
    (hlog : Integrable (fun x ↦ Real.log (M.asset () T x)) Q) :
    (∫ y, -(2 / (q.tenor : ℝ)) * Real.log y ∂(Q.map (fun x ↦ M.asset () T x / F))) ≤
        (q.logAsk : ℝ) ↔
      M.price Q (TerminalClaim.shortLog T F (2 / (q.tenor : ℝ))) ≤
        Real.exp (-r * T) * (q.logAsk : ℝ) := by
  rw [(hQ.integral_normalizedAsset_eq_undiscounted_price_shortLog hN hpos hF hlog _).2,
    mul_comm (Real.exp (r * T)), ← le_div_iff₀ (Real.exp_pos (r * T)),
    div_eq_mul_inv (q.logAsk : ℝ), ← Real.exp_neg, ← neg_mul, mul_comm (q.logAsk : ℝ)]

end MathFinLib.SpxVix
