/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Contracts.Instruments.PhysicalOfftake
public import MathFinLib.Pricing.Market

/-!
# Market prices for minimum offtake and conversion tolling

The same settlement deflator applies to the metered purchase and the mandatory shortfall.
For tolling, a fee reduction buys the fee difference in the exercise states when the fee change
crosses no observed margin. Both identities use integrability of settlement-discounted inputs.
The meter can be supplied separately from traded prices to `Contract.value`. The `Market.price`
specialization reads it from the market's asset slots. These identities do not determine a
valuation law or certify it as a pricing measure.

## Main results

* `MinimumOfftake.value_contract`: cash value of metered deliveries and the shortfall.
* `Market.price_minimumOfftake`: specialization to a meter read from the asset slots.
* `Market.price_conversionTolling_fee_saving`: a fee saving priced as a settlement digital.

## References

* [P. Bilokon, *The Contract Is Not the Model*][Bilokon2026], contract/model separation.
* [E. Kirk, *Correlation in the energy markets*][Kirk1995], energy spread options.

## Tags

minimum offtake, take-or-pay, conversion tolling, fee comparison, MSC 91G20, JEL G13
-/

@[expose] public section

open MeasureTheory MathFinLib.Contracts
open scoped NNReal

namespace MathFinLib.Contracts

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The mandatory top-up is valued separately from the cash for deliveries. `X` can be a
metering feed distinct from the traded assets that determine `Q` and the deflator `D`. -/
theorem MinimumOfftake.value_contract (p : MinimumOfftake ι) (Q : Measure Ω)
    (D : ℝ≥0 → Ω → ℝ) (X : ι → ℝ≥0 → Ω → ℝ)
    (hD₀ : ∀ ω, 0 ≤ D p.payment ω) (hD : Integrable (D p.payment) Q)
    (hMeter : Integrable (fun ω ↦ D p.payment ω * X p.meter p.fixing ω) Q) :
    p.contract.value Q D X = p.meteredPurchase.value Q D X + p.shortfallTopUp.value Q D X := by
  unfold MinimumOfftake.contract
  apply Contract.value_both
  · simpa only [MinimumOfftake.meteredPurchase, Contract.pathPV_scale, Contract.pathPV_pay,
      Payoff.eval, scenarioAt] using hMeter.const_mul (p.unitPrice : ℝ)
  · have h := ((hD.mul_const (p.minimum : ℝ)).sub hMeter).pos_part
    simpa only [MinimumOfftake.shortfallTopUp, Contract.pathPV_scale, Contract.pathPV_pay,
      Payoff.put, Payoff.eval, scenarioAt, mul_max_of_nonneg _ _ (hD₀ _),
      mul_sub, mul_zero, Pi.sub_apply] using h.const_mul (p.unitPrice : ℝ)

end MathFinLib.Contracts

namespace MathFinLib.Market

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω} (M : Market ι Ω) (Q : Measure Ω)

/-- The same valuation when the meter is read from `M.asset`. -/
theorem price_minimumOfftake (p : MinimumOfftake ι)
    (hD : Integrable (M.deflator p.payment) Q)
    (hMeter : Integrable (fun ω ↦ M.deflator p.payment ω * M.asset p.meter p.fixing ω) Q) :
    M.price Q p.contract = M.price Q p.meteredPurchase + M.price Q p.shortfallTopUp := by
  simpa only [price_contract] using
    p.value_contract Q M.deflator M.asset (fun ω ↦ (M.deflator_pos p.payment ω).le) hD hMeter

/-- If the gross margin lies outside the open fee band almost surely, lowering the fee buys the
fee difference only in the states that profitably exercise at the lower fee. An endpoint where
the higher-fee holder is indifferent is allowed. -/
theorem price_conversionTolling_fee_saving (p : ConversionTolling ι) {lo hi : ℝ} (hfee : lo ≤ hi)
    (hD : Integrable (M.deflator p.payment) Q)
    (hMargin : Integrable (fun ω ↦ M.deflator p.payment ω *
      p.grossMargin.eval (scenarioAt M.asset ω)) Q)
    (hband : ∀ᵐ ω ∂Q, p.grossMargin.eval (scenarioAt M.asset ω) ≤ lo ∨
      hi ≤ p.grossMargin.eval (scenarioAt M.asset ω)) :
    M.price Q (p.contract lo) - M.price Q (p.contract hi) =
      (hi - lo) * M.price Q (.pay p.payment (.indicatorLt (.const lo) p.grossMargin)) := by
  have hint (fee : ℝ) : Integrable (fun ω ↦ M.deflator p.payment ω *
      max (p.grossMargin.eval (scenarioAt M.asset ω) - fee) 0) Q := by
    simpa only [mul_max_of_nonneg _ _ (M.deflator_pos p.payment _).le, mul_sub, mul_zero,
      Pi.sub_apply] using (hMargin.sub (hD.mul_const fee)).pos_part
  simp only [ConversionTolling.contract, price_contract, Contract.value_pay, Payoff.call,
    Payoff.eval]
  rw [← integral_sub (hint lo) (hint hi), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hband] with ω hω
  let g := p.grossMargin.eval (scenarioAt M.asset ω)
  let d := M.deflator p.payment ω
  change d * max (g - lo) 0 - d * max (g - hi) 0 = (hi - lo) * (d * if lo < g then 1 else 0)
  by_cases h : lo < g
  · have hu := hω.resolve_left (not_le.mpr h)
    rw [max_eq_left (sub_nonneg.mpr h.le), max_eq_left (sub_nonneg.mpr hu), ite_eq_left h]
    ring
  · have hl := le_of_not_gt h
    rw [max_eq_right (sub_nonpos.mpr hl), max_eq_right (sub_nonpos.mpr (hl.trans hfee)),
      ite_eq_right h, mul_zero, sub_self, mul_zero]

end MathFinLib.Market
