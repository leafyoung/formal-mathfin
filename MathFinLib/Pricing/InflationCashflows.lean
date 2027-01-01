/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Contracts.Instruments.InflationCashflows
public import MathFinLib.Pricing.ForwardMeasure

/-!
# Settlement-discounted inflation cashflows

The fixed side of a zero-coupon CPI swap is a multiple of the settlement bond; its indexed side
is the discounted *fixing* CPI divided by the known base CPI. The settlement-forward measure, not
the fixing-forward measure, gives the fair growth factor even if payment is delayed. The formulas
are financial prices when the chosen measure prices the market through settlement. A CPI level
or gross growth is read from a modeled observation; the formulas neither price a stochastic CPI
ratio from its two marginal levels nor identify a market built from short-rate and CPI dynamics.

## Main results

* `Market.price_zeroCouponCPISwap`: discounted indexed leg less fixed settlement amount.
* `Market.price_zeroCouponCPISwap_forward`, `Market.price_zeroCouponCPISwap_eq_zero_iff`:
  settlement-forward pricing and the criterion for the break-even annual quote.
* `Market.price_yoyInflationCap`, `Market.price_yoyInflationFloor`: sums of settlement-discounted
  options on the gross growth observed at their respective fixings.
* `Market.price_yoyInflationCap_sub_floor`: the canonical value of cap–floor parity.

## References

* [R. Jarrow and Y. Yildirim, *Pricing Treasury Inflation Protected Securities and Related
  Derivatives using an HJM Model*][JarrowYildirim2003].
* [H. Geman, N. El Karoui and J.-C. Rochet, *Changes of numéraire, changes of probability measure
  and option pricing*][GemanElKarouiRochet1995].

## Tags

CPI swap, year-on-year inflation, settlement lag, forward measure, MSC 91G30, JEL E31
-/

@[expose] public section

open MeasureTheory MathFinLib.Contracts
open scoped BigOperators

namespace MathFinLib.Market

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω} (M : Market ι Ω) (Q : Measure Ω)

/-- The indexed leg uses the CPI fixing but is discounted at the swap's payment date. Both the
settlement deflator and the settlement-discounted observation must be integrable. -/
theorem price_zeroCouponCPISwap (c : InflationFixing ι) (base : {b : ℝ // 0 < b})
    (years : ℕ) (K : ℝ) (hD : Integrable (M.deflator c.payment) Q)
    (hCPI : Integrable (fun ω ↦ M.deflator c.payment ω * M.asset c.index c.fixing ω) Q) :
    M.price Q (zeroCouponCPISwap c base years K) =
      (∫ ω, M.deflator c.payment ω * M.asset c.index c.fixing ω ∂Q) / (base : ℝ) -
        (1 + K) ^ years * M.price Q (zeroCouponBond c.payment) := by
  rw [zeroCouponCPISwap, price_contract, Contract.value_pay, M.price_zeroCouponBond]
  simp only [Payoff.eval, InflationFixing.observation, scenarioAt]
  have h : (fun ω ↦ M.deflator c.payment ω *
      (M.asset c.index c.fixing ω * (base : ℝ)⁻¹ - (1 + K) ^ years)) =
      fun ω ↦ (M.deflator c.payment ω * M.asset c.index c.fixing ω) * (base : ℝ)⁻¹ -
        (1 + K) ^ years * M.deflator c.payment ω := by
    funext ω
    ring
  rw [h, integral_sub (hCPI.mul_const _) (hD.const_mul _), integral_mul_const,
    integral_const_mul, div_eq_mul_inv]

/-- With initial account one, the swap price is the settlement bond price times the difference
of the forward-measure mean of known-base growth and quoted fixed growth. -/
theorem price_zeroCouponCPISwap_forward (c : InflationFixing ι) (base : {b : ℝ // 0 < b})
    (years : ℕ) (K : ℝ) (hQ : M.IsPricingMeasure c.payment Q)
    (hB₀ : ∀ ω, M.numeraire 0 ω = 1) (hD : Integrable (M.deflator c.payment) Q)
    (hCPI : Integrable (fun ω ↦ M.deflator c.payment ω * M.asset c.index c.fixing ω) Q) :
    M.price Q (zeroCouponCPISwap c base years K) = (∫ ω, 1 / M.numeraire c.payment ω ∂Q) *
      ((∫ ω, M.asset c.index c.fixing ω ∂(forwardMeasure Q (M.numeraire c.payment))) /
        (base : ℝ) - (1 + K) ^ years) := by
  have := hQ.isProb
  have hdiscount : M.deflator c.payment = fun ω ↦ 1 / M.numeraire c.payment ω := by
    funext ω
    simp only [deflator, hB₀]
  have hD' : Integrable (fun ω ↦ 1 / M.numeraire c.payment ω) Q := hdiscount ▸ hD
  have hP := integral_one_div_pos (M.numeraire_pos c.payment) hD'
  rw [M.price_zeroCouponCPISwap Q c base years K hD hCPI, M.price_zeroCouponBond]
  simp only [deflator, hB₀]
  have hobs : (fun ω ↦ 1 / M.numeraire c.payment ω * M.asset c.index c.fixing ω) =
      fun ω ↦ M.asset c.index c.fixing ω / M.numeraire c.payment ω := by
    funext ω
    rw [one_div, div_eq_mul_inv, mul_comm]
  rw [hobs, ← forwardMeasure_price (M.asset c.index c.fixing) (M.measurable_numeraire c.payment)
    (M.numeraire_pos c.payment) hP]
  simp only [div_eq_mul_inv]
  ring

/-- A fair quote matches the forward CPI fixing to the known base times the quoted growth. This
supplies the fairness hypothesis of `Inflation.ZCSwap.breakeven_eq` when the real-curve
identification also holds. -/
theorem price_zeroCouponCPISwap_eq_zero_iff (c : InflationFixing ι) (base : {b : ℝ // 0 < b})
    (years : ℕ) (K : ℝ) (hQ : M.IsPricingMeasure c.payment Q)
    (hB₀ : ∀ ω, M.numeraire 0 ω = 1) (hD : Integrable (M.deflator c.payment) Q)
    (hCPI : Integrable (fun ω ↦ M.deflator c.payment ω * M.asset c.index c.fixing ω) Q) :
    M.price Q (zeroCouponCPISwap c base years K) = 0 ↔
      (∫ ω, M.asset c.index c.fixing ω ∂(forwardMeasure Q (M.numeraire c.payment))) =
        (base : ℝ) * (1 + K) ^ years := by
  have := hQ.isProb
  have hdiscount : M.deflator c.payment = fun ω ↦ 1 / M.numeraire c.payment ω := by
    funext ω
    simp only [deflator, hB₀]
  have hD' : Integrable (fun ω ↦ 1 / M.numeraire c.payment ω) Q := hdiscount ▸ hD
  have hP := integral_one_div_pos (M.numeraire_pos c.payment) hD'
  rw [M.price_zeroCouponCPISwap_forward Q c base years K hQ hB₀ hD hCPI, mul_eq_zero,
    or_iff_right hP.ne', sub_eq_zero, div_eq_iff (ne_of_gt base.property),
    mul_comm ((1 + K) ^ years) (base : ℝ)]

private theorem integrable_yoyCall (c : InflationFixing ι) (K : ℝ)
    (hD : Integrable (M.deflator c.payment) Q)
    (hG : Integrable (fun ω ↦ M.deflator c.payment ω * M.asset c.index c.fixing ω) Q) :
    Integrable (fun ω ↦ M.deflator c.payment ω *
      (c.observation.call (1 + K)).eval (scenarioAt M.asset ω)) Q := by
  simpa only [Payoff.eval, InflationFixing.observation, scenarioAt,
    mul_max_of_nonneg _ _ (M.deflator_pos c.payment _).le, mul_zero, mul_sub, Pi.sub_apply] using
    (hG.sub (hD.mul_const (1 + K))).pos_part

private theorem integrable_yoyPut (c : InflationFixing ι) (K : ℝ)
    (hD : Integrable (M.deflator c.payment) Q)
    (hG : Integrable (fun ω ↦ M.deflator c.payment ω * M.asset c.index c.fixing ω) Q) :
    Integrable (fun ω ↦ M.deflator c.payment ω *
      (c.observation.put (1 + K)).eval (scenarioAt M.asset ω)) Q := by
  simpa only [Payoff.eval, InflationFixing.observation, scenarioAt,
    mul_max_of_nonneg _ _ (M.deflator_pos c.payment _).le, mul_zero, mul_sub, Pi.sub_apply] using
    ((hD.mul_const (1 + K)).sub hG).pos_part

/-- Price each caplet using the gross growth actually read by the contract, discounted from its
payment date. Integrability of the deflators and deflated growth suffices for all caplets. -/
theorem price_yoyInflationCap (c : ℕ → InflationFixing ι) (K : ℝ) (n : ℕ)
    (hD : ∀ i < n, Integrable (M.deflator (c i).payment) Q)
    (hG : ∀ i < n, Integrable (fun ω ↦ M.deflator (c i).payment ω *
      M.asset (c i).index (c i).fixing ω) Q) :
    M.price Q (yoyInflationCap c K n) = ∑ i ∈ Finset.range n,
      ∫ ω, M.deflator (c i).payment ω *
        max (M.asset (c i).index (c i).fixing ω - (1 + K)) 0 ∂Q := by
  rw [yoyInflationCap, price_contract, Contract.value_payFlows _ _ _ _ _ _
    (fun i hi ↦ integrable_yoyCall M Q (c i) K (hD i hi) (hG i hi))]
  simp only [Contract.value_pay, Payoff.eval, InflationFixing.observation, scenarioAt]

/-- The floor is a strip of discounted puts on the observed gross growth. -/
theorem price_yoyInflationFloor (c : ℕ → InflationFixing ι) (K : ℝ) (n : ℕ)
    (hD : ∀ i < n, Integrable (M.deflator (c i).payment) Q)
    (hG : ∀ i < n, Integrable (fun ω ↦ M.deflator (c i).payment ω *
      M.asset (c i).index (c i).fixing ω) Q) :
    M.price Q (yoyInflationFloor c K n) = ∑ i ∈ Finset.range n,
      ∫ ω, M.deflator (c i).payment ω *
        max ((1 + K) - M.asset (c i).index (c i).fixing ω) 0 ∂Q := by
  rw [yoyInflationFloor, price_contract, Contract.value_payFlows _ _ _ _ _ _
    (fun i hi ↦ integrable_yoyPut M Q (c i) K (hD i hi) (hG i hi))]
  simp only [Contract.value_pay, Payoff.eval, InflationFixing.observation, scenarioAt]

/-- The price of cap less floor is the value of the signed growth spreads on the same schedule.
The option legs are integrable under the very same hypotheses as for the individual prices. -/
theorem price_yoyInflationCap_sub_floor (c : ℕ → InflationFixing ι) (K : ℝ) (n : ℕ)
    (hD : ∀ i < n, Integrable (M.deflator (c i).payment) Q)
    (hG : ∀ i < n, Integrable (fun ω ↦ M.deflator (c i).payment ω *
      M.asset (c i).index (c i).fixing ω) Q) :
    M.price Q (yoyInflationCap c K n) - M.price Q (yoyInflationFloor c K n) =
      M.price Q (payFlows (fun i ↦ (c i).payment)
        (fun i ↦ (c i).observation.sub (.const (1 + K))) n) :=
  (Contract.value_eq_sub_of_mk_eq Q M.deflator M.asset (mk_yoyInflationCap_sub_floor c K n).symm
    (Contract.integrable_pathPV_payFlows Q M.deflator M.asset _ _ n
      (fun i hi ↦ integrable_yoyCall M Q (c i) K (hD i hi) (hG i hi)))
    (Contract.integrable_pathPV_payFlows Q M.deflator M.asset _ _ n
      (fun i hi ↦ integrable_yoyPut M Q (c i) K (hD i hi) (hG i hi)))).symm

end MathFinLib.Market
