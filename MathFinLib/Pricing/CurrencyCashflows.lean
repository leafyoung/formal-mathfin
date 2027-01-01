/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.DynamicValueNumeraire

/-!
# Settlement and valuation of cross-currency cash flows

A domestic payer pays a signed domestic schedule and receives a signed foreign schedule. Each
foreign amount is converted at the exchange rate for its own settlement date, not at an earlier
coupon fixing. With `X` quoted in domestic per foreign unit, the traded domestic value of the
foreign account is `X * Nf`. Changing numéraire to this traded asset preserves the domestic value
of the converted leg and leaves a factor of `X 0` in the deflator calculation. The foreign model
values exactly the same foreign amounts at exactly the same dates, under the changed law.

Unlike a deterministic fixed-for-fixed formula, the amounts and exchange rate can be stochastic.
This is a two-account valuation, not a model of collateral choice, funding basis or credit risk.

## Main definitions

* `Contracts.currencyConvertedLeg`: one foreign leg, with each payment converted at settlement.
* `Contracts.crossCurrencySwap`: receive the converted leg and pay the domestic leg.

## Main results

* `Market.IsPricingMeasure.inForeignCurrency`: the numéraire law prices the foreign-currency view
  of the same market.
* `Market.price_currencyConvertedLeg`, `Market.price_crossCurrencySwap`: canonical time-zero prices
  of the converted leg and the domestic-payer swap.

## References

* [H. Geman, N. El Karoui and J.-C. Rochet, *Changes of numéraire, changes of probability measure
  and option pricing*][GemanElKarouiRochet1995], Theorem 1.
* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], ch. 7.

## Tags

cross-currency swap, settlement, foreign exchange, change of numéraire, MSC 91G15, JEL F31
-/

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

namespace MathFinLib.Contracts

variable {ι : Type*}

/-- A signed foreign schedule in domestic currency: at each `dates i`, pay the foreign amount
`a i` times the FX quote for `dates i`. The payoff expression `fx t` supplies the settlement
quote, which may be read directly or computed from observables. -/
noncomputable def currencyConvertedLeg (dates : ℕ → ℝ≥0) (fx : ℝ≥0 → Payoff ι)
    (a : ℕ → Payoff ι) (n : ℕ) : Contract ι :=
  payFlows dates (fun i ↦ (fx (dates i)).mul (a i)) n

/-- The domestic-payer cross-currency swap. Receive the signed foreign amounts, converted
separately at each foreign settlement, and pay the signed domestic amounts on their own dates. -/
noncomputable def crossCurrencySwap (fx : ℝ≥0 → Payoff ι)
    (td : ℕ → ℝ≥0) (ad : ℕ → Payoff ι) (nd : ℕ)
    (tf : ℕ → ℝ≥0) (af : ℕ → Payoff ι) (nf : ℕ) : Contract ι :=
  .both (currencyConvertedLeg tf fx af nf) (.scale (-1) (payFlows td ad nd))

/-- The swap pays the foreign list multiplied by settlement FX, then the negated domestic list.
Listing one leg first does not change any payment date. -/
theorem cashflows_crossCurrencySwap (s : Scenario ι) (fx : ℝ≥0 → Payoff ι)
    (td : ℕ → ℝ≥0) (ad : ℕ → Payoff ι) (nd : ℕ)
    (tf : ℕ → ℝ≥0) (af : ℕ → Payoff ι) (nf : ℕ) :
    (crossCurrencySwap fx td ad nd tf af nf).cashflows s =
      ((List.range nf).map fun i ↦ (tf i, (fx (tf i)).eval s * (af i).eval s)) ++
      ((List.range nd).map fun i ↦ (td i, -(ad i).eval s)) := by
  simp [crossCurrencySwap, currencyConvertedLeg, Contract.cashflows, cashflows_payFlows,
    Payoff.eval, List.map_map, Function.comp_def]

end MathFinLib.Contracts

namespace MathFinLib.Market

open Contracts

variable {ι κ Ω : Type*} {m : MeasurableSpace Ω} {M : Market ι Ω} {F : Market κ Ω}
    {Q : Measure Ω} {T : ℝ≥0} {k : ι} {X : ℝ≥0 → Ω → ℝ} {b₀ f₀ x₀ : ℝ}

private theorem currencyAccount_pos (hX : ∀ t ω, 0 < X t ω)
    (hk : ∀ t ω, M.asset k t ω = X t ω * F.numeraire t ω) (t : ℝ≥0) (ω : Ω) :
    0 < M.asset k t ω := hk t ω ▸ mul_pos (hX t ω) (F.numeraire_pos t ω)

private theorem currencyAccount_zero (hk : ∀ t ω, M.asset k t ω = X t ω * F.numeraire t ω)
    (hX₀ : ∀ ω, X 0 ω = x₀) (hF₀ : ∀ ω, F.numeraire 0 ω = f₀) (ω : Ω) :
    M.asset k 0 ω = x₀ * f₀ := by rw [hk, hX₀, hF₀]

/-- If both markets trade the same assets, with the same information and reference law, and
`M` quotes their values in domestic currency while `F` quotes in foreign currency, the foreign
account numéraire law prices `F`. The traded asset `k` is the domestic value of the foreign
account, so its discounted martingale property comes from the domestic pricing measure. -/
theorem IsPricingMeasure.inForeignCurrency {F : Market ι Ω}
    (hQ : M.IsPricingMeasure T Q) (hP : F.P = M.P) (h𝓕 : F.𝓕 = M.𝓕)
    (hX : ∀ t ω, 0 < X t ω)
    (hk : ∀ t ω, M.asset k t ω = X t ω * F.numeraire t ω)
    (hassets : ∀ i t, t ≤ T → ∀ ω, M.asset i t ω = X t ω * F.asset i t ω)
    (hB₀ : ∀ ω, M.numeraire 0 ω = b₀) (hF₀ : ∀ ω, F.numeraire 0 ω = f₀)
    (hX₀ : ∀ ω, X 0 ω = x₀) :
    F.IsPricingMeasure T (numeraireMeasure Q (M.numeraire T) (M.asset k T) b₀ (x₀ * f₀)) := by
  refine (hQ.withNumeraire (currencyAccount_pos hX hk) (M.asset_adapted k) hB₀
    (currencyAccount_zero hk hX₀ hF₀) (hQ.martingale k)).congr hP h𝓕 fun i t ht ↦ ?_
  funext ω
  change F.asset i t ω / F.numeraire t ω = M.asset i t ω / M.asset k t ω
  rw [hassets i t ht ω, hk, mul_div_mul_left _ _ (hX t ω).ne']

/-- Whole-leg currency conversion at time zero. In the domestic model the FX formula reads
`X` at each settlement and the foreign amount agrees state by state with the one in `F`.
`X` is positive, the initial exchange rate and account balances are positive constants, and
`k` trades the foreign account in domestic units. The converted payments are known at their
dates and integrable after domestic discounting; the unconverted payments inherit discounted
integrability under the foreign-account numéraire law. No sign restriction is imposed on amounts.
When `F` is a currency view of `M`, `IsPricingMeasure.inForeignCurrency` certifies its law. -/
theorem price_currencyConvertedLeg (hQ : M.IsPricingMeasure T Q)
    (hX : ∀ t ω, 0 < X t ω) (hk : ∀ t ω, M.asset k t ω = X t ω * F.numeraire t ω)
    (hB₀ : ∀ ω, M.numeraire 0 ω = b₀) (hF₀ : ∀ ω, F.numeraire 0 ω = f₀)
    (hX₀ : ∀ ω, X 0 ω = x₀)
    (dates : ℕ → ℝ≥0) (fx : ℝ≥0 → Payoff ι) (a : ℕ → Payoff ι) (aF : ℕ → Payoff κ) (n : ℕ)
    (hdates : ∀ i < n, dates i ≤ T)
    (hobs : ∀ i < n, ∀ p ∈ ((fx (dates i)).mul (a i)).obsList, p.2 ≤ dates i)
    (hfx : ∀ i < n, ∀ ω, (fx (dates i)).eval (scenarioAt M.asset ω) = X (dates i) ω)
    (ha : ∀ i < n, ∀ ω, (a i).eval (scenarioAt M.asset ω) = (aF i).eval (scenarioAt F.asset ω))
    (hint : ∀ i < n, Integrable (fun ω ↦ M.deflator (dates i) ω *
      ((fx (dates i)).mul (a i)).eval (scenarioAt M.asset ω)) Q) :
    M.price Q (currencyConvertedLeg dates fx a n) =
      x₀ * F.price (numeraireMeasure Q (M.numeraire T) (M.asset k T) b₀ (x₀ * f₀))
        (payFlows dates aF n) := by
  let := hQ.isProb
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure Q
  have hx₀ : 0 < x₀ := hX₀ ω₀ ▸ hX 0 ω₀
  let A := M.withNumeraire (M.asset k) (currencyAccount_pos hX hk) (M.asset_adapted k)
  let QF := numeraireMeasure Q (M.numeraire T) (M.asset k T) b₀ (x₀ * f₀)
  let c := fun i ↦ (fx (dates i)).mul (a i)
  have h₀ := currencyAccount_zero hk hX₀ hF₀
  have hchange : A.price QF (payFlows dates c n) = M.price Q (payFlows dates c n) :=
    price_payFlows_withNumeraire (currencyAccount_pos hX hk) (M.asset_adapted k) hB₀ h₀
      (hQ.martingale k) dates c n hdates hobs hint
  have hscaled (i : ℕ) (hi : i < n) (ω : Ω) :
      A.deflator (dates i) ω * (c i).eval (scenarioAt A.asset ω) =
        x₀ * (F.deflator (dates i) ω * (aF i).eval (scenarioAt F.asset ω)) := by
    change M.asset k 0 ω / M.asset k (dates i) ω *
      ((fx (dates i)).eval (scenarioAt M.asset ω) * (a i).eval (scenarioAt M.asset ω)) = _
    rw [h₀, hk, hfx i hi, ha i hi, deflator, hF₀]
    field_simp [(hX (dates i) ω).ne', (F.numeraire_pos (dates i) ω).ne']
  have hintA (i : ℕ) (hi : i < n) : Integrable (fun ω ↦
      A.deflator (dates i) ω * (c i).eval (scenarioAt A.asset ω)) QF :=
    (integrable_deflator_mul_withNumeraire_iff (currencyAccount_pos hX hk) (M.asset_adapted k)
      hB₀ h₀ (hQ.martingale k) (hdates i hi)
      ((c i).measurable_eval_of_obsList_le M.asset (fun j t ↦ (M.asset_adapted j t).measurable)
        (hobs i hi)).stronglyMeasurable).2 (hint i hi)
  have hintF (i : ℕ) (hi : i < n) : Integrable (fun ω ↦
      F.deflator (dates i) ω * (aF i).eval (scenarioAt F.asset ω)) QF := by
    refine ((hintA i hi).const_mul x₀⁻¹).congr (.of_forall fun ω ↦ ?_)
    change x₀⁻¹ * (A.deflator (dates i) ω * (c i).eval (scenarioAt A.asset ω)) = _
    rw [hscaled i hi, ← mul_assoc, inv_mul_cancel₀ hx₀.ne', one_mul]
  change M.price Q (payFlows dates c n) = x₀ * F.price QF (payFlows dates aF n)
  rw [← hchange, price_contract, price_contract, Contract.value_payFlows _ _ _ _ _ _ hintA,
    Contract.value_payFlows _ _ _ _ _ _ hintF, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Contract.value_pay, Contract.value_pay, ← integral_const_mul]
  exact integral_congr_ae (.of_forall (hscaled i (Finset.mem_range.1 hi)))

/-- The domestic-payer swap is worth spot times the foreign price of the same settled foreign
amounts under the foreign-account law, less the domestic price of the domestic amounts. The two
legs may have different payment dates and lengths. Both legs must be integrable when discounted
(the foreign leg after conversion at settlement). Only the foreign leg changes numéraire: for
valuation through `T`, the domestic payments should also be dated through `T` and known by their
own settlement dates, but neither condition is needed for this decomposition. -/
theorem price_crossCurrencySwap (hQ : M.IsPricingMeasure T Q)
    (hX : ∀ t ω, 0 < X t ω) (hk : ∀ t ω, M.asset k t ω = X t ω * F.numeraire t ω)
    (hB₀ : ∀ ω, M.numeraire 0 ω = b₀) (hF₀ : ∀ ω, F.numeraire 0 ω = f₀)
    (hX₀ : ∀ ω, X 0 ω = x₀) (fx : ℝ≥0 → Payoff ι)
    (td : ℕ → ℝ≥0) (ad : ℕ → Payoff ι) (nd : ℕ)
    (tf : ℕ → ℝ≥0) (af : ℕ → Payoff ι) (aF : ℕ → Payoff κ) (nf : ℕ)
    (hdates : ∀ i < nf, tf i ≤ T)
    (hobs : ∀ i < nf, ∀ p ∈ ((fx (tf i)).mul (af i)).obsList, p.2 ≤ tf i)
    (hfx : ∀ i < nf, ∀ ω, (fx (tf i)).eval (scenarioAt M.asset ω) = X (tf i) ω)
    (ha : ∀ i < nf, ∀ ω, (af i).eval (scenarioAt M.asset ω) = (aF i).eval (scenarioAt F.asset ω))
    (hintd : ∀ i < nd, Integrable (fun ω ↦ M.deflator (td i) ω *
      (ad i).eval (scenarioAt M.asset ω)) Q)
    (hintf : ∀ i < nf, Integrable (fun ω ↦ M.deflator (tf i) ω *
      ((fx (tf i)).mul (af i)).eval (scenarioAt M.asset ω)) Q) :
    M.price Q (crossCurrencySwap fx td ad nd tf af nf) =
      x₀ * F.price (numeraireMeasure Q (M.numeraire T) (M.asset k T) b₀ (x₀ * f₀))
        (payFlows tf aF nf) - M.price Q (payFlows td ad nd) := by
  have hd := Contract.integrable_pathPV_payFlows Q M.deflator M.asset td ad nd hintd
  have hf : Integrable (fun ω ↦ (currencyConvertedLeg tf fx af nf).pathPV
      (fun t ↦ M.deflator t ω) (scenarioAt M.asset ω)) Q :=
    Contract.integrable_pathPV_payFlows Q M.deflator M.asset tf _ nf hintf
  have hds : Integrable (fun ω ↦ ((payFlows td ad nd).scale (-1)).pathPV
      (fun t ↦ M.deflator t ω) (scenarioAt M.asset ω)) Q := by
    simpa only [Contract.pathPV_scale] using hd.const_mul (-1)
  simp only [crossCurrencySwap, price_contract]
  rw [Contract.value_both _ _ _ _ _ hf hds, Contract.value_scale, ← price_contract,
    price_currencyConvertedLeg hQ hX hk hB₀ hF₀ hX₀ tf fx af aF nf hdates hobs hfx ha hintf,
    price_contract]
  ring

end MathFinLib.Market
