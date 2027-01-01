/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# A monitoring premium from an early high

A deterministic bond maturing at 2 is worth 2 at the earlier date 1 and 1 at maturity.
The account is 2 at date 1 and 1 at both inception and maturity, so the discounted traded
bond is constant. These are synthetic quotes, not an assertion about observed rates.

## Main results

* `earlier_fixing_raises_payoff_and_price`: adding date 1 moves a strike-1 call from worthless
  to a payoff of 1 and strictly increases its market price.
* `repeated_fixings_price`: once both dates are monitored, ordering or duplicating them cannot
  raise or lower the price.

## References

* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], exotic options.

## Tags

lookback, sampling grid, deterministic bond, MSC 91G20, JEL G13
-/

@[expose] public section

open MeasureTheory MathFinLib.Contracts
open scoped NNReal

namespace MathFinLib.Examples.DiscreteLookbackMonitoring

/-- The one-outcome market law. -/
noncomputable def law : Measure Unit := Measure.dirac ()
instance : IsProbabilityMeasure law := by unfold law; infer_instance

/-- A numéraire with value 2 at the extra fixing and value 1 at inception and maturity. -/
noncomputable def account (t : ℝ≥0) : ℝ := if t = 1 then 2 else 1
/-- The deterministic funding account stays strictly positive. -/
theorem account_pos (t : ℝ≥0) : 0 < account t := by
  unfold account
  split_ifs <;> norm_num

/-- The observed underlying is the bond that matures at the option's settlement date. -/
noncomputable def market : Market Unit Unit :=
  Rates.deterministicMarket law account account_pos (fun _ ↦ 2)

/-- The deterministic bond's discounted price is a martingale through date 2. -/
theorem pricingLaw : market.IsPricingMeasure 2 law :=
  Rates.isPricingMeasure_deterministicMarket law account account_pos (fun _ ↦ 2) 2

private theorem payoff (ts : List ℝ≥0) : market.price law (discreteLookbackCall 1 2 ts) =
    (discreteLookbackCall 1 2 ts).pathPV (fun u ↦ market.deflator u ())
      (scenarioAt market.asset ()) := by
  rw [Market.price_contract, Contract.value_eq_integral, law, integral_dirac]

private theorem amounts :
    (discreteLookbackCall 1 2 []).pathPV (fun u ↦ market.deflator u ())
        (scenarioAt market.asset ()) = 0 ∧
    (discreteLookbackCall 1 2 [1]).pathPV (fun u ↦ market.deflator u ())
        (scenarioAt market.asset ()) = 1 := by
  norm_num [discreteLookbackCall, Contract.pathPV_pay, Payoff.obsMax, Payoff.eval, scenarioAt,
    market, Market.deflator, Rates.deterministicMarket, account, max_def,
    show (2 : ℝ≥0) ≠ 1 by norm_num]

/-- The added early fixing changes both the payment and the price. Maturity's deflator is 1. -/
theorem earlier_fixing_raises_payoff_and_price :
    ((discreteLookbackCall 1 2 []).pathPV (fun u ↦ market.deflator u ())
          (scenarioAt market.asset ()) = 0 ∧
      (discreteLookbackCall 1 2 [1]).pathPV (fun u ↦ market.deflator u ())
          (scenarioAt market.asset ()) = 1) ∧
    market.price law (discreteLookbackCall 1 2 []) <
      market.price law (discreteLookbackCall 1 2 [1]) := by
  refine ⟨amounts, ?_⟩
  rw [payoff [], payoff [1], amounts.1, amounts.2]
  exact zero_lt_one

/-- Monitoring all and only dates 1 and 2 gives the same price with reordered or repeated dates. -/
theorem repeated_fixings_price (ts : List ℝ≥0) (h1 : 1 ∈ ts) (h : ∀ u ∈ ts, u = 1 ∨ u = 2) :
    market.price law (discreteLookbackCall 1 2 ts) = 1 := by
  have hle : (2 : ℝ≥0) :: ts ⊆ 2 :: [1] := by
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · simp
    · rcases h u hu with rfl | rfl <;> simp
  have hge : (2 : ℝ≥0) :: [1] ⊆ 2 :: ts := by
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact List.mem_cons_self
    · rcases List.mem_singleton.mp hu with rfl
      exact List.mem_cons_of_mem _ h1
  calc
    market.price law (discreteLookbackCall 1 2 ts) =
        market.price law (discreteLookbackCall 1 2 [1]) :=
      le_antisymm
        (market.price_discreteLookbackCall_mono law 1 hle Integrable.of_finite Integrable.of_finite)
        (market.price_discreteLookbackCall_mono law 1 hge Integrable.of_finite Integrable.of_finite)
    _ = 1 := (payoff [1]).trans amounts.2

end MathFinLib.Examples.DiscreteLookbackMonitoring
