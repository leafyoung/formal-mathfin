/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib
public import MathFinLibExamples.Applications.FairCoin

/-!
# What do separate delivery floors cost?

Two delivery periods have floors of 3 and 9 units. Each period delivers 8 units in the high
state or 2 in the low state. Only cash is traded; the revealed volumes are a separate
observation feed. All units cost 4, and both invoices settle
on date 2, so changing to a pooled floor of 12 changes only the treatment of shortfalls. The
first period's surplus can offset one untaken unit in the second period in the high state.
The price of using the two separate floors is 58, versus 56 for the pooled obligation.

## Main results

* `separate_and_pooled_quotes`: quotes the two invoices under the same pricing law.

## References

* [P. Bilokon, *The Contract Is Not the Model*][Bilokon2026], contract/model separation.

## Tags

delivery floor, pooling, take-or-pay, metered volume, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.Examples.MinimumOfftake

open MeasureTheory MathFinLib.Contracts
open scoped NNReal

/-- Cash is the only market asset. The filtration can still reveal a volume. -/
noncomputable def market : Market Unit Bool :=
  { FairCoin.market with
    asset := fun _ _ _ ↦ 1
    asset_adapted := fun _ _ ↦ stronglyMeasurable_const }

/-- The metering feed uses the same two-state revelation dates, not the cash asset slots. -/
noncomputable def delivered : Unit → ℝ≥0 → Bool → ℝ := FairCoin.market.asset

/-- The metering feed is available without trading a claim on it. -/
theorem delivered_adapted (i : Unit) : StronglyAdapted market.𝓕 (delivered i) :=
  FairCoin.market.asset_adapted i

/-- The fair law prices the cash market without any martingale requirement on the volume feed. -/
theorem pricingLaw : market.IsPricingMeasure 2 FairCoin.law := by
  have h := FairCoin.isPricingMeasure_law
  refine ⟨h.isProb, h.ac, h.ac', fun _ ↦ ?_⟩
  have he : (fun t ↦ market.deflated () (min t 2)) = fun _ _ ↦ 1 := by
    funext t ω
    simp [market, Market.deflated, FairCoin.numeraire_eq]
  rw [he]
  exact martingale_const _ _ _

private theorem deflator_eq (t : ℝ≥0) (ω : Bool) : market.deflator t ω = 1 :=
  FairCoin.deflator_eq t ω

/-- The first period is metered on date 1 but settled on date 2. -/
def firstDelivery : Contracts.MinimumOfftake Unit :=
  ⟨(), 1, 2, by norm_num, 3, 4⟩

/-- The second period is metered and settled on date 2. -/
def secondDelivery : Contracts.MinimumOfftake Unit :=
  ⟨(), 2, 2, le_rfl, 9, 4⟩

/-- The alternative bills the actual total, subject to just one floor on date 2. -/
def pooledBill : Contract Unit :=
  .pay 2 (.mul (.const 4) (.max (.add (.obs () 1) (.obs () 2)) (.const 12)))

/-- Under the fair pricing law, pooling saves two currency units in present value. -/
theorem separate_and_pooled_quotes :
    market.IsPricingMeasure 2 FairCoin.law ∧
    firstDelivery.contract.value FairCoin.law market.deflator delivered +
      secondDelivery.contract.value FairCoin.law market.deflator delivered = 58 ∧
    pooledBill.value FairCoin.law market.deflator delivered = 56 := by
  have hd (t : ℝ≥0) (ω : Bool) : 0 ≤ market.deflator t ω := (market.deflator_pos t ω).le
  refine ⟨pricingLaw, ?_, ?_⟩
  · rw [firstDelivery.value_contract FairCoin.law market.deflator delivered (hd _)
          Integrable.of_finite Integrable.of_finite,
      secondDelivery.value_contract FairCoin.law market.deflator delivered (hd _)
          Integrable.of_finite Integrable.of_finite]
    simp only [Contracts.MinimumOfftake.meteredPurchase, Contracts.MinimumOfftake.shortfallTopUp,
      firstDelivery, secondDelivery, Payoff.put, Contract.value_scale, delivered,
      Contract.value_pay, Payoff.eval, scenarioAt, deflator_eq,
      FairCoin.asset_of_one_le le_rfl, FairCoin.asset_of_one_le (by norm_num : (1 : ℝ≥0) ≤ 2),
      one_mul, FairCoin.integral_eq]
    norm_num [FairCoin.stockValue]
  · simp only [pooledBill, Contract.value_pay, Payoff.eval, scenarioAt, delivered,
      deflator_eq, FairCoin.asset_of_one_le le_rfl,
      FairCoin.asset_of_one_le (by norm_num : (1 : ℝ≥0) ≤ 2), one_mul, FairCoin.integral_eq]
    norm_num [FairCoin.stockValue]

end MathFinLib.Examples.MinimumOfftake
