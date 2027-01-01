/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Contracts.Instruments.Options

/-!
# Cash-settled call with a delayed payment

The fixing fixes the call's cash amount; the settlement date controls only when it is paid.
The contract does not bear the underlying's price risk between those dates. A market prices
this contract with the date of settlement's discount factor. For admissible terms the fixing
is no later than settlement.

## Main definitions

* `delayedCashCall`: a call fixed at one date and paid in cash at another.

## References

* [Hull, *Options, Futures, and Other Derivatives*][Hull], option market conventions.

## Tags

cash settlement, fixing date, settlement lag, European option, MSC 91G20
-/

@[expose] public section

open scoped NNReal

namespace MathFinLib.Contracts

/-- Settle `(S_fixing − K)⁺` in cash at `payment`, rather than taking delivery of the asset.
The fixing should be at or before payment. -/
noncomputable def delayedCashCall (K : ℝ) (fixing payment : ℝ≥0) : Contract Unit :=
  .pay payment (europeanCallPayoff K fixing)

end MathFinLib.Contracts
