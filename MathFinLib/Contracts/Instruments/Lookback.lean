/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Contracts.Claim

/-!
# The floating-strike lookback call

The floating-strike lookback call pays, at its maturity `T`, the price of the underlying less the
lowest price observed. The lowest price is the smaller of the minimum `m` recorded before the claim
is valued and the infimum over `[0, T]`. On nonnegative prices the payment is never negative,
because the price at `T` is itself observed.

Nothing here assumes a model. The `Contract` syntax reads finitely many dates, so the claim is an
instance of `HasCashflows`. Its Black–Scholes price is in
`Models/BlackScholes/FloatingLookbackPrice.lean`.

## Main definitions

* `FloatingLookbackCall`: a maturity and the minimum recorded so far.
* `FloatingLookbackCall.lowest`: the lowest price observed by maturity.

## Main results

* `FloatingLookbackCall.pathPV_eq`: the claim pays `s_T` less the lowest price, once.
* `FloatingLookbackCall.lowest_lt_iff`: on nonnegative prices the lowest price is below a level
  `x ≤ m` exactly when some price on `[0, T]` is.
* `FloatingLookbackCall.lowest_le`: on nonnegative prices the lowest price is at most `s_T`.
* `FloatingLookbackCall.lowest_le_runningMin`: the lowest price is at most `m`.
* `FloatingLookbackCall.lowest_nonneg`: on nonnegative prices with `0 ≤ m` it is nonnegative.
* `FloatingLookbackCall.bddBelow_range`: nonnegative prices are bounded below on every window.

## References

* [M. B. Goldman, H. B. Sosin and M. A. Gatto, *Path dependent options: 'Buy at the low,
  sell at the high'*][GoldmanSosinGatto1979]

## Tags

lookback option, floating strike, running minimum, continuous monitoring, MSC 91G20, JEL G13
-/

@[expose] public section

open scoped NNReal

namespace MathFinLib.Contracts

/-- The floating-strike lookback call on one underlying, monitored continuously from the valuation
date `0` to the maturity. -/
structure FloatingLookbackCall where
  /-- The date of the single payment and the end of the monitoring. -/
  maturity : ℝ≥0
  /-- The lowest price recorded up to the valuation date. At inception it is the spot. -/
  runningMin : ℝ

namespace FloatingLookbackCall

/-- The lowest price observed by maturity. The infimum is that of the prices on `[0, T]` when they
are bounded below, as nonnegative prices are; otherwise the real infimum is `0` by convention. -/
noncomputable def lowest (c : FloatingLookbackCall) (s : Scenario Unit) : ℝ :=
  min c.runningMin (⨅ t : Set.Iic c.maturity, s () t)

noncomputable instance : HasCashflows Unit FloatingLookbackCall where
  cashflows c s := [(c.maturity, s () c.maturity - c.lowest s)]

/-- The lookback call pays once, at maturity, the price less the lowest price observed. -/
@[simp] theorem pathPV_eq (c : FloatingLookbackCall) (D : ℝ≥0 → ℝ) (s : Scenario Unit) :
    HasCashflows.pathPV D s c = D c.maturity * (s () c.maturity - c.lowest s) := by
  simp [HasCashflows.pathPV, HasCashflows.cashflows]

/-- The lowest price is at most the minimum recorded so far. -/
theorem lowest_le_runningMin (c : FloatingLookbackCall) (s : Scenario Unit) :
    c.lowest s ≤ c.runningMin :=
  min_le_left _ _

/-- On nonnegative prices, with a nonnegative recorded minimum, the lowest price is nonnegative. -/
theorem lowest_nonneg (c : FloatingLookbackCall) (hm : 0 ≤ c.runningMin) {s : Scenario Unit}
    (hs : ∀ t, 0 ≤ s () t) : 0 ≤ c.lowest s :=
  le_min hm (Real.iInf_nonneg fun t ↦ hs t)

/-- Nonnegative prices are bounded below on every window. -/
theorem bddBelow_range {s : Scenario Unit} (hs : ∀ t, 0 ≤ s () t) (T : ℝ≥0) :
    BddBelow (Set.range fun t : Set.Iic T ↦ s () t) :=
  ⟨0, by rintro _ ⟨t, rfl⟩; exact hs t⟩

/-- On nonnegative prices the lowest price is at most the price at maturity, so the payment is
nonnegative. -/
theorem lowest_le (c : FloatingLookbackCall) {s : Scenario Unit} (hs : ∀ t, 0 ≤ s () t) :
    c.lowest s ≤ s () c.maturity :=
  (min_le_right _ _).trans (ciInf_le (bddBelow_range hs _) ⟨c.maturity, Set.mem_Iic.2 le_rfl⟩)

/-- On nonnegative prices, the lowest price is below a level `x ≤ m` exactly when some price on
`[0, T]` is. -/
theorem lowest_lt_iff (c : FloatingLookbackCall) {s : Scenario Unit} (hs : ∀ t, 0 ≤ s () t) {x : ℝ}
    (hx : x ≤ c.runningMin) : c.lowest s < x ↔ ∃ t ≤ c.maturity, s () t < x := by
  rw [lowest, min_lt_iff, or_iff_right hx.not_gt, ciInf_lt_iff (bddBelow_range hs _)]
  simp

end FloatingLookbackCall

end MathFinLib.Contracts
