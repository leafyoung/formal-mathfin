/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# A drawdown limit for a cash-and-equity account

A desk holds a fixed positive number of shares and a nonnegative balance in the market's cash
numéraire. The desk knows the equity's opening mark and its largest absolute decline on a finite
sample, both in cash-account units. Dividing that decline by the opening mark gives a conservative
upper bound on the largest relative drawdown of the combined account. No probability law for the
observations is needed, and the bound is not a statement about drawdowns in nominal currency.

## Main results

* `cashEquity_maxRelativeDrawdown_le`: converts the absolute equity decline into a relative
  drawdown budget for the cash-and-equity account on the same sample.

## References

* [C. Bacon, *Practical Portfolio Performance Measurement and Attribution*][Bacon2008]

## Tags

relative drawdown, cash numéraire, performance attribution, MSC 91G10, JEL G11
-/

@[expose] public section

namespace MathFinLib.Examples.PerformanceAttribution

open scoped NNReal

/-- The ratio of maximum absolute equity drawdown to its positive opening mark bounds the
maximum relative drawdown of a fixed cash-and-equity account, all measured in cash units. -/
theorem cashEquity_maxRelativeDrawdown_le {κ Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    (M : Market κ Ω) (i : κ) (date : Fin (n + 1) →o ℝ≥0) (ω : Ω)
    {x c : ℝ} (hx : 0 ≤ x) (hc : 0 < c) (h₀ : 0 < M.deflated i (date 0) ω) :
    let E : Fin (n + 1) → ℝ := fun k ↦ M.deflated i (date k) ω
    maxRelativeDrawdown (fun k ↦ (x * M.numeraire (date k) ω + c * M.asset i (date k) ω) /
      M.numeraire (date k) ω) (Fin.last n) ≤ maximumDrawdown E / E 0 := by
  intro E
  have hle (s : Fin (n + 1)) : E 0 ≤ partialSups E s :=
    le_partialSups_of_le E (Fin.zero_le s)
  have hp (s : Fin (n + 1)) : 0 < partialSups E s := h₀.trans_le (hle s)
  refine (M.maxRelativeDrawdown_cash_add_le i date ω (Fin.last n) hx hc
    (fun s _ ↦ hp s)).trans ?_
  apply partialSups_le_iff.mpr
  intro s _
  rw [relativeDrawdown_eq_sub_div E s (hp s)]
  exact (div_le_div_of_nonneg_right (partialSups_sub_le_maximumDrawdown E s) (hp s).le).trans
    (div_le_div_of_nonneg_left (maximumDrawdown_nonneg E) h₀ (hle s))

end MathFinLib.Examples.PerformanceAttribution
