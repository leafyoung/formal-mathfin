/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# Buying earlier in a market with rising unaffected prices

The trading dates are 0 and 1. The impact kernel has unit instantaneous impact and a
one-period half-life. The unaffected price at date 1 is half a unit above the price at
date 0. Price levels are measured relative to the initial unaffected price, which
contributes the same amount to all schedules of the prescribed total volume.

To buy two units, the cost-minimizing schedule buys three halves at date 0 and one half
at date 1. It saves one eighth relative to the equal split. These are illustrative
deterministic inputs. Feasible schedules are signed, so the result also compares the
optimum against schedules that sell at one of the two dates.

With no interest between the dates, the same saving appears in the discounted value of the
two dated outlays.
-/

@[expose] public section

namespace MathFinLib.Examples.ExecutionAgainstDrift

open Matrix Finset MathFinLib.Propagator

/-- The two trading dates. -/
def dates (i : Fin 2) : ℝ := (i : ℕ)

/-- Transient impact with a one-period half-life. -/
noncomputable def kernel (s : ℝ) : ℝ := Real.exp (-(Real.log 2) * s)

/-- Unaffected prices relative to the initial price. -/
noncomputable def prices : Fin 2 → ℝ := ![0, 1 / 2]

/-- The proposed purchase amounts at the two dates. -/
noncomputable def earlierOrders : Fin 2 → ℝ := ![3 / 2, 1 / 2]

/-- Total purchase cost relative to buying the same quantity at the initial
unaffected price and with zero impact. -/
noncomputable def excessCost (x : Fin 2 → ℝ) : ℝ :=
  prices ⬝ᵥ x + impactCost kernel dates x

private theorem dates_injective : Function.Injective dates :=
  Nat.cast_injective.comp Fin.val_injective

@[simp] private theorem kernel_zero : kernel 0 = 1 := by simp [kernel]

@[simp] private theorem kernel_one : kernel 1 = 1 / 2 := by
  rw [kernel, mul_one, Real.exp_neg, Real.exp_log (by norm_num), one_div]

private theorem propagator_entries (i j : Fin 2) :
    propagatorMatrix kernel dates i j = if i = j then 1 else 1 / 2 := by
  fin_cases i <;> fin_cases j <;> norm_num [propagatorMatrix, dates]

private theorem earlierOrders_stationary :
    prices + propagatorMatrix kernel dates *ᵥ earlierOrders = (7 / 4 : ℝ) • (1 : Fin 2 → ℝ) := by
  funext i
  fin_cases i <;> norm_num [prices, earlierOrders, Pi.add_apply, Pi.smul_apply, Pi.one_apply,
    smul_eq_mul, mulVec, dotProduct, Fin.sum_univ_two, propagator_entries]

private theorem propagator_posDef : (propagatorMatrix kernel dates).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (propagatorMatrix_isHermitian kernel dates) fun x hx ↦ ?_
  have hpositive : 0 < x 0 ^ 2 + x 1 ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    change x i ≠ 0 at hi
    fin_cases i
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hi) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hi)
  norm_num [star_trivial, mulVec, dotProduct, Fin.sum_univ_two, propagator_entries]
  nlinarith [sq_nonneg (x 0 + x 1)]

/-- Every feasible two-date schedule incurs the stated quadratic premium over
the earlier purchase schedule. -/
theorem earlier_purchase_cost_gap (x : Fin 2 → ℝ) (hx : (∑ i, x i) = 2) :
    excessCost x - excessCost earlierOrders = (x 0 - 3 / 2) ^ 2 / 2 := by
  have hplan : (∑ i, earlierOrders i) = 2 := by norm_num [earlierOrders, Fin.sum_univ_two]
  have hx₁ : x 1 = 2 - x 0 := by
    rw [Fin.sum_univ_two] at hx
    linarith
  unfold excessCost
  rw [add_impactCost_sub_eq_quadratic_of_stationary dates_injective
    earlierOrders_stationary (hx.trans hplan.symm)]
  norm_num [mulVec, dotProduct, Fin.sum_univ_two, propagator_entries, Pi.sub_apply, earlierOrders]
  rw [hx₁]
  ring

/-- Buying three halves at the first date and one half at the second date is the
unique minimum-cost schedule for two units. Its cost is one eighth below the equal split. -/
theorem earlier_purchase_optimal_and_saves :
    IsMinOn excessCost {x | (∑ i, x i) = 2} earlierOrders ∧
      (∀ x, (∑ i, x i) = 2 → IsMinOn excessCost {y | (∑ i, y i) = 2} x → x = earlierOrders) ∧
      excessCost ![1, 1] - excessCost earlierOrders = 1 / 8 := by
  have hplan : (∑ i, earlierOrders i) = 2 := by norm_num [earlierOrders, Fin.sum_univ_two]
  have hmin : IsMinOn excessCost {x | (∑ i, x i) = 2} earlierOrders := by
    refine isMinOn_iff.2 fun x hx ↦ sub_nonneg.mp ?_
    rw [earlier_purchase_cost_gap x hx]
    positivity
  obtain ⟨_, _, hu⟩ := existsUnique_isMinOn_add_impactCost (by decide : 0 < 2)
    dates_injective propagator_posDef prices 2
  refine ⟨hmin, fun x hx h ↦ (hu x ⟨hx, h⟩).trans (hu earlierOrders ⟨hplan, hmin⟩).symm, ?_⟩
  calc
    excessCost ![1, 1] - excessCost earlierOrders = ((![1, 1] : Fin 2 → ℝ) 0 - 3 / 2) ^ 2 / 2 :=
      earlier_purchase_cost_gap _ (by norm_num [Fin.sum_univ_two])
    _ = 1 / 8 := by norm_num

/-- The earlier purchase reduces the value of the dated outlays by one eighth at zero rates. -/
theorem earlier_purchase_saves_on_dated_payments :
    DCF.discountedPayments (fun _ ↦ 0) (executionPayments kernel dates prices ![1, 1]) 1 () -
      DCF.discountedPayments (fun _ ↦ 0) (executionPayments kernel dates prices earlierOrders) 1 () =
    1 / 8 := by
  rw [discountedPayments_zero_executionPayments_eq_cost,
    discountedPayments_zero_executionPayments_eq_cost]
  exact earlier_purchase_optimal_and_saves.2.2

end MathFinLib.Examples.ExecutionAgainstDrift
