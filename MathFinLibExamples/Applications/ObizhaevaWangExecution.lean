/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# Buying five units over three dates with transient impact

A desk must buy five units at the distinct dates `0, 1, 2`. The illustrative kernel has unit
instantaneous impact and a one-period half-life: one half of a trade's impact remains after one
period and one quarter after two. The Obizhaeva–Wang schedule buys `2, 1, 2` and is the unique
impact-cost minimizer, even when the competing schedules may include sales.

Compared with buying `5/3` units at each date, the endpoint blocks save `5/36` in impact cost.
With zero rates and unaffected prices measured relative to a constant baseline, the same saving
appears in the discounted value of the dated outlays. This is a discrete deterministic comparison;
it does not account for a price trend, inventory risk, or continuous-time trading.

## Main definitions

* `kernel`: exponential impact with a one-period half-life.

## Main results

* `endpoint_blocks_unique`: characterization of the unique feasible minimizer.
* `equal_split_impact_premium`: exact cost of using equal orders rather than the optimum.
* `equal_split_dated_outlay_premium`: the same saving on dated outlays at zero rates.

## References

* [Obizhaeva and Wang, *Optimal trading strategy and supply/demand dynamics*][ObizhaevaWang2013]

## Tags

optimal execution, transient impact, Obizhaeva–Wang, JEL G14, MSC 91G80
-/

@[expose] public section

namespace MathFinLib.Examples.ObizhaevaWangExecution

open Finset Matrix MathFinLib.Propagator

/-- Exponential resilience with unit initial impact and a one-period half-life. -/
noncomputable def kernel (s : ℝ) : ℝ := Real.exp (-(Real.log 2) * s)

private theorem kernel_zero : kernel 0 = 1 := by simp [kernel]

private theorem kernel_one : kernel 1 = 1 / 2 := by
  rw [kernel, mul_one, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]

private theorem kernel_two : kernel 2 = 1 / 4 := by
  calc
    kernel 2 = kernel 1 * kernel 1 := by
      unfold kernel
      rw [show -(Real.log 2) * 2 = -(Real.log 2) * 1 + -(Real.log 2) * 1 by ring,
        Real.exp_add]
    _ = 1 / 4 := by norm_num [kernel_one]

private theorem grid_dates : uniformGrid 2 2 = (![0, 1, 2] : Fin 3 → ℝ) := by
  funext i
  fin_cases i <;> norm_num [uniformGrid_apply]

private theorem schedule_eq : owSchedule (Real.log 2) 2 5 2 = (![2, 1, 2] : Fin 3 → ℝ) := by
  have hstep : Real.exp (-(Real.log 2 * 2) / 2) = 1 / 2 := by
    rw [show -(Real.log 2 * 2) / 2 = -(Real.log 2) * 1 by ring]
    exact kernel_one
  funext i
  fin_cases i <;> norm_num [owSchedule, owScheduleNat]
  all_goals (rw [hstep]; norm_num)

/-- Among signed schedules for five units on the three-date grid, the unique feasible
impact-cost minimizer buys two units at each endpoint and one at the middle date. -/
theorem endpoint_blocks_unique (x : Fin 3 → ℝ) :
    ((∑ i, x i) = 5 ∧
      IsMinOn (impactCost kernel (uniformGrid 2 2)) {y | (∑ i, y i) = 5} x) ↔
      x = ![2, 1, 2] := by
  have hρ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hT : (0 : ℝ) < 2 := by norm_num
  have hN : 1 ≤ (2 : ℕ) := by decide
  have hvol := owSchedule_sum (Real.log 2) 2 5 hρ hT hN
  have hmin : IsMinOn (impactCost kernel (uniformGrid 2 2))
      {y | (∑ i, y i) = 5} (owSchedule (Real.log 2) 2 5 2) :=
    owSchedule_isMinOn hρ hT hN
  obtain ⟨_, _, hu⟩ := existsUnique_owSchedule_isMinOn_impactCost (x := 5) hρ hT hN
  constructor
  · intro hx
    exact (hu x hx).trans ((hu _ ⟨hvol, hmin⟩).symm.trans schedule_eq)
  · rintro rfl
    rw [← schedule_eq]
    exact ⟨hvol, hmin⟩

private theorem impactCost_formula (x : Fin 3 → ℝ) :
    impactCost kernel (uniformGrid 2 2) x =
      (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 0 * x 1 + x 1 * x 2 + x 0 * x 2 / 2) / 2 := by
  have ht : Function.Injective (uniformGrid 2 2) := uniformGrid_injective (by norm_num)
  rw [impactCost_eq_half_quadForm kernel ht, quadForm_propagatorMatrix, grid_dates]
  norm_num [Fin.sum_univ_three, kernel_zero, kernel_one, kernel_two]
  ring

/-- The equal split trades the same five units and pays `5/36` more in impact cost. -/
theorem equal_split_impact_premium :
    impactCost kernel (uniformGrid 2 2) ![5 / 3, 5 / 3, 5 / 3] -
      impactCost kernel (uniformGrid 2 2) ![2, 1, 2] = 5 / 36 := by
  rw [impactCost_formula, impactCost_formula]
  norm_num

/-- At zero rates and with no unaffected-price trend, the same saving holds for the
present value of execution outlays relative to the constant unaffected price. -/
theorem equal_split_dated_outlay_premium :
    DCF.discountedPayments (fun _ ↦ 0)
      (executionPayments kernel (uniformGrid 2 2) 0 ![5 / 3, 5 / 3, 5 / 3]) 2 () -
    DCF.discountedPayments (fun _ ↦ 0)
      (executionPayments kernel (uniformGrid 2 2) 0 ![2, 1, 2]) 2 () = 5 / 36 := by
  rw [discountedPayments_zero_executionPayments_eq_cost,
    discountedPayments_zero_executionPayments_eq_cost]
  simpa only [zero_dotProduct, zero_add] using equal_split_impact_premium

end MathFinLib.Examples.ObizhaevaWangExecution
