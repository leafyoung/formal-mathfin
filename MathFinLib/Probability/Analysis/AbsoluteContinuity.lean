/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Init
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# Two criteria for absolute continuity on an interval

Absolute continuity of a real function, joined over adjacent intervals and obtained from an
integrable derivative off a countable set.

## Main results

* `MathFinLib.absolutelyContinuousOnInterval_trans`: absolute continuity over adjacent intervals.
* `MathFinLib.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable`: a continuous function
  with an integrable derivative off a countable set is absolutely continuous.

## References

* [W. Rudin, *Real and Complex Analysis*][Rudin1987], Chapter 7

## Tags

absolute continuity, fundamental theorem of calculus, piecewise smooth function, MSC 26A46
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory intervalIntegral Set

variable {a b c : ℝ}

/-- A function that is absolutely continuous between `a` and `b` and between `b` and `c` is so
between `a` and `c`. -/
theorem absolutelyContinuousOnInterval_trans {f : ℝ → ℝ}
    (hab : AbsolutelyContinuousOnInterval f a b) (hbc : AbsolutelyContinuousOnInterval f b c) :
    AbsolutelyContinuousOnInterval f a c := by
  have h1 := hab.intervalIntegrable_deriv
  have h2 := hbc.intervalIntegrable_deriv
  refine ((LipschitzWith.const (f a)).lipschitzOnWith.absolutelyContinuousOnInterval.add
    ((h1.trans h2).absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)).congr
    fun t ht ↦ ?_
  rw [Pi.add_apply]
  rcases uIcc_subset_uIcc_union_uIcc (b := b) ht with h | h
  · rw [(hab.mono (uIcc_subset_uIcc_left h)).integral_deriv_eq_sub]
    ring
  · rw [← integral_add_adjacent_intervals h1 (h2.mono_set (uIcc_subset_uIcc_left h)),
      hab.integral_deriv_eq_sub, (hbc.mono (uIcc_subset_uIcc_left h)).integral_deriv_eq_sub]
    ring

/-- A continuous function with a derivative off a countable set is absolutely continuous if the
derivative is integrable. -/
theorem absolutelyContinuousOnInterval_of_hasDerivAt_off_countable {f f' : ℝ → ℝ} {s : Set ℝ}
    (hs : s.Countable) (hf : ContinuousOn f (uIcc a b))
    (hd : ∀ t ∈ Ioo (min a b) (max a b) \ s, HasDerivAt f (f' t) t)
    (hi : IntervalIntegrable f' volume a b) : AbsolutelyContinuousOnInterval f a b := by
  have h := (LipschitzWith.const (f a)).lipschitzOnWith.absolutelyContinuousOnInterval.add
    (hi.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  refine h.congr fun t ht ↦ ?_
  have hsub := uIcc_subset_uIcc_left ht
  rw [Pi.add_apply]
  rw [integral_eq_of_hasDerivAt_off_countable f f' hs (hf.mono hsub)
    (fun r hr ↦ hd r ⟨Ioo_subset_Ioo ?_ ?_ hr.1, hr.2⟩) (hi.mono_set hsub)]
  · ring
  · exact le_min (min_le_left _ _) ht.1
  · exact max_le (le_max_left _ _) ht.2

end MathFinLib
