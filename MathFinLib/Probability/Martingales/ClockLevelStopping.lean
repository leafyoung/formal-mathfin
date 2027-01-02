/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Martingales.ContinuousBracket
public import MathFinLib.Probability.Martingales.ContinuousExit

/-!
# Stopping slices for a bounded continuous clock

For a continuous adapted increasing clock `A`, stop at the first hit of level `a`, or at maturity
if the level has not been reached. The clock at that stopping time is `min a (A_T)` for `a ≥ 0`.
Equally spaced clock levels then give bounded stopping slices with capped clock increments. The
last slice reaches maturity almost surely when `A_T` has an almost-sure deterministic bound.

## Main definitions

* `clockLevelStopping`: the clock-level hitting time capped at the deterministic horizon.

## Main results

* `IsIncreasingProcess.isStoppingTime_clockLevelStopping`: the capped hitting time is a stopping
  time without a completeness or right-continuity condition on the filtration.
* `IsIncreasingProcess.stoppedValue_clockLevelStopping`: its exact clock value.
* `IsIncreasingProcess.exists_levelStopping_partition`: a finite number of slices suffices
  for any positive increment cap.

## References

* [P. Protter, *Stochastic Integration and Differential Equations*][Protter2005], chapter I.

## Tags

continuous clock, stopping time, predictable bracket, MSC 60G40, MSC 60G44
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {A : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}

/-- The first time the clock reaches `a`, capped at the deterministic horizon `T`. -/
noncomputable def clockLevelStopping (A : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (a : ℝ) : Ω → WithTop ℝ≥0 :=
  fun ω ↦ min (hittingAfter A (Ici a) 0 ω) T

/-- A clock-level stopping time is bounded by the horizon. -/
theorem clockLevelStopping_le (A : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (a : ℝ) (ω : Ω) :
    clockLevelStopping A T a ω ≤ T := min_le_right _ _

/-- Larger clock levels yield later capped hitting times. -/
theorem monotone_clockLevelStopping (A : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) :
    Monotone fun a ↦ clockLevelStopping A T a ω := fun _ _ hab ↦
  min_le_min_right _ (hittingAfter_apply_anti A 0 ω fun _ hx ↦ hab.trans hx)

/-- The capped hit of a closed clock level is a stopping time. -/
theorem IsIncreasingProcess.isStoppingTime_clockLevelStopping (hA : IsIncreasingProcess 𝓕 A)
    (T : ℝ≥0) (a : ℝ) : IsStoppingTime 𝓕 (clockLevelStopping A T a) :=
  (isStoppingTime_hittingAfter_of_isClosed (s := Ici a) (n := 0) (fun t ↦ (hA.adapted t).measurable)
    hA.continuous isClosed_Ici).min (isStoppingTime_const 𝓕 T)

/-- Level zero is hit at time zero, even when the clock is constant. -/
theorem IsIncreasingProcess.clockLevelStopping_zero (hA : IsIncreasingProcess 𝓕 A) (T : ℝ≥0) :
    clockLevelStopping A T 0 = fun _ ↦ (0 : WithTop ℝ≥0) := by
  funext ω
  refine le_bot_iff.mp ((min_le_left _ _).trans (hittingAfter_le_of_mem zero_le ?_))
  change 0 ≤ A 0 ω
  exact hA.nonneg 0 ω

/-- If the level is strictly above the maturity clock, the capped hitting time is the horizon. -/
theorem IsIncreasingProcess.clockLevelStopping_eq_horizon (hA : IsIncreasingProcess 𝓕 A)
    {a : ℝ} {ω : Ω} (ha : A T ω < a) : clockLevelStopping A T a ω = T := by
  refine min_eq_right (le_of_not_ge fun h ↦ ?_)
  obtain ⟨t, ht, hta⟩ := (hittingAfter_le_iff_of_isClosed isClosed_Ici (hA.continuous ω) 0 T).1 h
  exact ha.not_ge (hta.trans (hA.mono ω ht.2))

/-- The capped first hit of a nonnegative level realizes precisely the minimum of the level and
maturity clock. In particular, flat paths and hits exactly at maturity require no exceptions. -/
theorem IsIncreasingProcess.stoppedValue_clockLevelStopping (hA : IsIncreasingProcess 𝓕 A)
    {a : ℝ} (ha : 0 ≤ a) (ω : Ω) : stoppedValue A (clockLevelStopping A T a) ω = min a (A T ω) := by
  let σ := hittingAfter A (Ici a) 0 ω
  let u := (clockLevelStopping A T a ω).untopA
  have huT : u ≤ T := WithTop.untopA_le (clockLevelStopping_le A T a ω)
  have hu : (u : WithTop ℝ≥0) = min σ T := by
    change ((min σ (T : WithTop ℝ≥0)).untopA : WithTop ℝ≥0) = min σ T
    rw [WithTop.untopA_eq_untop (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _)),
      WithTop.coe_untop]
  have huσ : (u : WithTop ℝ≥0) ≤ σ := hu.trans_le (min_le_left _ _)
  change A u ω = _
  refine le_antisymm (le_min ?_ (hA.mono ω huT)) ?_
  · rcases eq_zero_or_pos u with h0 | h0
    · simpa [h0, hA.zero ω] using ha
    · exact mem_of_le_hittingAfter (K := Iic a) isClosed_Iic
        (fun _ hx ↦ (lt_of_not_ge hx).le) (hA.continuous ω) h0 huσ
  · rcases le_total σ (T : WithTop ℝ≥0) with hσ | hσ
    · exact (min_le_left _ _).trans (hittingAfter_mem_of_isClosed isClosed_Ici
        (hA.continuous ω) (hu.trans (min_eq_left hσ)).symm)
    · have e : u = T := WithTop.coe_injective (hu.trans (min_eq_right hσ))
      exact e.symm ▸ min_le_right _ _

/-- A deterministic upper bound on the maturity clock gives a stopping-time partition with any
positive clock-increment cap. The endpoint is reached almost surely; the stopping property,
ordering, horizon bound and increment estimate hold on every path. The sequence is given on all
natural indices for convenience, and only its first `n + 1` entries are needed. -/
theorem IsIncreasingProcess.exists_levelStopping_partition (hA : IsIncreasingProcess 𝓕 A)
    {P : Measure Ω} {b δ : ℝ} (hδ : 0 < δ) (hb : ∀ᵐ ω ∂P, A T ω ≤ b) :
    ∃ (n : ℕ) (τ : ℕ → Ω → WithTop ℝ≥0),
      0 < n ∧ (∀ j, IsStoppingTime 𝓕 (τ j)) ∧ (τ 0 = fun _ ↦ 0) ∧
      (∀ ω, Monotone fun j ↦ τ j ω) ∧ (∀ j ω, τ j ω ≤ T) ∧
      (∀ᵐ ω ∂P, τ n ω = T) ∧
      ∀ j ω, 0 ≤ stoppedValue A (τ (j + 1)) ω - stoppedValue A (τ j) ω ∧
        stoppedValue A (τ (j + 1)) ω - stoppedValue A (τ j) ω ≤ δ := by
  obtain ⟨m, hm⟩ := exists_nat_gt (b / δ)
  let τ : ℕ → Ω → WithTop ℝ≥0 := fun j ↦ clockLevelStopping A T (j * δ)
  have hm' : b < ((m + 1 : ℕ) : ℝ) * δ :=
    ((div_lt_iff₀ hδ).1 hm).trans_le
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ m) hδ.le)
  refine ⟨m + 1, τ, Nat.succ_pos m, fun j ↦ hA.isStoppingTime_clockLevelStopping T (j * δ),
    ?_, ?_, fun j ω ↦ clockLevelStopping_le A T (j * δ) ω,
    hb.mono fun ω hw ↦ hA.clockLevelStopping_eq_horizon (hw.trans_lt hm'), ?_⟩
  · simpa [τ] using hA.clockLevelStopping_zero T
  · exact fun ω i j hij ↦ monotone_clockLevelStopping A T ω
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hij) hδ.le)
  · intro j ω
    have hj (i : ℕ) : 0 ≤ (i : ℝ) * δ := mul_nonneg (Nat.cast_nonneg i) hδ.le
    change 0 ≤ stoppedValue A (clockLevelStopping A T ((j + 1 : ℕ) * δ)) ω -
      stoppedValue A (clockLevelStopping A T (j * δ)) ω ∧
      stoppedValue A (clockLevelStopping A T ((j + 1 : ℕ) * δ)) ω -
        stoppedValue A (clockLevelStopping A T (j * δ)) ω ≤ δ
    rw [hA.stoppedValue_clockLevelStopping (hj (j + 1)), hA.stoppedValue_clockLevelStopping (hj j)]
    have hstep : ((j + 1 : ℕ) : ℝ) * δ = (j : ℝ) * δ + δ := by push_cast; ring
    rw [hstep]
    refine ⟨sub_nonneg.mpr (min_le_min_right _ (le_add_of_nonneg_right hδ.le)),
      sub_le_iff_le_add.2 ?_⟩
    rcases le_total ((j : ℝ) * δ) (A T ω) with h | h
    · rw [min_eq_left h, add_comm δ]
      exact min_le_left _ _
    · rw [min_eq_right h, add_comm δ]
      exact (min_le_right _ _).trans (le_add_of_nonneg_right hδ.le)

end MathFinLib
