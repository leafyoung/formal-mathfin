/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Choice.Performance.DownsideMetrics
public import MathFinLib.Pricing.Market

/-!
# Relative drawdown is scale invariant

The **relative drawdown** of an equity curve `E` at time `t` is the fraction of the running
peak lost, `1 − E t / max_{s ≤ t} E s`. The running peak is Mathlib's `partialSups E`.

`MathFinLib.maximumDrawdown` (`Choice/Performance/DownsideMetrics.lean`) measures the largest
*absolute* decline, and is positively homogeneous: scaling the curve by `c > 0` scales it by
`c` (`maximumDrawdown_scale`). The relative drawdown is instead *invariant* under
`E ↦ c E`: a fund ten times the size, run with the same strategy, has the same relative
drawdown at every date. This is why relative drawdown, not absolute drawdown, compares
portfolios of different sizes, or denominated in different currencies at a fixed conversion
rate.

The identity holds for every `E`; the value is a drawdown fraction only where the running peak
is positive.

## Main definitions

* `relativeDrawdown`: `1 − E t / max_{s ≤ t} E s`, the fraction of the running peak lost by time
  `t`, with the peak `partialSups E`.
* `maxRelativeDrawdown`: the largest relative drawdown at any `s ≤ t`.

## Main results

* `relativeDrawdown_const_mul`: for `c > 0`, the relative drawdown of `c E` equals that of `E`.
* `maxRelativeDrawdown_const_mul`: hence so does the maximum relative drawdown up to any time.
* `relativeDrawdown_eq_sub_div`: when the running peak is positive, the relative drawdown is
  the absolute peak-to-current loss divided by that peak.
* `Market.maxRelativeDrawdown_cash_add_le`: in cash-account units, a nonnegative cash sleeve
  cannot increase the maximum relative drawdown of a positive-sized equity position.
* `partialSups_mul_relativeDrawdown_le_maximumDrawdown`: on a finite path the two notions are
  tied: the relative drawdown at `t`, scaled back up by the running peak `partialSups E t`, is
  at most `maximumDrawdown E`.

## References

* [C. Bacon, *Practical Portfolio Performance Measurement and Attribution*][Bacon2008]
* [Young (1991)][Young1991]

## Tags

relative drawdown, running peak, scale invariance, equity curve, drawdown, MSC 91G10, JEL G11
-/

@[expose] public section

namespace MathFinLib

variable {ι : Type*} [Preorder ι] [LocallyFiniteOrderBot ι]

/-- Relative drawdown `1 − E t / max_{s ≤ t} E s` of an equity curve `E` at time `t`: the
fraction of the running peak lost by time `t`. It is a drawdown fraction only where
`partialSups E t > 0`; elsewhere the value is junk. -/
noncomputable def relativeDrawdown (E : ι → ℝ) (t : ι) : ℝ := 1 - E t / partialSups E t

/-- Maximum relative drawdown up to time `t`: the largest relative drawdown at any `s ≤ t`. -/
noncomputable def maxRelativeDrawdown (E : ι → ℝ) (t : ι) : ℝ :=
  partialSups (relativeDrawdown E) t

/-- **Relative drawdown is scale invariant**: scaling the equity curve by `c > 0` leaves the
relative drawdown unchanged at every time — unlike the absolute `maximumDrawdown`, which
scales by `c`. -/
theorem relativeDrawdown_const_mul {c : ℝ} (hc : 0 < c) (E : ι → ℝ) :
    relativeDrawdown (fun s ↦ c * E s) = relativeDrawdown E := by
  funext t
  simp only [relativeDrawdown, partialSups_const_mul₀ hc, mul_div_mul_left _ _ hc.ne']

/-- The maximum relative drawdown up to any time is scale invariant. -/
theorem maxRelativeDrawdown_const_mul {c : ℝ} (hc : 0 < c) (E : ι → ℝ) :
    maxRelativeDrawdown (fun s ↦ c * E s) = maxRelativeDrawdown E :=
  congrArg (fun f t ↦ partialSups f t) (relativeDrawdown_const_mul hc E)

/-- At a positive running peak, the absolute peak-to-current decline divided by that peak
is exactly the relative drawdown. -/
theorem relativeDrawdown_eq_sub_div (E : ι → ℝ) (t : ι) (h : 0 < partialSups E t) :
    relativeDrawdown E t = (partialSups E t - E t) / partialSups E t := by
  rw [relativeDrawdown, sub_div, div_self h.ne']

private theorem relativeDrawdown_const_add_le (E : ι → ℝ) (t : ι) {x : ℝ}
    (hx : 0 ≤ x) (hp : 0 < partialSups E t) :
    relativeDrawdown (fun s ↦ x + E s) t ≤ relativeDrawdown E t := by
  have hpeak : partialSups (fun s ↦ x + E s) t = x + partialSups E t :=
    map_partialSups (OrderIso.addLeft x) E t
  have hpos : 0 < partialSups (fun s ↦ x + E s) t := by
    rw [hpeak]
    exact add_pos_of_nonneg_of_pos hx hp
  rw [relativeDrawdown_eq_sub_div _ _ hpos, relativeDrawdown_eq_sub_div _ _ hp, hpeak,
    add_sub_add_left_eq_sub]
  exact div_le_div_of_nonneg_left (sub_nonneg.mpr (le_partialSups E t)) hp
    (le_add_of_nonneg_left hx)

open scoped NNReal in
/-- Hold `x ≥ 0` units of the cash numéraire and `c > 0` shares of one traded asset.
For a fixed scenario and ordered sampling dates, the maximum relative drawdown of this
account, measured in units of the cash numéraire, cannot exceed that of the asset alone
in the same units. The running peaks of the sampled asset in cash units must be positive. -/
theorem Market.maxRelativeDrawdown_cash_add_le {κ Ω : Type*} {mΩ : MeasurableSpace Ω}
    (M : Market κ Ω) (i : κ) (date : ι →o ℝ≥0) (ω : Ω) (t : ι)
    {x c : ℝ} (hx : 0 ≤ x) (hc : 0 < c)
    (hpeak : ∀ s ≤ t, 0 < partialSups (fun k ↦ M.deflated i (date k) ω) s) :
    maxRelativeDrawdown (fun k ↦ (x * M.numeraire (date k) ω + c * M.asset i (date k) ω) /
      M.numeraire (date k) ω) t ≤ maxRelativeDrawdown (fun k ↦ M.deflated i (date k) ω) t := by
  let E : ι → ℝ := fun k ↦ M.deflated i (date k) ω
  have hwealth : (fun k ↦ (x * M.numeraire (date k) ω + c * M.asset i (date k) ω) /
      M.numeraire (date k) ω) = fun k ↦ x + c * E k := by
    funext k
    simp only [E, Market.deflated, add_div, mul_div_assoc,
      div_self (M.numeraire_pos (date k) ω).ne', mul_one]
  change _ ≤ maxRelativeDrawdown E t
  rw [hwealth, ← maxRelativeDrawdown_const_mul hc E]
  apply partialSups_le_iff.mpr
  intro s hs
  have hp : 0 < partialSups (fun k ↦ c * E k) s := by
    rw [partialSups_const_mul₀ hc]
    exact mul_pos hc (hpeak s hs)
  exact (relativeDrawdown_const_add_le (fun k ↦ c * E k) s hx hp).trans
    (le_partialSups_of_le _ hs)

/-- **Relative drawdown, rescaled by the running peak, is bounded by the absolute maximum
drawdown**: for a nonzero running peak, `(max_{s ≤ t} E s) · relativeDrawdown E t` is the
absolute decline `max_{s ≤ t} E s − E t`, which `maximumDrawdown E` dominates. At a zero running
peak the left side is `0`, and `maximumDrawdown` is nonnegative. -/
theorem partialSups_mul_relativeDrawdown_le_maximumDrawdown {n : ℕ} (E : Fin n → ℝ)
    (t : Fin n) : partialSups E t * relativeDrawdown E t ≤ maximumDrawdown E := by
  rcases eq_or_ne (partialSups E t) 0 with h | h
  · simpa [h] using maximumDrawdown_nonneg E
  rw [relativeDrawdown, mul_sub, mul_one, mul_div_cancel₀ _ h]
  exact partialSups_sub_le_maximumDrawdown E t

end MathFinLib
