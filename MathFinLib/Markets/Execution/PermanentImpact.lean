/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Markets.Execution.PropagatorNoManipulation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Permanent price impact is linear when no round trip makes money

Trading at the rate `v t` moves the price permanently at the rate `f (v t)`, so the shares bought
at time `t` pay `∫₀ᵗ f (v s) ds` above the unaffected price and the schedule costs
`∫₀ᵀ v t (∫₀ᵗ f (v s) ds) dt` (`permanentImpactCost`). The schedules are piecewise constant:
finitely many blocks, each traded at a constant rate (`IsBlockSchedule`).

On every horizon `T > 0`, no round trip has negative cost exactly when `f v = κ v` for a real `κ`
(`noPermanentImpactManipulation_iff`). The slope may have either sign, and `f` need not be assumed
continuous.

If `f v = κ v`, the block schedule costs what its trades cost under the constant propagator `κ`
(`permanentImpactCost_linear_eq_impactCost`), that is `κ/2` times the square of the net trade. A
round trip costs zero. For the converse, buy at the rate `v`, rest, and sell at the rate `w`, or
sell first. The two costs are opposite, so both vanish, and letting the length of the rest vary
gives `f 0 = 0` and `f v / v = -f (-w) / w`.

## Main definitions

* `permanentImpactCost`: the cost of a trading rate in excess of the unaffected price.
* `IsBlockSchedule`: a trading rate that is constant on each of finitely many blocks.
* `NoPermanentImpactManipulation`: every block schedule on `[0, T]` that returns to its initial
  position has nonnegative cost.

## Main results

* `IsBlockSchedule.strictMonoOn`: the dates of a block schedule increase.
* `IsBlockSchedule.integral_comp`, `IsBlockSchedule.integral_eq_sum`: the integral of a function of
  the rate up to any date, and the net trade, as finite sums.
* `IsBlockSchedule.permanentImpactCost_eq_sum`: the cost of a block schedule as a finite sum.
* `permanentImpactCost_linear_eq_impactCost`: linear permanent impact is the constant propagator.
* `noPermanentImpactManipulation_iff`: no manipulation iff the impact is linear.
* `not_noPermanentImpactManipulation_sqrt`: square-root permanent impact admits manipulation.

## What is not proved

Schedules are deterministic and piecewise constant, the impact rate depends on the current trading
rate only, and there is no temporary impact. The unaffected price is a martingale and enters
through its mean only, which a round trip does not pay.

## References

* [Huberman and Stanzl, *Price manipulation and quasi-arbitrage*][HubermanStanzl2004], the origin
  of the result, cited through Guéant; the proof here is not taken from it
* [Guéant, *Permanent market impact can be nonlinear*][Gueant2014], §1.2, Theorem 1, which states
  the result for absolutely continuous strategies and credits it to
  [Gatheral, *No-dynamic-arbitrage and market impact*][Gatheral2010]

## Tags

price impact, permanent impact, price manipulation, round trip, dynamic arbitrage,
optimal execution, JEL G14, MSC 91G80
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory Set

/-- The cost, in excess of the unaffected price, of trading at the rate `v` on `[0, T]` when a
rate `u` moves the price permanently at the rate `f u`: the shares traded at time `t` pay the
impact `∫₀ᵗ f (v s) ds` accumulated so far. It is a cost only when the integrands are integrable, as
they are for every `f` when `v` is a block schedule: Lean gives a missing integral the value `0`. -/
noncomputable def permanentImpactCost (f v : ℝ → ℝ) (T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, v t * ∫ s in (0 : ℝ)..t, f (v s)

/-- The trading rate `v` on `[0, T]` consists of `n` blocks: with `0 = τ 0 < τ 1 < ⋯ < τ n = T`, it
equals `c i` between `τ i` and `τ (i + 1)`. The rates at the dates `τ i` themselves are free. -/
structure IsBlockSchedule (v : ℝ → ℝ) (T : ℝ) (n : ℕ) (τ c : ℕ → ℝ) : Prop where
  /-- The first block starts at `0`. -/
  start : τ 0 = 0
  /-- The last block ends at the horizon. -/
  finish : τ n = T
  /-- Every block has positive length. -/
  lt : ∀ i < n, τ i < τ (i + 1)
  /-- The rate is constant on each block. -/
  rate : ∀ i < n, ∀ t ∈ Ioo (τ i) (τ (i + 1)), v t = c i

/-- The permanent impact `f` admits no price manipulation on `[0, T]`: every block schedule that
returns to its initial position (`∫₀ᵀ v = 0`) has nonnegative cost. -/
def NoPermanentImpactManipulation (f : ℝ → ℝ) (T : ℝ) : Prop :=
  ∀ (v : ℝ → ℝ) (n : ℕ) (τ c : ℕ → ℝ), IsBlockSchedule v T n τ c →
    ∫ t in (0 : ℝ)..T, v t = 0 → 0 ≤ permanentImpactCost f v T

namespace IsBlockSchedule

variable {v : ℝ → ℝ} {T : ℝ} {n : ℕ} {τ c : ℕ → ℝ}

/-- The dates of a block schedule increase. -/
theorem strictMonoOn (h : IsBlockSchedule v T n τ c) : StrictMonoOn τ (Iic n) :=
  strictMonoOn_of_lt_add_one ordConnected_Iic fun i _ _ hi ↦ h.lt i hi

private theorem eqOn_uIoo (h : IsBlockSchedule v T n τ c) (g : ℝ → ℝ) {i : ℕ} (hi : i < n) {t : ℝ}
    (ht : t ∈ Icc (τ i) (τ (i + 1))) :
    EqOn (fun _ ↦ g (c i)) (fun s ↦ g (v s)) (uIoo (τ i) t) := fun s hs ↦ by
  rw [uIoo_of_le ht.1] at hs
  exact congrArg g (h.rate i hi s ⟨hs.1, hs.2.trans_le ht.2⟩).symm

private theorem intervalIntegrable_block (h : IsBlockSchedule v T n τ c) (g : ℝ → ℝ) {i : ℕ}
    (hi : i < n) {t : ℝ} (ht : t ∈ Icc (τ i) (τ (i + 1))) :
    IntervalIntegrable (fun s ↦ g (v s)) volume (τ i) t :=
  intervalIntegrable_const.congr_uIoo (h.eqOn_uIoo g hi ht)

private theorem integral_block (h : IsBlockSchedule v T n τ c) (g : ℝ → ℝ) {i : ℕ} (hi : i < n)
    {t : ℝ} (ht : t ∈ Icc (τ i) (τ (i + 1))) :
    ∫ s in τ i..t, g (v s) = g (c i) * (t - τ i) := by
  rw [← intervalIntegral.integral_congr_uIoo (h.eqOn_uIoo g hi ht),
    intervalIntegral.integral_const, smul_eq_mul, mul_comm]

/-- The integral of a function of the rate up to a date `t` in block `i`: the earlier blocks in
full, and block `i` up to `t`. -/
theorem integral_comp (h : IsBlockSchedule v T n τ c) (g : ℝ → ℝ) {i : ℕ} (hi : i < n) {t : ℝ}
    (ht : t ∈ Icc (τ i) (τ (i + 1))) :
    ∫ s in (0 : ℝ)..t, g (v s) =
      ∑ j ∈ Finset.range i, g (c j) * (τ (j + 1) - τ j) + g (c i) * (t - τ i) := by
  have hint : ∀ j < i, IntervalIntegrable (fun s ↦ g (v s)) volume (τ j) (τ (j + 1)) :=
    fun j hj ↦ h.intervalIntegrable_block g (hj.trans hi)
      (right_mem_Icc.2 (h.lt j (hj.trans hi)).le)
  rw [← h.start, ← intervalIntegral.integral_add_adjacent_intervals
    (IntervalIntegrable.trans_iterate hint) (h.intervalIntegrable_block g hi ht),
    ← intervalIntegral.sum_integral_adjacent_intervals hint, h.integral_block g hi ht]
  congr 1
  exact Finset.sum_congr rfl fun j hj ↦ h.integral_block g ((Finset.mem_range.1 hj).trans hi)
    (right_mem_Icc.2 (h.lt j ((Finset.mem_range.1 hj).trans hi)).le)

/-- The net trade of a block schedule is the sum of its trades, rate times length. -/
theorem integral_eq_sum (h : IsBlockSchedule v T n τ c) :
    ∫ t in (0 : ℝ)..T, v t = ∑ i ∈ Finset.range n, c i * (τ (i + 1) - τ i) := by
  rcases n with _ | n
  · simp [← h.finish, h.start]
  · rw [← h.finish, h.integral_comp (fun x ↦ x) n.lt_succ_self
      (right_mem_Icc.2 (h.lt n n.lt_succ_self).le), Finset.sum_range_succ]

/-- **The cost of a block schedule**: the trade of block `i` pays the impact of the earlier blocks
and half of its own. -/
theorem permanentImpactCost_eq_sum (h : IsBlockSchedule v T n τ c) (f : ℝ → ℝ) :
    permanentImpactCost f v T = ∑ i ∈ Finset.range n, c i * (τ (i + 1) - τ i) *
      (∑ j ∈ Finset.range i, f (c j) * (τ (j + 1) - τ j) + f (c i) * (τ (i + 1) - τ i) / 2) := by
  have hcongr : ∀ i < n, EqOn (fun t ↦ c i * (∑ j ∈ Finset.range i, f (c j) * (τ (j + 1) - τ j) +
      f (c i) * (t - τ i))) (fun t ↦ v t * ∫ s in (0 : ℝ)..t, f (v s))
      (uIoo (τ i) (τ (i + 1))) := fun i hi t ht ↦ by
    rw [uIoo_of_le (h.lt i hi).le] at ht
    simp only [h.rate i hi t ht, h.integral_comp f hi (Ioo_subset_Icc_self ht)]
  have hint : ∀ i < n, IntervalIntegrable (fun t ↦ v t * ∫ s in (0 : ℝ)..t, f (v s)) volume
      (τ i) (τ (i + 1)) := fun i hi ↦
    (Continuous.intervalIntegrable (by fun_prop) _ _).congr_uIoo (hcongr i hi)
  have hsum := intervalIntegral.sum_integral_adjacent_intervals hint
  rw [h.start, h.finish] at hsum
  rw [permanentImpactCost, ← hsum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [← intervalIntegral.integral_congr_uIoo (hcongr i (Finset.mem_range.1 hi)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      intervalIntegrable_const (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_right (fun x ↦ x), integral_id, smul_eq_mul]
  ring

end IsBlockSchedule

/-- **Linear permanent impact is the constant propagator**: if trading at the rate `u` moves the
price at the rate `κ u`, a block schedule costs the `Propagator.impactCost` of its trades
`c i (τ (i + 1) - τ i)` at the dates `τ i`, for the kernel that never decays from `κ`. -/
theorem permanentImpactCost_linear_eq_impactCost {v : ℝ → ℝ} {T : ℝ} {n : ℕ} {τ c : ℕ → ℝ}
    (h : IsBlockSchedule v T n τ c) (κ : ℝ) :
    permanentImpactCost (fun u ↦ κ * u) v T =
      Propagator.impactCost (fun _ ↦ κ) (fun i : Fin n ↦ τ i)
        (fun i : Fin n ↦ c i * (τ (i + 1) - τ i)) := by
  rw [h.permanentImpactCost_eq_sum, Propagator.impactCost, ← Fin.sum_univ_eq_sum_range
    (fun i ↦ c i * (τ (i + 1) - τ i) * (∑ j ∈ Finset.range i, κ * c j * (τ (j + 1) - τ j) +
      κ * c i * (τ (i + 1) - τ i) / 2))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hlt (j : Fin n) : τ j < τ i ↔ (j : ℕ) < i :=
    h.strictMonoOn.lt_iff_lt j.2.le i.2.le
  simp only [Propagator.impact, hlt]
  rw [Fin.sum_univ_eq_sum_range
    (fun j ↦ if j < (i : ℕ) then κ * (c j * (τ (j + 1) - τ j)) else 0) n, ← Finset.sum_filter,
    show (Finset.range n).filter (· < (i : ℕ)) = Finset.range i by
      ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega]
  simp only [mul_assoc]

/-- Trade at the rate `p` for a time `a`, rest for a time `b`, then trade at the rate `q` for a
time `d`. -/
private theorem exists_threeBlock (f : ℝ → ℝ) {a b d : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (p q : ℝ) : ∃ (v : ℝ → ℝ) (τ c : ℕ → ℝ), IsBlockSchedule v (a + b + d) 3 τ c ∧
      ∫ t in (0 : ℝ)..(a + b + d), v t = p * a + q * d ∧
      permanentImpactCost f v (a + b + d) =
        p * a * (f p * a / 2) + q * d * (f p * a + f 0 * b + f q * d / 2) := by
  let τ : ℕ → ℝ := fun i ↦ if i = 0 then 0 else if i = 1 then a else if i = 2 then a + b
    else a + b + d
  let c : ℕ → ℝ := fun i ↦ if i = 0 then p else if i = 1 then 0 else q
  have h : IsBlockSchedule (fun t ↦ if t < a then p else if t < a + b then 0 else q)
      (a + b + d) 3 τ c := by
    refine ⟨by simp [τ], by simp [τ], fun i hi ↦ ?_, fun i hi t ht ↦ ?_⟩
    · interval_cases i <;> simp [τ, ha, hb, hd]
    · interval_cases i <;> simp [τ] at ht
      · simp [c, ht.2]
      · simp [c, ht.1.le, ht.2]
      · simp [c, ht.1.le, not_lt.2 (by linarith [ht.1] : a ≤ t)]
  refine ⟨_, τ, c, h, ?_, ?_⟩
  · rw [h.integral_eq_sum]
    simp [Finset.sum_range_succ, τ, c]
  · rw [h.permanentImpactCost_eq_sum]
    simp [Finset.sum_range_succ, τ, c]

/-- Buying `m` shares at the rate `v` and selling them at the rate `w`, with a rest between, and
the same two trades in the other order have opposite costs. If neither is negative, both vanish,
which is this identity up to the factor `m / 2`. -/
private theorem NoPermanentImpactManipulation.drift_eq_zero {f : ℝ → ℝ} {T : ℝ}
    (h : NoPermanentImpactManipulation f T) {v w m : ℝ} (hv : 0 < v) (hw : 0 < w) (hm : 0 < m)
    (hT : m / v + m / w < T) :
    f v * (m / v) + f (-w) * (m / w) + 2 * f 0 * (T - m / v - m / w) = 0 := by
  have hb : 0 < T - m / v - m / w := by linarith
  have hvm : v * (m / v) = m := mul_div_cancel₀ m hv.ne'
  have hwm : w * (m / w) = m := mul_div_cancel₀ m hw.ne'
  obtain ⟨r, τ, c, hr, hr0, hrC⟩ :=
    exists_threeBlock f (div_pos hm hv) hb (div_pos hm hw) v (-w)
  obtain ⟨r', τ', c', hr', hr0', hrC'⟩ :=
    exists_threeBlock f (div_pos hm hw) hb (div_pos hm hv) (-w) v
  rw [show m / v + (T - m / v - m / w) + m / w = T by ring] at hr hr0 hrC
  rw [show m / w + (T - m / v - m / w) + m / v = T by ring] at hr' hr0' hrC'
  have h1 := h r 3 τ c hr (by rw [hr0]; linarith)
  have h2 := h r' 3 τ' c' hr' (by rw [hr0']; linarith)
  rw [hrC, neg_mul, hvm, hwm] at h1
  rw [hrC', neg_mul, hvm, hwm] at h2
  refine le_antisymm (nonpos_of_mul_nonpos_right (a := m) ?_ hm)
    (nonneg_of_mul_nonneg_right (a := m) ?_ hm) <;> linarith

/-- **Without price manipulation permanent impact is linear** (Huberman and Stanzl). On a horizon
`T > 0`, no piecewise constant round trip has negative cost if and only if `f u = κ u` for some
real `κ`. No regularity of `f` is assumed. -/
theorem noPermanentImpactManipulation_iff {f : ℝ → ℝ} {T : ℝ} (hT : 0 < T) :
    NoPermanentImpactManipulation f T ↔ ∃ κ : ℝ, ∀ u, f u = κ * u := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have key {v w : ℝ} (hv : 0 < v) (hw : 0 < w) : f 0 = 0 ∧ f v / v = -(f (-w) / w) := by
      let m := T / (2 * (1 / v + 1 / w))
      have hm : 0 < m := by positivity
      have hmT : m / v + m / w = T / 2 := by simp only [m]; field_simp
      have h1 := h.drift_eq_zero hv hw hm (by linarith)
      have h2 := h.drift_eq_zero hv hw (half_pos hm)
        (by rw [show m / 2 / v + m / 2 / w = (m / v + m / w) / 2 by ring]; linarith)
      have h0 : f 0 = 0 := by
        have : f 0 * T = 0 := by linear_combination h2 - h1 / 2
        exact (mul_eq_zero.1 this).resolve_right hT.ne'
      refine ⟨h0, eq_neg_of_add_eq_zero_left ?_⟩
      have : m * (f v / v + f (-w) / w) = 0 := by rw [h0] at h1; linear_combination h1
      exact (mul_eq_zero.1 this).resolve_left hm.ne'
    refine ⟨f 1, fun u ↦ ?_⟩
    have h1 := (key one_pos one_pos).2
    rcases lt_trichotomy u 0 with hu | rfl | hu
    · have := (key one_pos (neg_pos.2 hu)).2
      rw [neg_neg, div_one, div_neg, neg_neg] at this
      rw [this, div_mul_cancel₀ _ hu.ne]
    · rw [(key one_pos one_pos).1, mul_zero]
    · have := (key hu one_pos).2
      rw [← h1, div_one] at this
      rw [← this, div_mul_cancel₀ _ hu.ne']
  · rintro ⟨κ, hκ⟩ v n τ c hv h0
    obtain rfl : f = fun u ↦ κ * u := funext hκ
    have hinj : Function.Injective fun i : Fin n ↦ τ i := fun i j hij ↦
      Fin.ext (hv.strictMonoOn.injOn i.2.le j.2.le hij)
    rw [hv.integral_eq_sum, ← Fin.sum_univ_eq_sum_range (fun i ↦ c i * (τ (i + 1) - τ i))] at h0
    rw [permanentImpactCost_linear_eq_impactCost hv, Propagator.impactCost_const κ hinj, h0]
    simp

/-- **Square-root permanent impact admits price manipulation** on every horizon. -/
theorem not_noPermanentImpactManipulation_sqrt {T : ℝ} (hT : 0 < T) :
    ¬ NoPermanentImpactManipulation (fun u ↦ SignType.sign u * √|u|) T := by
  rw [noPermanentImpactManipulation_iff hT]
  rintro ⟨κ, hκ⟩
  have h1 := hκ 1
  have h4 := hκ 4
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, abs_of_pos (by positivity),
    Real.sqrt_sq (by norm_num), sign_pos (by positivity)] at h4
  norm_num at h1 h4
  linarith

end MathFinLib
