/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Markets.Execution.PropagatorOptimalExecution
import Mathlib.Analysis.SpecialFunctions.Bernstein

/-!
# The Obizhaeva-Wang schedule under exponential resilience

For the decay kernel `G(s) = exp(-ρ s)` and the `N + 1` equally spaced times of `[0, T]`, the
cheapest way to trade a total volume `x` is the Obizhaeva-Wang schedule: the block
`x / ((N - 1) * (1 - a) + 2)` at the first and the last time and `(1 - a)` times that block at
each other time, where `a = exp(-ρ * T / N)`. The proof exhibits the schedule's stationary
marginal costs (`owSchedule_mulVec_propagatorMatrix_const`) and combines the stationary cost
gap of `PropagatorOptimalExecution.lean` with the strict positivity of the exponential
quadratic form: `posDef_propagatorMatrix_exp` strengthens `posSemidef_propagatorMatrix_exp`
to positive definiteness at distinct trading times, which also makes
`existsUnique_isMinOn_add_impactCost` apply to the exponential kernel.

## Main definitions

* `uniformGrid T N` is the `N + 1` equally spaced times of `[0, T]`; it is injective whenever
  `T ≠ 0`.
* `owSchedule ρ T x N` is the Obizhaeva-Wang schedule for total volume `x`.

## Main results

* `posDef_propagatorMatrix_exp`: at distinct times and `ρ > 0` the exponential propagator
  matrix is positive definite.
* `owSchedule_sum`: the schedule trades exactly `x` (for `1 ≤ N`).
* `owSchedule_mulVec_propagatorMatrix_const`: its marginal costs agree across dates, all at
  the common level `x * (1 + exp (-ρ * T / N)) / ((N - 1) * (1 - exp (-ρ * T / N)) + 2)`.
* `existsUnique_owSchedule_isMinOn_impactCost`: the Obizhaeva-Wang schedule is the unique
  minimiser of the impact cost at total volume `x`.

## What is not proved

The continuous signed-measure claim (blocks of `x / (ρ * T + 2)` at the ends and the constant
rate `ρ * x / (ρ * T + 2)` between), and the general-kernel Fredholm condition for optimal
schedules in continuous time.

## References

* [Obizhaeva and Wang, *Optimal trading strategy and supply/demand dynamics*][ObizhaevaWang2013]
* [Alfonsi, Fruth and Schied, *Optimal execution strategies in limit order books with general
  shape functions*][AlfonsiFruthSchied2010], Cor. 6.1

## Tags

optimal execution, transient impact, Obizhaeva-Wang, exponential resilience, propagator,
JEL G14, MSC 91G80
-/

@[expose] public section

namespace MathFinLib.Propagator

open Finset Matrix Real

/-! ### Strict positivity of the exponential quadratic form -/

variable {n : ℕ}

/-- At distinct times and `ρ > 0` the exponential quadratic form of a nonzero schedule
is strictly positive. The same fold proves nonnegativity without these restrictions. -/
theorem sum_exp_quadForm_pos {ι : Type*} [DecidableEq ι] {ρ : ℝ} (hρ : 0 < ρ)
    (t : ι → ℝ) (ht : Function.Injective t) :
    ∀ (k : ℕ) (s : Finset ι), s.card = k → ∀ x : ι → ℝ, (∃ i ∈ s, x i ≠ 0) →
      0 < ∑ i ∈ s, ∑ j ∈ s, x i * x j * exp (-ρ * |t i - t j|) :=
  fun k s hs x hx ↦ (sum_exp_quadForm_bounds hρ.le t k s hs x).2 hρ ht hx

/-- **The exponential propagator is positive definite at distinct times**: for `ρ > 0` and
distinct trading times the matrix `exp (-ρ |tᵢ - tⱼ|)` is `Matrix.PosDef`. This strengthens
`posSemidef_propagatorMatrix_exp` (which allows `ρ = 0` and repeated times) and makes
`existsUnique_isMinOn_add_impactCost` applicable to the exponential kernel. -/
theorem posDef_propagatorMatrix_exp {ρ : ℝ} (hρ : 0 < ρ) (t : Fin n → ℝ)
    (ht : Function.Injective t) : (propagatorMatrix (fun s ↦ exp (-ρ * s)) t).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (propagatorMatrix_isHermitian _ t) fun x hx ↦ ?_
  obtain ⟨i, hne⟩ := Function.ne_iff.1 hx
  have h : 0 < ∑ j ∈ univ, ∑ k ∈ univ, x j * x k * exp (-ρ * |t j - t k|) :=
    sum_exp_quadForm_pos hρ t ht n univ (by simp) x ⟨i, mem_univ i, hne⟩
  have hstar : star x = x := funext fun j ↦ by simp
  rw [hstar, quadForm_propagatorMatrix]
  exact h

/-! ### The uniform grid and the Obizhaeva-Wang schedule -/

/-- Scale Mathlib's equally spaced unit-interval grid to horizon `T`. For `N = 0` the
single date is `0`; the optimal-schedule theorems assume `1 ≤ N`. -/
noncomputable def uniformGrid (T : ℝ) (N : ℕ) : Fin (N + 1) → ℝ :=
  fun i ↦ (bernstein.z i : ℝ) * T

/-- The date at an index of the rescaled grid. -/
theorem uniformGrid_apply (T : ℝ) (N : ℕ) (i : Fin (N + 1)) :
    uniformGrid T N i = (i : ℝ) * T / N := by
  rw [uniformGrid, bernstein.z, div_mul_eq_mul_div]

theorem uniformGrid_injective {T : ℝ} (hT : T ≠ 0) {N : ℕ} :
    Function.Injective (uniformGrid T N) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact fun i j _ ↦ Fin.ext (by have := i.isLt; have := j.isLt; omega)
  · intro i j hij
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega : N ≠ 0)
    simp only [uniformGrid_apply] at hij
    have h1 : (i : ℝ) * T = (j : ℝ) * T := (div_left_inj₀ hN0).mp hij
    exact Fin.ext (Nat.cast_injective (mul_right_cancel₀ hT h1))

/-- The order rule at a natural grid index. The endpoint block is
`x / ((N - 1) * (1 - a) + 2)`, where `a = exp (-ρ * T / N)`; interior orders are
`1 - a` times that block. A trading schedule uses only the indices `k ≤ N`. -/
noncomputable def owScheduleNat (ρ T x : ℝ) (N k : ℕ) : ℝ :=
  if k = 0 ∨ k = N then x / ((N - 1 : ℕ) * (1 - exp (-ρ * T / N)) + 2)
    else (1 - exp (-ρ * T / N)) * x / ((N - 1 : ℕ) * (1 - exp (-ρ * T / N)) + 2)

/-- The Obizhaeva–Wang schedule is the order rule restricted to the `N + 1` trading dates.
The volume identity assumes `1 ≤ N`. -/
noncomputable def owSchedule (ρ T x : ℝ) (N : ℕ) : Fin (N + 1) → ℝ :=
  fun i ↦ owScheduleNat ρ T x N i

/-- For positive decay and horizon, and at least one interval, the schedule's denominator is
positive. -/
theorem owSchedule_denom_pos {ρ T : ℝ} {N : ℕ} (hρ : 0 < ρ) (hT : 0 < T) (hN : 1 ≤ N) :
    0 < (N - 1 : ℕ) * (1 - exp (-ρ * T / N)) + 2 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega : N ≠ 0)
  have hTN : 0 < T / N := div_pos hT (Nat.cast_pos.2 (by omega : 0 < N))
  have hlt : exp (-ρ * T / N) < 1 := by
    rw [show (-ρ * T / N : ℝ) = -ρ * (T / N) from by ring]
    exact exp_lt_one_iff.2 (by nlinarith [hρ, hTN])
  nlinarith

/-- The Obizhaeva-Wang schedule trades exactly `x`. -/
theorem owSchedule_sum (ρ T x : ℝ) {N : ℕ} (hρ : 0 < ρ) (hT : 0 < T) (hN : 1 ≤ N) :
    ∑ i : Fin (N + 1), owSchedule ρ T x N i = x := by
  classical
  set a := exp (-ρ * T / N) with ha
  set D := (N - 1 : ℕ) * (1 - a) + 2 with hD
  have hD0 : D ≠ 0 := (owSchedule_denom_pos hρ hT hN).ne'
  have key : ∑ i : Fin (N + 1), owSchedule ρ T x N i =
      ∑ k ∈ range (N + 1), owScheduleNat ρ T x N k := by
    simpa only [owSchedule] using Fin.sum_univ_eq_sum_range (owScheduleNat ρ T x N) (N + 1)
  rw [key, Finset.sum_range_succ (owScheduleNat ρ T x N) N,
    ← @Finset.add_sum_erase ℕ ℝ _ _ (Finset.range N) (owScheduleNat ρ T x N) 0
      (Finset.mem_range.2 (by omega))]
  have hends : owScheduleNat ρ T x N 0 = x / D ∧ owScheduleNat ρ T x N N = x / D := by
    constructor
    · simp [owScheduleNat, -neg_mul]
      rw [hD, ← ha]
    · simp [owScheduleNat, -neg_mul]
      rw [hD, ← ha]
  have hmid : (Finset.range N).erase 0 = Finset.Ico 1 N := by
    refine Finset.ext fun k ↦ ?_
    simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ico]
    omega
  have hmidval : ∀ k ∈ Finset.Ico 1 N, owScheduleNat ρ T x N k = (1 - a) * x / D := by
    intro k hk
    simp only [Finset.mem_Ico] at hk
    simp [owScheduleNat, show (k : ℕ) ≠ 0 from by omega, show (k : ℕ) ≠ N from by omega,
      -neg_mul]
    rw [hD, ← ha]
  rw [hends.1, hends.2, hmid, Finset.sum_congr rfl hmidval, Finset.sum_const,
    Nat.card_Ico, nsmul_eq_mul]
  field_simp [hD0]
  ring

/-! ### Stationarity and optimality of the schedule -/

/-- On the uniform grid the exponential kernel entry between two ordered positions is a power
of the per-period decay `exp (-ρ * T / N)`. -/
theorem uniformGrid_kernel_pow {ρ T : ℝ} {N : ℕ} (hT : 0 < T) (hN : 1 ≤ N)
    (p q : ℕ) (hq : q ≤ p) :
    exp (-ρ * |(p : ℝ) * T / N - (q : ℝ) * T / N|) = exp (-ρ * T / N) ^ (p - q) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega : N ≠ 0)
  have hTN : 0 < T / N := div_pos hT (Nat.cast_pos.2 (by omega : 0 < N))
  have h1 : |(p : ℝ) * T / N - (q : ℝ) * T / N| = (T / N) * ((p - q : ℕ) : ℝ) := by
    rw [div_sub_div_same, ← sub_mul, abs_div, abs_mul, abs_of_pos hT,
      abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast hq)), Nat.cast_sub hq,
      abs_of_pos (Nat.cast_pos.2 (by omega : 0 < N))]
    ring
  rw [h1,
    show -ρ * ((T / N) * ((p - q : ℕ) : ℝ)) = (p - q : ℕ) * (-ρ * T / N) from by ring,
    ← Real.exp_nat_mul]

/-- The middle trades of the Obizhaeva-Wang schedule carry the common stationary level: the
propagator row against the exponential kernel on the uniform grid sums to
`((1 - a) * x / D) * ((1 + a - a ^ m - a ^ (N - m)) / (1 - a))` for every grid position
`m ≤ N`, the value that makes the marginal costs agree across dates. -/
theorem owSchedule_interior_sum {ρ T x : ℝ} {N : ℕ} (hρ : 0 < ρ) (hT : 0 < T) (hN : 1 ≤ N)
    (m : ℕ) (hm : m ≤ N) :
    ∑ k ∈ Finset.Ico 1 N,
      exp (-ρ * |(m : ℝ) * T / N - (k : ℝ) * T / N|) *
        ((1 - exp (-ρ * T / N)) * x / ((N - 1 : ℕ) * (1 - exp (-ρ * T / N)) + 2)) =
      ((1 - exp (-ρ * T / N)) * x / ((N - 1 : ℕ) * (1 - exp (-ρ * T / N)) + 2)) *
        ((1 + exp (-ρ * T / N) - exp (-ρ * T / N) ^ m -
          exp (-ρ * T / N) ^ (N - m)) / (1 - exp (-ρ * T / N))) := by
  classical
  set a := exp (-ρ * T / N) with ha
  set D := (N - 1 : ℕ) * (1 - a) + 2 with hD
  have hap : 0 < a := by rw [ha]; exact exp_pos _
  have hTN : 0 < T / N := div_pos hT (Nat.cast_pos.2 (by omega : 0 < N))
  have ha1 : a < 1 := by
    rw [ha, show (-ρ * T / N : ℝ) = -ρ * (T / N) from by ring]
    exact exp_lt_one_iff.2 (by nlinarith [hρ, hTN])
  have hda : 1 - a ≠ 0 := by linarith
  have hD0 : D ≠ 0 := (owSchedule_denom_pos hρ hT hN).ne'
  have hker : ∀ p q : ℕ, q ≤ p →
      exp (-ρ * |(p : ℝ) * T / N - (q : ℝ) * T / N|) = a ^ (p - q) := fun p q hq ↦ by
    rw [uniformGrid_kernel_pow hT hN p q hq, ha]
  have hgeom1 : ∀ q : ℕ, 1 ≤ q → ∑ k ∈ Finset.Ico 1 q, a ^ k = (a - a ^ q) / (1 - a) := by
    intro q hq
    rw [geom_sum_Ico' ha1.ne hq, pow_one]
  have hgeom0 : ∀ q : ℕ, ∑ k ∈ Finset.Ico 0 q, a ^ k = (1 - a ^ q) / (1 - a) := by
    intro q
    rw [geom_sum_Ico' ha1.ne (Nat.zero_le q), pow_zero]
  have hreflN : ∑ k ∈ Finset.Ico 1 N, a ^ (N - k) = ∑ k ∈ Finset.Ico 1 N, a ^ k := by
    refine Finset.sum_bij (fun k _ ↦ N - k) (fun k hk ↦ ?_) ?_ ?_ (fun _ _ ↦ rfl)
    · simp only [Finset.mem_Ico] at hk ⊢; omega
    · intro k₁ hk₁ k₂ hk₂ h
      simp only [Finset.mem_Ico] at hk₁ hk₂
      omega
    · intro b hb
      simp only [Finset.mem_Ico] at hb
      refine ⟨N - b, ?_, ?_⟩
      · simp only [Finset.mem_Ico]
        omega
      · omega
  have hpiece1 : ∀ q : ℕ,
      ∑ k ∈ Finset.Ico 1 (q + 1), a ^ (q - k) = ∑ k ∈ Finset.Ico 0 q, a ^ k := by
    intro q
    refine Finset.sum_bij (fun k _ ↦ q - k) (fun k hk ↦ ?_) ?_ ?_ (fun _ _ ↦ rfl)
    · simp only [Finset.mem_Ico] at hk ⊢; omega
    · intro k₁ hk₁ k₂ hk₂ h
      simp only [Finset.mem_Ico] at hk₁ hk₂
      omega
    · intro b hb
      simp only [Finset.mem_Ico] at hb
      refine ⟨q - b, ?_, ?_⟩
      · simp only [Finset.mem_Ico]
        omega
      · omega
  have hpiece2 : ∀ q : ℕ, q + 1 ≤ N →
      ∑ k ∈ Finset.Ico (q + 1) N, a ^ (k - q) = ∑ k ∈ Finset.Ico 1 (N - q), a ^ k := by
    intro q hq
    refine Finset.sum_bij (fun k _ ↦ k - q) (fun k hk ↦ ?_) ?_ ?_ (fun _ _ ↦ rfl)
    · simp only [Finset.mem_Ico] at hk ⊢; omega
    · intro k₁ hk₁ k₂ hk₂ h
      simp only [Finset.mem_Ico] at hk₁ hk₂
      omega
    · intro b hb
      simp only [Finset.mem_Ico] at hb
      refine ⟨q + b, ?_, ?_⟩
      · simp only [Finset.mem_Ico]
        omega
      · omega
  rcases Nat.lt_trichotomy m 0 with h0 | rfl | h0
  · exact absurd h0 (Nat.not_lt_zero m)
  · -- the first time: the middle sum is the geometric series itself
    have hconv : ∑ k ∈ Finset.Ico 1 N,
        exp (-ρ * |((0 : ℕ) : ℝ) * T / N - (k : ℝ) * T / N|) * ((1 - a) * x / D) =
      ((1 - a) * x / D) * ∑ k ∈ Finset.Ico 1 N, a ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp only [Finset.mem_Ico] at hk
      rw [abs_sub_comm (((0 : ℕ) : ℝ) * T / N) ((k : ℝ) * T / N),
        hker k 0 (by omega : 0 ≤ k), show k - 0 = k from by omega]
      ring
    rw [hconv, hgeom1 N hN, pow_zero, Nat.sub_zero]
    ring
  rcases Nat.lt_or_ge m N with hlt | hge
  · -- an interior time: the two half-pieces reindexed to geometric series
    have hsplit : Finset.Ico 1 N = Finset.Ico 1 (m + 1) ∪ Finset.Ico (m + 1) N := by
      refine Finset.ext fun k ↦ ?_
      simp only [Finset.mem_union, Finset.mem_Ico]
      omega
    have hdisj : Disjoint (Finset.Ico 1 (m + 1)) (Finset.Ico (m + 1) N) := by
      refine Finset.disjoint_left.2 fun k hk₁ hk₂ ↦ ?_
      simp only [Finset.mem_Ico] at hk₁ hk₂
      omega
    have hpiece1' : ∀ k ∈ Finset.Ico 1 (m + 1),
        exp (-ρ * |(m : ℝ) * T / N - (k : ℝ) * T / N|) * ((1 - a) * x / D) =
          a ^ (m - k) * ((1 - a) * x / D) := fun k hk ↦ by
      simp only [Finset.mem_Ico] at hk
      rw [hker m k (by omega : k ≤ m)]
    have hpiece2' : ∀ k ∈ Finset.Ico (m + 1) N,
        exp (-ρ * |(m : ℝ) * T / N - (k : ℝ) * T / N|) * ((1 - a) * x / D) =
          a ^ (k - m) * ((1 - a) * x / D) := fun k hk ↦ by
      simp only [Finset.mem_Ico] at hk
      rw [abs_sub_comm ((m : ℝ) * T / N) ((k : ℝ) * T / N), hker k m (by omega : m ≤ k)]
    rw [hsplit, Finset.sum_union hdisj]
    rw [Finset.sum_congr rfl hpiece1', Finset.sum_congr rfl hpiece2']
    have hmp := hpiece2 m (by omega : m + 1 ≤ N)
    rw [← Finset.sum_mul, ← Finset.sum_mul, hpiece1, hmp, hgeom0, hgeom1 (N - m) (by omega)]
    field_simp [hda, hD0]
    ring
  · -- the last time: the reflected geometric series
    have hmN : N = m := le_antisymm hge hm
    subst hmN
    have hconv : ∑ k ∈ Finset.Ico 1 N,
        exp (-ρ * |(N : ℝ) * T / N - (k : ℝ) * T / N|) * ((1 - a) * x / D) =
      ((1 - a) * x / D) * ∑ k ∈ Finset.Ico 1 N, a ^ (N - k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp only [Finset.mem_Ico] at hk
      rw [hker N k (by omega : k ≤ N)]
      ring
    rw [hconv, hreflN, hgeom1 N hN, Nat.sub_self, pow_zero]
    ring

/-- The marginal costs of the Obizhaeva-Wang schedule agree across dates: at every one of the
`N + 1` times the propagator quadratic row against the exponential kernel is the common level
`x * (1 + a) / D` with `a = exp (-ρ * T / N)` and `D = (N - 1) * (1 - a) + 2`. -/
theorem owSchedule_mulVec_propagatorMatrix_const (ρ T x : ℝ) {N : ℕ} (hρ : 0 < ρ) (hT : 0 < T)
    (hN : 1 ≤ N) : ∀ i : Fin (N + 1),
      (propagatorMatrix (fun s ↦ exp (-ρ * s)) (uniformGrid T N) *ᵥ owSchedule ρ T x N) i
        = x * (1 + exp (-ρ * T / N)) / ((N - 1 : ℕ) * (1 - exp (-ρ * T / N)) + 2) := by
  classical
  set a := exp (-ρ * T / N) with ha
  set D := (N - 1 : ℕ) * (1 - a) + 2 with hD
  have hap : 0 < a := by rw [ha]; exact exp_pos _
  have hTN : 0 < T / N := div_pos hT (Nat.cast_pos.2 (by omega : 0 < N))
  have ha1 : a < 1 := by
    rw [ha, show (-ρ * T / N : ℝ) = -ρ * (T / N) from by ring]
    exact exp_lt_one_iff.2 (by nlinarith [hρ, hTN])
  have hda : 1 - a ≠ 0 := by linarith
  have hD0 : D ≠ 0 := (owSchedule_denom_pos hρ hT hN).ne'
  have hker : ∀ p q : ℕ, q ≤ p →
      exp (-ρ * |(p : ℝ) * T / N - (q : ℝ) * T / N|) = a ^ (p - q) := fun p q hq ↦ by
    rw [uniformGrid_kernel_pow hT hN p q hq, ha]
  have hrow : ∀ m : ℕ, m ≤ N → ∀ hmn : m < N + 1,
      (propagatorMatrix (fun s ↦ exp (-ρ * s)) (uniformGrid T N) *ᵥ owSchedule ρ T x N)
        ⟨m, hmn⟩ = x * (1 + a) / D := by
    intro m hm hmn
    simp only [Matrix.mulVec, dotProduct, propagatorMatrix, Matrix.of_apply]
    have htransport : ∑ j : Fin (N + 1),
        exp (-ρ * |uniformGrid T N ⟨m, hmn⟩ - uniformGrid T N j|) *
          owSchedule ρ T x N j =
      ∑ k ∈ range (N + 1),
        exp (-ρ * |(m : ℝ) * T / N - (k : ℝ) * T / N|) * owScheduleNat ρ T x N k := by
      simp only [uniformGrid_apply, owSchedule]
      exact Fin.sum_univ_eq_sum_range
        (fun k : ℕ ↦ exp (-ρ * |(m : ℝ) * T / N - (k : ℝ) * T / N|) * owScheduleNat ρ T x N k)
        (N + 1)
    rw [htransport, Finset.sum_range_succ
      (fun k : ℕ ↦ exp (-ρ * |(m : ℝ) * T / N - (k : ℝ) * T / N|) * owScheduleNat ρ T x N k)
      N,
      ← @Finset.add_sum_erase ℕ ℝ _ _ (Finset.range N)
        (fun k : ℕ ↦ exp (-ρ * |(m : ℝ) * T / N - (k : ℝ) * T / N|) *
          owScheduleNat ρ T x N k) 0 (Finset.mem_range.2 (by omega))]
    have hends : exp (-ρ * |(m : ℝ) * T / N - ((0 : ℕ) : ℝ) * T / N|) *
          owScheduleNat ρ T x N 0 = a ^ m * x / D ∧
        exp (-ρ * |(m : ℝ) * T / N - (N : ℝ) * T / N|) * owScheduleNat ρ T x N N
          = a ^ (N - m) * x / D := by
      constructor
      · rw [hker m 0 (Nat.zero_le m)]
        simp [owScheduleNat, -neg_mul]
        rw [hD, ← ha]
        ring
      · rw [abs_sub_comm ((m : ℝ) * T / N) ((N : ℝ) * T / N), hker N m hm]
        simp [owScheduleNat, -neg_mul]
        rw [hD, ← ha]
        ring
    have hset : (Finset.range N).erase 0 = Finset.Ico 1 N := by
      refine Finset.ext fun k ↦ ?_
      simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ico]
      omega
    have hpiece : ∀ k ∈ Finset.Ico 1 N,
        exp (-ρ * |(m : ℝ) * T / N - (k : ℝ) * T / N|) * owScheduleNat ρ T x N k =
        exp (-ρ * |(m : ℝ) * T / N - (k : ℝ) * T / N|) *
          ((1 - exp (-ρ * T / N)) * x / ((N - 1 : ℕ) * (1 - exp (-ρ * T / N)) + 2)) := by
      intro k hk
      simp only [Finset.mem_Ico] at hk
      simp only [owScheduleNat,
        ite_eq_right (show ¬((k : ℕ) = 0 ∨ (k : ℕ) = N) from by omega)]
    rw [hends.1, hends.2, hset, Finset.sum_congr rfl hpiece]
    have hmid' := owSchedule_interior_sum (x := x) hρ hT hN m hm
    rw [← ha, ← hD] at hmid'
    rw [hmid']
    field_simp [hda, hD0]
    ring
  intro i
  exact hrow (i : ℕ) (Nat.le_of_lt_succ i.isLt) i.isLt

/-- At total volume `x` the Obizhaeva-Wang schedule minimises the impact cost: every other
schedule of the same volume pays the stationary gap, half the propagator quadratic form on
the difference, which is nonnegative. -/
theorem owSchedule_isMinOn {ρ T x : ℝ} {N : ℕ} (hρ : 0 < ρ) (hT : 0 < T) (hN : 1 ≤ N) :
    IsMinOn (fun y ↦ impactCost (fun s ↦ exp (-ρ * s)) (uniformGrid T N) y)
      {y : Fin (N + 1) → ℝ | ∑ i, y i = x} (owSchedule ρ T x N) := by
  refine isMinOn_iff.2 fun y hy ↦ sub_nonneg.mp ?_
  have hstat : (0 : Fin (N + 1) → ℝ) +
      propagatorMatrix (fun s ↦ exp (-ρ * s)) (uniformGrid T N) *ᵥ owSchedule ρ T x N
      = (x * (1 + exp (-ρ * T / N)) / ((N - 1 : ℕ) * (1 - exp (-ρ * T / N)) + 2)) •
        (1 : Fin (N + 1) → ℝ) := by
    funext i
    rw [show ((0 : Fin (N + 1) → ℝ) + propagatorMatrix (fun s ↦ exp (-ρ * s))
          (uniformGrid T N) *ᵥ owSchedule ρ T x N) i
        = (propagatorMatrix (fun s ↦ exp (-ρ * s)) (uniformGrid T N) *ᵥ
          owSchedule ρ T x N) i from by simp,
      owSchedule_mulVec_propagatorMatrix_const ρ T x hρ hT hN i]
    simp
  have hgap := add_impactCost_sub_eq_quadratic_of_stationary
    (t := uniformGrid T N) (G := fun s ↦ exp (-ρ * s)) (uniformGrid_injective hT.ne')
    (c := 0) (x := owSchedule ρ T x N) (y := y) hstat
    (hy.trans (owSchedule_sum ρ T x hρ hT hN).symm)
  rw [zero_dotProduct, zero_add, zero_dotProduct, zero_add] at hgap
  rw [hgap]
  exact mul_nonneg (by norm_num)
    ((posDef_propagatorMatrix_exp hρ (uniformGrid T N)
      (uniformGrid_injective hT.ne')).posSemidef.dotProduct_mulVec_nonneg
      (y - owSchedule ρ T x N))

/-- **The Obizhaeva-Wang schedule is the unique cheapest schedule**: on the `N + 1` equally
spaced times of `[0, T]` the impact cost at total volume `x` is minimised exactly at the
Obizhaeva-Wang schedule. -/
theorem existsUnique_owSchedule_isMinOn_impactCost {ρ T x : ℝ} {N : ℕ} (hρ : 0 < ρ) (hT : 0 < T)
    (hN : 1 ≤ N) :
    ∃! w : Fin (N + 1) → ℝ, (∑ i, w i = x) ∧
      IsMinOn (fun y ↦ impactCost (fun s ↦ exp (-ρ * s)) (uniformGrid T N) y)
        {y : Fin (N + 1) → ℝ | ∑ i, y i = x} w := by
  have ht : Function.Injective (uniformGrid T N) := uniformGrid_injective hT.ne'
  have hpd := posDef_propagatorMatrix_exp hρ (uniformGrid T N) ht
  obtain ⟨w, -, huniq⟩ := existsUnique_isMinOn_add_impactCost
    (t := uniformGrid T N) (G := fun s ↦ exp (-ρ * s)) (by omega) ht hpd
    (0 : Fin (N + 1) → ℝ) x
  have hobj : ∀ y ∈ {y : Fin (N + 1) → ℝ | ∑ i, y i = x},
      impactCost (fun s ↦ exp (-ρ * s)) (uniformGrid T N) y
        = (0 : Fin (N + 1) → ℝ) ⬝ᵥ y + impactCost (fun s ↦ exp (-ρ * s)) (uniformGrid T N) y := by
    intro y _; simp
  refine ⟨owSchedule ρ T x N, ⟨owSchedule_sum ρ T x hρ hT hN, owSchedule_isMinOn hρ hT hN⟩,
    fun y hy ↦ ?_⟩
  -- the abstract uniqueness theorem (`existsUnique_isMinOn_add_impactCost`) carries an additive
  -- `0 ⬝ᵥ ·` in the objective; the two forms agree on every feasible schedule, so either form
  -- certifies a candidate to it
  have hcongr : ∀ z : Fin (N + 1) → ℝ, z ∈ {z : Fin (N + 1) → ℝ | ∑ i, z i = x} →
      IsMinOn (fun y ↦ impactCost (fun s ↦ exp (-ρ * s)) (uniformGrid T N) y)
        {y : Fin (N + 1) → ℝ | ∑ i, y i = x} z →
      IsMinOn (fun y ↦ (0 : Fin (N + 1) → ℝ) ⬝ᵥ y + impactCost (fun s ↦ exp (-ρ * s))
        (uniformGrid T N) y) {y : Fin (N + 1) → ℝ | ∑ i, y i = x} z := by
    intro z hz hmin
    refine isMinOn_iff.2 fun u hu ↦ ?_
    rw [← hobj z hz, ← hobj u hu]
    exact isMinOn_iff.mp hmin u hu
  have hycred : (∑ i, y i = x) ∧ IsMinOn (fun y ↦ (0 : Fin (N + 1) → ℝ) ⬝ᵥ y +
      impactCost (fun s ↦ exp (-ρ * s)) (uniformGrid T N) y)
      {y : Fin (N + 1) → ℝ | ∑ i, y i = x} y :=
    ⟨hy.1, hcongr y hy.1 hy.2⟩
  have hwcred : (∑ i, owSchedule ρ T x N i = x) ∧ IsMinOn (fun y ↦ (0 : Fin (N + 1) → ℝ) ⬝ᵥ y +
      impactCost (fun s ↦ exp (-ρ * s)) (uniformGrid T N) y)
      {y : Fin (N + 1) → ℝ | ∑ i, y i = x} (owSchedule ρ T x N) :=
    ⟨owSchedule_sum ρ T x hρ hT hN, hcongr _ (owSchedule_sum ρ T x hρ hT hN)
      (owSchedule_isMinOn hρ hT hN)⟩
  exact (huniq y hycred).trans (huniq (owSchedule ρ T x N) hwcred).symm

end MathFinLib.Propagator
