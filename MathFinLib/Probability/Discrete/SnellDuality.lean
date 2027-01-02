/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye, Raphael Coelho
-/
module

public import MathFinLib.Probability.Discrete.SnellDoobDecomposition
public import MathFinLib.Probability.Discrete.DiscreteStoppingValue
public import MathFinLib.Probability.Martingales.OptionalStopping
public import Mathlib.MeasureTheory.Order.Lattice

/-!
# Martingale duality of the Snell envelope

The martingale duality for the discrete optimal stopping value of an adapted integrable reward
`Z` with horizon `N`. For every martingale `M` adapted to the same filtration with `M 0 = 0`, the
value `stoppingValue P 𝓕 Z N` is at most the expected maximum of `Z k - M k` over `k ≤ N` (the
weak-duality bound). The bound is exact for the martingale part of the Doob decomposition of the
Snell envelope `U = snellEnvelope P 𝓕 Set.univ Z N`, recentered to start at `0`:

  `E[max_{k ≤ N} (Z k - (martingalePart U k - martingalePart U 0))] = E[U 0]`,

the strong-duality equality; with `stoppingValue_eq_integral_snellEnvelope` the stopping value
equals that expected maximum. At `M ≡ 0` the bound is the expected running maximum of the reward,
the value of stopping with perfect foresight.

## Main results

* `stoppingValue_le_integral_sup_sub`: the weak-duality bound: any martingale with `M 0 = 0`
  bounds the stopping value from above by the expected maximum of `Z k - M k`.
* `isLeast_integral_sup_sub`: the duality as one statement: the stopping value is the least
  expected maximum of `Z k - M k` over martingales `M` with `M 0 = 0`; the proof attains it at the
  recentred Doob martingale of the Snell envelope.
* `stoppingValue_le_integral_sup`: the perfect-foresight bound (`M ≡ 0`).
* `integrable_sup_sub`: the maximum of `Z k - M k` over `k ≤ N` is integrable.

## References

* [S. Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], ch. 19, Thm 19.4
  (eq. 19.4) and Thm 19.5 (the equality case of eq. 19.4)

## Tags

Snell envelope, martingale duality, optimal stopping, stopping value, upper bound, Doob
decomposition, martingale part, perfect foresight, MSC 60G40, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Finset

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℕ ‹MeasurableSpace Ω›} {Z M : ℕ → Ω → ℝ}

section Aux

variable {N : ℕ}

omit [MeasurableSpace Ω] in
/-- The value of a process at a stopping time with natural values. -/
theorem stoppedValue_natCast (u : ℕ → Ω → ℝ) (τ : Ω → ℕ) :
    stoppedValue u (fun ω ↦ ((τ ω : ℕ) : ℕ∞)) = fun ω ↦ u (τ ω) ω := by
  funext ω
  simp [stoppedValue]

omit [IsProbabilityMeasure P] in
/-- The maximum of `Z k - M k` over `k ≤ N` is integrable, as a finite maximum of integrable
functions. -/
theorem integrable_sup_sub (hZ : ∀ i, Integrable (Z i) P) (hM : ∀ i, Integrable (M i) P) :
    Integrable (fun ω ↦ (Finset.range (N + 1)).sup' (nonempty_range_add_one (n := N))
      fun k ↦ Z k ω - M k ω) P := by
  refine (Finset.sup'_induction (nonempty_range_add_one (n := N)) (fun k ↦ Z k - M k)
    (p := (Integrable · P)) (fun _ hf _ hg ↦ hf.sup hg)
    fun k _ ↦ (hZ k).sub (hM k)).congr (.of_forall fun ω ↦ ?_)
  simp only [Finset.sup'_apply, Pi.sub_apply]

end Aux

/-- **Weak duality** (eq. 19.4 of the cited source): for any martingale `M` adapted to the same
filtration with `M 0 = 0`, the stopping value of an integrable reward `Z` with horizon `N` is at
most the expected maximum of `Z k - M k` over `k ≤ N`. The reward need not be adapted. -/
theorem stoppingValue_le_integral_sup_sub (hi : ∀ i, Integrable (Z i) P)
    (hM : Martingale M 𝓕 P) (hM0 : M 0 = 0) (N : ℕ) :
    stoppingValue P 𝓕 Z N ≤
      ∫ ω, (Finset.range (N + 1)).sup' (nonempty_range_add_one (n := N))
        (fun k ↦ Z k ω - M k ω) ∂P := by
  refine stoppingValue_le Set.univ_nonempty fun θ _ ↦ ?_
  have hintZ : Integrable (fun ω ↦ Z (θ.time ω) ω) P := by
    rw [← stoppedValue_natCast Z θ.time]
    exact integrable_stoppedValue ℕ θ.stopping hi
      (fun ω ↦ WithTop.coe_le_coe.2 (θ.le_horizon ω))
  have hintM : Integrable (fun ω ↦ M (θ.time ω) ω) P := by
    rw [← stoppedValue_natCast M θ.time]
    exact integrable_stoppedValue ℕ θ.stopping (fun i ↦ hM.integrable i)
      (fun ω ↦ WithTop.coe_le_coe.2 (θ.le_horizon ω))
  have hsplit := integral_sub hintZ hintM
  rw [hM.integral_stoppedValue_eq_zero hM0 θ.stopping θ.le_horizon, sub_zero] at hsplit
  rw [← hsplit]
  refine integral_mono (hintZ.sub hintM) (integrable_sup_sub hi hM.integrable) fun ω ↦ ?_
  exact Finset.le_sup' (f := fun k ↦ Z k ω - M k ω)
    (Finset.mem_range.2 (Nat.lt_succ_of_le (θ.le_horizon ω)))

/-- **Martingale duality** (eq. 19.4 and Thm 19.5 of the cited source): the stopping value of an
adapted integrable reward `Z` with horizon `N` is the least expected maximum `E[max_{k ≤ N}
(Z k - M k)]` over martingales `M` with `M 0 = 0`. The weak half is
`stoppingValue_le_integral_sup_sub`; the proof attains the infimum at the Doob martingale of the
Snell envelope `U = snellEnvelope P 𝓕 Set.univ Z N`, recentred to start at `0`, where the
expected maximum is `E[U 0]`, the stopping value (`stoppingValue_eq_integral_snellEnvelope`). -/
theorem isLeast_integral_sup_sub (ha : Adapted 𝓕 Z) (hi : ∀ i, Integrable (Z i) P) (N : ℕ) :
    IsLeast {x | ∃ M : ℕ → Ω → ℝ, Martingale M 𝓕 P ∧ M 0 = 0 ∧
      x = ∫ ω, (Finset.range (N + 1)).sup' (nonempty_range_add_one (n := N))
        (fun k ↦ Z k ω - M k ω) ∂P} (stoppingValue P 𝓕 Z N) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨Mp, A, ⟨hMpm, hApa, hA0, hMA⟩, hAnti, -, -⟩ :=
      snellEnvelope_doob_decomposition ha hi N
    have hMA' : ∀ n, Mp n + A n = snellEnvelope P 𝓕 Set.univ Z N n := fun n ↦ by
      simpa using congrFun hMA n
    have hMr : Martingale (fun k ω ↦ Mp k ω - Mp 0 ω) 𝓕 P :=
      hMpm.sub (martingale_const_fun 𝓕 P (hMpm.1 0) (hMpm.integrable 0))
    have hMr0 : (fun k ω ↦ Mp k ω - Mp 0 ω) 0 = 0 := by
      funext ω
      simp
    have hval := stoppingValue_eq_integral_snellEnvelope ha hi N
    have hlow := stoppingValue_le_integral_sup_sub hi hMr hMr0 N
    have hup : ∫ ω, (Finset.range (N + 1)).sup' (nonempty_range_add_one (n := N))
        (fun k ↦ Z k ω - (Mp k ω - Mp 0 ω)) ∂P ≤ stoppingValue P 𝓕 Z N := by
      rw [hval]
      refine integral_mono_ae (integrable_sup_sub hi hMr.integrable)
        (snellEnvelope_integrable hi N 0) ?_
      filter_upwards [hAnti] with ω hanti
      change (Finset.range (N + 1)).sup' (nonempty_range_add_one (n := N))
          (fun k ↦ Z k ω - (Mp k ω - Mp 0 ω)) ≤ snellEnvelope P 𝓕 Set.univ Z N 0 ω
      refine Finset.sup'_le (nonempty_range_add_one (n := N))
        (fun k ↦ Z k ω - (Mp k ω - Mp 0 ω)) fun k hk ↦ ?_
      have hkN : k ≤ N := Nat.le_of_lt_succ (Finset.mem_range.1 hk)
      have hdom : Z k ω ≤ snellEnvelope P 𝓕 Set.univ Z N k ω := by
        have h := snellEnvelope_dominates (P := P) (𝓕 := 𝓕) (Z := Z) (N := N) (X := Set.univ)
          (Or.inl (Set.mem_univ k)) ω
        rwa [min_eq_left hkN] at h
      have hMp0ω : Mp 0 ω = snellEnvelope P 𝓕 Set.univ Z N 0 ω := by
        have h := congrFun (hMA' 0) ω
        rw [Pi.add_apply] at h
        rw [← h, congrFun hA0 ω, Pi.zero_apply, add_zero]
      have hMAk : Mp k ω + A k ω = snellEnvelope P 𝓕 Set.univ Z N k ω := congrFun (hMA' k) ω
      have hAk : A k ω ≤ A 0 ω := hanti (Nat.zero_le k)
      have hA0ω : A 0 ω = 0 := congrFun hA0 ω
      linarith
    exact ⟨_, hMr, hMr0, (le_antisymm hlow hup)⟩
  · rintro x ⟨M, hM, hM0, rfl⟩
    exact stoppingValue_le_integral_sup_sub hi hM hM0 N

/-- The perfect-foresight bound: the stopping value is at most the expected running maximum of
the reward, the weak-duality bound at the zero martingale. -/
theorem stoppingValue_le_integral_sup (hi : ∀ i, Integrable (Z i) P) (N : ℕ) :
    stoppingValue P 𝓕 Z N ≤
      ∫ ω, (Finset.range (N + 1)).sup' (nonempty_range_add_one (n := N)) (fun k ↦ Z k ω) ∂P := by
  have h := stoppingValue_le_integral_sup_sub hi (martingale_const 𝓕 P 0) rfl N
  simpa using h

end MathFinLib
