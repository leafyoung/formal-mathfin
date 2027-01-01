/-
Copyright (c) 2026 Robert Martin, Adam Kiezun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin, Adam Kiezun
-/
module

public import MathFinLib.Pricing.ContinuousMarket
public import MathFinLib.Probability.Martingales.StoppingRule

/-!
# Reading a sampled exercise rule on its physical dates

The information at sample `n` is the information at `s n`. Mapping a rule through an increasing
schedule is therefore a stopping rule in physical time. A finite schedule is extended by its
last date, so an exercise choice retains its declared maturity.

## Main definitions

* `StoppingRule.toSampledRule`: the stopping rule with physical dates `s (η.time ω)`.
* `sampleTimes`: a finite dated schedule extended to all natural indices.

## Main results

* `monotone_sampleTimes`, `sampleTimes_last`, `sampleTimes_val`, `le_sampleTimes_iff`: the index
  and date comparisons used to read out a schedule.

## References

* [G. Peskir and A. Shiryaev, *Optimal Stopping and Free-Boundary Problems*][PeskirShiryaev2006],
  ch. I, §2.

## Tags

sampled stopping rule, finite exercise schedule, deterministic times, MSC 60G40, MSC 91G20
-/

@[expose] public section

open Set MeasureTheory
open scoped NNReal

namespace MathFinLib

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A rule for the sampled filtration read back in continuous time, with horizon `s N`. -/
def StoppingRule.toSampledRule {𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    {s : ℕ → ℝ≥0} {hs : Monotone s} {N : ℕ}
    (η : StoppingRule (ContinuousMarket.sampledFiltration 𝓕 hs) N) : StoppingRule 𝓕 (s N) where
  time := fun ω ↦ s (η.time ω)
  stopping := by
    intro t
    have he : {ω | (s (η.time ω) : WithTop ℝ≥0) ≤ t} =
        ⋃ i : ℕ, if s i ≤ t then {ω | (η.time ω : WithTop ℕ) ≤ i} else ∅ := by
      ext ω
      simp only [mem_ofPred_eq, WithTop.coe_le_coe, mem_iUnion]
      constructor
      · intro hω
        refine ⟨η.time ω, ?_⟩
        simp [hω]
      · rintro ⟨i, hi⟩
        split_ifs at hi with hit
        · exact (hs (by simpa using hi)).trans hit
        · exact False.elim (notMem_empty ω hi)
    rw [he]
    apply MeasurableSet.iUnion
    intro i
    split_ifs with hit
    · exact 𝓕.mono hit _ (η.stopping i)
    · exact @MeasurableSet.empty Ω (𝓕 t)
  le_horizon := fun ω ↦ hs (η.le_horizon ω)

section Schedule

variable {m : ℕ} (e : Fin (m + 1) → ℝ≥0)

/-- A finite schedule run out over `ℕ`: `e n` for `n ≤ m`, constant at `e m` afterwards. -/
def sampleTimes (n : ℕ) : ℝ≥0 := e (Fin.clamp n m)

variable {e}

/-- Extending the last date keeps a nondecreasing schedule nondecreasing. -/
theorem monotone_sampleTimes (he : Monotone e) : Monotone (sampleTimes e) :=
  fun _ _ hab ↦ he (Fin.le_def.2 (min_le_min_right m hab))

/-- The horizon of the sampled schedule is its last date. -/
theorem sampleTimes_last : sampleTimes e m = e (Fin.last m) :=
  congrArg e (Fin.ext (min_self m))

/-- Sampling at an index on the finite schedule recovers its date. -/
theorem sampleTimes_val (k : Fin (m + 1)) : sampleTimes e k = e k :=
  congrArg e (Fin.ext (min_eq_left (Nat.le_of_lt_succ k.2)))

/-- On a strictly increasing schedule, `e k ≤ e n` just when the index `k` is at most `n`. -/
theorem le_sampleTimes_iff (he : StrictMono e) (k : Fin (m + 1)) (n : ℕ) :
    e k ≤ sampleTimes e n ↔ k.val ≤ n := by
  rw [sampleTimes, he.le_iff_le, Fin.le_def, Fin.coe_clamp, le_min_iff,
    and_iff_left (Nat.le_of_lt_succ k.2)]

end Schedule

end MathFinLib
