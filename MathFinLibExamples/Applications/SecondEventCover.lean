/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib

/-!
# What the cover for a first event says about the cover for a second one

A reinsurer quotes two covers for catastrophes until a date `t`. The first pays `1` if there is at
least one event, the second pays `1` if there are at least two. The market has a price for the first
cover only. What is the second one worth?

The reinsurer assumes no formula for the number of events. The events in disjoint periods are
independent, the law of the number of events in a period depends only on its length, and two events
do not arrive at once, in the sense that the probability of two or more events in a period of length
`h` is `o(h)`. Then the number of events is a Poisson process
(`exists_isPoissonProcess_of_indepIncrements`), with one unknown number, its rate, and the first
cover fixes it. If `S` is the probability of no event until `t`, the probability of at most one
event is `S (1 - log S)`.

For example, let the first cover pay with probability `10%`, so `S = 0.9`. Then the second one pays
with probability `1 - 0.9 (1 - log 0.9)`, which is about `0.5%`. If the events came in pairs at
Poisson times, the first two properties would hold and the second cover would pay with probability
`10%` too: the third property is needed.

**Inputs.** A counting process, which starts at `0` and has nondecreasing right-continuous paths,
with the three properties under the probability used for pricing, and the probability `S` from the
price of the first cover.

**Limits.** Both covers pay at the same date and the discount factor is known, so that prices and
probabilities determine each other. The events have no sizes.

## Main results

* `measureReal_le_one_eq`: the probability of at most one event is `S (1 - log S)`.

## References

* [S. Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], Theorem 2.5

## Tags

catastrophe cover, second-event cover, Poisson process, independent increments, stationary
increments, reinsurance, MSC 60G55, MSC 91G05, JEL G22
-/

@[expose] public section

open MeasureTheory ProbabilityTheory MathFinLib Filter Topology Set Asymptotics
open scoped NNReal

namespace MathFinLib.Examples.SecondEventCover

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- For a counting process with stationary independent increments and `P(N_h ≥ 2) = o(h)`, the
probability `S = P(N_t = 0)` of no event determines the probability of at most one event:
`P(N_t ≤ 1) = S (1 - log S)`. -/
theorem measureReal_le_one_eq {N : ℝ≥0 → Ω → ℕ} (hm : ∀ t, Measurable (N t))
    (h0 : ∀ ω, N 0 ω = 0) (hmono : ∀ ω, Monotone fun t ↦ N t ω)
    (hrc : ∀ ω t, ContinuousWithinAt (fun s ↦ N s ω) (Ici t) t) (hind : HasIndepIncrements N μ)
    (hstat : ∀ s h, μ.map (fun ω ↦ N (s + h) ω - N s ω) = μ.map (N h))
    (htwo : (fun h ↦ μ.real {ω | 2 ≤ N h ω}) =o[𝓝[>] 0] fun h : ℝ≥0 ↦ (h : ℝ)) (t : ℝ≥0) :
    μ.real {ω | N t ω ≤ 1} = μ.real {ω | N t ω = 0} * (1 - Real.log (μ.real {ω | N t ω = 0})) := by
  obtain ⟨r, hN⟩ := exists_isPoissonProcess_of_indepIncrements hm h0 hmono hrc hind hstat htwo
  have := hN.isProbabilityMeasure
  have hlaw : μ.map (N t) = poissonMeasure (r * t) := by
    simpa [h0] using hN.map_increment (zero_le (a := t))
  have hval (k : ℕ) : μ.real {ω | N t ω = k} = (poissonMeasure (r * t)).real {k} := by
    rw [← hlaw, map_measureReal_apply (hm t) (measurableSet_singleton k)]
    rfl
  have hS : μ.real {ω | N t ω = 0} = Real.exp (-(r * t)) := by
    simpa [poissonMeasure_real_singleton] using hval 0
  have h1 : μ.real {ω | N t ω = 1} = Real.exp (-(r * t)) * (r * t) := by
    simpa [poissonMeasure_real_singleton] using hval 1
  have hunion : {ω | N t ω ≤ 1} = {ω | N t ω = 0} ∪ {ω | N t ω = 1} := by
    ext ω
    simp [Nat.le_one_iff_eq_zero_or_eq_one]
  have hone : MeasurableSet {ω | N t ω = 1} := hm t (measurableSet_singleton 1)
  rw [hunion, measureReal_union (disjoint_left.2 fun ω h h' ↦ by simp_all) hone, h1, hS,
    Real.log_exp]
  ring

end MathFinLib.Examples.SecondEventCover
