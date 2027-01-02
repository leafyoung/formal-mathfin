/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Init
public import BrownianMotion.Gaussian.BrownianMotion

/-!
# The measurable-path bundle on a pre-Brownian driver

The Itô integral on the natural filtration of a driver `B` needs two facts: the
finite-dimensional laws, `IsPreBrownianReal B μ`, and the measurability of each coordinate,
`∀ t, Measurable (B t)`, without which the natural filtration is not defined. This file
packages the pair as one structure, and the library's theorems about a driver on its natural
filtration take it as one hypothesis. A definition that needs only the filtration, such as the
Black–Scholes market, takes the measurability alone.

## Main definitions

* `ProbabilityTheory.IsMeasurablePathPreBrownian`: a pre-Brownian driver with measurable
  paths, `IsPreBrownianReal` plus `∀ t, Measurable (X t)`.

## Main results

* `ProbabilityTheory.IsFilteredPreBrownian.toIsMeasurablePathPreBrownian`: a filtered
  pre-Brownian driver is a measurable-path one (adaptedness makes each `X t` measurable),
  so every statement on the filtered bundle reads as a statement on the measurable-path
  bundle.
* `ProbabilityTheory.IsMeasurablePathPreBrownian.isFilteredPreBrownian_natural`: the
  bundle gives the filtered bundle on the natural filtration of the measurable paths, the
  filtered reading the Itô machinery consumes.
* `ProbabilityTheory.isMeasurablePathPreBrownian_brownian`: the Brownian motion constructed in the
  BrownianMotion package has the bundle.

## References

* [van Winden, *BrownianMotion*][BrownianMotionLean]: the `IsFilteredPreBrownian`
  bundle this structure mirrors for measurability.

## Tags

Brownian motion, pre-Brownian motion, measurable paths, adapted process, hypothesis
bundle, MSC 60G15, MSC 60H05
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory Filtration
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : ℝ≥0 → Ω → ℝ}

/-- **The measurable-path bundle on a pre-Brownian driver**: the pre-Brownian finite-dimensional
laws of `IsPreBrownianReal X P` together with `∀ t, Measurable (X t)`. The laws give the
Gaussian-law statements; the measurability gives the natural filtration and the Itô integral
of adapted coefficients. -/
structure IsMeasurablePathPreBrownian (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω := by volume_tac) :
    Prop extends IsPreBrownianReal X P where
  measurable : ∀ t : ℝ≥0, Measurable (X t)

/-- **A filtered pre-Brownian driver is a measurable-path one.** Strongly adapted means
`𝓕 t`-strongly measurable at each `t`, hence measurable. -/
lemma IsFilteredPreBrownian.toIsMeasurablePathPreBrownian {𝓕 : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} (h : IsFilteredPreBrownian X 𝓕 P) :
    IsMeasurablePathPreBrownian X P where
  toIsPreBrownianReal := h.toIsPreBrownianReal
  measurable := fun t ↦ ((h.stronglyAdapted t).mono (𝓕.le t)).measurable

/-- **The bundle gives the filtered bundle on the natural filtration** of the measurable
paths: the same filtered reading the Itô machinery builds from the pair. -/
lemma IsMeasurablePathPreBrownian.isFilteredPreBrownian_natural
    (h : IsMeasurablePathPreBrownian X μ) :
    IsFilteredPreBrownian X (natural X (fun t ↦ (h.measurable t).stronglyMeasurable)) μ :=
  h.toIsPreBrownianReal.isFilteredPreBrownian h.measurable

/-- The constructed Brownian motion is a pre-Brownian driver with measurable paths. -/
lemma isMeasurablePathPreBrownian_brownian : IsMeasurablePathPreBrownian brownian gaussianLimit :=
  ⟨isBrownianReal_brownian.toIsPreBrownianReal, measurable_brownian⟩

end ProbabilityTheory
