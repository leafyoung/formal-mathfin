/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# Is the long-run variance under the pricing measure higher than in the data?

In the GJR-GARCH model the return over a period with variance `h` is `r + λ √h - h / 2 + √h ε`, with
a standard normal shock `ε` and a unit risk premium `λ`. Option prices are computed under the
locally risk-neutral measure, under which the premium moves from the return into the variance
recursion.

For `λ > 0` and `β₂ + β₃ > 0` the persistence of the mean variance is larger under the pricing
measure than under the physical one (`persistence_zero_lt`). So when `β₀ > 0` and the persistence
under the pricing measure is below `1`, the mean variance has a higher long-run limit under the
pricing measures than under the physical measure (`long_run_variance_lt`). The limits are
`β₀ / (1 - φ(λ))` and `β₀ / (1 - φ(0))`.

The pricing measure depends on the horizon: the limit under pricing takes, for each `n`, the mean of
the variance at `n` under the measure of the horizon `n`. The comparison is of mean variances, not
of implied volatilities. The premium is constant and positive. Nothing is estimated from data.

## Main results

* `persistence_zero_lt`: the risk premium raises the persistence.
* `long_run_variance_lt`: the two limits of the mean variance and their order.

## References

* [Duan, Gauthier, Simonato and Sasseville, *Approximating the GJR-GARCH and EGARCH option pricing
  models analytically*][DuanGauthierSimonatoSasseville2006], §2.1
* [J.-C. Duan, *The GARCH option pricing model*][Duan1995]

## Tags

GJR-GARCH, variance risk premium, long-run variance, persistence, locally risk-neutral valuation,
JEL C22, JEL G13, MSC 91G20, MSC 60G42
-/

@[expose] public section

namespace MathFinLib.Examples.RiskNeutralVarianceLevel

open MeasureTheory ProbabilityTheory Filter
open MathFinLib
open scoped Topology

variable (m : GJRGarch) {lam : ℝ}

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ε : ℕ → Ω → ℝ}

/-- **The long-run mean variance is higher under the pricing measures.** Let the shocks be
independent and standard normal under `P`, with `λ > 0`, `β₀ > 0`, `β₂ + β₃ > 0` and `φ(λ) < 1`.
The mean variance at `n` under the pricing measure of the horizon `n` converges to
`β₀ / (1 - φ(λ))`, the mean variance under `P` converges to `β₀ / (1 - φ(0))`, and the second limit
is the smaller one. -/
theorem long_run_variance_lt (hε : ∀ t, Measurable (ε t)) (hind : iIndepFun ε P)
    (hlaw : ∀ t, HasLaw (ε t) (gaussianReal 0 1) P) (hlam : 0 < lam) (hβ₀ : 0 < m.β₀)
    (hβ : 0 < m.β₂ + m.β₃) (hφ : m.persistence lam < 1) :
    Tendsto (fun n ↦ ∫ ω, m.condVariance (ε · ω) n ∂GJRGarch.pricingMeasure P ε lam n) atTop
        (𝓝 (m.β₀ / (1 - m.persistence lam))) ∧
      Tendsto (fun n ↦ ∫ ω, m.condVariance (ε · ω) n ∂P) atTop
        (𝓝 (m.β₀ / (1 - m.persistence 0))) ∧
      m.β₀ / (1 - m.persistence 0) < m.β₀ / (1 - m.persistence lam) := by
  have hlt := m.persistence_zero_lt hlam hβ
  refine ⟨m.tendsto_integral_condVariance hε hind hlaw hφ, ?_,
    div_lt_div_of_pos_left hβ₀ (by linarith) (by linarith)⟩
  rw [m.persistence_zero] at hlt ⊢
  exact m.tendsto_integral_condVariance_physical hε hind hlaw (hlt.trans hφ)

end MathFinLib.Examples.RiskNeutralVarianceLevel
