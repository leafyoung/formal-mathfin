/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFin.Probability.Brownian.Ito.ItoIntegralLocalisedLocalMartingale
public import MathFin.Probability.Martingales.NonnegLocalMartingale

/-!
# Admissible wealth is a supermartingale

The self-financing wealth of a holding is the stochastic integral of the holding against the
discounted price, so under a martingale measure the wealth is a local martingale. What the
bound on losses buys is the supermartingale property: a wealth process that never drops below
a constant is a supermartingale, so its expectation at the horizon is at most its expectation
at time zero, which is zero for a wealth that starts from nothing. This is the direction of the
fundamental theorems that needs no completeness and no uniqueness of the measure: any one
equivalent martingale measure rules out arbitrage, because an admissible strategy that ends
almost surely non-negative has non-positive expected gain, so it is almost surely zero
whenever it is strictly positive with positive probability.

The wealth here is the Itô integral `∫ σ dB` of a continuous adapted holding against the
Brownian-driven discounted price (`localItoIntegral`); for a merely locally square-integrable
holding it is a genuine local martingale rather than a true one, which is what makes the loss
bound load-bearing. The engine is `boundedBelow_localMartingale_supermartingale`
(conditional Fatou). The gain in expectation is read off the supermartingale inequality at the
horizon, against the null-augmented Brownian filtration.

## Main results

* `admissibleWealth_supermartingale`: the wealth of a continuous adapted holding — a
  representative of the localised Itô integral with continuous paths, a local martingale of the
  null-augmented Brownian filtration that starts at `0` — is a supermartingale when integrable
  at each time and bounded below by a constant, and its expectation at the horizon is at most
  `0`.

## References

* [S. Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], Definition 4.7,
  Lemma 4.8, Lemma 4.9, §4.2

## Tags

admissible strategy, wealth process, supermartingale, stochastic integral, no arbitrage,
self-financing, MSC 60G44, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFin

open MeasureTheory ProbabilityTheory Filter Set
open MathFin.ItoIntegralL2 (natFiltration)
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} {σ : ℝ≥0 → Ω → ℝ}

/-- **Admissible wealth cannot win in expectation** (Bagaria, Lemma 4.8 for the wealth of a
continuous adapted holding). There is a wealth process `X` — a representative of the localised
Itô integral of the holding `σ` against the discounted price, almost surely equal to it at
every time of the horizon, with continuous paths, a local martingale of the null-augmented
Brownian filtration, adapted to it, frozen past the horizon, and `0` at time `0` — with the
following property: if `X` is integrable at every time and bounded below by a constant, then it
is a supermartingale and its expectation at the horizon is non-positive. The self-financing
identity makes the wealth the stochastic integral; the bound is what Bagaria calls
admissibility (Definition 4.7); the supermartingale property and the non-positive expectation
are his Lemma 4.8. -/
theorem admissibleWealth_supermartingale (hB : IsPreBrownianReal B μ) (T : ℝ≥0)
    (hBmeas : ∀ t, Measurable (B t)) (hBcont : ∀ ω, Continuous fun t : ℝ≥0 ↦ B t ω)
    (hadap : ∀ t, StronglyMeasurable[(natFiltration hBmeas t : MeasurableSpace Ω)] (σ t))
    (hcont : ∀ ω, Continuous (fun t : ℝ≥0 ↦ σ t ω)) :
    ∃ X : ℝ≥0 → Ω → ℝ,
      (∀ᵐ ω ∂μ, ∀ t ∈ Icc 0 T, X t ω = ItoIntegralLocalised.localItoIntegral (μ := μ) T hBmeas
        hadap hcont t ω) ∧
      (∀ ω, Continuous fun t ↦ X t ω) ∧
      IsLocalMartingale X (ItoIntegralProcessLocalMartingaleGeneral.augFiltration (μ := μ)
        hBmeas) μ ∧
      StronglyAdapted (ItoIntegralProcessLocalMartingaleGeneral.augFiltration (μ := μ)
        hBmeas) X ∧
      (∀ t ω, X t ω = X (min t T) ω) ∧
      (∀ ω, X 0 ω = 0) ∧
      (∀ a : ℝ, (∀ t, Integrable (X t) μ) → (∀ t ω, -a ≤ X t ω) →
        Supermartingale X (ItoIntegralProcessLocalMartingaleGeneral.augFiltration (μ := μ)
          hBmeas) μ ∧
        ∫ ω, X T ω ∂μ ≤ 0) := by
  borelize ℝ
  obtain ⟨X, hXmod, hXcont, hXloc, -, hXad, hXfr, hX0⟩ :=
    ItoIntegralLocalised.exists_continuous_localMartingale_localItoIntegral hB T hBmeas hBcont
      hadap hcont
  have hsup : ∀ a : ℝ, (∀ t, Integrable (X t) μ) → (∀ t ω, -a ≤ X t ω) →
      Supermartingale X (ItoIntegralProcessLocalMartingaleGeneral.augFiltration (μ := μ)
        hBmeas) μ :=
    fun a hint hbound => boundedBelow_localMartingale_supermartingale hXloc hXad hint hbound
  refine ⟨X, hXmod, hXcont, hXloc, hXad, hXfr, hX0, fun a hint hbound => ⟨hsup a hint hbound, ?_⟩⟩
  · set 𝓕 : Filtration ℝ≥0 mΩ :=
      ItoIntegralProcessLocalMartingaleGeneral.augFiltration (μ := μ) hBmeas with hFdef
    have hsf : SigmaFinite (μ.trim (𝓕.le 0)) := (isFiniteMeasure_trim _).toSigmaFinite
    have hstep : ∫ ω, X T ω ∂μ = ∫ ω, μ[X T | 𝓕 0] ω ∂μ := by
      rw [integral_condExp (𝓕.le 0)]
    rw [hstep]
    calc ∫ ω, μ[X T | 𝓕 0] ω ∂μ ≤ ∫ ω, X 0 ω ∂μ :=
        integral_mono_ae integrable_condExp (hint 0) ((hsup a hint hbound).condExp_ae_le zero_le)
      _ = 0 := by simp only [hX0]; simp

end MathFin
