/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFin.Models.BlackScholes.BlackScholesSDE

/-!
# The forward price solves `dF = (m − r)F dt + σF dB`

In the physical Black–Scholes market the stock is `pathAssets S₀ m σ B`, the geometric Brownian
path with physical drift `m`, which solves `dS = mS dt + σS dB`
(`BlackScholes.pathAssets_solves_sde` with `r := m`). The no-arbitrage forward price for delivery
at `T` is `F_t = e^{r(T−t)} S_t` (`expected_terminal_eq_forward` is its `t = 0` expectation
form). This file shows the forward price is itself an Itô process, with drift `(m − r)F` and
diffusion `σF`: almost surely, for every `t ∈ [0, T]` at once,

  `F_t = S₀ e^{rT} + ∫₀ᵗ (m − r) F_s ds + (∫₀ᵗ σF dB)_t`

(`forwardPricePath_solves_sde`), the stochastic integral being `predItoIntegral` of the
predictable integrand `σF` (`isStronglyPredictable_forwardDiffusion`). At the risk-neutral drift
`m = r` the drift term vanishes (`forwardPricePath_riskNeutral_solves_sde`). For `σ ≠ 0`, the
excess drift `(m − r)F = σF · (m − r)/σ` is `σF` times the market price of risk `θ = (m − r)/σ`
([Hull] ch. 28, eq. (28.6); [BagariaFIDP] ch. 6 eq. (6.6)); not here: that `θ` is the same for
every traded Itô process driven by `B`, which would transport a stochastic integral under the
Girsanov measure.

The proof is a reduction, not a second Itô computation: the forward price path is pointwise the
Black–Scholes path of spot `S₀ e^{rT}` and drift rate `m − r`
(`forwardPricePath_eq_pathAssets_shifted`), so the canonical stock SDE instantiated at the
shifted parameters *is* the forward SDE. The stock's physical drift `m` and the financing rate
`r` enter the dynamics only through `m − r`.

## Main definitions

* `BlackScholes.forwardPricePath`: the forward price process `F_t = e^{r(T−t)} S_t` for a stock
  `pathAssets S₀ m σ B`, as a path map. For `t ≤ T` this is the price of the `T`-delivery
  forward; the map is total in `t` and past `T` carries no forward-price reading.

## Main results

* `BlackScholes.forwardPricePath_eq_pathAssets_shifted`: pointwise,
  `forwardPricePath S₀ m r σ T B = pathAssets (S₀ e^{rT}) (m − r) σ B`.
* `BlackScholes.isStronglyPredictable_forwardDiffusion`: `σF` is predictable.
* `BlackScholes.forwardPricePath_solves_sde`: the forward price solves
  `dF = (m − r)F dt + σF dB` almost surely on `[0, T]`.
* `BlackScholes.forwardPricePath_riskNeutral_solves_sde`: at `m = r` the drift term vanishes.

## References

* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], ch. 14 (the forward-price
  example, slide 31) and ch. 28, eq. (28.1)–(28.6)
* [S. Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], ch. 6, eq. (6.6)
* [J. R. Garven, *Determining the Stochastic Process for a Forward Contract from Itô's
  Lemma*][GarvenForwardIto], eq. (5)
* [S. E. Shreve, *Stochastic Calculus for Finance II*][ShreveSCFII], §4.4

The Hull chapters available to this build are slide-deck text runs that carry no formulas; each
printed form above was checked against a second source opened for this module: Garven's note for
`dF = (µ − r)F dt + σF dz`, Bagaria ch. 6 for the real-world `dS = µS dt + σS dW` and
`θ = (µ − r)/σ`.

## Tags

forward price, Itô process, market price of risk, stochastic differential equation, Black–Scholes
model, MSC 60H10, MSC 91G20, JEL G13
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set MathFin MathFin.ItoIntegralL2 MathFin.ItoFormulaAdapted
  MathFin.ItoIntegralLocalised
open scoped NNReal

namespace MathFin.Contracts.BlackScholes

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ}

/-- **The forward price path**: for a stock following `pathAssets S₀ m σ B` (physical drift `m`)
and a financing rate `r`, the no-arbitrage forward price at `t` for delivery at `T` is
`F_t = e^{r(T−t)} S_t`. -/
noncomputable def forwardPricePath (S_0 m r σ : ℝ) (T : ℝ) (B : ℝ≥0 → Ω → ℝ) :
    Unit → ℝ≥0 → Ω → ℝ :=
  fun _ t ω ↦ Real.exp (r * ((T : ℝ) - (t : ℝ))) * pathAssets S_0 m σ B () t ω

/-- **The shift identity**: the forward price path of `(S₀, m, r, σ)` is, pointwise, the
Black–Scholes path of spot `S₀ e^{rT}` and drift rate `m − r`: the stock's forward price is a
geometric Brownian motion whose initial value is the forward `S₀ e^{rT}` and whose drift is the
excess return. -/
theorem forwardPricePath_eq_pathAssets_shifted (S_0 m r σ T : ℝ) (B : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) :
    forwardPricePath S_0 m r σ T B () t ω
      = pathAssets (S_0 * Real.exp (r * T)) (m - r) σ B () t ω := by
  have hexp : r * ((T : ℝ) - (t : ℝ)) + ((m - σ ^ 2 / 2) * (t : ℝ) + σ * B t ω)
      = r * (T : ℝ) + ((((m : ℝ) - r) - σ ^ 2 / 2) * (t : ℝ) + σ * B t ω) := by ring
  unfold forwardPricePath pathAssets
  have hlhs : Real.exp (r * ((T : ℝ) - (t : ℝ)))
        * (S_0 * Real.exp ((m - σ ^ 2 / 2) * (t : ℝ) + σ * B t ω))
      = S_0 * Real.exp (r * ((T : ℝ) - (t : ℝ))
          + ((m - σ ^ 2 / 2) * (t : ℝ) + σ * B t ω)) := by
    calc Real.exp (r * ((T : ℝ) - (t : ℝ)))
          * (S_0 * Real.exp ((m - σ ^ 2 / 2) * (t : ℝ) + σ * B t ω))
        = S_0 * (Real.exp (r * ((T : ℝ) - (t : ℝ)))
            * Real.exp ((m - σ ^ 2 / 2) * (t : ℝ) + σ * B t ω)) := by ring
      _ = S_0 * Real.exp (r * ((T : ℝ) - (t : ℝ))
            + ((m - σ ^ 2 / 2) * (t : ℝ) + σ * B t ω)) := by
        rw [Real.exp_add (r * ((T : ℝ) - (t : ℝ)))]
  have hrhs : (S_0 * Real.exp (r * T))
        * Real.exp ((((m : ℝ) - r) - σ ^ 2 / 2) * (t : ℝ) + σ * B t ω)
      = S_0 * Real.exp (r * (T : ℝ)
          + ((((m : ℝ) - r) - σ ^ 2 / 2) * (t : ℝ) + σ * B t ω)) := by
    calc (S_0 * Real.exp (r * T))
          * Real.exp ((((m : ℝ) - r) - σ ^ 2 / 2) * (t : ℝ) + σ * B t ω)
        = S_0 * (Real.exp (r * T)
            * Real.exp ((((m : ℝ) - r) - σ ^ 2 / 2) * (t : ℝ) + σ * B t ω)) := by ring
      _ = S_0 * Real.exp (r * (T : ℝ)
            + ((((m : ℝ) - r) - σ ^ 2 / 2) * (t : ℝ) + σ * B t ω)) := by
        rw [Real.exp_add (r * (T : ℝ))]
  rw [hlhs, hrhs, hexp]

/-- **The diffusion coefficient `σF` of the forward price is predictable.** -/
theorem isStronglyPredictable_forwardDiffusion (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous fun t : ℝ≥0 ↦ B t ω) (S_0 m r σ : ℝ) (T : ℝ) :
    IsStronglyPredictable (natFiltration hBmeas)
      fun (s : ℝ≥0) ω ↦ σ * forwardPricePath S_0 m r σ T B () s ω := by
  have hf : (fun (s : ℝ≥0) ω ↦ σ * forwardPricePath S_0 m r σ T B () s ω)
      = fun (s : ℝ≥0) ω ↦ σ * pathAssets (S_0 * Real.exp (r * T)) (m - r) σ B () s ω := by
    funext s ω; rw [forwardPricePath_eq_pathAssets_shifted]
  rw [hf]
  exact isStronglyPredictable_diffusion_pathAssets hBmeas hBcont (S_0 * Real.exp (r * T)) (m - r) σ

/-- **The forward price solves `dF = (m − r)F dt + σF dB`.** For a pre-Brownian motion `B` with
continuous paths under `μ`, almost surely, for every `t ∈ [0, T]` at once,

  `F_t = S₀ e^{rT} + ∫₀ᵗ (m − r) F_s ds + (∫₀ᵗ σF dB)_t`,

where `F = forwardPricePath S₀ m r σ T B` and the stochastic integral is `predItoIntegral` of
the predictable integrand `σF`. The stock's physical drift `m` and the rate `r` enter the
dynamics only through `m − r`. -/
theorem forwardPricePath_solves_sde (hB : IsPreBrownianReal B μ) (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous fun t : ℝ≥0 ↦ B t ω) (T : ℝ≥0) (S_0 m r σ : ℝ) :
    ∀ᵐ ω ∂μ, ∀ t ∈ Icc (0 : ℝ≥0) T,
      forwardPricePath S_0 m r σ T B () t ω
        = S_0 * Real.exp (r * (T : ℝ))
          + ∫ s in Ioc 0 t, (m - r) * forwardPricePath S_0 m r σ T B () s ω ∂timeMeasure
          + predItoIntegral (μ := μ) T hBmeas
              (isStronglyPredictable_forwardDiffusion hBmeas hBcont S_0 m r σ T) t ω := by
  have hωeq : ∀ ω : Ω, (fun s : ℝ≥0 ↦ σ * forwardPricePath S_0 m r σ T B () s ω)
      = fun s : ℝ≥0 ↦ σ * pathAssets (S_0 * Real.exp (r * T)) (m - r) σ B () s ω := fun ω ↦ by
    funext s; rw [forwardPricePath_eq_pathAssets_shifted]
  have hgx : Continuous fun p : ℝ × ℝ ↦
      σ * gbmValue (S_0 * Real.exp (r * T)) (m - r) σ p.1 p.2 := by
    unfold gbmValue; fun_prop
  have hHc : ∀ᵐ ω ∂μ, ContinuousOn
      (fun s : ℝ≥0 ↦ σ * pathAssets (S_0 * Real.exp (r * T)) (m - r) σ B () s ω)
        (Icc (0 : ℝ≥0) T) :=
    ae_of_all _ fun ω ↦ (hgx.comp (NNReal.continuous_coe.prodMk (hBcont ω))).continuousOn
  have hHcMine : ∀ᵐ ω ∂μ, ContinuousOn
      (fun s : ℝ≥0 ↦ σ * forwardPricePath S_0 m r σ T B () s ω) (Icc (0 : ℝ≥0) T) :=
    ae_of_all _ fun ω ↦ by
      rw [hωeq ω]
      exact (hgx.comp (NNReal.continuous_coe.prodMk (hBcont ω))).continuousOn
  have hcongr := ae_predItoIntegral_congr hB T hBmeas hBcont
    (isStronglyPredictable_forwardDiffusion hBmeas hBcont S_0 m r σ T) hHcMine
    (isStronglyPredictable_diffusion_pathAssets hBmeas hBcont (S_0 * Real.exp (r * T)) (m - r) σ)
    hHc
    (ae_of_all _ fun ω s _ ↦ by rw [forwardPricePath_eq_pathAssets_shifted])
  filter_upwards [pathAssets_solves_sde hB hBmeas hBcont T (S_0 * Real.exp (r * T)) (m - r) σ,
    hcongr] with ω hω hpi t ht
  rw [forwardPricePath_eq_pathAssets_shifted S_0 m r σ T B t ω]
  have hint : ∫ s in Ioc 0 t, (m - r) * forwardPricePath S_0 m r σ T B () s ω ∂timeMeasure
      = ∫ s in Ioc 0 t, (m - r) * pathAssets (S_0 * Real.exp (r * T)) (m - r) σ B () s ω
          ∂timeMeasure :=
    setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ (by
      rw [forwardPricePath_eq_pathAssets_shifted])
  rw [hint, hpi t ht]
  exact hω t ht

/-- **At the risk-neutral drift the forward price has no drift term.** The `m = r` instance of
`forwardPricePath_solves_sde`: the forward price of a stock whose drift is the rate `r` is a
driftless Itô process, `F_t = S₀ e^{rT} + (∫₀ᵗ σF dB)_t`. -/
theorem forwardPricePath_riskNeutral_solves_sde (hB : IsPreBrownianReal B μ)
    (hBmeas : ∀ t, Measurable (B t)) (hBcont : ∀ ω, Continuous fun t : ℝ≥0 ↦ B t ω)
    (T : ℝ≥0) (S_0 r σ : ℝ) :
    ∀ᵐ ω ∂μ, ∀ t ∈ Icc (0 : ℝ≥0) T,
      forwardPricePath S_0 r r σ T B () t ω
        = S_0 * Real.exp (r * (T : ℝ))
          + predItoIntegral (μ := μ) T hBmeas
              (isStronglyPredictable_forwardDiffusion hBmeas hBcont S_0 r r σ T) t ω := by
  filter_upwards [forwardPricePath_solves_sde hB hBmeas hBcont T S_0 r r σ] with ω hω t ht
  rw [hω t ht]
  simp

end MathFin.Contracts.BlackScholes
