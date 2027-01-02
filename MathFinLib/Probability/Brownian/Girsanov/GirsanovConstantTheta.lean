/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, Yang Ye
-/
module

public import MathFinLib.Probability.Brownian.Girsanov.FamilyConstantTheta

/-!
# Constant-θ distributional Girsanov — the drift-corrected exponential is a Q-martingale

Route-α base case (`docs/specs/2026-07-05-adapted-ito-formula-design.md`, "Route
decision update"). For a **constant** market price of risk `θ`, the Girsanov measure
is `Q = P.withDensity Z_T` with the Wald density `Z_t = exp(−θ X_t − ½θ² t)`
(a `P`-martingale, `waldExponential_isMartingale (−θ)`), and the drift-corrected
process is `B^θ_t = X_t + θ t`.

The key exponential-characterization brick: for **every** `a : ℝ`,
`exp(a·B^θ_t − ½a² t)` is a `Q`-martingale on `[0,T]`. The mechanism is the reusable
Bayes change-of-measure engine (`changeOfMeasure_setIntegral_eq_of_ae_martingale`) fed two Wald
exponentials —

  `Z_t   = exp(−θ X_t − ½θ² t)`            (Wald at `−θ`),
  `Z_t·D_t = exp((a−θ) X_t − ½(a−θ)² t)`   (Wald at `a−θ`, by the pointwise algebra
                                            `−θx − ½θ²u + a(x+θu) − ½a²u
                                             = (a−θ)x − ½(a−θ)²u`),

both `P`-martingales; the engine turns `D_t = exp(a·B^θ_t − ½a² t)` into a
`Q`-martingale. This is done in `FamilyConstantTheta` for a finite Brownian family and a vector `θ`;
here it is used at one member. The Black–Scholes discounted-price
martingale `bs_discounted_isQMartingale` is this theorem at `a = σ`.

The identity `E_Q[exp(a(B^θ_t − B^θ_s)) | 𝓕_s] = exp(½a²(t−s))` for all `a`, together with `B^θ_0 =
0`, determines every finite-dimensional law of `B^θ` on `[0,T]` as that of a `Q`-Brownian motion:
the marginal law, the `N(0,t−s)` increment law, and independent increments (`HasIndepIncrements`) on
`[0,T]`; path continuity is not stated. This is the constant-θ case of the distributional Girsanov
theorem, without an adapted-integrand Itô formula.

## Main results

* `MathFinLib.expBtheta_isQMartingale` — the exponential `Q`-martingale above.
* `MathFinLib.Btheta_isBrownianOn` — zero start, `N(0,t−s)` increments and independent
  increments of `B^θ` under `Q` on `[0,T]`.

## Tags

Girsanov theorem, constant market price of risk, Wald exponential, drift-corrected Brownian motion,
Bayes rule, risk-neutral measure, MSC 60J65, MSC 60G44, MSC 91G20
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal RealInnerProductSpace

/-- **Constant-θ Girsanov: the drift-corrected exponential is a `Q`-martingale.**
For constant `θ` and any `a : ℝ`, under `Q = P.withDensity (exp(−θ X_T − ½θ² T))`,
the exponential `exp(a·(X_t + θ t) − ½a² t)` of the drift-corrected process
`B^θ_t = X_t + θ t` is a martingale on `[0,T]`: for `s ≤ t ≤ T` and `A ∈ 𝓕_s`, the
`Q`-integrals over `A` at `t` and `s` agree. It is the one-member case of
`FilteredIto.IsBrownianFamily.setIntegral_exp_familyGirsanovMeasure`. -/
theorem expBtheta_isQMartingale
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    {X : ℝ≥0 → Ω → ℝ} [hX : IsFilteredPreBrownian X 𝓕 P]
    (θ a : ℝ) (T : ℝ≥0) {s t : ℝ≥0} (hst : s ≤ t) (htT : t ≤ T)
    {A : Set Ω} (hA : MeasurableSet[𝓕 s] A) :
    ∫ ω in A, Real.exp (a * (X t ω + θ * (t : ℝ)) - a ^ 2 * (t : ℝ) / 2)
        ∂(P.withDensity fun ω ↦ ENNReal.ofReal
          (Real.exp (-θ * X T ω - θ ^ 2 * (T : ℝ) / 2)))
      = ∫ ω in A, Real.exp (a * (X s ω + θ * (s : ℝ)) - a ^ 2 * (s : ℝ) / 2)
        ∂(P.withDensity fun ω ↦ ENNReal.ofReal
          (Real.exp (-θ * X T ω - θ ^ 2 * (T : ℝ) / 2))) := by
  simpa [familyGirsanovMeasure] using
    ((FilteredIto.IsBrownianFamily.singleton hX).setIntegral_exp_familyGirsanovMeasure
      (fun _ ↦ θ) (fun _ ↦ a) T).2 hst htT hA

/-- **The constant-θ Girsanov measure is a probability measure.** `Q = P.withDensity Z_T`
with the Wald density `Z_T = exp(−θ X_T − ½θ² T)`. It is the one-member case of
`FilteredIto.IsBrownianFamily.isEquivProbMeasure_familyGirsanovMeasure`. -/
theorem girsanovMeasure_isProbabilityMeasure
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    {X : ℝ≥0 → Ω → ℝ} [hX : IsFilteredPreBrownian X 𝓕 P]
    (θ : ℝ) (T : ℝ≥0) :
    IsProbabilityMeasure
      (P.withDensity fun ω ↦ ENNReal.ofReal (Real.exp (-θ * X T ω - θ ^ 2 * (T : ℝ) / 2))) := by
  simpa [familyGirsanovMeasure] using
    ((FilteredIto.IsBrownianFamily.singleton hX).isEquivProbMeasure_familyGirsanovMeasure
      (fun _ ↦ θ) T).isProb

/-- **Constant-θ distributional Girsanov: `B^θ` has the increments of a `Q`-Brownian motion.** Under
`Q = P.withDensity(exp(−θ X_T − ½θ² T))` the drift-corrected process `B^θ_t = X_t + θ t` has, on
`[0,T]`: zero start `B^θ_0 = 0` a.e. `Q`, Gaussian increments `B^θ_t − B^θ_s ~ N(0, t−s)`, and
independent increments (`HasIndepIncrements`). Together these fix every finite-dimensional law of
`B^θ` under `Q` on `[0,T]` to that of a standard Brownian motion; path continuity is not stated. It
is the one-member case of `FilteredIto.IsBrownianFamily.isBrownianOn_familyGirsanovMeasure`. The
bounded-*adapted*-θ statements are delivered separately, by `GirsanovSimpleTheta`
(piecewise-constant), `GirsanovAdaptedTheta` (bounded continuous adapted) and
`GirsanovPredictableTheta` (bounded predictable). -/
theorem Btheta_isBrownianOn
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    {X : ℝ≥0 → Ω → ℝ} [hX : IsFilteredPreBrownian X 𝓕 P]
    (θ : ℝ) (T : ℝ≥0) :
    IsBrownianOn (P.withDensity fun ω ↦
      ENNReal.ofReal (Real.exp (-θ * X T ω - θ ^ 2 * (T : ℝ) / 2))) T
      fun t ω ↦ X t ω + θ * (t : ℝ) := by
  simpa [familyGirsanovMeasure] using
    (FilteredIto.IsBrownianFamily.singleton hX).isBrownianOn_familyGirsanovMeasure
      (fun _ ↦ θ) (c := fun _ ↦ 1) (by simp) T

/-- **Constant-θ distributional Girsanov (marginal law).** Under `Q = P.withDensity(exp(−θ X_T − ½θ²
T))`, the drift-corrected marginal `B^θ_t = X_t + θ t` has law `N(0, t)`. It is the increment from
the zero start in `Btheta_isBrownianOn`. -/
theorem Btheta_map_eq_gaussianReal
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    {X : ℝ≥0 → Ω → ℝ} [hX : IsFilteredPreBrownian X 𝓕 P]
    (θ : ℝ) (T : ℝ≥0) {t : ℝ≥0} (htT : t ≤ T) :
    (P.withDensity fun ω ↦ ENNReal.ofReal (Real.exp (-θ * X T ω - θ ^ 2 * (T : ℝ) / 2))).map
        (fun ω ↦ X t ω + θ * (t : ℝ))
      = gaussianReal 0 t :=
  (Btheta_isBrownianOn (𝓕 := 𝓕) θ T).map_eq_gaussianReal htT

/-- **Constant-θ distributional Girsanov (increment law).** Under `Q`, the increment
`B^θ_t − B^θ_s = (X_t + θ t) − (X_s + θ s)` has law `N(0, t−s)`, a clause of
`Btheta_isBrownianOn`. -/
theorem Btheta_increment_map_eq_gaussianReal
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    {X : ℝ≥0 → Ω → ℝ} [hX : IsFilteredPreBrownian X 𝓕 P]
    (θ : ℝ) (T : ℝ≥0) {s t : ℝ≥0} (hst : s ≤ t) (htT : t ≤ T) :
    (P.withDensity fun ω ↦ ENNReal.ofReal (Real.exp (-θ * X T ω - θ ^ 2 * (T : ℝ) / 2))).map
        (fun ω ↦ (X t ω + θ * (t : ℝ)) - (X s ω + θ * (s : ℝ)))
      = gaussianReal 0 (t - s) :=
  (Btheta_isBrownianOn (𝓕 := 𝓕) θ T).2.1 hst htT

end MathFinLib
