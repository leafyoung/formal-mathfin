/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla, Yang Ye
-/
module

public import MathFinLib.Models.StochVol.SABR.Model
public import MathFinLib.Models.BlackScholes.Formula
public import MathFinLib.Models.BlackScholes.BSCallHypFromBrownian
public import MathFinLib.Probability.Brownian.SDE.AbsorbedPath
public import MathFinLib.Probability.Brownian.Ito.Filtered.BrownianFamilySpace
public import MathFinLib.Probability.Brownian.Ito.Filtered.ItoUntilExit
public import MathFinLib.Probability.Brownian.Ito.Filtered.LocalItoFormulaScalar
public import MathFinLib.Probability.Brownian.Ito.Filtered.LocalItoGradient
public import MathFinLib.Probability.Brownian.Ito.Filtered.LocalItoLinear

/-!
# The absorbed SABR process exists and is unique

For `β ∈ [0, 1]`, `|ρ| ≤ 1`, any `ν` and `α`, and `f₀ > 0`, a process with `IsAbsorbedSABR` exists
when `ℱ 0` contains the null sets, and two such processes for the same Brownian motions with
continuous paths agree almost surely at all times in `[0, T]`.

For `β < 1` the transform `X = F ^ (1 - β) / (1 - β)` turns the equation into

`dX = σ dW - b σ² / X dt`, `b = β / (2 (1 - β))`,

whose noise `M = ∫ σ dW` does not depend on `X`. Path by path this is an ordinary equation, solved
by `absorbedPath`; Itô's formula on each interval where `X` is above a level gives back the
equation of `F = ((1 - β) X) ^ (1 / (1 - β))`. Uniqueness goes the same way: the ordinary equation
has one solution up to the first zero, and both processes stay at zero afterwards. For `0 < β < 1`
the coefficient `F ^ β` is not Lipschitz at zero, and for `0 < β < 1 / 2` not even Hölder of order
`1 / 2`. Away from zero it is locally Lipschitz, and uniqueness up to the first zero is standard by
localization (Cao and Huang, Appendix A). The proof here is the one for the ordinary equation.

For `β = 1` the equation is linear. The forward is `f₀ exp(∫₀ᵗ σ dW - ½ ∫₀ᵗ σ² ds)` and never
reaches zero. At `ν = 0` the volatility is the constant `α`, and the forward is the driftless
geometric Brownian motion of Black and Scholes driven by `W`.

`IsAbsorbedSABR` asks for a process that is adapted and continuous on *every* path. The Itô
integral `M` is only almost surely continuous. The proof changes `M` on a null set, and uses the
null sets in `ℱ 0` to keep it adapted. `exists_isAbsorbedSABR_of_version` assumes instead that
`M` has a version that is adapted and continuous on every path. At `ν = 0`, `β = 1` there is such a
version, `α (W_t - W_0)`. A filtration without the null sets can be enlarged by them, and the two
Brownian motions stay a Brownian family.

## Main results

* `exists_isAbsorbedSABR_of_version`: existence from a version of the noise integral.
* `exists_isAbsorbedSABR`: existence when `ℱ 0` contains the null sets.
* `exists_isAbsorbedSABR_nullAugmentation`: existence for the filtration enlarged by the null sets.
* `exists_space_isAbsorbedSABR`: some filtered probability space carries the process.
* `exists_isAbsorbedSABR_one_zero`: at `ν = 0`, `β = 1` existence needs no null sets in `ℱ 0`.
* `IsAbsorbedSABR.stateEquation`: the equation of `X` while `F` is above a level.
* `IsAbsorbedSABR.ae_eq`: pathwise uniqueness.
* `IsAbsorbedSABR.ae_eq_exp`: the closed form of the forward at `β = 1`.
* `IsAbsorbedSABR.ae_eq_gbmValue`: at `ν = 0`, `β = 1` the forward is geometric Brownian motion.
* `IsAbsorbedSABR.price_europeanCall_eq_bsCallFormula`: the Black-Scholes call price at `ν = 0`,
  `β = 1`.

## References

* [Hagan et al., *Managing smile risk*][HaganKumarLesniewskiWoodward2002]
* [Z. Cao and S. Huang, *The Right Wing of the SABR Smile with an Absorbing
  Boundary*][CaoHuang2026], Appendix A, for existence and uniqueness up to the first zero by
  localization
* [F. Black and M. Scholes, *The pricing of options and corporate liabilities*][BlackScholes1973]

## Tags

SABR model, absorption, strong solution, pathwise uniqueness, Lamperti transform, Black-Scholes
model, geometric Brownian motion, MSC 60H10, MSC 91G20
-/

@[expose] public section

noncomputable section
namespace MathFinLib.SABR

open MathFinLib.PowerDiffusion
open MeasureTheory ProbabilityTheory Filter Topology
open MathFinLib.Contracts
open MathFinLib.AbsorbedPath MathFinLib.Volterra
open MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto
open MathFinLib.AdaptedDrift (driftPath stronglyAdapted_driftPath_of_continuous)
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open scoped NNReal ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {Z Z' M : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {β ν ρ α f₀ : ℝ}

/-- **Existence of the absorbed SABR process, from a version of its noise.** Let the Itô integral
`∫ σ dW` of the volatility have an adapted version `M` that is continuous on every path. Then some
process has the property `IsAbsorbedSABR`. -/
theorem exists_isAbsorbedSABR_of_version (h : IsBrownianFamily ![Z, Z'] ℱ μ)
    (hZc : ∀ ω, Continuous fun t ↦ Z t ω) (hZc' : ∀ ω, Continuous fun t ↦ Z' t ω)
    (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (hρ : |ρ| ≤ 1) (ν α : ℝ) (hf₀ : 0 < f₀) (T : ℝ≥0)
    (hM : StronglyAdapted ℱ M) (hMc : ∀ ω, Continuous fun t ↦ M t ω)
    (hMI : ∀ᵐ ω ∂μ, ∀ t ≤ T, M t ω = localItoMod (h.correlated_brownian hρ)
      (pathwiseSquareIntegrable_sabrVol (T := T) (α := α) (ν := ν) h.left_adapted hZc) t ω) :
    ∃ F, IsAbsorbedSABR h hZc hβ hρ ν α f₀ T F := by
  obtain ⟨F, h1, h2, h3, h4, h5, _, h6⟩ := exists_absorbed_of_version (h.correlated_brownian hρ)
    (continuous_correlatedNoise hZc hZc') (stronglyAdapted_sabrVol h.left_adapted)
    (continuous_sabrVol hZc) hβ hβ1 hf₀ T hM hMc hMI
  exact ⟨F, h1, h2, h3, h4, h5, h6⟩

/-- At `ν = 0` the integral of the volatility is `α (W_t - W_0)`. -/
private lemma localItoMod_sabrVol_zero (h : IsBrownianFamily ![Z, Z'] ℱ μ)
    (hZc : ∀ ω, Continuous fun t ↦ Z t ω) (hZc' : ∀ ω, Continuous fun t ↦ Z' t ω)
    (hρ : |ρ| ≤ 1) (α : ℝ) (T : ℝ≥0) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, localItoMod (h.correlated_brownian hρ)
        (pathwiseSquareIntegrable_sabrVol (T := T) (α := α) (ν := 0) h.left_adapted hZc) t ω
      = α * (correlatedNoise ρ Z Z' t ω - correlatedNoise ρ Z Z' 0 ω) := by
  have hW := h.correlated_brownian hρ
  have hWc := continuous_correlatedNoise (ρ := ρ) hZc hZc'
  have h1 : PathwiseSquareIntegrable ℱ T fun (_ : ℝ≥0) (_ : Ω) ↦ (1 : ℝ) :=
    .ofContinuous (fun _ ↦ stronglyMeasurable_const) fun _ ↦ continuous_const
  have hα : PathwiseSquareIntegrable ℱ T fun (_ : ℝ≥0) (_ : Ω) ↦ α * (1 : ℝ) :=
    .ofContinuous (fun _ ↦ stronglyMeasurable_const) fun _ ↦ continuous_const
  have hv := pathwiseSquareIntegrable_sabrVol (T := T) (α := α) (ν := 0) h.left_adapted hZc
  filter_upwards [localItoMod_congr hW hWc hα hv (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ by
      simp only [sabrVol_const_zero, mul_one]),
    localItoMod_const_mul hW hWc α h1 hα, localItoMod_one hW hWc h1] with ω h2 h3 h4 t ht
  rw [h2 t ht, h3 t ht, h4 t ht]

/-- **Existence at `ν = 0`, `β = 1`, without null sets.** The integral of the constant volatility
has the version `α (W_t - W_0)`, continuous on every path. -/
theorem exists_isAbsorbedSABR_one_zero (h : IsBrownianFamily ![Z, Z'] ℱ μ)
    (hZc : ∀ ω, Continuous fun t ↦ Z t ω) (hZc' : ∀ ω, Continuous fun t ↦ Z' t ω)
    (hρ : |ρ| ≤ 1) (α : ℝ) (hf₀ : 0 < f₀) (T : ℝ≥0) :
    ∃ F, IsAbsorbedSABR h hZc (β := 1) zero_le_one hρ 0 α f₀ T F := by
  have hW := h.correlated_brownian hρ
  have hWc := continuous_correlatedNoise (ρ := ρ) hZc hZc'
  refine exists_isAbsorbedSABR_of_version
    (M := fun t ω ↦ α * (correlatedNoise ρ Z Z' t ω - correlatedNoise ρ Z Z' 0 ω))
    h hZc hZc' zero_le_one le_rfl hρ 0 α hf₀ T
    (fun t ↦ ((hW.stronglyAdapted t).sub
      ((hW.stronglyAdapted 0).mono (ℱ.mono zero_le))).const_mul α)
    (fun ω ↦ continuous_const.mul ((hWc ω).sub continuous_const))
    ((localItoMod_sabrVol_zero h hZc hZc' hρ α T).mono fun _ h1 t ht ↦ (h1 t ht).symm)

/-- **Existence of the absorbed SABR process.** On a filtered probability space with two
independent Brownian motions with continuous paths, whose `σ`-algebra at time zero contains the
null sets, some process has the property `IsAbsorbedSABR`. -/
theorem exists_isAbsorbedSABR (h : IsBrownianFamily ![Z, Z'] ℱ μ)
    (hZc : ∀ ω, Continuous fun t ↦ Z t ω) (hZc' : ∀ ω, Continuous fun t ↦ Z' t ω)
    (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (hρ : |ρ| ≤ 1) (ν α : ℝ) (hf₀ : 0 < f₀) (T : ℝ≥0) :
    ∃ F, IsAbsorbedSABR h hZc hβ hρ ν α f₀ T F := by
  have hW := h.correlated_brownian hρ
  have hWc := continuous_correlatedNoise (ρ := ρ) hZc hZc'
  have hS := pathwiseSquareIntegrable_sabrVol (T := T) (α := α) (ν := ν) h.left_adapted hZc
  obtain ⟨M, hM, hMc, hMI⟩ := exists_continuous_version h0
    (localItoMod_isStronglyPredictable hW hWc hS).stronglyAdapted
    (localItoMod_continuousOn hW hWc hS)
  exact exists_isAbsorbedSABR_of_version h hZc hZc' hβ hβ1 hρ ν α hf₀ T hM hMc hMI

/-- **Existence for the null-augmented filtration.** On every filtered probability space with two
independent Brownian motions with continuous paths, some process has the property
`IsAbsorbedSABR` for the filtration enlarged by the null sets. -/
theorem exists_isAbsorbedSABR_nullAugmentation (h : IsBrownianFamily ![Z, Z'] ℱ μ)
    (hZc : ∀ ω, Continuous fun t ↦ Z t ω) (hZc' : ∀ ω, Continuous fun t ↦ Z' t ω)
    (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (hρ : |ρ| ≤ 1) (ν α : ℝ) (hf₀ : 0 < f₀) (T : ℝ≥0) :
    ∃ F, IsAbsorbedSABR (IsBrownianFamily.nullAugmentation h) hZc hβ hρ ν α f₀ T F :=
  exists_isAbsorbedSABR (IsBrownianFamily.nullAugmentation h) hZc hZc'
    le_sup_right hβ hβ1 hρ ν α hf₀ T

/-- **The model is not empty.** For all parameters `β ∈ [0, 1]`, `|ρ| ≤ 1`, `ν`, `α`, `f₀ > 0` and
every horizon, some filtered probability space with two independent Brownian motions with continuous
paths carries an absorbed SABR process. -/
theorem exists_space_isAbsorbedSABR (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (hρ : |ρ| ≤ 1) (ν α : ℝ)
    (hf₀ : 0 < f₀) (T : ℝ≥0) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (ℱ : Filtration ℝ≥0 mΩ) (Z Z' F : ℝ≥0 → Ω → ℝ) (h : IsBrownianFamily ![Z, Z'] ℱ μ)
      (hZc : ∀ ω, Continuous fun t ↦ Z t ω), (∀ ω, Continuous fun t ↦ Z' t ω) ∧
        IsAbsorbedSABR h hZc hβ hρ ν α f₀ T F := by
  obtain ⟨Ω, mΩ, P, hP, 𝓖, W, hW, hc, -⟩ := exists_isBrownianFamily (Fin 2)
  have e : ![W 0, W 1] = W := by funext i; fin_cases i <;> rfl
  have h : IsBrownianFamily ![W 0, W 1] 𝓖 P := e ▸ hW
  obtain ⟨F, hF⟩ := exists_isAbsorbedSABR_nullAugmentation h (hc 0) (hc 1) hβ hβ1 hρ ν α hf₀ T
  exact ⟨Ω, mΩ, P, hP, _, W 0, W 1, F, _, hc 0, hc 1, hF⟩

/-! ### Uniqueness -/

variable {F G : ℝ≥0 → Ω → ℝ}

/-- **The equation of the state.** While `F` is above the level `δ`, `X = F ^ (1 - β) / (1 - β)`
solves the equation with noise `∫ σ dW` and drift `-b σ² / X`, almost surely at all times. -/
theorem IsAbsorbedSABR.stateEquation {h : IsBrownianFamily ![Z, Z'] ℱ μ}
    {hZc : ∀ ω, Continuous fun t ↦ Z t ω} {hβ : 0 ≤ β} {hρ : |ρ| ≤ 1}
    (hF : IsAbsorbedSABR h hZc hβ hρ ν α f₀ T F) (hZc' : ∀ ω, Continuous fun t ↦ Z' t ω)
    (hβ1 : β < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, (∀ s ≤ t, δ < F s ω) → stateOfFwd β (F t ω)
      = (stateOfFwd β f₀ + localItoMod (h.correlated_brownian hρ) (pathwiseSquareIntegrable_sabrVol
          (T := T) (α := α) (ν := ν) h.left_adapted hZc) t ω)
        + ∫ s in Set.Ioc 0 t, cutDrift (fun s ↦ singularDrift β * sabrVol α ν Z s ω ^ 2)
          (stateOfFwd β δ) s (stateOfFwd β (F s ω)) ∂timeMeasure := by
  have hσ := stronglyAdapted_sabrVol (α := α) (ν := ν) h.left_adapted
  have hσc := continuous_sabrVol (α := α) (ν := ν) hZc
  have hW := h.correlated_brownian hρ
  have hWc := continuous_correlatedNoise (ρ := ρ) hZc hZc'
  have hito := ito_until (T := T) (H := sabrVol α ν Z) hW hWc hF.adapted hF.continuous
    (a := fun _ _ ↦ 0) (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ continuous_const)
    (b := fun t ω ↦ sabrVol α ν Z t ω * F t ω ^ β)
    (fun t ↦ (hσ t).mul ((Real.continuous_rpow_const hβ).comp_stronglyMeasurable (hF.adapted t)))
    (fun ω ↦ (hσc ω).mul ((hF.continuous ω).rpow_const fun _ ↦ Or.inr hβ))
    (pathwiseSquareIntegrable_sabrVol h.left_adapted hZc) (c := f₀) hδ
    (f := stateOfFwd β) (f' := fun f ↦ f ^ (-β)) (f'' := fun f ↦ -β * f ^ (-β - 1))
    (fun _ ↦ contDiffAt_stateOfFwd) (fun _ ↦ hasDerivAt_stateOfFwd hβ1)
    (fun _ hf ↦ Real.hasDerivAt_rpow_const (Or.inl hf.ne')) ?_ ?_
  · filter_upwards [hito] with ω hω t ht hs
    rw [hω t ht hs, add_right_comm]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs' ↦ ?_
    have h1 := hs s hs'.2
    simp only [cutDrift, max_eq_left (stateOfFwd_le hβ1 hδ.le h1.le)]
    exact stateOfFwd_drift hβ1 (hδ.trans h1) _
  · filter_upwards [hF.equation] with ω hω t ht hs
    rw [hω t ht fun s hst ↦ hδ.trans_le (hs s hst.le)]
    simp [driftPath]
  · intro ω t ht
    have h1 : 0 < F t ω := hδ.trans_le (ht t le_rfl)
    rw [mul_comm, mul_assoc, ← Real.rpow_add h1, add_neg_cancel, Real.rpow_zero, mul_one]

/-- **The forward at `β = 1`** is `f₀ exp(∫₀ᵗ σ dW - ½ ∫₀ᵗ σ² ds)`, almost surely at all times in
`[0, T]`. It never reaches zero. No moment of `F` is assumed. -/
theorem IsAbsorbedSABR.ae_eq_exp {h : IsBrownianFamily ![Z, Z'] ℱ μ}
    {hZc : ∀ ω, Continuous fun t ↦ Z t ω} {hβ : (0 : ℝ) ≤ 1} {hρ : |ρ| ≤ 1}
    (hF : IsAbsorbedSABR h hZc (β := 1) hβ hρ ν α f₀ T F)
    (hZc' : ∀ ω, Continuous fun t ↦ Z' t ω) (hf₀ : 0 < f₀) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, F t ω = f₀ * Real.exp (localItoMod (h.correlated_brownian hρ)
        (pathwiseSquareIntegrable_sabrVol (T := T) (α := α) (ν := ν) h.left_adapted hZc) t ω
      - 1 / 2 * ∫ s in Set.Ioc 0 t, sabrVol α ν Z s ω ^ 2 ∂timeMeasure) := by
  have hW := h.correlated_brownian hρ
  have hWc := continuous_correlatedNoise (ρ := ρ) hZc hZc'
  have hS : PathwiseSquareIntegrable ℱ T fun t ω ↦ sabrVol α ν Z t ω * F t ω := by
    simpa only [Real.rpow_one] using pathwiseSquareIntegrable_sabr (T := T) (α := α) (ν := ν) hβ
      h.left_adapted hZc hF.adapted hF.continuous
  refine ae_eq_exp_of_solves_linear hW hWc (stronglyAdapted_sabrVol h.left_adapted)
    (continuous_sabrVol hZc) hF.adapted hF.continuous hF.nonneg hF.initial hf₀ hS ?_
  filter_upwards [hF.equation, localItoMod_congr hW hWc hS
    (pathwiseSquareIntegrable_sabr (T := T) (α := α) (ν := ν) hβ h.left_adapted hZc hF.adapted
      hF.continuous)
    (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ by simp only [Real.rpow_one])] with ω h1 h2 t ht hpos
  rw [h1 t ht hpos, h2 t ht]

/-- **The Black-Scholes corner.** At `ν = 0`, `β = 1` the forward is the driftless geometric
Brownian motion of volatility `α` driven by `W = ρ Z + √(1 - ρ²) Z'`, almost surely at all times
in `[0, T]`. -/
theorem IsAbsorbedSABR.ae_eq_gbmValue {h : IsBrownianFamily ![Z, Z'] ℱ μ}
    {hZc : ∀ ω, Continuous fun t ↦ Z t ω} {hβ : (0 : ℝ) ≤ 1} {hρ : |ρ| ≤ 1}
    (hF : IsAbsorbedSABR h hZc (β := 1) hβ hρ 0 α f₀ T F)
    (hZc' : ∀ ω, Continuous fun t ↦ Z' t ω) (hf₀ : 0 < f₀) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, F t ω = gbmValue f₀ 0 α t (correlatedNoise ρ Z Z' t ω) := by
  filter_upwards [hF.ae_eq_exp hZc' hf₀, localItoMod_sabrVol_zero h hZc hZc' hρ α T,
    (h.correlated_brownian hρ).toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω h1 h2 h3 t ht
  have h4 : ∫ s in Set.Ioc 0 t, sabrVol α 0 Z s ω ^ 2 ∂timeMeasure = t * α ^ 2 := by
    simp only [sabrVol_const_zero]
    exact MathFinLib.AdaptedDrift.driftPath_const (α ^ 2) t ω
  have h5 : correlatedNoise ρ Z Z' 0 ω = 0 := h3
  rw [h1 t ht, h2 t ht, h4, h5, sub_zero, gbmValue]
  congr 2
  ring

/-- In a market with numéraire `1` whose asset at `T` is the forward at `ν = 0`, `β = 1`, the call
has the Black-Scholes price at rate zero. The theorem does not say that `μ` is a pricing measure of
the market. -/
theorem IsAbsorbedSABR.price_europeanCall_eq_bsCallFormula {h : IsBrownianFamily ![Z, Z'] ℱ μ}
    {hZc : ∀ ω, Continuous fun t ↦ Z t ω} {hβ : (0 : ℝ) ≤ 1} {hρ : |ρ| ≤ 1}
    (hF : IsAbsorbedSABR h hZc (β := 1) hβ hρ 0 α f₀ T F)
    (hZc' : ∀ ω, Continuous fun t ↦ Z' t ω) {M : Market Unit Ω} (hN : M.IsMoneyMarket 0)
    (hM : M.asset () T = F T) {K : ℝ} (hα : 0 < α) (hf₀ : 0 < f₀) (hK : 0 < K) (hT : 0 < T) :
    M.price μ (europeanCall K T) = bsCallFormula K 0 α f₀ T := by
  have hZ := BSCallHyp.of_isPreBrownian μ _ (h.correlated_brownian hρ).toIsPreBrownianReal
    (r := 0) hf₀ hK hα (NNReal.coe_pos.2 hT)
  rw [Market.price_europeanCall_of_numeraire_exp (r := 0) hN,
    ← integral_bsCall_payoff_eq_bsCallFormula hZ, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hF.ae_eq_gbmValue hZc' hf₀] with ω hω
  simp only [hM, hω T le_rfl, gbmValue, bsTerminal, Real.toNNReal_coe]
  rw [mul_assoc α, mul_div_cancel₀ _ (Real.sqrt_pos.2 (NNReal.coe_pos.2 hT)).ne']

/-- **Pathwise uniqueness.** For `0 ≤ β ≤ 1` and `f₀ > 0`, two absorbed SABR processes with the same
data, for the same two Brownian motions with continuous paths, agree almost surely at all times in
`[0, T]`. -/
theorem IsAbsorbedSABR.ae_eq {h : IsBrownianFamily ![Z, Z'] ℱ μ}
    {hZc : ∀ ω, Continuous fun t ↦ Z t ω} {hβ : 0 ≤ β} {hρ : |ρ| ≤ 1}
    (hF : IsAbsorbedSABR h hZc hβ hρ ν α f₀ T F) (hG : IsAbsorbedSABR h hZc hβ hρ ν α f₀ T G)
    (hZc' : ∀ ω, Continuous fun t ↦ Z' t ω) (hβ1 : β ≤ 1) (hf₀ : 0 < f₀) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, F t ω = G t ω := by
  rcases hβ1.eq_or_lt with rfl | hβ1
  · filter_upwards [hF.ae_eq_exp hZc' hf₀, hG.ae_eq_exp hZc' hf₀] with ω h1 h2 t ht
    rw [h1 t ht, h2 t ht]
  have hσc := continuous_sabrVol (α := α) (ν := ν) hZc
  filter_upwards [ae_all_iff.2 fun n ↦ hF.stateEquation hZc' hβ1 (cutLevel_pos n),
    ae_all_iff.2 fun n ↦ hG.stateEquation hZc' hβ1 (cutLevel_pos n)] with ω h1 h2
  have hq : Continuous fun s ↦ singularDrift β * sabrVol α ν Z s ω ^ 2 :=
    continuous_const.mul ((hσc ω).pow 2)
  -- the two agree while both are positive
  have hA (t : ℝ≥0) (ht : t ≤ T) (hf : ∀ s ≤ t, 0 < F s ω) (hg : ∀ s ≤ t, 0 < G s ω) :
      F t ω = G t ω := by
    obtain ⟨u, hu, hmin⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_isMinOn
      ⟨0, le_rfl, zero_le⟩ ((hF.continuous ω).min (hG.continuous ω)).continuousOn
    obtain ⟨n, hn⟩ := exists_cutLevel_lt (lt_min (hf u hu.2) (hg u hu.2))
    have hlev (s : ℝ≥0) (hs : s ≤ t) : cutLevel n < min (F s ω) (G s ω) :=
      hn.trans_le (hmin (show s ∈ Set.Icc 0 t from ⟨zero_le, hs⟩))
    have hF' (s : ℝ≥0) (hs : s ≤ t) := (hlev s hs).trans_le (min_le_left _ _)
    have hG' (s : ℝ≥0) (hs : s ≤ t) := (hlev s hs).trans_le (min_le_right _ _)
    have hle (s : ℝ≥0) (hs : s ≤ t) :=
      stateOfFwd_le hβ1 (cutLevel_pos n).le (hF' s hs).le
    have key := eq_of_cutDrift hq (stateOfFwd_pos hβ1 (cutLevel_pos n))
      ((continuous_stateOfFwd hβ1).comp (hF.continuous ω))
      ((continuous_stateOfFwd hβ1).comp (hG.continuous ω))
      (fun s hs ↦ h1 n s (hs.trans ht) fun r hr ↦ hF' r (hr.trans hs))
      (fun s hs ↦ h2 n s (hs.trans ht) fun r hr ↦ hG' r (hr.trans hs)) hle hle t le_rfl
    have h3 := congrArg (fwdOfState β) key
    simpa only [Function.comp_apply, fwdOfState_stateOfFwd hβ1 (hF.nonneg t ω),
      fwdOfState_stateOfFwd hβ1 (hG.nonneg t ω)] using h3
  intro t ht
  rcases (hF.nonneg t ω).eq_or_lt with h0 | h0
  · rcases (hG.nonneg t ω).eq_or_lt with h0' | h0'
    · rw [← h0, ← h0']
    · exact (eq_of_pos_of_agree (T := T) (hG.continuous ω) (hF.continuous ω)
        (fun s ↦ hF.nonneg s ω) (by rw [hF.initial]; exact hf₀) (hG.absorbed ω)
        (fun s ↦ hG.nonneg s ω) (fun s hs a b ↦ (hA s hs b a).symm) t ht h0').symm
  · exact eq_of_pos_of_agree (T := T) (hF.continuous ω) (hG.continuous ω)
      (fun s ↦ hG.nonneg s ω) (by rw [hG.initial]; exact hf₀) (hF.absorbed ω)
      (fun s ↦ hF.nonneg s ω) hA t ht h0

end MathFinLib.SABR
