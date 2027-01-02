/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye, Raphael Coelho
-/
module

public import MathFinLib.Models.Forwards.AR1OUCalibration
public import MathFinLib.Models.Rates.GaussianShortRateSDE
public import MathFinLib.Models.Rates.NelsonSiegelSvensson
public import MathFinLib.Models.Rates.VasicekMarketPDE
public import MathFinLib.Probability.Analysis.IndepFreezing
public import MathFinLib.Probability.Brownian.Reflected.ReflectedOUGaussian
public import MathFinLib.Probability.Dependence.IndepPast
public import MathFinLib.Probability.Filtering.KalmanFilter

/-!
# Vasicek yields quoted with errors as a linear Gaussian state-space model

A short-rate model is estimated from yields. The short rate `r` itself is not observed. At the times
`Δ, 2Δ, …` the yields of a few maturities `τ i` are quoted, each with an error. In the Vasicek model
`dr = κ(θ - r) dt + σ dB` this is a linear Gaussian state-space model:

* the rate at equal steps is an autoregression,
  `r_{(k+1)Δ} = θ(1 - e^{-κΔ}) + e^{-κΔ} r_{kΔ} + w_k`, with independent
  `w_k ~ N(0, σ²(1 - e^{-2κΔ})/(2κ))`;
* the yield of maturity `τ` is affine in the rate, `-log A(τ)/τ + r (1 - e^{-κτ})/(κτ)`. The loading
  is the Nelson–Siegel slope factor `nssSlope (κτ)`.

So the results of `MathFinLib.StateSpaceModel` apply. The Kalman filter gives the law of the short
rate given the quotes, and the likelihood of the parameters is the product of the normal one-step
densities.

The yields are those of the market prices of a unit payment (`vasicekBondPrice`). The mean level
`θ'` of the rate under the pricing measure may differ from its mean level `θ` under the measure of
the quotes. The parameters `κ` and `σ` are the same under both. The starting rate `r₀` is constant.

## Main definitions

* `vasicekYieldModel`: the parameters of the state-space model.
* `vasicekStepNoise`: the noise of one step, a Wiener integral over the step.

## Main results

* `neg_log_vasicekBondPrice_div`: the yield is affine in the short rate.
* `gaussRatePath_succ_mul`: the rate at equal steps is an autoregression on every path.
* `vasicekStepNoise_zero_ae_eq`: the noise of the first step is `ouStepResidual`.
* `hasLaw_vasicekStepNoise`: the law of the noise of a step.
* `iIndepFun_vasicekStepNoise`: the noises of the steps are independent.
* `isAdmissible_vasicekYieldModel`: its covariances are admissible.
* `isSolution_vasicekYieldModel`: the rate and the quotes follow the state-space model.
* `hasCondDistrib_shortRate_of_yields`: the Kalman filter is the conditional law of the short rate
  given the quotes.
* `hasLaw_vasicekYields`: the likelihood of the quotes.

## References

* [O. Vasicek, *An equilibrium characterization of the term structure*][Vasicek1977]
* [S. Särkkä, *Bayesian Filtering and Smoothing*][Sarkka2013], Theorem 4.2

## Tags

Vasicek model, yield curve, Kalman filter, state-space model, estimation, MSC 91G30, MSC 62M10,
JEL E43
-/

@[expose] public section

namespace MathFinLib.Rates

open MeasureTheory ProbabilityTheory Matrix WithLp
open MathFinLib.WienerByParts
open scoped NNReal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The Vasicek yield is affine in the short rate**, for `κ > 0`. The yield `-log P(τ, r) / τ` of
the market price `P(τ, r)` of one unit paid after `τ > 0`, when the short rate is `r`, is
`-log A(τ) / τ` plus `r` times the loading `nssSlope (κτ) = (1 - e^{-κτ})/(κτ)`. -/
theorem neg_log_vasicekBondPrice_div {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {ν : Measure Ω'}
    [IsProbabilityMeasure ν] {W : ℝ≥0 → Ω' → ℝ}
    (hW : IsMeasurablePathPreBrownian W ν) (θ σ : ℝ) {κ : ℝ} (hκ : 0 < κ) {τ : ℝ} (hτ : 0 < τ)
    (r : ℝ) :
    -Real.log (vasicekBondPrice hW θ σ hκ τ r) / τ = -Real.log (vasicekBondA θ σ κ τ) / τ
      + nssSlope (κ * τ) * r := by
  rw [vasicekBondPrice_eq_formula hW θ σ hκ hτ.le, vasicekBondFormula,
    Real.log_mul (by rw [vasicekBondA]; positivity) (Real.exp_ne_zero _), Real.log_exp,
    vasicekBondB, nssSlope]
  ring

/-- The state-space model of Vasicek yields. The state is the short rate at the times `kΔ`, from
`r₀`, with mean level `θ`. The observations are the zero yields of the maturities `τ i` with an
error of covariance `R`. The bond prices behind them have the mean level `θ'`, that of the pricing
measure. -/
noncomputable def vasicekYieldModel (κ θ θ' σ r₀ Δ : ℝ) (τ : ι → ℝ) (R : Matrix ι ι ℝ) :
    StateSpaceModel Unit ι where
  c := toLp 2 fun _ ↦ θ * (1 - Real.exp (-(κ * Δ)))
  Φ := Real.exp (-(κ * Δ)) • 1
  Q := vasicekSDEVariance σ κ Δ • 1
  a := toLp 2 fun i ↦ -Real.log (vasicekBondA θ' σ κ (τ i)) / τ i
  B := of fun i _ ↦ nssSlope (κ * τ i)
  R := R
  m₀ := toLp 2 fun _ ↦ r₀
  P₀ := 0

omit [Fintype ι] [DecidableEq ι] in
theorem isAdmissible_vasicekYieldModel (κ θ θ' σ r₀ : ℝ) {Δ : ℝ} (hΔ : 0 ≤ Δ) (τ : ι → ℝ)
    {R : Matrix ι ι ℝ} (hR : R.PosDef) :
    (vasicekYieldModel κ θ θ' σ r₀ Δ τ R).IsAdmissible where
  posSemidef_P₀ := .zero
  posSemidef_Q := .smul .one (vasicekSDEVariance_nonneg σ κ hΔ)
  posDef_R := hR

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- The noise that enters the short rate between `kΔ` and `(k+1)Δ`:
`e^{-κ(k+1)Δ} ∫_{kΔ}^{(k+1)Δ} σ e^{κs} dB_s`. -/
noncomputable def vasicekStepNoise (κ σ : ℝ) (B : ℝ≥0 → Ω → ℝ) (Δ : ℝ≥0) (k : ℕ) (ω : Ω) : ℝ :=
  Real.exp (-(κ * ((k + 1 : ℕ) * Δ : ℝ≥0))) * (expWienerIntegral κ σ B ((k + 1 : ℕ) * Δ) ω
    - expWienerIntegral κ σ B (k * Δ) ω)

/-- **The Vasicek rate at equal steps is an autoregression**, for `κ ≠ 0` and on every path:
`r_{(k+1)Δ} = θ(1 - e^{-κΔ}) + e^{-κΔ} r_{kΔ}` plus the noise of the step. -/
theorem gaussRatePath_succ_mul (θ σ r₀ : ℝ) {κ : ℝ} (hκ : κ ≠ 0) (B : ℝ≥0 → Ω → ℝ) (Δ : ℝ≥0)
    (k : ℕ) (ω : Ω) :
    gaussRatePath (fun _ ↦ κ * θ) κ σ r₀ B ((k + 1 : ℕ) * Δ) ω
      = θ * (1 - Real.exp (-(κ * Δ)))
        + Real.exp (-(κ * Δ)) * gaussRatePath (fun _ ↦ κ * θ) κ σ r₀ B (k * Δ) ω
        + vasicekStepNoise κ σ B Δ k ω := by
  have he : Real.exp (-(κ * ((k + 1 : ℕ) * Δ : ℝ≥0)))
      = Real.exp (-(κ * Δ)) * Real.exp (-(κ * (k * Δ : ℝ≥0))) := by
    rw [← Real.exp_add]
    congr 1
    push_cast
    ring
  rw [gaussRatePath, gaussRatePath, HullWhite.deterministic_const _ _ _ _ hκ,
    HullWhite.deterministic_const _ _ _ _ hκ, mul_div_cancel_left₀ _ hκ, vasicekStepNoise,
    vasicekSDEMean, vasicekSDEMean, he]
  ring

section Noise

variable [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} (hB : IsMeasurablePathPreBrownian B μ)
  (hBc : ∀ ω, Continuous fun s ↦ B s ω)
include hB hBc

/-- The noise of a step is independent of the Wiener integral at the earlier grid times. -/
private lemma indepFun_vasicekStepNoise {κ : ℝ} (hκ : 0 < κ) (σ : ℝ) (Δ : ℝ≥0) (k : ℕ) :
    IndepFun (fun ω (j : Fin (k + 1)) ↦ expWienerIntegral κ σ B (j * Δ) ω)
      (vasicekStepNoise κ σ B Δ k) μ := by
  have hG := isGaussianProcess_expWienerIntegral hB hBc κ σ
  have hL (t) := (hG.hasGaussianLaw_eval t).memLp_two
  have hm (t) : Measurable (expWienerIntegral κ σ B t) :=
    measurable_expWienerIntegral (fun s _ ↦ hB.measurable s) hBc κ σ
  have hN : Measurable (vasicekStepNoise κ σ B Δ k) :=
    ((hm _).sub (hm _)).const_mul _
  have hS : IsGaussianProcess (Sum.elim (fun (j : Fin (k + 1)) ↦ expWienerIntegral κ σ B (j * Δ))
      fun _ : Unit ↦ vasicekStepNoise κ σ B Δ k) μ := by
    classical
    refine hG.of_isGaussianProcess fun s ↦ ?_
    cases s with
    | inl j => exact ⟨{(j * Δ : ℝ≥0)}, .proj ⟨_, by simp⟩, fun ω ↦ rfl⟩
    | inr _ => exact ⟨{(k + 1 : ℕ) * Δ, k * Δ},
        Real.exp (-(κ * ((k + 1 : ℕ) * Δ : ℝ≥0))) • (.proj ⟨(k + 1 : ℕ) * Δ, by simp⟩
          - .proj ⟨k * Δ, by simp⟩), fun ω ↦ rfl⟩
  have h := hS.indepFun_of_covariance_eq_zero (fun j ↦ (hm _).aemeasurable)
    (fun _ ↦ hN.aemeasurable) fun j _ ↦ ?_
  · exact h.comp measurable_id (measurable_pi_apply ())
  have hj : (j : ℝ≥0) ≤ k := by exact_mod_cast Nat.lt_succ_iff.1 j.2
  have h1 : (j * Δ : ℝ≥0) ≤ (k + 1 : ℕ) * Δ := by
    gcongr
    exact_mod_cast j.2.le
  have h2 : (j * Δ : ℝ≥0) ≤ k * Δ := by gcongr
  unfold vasicekStepNoise
  rw [covariance_const_mul_right, covariance_fun_sub_right (hL _) (hL _) (hL _),
    ReflectedOU.covariance_expWienerIntegral hB hBc hκ,
    ReflectedOU.covariance_expWienerIntegral hB hBc hκ, min_eq_left (by exact_mod_cast h1),
    min_eq_left (by exact_mod_cast h2), sub_self, mul_zero]

/-- For `κ > 0` and a Brownian motion `B` with continuous paths, the noises of the steps are
independent. -/
theorem iIndepFun_vasicekStepNoise {κ : ℝ} (hκ : 0 < κ) (σ : ℝ) (Δ : ℝ≥0) :
    iIndepFun (vasicekStepNoise κ σ B Δ) μ := by
  let E (k : ℕ) (ω : Ω) (j : Fin (k + 1)) : ℝ := expWienerIntegral κ σ B (j * Δ) ω
  refine iIndepFun_of_indep_past (𝒢 := fun k ↦ .comap (E k) inferInstance) (fun a b hab ↦ ?_)
    (fun k ↦ ?_) fun k ↦ (indepFun_vasicekStepNoise hB hBc hκ σ Δ k).symm
  · have h : E a = (fun x (j : Fin (a + 1)) ↦ x (j.castLE (by omega))) ∘ E b := rfl
    change MeasurableSpace.comap (E a) inferInstance ≤ MeasurableSpace.comap (E b) inferInstance
    rw [h, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (Measurable.comap_le (by fun_prop))
  · have h (j : Fin (k + 2)) : Measurable[.comap (E (k + 1)) inferInstance] fun ω ↦ E (k + 1) ω j :=
      (measurable_pi_apply j).comp (comap_measurable (E (k + 1)))
    exact ((h (Fin.last _)).sub (h (Fin.last k).castSucc)).const_mul _

/-- For a Brownian motion `B` with continuous paths, the noise of the first step is almost surely
the residual `ouStepResidual` of one step from a constant start. -/
theorem vasicekStepNoise_zero_ae_eq (r₀ θ σ κ : ℝ) (Δ : ℝ≥0) :
    vasicekStepNoise κ σ B Δ 0 =ᵐ[μ] ouStepResidual hB.toIsPreBrownianReal r₀ θ σ κ Δ := by
  filter_upwards [exp_neg_mul_expWienerIntegral_ae_eq hB hBc κ σ Δ] with ω h
  have h0 : expWienerIntegral κ σ B 0 ω = 0 := by simp [expWienerIntegral]
  have hK : ouKernelLp κ Δ = kernelLp (continuous_exp_neg_mul_sub κ Δ) Δ := rfl
  simp only [vasicekStepNoise, ouStepResidual, vasicekSDEMean, ouPhiFromK, hK, Nat.cast_zero,
    zero_add, Nat.cast_one, one_mul, zero_mul, h0, sub_zero, h]
  ring

/-- For `κ > 0` and a Brownian motion `B` with continuous paths, the noise of a step is normal,
centred, with the variance of the short rate after a time `Δ`. By `gaussRatePath_succ_mul` the noise
is what the rate at `(k+1)Δ` adds to a constant and the decayed rate `e^{-κΔ} r_{kΔ}`. It is
independent of `r_{kΔ}`, so the variances add. -/
theorem hasLaw_vasicekStepNoise {κ : ℝ} (hκ : 0 < κ) (σ : ℝ) (Δ : ℝ≥0) (k : ℕ) :
    HasLaw (vasicekStepNoise κ σ B Δ k) (gaussianReal 0 (vasicekSDEVariance σ κ Δ).toNNReal) μ := by
  have hG := isGaussianProcess_expWienerIntegral hB hBc κ σ
  have hL (t) := (hG.hasGaussianLaw_eval t).memLp_two
  have hN : HasGaussianLaw (vasicekStepNoise κ σ B Δ k) μ :=
    (hG.hasGaussianLaw_fun_sub (s := (k + 1 : ℕ) * Δ) (t := k * Δ)).map (.lsmul ℝ ℝ _)
  refine ⟨hN.aemeasurable, ?_⟩
  rw [hN.map_eq_gaussianReal]
  congr 2
  · simp only [vasicekStepNoise]
    rw [integral_const_mul, integral_sub ((hL _).integrable one_le_two)
      ((hL _).integrable one_le_two), integral_expWienerIntegral hB hBc,
      integral_expWienerIntegral hB hBc, sub_zero, mul_zero]
  · let r (j : ℕ) := gaussRatePath (fun _ ↦ κ * 0) κ σ 0 B (j * Δ)
    have hr (j : ℕ) := hasLaw_gaussRatePath hB hBc (fun _ ↦ κ * 0) κ σ 0 hκ.ne' (j * Δ)
    have hV (j : ℕ) : Var[r j; μ] = vasicekSDEVariance σ κ (j * Δ : ℝ≥0) := by
      rw [(hr j).variance_eq, variance_id_gaussianReal,
        Real.coe_toNNReal _ (vasicekSDEVariance_nonneg σ κ (NNReal.coe_nonneg _))]
    have hrL : MemLp (r k) 2 μ := (hr k).hasGaussianLaw.memLp_two
    have hi : IndepFun (fun ω ↦ Real.exp (-(κ * Δ)) * r k ω) (vasicekStepNoise κ σ B Δ k) μ :=
      (indepFun_vasicekStepNoise hB hBc hκ σ Δ k).comp
        (φ := fun h : Fin (k + 1) → ℝ ↦ Real.exp (-(κ * Δ))
          * (HullWhite.deterministic (fun _ ↦ κ * 0) κ 0 (k * Δ : ℝ≥0)
            + Real.exp (-(κ * (k * Δ : ℝ≥0))) * h (Fin.last k))) (by fun_prop) measurable_id
    have h := hi.variance_fun_add (hrL.const_mul _) hN.memLp_two
    have he : (fun ω ↦ Real.exp (-(κ * Δ)) * r k ω + vasicekStepNoise κ σ B Δ k ω) = r (k + 1) := by
      funext ω
      simp only [r, gaussRatePath_succ_mul 0 σ 0 hκ.ne' B Δ k ω]
      ring
    rw [he, variance_const_mul, hV, hV] at h
    have h1 : Real.exp (-(2 * κ * ((k + 1 : ℕ) * Δ : ℝ≥0)))
        = Real.exp (-(κ * Δ)) ^ 2 * Real.exp (-(2 * κ * (k * Δ : ℝ≥0))) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      push_cast
      ring
    have h2 : Real.exp (-(2 * κ * Δ)) = Real.exp (-(κ * Δ)) ^ 2 := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    simp only [vasicekSDEVariance] at h ⊢
    rw [h1] at h
    rw [h2]
    linear_combination -h

end Noise

/-- **Vasicek yields quoted with errors are a linear Gaussian state-space model.** Let `r` solve
`dr = κ(θ - r) dt + σ dB` from the constant `r₀`, with `κ > 0` and `B` a Brownian motion with
continuous paths. Let `y k i` be the yield of maturity `τ i > 0` at the time `(k+1)Δ` plus the error
`v k i`. The yields are those of the market prices `vasicekBondPrice`, whose mean level `θ'` under
the pricing measure `ν` may differ from `θ`. The errors `v 0, v 1, …` are `N(0, R)`, independent of
each other and of the path of `B`. Then the rate at the times `kΔ` and the quotes `y` follow
`vasicekYieldModel`. -/
theorem isSolution_vasicekYieldModel [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsMeasurablePathPreBrownian B μ)
    (hBc : ∀ ω, Continuous fun s ↦ B s ω) {Ω' : Type*} {mΩ' : MeasurableSpace Ω'}
    {ν : Measure Ω'} [IsProbabilityMeasure ν] {W : ℝ≥0 → Ω' → ℝ}
    (hW : IsMeasurablePathPreBrownian W ν) {κ : ℝ} (hκ : 0 < κ) (θ θ' σ r₀ : ℝ) (Δ : ℝ≥0)
    {τ : ι → ℝ} (hτ : ∀ i, 0 < τ i) (R : Matrix ι ι ℝ) {v : ℕ → Ω → EuclideanSpace ℝ ι}
    (hvm : ∀ k, Measurable (v k)) (hv : ∀ k, HasLaw (v k) (multivariateGaussian 0 R) μ)
    (hvi : iIndepFun v μ) (hBv : IndepFun (fun ω t ↦ B t ω) (fun ω k ↦ v k ω) μ) :
    (vasicekYieldModel κ θ θ' σ r₀ Δ τ R).IsSolution
      (fun k ω ↦ toLp 2 fun _ ↦ gaussRatePath (fun _ ↦ κ * θ) κ σ r₀ B (k * Δ) ω)
      (fun k ω ↦ toLp 2 (fun i ↦ -Real.log (vasicekBondPrice hW θ' σ hκ (τ i)
        (gaussRatePath (fun _ ↦ κ * θ) κ σ r₀ B ((k + 1 : ℕ) * Δ) ω)) / τ i) + v k ω)
      (fun k ω ↦ toLp 2 fun _ ↦ vasicekStepNoise κ σ B Δ k ω) v μ := by
  have hr0 (ω : Ω) : gaussRatePath (fun _ ↦ κ * θ) κ σ r₀ B ((0 : ℕ) * Δ) ω = r₀ := by
    simp [gaussRatePath, HullWhite.deterministic_const _ _ _ _ hκ.ne', vasicekSDEMean,
      expWienerIntegral]
  have hm {m : MeasurableSpace Ω} (h : ∀ s, Measurable[m] (B s)) (k : ℕ) :
      Measurable[m] (vasicekStepNoise κ σ B Δ k) :=
    ((measurable_expWienerIntegral (fun s _ ↦ h s) hBc κ σ).sub
      (measurable_expWienerIntegral (fun s _ ↦ h s) hBc κ σ)).const_mul _
  have hNm := hm hB.measurable
  have hw (t : ℕ) : IndepFun (fun ω (j : Fin t) ↦ vasicekStepNoise κ σ B Δ j ω)
      (vasicekStepNoise κ σ B Δ t) μ :=
    (indepFun_vasicekStepNoise hB hBc hκ σ Δ t).comp
      (φ := fun (h : Fin (t + 1) → ℝ) (j : Fin t) ↦ Real.exp (-(κ * ((j + 1 : ℕ) * Δ : ℝ≥0)))
        * (h j.succ - h j.castSucc)) (by fun_prop) measurable_id
  have hNv : IndepFun (fun ω (j : ℕ) ↦ vasicekStepNoise κ σ B Δ j ω) (fun ω k ↦ v k ω) μ := by
    rw [IndepFun_iff_Indep] at hBv ⊢
    refine indep_of_indep_of_le_left hBv (Measurable.comap_le ?_)
    exact @Measurable.of_eval _ _ _ (_) _ _ fun j ↦ hm (fun s ↦
      (measurable_pi_apply s).comp (comap_measurable _)) j
  have hvv (t : ℕ) : IndepFun (fun ω (j : Fin t) ↦ v j ω) (v t) μ := by
    have h := hvi.indepFun_finset (Finset.range t) {t} (by simp) hvm
    exact h.comp (φ := fun (h : Finset.range t → EuclideanSpace ℝ ι) (j : Fin t) ↦ h ⟨j, by simp⟩)
      (ψ := fun h : ({t} : Finset ℕ) → EuclideanSpace ℝ ι ↦ h ⟨t, by simp⟩)
      (by fun_prop) (by fun_prop)
  refine ⟨fun k ω ↦ ?_, fun k ω ↦ ?_, ?_, fun k ↦ ?_, hv, fun t ↦ ?_, fun t ↦ ?_⟩
  · ext
    rw [gaussRatePath_succ_mul θ σ r₀ hκ.ne']
    simp [vasicekYieldModel]
  · congr 1
    ext i
    simp [vasicekYieldModel, mulVec, dotProduct,
      neg_log_vasicekBondPrice_div hW θ' σ hκ (hτ i)]
  · have h := HasLaw.toLp_unique (ι := Unit) (μ := μ) (X := fun _ ↦ r₀) (m := r₀) (q := 0)
      ⟨by fun_prop, by simp⟩
    simp only [hr0]
    rw [NNReal.coe_zero, zero_smul] at h
    exact h
  · have h := (hasLaw_vasicekStepNoise hB hBc hκ σ Δ k).toLp_unique (ι := Unit)
    rw [Real.coe_toNNReal _ (vasicekSDEVariance_nonneg σ κ Δ.coe_nonneg)] at h
    exact h
  · have h := indepFun_prodMk_of_indepFun_prodMk (X := fun ω (j : Fin t) ↦ v j ω)
      (Y := vasicekStepNoise κ σ B Δ t) (W := fun ω (j : Fin t) ↦ vasicekStepNoise κ σ B Δ j ω)
      (by fun_prop) (by fun_prop) (by fun_prop)
      (hNv.symm.comp (φ := fun (h : ℕ → EuclideanSpace ℝ ι) (j : Fin t) ↦ h j)
        (ψ := fun h : ℕ → ℝ ↦ (h t, fun j : Fin t ↦ h j))
        (by fun_prop) (by fun_prop)) (hw t).symm
    simp only [hr0]
    exact h.symm.comp
      (φ := fun p : (Fin t → EuclideanSpace ℝ ι) × (Fin t → ℝ) ↦
        ((toLp 2 fun _ ↦ r₀ : EuclideanSpace ℝ Unit),
      fun j : Fin t ↦ ((toLp 2 fun _ ↦ p.2 j : EuclideanSpace ℝ Unit), p.1 j)))
      (ψ := fun z : ℝ ↦ (toLp 2 fun _ ↦ z : EuclideanSpace ℝ Unit)) (by fun_prop) (by fun_prop)
  · have h := indepFun_prodMk_of_indepFun_prodMk
      (X := fun ω (j : Fin (t + 1)) ↦ vasicekStepNoise κ σ B Δ j ω)
      (Y := v t) (W := fun ω (j : Fin t) ↦ v j ω)
      (by fun_prop) (by fun_prop) (by fun_prop)
      (hNv.comp (φ := fun (h : ℕ → ℝ) (j : Fin (t + 1)) ↦ h j)
        (ψ := fun h : ℕ → EuclideanSpace ℝ ι ↦ (h t, fun j : Fin t ↦ h j))
        (by fun_prop) (by fun_prop)) (hvv t).symm
    simp only [hr0]
    exact h.symm.comp
      (φ := fun p : (Fin (t + 1) → ℝ) × (Fin t → EuclideanSpace ℝ ι) ↦
        (((toLp 2 fun _ ↦ r₀ : EuclideanSpace ℝ Unit),
      fun j : Fin t ↦ ((toLp 2 fun _ ↦ p.1 j.castSucc : EuclideanSpace ℝ Unit), p.2 j)),
        (toLp 2 fun _ ↦ p.1 (Fin.last t) : EuclideanSpace ℝ Unit))) (by fun_prop) measurable_id

/-- **The Kalman filter is the conditional law of the Vasicek short rate given the yield quotes.**
In the setting of `isSolution_vasicekYieldModel`, with `R` positive definite, the law of
`r_{tΔ}` given the quotes `y 0, …, y (t-1)` is normal, with the mean and the covariance of the
Kalman recursion of `vasicekYieldModel`. -/
theorem hasCondDistrib_shortRate_of_yields [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsMeasurablePathPreBrownian B μ)
    (hBc : ∀ ω, Continuous fun s ↦ B s ω) {Ω' : Type*} {mΩ' : MeasurableSpace Ω'}
    {ν : Measure Ω'} [IsProbabilityMeasure ν] {W : ℝ≥0 → Ω' → ℝ}
    (hW : IsMeasurablePathPreBrownian W ν) {κ : ℝ} (hκ : 0 < κ) (θ θ' σ r₀ : ℝ) (Δ : ℝ≥0)
    {τ : ι → ℝ} (hτ : ∀ i, 0 < τ i) {R : Matrix ι ι ℝ} (hR : R.PosDef)
    {v : ℕ → Ω → EuclideanSpace ℝ ι} (hvm : ∀ k, Measurable (v k))
    (hv : ∀ k, HasLaw (v k) (multivariateGaussian 0 R) μ) (hvi : iIndepFun v μ)
    (hBv : IndepFun (fun ω t ↦ B t ω) (fun ω k ↦ v k ω) μ) (t : ℕ) :
    HasCondDistrib
      (fun ω ↦ (toLp 2 fun _ ↦ gaussRatePath (fun _ ↦ κ * θ) κ σ r₀ B (t * Δ) ω :
        EuclideanSpace ℝ Unit))
      (fun ω (j : Fin t) ↦ toLp 2 (fun i ↦ -Real.log (vasicekBondPrice hW θ' σ hκ (τ i)
        (gaussRatePath (fun _ ↦ κ * θ) κ σ r₀ B (((j : ℕ) + 1 : ℕ) * Δ) ω)) / τ i) + v j ω)
      ((vasicekYieldModel κ θ θ' σ r₀ Δ τ R).filterKernel t) μ :=
  (isSolution_vasicekYieldModel hB hBc hW hκ θ θ' σ r₀ Δ hτ R hvm hv hvi hBv).hasCondDistrib_state
    (isAdmissible_vasicekYieldModel κ θ θ' σ r₀ Δ.coe_nonneg τ hR) t

/-- **The likelihood of Vasicek yield quotes.** In the setting of `isSolution_vasicekYieldModel`,
with `R` positive definite, the quotes `y 0, …, y (T-1)` have the density `exp (logLikelihood T)`
of `vasicekYieldModel` with respect to the Lebesgue measure. -/
theorem hasLaw_vasicekYields [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsMeasurablePathPreBrownian B μ)
    (hBc : ∀ ω, Continuous fun s ↦ B s ω) {Ω' : Type*} {mΩ' : MeasurableSpace Ω'}
    {ν : Measure Ω'} [IsProbabilityMeasure ν] {W : ℝ≥0 → Ω' → ℝ}
    (hW : IsMeasurablePathPreBrownian W ν) {κ : ℝ} (hκ : 0 < κ) (θ θ' σ r₀ : ℝ) (Δ : ℝ≥0)
    {τ : ι → ℝ} (hτ : ∀ i, 0 < τ i) {R : Matrix ι ι ℝ} (hR : R.PosDef)
    {v : ℕ → Ω → EuclideanSpace ℝ ι} (hvm : ∀ k, Measurable (v k))
    (hv : ∀ k, HasLaw (v k) (multivariateGaussian 0 R) μ) (hvi : iIndepFun v μ)
    (hBv : IndepFun (fun ω t ↦ B t ω) (fun ω k ↦ v k ω) μ) (T : ℕ) :
    HasLaw
      (fun ω (j : Fin T) ↦ toLp 2 (fun i ↦ -Real.log (vasicekBondPrice hW θ' σ hκ (τ i)
        (gaussRatePath (fun _ ↦ κ * θ) κ σ r₀ B (((j : ℕ) + 1 : ℕ) * Δ) ω)) / τ i) + v j ω)
      (volume.withDensity fun h ↦ ENNReal.ofReal
        (Real.exp ((vasicekYieldModel κ θ θ' σ r₀ Δ τ R).logLikelihood T h))) μ :=
  (isSolution_vasicekYieldModel hB hBc hW hκ θ θ' σ r₀ Δ hτ R hvm hv hvi hBv).hasLaw_obs
    (isAdmissible_vasicekYieldModel κ θ θ' σ r₀ Δ.coe_nonneg τ hR) T

end MathFinLib.Rates
