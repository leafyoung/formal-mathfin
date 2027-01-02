/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib
public import MathFinLibExamples.Applications.Provenance

/-!
# Using the library: what one noisy yield says about the short rate

The Vasicek short rate is not quoted. After one step `Δ` one yield of maturity `τ` is observed with
a normal error of variance `ρ`. This file answers what is then known about the rate.

Before the quote the rate is normal with the mean `m⁻ = θ(1 - e^{-κΔ}) + e^{-κΔ} r₀` and the
variance `q = σ²(1 - e^{-2κΔ})/(2κ)`. The yield is `a + b r` plus the error, with
`a = -log A(τ)/τ` and `b = nssSlope (κτ)`. With the gain `K = q b / (b² q + ρ)` the rate given the
quoted yield `y` is normal with

* mean `m⁻ + K (y - a - b m⁻)` (`posteriorMean`),
* variance `q ρ / (b² q + ρ)` (`posteriorVar`), which does not depend on `y`.

`law_of_rate` is the statement, for the quote of the model and every value of the inputs with
`κ > 0`, `τ > 0` and `ρ > 0`.

For a five-year yield quoted in one year with an error of ten basis points, and a speed `1/2` and
volatility `1%` of the rate, the quote takes the standard deviation of the rate from more than 77 to
less than 29 basis points (`sample_checked`).

## What the library supplies

* `MathFinLib.Rates.hasCondDistrib_shortRate_of_yields`: the Kalman filter is the conditional law of
  the short rate given the quotes.
* `MathFinLib.gaussianGain`, `MathFinLib.gaussianUpdateCov`: the gain and the update, here on
  `1 × 1` matrices.

## What it does not

The parameters `κ`, `θ`, `θ'`, `σ` and the error variance `ρ` are taken as known, with `θ'` the mean
level under the pricing measure; none is estimated. The starting rate `r₀` is a known constant. One
maturity is quoted once. The Vasicek rate can be negative.

## Source

The shape of the file follows the capped-call example
(`MathFinLibExamples/Applications/CappedCall.lean`). The numbers are illustrative.
-/

@[expose] public section

namespace MathFinLib.Examples.YieldFiltering

open MeasureTheory ProbabilityTheory Matrix WithLp MathFinLib.Rates
open scoped NNReal

/-! ### The inputs -/

/-- The inputs of one quote: the Vasicek parameters, the known starting rate, the step to the quote
date, the maturity quoted and the variance of the quote error. -/
structure Quote extends Provenance String where
  /-- Speed of mean reversion. -/
  κ : ℝ
  /-- Mean level of the rate under the measure of the quotes. -/
  θ : ℝ
  /-- Mean level of the rate under the pricing measure. -/
  θ' : ℝ
  /-- Volatility of the rate. -/
  σ : ℝ
  /-- The known rate at time `0`. -/
  r₀ : ℝ
  /-- The time to the quote date. -/
  Δ : ℝ≥0
  /-- The maturity of the quoted yield. -/
  τ : ℝ
  /-- The variance of the quote error. -/
  ρ : ℝ
  κ_pos : 0 < κ
  τ_pos : 0 < τ
  ρ_pos : 0 < ρ

/-- The worked inputs: the five-year yield quoted in one year, with an error whose standard
deviation is ten basis points. -/
noncomputable def sample : Quote where
  κ := 1 / 2
  θ := 0.04
  θ' := 0.045
  σ := 0.01
  r₀ := 0.03
  Δ := 1
  τ := 5
  ρ := 0.000001
  κ_pos := by norm_num
  τ_pos := by norm_num
  ρ_pos := by norm_num
  sources := ["illustrative Vasicek parameters and quote error"]
  unmodelled := ["estimation of the parameters", "a second maturity or date",
    "negative rates are not excluded"]

namespace Quote

variable (s : Quote)

/-- The mean of the rate before the quote. -/
noncomputable def priorMean : ℝ :=
  s.θ * (1 - Real.exp (-(s.κ * s.Δ))) + Real.exp (-(s.κ * s.Δ)) * s.r₀

/-- The variance of the rate before the quote. -/
noncomputable def priorVar : ℝ := vasicekSDEVariance s.σ s.κ s.Δ

/-- The intercept `-log A(τ)/τ` of the yield. -/
noncomputable def intercept : ℝ := -Real.log (vasicekBondA s.θ' s.σ s.κ s.τ) / s.τ

/-- The loading of the yield on the rate. -/
noncomputable def loading : ℝ := nssSlope (s.κ * s.τ)

/-- The gain `q b / (b² q + ρ)`. -/
noncomputable def gain : ℝ := s.priorVar * s.loading / (s.loading ^ 2 * s.priorVar + s.ρ)

/-- The mean of the rate given the quoted yield `y`. -/
noncomputable def posteriorMean (y : ℝ) : ℝ :=
  s.priorMean + s.gain * (y - (s.intercept + s.loading * s.priorMean))

/-- The variance of the rate given the quoted yield. -/
noncomputable def posteriorVar : ℝ :=
  s.priorVar * s.ρ / (s.loading ^ 2 * s.priorVar + s.ρ)

/-- The state-space model of the quote: one maturity with error variance `ρ`. -/
noncomputable def model : StateSpaceModel Unit Unit :=
  vasicekYieldModel s.κ s.θ s.θ' s.σ s.r₀ s.Δ (fun _ ↦ s.τ) (s.ρ • 1)

lemma posDef_error : (s.ρ • (1 : Matrix Unit Unit ℝ)).PosDef := PosDef.one.smul s.ρ_pos

lemma priorVar_nonneg : 0 ≤ s.priorVar := vasicekSDEVariance_nonneg s.σ s.κ s.Δ.coe_nonneg

private lemma predictCov_zero : s.model.predictCov 0 = s.priorVar • 1 := by
  simp [StateSpaceModel.predictCov, StateSpaceModel.filterCov, model, vasicekYieldModel, priorVar]

private lemma loadings : s.model.B = s.loading • 1 := by
  ext i j
  simp [model, vasicekYieldModel, loading]

private lemma quoteVar_ne_zero : s.loading ^ 2 * s.priorVar + s.ρ ≠ 0 := by
  have := s.priorVar_nonneg
  have := s.ρ_pos
  positivity

private lemma innovationCov_zero :
    s.model.innovationCov 0 = (s.loading ^ 2 * s.priorVar + s.ρ) • 1 := by
  rw [StateSpaceModel.innovationCov, predictCov_zero, loadings,
    show s.model.R = s.ρ • 1 from rfl]
  simp only [transpose_smul, transpose_one, mul_smul_comm, mul_one, smul_smul, ← add_smul]
  ring_nf

private lemma gain_zero : s.model.gain 0 = s.gain • 1 := by
  have h : ((s.loading ^ 2 * s.priorVar + s.ρ) • (1 : Matrix Unit Unit ℝ))⁻¹
      = (s.loading ^ 2 * s.priorVar + s.ρ)⁻¹ • 1 :=
    inv_eq_right_inv (by simp [smul_smul, s.quoteVar_ne_zero])
  rw [StateSpaceModel.gain, gaussianGain, ← StateSpaceModel.innovationCov, innovationCov_zero, h,
    predictCov_zero, loadings]
  simp [smul_smul, gain, div_eq_mul_inv, mul_comm]

/-- The Kalman mean after one quote is the posterior mean of the scalar update. -/
lemma filterMean_one (h : Fin 1 → EuclideanSpace ℝ Unit) :
    s.model.filterMean 1 h () = s.posteriorMean (h 0 ()) := by
  have hm : s.model.c () + (s.model.Φ *ᵥ (s.model.filterMean 0 (Fin.init h)).ofLp) ()
      = s.priorMean := by
    simp [StateSpaceModel.filterMean, model, vasicekYieldModel, priorMean, smul_mulVec]
  have ha : s.model.a () = s.intercept := rfl
  rw [StateSpaceModel.filterMean_succ, StateSpaceModel.observationMean,
    StateSpaceModel.predictMean, gain_zero, loadings]
  simp only [Nat.reduceAdd, map_smul, toLpLin_one, Fin.last_zero, Fin.isValue, LinearMap.smul_apply,
    LinearMap.id_coe, id_eq, smul_add, PiLp.add_apply, ofLp_toLpLin, toLin'_apply, PiLp.smul_apply,
    PiLp.sub_apply, smul_eq_mul]
  rw [← mul_add, hm, ha, posteriorMean]

/-- The Kalman covariance after one quote is the posterior variance of the scalar update. -/
lemma filterCov_one : s.model.filterCov 1 = s.posteriorVar • 1 := by
  have h := s.quoteVar_ne_zero
  rw [StateSpaceModel.filterCov_succ, predictCov_zero, gain_zero, innovationCov_zero]
  simp only [transpose_smul, transpose_one, mul_smul_comm, mul_one, smul_smul, ← sub_smul]
  congr 1
  have h' : s.priorVar * s.loading ^ 2 + s.ρ ≠ 0 := mul_comm s.priorVar _ ▸ h
  rw [posteriorVar, gain, mul_comm (s.loading ^ 2)]
  field_simp
  ring

/-- **The short rate after one noisy quote.** In the setting of the Vasicek state-space model with
one maturity, the conditional law of `r_Δ` given the quoted yield `y` is normal with the mean
`posteriorMean y` and the variance `posteriorVar`. -/
theorem law_of_rate {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsMeasurablePathPreBrownian B μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) {Ω' : Type*} {mΩ' : MeasurableSpace Ω'}
    {ν : Measure Ω'} [IsProbabilityMeasure ν] {W : ℝ≥0 → Ω' → ℝ}
    (hW : IsMeasurablePathPreBrownian W ν) {v : ℕ → Ω → EuclideanSpace ℝ Unit}
    (hvm : ∀ k, Measurable (v k))
    (hv : ∀ k, HasLaw (v k) (multivariateGaussian 0 (s.ρ • 1)) μ) (hvi : iIndepFun v μ)
    (hBv : IndepFun (fun ω t ↦ B t ω) (fun ω k ↦ v k ω) μ) :
    ∃ κ : Kernel (Fin 1 → EuclideanSpace ℝ Unit) ℝ,
      (∀ h, κ h = gaussianReal (s.posteriorMean (h 0 ())) s.posteriorVar.toNNReal) ∧
      HasCondDistrib
        (fun ω ↦ gaussRatePath (fun _ ↦ s.κ * s.θ) s.κ s.σ s.r₀ B s.Δ ω)
        (fun ω (j : Fin 1) ↦ toLp 2 (fun _ : Unit ↦
          -Real.log (vasicekBondPrice hW s.θ' s.σ s.κ_pos s.τ
            (gaussRatePath (fun _ ↦ s.κ * s.θ) s.κ s.σ s.r₀ B (((j : ℕ) + 1 : ℕ) * s.Δ) ω))
              / s.τ) + v j ω) κ μ := by
  have hev : Measurable fun x : EuclideanSpace ℝ Unit ↦ x () := by fun_prop
  refine ⟨(s.model.filterKernel 1).map fun x ↦ x (), fun h ↦ ?_, ?_⟩
  · have hq : 0 ≤ s.posteriorVar := by
      have := s.priorVar_nonneg
      have := s.ρ_pos
      unfold posteriorVar
      positivity
    have hl := (HasLaw.id (μ := gaussianReal (s.posteriorMean (h 0 ()))
      s.posteriorVar.toNNReal)).toLp_unique (ι := Unit)
    rw [Real.coe_toNNReal _ hq] at hl
    have hm : s.model.filterMean 1 h = toLp 2 fun _ ↦ s.posteriorMean (h 0 ()) := by
      ext i
      exact s.filterMean_one h
    rw [Kernel.map_apply _ hev, StateSpaceModel.filterKernel, gaussianKernel_apply, hm,
      s.filterCov_one, ← hl.map_eq, Measure.map_map hev (by fun_prop)]
    exact Measure.map_id
  · have h := (hasCondDistrib_shortRate_of_yields (ι := Unit) hB hBc hW s.κ_pos s.θ s.θ' s.σ s.r₀
      s.Δ (fun _ ↦ s.τ_pos) s.posDef_error hvm hv hvi hBv 1).comp_left hev
    simp only [Nat.cast_one, one_mul] at h
    exact h

/-- However uncertain the rate was, after the quote its variance is at most `ρ / b²`, the variance
of the error divided by the squared loading. -/
theorem posteriorVar_le (hb : s.loading ≠ 0) : s.posteriorVar ≤ s.ρ / s.loading ^ 2 := by
  have := s.priorVar_nonneg
  have := s.ρ_pos
  rw [posteriorVar, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg s.ρ]

end Quote

/-! ### The worked quote -/

/-- **The worked answer.** Before the quote the variance of the rate is more than `6·10⁻⁵`, a
standard deviation of more than 77 basis points. After it the variance is less than `8·10⁻⁶`, a
standard deviation of less than 29 basis points, whatever yield is quoted. -/
theorem sample_checked : 6e-5 < sample.priorVar ∧ sample.posteriorVar < 8e-6 := by
  have h1 : Real.exp (-1) < 0.4 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
    linarith [Real.exp_one_gt_d9]
  have h2 : Real.exp (-(5 / 2)) < 0.11 := by
    have h : Real.exp (-(5 / 2)) = Real.exp (-1) * Real.exp (-1) * Real.exp (-(1 / 2)) := by
      rw [← Real.exp_add, ← Real.exp_add]; norm_num
    have h3 : Real.exp (-1) < 0.368 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
      linarith [Real.exp_one_gt_d9]
    have h4 : Real.exp (-(1 / 2)) ≤ 2 / 3 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
    rw [h]
    nlinarith [Real.exp_pos (-1), Real.exp_pos (-(1 / 2))]
  have hb : 0.356 < sample.loading := by
    have : sample.loading = (1 - Real.exp (-(5 / 2))) / (5 / 2) := by
      norm_num [Quote.loading, nssSlope, sample]
    rw [this, lt_div_iff₀ (by norm_num)]
    linarith
  refine ⟨?_, (sample.posteriorVar_le (by linarith)).trans_lt ?_⟩
  · have : sample.priorVar = 0.01 ^ 2 * (1 - Real.exp (-1)) := by
      norm_num [Quote.priorVar, vasicekSDEVariance, sample]
    rw [this]
    linarith
  · rw [div_lt_iff₀ (by positivity), show sample.ρ = 0.000001 from rfl]
    nlinarith

end MathFinLib.Examples.YieldFiltering
