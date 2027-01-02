/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, Yang Ye
-/
module

public import MathFinLib
public import MathFinLibExamples.Applications.Provenance

/-!
# Using the library: a risk report for a Gaussian portfolio

A worked use of the library from outside it, the way a risk desk reports on a book of finitely many
positions. The losses over the horizon are jointly Gaussian, with a given mean vector and a given
positive semidefinite covariance matrix, which may be singular. This file

1. records the book as data (a mean vector and a covariance matrix over a finite index), with where
   the numbers come from and what the report leaves out, and exhibits a realization of every book:
   the coordinates under Mathlib's `multivariateGaussian`
   (`Book.isRealization_multivariateGaussian`);
2. reports the value-at-risk and expected shortfall of each position and of the total loss in closed
   form at `z = Φ⁻¹(α)`, and, when the total loss is not constant, its expected shortfall as its
   average over its `α`-tail, a tail of mass exactly `1 − α` (`Book.IsRealization.riskReport`). The
   law of the total loss is that of the portfolio with unit weights
   (`Book.IsRealization.hasLaw_sum`);
3. proves the diversification benefit for every such book: the total VaR at every level
   `α ∈ [1/2, 1)` is at most the sum of the standalone ones, because VaR is subadditive on jointly
   Gaussian losses (`Book.IsRealization.valueAtRisk_add_le`); the total ES is, at
   every level, because ES is subadditive for any integrable losses
   (`Book.IsRealization.expectedShortfall_add_le`);
4. builds the book of two positions from their volatilities and a correlation in `[−1, 1]`, as the
   case `ι = Fin 2` (`Book.pair`), which the Cholesky pair also realizes
   (`Book.isRealization_gaussianPair`);
5. computes the report for an illustrative pair, whose combined volatility is `8` against
   standalone volatilities of `5` and `5`.

`sample_checked` is the single statement the build certifies. It holds for every jointly Gaussian
pair of losses with the sample's means and covariance matrix, on any probability space, and it
exhibits one such pair, so it is not a statement about an empty class.

## What the library supplies

* `MathFinLib.valueAtRisk_of_hasGaussianLaw`, `expectedShortfall_of_hasGaussianLaw`: the VaR and ES
  of a Gaussian loss, constant or not, are the closed forms `gaussianVaR` and `gaussianCVaR` at
  `Φ⁻¹(α)`.
* `MathFinLib.riskReport_of_hasLaw_gaussianReal`: when the variance is positive the tail
  `{L > VaR_α(L)}` has mass `1 − α`, and ES is the mean of `L` over it.
* `MathFinLib.hasLaw_portfolio_gaussianReal`: a linear combination of a Gaussian vector is Gaussian,
  with the Markowitz variance.
* `MathFinLib.valueAtRisk_sum_le_of_hasGaussianLaw`: VaR is subadditive on a finite sum of jointly
  Gaussian losses, at levels `α ∈ [1/2, 1)`.
* `MathFinLib.expectedShortfall_sum_le`: ES is subadditive on a finite sum, for any integrable
  losses.
* `MathFinLib.hasLaw_multivariateGaussian_of_hasGaussianLaw`: a Gaussian vector with given means and
  covariance matrix has the multivariate Gaussian law with those moments.
* `MathFinLib.gaussianPair`, with `hasGaussianLaw_gaussianPair` and its moments:
  `(μ₀ + σ₀ X, μ₁ + σ₁ Y)` on the Cholesky pair is a Gaussian pair with any given means,
  volatilities and correlation.

## What it does not

The report is for one horizon, and the losses are exactly Gaussian with known parameters:
estimating the means and the covariance matrix, fat tails, and the nonlinearity of option
positions are outside the model. The level `α` stays symbolic: the report is in terms of
`z = Φ⁻¹(α)` and `ϕ(z)`, and no numerical value of `Φ⁻¹` is proved here.

## Source

The shape of the file follows the capped-call example
(`MathFinLibExamples/Applications/CappedCall.lean`). The numbers below are illustrative.
-/

@[expose] public section

namespace MathFinLib.Examples.GaussianRiskReport

open MeasureTheory ProbabilityTheory Set Matrix

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-! ### The book, as data -/

/-- A book of positions indexed by `ι`, by the mean of each position's loss over the horizon and
the covariance matrix of the losses, with where the numbers come from and what the report leaves
out. The covariance matrix may be singular. -/
structure Book (ι : Type*) extends Provenance String where
  /-- The mean loss of each position. -/
  mean : ι → ℝ
  /-- The covariance matrix of the losses. -/
  cov : Matrix ι ι ℝ
  posSemidef : cov.PosSemidef

namespace Book

/-- The volatility of position `i`'s loss, `√Σᵢᵢ`. -/
noncomputable def vol (b : Book ι) (i : ι) : ℝ := √(b.cov i i)

lemma sq_vol (b : Book ι) (i : ι) : b.vol i ^ 2 = b.cov i i :=
  Real.sq_sqrt b.posSemidef.diag_nonneg

variable [Fintype ι]

/-- The volatility of the total loss, `√(∑ᵢ ∑ⱼ Σᵢⱼ)`. -/
noncomputable def jointVol (b : Book ι) : ℝ := √(∑ i, ∑ j, b.cov i j)

variable [DecidableEq ι]

/-- **A realization of the book**: losses `X i` whose vector has the multivariate Gaussian law with
the book's mean vector and covariance matrix. -/
def IsRealization (b : Book ι) (P : Measure Ω) (X : ι → Ω → ℝ) : Prop :=
  HasLaw (fun ω ↦ WithLp.toLp 2 (X · ω))
    (multivariateGaussian (WithLp.toLp 2 b.mean) b.cov) P

/-- **Every book has a realization**: the coordinates under Mathlib's Gaussian measure with the
book's mean vector and covariance matrix. So the report is not about an empty class of models. -/
theorem isRealization_multivariateGaussian (b : Book ι) :
    b.IsRealization (multivariateGaussian (WithLp.toLp 2 b.mean) b.cov) fun i x ↦ x i :=
  HasLaw.id

namespace IsRealization

variable {b : Book ι} {X : ι → Ω → ℝ} {α : ℝ}

/-- The losses are jointly Gaussian. -/
lemma gaussian (h : b.IsRealization P X) : HasGaussianLaw (fun ω ↦ (X · ω)) P :=
  h.hasGaussianLaw.map_fun (EuclideanSpace.equiv ι ℝ).toContinuousLinearMap

/-- Each position's loss is `N(mean, vol²)`. -/
lemma hasLaw (h : b.IsRealization P X) (i : ι) :
    HasLaw (X i) (gaussianReal (b.mean i) (b.vol i ^ 2).toNNReal) P := by
  rw [sq_vol]
  exact (measurePreserving_eval_multivariateGaussian b.posSemidef).fun_comp_hasLaw h

/-- The mean loss of each position is the book's. -/
lemma mean (h : b.IsRealization P X) (i : ι) : P[X i] = b.mean i := by
  rw [(h.hasLaw i).integral_eq, integral_id_gaussianReal]

/-- The covariances of the losses are the book's. -/
lemma cov (h : b.IsRealization P X) (i j : ι) : cov[X i, X j; P] = b.cov i j := by
  rw [← covariance_eval_multivariateGaussian (μ := WithLp.toLp 2 b.mean) b.posSemidef i j]
  exact HasLaw.covariance_fun_comp h (f := fun x ↦ x i) (g := fun x ↦ x j) (by fun_prop)
    (by fun_prop)

/-- **The total loss is `N(∑ᵢ μᵢ, ∑ᵢ ∑ⱼ Σᵢⱼ)`**, the portfolio of the Gaussian vector with unit
weights (`hasLaw_portfolio_gaussianReal`). -/
lemma hasLaw_sum (h : b.IsRealization P X) :
    HasLaw (fun ω ↦ ∑ i, X i ω) (gaussianReal (∑ i, b.mean i) (b.jointVol ^ 2).toNNReal) P := by
  have hw := hasLaw_portfolio_gaussianReal h.gaussian fun _ ↦ 1
  have hv := dotProduct_mulVec_gaussian_nonneg h.gaussian fun _ ↦ 1
  simp only [dotProduct, mulVec, of_apply, one_mul, mul_one, h.mean, h.cov] at hw hv
  rwa [jointVol, Real.sq_sqrt hv]

omit [Fintype ι] [DecidableEq ι] in
/-- The closed forms of VaR and ES for `L ~ N(m, s²)`, with `s = 0` allowed. -/
private lemma closedForms_of_hasLaw {L : Ω → ℝ} {m s : ℝ}
    (hL : HasLaw L (gaussianReal m (s ^ 2).toNNReal) P) (hs : 0 ≤ s) (hα : α ∈ Ioo 0 1) :
    valueAtRisk L P α = gaussianVaR m s (PhiInv α) ∧
      expectedShortfall L P α = gaussianCVaR m s (PhiInv α) α := by
  have hm : P[L] = m := by rw [hL.integral_eq, integral_id_gaussianReal]
  have hv : √Var[L; P] = s := by
    rw [hL.variance_eq, variance_id_gaussianReal, Real.coe_toNNReal _ (sq_nonneg s),
      Real.sqrt_sq hs]
  rw [valueAtRisk_of_hasGaussianLaw hL.hasGaussianLaw hα,
    expectedShortfall_of_hasGaussianLaw hL.hasGaussianLaw hα, hm, hv]
  exact ⟨rfl, rfl⟩

/-- **The risk report of a book of any size**, in every realization, at every level `α ∈ (0, 1)`,
with `z = Φ⁻¹(α)`:
- position `i` has `VaR_α = μᵢ + σᵢ z` and `ES_α = μᵢ + σᵢ ϕ(z)/(1 − α)`;
- the total loss has `VaR_α = ∑ᵢ μᵢ + σ z` and `ES_α = ∑ᵢ μᵢ + σ ϕ(z)/(1 − α)`, with `σ` the joint
  volatility;
- if `σ > 0`, the total loss exceeds its VaR with probability exactly `1 − α`, and its ES is its
  average over that event. -/
theorem riskReport (h : b.IsRealization P X) (hα : α ∈ Ioo 0 1) :
    (∀ i, valueAtRisk (X i) P α = gaussianVaR (b.mean i) (b.vol i) (PhiInv α) ∧
      expectedShortfall (X i) P α = gaussianCVaR (b.mean i) (b.vol i) (PhiInv α) α) ∧
    valueAtRisk (fun ω ↦ ∑ i, X i ω) P α =
      gaussianVaR (∑ i, b.mean i) b.jointVol (PhiInv α) ∧
    expectedShortfall (fun ω ↦ ∑ i, X i ω) P α =
      gaussianCVaR (∑ i, b.mean i) b.jointVol (PhiInv α) α ∧
    (0 < b.jointVol →
      P.real {ω | valueAtRisk (fun ω ↦ ∑ i, X i ω) P α < ∑ i, X i ω} = 1 - α ∧
      expectedShortfall (fun ω ↦ ∑ i, X i ω) P α =
        ⨍ ω in {ω | valueAtRisk (fun ω ↦ ∑ i, X i ω) P α < ∑ i, X i ω}, ∑ i, X i ω ∂P) := by
  have := h.gaussian.isProbabilityMeasure
  have hsum := closedForms_of_hasLaw h.hasLaw_sum (Real.sqrt_nonneg _) hα
  exact ⟨fun i ↦ closedForms_of_hasLaw (h.hasLaw i) (Real.sqrt_nonneg _) hα, hsum.1, hsum.2,
    fun hσ ↦ (riskReport_of_hasLaw_gaussianReal h.hasLaw_sum hσ hα).2.2⟩

/-- **VaR diversifies on the book**: in every realization, at every level `α ∈ [1/2, 1)`, the VaR
of the total loss is at most the sum of the standalone ones, because VaR is subadditive on jointly
Gaussian losses (`valueAtRisk_sum_le_of_hasGaussianLaw`). VaR is not subadditive for every law
(`Risk/VaRSuperadditivity.lean`): the Gaussian law and the level `α ≥ 1/2` are what make it so
here. -/
theorem valueAtRisk_add_le (h : b.IsRealization P X) (hα : α ∈ Ico (1 / 2) 1) :
    valueAtRisk (fun ω ↦ ∑ i, X i ω) P α ≤ ∑ i, valueAtRisk (X i) P α := by
  have := h.gaussian.isProbabilityMeasure
  exact valueAtRisk_sum_le_of_hasGaussianLaw h.gaussian hα

/-- **ES diversifies on the book, at every level**: ES is subadditive for any integrable losses
(`expectedShortfall_sum_le`), Gaussian or not. -/
theorem expectedShortfall_add_le (h : b.IsRealization P X) (hα : α ∈ Ioo 0 1) :
    expectedShortfall (fun ω ↦ ∑ i, X i ω) P α ≤ ∑ i, expectedShortfall (X i) P α := by
  have := h.gaussian.isProbabilityMeasure
  exact expectedShortfall_sum_le _ (fun i _ ↦ (h.gaussian.eval i).integrable) hα

end IsRealization

/-! ### Two positions -/

/-- The covariance matrix of the Cholesky pair, `σᵢ²` on the diagonal and `ρσ₀σ₁` off it. -/
lemma covariance_gaussianPair_eq {ρ : ℝ} (hρ : ρ ∈ Icc (-1) 1) (μ σ : Fin 2 → ℝ) (i j : Fin 2) :
    cov[gaussianPair μ σ i, gaussianPair μ σ j; bivariateNormalLaw ρ] =
      !![σ 0 ^ 2, ρ * σ 0 * σ 1; ρ * σ 0 * σ 1, σ 1 ^ 2] i j := by
  have hv := variance_gaussianPair (r := ρ) (by nlinarith [hρ.1, hρ.2]) μ σ
  have hm i := (memLp_gaussianPair ρ μ σ i).aemeasurable
  fin_cases i <;> fin_cases j <;>
    simp [covariance_self (hm _), hv, covariance_gaussianPair,
      covariance_comm (gaussianPair μ σ 1) (gaussianPair μ σ 0)]

/-- **The book of two positions** with means `μ`, volatilities `σ` and correlation `ρ ∈ [−1, 1]`:
the case `ι = Fin 2`, with covariance matrix `σᵢ²` on the diagonal and `ρσ₀σ₁` off it. The
names are right for `σ ≥ 0` (`vol_pair`); a negative `σᵢ` has volatility `|σᵢ|`, and one negative
sign flips the correlation. -/
def pair (p : Provenance String) (μ σ : Fin 2 → ℝ) (ρ : ℝ) (hρ : ρ ∈ Icc (-1) 1) :
    Book (Fin 2) where
  toProvenance := p
  mean := μ
  cov := !![σ 0 ^ 2, ρ * σ 0 * σ 1; ρ * σ 0 * σ 1, σ 1 ^ 2]
  posSemidef := by
    rw [← Matrix.ext (covariance_gaussianPair_eq hρ μ σ)]
    exact posSemidef_covariance _ (memLp_gaussianPair ρ μ σ)

variable {p : Provenance String} {μ σ : Fin 2 → ℝ} {ρ : ℝ} {hρ : ρ ∈ Icc (-1) 1}

lemma vol_pair (hσ : ∀ i, 0 ≤ σ i) (i : Fin 2) : (pair p μ σ ρ hρ).vol i = σ i := by
  fin_cases i <;> simp [vol, pair, Real.sqrt_sq (hσ _)]

/-- The volatility of the combined loss of two positions is `√(σ₀² + 2ρσ₀σ₁ + σ₁²)`. -/
lemma jointVol_pair :
    (pair p μ σ ρ hρ).jointVol = √(σ 0 ^ 2 + 2 * ρ * σ 0 * σ 1 + σ 1 ^ 2) := by
  simp only [jointVol, pair, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero, cons_val_one,
    cons_val_fin_one]
  ring_nf

/-- The Cholesky pair `bivariateNormalLaw ρ`, position `i` losing `μᵢ + σᵢ Zᵢ` (`gaussianPair`),
also realizes the book of two positions. -/
theorem isRealization_gaussianPair :
    (pair p μ σ ρ hρ).IsRealization (bivariateNormalLaw ρ) (gaussianPair μ σ) :=
  hasLaw_multivariateGaussian_of_hasGaussianLaw (hasGaussianLaw_gaussianPair _ _ _)
    (integral_gaussianPair _ _ _) (covariance_gaussianPair_eq hρ μ σ) (pair p μ σ ρ hρ).posSemidef

end Book

/-- An illustrative book: two positions whose losses have means `−1` and `−1/2` (both expected to
make money) and volatilities `5` and `5`, with correlation `0.28`. -/
noncomputable def sample : Book (Fin 2) :=
  .pair
    { sources :=
        ["illustrative means, volatilities and correlation, in millions over one horizon"]
      unmodelled :=
        ["estimation error in the means, the volatilities and the correlation",
          "fat tails and tail dependence", "the nonlinearity of option positions",
          "trading within the horizon"] }
    ![-1, -1 / 2] ![5, 5] 0.28 (by norm_num)

/-- Both volatilities of the sample are `5`. -/
theorem sample_vol (i : Fin 2) : sample.vol i = 5 := by
  rw [sample, Book.vol_pair fun i ↦ by fin_cases i <;> norm_num]
  fin_cases i <;> rfl

/-- The sample's combined volatility is `√(25 + 14 + 25) = 8`. -/
theorem sample_jointVol : sample.jointVol = 8 := by
  rw [sample, Book.jointVol_pair, Real.sqrt_eq_iff_mul_self_eq] <;> norm_num

/-! ### The check -/

/-- **The risk report for `sample`**, the statement this file's build certifies. The book has a
realization, under `multivariateGaussian` (`Book.isRealization_multivariateGaussian`). In every
jointly Gaussian realization of the book, at every level `α ∈ [1/2, 1)`, with `z = Φ⁻¹(α)` and `ϕ`
the standard normal density:
- the standalone VaRs are `−1 + 5z` and `−1/2 + 5z`, and the combined VaR is `−3/2 + 8z`, so
  diversification saves `2z ≥ 0`;
- the standalone ESs are `−1 + 5ϕ(z)/(1 − α)` and `−1/2 + 5ϕ(z)/(1 − α)`, and the combined ES is
  `−3/2 + 8ϕ(z)/(1 − α)`, so diversification saves `2ϕ(z)/(1 − α) > 0`;
- the combined loss exceeds its VaR with probability exactly `1 − α`, and its ES is the average
  of the combined loss over that event. -/
theorem sample_checked :
    sample.IsRealization (multivariateGaussian (WithLp.toLp 2 sample.mean) sample.cov)
      (fun i x ↦ x i) ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : Fin 2 → Ω → ℝ), sample.IsRealization P X → ∀ α ∈ Ico (1 / 2 : ℝ) 1,
      (valueAtRisk (X 0) P α = -1 + 5 * PhiInv α ∧
        valueAtRisk (X 1) P α = -1 / 2 + 5 * PhiInv α ∧
        valueAtRisk (fun ω ↦ X 0 ω + X 1 ω) P α = -3 / 2 + 8 * PhiInv α ∧
        0 ≤ valueAtRisk (X 0) P α + valueAtRisk (X 1) P α
          - valueAtRisk (fun ω ↦ X 0 ω + X 1 ω) P α) ∧
      (expectedShortfall (X 0) P α = -1 + 5 * (gaussianPDFReal 0 1 (PhiInv α) / (1 - α)) ∧
        expectedShortfall (X 1) P α = -1 / 2 + 5 * (gaussianPDFReal 0 1 (PhiInv α) / (1 - α)) ∧
        expectedShortfall (fun ω ↦ X 0 ω + X 1 ω) P α =
          -3 / 2 + 8 * (gaussianPDFReal 0 1 (PhiInv α) / (1 - α)) ∧
        0 < expectedShortfall (X 0) P α + expectedShortfall (X 1) P α
          - expectedShortfall (fun ω ↦ X 0 ω + X 1 ω) P α) ∧
      P.real {ω | valueAtRisk (fun ω ↦ X 0 ω + X 1 ω) P α < X 0 ω + X 1 ω} = 1 - α ∧
      expectedShortfall (fun ω ↦ X 0 ω + X 1 ω) P α =
        ⨍ ω in {ω | valueAtRisk (fun ω ↦ X 0 ω + X 1 ω) P α < X 0 ω + X 1 ω}, X 0 ω + X 1 ω ∂P := by
  refine ⟨sample.isRealization_multivariateGaussian, fun {Ω} _ P _ X h α hα ↦ ?_⟩
  have hα' : α ∈ Ioo 0 1 := ⟨by linarith [hα.1], hα.2⟩
  obtain ⟨hi, hV, hE, htail⟩ := h.riskReport hα'
  obtain ⟨htail, hmean⟩ := htail (by rw [sample_jointVol]; norm_num)
  have hadd := h.valueAtRisk_add_le hα
  have hϕ : 0 < gaussianPDFReal 0 1 (PhiInv α) / (1 - α) :=
    div_pos (gaussianPDFReal_pos _ _ _ one_ne_zero) (sub_pos.2 hα.2)
  obtain ⟨hV₀, hE₀⟩ := hi 0
  obtain ⟨hV₁, hE₁⟩ := hi 1
  simp only [Fin.sum_univ_two] at hV hE htail hmean hadd
  rw [sample_jointVol] at hV hE
  rw [sample_vol] at hV₀ hE₀ hV₁ hE₁
  simp only [gaussianVaR, gaussianCVaR, sample, Book.pair, cons_val_zero, cons_val_one]
    at hV hE hV₀ hE₀ hV₁ hE₁
  exact ⟨⟨hV₀, hV₁, by linarith, sub_nonneg.2 hadd⟩, ⟨hE₀, hE₁, by linarith, by linarith⟩,
    htail, hmean⟩

end MathFinLib.Examples.GaussianRiskReport
