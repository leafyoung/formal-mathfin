/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Risk.ComponentVaR
public import MathFinLib.Choice.Portfolio.MarketSDF
public import MathFinLib.Pricing.ContinuousSelfFinancing

/-!
# Buy-and-hold risk parity in a market

The marked-to-market loss of a fixed share portfolio is its initial value less its terminal
value. With known nonzero initial prices, it is a portfolio of per-unit loss returns weighted
by the actual amounts invested. Under a joint Gaussian law for those returns and a confidence
level above one half, risk parity splits the portfolio VaR in excess of its mean equally
across the securities. Positive definite
return covariance and positive initial prices give a unique positive share portfolio of
unit initial capital implementing that split.

## Main definitions

* `Market.lossReturn`: one minus the gross return of a traded asset.
* `Market.lossReturnCovariance`: the covariance matrix of those loss returns.
* `Market.buyAndHoldLoss`: the change in portfolio value with the loss sign convention.

## Main results

* `Market.buyAndHoldLoss_eq_sum_mul_lossReturn`: share holdings give dollar-weighted losses.
* `Market.dotProduct_mulVec_lossReturnCovariance_eq_variance`: the covariance form is the
  variance of the actual buy-and-hold loss.
* `Market.sum_componentVaR_eq_buyAndHoldVaR_sub`: the components allocate the actual portfolio
  VaR in excess of its mean.
* `Market.isRiskParity_iff_equal_buyAndHold_componentVaR`: risk parity gives each security
  an equal share of that centered VaR, and conversely.
* `Market.existsUnique_buyAndHold_equal_componentVaR`: the unit-capital share vector exists
  and is unique under positive definite loss-return covariance.

## References

* [S. Maillard, T. Roncalli and J. Teïletche, *The properties of equally weighted risk
  contribution portfolios*][MaillardRoncalliTeiletche2010]
* [D. Tasche, *Capital allocation to business units and sub-portfolios: the Euler
  principle*][Tasche2008]

## Tags

risk parity, buy-and-hold, component VaR, Gaussian loss, Euler allocation, JEL G11, MSC 91G70
-/

@[expose] public section

namespace MathFinLib.Market

open MeasureTheory ProbabilityTheory Matrix Set MathFinLib.ContinuousMarket
open scoped NNReal

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]

/-- The loss over the horizon per unit initially invested in the asset. -/
noncomputable def lossReturn (M : Market ι Ω) (T : ℝ≥0) (i : ι) (ω : Ω) : ℝ :=
  1 - M.grossReturn i T ω

/-- The covariance matrix of traded-asset loss returns under the market reference law. -/
noncomputable def lossReturnCovariance (M : Market ι Ω) (T : ℝ≥0) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ cov[M.lossReturn T i, M.lossReturn T j; M.P]

/-- The initial mark minus the terminal mark of constant share holdings, with no numéraire
position. -/
noncomputable def buyAndHoldLoss (M : Market ι Ω) (T : ℝ≥0) (shares : ι → ℝ)
    (ω : Ω) : ℝ :=
  portfolioValue M (fun i _ _ ↦ shares i) (fun _ _ ↦ 0) 0 ω -
    portfolioValue M (fun i _ _ ↦ shares i) (fun _ _ ↦ 0) T ω

variable (M : Market ι Ω) (T : ℝ≥0) {c : ι → ℝ} {α : ℝ}

/-- With deterministic prices `c` at date zero, the dollar amounts `shares * c` are the
weights on the securities' per-unit loss returns. -/
theorem buyAndHoldLoss_eq_sum_mul_lossReturn
    (hprice : ∀ i ω, M.asset i 0 ω = c i) (hc : ∀ i, c i ≠ 0) (shares : ι → ℝ) :
    M.buyAndHoldLoss T shares = fun ω ↦ ∑ i, (shares * c) i * M.lossReturn T i ω := by
  funext ω
  simp only [buyAndHoldLoss, portfolioValue, zero_mul, zero_add, ← Finset.sum_sub_distrib,
    Pi.mul_apply, lossReturn, grossReturn, hprice]
  apply Finset.sum_congr rfl
  intro i _
  field_simp [hc i]

/-- The covariance quadratic form of the amounts invested is the variance of the actual
buy-and-hold loss. -/
theorem dotProduct_mulVec_lossReturnCovariance_eq_variance [IsFiniteMeasure M.P]
    (hprice : ∀ i ω, M.asset i 0 ω = c i) (hc : ∀ i, c i ≠ 0)
    (h2 : ∀ i, MemLp (M.lossReturn T i) 2 M.P) (shares : ι → ℝ) :
    (shares * c) ⬝ᵥ (M.lossReturnCovariance T *ᵥ (shares * c)) =
      Var[M.buyAndHoldLoss T shares; M.P] := by
  have heq : (∑ i, (shares * c) i • M.lossReturn T i) =
      fun ω ↦ ∑ i, (shares * c) i * M.lossReturn T i ω := by
    funext ω
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [M.buyAndHoldLoss_eq_sum_mul_lossReturn T hprice hc shares, ← heq]
  exact dotProduct_mulVec_covariance_eq_variance (shares * c) (M.lossReturn T) h2

/-- The centered component VaRs sum to the market portfolio's VaR less its expected loss. -/
theorem sum_componentVaR_eq_buyAndHoldVaR_sub
    (hprice : ∀ i ω, M.asset i 0 ω = c i) (hc : ∀ i, c i ≠ 0)
    (hX : HasGaussianLaw (fun ω i ↦ M.lossReturn T i ω) M.P) (hα : α ∈ Ioo 0 1)
    (shares : ι → ℝ) (hvar : 0 < Var[M.buyAndHoldLoss T shares; M.P]) :
    ∑ i, componentVaR (shares * c) (M.lossReturnCovariance T) (PhiInv α) i =
      valueAtRisk (M.buyAndHoldLoss T shares) M.P α - M.P[M.buyAndHoldLoss T shares] := by
  have := hX.isProbabilityMeasure
  have hv : 0 < (shares * c) ⬝ᵥ (M.lossReturnCovariance T *ᵥ (shares * c)) := by
    rwa [M.dotProduct_mulVec_lossReturnCovariance_eq_variance T hprice hc
      (fun i ↦ (hX.eval i).memLp_two) shares]
  rw [M.buyAndHoldLoss_eq_sum_mul_lossReturn T hprice hc shares,
    integral_finsetSum _ (fun i _ ↦ (hX.eval i).integrable.const_mul ((shares * c) i))]
  simp_rw [integral_const_mul]
  exact sum_componentVaR_eq_valueAtRisk_sub hX (shares * c) hα hv

/-- At a confidence above one half, variance risk parity of the invested amounts is equivalent
to each security contributing the same fraction of actual VaR above the portfolio mean. -/
theorem isRiskParity_iff_equal_buyAndHold_componentVaR [Nonempty ι]
    (hprice : ∀ i ω, M.asset i 0 ω = c i) (hc : ∀ i, c i ≠ 0)
    (hX : HasGaussianLaw (fun ω i ↦ M.lossReturn T i ω) M.P) (hα : α ∈ Ioo (1 / 2) 1)
    (shares : ι → ℝ) (hvar : 0 < Var[M.buyAndHoldLoss T shares; M.P]) :
    IsRiskParity (M.lossReturnCovariance T) (shares * c) ↔
      ∀ i, componentVaR (shares * c) (M.lossReturnCovariance T) (PhiInv α) i =
        (valueAtRisk (M.buyAndHoldLoss T shares) M.P α - M.P[M.buyAndHoldLoss T shares]) /
          Fintype.card ι := by
  have := hX.isProbabilityMeasure
  have hα' : α ∈ Ioo 0 1 := ⟨by linarith [hα.1], hα.2⟩
  have hquant : PhiInv α ≠ 0 := ((PhiInv_pos_iff hα').2 hα.1).ne'
  have hv : 0 < (shares * c) ⬝ᵥ (M.lossReturnCovariance T *ᵥ (shares * c)) := by
    rwa [M.dotProduct_mulVec_lossReturnCovariance_eq_variance T hprice hc
      (fun i ↦ (hX.eval i).memLp_two) shares]
  rw [← M.sum_componentVaR_eq_buyAndHoldVaR_sub T hprice hc hX hα' shares hvar,
    isRiskParity_iff_componentVaR_eq _ _ _ hquant hv]
  refine ⟨fun hall i ↦ ?_, fun h i j ↦ (h i).trans (h j).symm⟩
  rw [Finset.sum_congr rfl (fun j _ ↦ hall j i), Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  exact (mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)).symm

/-- Strictly positive initial prices identify the unique positive, unit-capital share
portfolio that splits its Gaussian centered VaR equally between the securities. -/
theorem existsUnique_buyAndHold_equal_componentVaR [Nonempty ι]
    (hprice : ∀ i ω, M.asset i 0 ω = c i) (hc : ∀ i, 0 < c i)
    (hX : HasGaussianLaw (fun ω i ↦ M.lossReturn T i ω) M.P) (hα : α ∈ Ioo (1 / 2) 1)
    (hcov : (M.lossReturnCovariance T).PosDef) :
    ∃! shares : ι → ℝ, (∀ i, 0 < shares i) ∧ (∑ i, shares i * c i) = 1 ∧
      ∀ i, componentVaR (shares * c) (M.lossReturnCovariance T) (PhiInv α) i =
        (valueAtRisk (M.buyAndHoldLoss T shares) M.P α - M.P[M.buyAndHoldLoss T shares]) /
          Fintype.card ι := by
  have := hX.isProbabilityMeasure
  have hc₀ (i : ι) : c i ≠ 0 := (hc i).ne'
  have hvar (a : ι → ℝ) (ha : ∀ i, 0 < a i) : 0 < Var[M.buyAndHoldLoss T a; M.P] := by
    rw [← M.dotProduct_mulVec_lossReturnCovariance_eq_variance T hprice hc₀
      (fun i ↦ (hX.eval i).memLp_two) a]
    obtain ⟨i⟩ := ‹Nonempty ι›
    have hne : a * c ≠ 0 := fun h ↦ (mul_pos (ha i) (hc i)).ne' (congrFun h i)
    simpa only [star_trivial] using hcov.dotProduct_mulVec_pos hne
  obtain ⟨w, hw, huniq⟩ := existsUnique_isRiskParity_budget hcov
  let shares : ι → ℝ := w / c
  have hwshares : shares * c = w := funext fun i ↦ div_mul_cancel₀ (w i) (hc₀ i)
  have hshares (i : ι) : 0 < shares i := div_pos (hw.1 i) (hc i)
  refine ⟨shares, ⟨hshares, ?_, ?_⟩, ?_⟩
  · change (∑ i, (shares * c) i) = 1
    simpa only [hwshares] using hw.2.1
  · refine (M.isRiskParity_iff_equal_buyAndHold_componentVaR T hprice hc₀ hX hα shares
      (hvar shares hshares)).1 ?_
    simpa only [hwshares] using hw.2.2
  · intro a ha
    have hra := (M.isRiskParity_iff_equal_buyAndHold_componentVaR T hprice hc₀ hX hα a
      (hvar a ha.1)).2 ha.2.2
    have hwa : a * c = w := huniq _ ⟨fun i ↦ mul_pos (ha.1 i) (hc i), ha.2.1, hra⟩
    exact funext fun i ↦ mul_right_cancel₀ (hc₀ i) (congrFun (hwa.trans hwshares.symm) i)

end MathFinLib.Market
