/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Choice.Portfolio.MarketSDF
public import MathFinLib.Choice.Portfolio.MarkowitzLagrangian
public import MathFinLib.Pricing.VarianceOptimalHedge
public import MathFinLib.Pricing.FTAP.OnePeriodUtility

/-!
# The market-wide Hansen–Jagannathan frontier

For a market on a finite state space with deterministic nonzero
initial quotes, recorded gross returns determine the
space of excess-return portfolios. At a fixed riskless gross return, project a signed pricing
kernel onto the span of cash and those excess returns. The projection keeps the same prices
and minimizes variance. When some asset has a nonzero risk premium, the negative of the
centered part of the projection is a tangent portfolio.

## Main definitions

* `Market.portfolioExcessReturn` evaluates the market's excess-return portfolios. Its linear
  map version gives the traded gain subspace.
* `Market.IsSignedSDF` gives the cash normalization and excess-return pricing equations.

## Main results

* `Market.IsPricingMeasure.isSignedSDF` supplies a feasible kernel from a pricing measure.
* `Market.IsSignedSDF.isCentringMeasure_withDensity` turns a strictly positive kernel into an
  equivalent one-period pricing measure.
* `Market.exists_hansenJagannathanFrontier` attains both the least signed-kernel variance and the
  largest portfolio Sharpe ratio. Their values agree after the kernel volatility is normalized
  by its mean.

## References

* [L. P. Hansen and R. Jagannathan, *Implications of security market data for models of dynamic
  economies*][HansenJagannathan1991], section II.

## Tags

stochastic discount factor, Hansen–Jagannathan frontier, Markowitz, Sharpe ratio, MSC 91G10, JEL G12
-/

@[expose] public section

namespace MathFinLib.Market

open MeasureTheory ProbabilityTheory
open scoped Matrix NNReal ENNReal

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
  {M : Market ι Ω} {T : ℝ≥0} {rf : ℝ}

/-- The excess gain of a portfolio formed from the market's gross returns. -/
noncomputable def portfolioExcessReturn (M : Market ι Ω) (T : ℝ≥0) (rf : ℝ) (w : ι → ℝ) :
    Ω → ℝ :=
  ∑ i, w i • (fun ω ↦ M.grossReturn i T ω - rf)

/-- The linear payoff map for excess-return portfolios. Its range is the traded gain subspace. -/
noncomputable def portfolioExcessReturnLinear (M : Market ι Ω) (T : ℝ≥0) (rf : ℝ) :
    (ι → ℝ) →ₗ[ℝ] (Ω → ℝ) where
  toFun := M.portfolioExcessReturn T rf
  map_add' w v := by
    simp only [portfolioExcessReturn, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a w := by
    simp only [portfolioExcessReturn, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum,
      RingHom.id_apply]

/-- A signed kernel prices cash at `1 / rf` and each traded excess return at zero. -/
structure IsSignedSDF (M : Market ι Ω) (T : ℝ≥0) (rf : ℝ) (m : Ω → ℝ) : Prop where
  initial_quote : ∀ i, ∃ c : ℝ, c ≠ 0 ∧ ∀ ω, M.asset i 0 ω = c
  mean : (∫ ω, m ω ∂M.P) = 1 / rf
  prices : ∀ i, (∫ ω, m ω * (M.grossReturn i T ω - rf) ∂M.P) = 0

variable [Finite Ω] [MeasurableSingletonClass Ω] [IsProbabilityMeasure M.P]

omit [Fintype ι] in
/-- A pricing measure's discount factor satisfies the signed pricing equations. -/
theorem IsPricingMeasure.isSignedSDF {Q : Measure Ω} (hQ : M.IsPricingMeasure T Q)
    (hrf : 0 < rf) {n₀ : ℝ} (hN₀ : ∀ ω, M.numeraire 0 ω = n₀)
    {c : ι → ℝ} (hc : ∀ i, c i ≠ 0) (hc₀ : ∀ i ω, M.asset i 0 ω = c i)
    (hbank : rf * (∫ ω, M.sdf Q T ω ∂M.P) = 1) :
    M.IsSignedSDF T rf (M.sdf Q T) := by
  refine ⟨fun i ↦ ⟨c i, hc i, hc₀ i⟩, (eq_div_iff hrf.ne').2 (by rw [mul_comm, hbank]),
    fun i ↦ ?_⟩
  simp_rw [mul_sub]
  rw [integral_sub Integrable.of_finite Integrable.of_finite,
    hQ.integral_sdf_mul_grossReturn hN₀ i (hc i) (hc₀ i), integral_mul_const,
    mul_comm _ rf, hbank, sub_self]

/-- The signed pricing kernel annihilates any portfolio of the market's excess returns. -/
theorem IsSignedSDF.pricePortfolio {m : Ω → ℝ} (hm : M.IsSignedSDF T rf m) (w : ι → ℝ) :
    ∫ ω, m ω * M.portfolioExcessReturn T rf w ω ∂M.P = 0 := by
  simp only [portfolioExcessReturn, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  simp_rw [mul_left_comm (m _) (w i)]
  rw [integral_const_mul, hm.prices, mul_zero]

/-- A strictly positive signed kernel, normalized by the riskless return, gives an equivalent
martingale measure for the one-period vector of traded excess returns. -/
theorem IsSignedSDF.isCentringMeasure_withDensity {m : Ω → ℝ} (hm : M.IsSignedSDF T rf m)
    (hrf : 0 < rf) (hmpos : ∀ ω, 0 < m ω) :
    OnePeriodVector.IsCentringMeasure M.P
      (fun ω ↦ WithLp.toLp 2 (fun i ↦ M.grossReturn i T ω - rf))
      (M.P.withDensity fun ω ↦ ENNReal.ofReal (rf * m ω)) := by
  let Z (ω : Ω) := rf * m ω
  have hZ (ω : Ω) : 0 < Z ω := mul_pos hrf (hmpos ω)
  have hmean : (∫ ω, Z ω ∂M.P) = 1 := by
    rw [show Z = (fun ω ↦ rf * m ω) from rfl, integral_const_mul, hm.mean, mul_comm,
      div_mul_cancel₀ _ hrf.ne']
  have hequiv := isEquivProbMeasure_withDensity M.P hZ Integrable.of_finite hmean
  let Q := M.P.withDensity (fun ω ↦ ENNReal.ofReal (Z ω))
  let Y (ω : Ω) : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i ↦ M.grossReturn i T ω - rf)
  have := hequiv.isProb
  have hY : Integrable Y Q := Integrable.of_finite
  refine ⟨hequiv, hY, ?_⟩
  ext i
  have hproj := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hY
  change (∫ ω, M.grossReturn i T ω - rf ∂Q) = (∫ ω, Y ω ∂Q) i at hproj
  change (∫ ω, Y ω ∂Q) i = 0
  rw [← hproj]
  have h := setIntegral_withDensity_ofReal (μ := M.P)
    (measurable_of_finite Z).aestronglyMeasurable
    (fun ω ↦ (hZ ω).le) (fun ω ↦ M.grossReturn i T ω - rf) MeasurableSet.univ
  simpa only [Measure.restrict_univ] using h.trans (by
    rw [Measure.restrict_univ]
    change (∫ ω, (M.grossReturn i T ω - rf) * (rf * m ω) ∂M.P) = 0
    have e (ω : Ω) : (M.grossReturn i T ω - rf) * (rf * m ω) =
        rf * (m ω * (M.grossReturn i T ω - rf)) := by ring
    simp_rw [e]
    rw [integral_const_mul, hm.prices, mul_zero])

private theorem integral_portfolioExcessReturn (w : ι → ℝ) :
    (∫ ω, M.portfolioExcessReturn T rf w ω ∂M.P) =
      w ⬝ᵥ (fun i ↦ ∫ ω, (M.grossReturn i T ω - rf) ∂M.P) := by
  simp only [portfolioExcessReturn, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dotProduct]
  rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _

private theorem exists_projected_signedSDF {m₀ : Ω → ℝ} (h₀ : M.IsSignedSDF T rf m₀) :
    ∃ (m : Ω → ℝ) (w : ι → ℝ), M.IsSignedSDF T rf m ∧
      (∀ k, M.IsSignedSDF T rf k → Var[m; M.P] ≤ Var[k; M.P]) ∧
      ∀ ω, m ω = 1 / rf - (M.portfolioExcessReturn T rf w ω -
        ∫ a, M.portfolioExcessReturn T rf w a ∂M.P) := by
  classical
  let payoffs : (Option ι → ℝ) →ₗ[ℝ] (Ω → ℝ) :=
    { toFun w := fun ω ↦ w none + M.portfolioExcessReturn T rf (fun i ↦ w (some i)) ω
      map_add' w v := by
        funext ω
        simp only [portfolioExcessReturn, Finset.sum_apply, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, add_mul, Finset.sum_add_distrib]
        ring
      map_smul' r w := by
        funext ω
        simp only [portfolioExcessReturn, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply, mul_assoc, ← Finset.mul_sum, mul_add] }
  obtain ⟨m, hm, horth⟩ := exists_integral_mul_eq_zero M.P payoffs.range m₀
  have hOne : (1 : Ω → ℝ) ∈ payoffs.range :=
    ⟨fun o ↦ o.elim 1 (fun _ ↦ 0), by funext ω; simp [payoffs, portfolioExcessReturn]⟩
  have hAsset (i : ι) : (fun ω ↦ M.grossReturn i T ω - rf) ∈ payoffs.range := by
    refine ⟨fun o ↦ o.elim 0 (fun j ↦ if j = i then 1 else 0), ?_⟩
    funext ω
    simp [payoffs, portfolioExcessReturn, ite_mul]
  have hAgreement (f : Ω → ℝ) (hf : f ∈ payoffs.range) :
      (∫ ω, m ω * f ω ∂M.P) = ∫ ω, m₀ ω * f ω ∂M.P := by
    have h := horth f hf
    simp_rw [sub_mul] at h
    rw [integral_sub Integrable.of_finite Integrable.of_finite, sub_eq_zero] at h
    exact h.symm
  have hM : M.IsSignedSDF T rf m := by
    refine ⟨h₀.initial_quote, ?_, fun i ↦ (hAgreement _ (hAsset i)).trans (h₀.prices i)⟩
    simpa only [Pi.one_apply, mul_one, h₀.mean] using hAgreement 1 hOne
  obtain ⟨a, ha⟩ := hm
  let w : ι → ℝ := fun i ↦ -(a (some i))
  have hMform (ω : Ω) : m ω = a none - M.portfolioExcessReturn T rf w ω := by
    rw [← ha]
    simp only [payoffs, LinearMap.coe_mk, AddHom.coe_mk, portfolioExcessReturn,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, w, neg_mul, Finset.sum_neg_distrib]
    ring
  have hCash : a none = 1 / rf + ∫ ω, M.portfolioExcessReturn T rf w ω ∂M.P := by
    have h := hM.mean
    simp_rw [hMform] at h
    rw [integral_sub Integrable.of_finite Integrable.of_finite, integral_const, probReal_univ,
      one_smul] at h
    linarith
  refine ⟨m, w, hM, ?_, fun ω ↦ by rw [hMform, hCash]; ring⟩
  intro k hk
  have hCov (z : Ω → ℝ) (hz : M.IsSignedSDF T rf z) :
      (∫ ω, z ω * (m ω - 1 / rf) ∂M.P) = (a none - 1 / rf) * (1 / rf) := by
    have he (ω : Ω) : z ω * (m ω - 1 / rf) =
        (a none - 1 / rf) * z ω - z ω * M.portfolioExcessReturn T rf w ω := by
      rw [hMform]
      ring
    simp_rw [he]
    rw [integral_sub Integrable.of_finite Integrable.of_finite, integral_const_mul,
      hz.mean, hz.pricePortfolio, sub_zero]
  have hkm : (∫ ω, (k ω - m ω) * (m ω - 1 / rf) ∂M.P) = 0 := by
    simp_rw [sub_mul]
    rw [integral_sub Integrable.of_finite Integrable.of_finite, hCov k hk, hCov m hM, sub_self]
  have h := integral_sq_sub_eq_add M.P (X := k) (g := m)
    (h := fun _ ↦ 1 / rf) hkm
  rw [variance_eq_integral (measurable_of_finite m).aemeasurable,
    variance_eq_integral (measurable_of_finite k).aemeasurable, hM.mean, hk.mean]
  linarith [integral_nonneg (μ := M.P) fun ω ↦ sq_nonneg (k ω - m ω)]

/-- In the traded span, a least-variance signed pricing kernel and a maximum-Sharpe portfolio
attain the same normalized volatility. The portfolio's centered excess return is the negative
of the kernel's centered part. A nonzero asset risk premium ensures positive portfolio variance. -/
theorem exists_hansenJagannathanFrontier {m₀ : Ω → ℝ} (h₀ : M.IsSignedSDF T rf m₀)
    (hrf : 0 < rf) (hpremium : ∃ i, (∫ ω, (M.grossReturn i T ω - rf) ∂M.P) ≠ 0) :
    ∃ (m : Ω → ℝ) (w : ι → ℝ),
      let R (i : ι) (ω : Ω) := M.grossReturn i T ω - rf
      let X := M.portfolioExcessReturn T rf w
      M.IsSignedSDF T rf m ∧
      (∀ k, M.IsSignedSDF T rf k → Var[m; M.P] ≤ Var[k; M.P]) ∧
      (∀ ω, m ω = 1 / rf - (X ω - ∫ a, X a ∂M.P)) ∧
      IsTangentPortfolioN (fun i ↦ ∫ ω, R i ω ∂M.P)
        (Matrix.of (fun i j ↦ cov[R i, R j; M.P])) w ∧
      0 < Var[X; M.P] ∧
      sharpeRatio (∫ ω, X ω ∂M.P) 0 √(Var[X; M.P]) = √(Var[m; M.P]) / (1 / rf) ∧
      ∀ v, 0 < Var[M.portfolioExcessReturn T rf v; M.P] →
        sharpeRatio (∫ ω, M.portfolioExcessReturn T rf v ω ∂M.P) 0
          √(Var[M.portfolioExcessReturn T rf v; M.P]) ≤
        sharpeRatio (∫ ω, X ω ∂M.P) 0 √(Var[X; M.P]) := by
  obtain ⟨m, w, hm, hmin, hform⟩ := exists_projected_signedSDF h₀
  let X := M.portfolioExcessReturn T rf w
  let R (i : ι) (ω : Ω) := M.grossReturn i T ω - rf
  let b : ℝ := 1 / rf
  have hb : 0 < b := one_div_pos.mpr hrf
  have hL (f : Ω → ℝ) (hf : (∫ ω, m ω * f ω ∂M.P) = 0) :
      cov[f, X; M.P] = b * (∫ ω, f ω ∂M.P) := by
    have he (ω : Ω) : m ω * f ω =
        (b + ∫ a, X a ∂M.P) * f ω - (f * X) ω := by
      rw [hform]
      change (b - (X ω - ∫ a, X a ∂M.P)) * f ω = _
      simp only [Pi.mul_apply]
      ring
    simp_rw [he] at hf
    rw [integral_sub Integrable.of_finite Integrable.of_finite, integral_const_mul] at hf
    rw [covariance_eq_sub MemLp.of_discrete MemLp.of_discrete]
    linarith
  have hVar : Var[X; M.P] = b * ∫ ω, X ω ∂M.P := by
    rw [← covariance_self (measurable_of_finite X).aemeasurable]
    exact hL X (hm.pricePortfolio w)
  have hXpos : 0 < Var[X; M.P] := by
    by_contra! h
    have hzero := le_antisymm h (variance_nonneg X M.P)
    obtain ⟨i, hi⟩ := hpremium
    have hCS := covariance_sq_le_variance_mul (X := R i) (Y := X) (P := M.P)
      MemLp.of_discrete MemLp.of_discrete
    rw [hL (R i) (hm.prices i), hzero, mul_zero] at hCS
    exact (not_le_of_gt (sq_pos_of_ne_zero (mul_ne_zero hb.ne' hi))) hCS
  have hV : Var[m; M.P] = Var[X; M.P] := by
    rw [variance_eq_integral (measurable_of_finite m).aemeasurable,
      variance_eq_integral (measurable_of_finite X).aemeasurable, hm.mean]
    apply integral_congr_ae
    exact ae_of_all _ fun ω ↦ by
      change (m ω - 1 / rf) ^ 2 = (X ω - ∫ a, X a ∂M.P) ^ 2
      rw [hform]
      change (1 / rf - (X ω - ∫ a, X a ∂M.P) - 1 / rf) ^ 2 = _
      ring
  have hC (i : ι) : (Matrix.of (fun i j ↦ cov[R i, R j; M.P]) *ᵥ w) i =
      b * ∫ ω, R i ω ∂M.P :=
    (mulVec_covariance_eq_covariance R (fun _ ↦ MemLp.of_discrete) w i).trans
      (hL (R i) (hm.prices i))
  refine ⟨m, w, hm, hmin, hform, isTangent_of_proportional _ _ w b hC, hXpos, ?_, fun v hv ↦ ?_⟩
  · rw [sharpeRatio, sub_zero, hV, div_eq_div_iff (Real.sqrt_pos.mpr hXpos).ne' hb.ne']
    rw [← sq, Real.sq_sqrt hXpos.le, hVar, mul_comm]
  · change sharpeRatio _ 0 √(Var[∑ i, v i • R i; M.P]) ≤
      sharpeRatio _ 0 √(Var[∑ i, w i • R i; M.P])
    rw [integral_portfolioExcessReturn, integral_portfolioExcessReturn]
    exact sharpe_le_of_covariance_proportional R (fun _ ↦ MemLp.of_discrete) hb hC hXpos hv

end MathFinLib.Market
