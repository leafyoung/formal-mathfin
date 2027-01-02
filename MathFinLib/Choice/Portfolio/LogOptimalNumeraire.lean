/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Choice.Portfolio.MertonPortfolio
public import MathFinLib.Pricing.Numeraire
public import MathFinLib.Pricing.SelfFinancingNumeraire
public import MathFinLib.Probability.Brownian.Ito.Filtered.BrownianFamilySpace
public import MathFinLib.Probability.Brownian.Ito.Filtered.ItoProcess
public import MathFinLib.Probability.Brownian.SDE.LinearEquation
public import MathFinLib.Probability.Brownian.GeometricBrownianMotion
public import MathFinLib.Probability.Brownian.Girsanov.ConstantDensity
public import MathFinLib.Probability.Martingales.StochasticIntegral

/-!
# The log-optimal portfolio as numéraire in continuous time

**An Itô market.** Finitely many assets `dSⁱ = Sⁱ (aⁱ dt + ∑ⱼ σⁱʲ dBʲ)`, a short rate `ρ` and a
market price of risk `θ`, which is a solution of `∑ⱼ σⁱʲ θʲ = aⁱ - ρ` for every asset. The bank
account is the asset with `a = ρ` and `σ = 0`. Let `N > 0` solve
`dN = N ((ρ + ∑ⱼ (θʲ)²) dt + ∑ⱼ θʲ dBʲ)`. The numéraire property of `N`, with the equivalent
martingale measure it defines, is in `MathFinLib.Pricing.SelfFinancingNumeraire`. Here: if a
nonnegative self-financing wealth starts from the capital of `N` and is positive at the horizon, its
expected logarithm there is at most that of `N`, both logarithms being integrable. So `N` is
log-optimal when it is itself such a wealth.

In the results on this market the Brownian motions have continuous paths, and all of them but
`isSelfFinancingPortfolio_numeraire` ask that the null events are known at time zero.

`N` exists for predictable `ρ` and `θ`, `ρ` integrable and `θ` square integrable in time. It is the
wealth of a portfolio when `θ` is a combination `θʲ = ∑ᵢ πⁱ σⁱʲ` of the volatilities: hold the
fraction `πⁱ` of the wealth in asset `i` and the rest in the bank. In an incomplete market other
solutions `θ` exist. Their `N` is a positive process with the same supermartingale property, but
need not be a traded wealth.

**The Black–Scholes market.** Here `θ = (m - r) / σ` and `N` is the wealth of the constant fraction
`(m - r) / σ²`. Every admissible wealth divided by `N` is a supermartingale, the bank account and
the stock divided by `N` are martingales under the physical measure, and the measure with numéraire
`N` is the physical measure. In this market log-optimality of the fraction is
`MertonPortfolio.isGreatest_integral_log`; `integral_log_wealth_le` is its upper bound in an Itô
market.

## Main results

* `integral_log_wealth_le`: a nonnegative wealth from the initial capital of `N`, positive at the
  horizon, has at most the expected logarithm of `N`, if both logarithms are integrable.
* `exists_numeraire`, `isSelfFinancingPortfolio_numeraire`: existence of `N`, and the portfolio
  whose wealth it is.
* `MertonPortfolio.IsWealth.exists_supermartingale_div_fractionWealth`: in the Black–Scholes market
  every admissible wealth in units of the wealth of `(m - r) / σ²` is a supermartingale.
* `martingale_bank_div_fractionWealth`, `martingale_stock_div_fractionWealth`,
  `numeraireMeasure_fractionWealth_eq`: the numéraire property there.

## References

* [J. B. Long, *The numeraire portfolio*][Long1990]
* [C. Kardaras and E. Platen, *Minimizing the expected market time to reach a certain wealth
  level*][KardarasPlaten2010], Proposition 4.1, equation (4.2): in discounted units the logarithm of
  the numéraire portfolio is `½ ∫ |λ|² dt + ∫ λ dW`.
* [J. Mancin and W. J. Runggaldier, *On the existence of martingale measures in jump diffusion
  market models*][MancinRunggaldier2014], Proposition 3.11 and its proof: a portfolio in
  units of the growth optimal one is a nonnegative local martingale, hence a supermartingale.

## Tags

numéraire portfolio, log-optimal portfolio, growth-optimal portfolio, market price of risk,
supermartingale deflator, change of numéraire, MSC 91G10, MSC 60G44, JEL G11
-/

@[expose] public section

noncomputable section

namespace MathFinLib.LogOptimalNumeraire

open MeasureTheory ProbabilityTheory Filter Set
open MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto MathFinLib.ContinuousMarket
open MathFinLib.AdaptedDrift (driftPath)
open MathFinLib.ItoLocalMartingale (nullsAlg nullAugmentation)
open scoped NNReal ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0}

/-! ### An Itô market -/

section ItoMarket

variable {J ι : Type*} [Fintype J] [Fintype ι] {B : J → ℝ≥0 → Ω → ℝ} {hB : IsBrownianFamily B ℱ μ}
  {S a φ : ι → ℝ≥0 → Ω → ℝ} {σ : ι → J → ℝ≥0 → Ω → ℝ} {ρ N : ℝ≥0 → Ω → ℝ} {θ : J → ℝ≥0 → Ω → ℝ}
  (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (h0 : nullsAlg mΩ μ ≤ ℱ 0)
  (hN : HasItoDifferential hB T N (fun s ω ↦ N s ω * (ρ s ω + ∑ j, θ j s ω ^ 2))
    fun j s ω ↦ N s ω * θ j s ω)
include hBc h0 hN

variable (hS : ∀ i, HasItoDifferential hB T (S i) (fun s ω ↦ S i s ω * a i s ω)
    fun j s ω ↦ S i s ω * σ i j s ω)
  (hθ : ∀ i, ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, ∑ j, σ i j s ω * θ j s ω = a i s ω - ρ s ω)
  (hφ : IsSelfFinancingPortfolio hB T S φ)
include hS hθ hφ

/-- **No wealth has a greater expected logarithm than `N`.** A nonnegative self-financing wealth
that starts from the value of `N` and is positive at the horizon has at most the expected logarithm
of `N` there, both logarithms being integrable. So `N` is log-optimal when it is a wealth, as in
`isSelfFinancingPortfolio_numeraire`. Indeed `E (V_T / N_T) ≤ 1` and `log x ≤ x - 1`. -/
theorem integral_log_wealth_le (hN0 : ∀ᵐ ω ∂μ, ∀ t ≤ T, 0 < N t ω)
    (hV : ∀ᵐ ω ∂μ, ∀ t ≤ T, 0 ≤ ∑ i, φ i t ω * S i t ω)
    (hV0 : ∀ᵐ ω ∂μ, ∑ i, φ i 0 ω * S i 0 ω = N 0 ω)
    (hVT : ∀ᵐ ω ∂μ, 0 < ∑ i, φ i T ω * S i T ω)
    (hVi : Integrable (fun ω ↦ Real.log (∑ i, φ i T ω * S i T ω)) μ)
    (hNi : Integrable (fun ω ↦ Real.log (N T ω)) μ) :
    ∫ ω, Real.log (∑ i, φ i T ω * S i T ω) ∂μ ≤ ∫ ω, Real.log (N T ω) ∂μ := by
  have h1 : (fun ω ↦ (∑ i, φ i 0 ω * S i 0 ω) / N 0 ω) =ᵐ[μ] fun _ ↦ 1 := by
    filter_upwards [hV0, hN0] with ω h1 h2
    rw [h1, div_self (h2 0 zero_le).ne']
  obtain ⟨Y, -, hY, -, he⟩ := exists_supermartingale_wealth_div hBc h0 hN hS hθ hφ hN0 hV
    ((integrable_congr h1).2 (integrable_const 1))
  have h2 : ∫ ω, Y T ω ∂μ ≤ 1 := by
    have h := hY.setIntegral_le (zero_le : 0 ≤ T) MeasurableSet.univ
    have h3 : Y 0 =ᵐ[μ] fun _ ↦ 1 := by
      filter_upwards [he, h1] with ω h4 h5
      simpa using (h4 0).symm.trans (by simpa using h5)
    simpa [setIntegral_univ, integral_congr_ae h3] using h
  have h3 : ∫ ω, (Real.log (∑ i, φ i T ω * S i T ω) - Real.log (N T ω)) ∂μ
      ≤ ∫ ω, (Y T ω - 1) ∂μ := by
    refine integral_mono_ae (hVi.sub hNi) ((hY.integrable T).sub (integrable_const 1)) ?_
    filter_upwards [he, hN0, hVT] with ω h4 h5 h6
    have h7 := h4 T
    rw [min_self] at h7
    simp only [← h7]
    rw [← Real.log_div h6.ne' (h5 T le_rfl).ne']
    exact Real.log_le_sub_one_of_pos (div_pos h6 (h5 T le_rfl))
  rw [integral_sub hVi hNi, integral_sub (hY.integrable T) (integrable_const 1)] at h3
  simp only [integral_const, probReal_univ, one_smul] at h3
  linarith

omit hS hθ hφ

omit h0 in
/-- **The portfolio whose wealth is `N`.** Let `dβ = ρ β dt` be a bank account and let the market
price of risk be a combination of the volatilities, `θʲ = ∑ᵢ πⁱ σⁱʲ`. Hold the fraction `πⁱ` of the
value `N` in asset `i`, which is `πⁱ N / Sⁱ` units, and the rest in the account. If `β` and the
prices have no zeros and `β`, the prices, `N` and `π` are predictable, then these holdings are
self-financing and worth `N`. -/
theorem isSelfFinancingPortfolio_numeraire {β : ℝ≥0 → Ω → ℝ} {π : ι → ℝ≥0 → Ω → ℝ}
    (hβ : HasItoDifferential hB T β (fun s ω ↦ ρ s ω * β s ω) fun _ _ _ ↦ 0)
    (hS : ∀ i, HasItoDifferential hB T (S i) (fun s ω ↦ S i s ω * a i s ω)
      fun j s ω ↦ S i s ω * σ i j s ω)
    (hθ : ∀ i, ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, ∑ j, σ i j s ω * θ j s ω = a i s ω - ρ s ω)
    (hπ : ∀ j, ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, ∑ i, π i s ω * σ i j s ω = θ j s ω)
    (hβ0 : ∀ t ω, β t ω ≠ 0) (hS0 : ∀ i t ω, S i t ω ≠ 0) (hβp : IsStronglyPredictable ℱ β)
    (hSp : ∀ i, IsStronglyPredictable ℱ (S i)) (hNp : IsStronglyPredictable ℱ N)
    (hπp : ∀ i, IsStronglyPredictable ℱ (π i)) :
    IsSelfFinancingPortfolio hB T (fun k : Option ι ↦ k.elim β S)
        (fun k ↦ k.elim (fun t ω ↦ (1 - ∑ i, π i t ω) * N t ω / β t ω)
          fun i t ω ↦ π i t ω * N t ω / S i t ω) ∧
      ∀ t ω, (1 - ∑ i, π i t ω) * N t ω / β t ω * β t ω
        + ∑ i, π i t ω * N t ω / S i t ω * S i t ω = N t ω := by
  have hsum (t : ℝ≥0) (ω : Ω) : ∑ i, π i t ω * N t ω / S i t ω * S i t ω
      = (∑ i, π i t ω) * N t ω := by
    simp only [div_mul_cancel₀ _ (hS0 _ t ω), Finset.sum_mul]
  refine ⟨?_, fun t ω ↦ by rw [hsum, div_mul_cancel₀ _ (hβ0 t ω)]; ring⟩
  have hp (i : ι) : IsStronglyPredictable ℱ fun t ω ↦ π i t ω * N t ω / S i t ω :=
    ((hπp i).mul hNp).div (hSp i)
  have hbank : (fun t ω ↦ (N t ω - ∑ i, π i t ω * N t ω / S i t ω * S i t ω) / β t ω)
      = fun t ω ↦ (1 - ∑ i, π i t ω) * N t ω / β t ω := by
    funext t ω
    rw [hsum]
    ring
  have hbp : IsStronglyPredictable ℱ fun t ω ↦ (1 - ∑ i, π i t ω) * N t ω / β t ω :=
    ((stronglyMeasurable_const.sub (Finset.stronglyMeasurable_fun_sum _ fun i _ ↦ hπp i)).mul
      hNp).div hβp
  rw [← hbank] at hbp ⊢
  refine (isSelfFinancingPortfolio_residual_iff hBc hβ hβ0 hS).2 ⟨⟨hbp, hp⟩, hN.congr
    (ae_of_all _ fun _ _ _ ↦ rfl) ?_ fun j ↦ ?_⟩
  · filter_upwards [ae_all_iff.2 hθ, ae_all_iff.2 hπ] with ω h1 h2
    filter_upwards [ae_all_iff.2 h1, ae_all_iff.2 h2] with s h3 h4
    have h5 (i : ι) : π i s ω * N s ω / S i s ω * (S i s ω * a i s ω)
        = N s ω * (π i s ω * (∑ j, σ i j s ω * θ j s ω) + π i s ω * ρ s ω) := by
      rw [h3 i]
      have := hS0 i s ω
      field_simp
      ring
    have h6 : ∑ i, π i s ω * ∑ j, σ i j s ω * θ j s ω = ∑ j, θ j s ω ^ 2 := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [sq]
      nth_rw 2 [← h4 j]
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum]
    simp only [h5, ← Finset.mul_sum, Finset.sum_add_distrib, h6, ← Finset.sum_mul]
    ring
  · filter_upwards [hπ j] with ω h1
    filter_upwards [h1] with s h2
    rw [← h2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have := hS0 i s ω
    field_simp

omit hN

/-- **`N` exists.** For a predictable rate that is integrable in time and a predictable `θ` that is
square integrable in time, bounded predictable processes for example, there is a positive continuous
adapted solution of `dN = N ((ρ + ∑ⱼ (θʲ)²) dt + ∑ⱼ θʲ dBʲ)` from every `w > 0`. It is the
solution of the linear equation (`HasItoDifferential.exists_linear`). -/
theorem exists_numeraire (hB : IsBrownianFamily B ℱ μ) (hρ : PredictableMemLp ℱ μ T 1 ρ)
    (hθ : ∀ j, PredictableMemLp ℱ μ T 2 (θ j)) {w : ℝ} (hw : 0 < w) :
    ∃ N : ℝ≥0 → Ω → ℝ, StronglyAdapted ℱ N ∧ (∀ ω, Continuous fun t ↦ N t ω) ∧
      (∀ t ω, 0 < N t ω) ∧ (∀ᵐ ω ∂μ, N 0 ω = w) ∧
      HasItoDifferential hB T N (fun s ω ↦ N s ω * (ρ s ω + ∑ j, θ j s ω ^ 2))
        fun j s ω ↦ N s ω * θ j s ω := by
  have ha : PredictableMemLp ℱ μ T 1 fun s ω ↦ ρ s ω + ∑ j, θ j s ω ^ 2 := by
    simpa only [sq] using hρ.add (PredictableMemLp.sum _ fun j ↦ (hθ j).mul (hθ j))
  obtain ⟨L, hLa, hLc, hL0, -, hX⟩ := HasItoDifferential.exists_linear hB hBc h0 ha hθ
    (ξ := fun _ ↦ w) measurable_const
  exact ⟨fun t ω ↦ w * Real.exp (L t ω),
    fun t ↦ (Real.continuous_exp.comp_stronglyMeasurable (hLa t)).const_mul w,
    fun ω ↦ continuous_const.mul (Real.continuous_exp.comp (hLc ω)),
    fun t ω ↦ by positivity, hL0.mono fun ω h ↦ by simp [h],
    hX.congr (ae_of_all _ fun _ _ _ ↦ rfl)
      (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ mul_comm _ _)
      fun _ ↦ ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ mul_comm _ _⟩

end ItoMarket

/-! ### The Black–Scholes market -/

section BlackScholes

open MertonPortfolio

variable {W : ℝ≥0 → Ω → ℝ} {r m σ w : ℝ}

/-- **An admissible wealth divided by the log-optimal wealth is a supermartingale.** Let `X` be the
wealth of a strategy from `w'` at time zero (`MertonPortfolio.IsWealth`) and `N` the wealth of the
fraction `(m - r) / σ²` from `w > 0`. Almost surely `X / N`, stopped at `T`, agrees at all times
with a continuous local martingale that is a supermartingale. The Brownian paths are continuous
and the null events are known at time zero. -/
theorem _root_.MathFinLib.MertonPortfolio.IsWealth.exists_supermartingale_div_fractionWealth
    {hB : IsFilteredPreBrownian W ℱ μ} {w' : ℝ} {φ X : ℝ≥0 → Ω → ℝ}
    (h : IsWealth hB r m σ T 0 w' φ X) (hBc : ∀ ω, Continuous fun t ↦ W t ω)
    (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hσ : σ ≠ 0) (hw : 0 < w) :
    ∃ Y : ℝ≥0 → Ω → ℝ, IsLocalMartingale Y ℱ μ ∧ Supermartingale Y ℱ μ ∧
      (∀ ω, Continuous fun t ↦ Y t ω) ∧
      ∀ᵐ ω ∂μ, ∀ t, X (min t T) ω
        / fractionWealth r m σ 0 w W (mertonFraction r m σ 1) (min t T) ω = Y t ω := by
  have hpos (t : ℝ≥0) (ω : Ω) : 0 < fractionWealth r m σ 0 w W (mertonFraction r m σ 1) t ω :=
    fractionWealth_pos hw _ t ω
  have hd := div_driftless (ρ := fun _ _ ↦ r) (θ := fun _ _ _ ↦ (m - r) / σ) (fun _ ↦ hBc) h0
    (hasItoDifferential_fractionWealth hB hBc hσ) (h.hasItoDifferential hBc)
    (ae_of_all _ fun ω t _ ↦ (hpos t ω).ne') (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ by
      rw [Fintype.sum_unique]
      field_simp
      ring)
  refine hd.exists_supermartingale_of_drift_eq_zero h0 (fun _ ↦ hBc)
    (h.nonneg.mono fun ω h1 t ht ↦ div_nonneg (h1 t ht) (hpos t ω).le)
    ((integrable_const (w' / w)).congr (ae_of_all _ fun ω ↦ ?_))
  simp [h.initial 0 le_rfl, fractionWealth]

/-- **The bank account in units of the log-optimal wealth is a martingale under the physical
measure.** For `w > 0` and `θ = (m - r) / σ` the ratio is `w⁻¹ exp(-θ W_t - θ² t / 2)`. The sign of
`σ` and the size of the fraction are free. At `w = 0` the wealth is zero and so is the ratio, by
the convention `x / 0 = 0`: the statement then says nothing about a market. -/
theorem martingale_bank_div_fractionWealth (hB : IsFilteredPreBrownian W ℱ μ)
    (hσ : σ ≠ 0) : Martingale (fun (t : ℝ≥0) ω ↦ Real.exp (r * t)
      / fractionWealth r m σ 0 w W (mertonFraction r m σ 1) t ω) ℱ μ := by
  refine ((hB.waldExponential_isMartingale (-((m - r) / σ))).smul w⁻¹).congr
    (fun t ↦ stronglyMeasurable_const.div (stronglyAdapted_fractionWealth hB r m σ 0 w _ t))
    fun t ↦ ?_
  filter_upwards [(IsBrownianFamily.singleton hB).ae_zero_eq_zero] with ω hω
  rw [fractionWealth_mertonFraction_eq hσ, hω (), div_mul_eq_div_div_swap, ← Real.exp_sub,
    div_eq_inv_mul (Real.exp _) w, Pi.smul_apply, Pi.smul_apply, smul_eq_mul]
  congr 2
  ring

/-- **The stock in units of the log-optimal wealth is a martingale under the physical measure.**
For `w > 0` and `θ = (m - r) / σ` the ratio is `(S₀ / w) exp((σ - θ) W_t - (σ - θ)² t / 2)`.
At `w = 0` the ratio is zero by convention, as for the bank account. -/
theorem martingale_stock_div_fractionWealth (hB : IsFilteredPreBrownian W ℱ μ) (hσ : σ ≠ 0)
    (S₀ : ℝ) :
    Martingale (fun (t : ℝ≥0) ω ↦ gbmValue S₀ m σ t (W t ω)
      / fractionWealth r m σ 0 w W (mertonFraction r m σ 1) t ω) ℱ μ := by
  refine ((hB.waldExponential_isMartingale (σ - (m - r) / σ)).smul (S₀ / w)).congr
    (fun t ↦ ((Real.continuous_exp.comp_stronglyMeasurable (stronglyMeasurable_const.add
      ((hB.stronglyAdapted t).const_mul σ))).const_mul S₀).div
      (stronglyAdapted_fractionWealth hB r m σ 0 w _ t)) fun t ↦ ?_
  filter_upwards [(IsBrownianFamily.singleton hB).ae_zero_eq_zero] with ω hω
  rw [fractionWealth_mertonFraction_eq hσ, hω (), gbmValue, mul_div_mul_comm, ← Real.exp_sub,
    Pi.smul_apply, Pi.smul_apply, smul_eq_mul]
  congr 2
  field_simp
  ring

/-- **The measure with the log-optimal wealth as numéraire is the physical measure.** Start from
the Girsanov measure of `θ = (m - r) / σ` on `[0, T]`, the pricing measure of the bank account
`e^{rt}`. Changing the numéraire from the bank account to the wealth `N` has the density
`N_T / (w e^{rT})`, and this is the reciprocal of the Girsanov density. -/
theorem numeraireMeasure_fractionWealth_eq (hB : IsFilteredPreBrownian W ℱ μ) (hσ : σ ≠ 0)
    (hw : 0 < w) (T : ℝ≥0) :
    numeraireMeasure (μ.withDensity fun ω ↦ ENNReal.ofReal
        (ZTpred hB T (isStronglyPredictable_const ((m - r) / σ)) (fun _ _ ↦ le_rfl) ω))
      (fun _ ↦ Real.exp (r * T)) (fractionWealth r m σ 0 w W (mertonFraction r m σ 1) T) 1 w
      = μ := by
  have hN : Measurable (fractionWealth r m σ 0 w W (mertonFraction r m σ 1) T) :=
    ((stronglyAdapted_fractionWealth hB r m σ 0 w _ T).mono (Filtration.le _ T)).measurable
  have hg : Measurable (numeraireDensity (fun _ : Ω ↦ Real.exp (r * T))
      (fractionWealth r m σ 0 w W (mertonFraction r m σ 1) T) 1 w) :=
    ((hN.mul_const 1).div_const _).ennreal_ofReal
  have hZ : (fun ω ↦ ENNReal.ofReal (ZTpred hB T (isStronglyPredictable_const ((m - r) / σ))
      (fun _ _ ↦ le_rfl) ω)) =ᵐ[μ] fun ω ↦ ENNReal.ofReal
        (Real.exp (-((m - r) / σ) * W T ω - ((m - r) / σ) ^ 2 * T / 2)) :=
    (ZTpred_const_ae_eq hB ((m - r) / σ) T).fun_comp ENNReal.ofReal
  have he : Measurable fun ω ↦ ENNReal.ofReal
      (Real.exp (-((m - r) / σ) * W T ω - ((m - r) / σ) ^ 2 * T / 2)) :=
    ((((hB.stronglyAdapted T).mono (ℱ.le T)).measurable.const_mul _).sub_const _).exp.ennreal_ofReal
  rw [numeraireMeasure, withDensity_congr_ae hZ,
    ← withDensity_mul _ he hg]
  refine (withDensity_congr_ae ?_).trans withDensity_one
  filter_upwards [(IsBrownianFamily.singleton hB).ae_zero_eq_zero] with ω hω
  rw [Pi.mul_apply, numeraireDensity, fractionWealth_mertonFraction_eq hσ, hω (), mul_one,
    mul_div_mul_left _ _ hw.ne', ← Real.exp_sub, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← Real.exp_add, Pi.one_apply, ← ENNReal.ofReal_one, ← Real.exp_zero]
  congr 2
  ring

end BlackScholes

end MathFinLib.LogOptimalNumeraire
