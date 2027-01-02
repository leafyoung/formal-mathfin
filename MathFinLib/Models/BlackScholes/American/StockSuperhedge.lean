/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.BlackScholes.American.PremiumIntegral
public import MathFinLib.Models.BlackScholes.American.Stopping.UsualFiltration.AugmentedValue
public import MathFinLib.Models.BlackScholes.BlackScholesStockHedge
public import MathFinLib.Pricing.AmericanSuperhedge
public import MathFinLib.Probability.Brownian.Ito.Filtered.ItoHalfLine

/-!
# A stock hedge for a continuously exercisable Black–Scholes put

For a non-dividend-paying stock, adding the accumulated exercise carry to the discounted American
put gives a bounded martingale on a finite horizon. Brownian representation and the nonzero
volatility of the discounted stock turn its gain into a stock holding. A continuous version of
the gain covers exercise at all dates simultaneously, from capital equal to the stopping price.

## Main definitions

* `stockHedgeCapitals`: initial capitals covering the put through a square-integrable stock gain.

## Main results

* `americanPut_isLeast_stock_hedge`: the stopping value is the least capital in this class.
* `americanPut_stock_superhedge`: a bracket-square-integrable holding in the discounted stock
  whose continuous gain covers the American put along almost every path.

## References

* [I. Karatzas and S. E. Shreve, *Methods of Mathematical Finance*][KaratzasShreve1998], §2.5

## Tags

American put, continuous exercise, stock hedge, Brownian representation, MSC 91G20
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Stopping

open MeasureTheory ProbabilityTheory Set Contracts.BlackScholes
open ItoIntegralL2 FilteredIto ItoIntegralAgainstMartingale LpMulIsometry ItoLocalMartingale
open scoped NNReal ENNReal

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {K r σ S : ℝ}

private theorem usualPut_bounds (hK : 0 ≤ K) (hr : 0 ≤ r) {x : ℝ} (hx : 0 ≤ x) (t : ℝ≥0) :
    max (K-x) 0 ≤ brownianUsualAmericanPut K r 0 σ x t ∧
    brownianUsualAmericanPut K r 0 σ x t ≤ K := by
  let μ := completedMeasure gaussianLimit
  have hz : ∀ᵐ ω ∂μ, brownian 0 ω = 0 := isBrownianReal_brownian.eval_zero_ae_eq_zero
  let : MeasurableSpace (ℝ≥0 → ℝ) := completedMeasurableSpace gaussianLimit
  exact ⟨payoff_le_value (P := μ) (𝓕 := brownianUsualFiltration)
      brownian_completed_measurable hz hK hr hx,
    value_le_strike (P := μ) (𝓕 := brownianUsualFiltration) brownian_completed_measurable hK hr hx⟩

/-- At the American price a single stock holding covers exercise on the entire horizon. The
stock integral at each date is the Brownian integral of the holding times the stock volatility
(`mulLI`), and `X` is its continuous martingale version. -/
theorem americanPut_stock_superhedge (hB : IsMeasurablePathPreBrownian B P)
    (hc : ∀ ω, Continuous (B · ω)) (hK : 0 < K) (hr : 0 ≤ r) (hσ : 0 < σ) (hS : 0 < S)
    (T : ℝ≥0) :
    let F := natFiltration hB.measurable
    let vol := stockVol hB hc T S σ
    ∃ (ψ : Lp ℝ 2 (bracketMeasure (μ := P) T vol)) (X : ℝ≥0 → Ω → ℝ),
      (∀ t, X t =ᵐ[P] itoProcessCLM hB.isFilteredPreBrownian_natural T t
        (mulLI (trimMeasureT (μ := P) T F) (Lp.stronglyMeasurable vol).measurable ψ)) ∧
      (∀ ω, Continuous (X · ω)) ∧ (∀ ω, X 0 ω = 0) ∧ Martingale X (nullAugmentation F P) P ∧
      ∀ᵐ ω ∂P, ∀ t ≤ T, putRewardAt B K r 0 σ S t ω ≤
        americanPutValue P F B K r 0 σ S T + X t ω := by
  let F := natFiltration hB.measurable
  let vol := stockVol hB hc T S σ
  let spot := fun (t : ℝ≥0) ω ↦ gbmValue S (r-0) σ t (B t ω)
  let carry := fun (u : ℝ) ω ↦ Real.exp (-r*u) *
    exerciseCarry K r 0 σ (T-u.toNNReal) (gbmValue S (r-0) σ u (B u.toNNReal ω))
  let M := fun (t : ℝ≥0) ω ↦ Real.exp (-r*(min t T : ℝ≥0)) *
    brownianUsualAmericanPut K r 0 σ (spot (min t T) ω) (T-min t T) +
    ∫ u in (0 : ℝ)..(min t T : ℝ≥0), carry u ω
  have hF := hB.isFilteredPreBrownian_natural
  have hM : Martingale M F P :=
    martingale_discounted_americanPut_add_carry hF hc hK hr hσ hS T
  have hspot (t : ℝ≥0) (ω : Ω) : 0 < spot t ω := mul_pos hS (Real.exp_pos _)
  have hexp {u : ℝ} (hu : 0 ≤ u) : Real.exp (-r*u) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr) hu)
  have hcarry {u : ℝ} (hu : 0 ≤ u) (ω : Ω) : 0 ≤ carry u ω ∧ carry u ω ≤ r*K := by
    dsimp [carry, exerciseCarry]
    split_ifs
    · simp only [zero_mul, sub_zero]
      exact ⟨mul_nonneg (Real.exp_pos _).le (mul_nonneg hr hK.le),
        mul_le_of_le_one_left (mul_nonneg hr hK.le) (hexp hu)⟩
    · simp [mul_nonneg hr hK.le]
  have hci (t : ℝ≥0) (ω : Ω) : 0 ≤ ∫ u in (0 : ℝ)..t, carry u ω :=
    intervalIntegral.integral_nonneg t.coe_nonneg fun u hu ↦ (hcarry hu.1 ω).1
  have hterm : MemLp (M T) 2 P := by
    apply (memLp_top_of_bound (hM.integrable T).aestronglyMeasurable
      (K + r*K*T) ?_).mono_exponent le_top
    filter_upwards with ω
    have hlim := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := (T : ℝ))
      (C := r*K) (f := fun u ↦ carry u ω) (fun u hu ↦ by
        rw [uIoc_of_le T.coe_nonneg] at hu
        rw [Real.norm_eq_abs, abs_of_nonneg (hcarry hu.1.le ω).1]
        exact (hcarry hu.1.le ω).2)
    have hb := usualPut_bounds (σ := σ) hK.le hr (hspot T ω).le (T-T)
    have hv := (le_max_right _ _).trans hb.1
    have hdisc := mul_le_of_le_one_left hv (hexp T.coe_nonneg)
    simp only [M, min_self, Real.norm_eq_abs, abs_of_nonneg (add_nonneg
      (mul_nonneg (Real.exp_pos _).le hv) (hci T ω))]
    simp only [Real.norm_eq_abs, abs_of_nonneg (hci T ω), sub_zero,
      abs_of_nonneg T.coe_nonneg] at hlim
    linarith
  obtain ⟨φ, hφ⟩ := martingale_representation hB hc T M hM hterm
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Lp ℝ 2 (bracketMeasure (μ := P) T vol),
      mulLI (trimMeasureT (μ := P) T F) (Lp.stronglyMeasurable vol).measurable ψ = φ :=
    exists_mulLI_eq (Lp.stronglyMeasurable vol).measurable
      (stockVol_ne_zero hB hc T hS hσ.ne') φ
  obtain ⟨X, hX, hXc, hX0, hXm⟩ := exists_continuous_martingale_itoProcessCLM hF hc T φ
  refine ⟨ψ, X, fun t ↦ ?_, hXc, hX0, hXm, ?_⟩
  · change X t =ᵐ[P] itoProcessCLM hF T t (mulLI (trimMeasureT (μ := P) T F)
      (Lp.stronglyMeasurable vol).measurable ψ)
    rw [hψ]
    exact hX t
  have hz : M 0 =ᵐ[P] fun _ ↦ americanPutValue P F B K r 0 σ S T := by
    filter_upwards [hB.eval_zero_ae_eq_zero] with ω hω
    rw [americanPutValue_eq_brownianAmericanPut hF hc hS T,
      ← brownianUsualAmericanPut_eq_raw_of_pos hS T]
    simp [M, spot, gbmValue, hω]
  apply ae_forall_mem_le_of_isRightContinuousOn (s := Iic T)
    (ae_of_all _ fun ω ↦
      (putReward_time_continuous hc K r 0 σ S ω).isRightContinuous.isRightContinuousOn)
    (ae_of_all _ fun ω ↦ (continuous_const.add (hXc ω)).isRightContinuous.isRightContinuousOn)
  intro t ht
  change t ≤ T at ht
  filter_upwards [hφ t ht, hX t, hz] with ω hrep hXω hzω
  have he : M t ω = americanPutValue P F B K r 0 σ S T + X t ω := by rw [hrep, hzω, hXω]
  change putRewardAt B K r 0 σ S t ω ≤ americanPutValue P F B K r 0 σ S T + X t ω
  rw [← he]
  simp only [M, min_eq_left ht]
  have hpay := mul_le_mul_of_nonneg_left (usualPut_bounds (σ := σ) hK.le hr (hspot t ω).le (T-t)).1
    (Real.exp_pos (-r*(t : ℝ))).le
  exact hpay.trans (le_add_of_nonneg_right (hci t ω))

/-- Initial capitals of stock holdings with continuous, square-integrable gains covering the put. -/
noncomputable def stockHedgeCapitals (hB : IsMeasurablePathPreBrownian B P)
    (hc : ∀ ω, Continuous (B · ω)) (K r σ S : ℝ) (T : ℝ≥0) : Set ℝ :=
    let F := natFiltration hB.measurable
    let vol := stockVol hB hc T S σ
    {x : ℝ | ∃ (ψ : Lp ℝ 2 (bracketMeasure (μ := P) T vol)) (X : ℝ≥0 → Ω → ℝ),
      (∀ t, X t =ᵐ[P] itoProcessCLM hB.isFilteredPreBrownian_natural T t
        (mulLI (trimMeasureT (μ := P) T F) (Lp.stronglyMeasurable vol).measurable ψ)) ∧
      (∀ ω, Continuous (X · ω)) ∧ (∀ ω, X 0 ω = 0) ∧ Martingale X (nullAugmentation F P) P ∧
      ∀ᵐ ω ∂P, ∀ t ≤ T, putRewardAt B K r 0 σ S t ω ≤ x + X t ω}

/-- The stopping value is the minimum initial capital over bracket-square-integrable stock
positions with continuous martingale gains covering exercise at every date up to `T`. -/
theorem americanPut_isLeast_stock_hedge (hB : IsMeasurablePathPreBrownian B P)
    (hc : ∀ ω, Continuous (B · ω)) (hK : 0 < K) (hr : 0 ≤ r) (hσ : 0 < σ) (hS : 0 < S)
    (T : ℝ≥0) : IsLeast (stockHedgeCapitals hB hc K r σ S T)
      (americanPutValue P (natFiltration hB.measurable) B K r 0 σ S T) := by
  refine ⟨americanPut_stock_superhedge hB hc hK hr hσ hS T, ?_⟩
  rintro x ⟨_, X, _, hXc, hz, hX, hhedge⟩
  have hbm := measurable_uncurry_of_continuous_of_measurable hc hB.measurable
  refine (americanPutValue_mono_filtration (show
    natFiltration hB.measurable ≤ nullAugmentation (natFiltration hB.measurable) P
    from le_sup_left) hbm hK.le hr hS.le).trans ?_
  have hh := stoppingValue_le_martingale_bound (T := T) (Z := putRewardAt B K r 0 σ S) hX
    (fun ω ↦ (hXc ω).isRightContinuous) (ae_of_all _ hz)
    (fun θ ↦ putReward_integrable hbm P hK.le hr hS.le θ.measurable_time) (integrable_const x)
    (hhedge.mono fun ω hw t ht ↦ by linarith [hw t ht])
  simpa only [americanPutValue, integral_const, probReal_univ, one_smul] using hh

end MathFinLib.BlackScholes.AmericanPut.Stopping
