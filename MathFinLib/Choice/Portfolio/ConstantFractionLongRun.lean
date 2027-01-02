/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Choice.Portfolio.MertonPortfolio
public import MathFinLib.Probability.Brownian.IteratedLogarithm
public import MathFinLib.Probability.Gaussian.NormalQuantile

/-!
# The long-run growth of a constant fraction

An investor holds the constant fraction `π` of the wealth in a stock with the return
`m dt + σ dB`, and the rest at the rate `r`. The wealth `X^π` is
`MertonPortfolio.fractionWealth`, and `g(π) = r + π (m - r) - σ² π² / 2` is
`MertonPortfolio.growthRate` with `γ = 1`. Almost surely `(1/t) log X^π_t → g(π)`. So the wealth of
the fraction `π* = (m - r) / σ²` eventually exceeds that of any other constant fraction by any
factor. For `m > r` the discounted wealth tends to infinity for `0 < π < 2π*` and to zero for
`π > 2π*`; at `π = 2π*` it comes arbitrarily close to zero and exceeds every bound, again and again.

The mean does not show this: `E[X^π_t] = w exp((r + π (m - r)) (t - t₀))`
(`MertonPortfolio.integral_utility_fractionWealth` with `γ = 0`). The median is
`w exp(g(π) (t - t₀))`.

## Main results

* `MertonPortfolio.ae_tendsto_log_fractionWealth_div`: the growth rate, almost surely, for all
  fractions at once.
* `MertonPortfolio.ae_tendsto_fractionWealth_div_atTop_of_growthRate_lt`: of two fractions, the
  one with the larger growth rate eventually has any multiple of the other's wealth.
* `MertonPortfolio.ae_tendsto_fractionWealth_div_atTop`: `π*` outgrows every other fraction.
* `MertonPortfolio.ae_tendsto_discounted_fractionWealth_atTop`,
  `MertonPortfolio.ae_tendsto_discounted_fractionWealth_zero`,
  `MertonPortfolio.ae_frequently_discounted_fractionWealth_twice`: below, above and at twice `π*`.
* `MertonPortfolio.quantile_fractionWealth_half`: the median wealth.

## References

* [S. Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], §22.13
  (the case `r = 0`; the behaviour at `2π*` is not stated there)

## Tags

Kelly criterion, growth-optimal portfolio, long-run growth, over-betting, law of the iterated
logarithm, MSC 91G10, MSC 60F15, JEL G11
-/

@[expose] public section

noncomputable section
namespace MathFinLib.MertonPortfolio

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {r m σ w : ℝ} {t₀ : ℝ≥0}

/-- **The long-run growth rate**: almost surely, for every fraction `π`,
`log X^π_t / t → g(π)`. -/
theorem ae_tendsto_log_fractionWealth_div (hB : IsBrownianReal B μ) (hw : 0 < w) :
    ∀ᵐ ω ∂μ, ∀ π, Tendsto (fun t : ℝ≥0 ↦ Real.log (fractionWealth r m σ t₀ w B π t ω) / t)
      atTop (𝓝 (growthRate r m σ 1 π)) := by
  filter_upwards [hB.tendsto_div_id_atTop] with ω hω π
  have hcoe : Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.2 tendsto_id
  have h0 (a : ℝ) : Tendsto (fun t : ℝ≥0 ↦ a / (t : ℝ)) atTop (𝓝 0) := hcoe.const_div_atTop a
  have h := ((h0 (Real.log w)).add (((h0 t₀).const_sub 1).const_mul (growthRate r m σ 1 π))).add
    ((hω.sub (h0 (B t₀ ω))).const_mul (π * σ))
  simp only [sub_zero, mul_one, zero_add, mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop t₀, hcoe.eventually_gt_atTop 0] with t ht ht0
  rw [fractionWealth, Real.log_mul hw.ne' (Real.exp_pos _).ne', Real.log_exp, min_eq_right ht,
    NNReal.coe_sub ht, growthRate]
  field_simp
  ring

/-- **A larger growth rate wins**: almost surely, for all fractions `π₁`, `π₂` with
`g(π₂) < g(π₁)`, the ratio `X^{π₁} / X^{π₂}` of the wealths tends to infinity. -/
theorem ae_tendsto_fractionWealth_div_atTop_of_growthRate_lt (hB : IsBrownianReal B μ)
    (hw : 0 < w) :
    ∀ᵐ ω ∂μ, ∀ π₁ π₂, growthRate r m σ 1 π₂ < growthRate r m σ 1 π₁ →
      Tendsto (fun t ↦ fractionWealth r m σ t₀ w B π₁ t ω
        / fractionWealth r m σ t₀ w B π₂ t ω) atTop atTop := by
  filter_upwards [ae_tendsto_log_fractionWealth_div (r := r) (m := m) (σ := σ) (t₀ := t₀) hB hw]
    with ω hω π₁ π₂ hg
  have hcoe : Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.2 tendsto_id
  have hpos (π : ℝ) (t : ℝ≥0) : 0 < fractionWealth r m σ t₀ w B π t ω :=
    fractionWealth_pos hw π t ω
  -- `log (X₁ / X₂) = (log (X₁ / X₂) / t) · t`, and the first factor has a positive limit
  refine (Real.tendsto_exp_atTop.comp
    (((hω π₁).sub (hω π₂)).pos_mul_atTop (sub_pos.2 hg) hcoe)).congr' ?_
  filter_upwards [hcoe.eventually_gt_atTop 0] with t ht
  rw [Function.comp_apply, ← sub_div, div_mul_cancel₀ _ ht.ne',
    ← Real.log_div (hpos π₁ t).ne' (hpos π₂ t).ne', Real.exp_log (div_pos (hpos π₁ t) (hpos π₂ t))]

/-- **The fraction `(m - r) / σ²` outgrows every other constant fraction**: almost surely, for every
`π ≠ π*`, the ratio of the two wealths tends to infinity. -/
theorem ae_tendsto_fractionWealth_div_atTop (hB : IsBrownianReal B μ) (hw : 0 < w) (hσ : σ ≠ 0) :
    ∀ᵐ ω ∂μ, ∀ π, π ≠ mertonFraction r m σ 1 →
      Tendsto (fun t ↦ fractionWealth r m σ t₀ w B (mertonFraction r m σ 1) t ω
        / fractionWealth r m σ t₀ w B π t ω) atTop atTop := by
  filter_upwards [ae_tendsto_fractionWealth_div_atTop_of_growthRate_lt (r := r) (m := m) (σ := σ)
    (t₀ := t₀) hB hw] with ω hω π hπ
  refine hω _ _ ?_
  rw [growthRate_eq one_ne_zero hσ π, one_mul, sub_lt_self_iff]
  exact mul_pos (by positivity) (sq_pos_of_ne_zero (sub_ne_zero.2 hπ))

/-- The growth rate of the fraction `π` exceeds that of the bank account by `σ² π (2π* - π) / 2`. -/
private theorem growthRate_sub_growthRate_zero (hσ : σ ≠ 0) (π : ℝ) :
    growthRate r m σ 1 π - growthRate r m σ 1 0
      = σ ^ 2 / 2 * (π * (2 * mertonFraction r m σ 1 - π)) := by
  rw [growthRate, growthRate, mertonFraction]
  field_simp
  ring

/-- The discounted wealth is the initial wealth times the ratio to the bank account, `π = 0`. -/
private theorem discounted_fractionWealth (hw : 0 < w) (π : ℝ) {t : ℝ≥0} (ω : Ω) :
    Real.exp (-(r * (t - t₀ : ℝ≥0))) * fractionWealth r m σ t₀ w B π t ω
      = w * (fractionWealth r m σ t₀ w B π t ω / fractionWealth r m σ t₀ w B 0 t ω) := by
  have h0 : fractionWealth r m σ t₀ w B 0 t ω = w * Real.exp (r * (t - t₀ : ℝ≥0)) := by
    simp [fractionWealth]
  rw [h0, Real.exp_neg]
  field_simp

/-- **Below twice the growth-optimal fraction**, the discounted wealth tends to infinity: almost
surely, for every `0 < π < 2π*`. -/
theorem ae_tendsto_discounted_fractionWealth_atTop (hB : IsBrownianReal B μ) (hw : 0 < w)
    (hσ : σ ≠ 0) :
    ∀ᵐ ω ∂μ, ∀ π, 0 < π → π < 2 * mertonFraction r m σ 1 →
      Tendsto (fun t : ℝ≥0 ↦ Real.exp (-(r * (t - t₀ : ℝ≥0)))
        * fractionWealth r m σ t₀ w B π t ω) atTop atTop := by
  filter_upwards [ae_tendsto_fractionWealth_div_atTop_of_growthRate_lt (r := r) (m := m) (σ := σ)
    (t₀ := t₀) hB hw] with ω hω π h0 h2
  have hg : growthRate r m σ 1 0 < growthRate r m σ 1 π := by
    rw [← sub_pos, growthRate_sub_growthRate_zero hσ]
    exact mul_pos (by positivity) (mul_pos h0 (sub_pos.2 h2))
  exact ((hω _ _ hg).const_mul_atTop hw).congr fun t ↦ (discounted_fractionWealth hw π ω).symm

/-- **Above twice the growth-optimal fraction**, the discounted wealth tends to zero: almost surely,
for every `π > 2π*`, when the stock earns at least the rate of the bank account. -/
theorem ae_tendsto_discounted_fractionWealth_zero (hB : IsBrownianReal B μ) (hw : 0 < w)
    (hσ : σ ≠ 0) (hrm : r ≤ m) :
    ∀ᵐ ω ∂μ, ∀ π, 2 * mertonFraction r m σ 1 < π →
      Tendsto (fun t : ℝ≥0 ↦ Real.exp (-(r * (t - t₀ : ℝ≥0)))
        * fractionWealth r m σ t₀ w B π t ω) atTop (𝓝 0) := by
  filter_upwards [ae_tendsto_fractionWealth_div_atTop_of_growthRate_lt (r := r) (m := m) (σ := σ)
    (t₀ := t₀) hB hw] with ω hω π h2
  have hstar : 0 ≤ mertonFraction r m σ 1 := by
    rw [mertonFraction]
    exact div_nonneg (sub_nonneg.2 hrm) (by positivity)
  have hg : growthRate r m σ 1 π < growthRate r m σ 1 0 := by
    rw [← sub_neg, growthRate_sub_growthRate_zero hσ]
    exact mul_neg_of_pos_of_neg (by positivity)
      (mul_neg_of_pos_of_neg (by linarith) (sub_neg.2 h2))
  have h := ((hω _ _ hg).inv_tendsto_atTop).const_mul w
  rw [mul_zero] at h
  refine h.congr fun t ↦ ?_
  rw [Pi.inv_apply, inv_div, discounted_fractionWealth hw]

/-- **At twice the growth-optimal fraction** the discounted wealth oscillates: almost surely it
exceeds every bound at arbitrarily large times, and it falls below every positive level at
arbitrarily large times. -/
theorem ae_frequently_discounted_fractionWealth_twice (hB : IsBrownianReal B μ) (hw : 0 < w)
    (hσ : σ ≠ 0) (hrm : r ≠ m) :
    ∀ᵐ ω ∂μ,
      (∀ C : ℝ, ∃ᶠ t : ℝ≥0 in atTop, C < Real.exp (-(r * (t - t₀ : ℝ≥0)))
        * fractionWealth r m σ t₀ w B (2 * mertonFraction r m σ 1) t ω) ∧
      ∀ ε > 0, ∃ᶠ t : ℝ≥0 in atTop, Real.exp (-(r * (t - t₀ : ℝ≥0)))
        * fractionWealth r m σ t₀ w B (2 * mertonFraction r m σ 1) t ω < ε := by
  set a := 2 * mertonFraction r m σ 1 * σ with ha
  have ha0 : a ≠ 0 := by
    rw [ha, mertonFraction]
    exact mul_ne_zero (mul_ne_zero two_ne_zero
      (div_ne_zero (sub_ne_zero.2 hrm.symm) (by positivity))) hσ
  filter_upwards [hB.ae_frequently_eq_mul_sqrt] with ω hω
  set D := fun t : ℝ≥0 ↦ Real.exp (-(r * (t - t₀ : ℝ≥0)))
    * fractionWealth r m σ t₀ w B (2 * mertonFraction r m σ 1) t ω with hD
  have hDeq (t : ℝ≥0) (ht : t₀ ≤ t) : D t = w * Real.exp (a * (B t ω - B t₀ ω)) := by
    simp only [hD]
    rw [fractionWealth, min_eq_right ht, mul_left_comm, ← Real.exp_add, ha, mertonFraction]
    congr 2
    field_simp
    ring
  -- along the times with `B_t = ± a √t` the logarithm of `D` goes to `± ∞`
  have key (s : ℝ) (hs : s ≠ 0) (M : ℝ) :
      ∃ᶠ t : ℝ≥0 in atTop, t₀ ≤ t ∧ M < s * (s * √t - B t₀ ω) ∧ B t ω = s * √t := by
    have hlim : Tendsto (fun t : ℝ≥0 ↦ s * (s * √t - B t₀ ω)) atTop atTop := by
      have h : Tendsto (fun t : ℝ≥0 ↦ s ^ 2 * √t + -(s * B t₀ ω)) atTop atTop :=
        tendsto_atTop_add_const_right _ _
          ((Real.tendsto_sqrt_atTop.comp
            (NNReal.tendsto_coe_atTop.2 tendsto_id)).const_mul_atTop (by positivity))
      exact h.congr fun t ↦ by ring
    refine ((hω s).and_eventually ((eventually_ge_atTop t₀).and
      (hlim.eventually_gt_atTop M))).mono fun t h ↦ ⟨h.2.1, h.2.2, h.1⟩
  constructor
  · intro C
    refine (key a ha0 (C / w)).mono fun t ⟨ht, hM, hBt⟩ ↦ ?_
    change C < D t
    rw [hDeq t ht, hBt, ← div_lt_iff₀' hw]
    exact hM.trans_le ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  · intro ε hε
    refine (key (-a) (neg_ne_zero.2 ha0) (-Real.log (ε / w))).mono fun t ⟨ht, hM, hBt⟩ ↦ ?_
    change D t < ε
    rw [hDeq t ht, hBt, ← lt_div_iff₀' hw, ← Real.lt_log_iff_exp_lt (div_pos hε hw)]
    linarith

/-- **The median wealth** of a constant fraction is `w exp(g(π) (t - t₀))`. -/
theorem quantile_fractionWealth_half (hB : IsPreBrownianReal B μ)
    (hw : 0 < w) {t : ℝ≥0} (ht : t₀ ≤ t) (π : ℝ) :
    quantile (μ.map (fractionWealth r m σ t₀ w B π t)) (1 / 2)
      = w * Real.exp (growthRate r m σ 1 π * (t - t₀)) := by
  have hL := gaussianReal_const_add
    (gaussianReal_const_mul (hasLaw_increment hB ht) (π * σ))
    (growthRate r m σ 1 π * (t - t₀))
  have hX : fractionWealth r m σ t₀ w B π t = (fun x ↦ w * Real.exp x) ∘
      fun ω ↦ growthRate r m σ 1 π * (t - t₀) + π * σ * (B t ω - B t₀ ω) := by
    funext ω
    rw [fractionWealth, min_eq_right ht, NNReal.coe_sub ht, growthRate, Function.comp_apply]
    ring_nf
  have hmono : StrictMono fun x ↦ w * Real.exp x := fun _ _ h ↦
    mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 h) hw
  have hp : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := by norm_num
  rw [hX, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hL.aemeasurable,
    hL.map_eq, quantile_map_of_strictMono hmono (by fun_prop) hp, quantile_gaussianReal _ _ hp,
    PhiInv_half]
  simp

end MathFinLib.MertonPortfolio
