/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Models.ModelFree.CalendarArbitrage
public import MathFinLib.Models.ModelFree.SVI.Market.SSVI
public import MathFinLib.Probability.Analysis.DerivOfDeriv

/-!
# Calendar-spread arbitrage on the SSVI surface: Gatheral–Jacquier Theorem 4.1

The SSVI surface has total variance `w(k, θ_t) = ssviVariance (θ t) (φ (θ t)) ρ k` at log-moneyness
`k` and maturity `t`, with at-the-money total variance `θ` and skew-scale function `φ`. Gatheral and
Jacquier, Theorem 4.1: it is free of calendar spread arbitrage iff

1. `∂_t θ_t ≥ 0`, and
2. `0 ≤ ∂_θ(θφ(θ)) ≤ (1/ρ²)(1 + √(1 − ρ²)) φ(θ)` for all `θ > 0`, the upper bound being infinite
   when `ρ = 0`.

Both directions are proved, for every `|ρ| ≤ 1`, with "free of calendar spread arbitrage" read as
total variance non-decreasing in maturity at every `k`. For `|ρ| < 1` the paper's derivative form
and the price form follow.

The proof replaces the paper's two auxiliary functions by one factorisation. With `x = φ(θ)k`,
`R = √(x² + 2ρx + 1)` and `δ = ∂_θ(θφ(θ))/φ(θ)`,

  `2 ∂_θ w = (1 + ρx + R)(1 + δ(R − 1))/R`.

For `|ρ| < 1` the factor `1 + ρx + R` is positive, so the sign is that of `1 + δ(R − 1)`. As `k`
varies `R` is unbounded, which gives `δ ≥ 0`, and its least value is `√(1 − ρ²)`, at `x = −ρ`, which
gives `δ ≤ 1/(1 − √(1 − ρ²)) = (1 + √(1 − ρ²))/ρ²`. At `|ρ| = 1` that factor vanishes on a half-line
and `R = 0` at `x = −ρ`: sufficiency is the limit of the case `|ρ| < 1`, and the upper bound is read
as `x → −ρ` from the side where the factor is positive.

## Main definitions

* `SSVICalendarCondition`: condition 2, on `φ` and `ρ`.

## Main results

* `hasDerivAt_ssviVariance_atm`: the factorised derivative of the slice in `θ`.
* `monotoneOn_ssviVariance_iff`: for `|ρ| ≤ 1`, the slice is non-decreasing in `θ > 0` at every `k`
  iff condition 2 holds.
* `ssvi_calendar_free_iff`: Theorem 4.1 for `|ρ| ≤ 1`, in monotone form.
* `ssvi_calendar_free_iff_deriv`: Theorem 4.1 in the paper's derivative form, for `|ρ| < 1`.
* `bsSmile_ssvi_calendar_free_iff`: for `|ρ| < 1`, the same conditions are equivalent to call prices
  non-decreasing in maturity at every strike.
* `ssvi_calendar_of_isPricingMeasure`: a market whose calls are priced off the surface satisfies
  the conditions.

**Scope.** Maturities are `t > 0`, and `θ` maps `(0, ∞)` onto `(0, ∞)`; the paper has `θ_0 = 0` and
assumes `θ_t → ∞`. Some such hypothesis is needed for condition 2: a constant `θ` gives a surface
constant in maturity whatever `φ` is. For a bounded `θ` the paper restricts its results to the
values `θ` takes; that case is not formalised. The paper takes `φ` smooth and positive, with a
finite limit of `θφ(θ)` at `0`; here `φ` is positive and differentiable, and no limit is assumed. At
`|ρ| = 1` a slice has a kink and vanishes on a half-line, so only the monotone form is stated there.
Butterfly arbitrage is not treated, and no market realising an SSVI surface is constructed.

## References

* [Gatheral and Jacquier, *Arbitrage-free SVI volatility surfaces*][GatheralJacquier2014], §4,
  Theorem 4.1; Lemma 2.1 and Definition 2.2 for calendar spread arbitrage

## Tags

SSVI, surface SVI, calendar spread arbitrage, total variance surface, volatility surface,
MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib
namespace SVI

open Filter MeasureTheory Set Topology
open scoped NNReal

/-- **The skew condition of Gatheral–Jacquier 2014, Theorem 4.1**: at every `ϑ > 0`,
`0 ≤ ∂_ϑ(ϑφ(ϑ)) ≤ (1/ρ²)(1 + √(1 − ρ²)) φ(ϑ)`, with no upper bound when `ρ = 0`. The derivative is
Mathlib's `deriv`; the theorems below assume `φ` differentiable on `(0, ∞)`. -/
def SSVICalendarCondition (φ : ℝ → ℝ) (ρ : ℝ) : Prop :=
  ∀ ϑ : ℝ, 0 < ϑ → 0 ≤ deriv (fun u ↦ u * φ u) ϑ ∧
    (ρ ≠ 0 → deriv (fun u ↦ u * φ u) ϑ ≤ 1 / ρ ^ 2 * (1 + Real.sqrt (1 - ρ ^ 2)) * φ ϑ)

/-- The skew condition, cleared of its division: `(1 + s)/ρ² = 1/(1 − s)` for `s = √(1 − ρ²)`. The
cleared upper bound is vacuous at `ρ = 0`. -/
private theorem ssviCalendarCondition_iff {φ : ℝ → ℝ} {ρ : ℝ} (hpos : ∀ ϑ, 0 < ϑ → 0 < φ ϑ)
    (hρ : ρ ^ 2 ≤ 1) :
    SSVICalendarCondition φ ρ ↔ ∀ ϑ : ℝ, 0 < ϑ → 0 ≤ deriv (fun u ↦ u * φ u) ϑ ∧
      deriv (fun u ↦ u * φ u) ϑ * (1 - Real.sqrt (1 - ρ ^ 2)) ≤ φ ϑ := by
  refine forall₂_congr fun ϑ hϑ ↦ and_congr_right fun _ ↦ ?_
  rcases eq_or_ne ρ 0 with rfl | h0
  · simp [(hpos ϑ hϑ).le]
  have hs := Real.sq_sqrt (sub_nonneg.2 hρ)
  set s := Real.sqrt (1 - ρ ^ 2)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hρ2 : 0 < ρ ^ 2 := by positivity
  have hs1 : 0 < 1 - s := by nlinarith
  have hinv : 1 / ρ ^ 2 * (1 + s) = 1 / (1 - s) := by
    rw [one_div_mul_eq_div, div_eq_div_iff hρ2.ne' hs1.ne']
    linarith
  simp only [ne_eq, h0, not_false_eq_true, forall_const, hinv]
  rw [one_div_mul_eq_div, le_div_iff₀ hs1]

/-- **The derivative of an SSVI slice in the at-the-money variance, factorised.** With `x = φ(ϑ)k`,
`R = √((x + ρ)² + 1 − ρ²)` positive and `g = ∂_ϑ(ϑφ(ϑ))`, it is
`(1 + ρx + R)(φ(ϑ) + g(R − 1))/(2Rφ(ϑ))`. -/
theorem hasDerivAt_ssviVariance_atm {φ : ℝ → ℝ} {ρ k ϑ : ℝ} (hφ : DifferentiableAt ℝ φ ϑ)
    (hpos : 0 < φ ϑ) (hR : 0 < (φ ϑ * k + ρ) ^ 2 + 1 - ρ ^ 2) :
    HasDerivAt (fun u ↦ ssviVariance u (φ u) ρ k)
      ((1 + ρ * φ ϑ * k + Real.sqrt ((φ ϑ * k + ρ) ^ 2 + 1 - ρ ^ 2)) *
          (φ ϑ + deriv (fun u ↦ u * φ u) ϑ *
            (Real.sqrt ((φ ϑ * k + ρ) ^ 2 + 1 - ρ ^ 2) - 1)) /
        (2 * Real.sqrt ((φ ϑ * k + ρ) ^ 2 + 1 - ρ ^ 2) * φ ϑ)) ϑ := by
  have hg : deriv (fun u ↦ u * φ u) ϑ = φ ϑ + ϑ * deriv φ ϑ := by
    simpa using ((hasDerivAt_id ϑ).fun_mul hφ.hasDerivAt).deriv
  have hrad := ((((hφ.hasDerivAt.mul_const k).add_const ρ).fun_pow 2).add_const 1).sub_const (ρ ^ 2)
  have hlin := ((hφ.hasDerivAt.const_mul ρ).mul_const k).const_add 1
  have hmain := ((hasDerivAt_id ϑ).div_const 2).fun_mul (hlin.fun_add (hrad.sqrt hR.ne'))
  have hsq := Real.sq_sqrt hR.le
  have hR0 := Real.sqrt_pos.2 hR
  refine hmain.congr_deriv ?_
  rw [hg]
  simp only [id_eq]
  set R := Real.sqrt ((φ ϑ * k + ρ) ^ 2 + 1 - ρ ^ 2)
  field_simp
  push_cast
  linear_combination -(2 * ϑ * deriv φ ϑ) * hsq

/-- The skew condition makes the slice non-decreasing in `ϑ`: for `|ρ| < 1` by the sign of the
factorised derivative, and up to `|ρ| = 1` by continuity in `ρ`. -/
private theorem monotoneOn_ssviVariance {φ : ℝ → ℝ} {ρ : ℝ} (hφ : DifferentiableOn ℝ φ (Ioi 0))
    (hpos : ∀ ϑ, 0 < ϑ → 0 < φ ϑ) (hρ : ρ ^ 2 ≤ 1) (h : SSVICalendarCondition φ ρ) (k : ℝ) :
    MonotoneOn (fun ϑ ↦ ssviVariance ϑ (φ ϑ) ρ k) (Ioi 0) := by
  rw [ssviCalendarCondition_iff hpos hρ] at h
  have hstrict (r : ℝ) (hr : r ^ 2 < 1) (hrρ : r ^ 2 ≤ ρ ^ 2) :
      MonotoneOn (fun ϑ ↦ ssviVariance ϑ (φ ϑ) r k) (Ioi 0) := by
    have hd (ϑ : ℝ) (hϑ : ϑ ∈ Ioi (0 : ℝ)) :=
      hasDerivAt_ssviVariance_atm (ρ := r) (k := k) (hφ.differentiableAt (Ioi_mem_nhds hϑ))
        (hpos ϑ hϑ) (by nlinarith [sq_nonneg (φ ϑ * k + r)])
    refine monotoneOn_of_deriv_nonneg_of_differentiableAt (convex_Ioi 0)
      (fun ϑ hϑ ↦ (hd ϑ hϑ).differentiableAt) fun ϑ hϑ ↦ ?_
    have hf := hpos ϑ hϑ
    obtain ⟨hg0, hg1⟩ := h ϑ hϑ
    rw [(hd ϑ hϑ).deriv]
    have hRs : Real.sqrt (1 - ρ ^ 2) ≤ Real.sqrt ((φ ϑ * k + r) ^ 2 + 1 - r ^ 2) :=
      Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (φ ϑ * k + r)])
    refine div_nonneg (mul_nonneg ?_ ?_) (by positivity)
    · have : |1 + r * φ ϑ * k| ≤ Real.sqrt ((φ ϑ * k + r) ^ 2 + 1 - r ^ 2) :=
        Real.abs_le_sqrt (by nlinarith [mul_nonneg (sub_nonneg.2 hr.le) (sq_nonneg (φ ϑ * k))])
      linarith [neg_abs_le (1 + r * φ ϑ * k)]
    · nlinarith [mul_le_mul_of_nonneg_left hRs hg0]
  intro a ha b hb hab
  have hcont (ϑ : ℝ) : Tendsto (fun c : ℝ ↦ ssviVariance ϑ (φ ϑ) (c * ρ) k) (𝓝[<] 1)
      (𝓝 (ssviVariance ϑ (φ ϑ) ρ k)) := by
    have : Continuous fun c : ℝ ↦ ssviVariance ϑ (φ ϑ) (c * ρ) k := by
      unfold ssviVariance
      fun_prop
    simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto (hcont a) (hcont b) ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with c hc
  have hc2 : c ^ 2 < 1 := by nlinarith [hc.1, hc.2]
  exact hstrict (c * ρ) (by nlinarith [sq_nonneg ρ, sq_nonneg c])
    (by nlinarith [sq_nonneg ρ]) ha hb hab

/-- **The skew condition is exactly monotonicity of the SSVI slices in the at-the-money variance.**
For `|ρ| ≤ 1` and `φ` positive and differentiable on `(0, ∞)`, `ϑ ↦ w(k, ϑ)` is non-decreasing on
`(0, ∞)` at every `k` iff `SSVICalendarCondition φ ρ`. Necessity reads the factorised derivative at
`φ(ϑ)k` large, for the lower bound, and at `φ(ϑ)k → −ρ`, for the upper one. -/
theorem monotoneOn_ssviVariance_iff {φ : ℝ → ℝ} {ρ : ℝ} (hφ : DifferentiableOn ℝ φ (Ioi 0))
    (hpos : ∀ ϑ, 0 < ϑ → 0 < φ ϑ) (hρ : ρ ^ 2 ≤ 1) :
    (∀ k, MonotoneOn (fun ϑ ↦ ssviVariance ϑ (φ ϑ) ρ k) (Ioi 0)) ↔ SSVICalendarCondition φ ρ := by
  refine ⟨fun h ↦ (ssviCalendarCondition_iff hpos hρ).2 fun ϑ hϑ ↦ ?_,
    monotoneOn_ssviVariance hφ hpos hρ⟩
  have hf := hpos ϑ hϑ
  set g := deriv (fun u ↦ u * φ u) ϑ
  have key (x : ℝ) (hx : 0 < 1 + ρ * x) (hR : 0 < (x + ρ) ^ 2 + 1 - ρ ^ 2) :
      0 ≤ φ ϑ + g * (Real.sqrt ((x + ρ) ^ 2 + 1 - ρ ^ 2) - 1) := by
    have hxk : φ ϑ * (x / φ ϑ) = x := mul_div_cancel₀ x hf.ne'
    have hd := hasDerivAt_ssviVariance_atm (ρ := ρ) (k := x / φ ϑ)
      (hφ.differentiableAt (Ioi_mem_nhds hϑ)) hf (by rwa [hxk])
    have h0 := deriv_nonneg_of_monotoneOn (h (x / φ ϑ)) isOpen_Ioi hϑ
    rw [hd.deriv, mul_assoc ρ, hxk] at h0
    have hR0 := Real.sqrt_pos.2 hR
    by_contra hneg
    exact h0.not_gt (div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (by linarith) (not_le.1 hneg)) (by positivity))
  constructor
  · by_contra! hg
    set N := 1 - 2 * φ ϑ / g
    have hgN : g * (N - 1) = -(2 * φ ϑ) := by
      simp only [N]
      field_simp [hg.ne]
      ring
    have hN : 0 < N := by nlinarith
    obtain ⟨x, hxN, hρx⟩ : ∃ x : ℝ, x ^ 2 = N ^ 2 ∧ 0 ≤ ρ * x := by
      rcases le_total 0 ρ with h0 | h0
      · exact ⟨N, rfl, mul_nonneg h0 hN.le⟩
      · exact ⟨-N, by ring, by nlinarith⟩
    have hNR : N ≤ Real.sqrt ((x + ρ) ^ 2 + 1 - ρ ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
    nlinarith [key x (by linarith) (by nlinarith),
      mul_le_mul_of_nonpos_left (sub_le_sub_right hNR 1) hg.le]
  · have hlim : Tendsto (fun c : ℝ ↦ φ ϑ + g * (Real.sqrt ((-(c * ρ) + ρ) ^ 2 + 1 - ρ ^ 2) - 1))
        (𝓝[<] 1) (𝓝 (φ ϑ + g * (Real.sqrt (1 - ρ ^ 2) - 1))) := by
      have : Continuous fun c : ℝ ↦
          φ ϑ + g * (Real.sqrt ((-(c * ρ) + ρ) ^ 2 + 1 - ρ ^ 2) - 1) := by fun_prop
      simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds
    have := ge_of_tendsto hlim (b := 0) (by
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with c hc
      have h1c : 0 < 1 - c := sub_pos.2 hc.2
      refine key _ (by nlinarith [sq_nonneg ρ, hc.1]) ?_
      rcases eq_or_ne ρ 0 with rfl | h0
      · norm_num
      · have : 0 < (1 - c) ^ 2 * ρ ^ 2 := by positivity
        nlinarith)
    linarith

/-- **Gatheral–Jacquier 2014, Theorem 4.1.** Let `|ρ| ≤ 1`, let `φ` be positive and differentiable
on `(0, ∞)`, and let the at-the-money total variance `θ` map maturities `(0, ∞)` onto `(0, ∞)`.
The SSVI total variance is non-decreasing in maturity at every log-moneyness iff `θ` is
non-decreasing and `SSVICalendarCondition φ ρ` holds. -/
theorem ssvi_calendar_free_iff {θ φ : ℝ → ℝ} {ρ : ℝ} (hφ : DifferentiableOn ℝ φ (Ioi 0))
    (hpos : ∀ ϑ, 0 < ϑ → 0 < φ ϑ) (hρ : ρ ^ 2 ≤ 1) (hθ : θ '' Ioi 0 = Ioi 0) :
    (∀ k, MonotoneOn (fun t ↦ ssviVariance (θ t) (φ (θ t)) ρ k) (Ioi 0)) ↔
      MonotoneOn θ (Ioi 0) ∧ SSVICalendarCondition φ ρ := by
  rw [← monotoneOn_ssviVariance_iff hφ hpos hρ]
  refine ⟨fun h ↦ ?_, fun ⟨hmono, h⟩ k ↦
    (h k).comp hmono fun t ht ↦ hθ.subset (mem_image_of_mem θ ht)⟩
  have hmono : MonotoneOn θ (Ioi 0) := by simpa using h 0
  refine ⟨hmono, fun k a ha b hb hab ↦ ?_⟩
  obtain ⟨s, hs, rfl⟩ := hθ.superset ha
  obtain ⟨t, ht, rfl⟩ := hθ.superset hb
  rcases le_total s t with hst | hts
  · exact h k hs ht hst
  · rw [hab.antisymm (hmono ht hs hts)]

/-- **Gatheral–Jacquier 2014, Theorem 4.1, in the paper's derivative form.** For `|ρ| < 1` and `θ`
differentiable on `(0, ∞)`, the surface satisfies the paper's Definition 2.2, `∂_t w(k, θ_t) ≥ 0` at
every `k` and `t > 0`, iff `∂_t θ_t ≥ 0` at every `t > 0` and `SSVICalendarCondition φ ρ` holds. -/
theorem ssvi_calendar_free_iff_deriv {θ φ : ℝ → ℝ} {ρ : ℝ} (hφ : DifferentiableOn ℝ φ (Ioi 0))
    (hpos : ∀ ϑ, 0 < ϑ → 0 < φ ϑ) (hρ : ρ ^ 2 < 1) (hθ : θ '' Ioi 0 = Ioi 0)
    (hdiff : DifferentiableOn ℝ θ (Ioi 0)) :
    (∀ k t, 0 < t → 0 ≤ deriv (fun u ↦ ssviVariance (θ u) (φ (θ u)) ρ k) t) ↔
      (∀ t, 0 < t → 0 ≤ deriv θ t) ∧ SSVICalendarCondition φ ρ := by
  have hiff {f : ℝ → ℝ} (hf : ∀ t ∈ Ioi (0 : ℝ), DifferentiableAt ℝ f t) :
      (∀ t, 0 < t → 0 ≤ deriv f t) ↔ MonotoneOn f (Ioi 0) :=
    ⟨monotoneOn_of_deriv_nonneg_of_differentiableAt (convex_Ioi 0) hf,
      fun h _ ht ↦ deriv_nonneg_of_monotoneOn h isOpen_Ioi ht⟩
  have hθd (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) := hdiff.differentiableAt (Ioi_mem_nhds ht)
  rw [hiff hθd, ← ssvi_calendar_free_iff hφ hpos hρ.le hθ]
  refine forall_congr' fun k ↦
    hiff (f := fun u ↦ ssviVariance (θ u) (φ (θ u)) ρ k) fun t ht ↦ ?_
  have hϑ : 0 < θ t := hθ.subset (mem_image_of_mem θ ht)
  have hslice := (hasDerivAt_ssviVariance_atm (ρ := ρ) (k := k)
    (hφ.differentiableAt (Ioi_mem_nhds hϑ)) (hpos _ hϑ)
    (by nlinarith [sq_nonneg (φ (θ t) * k + ρ)])).differentiableAt
  exact hslice.comp t (hθd t ht)

/-- **Theorem 4.1 in call prices.** For `|ρ| < 1`, the SSVI-smiled Black–Scholes calls (zero rates,
forward one) are non-decreasing in maturity at every strike iff `θ` is non-decreasing and
`SSVICalendarCondition φ ρ` holds. The total variance is positive because it is at least
`θ(1 − ρ²)`. -/
theorem bsSmile_ssvi_calendar_free_iff {θ φ : ℝ → ℝ} {ρ : ℝ} (hφ : DifferentiableOn ℝ φ (Ioi 0))
    (hpos : ∀ ϑ, 0 < ϑ → 0 < φ ϑ) (hρ : ρ ^ 2 < 1) (hθ : θ '' Ioi 0 = Ioi 0) :
    (∀ K, 0 < K → MonotoneOn (fun t ↦ bsSmile (ssviParams (θ t) (φ (θ t)) ρ) K) (Ioi 0)) ↔
      MonotoneOn θ (Ioi 0) ∧ SSVICalendarCondition φ ρ := by
  have hθ0 (t : ℝ) (ht : 0 < t) : 0 < θ t := hθ.subset (mem_image_of_mem θ ht)
  have heq (t : ℝ) (ht : 0 < t) (k : ℝ) := ssviVariance_eq_variance (θ := θ t)
    (hpos _ (hθ0 t ht)) hρ.le k
  rw [bsSmile_calendar_free_iff _ fun t ht k ↦ ?_, ← ssvi_calendar_free_iff hφ hpos hρ.le hθ]
  · exact forall_congr' fun k ↦ ⟨fun h ↦ h.congr fun t ht ↦ heq t ht k,
      fun h ↦ h.congr fun t ht ↦ (heq t ht k).symm⟩
  · rw [heq t ht]
    exact (mul_pos (hθ0 t ht) (sub_pos.2 hρ)).trans_le
      (ssviVariance_min (hθ0 t ht).le (hpos _ (hθ0 t ht)) hρ.le k)

/-- **A market priced off an SSVI surface satisfies the conditions of Theorem 4.1.** In a market
with unit numéraire that `Q` prices up to every horizon, let `F > 0`. If at every strike `K > 0` and
maturity `T > 0` the call is worth its zero-rate Black–Scholes price at forward `F` and the
surface's total variance, with `|ρ| < 1`, then `θ` is non-decreasing on `(0, ∞)` and
`SSVICalendarCondition φ ρ` holds: calls on the asset, a `Q`-martingale, do not lose value with
maturity.

On paper a whole surface can meet the hypotheses on `θ`, `φ` and `ρ` and be free of static
arbitrage: take `θ_t = t`, `|ρ| < 1` and Gatheral and Jacquier's `φ(θ) = η/(θ^γ(1 + θ)^(1 − γ))`,
their (4.5), with `0 < γ ≤ 1/2`, `η > 0` and `η(1 + |ρ|) ≤ 2`. Neither that nor a market with these
call prices is formalised here. -/
theorem ssvi_calendar_of_isPricingMeasure {Ω : Type*} {mΩ : MeasurableSpace Ω} {M : Market Unit Ω}
    {Q : Measure Ω} {θ φ : ℝ → ℝ} {ρ F : ℝ} (hφ : DifferentiableOn ℝ φ (Ioi 0))
    (hpos : ∀ ϑ, 0 < ϑ → 0 < φ ϑ) (hρ : ρ ^ 2 < 1) (hθ : θ '' Ioi 0 = Ioi 0)
    (hN : M.IsMoneyMarket 0) (hQ : ∀ T, M.IsPricingMeasure T Q) (hF : 0 < F)
    (hprice : ∀ K, 0 < K → ∀ T : ℝ≥0, 0 < T → M.price Q (Contracts.europeanCall K T) =
      totalVarianceCall K F (ssviVariance (θ T) (φ (θ T)) ρ (Real.log (K / F)))) :
    MonotoneOn θ (Ioi 0) ∧ SSVICalendarCondition φ ρ := by
  have hθ0 (t : ℝ) (ht : 0 < t) : 0 < θ t := hθ.subset (mem_image_of_mem θ ht)
  rw [← ssvi_calendar_free_iff hφ hpos hρ.le hθ]
  refine (calendar_free_iff hF (fun k t ↦ ssviVariance (θ t) (φ (θ t)) ρ k) fun k t ht ↦
    (mul_pos (hθ0 t ht) (sub_pos.2 hρ)).trans_le
      (ssviVariance_min (hθ0 t ht).le (hpos _ (hθ0 t ht)) hρ.le k)).1 fun K hK a ha b hb hab ↦ ?_
  lift a to ℝ≥0 using (mem_Ioi.1 ha).le
  lift b to ℝ≥0 using (mem_Ioi.1 hb).le
  have hab' : a ≤ b := hab
  have := (hQ b).isProb
  have hJ := integral_posPart_sub_mono_of_martingale ((hQ b).martingale ()) K hab'
  simp only [← hprice K hK a (by simpa using ha), ← hprice K hK b (by simpa using hb),
    Market.price_europeanCall_of_numeraire_exp hN]
  simpa [posPart_def, Market.deflated, hN.numeraire_eq, min_eq_left hab'] using hJ

end SVI
end MathFinLib
