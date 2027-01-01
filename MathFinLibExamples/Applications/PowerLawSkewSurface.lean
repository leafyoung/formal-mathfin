/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib

/-!
# How fast may a power-law skew decay on an SSVI surface?

An SSVI surface has flat at-the-money variance rate `v > 0`, so `θ_t = v t`, and the power-law
skew-scale `φ(θ) = η θ^(−γ)` with `η > 0`, Gatheral and Jacquier's Example 4.2. Which exponents `γ`
are free of calendar arbitrage?

For `|ρ| < 1`, exactly `1 − (1 + √(1 − ρ²))/ρ² ≤ γ ≤ 1`, with no lower limit when `ρ = 0`
(`calls_monotone_iff`). The paper takes `0 < γ < 1`, which lies inside the range for every `|ρ| < 1`
(`calls_monotone`). For `γ > 1` some call of longer maturity is cheaper than one of shorter maturity
at the same strike (`exists_negative_calendar_spread`); there `θφ(θ)` has an infinite limit at `0`,
which the paper's class of `φ` excludes. The scale `η` and the rate `v` play no part.

Calendar-free is not arbitrage-free. For `γ < 1`, `θφ(θ) = ηθ^(1 − γ)` is unbounded, so the bound
`θφ(θ)(1 + |ρ|) ≤ 4` that freedom from butterfly arbitrage requires (Gatheral and Jacquier,
Lemma 4.2) fails at long maturities, and no market prices the whole surface; their Remark 4.4 allows
such a surface only up to some maximum expiry. This paragraph is not formalised here.

**Inputs.** The variance rate `v`, the scale `η`, the exponent `γ` and the correlation `ρ`,
with `ρ² < 1`.

**Assumed.** Calls are zero-rate Black–Scholes prices at forward one and the surface's total
variance. Only calendar arbitrage is examined: butterfly arbitrage within one maturity is a separate
question, and no model realising the surface is constructed.

## Main definitions

* `callPrice`: the call of a given strike and maturity on the surface.

## Main results

* `calls_monotone_iff`: the calendar-free range of exponents.
* `calls_monotone`: every `γ` in `[0, 1]` is in the range, for every `ρ² < 1`.
* `exists_negative_calendar_spread`: above `γ = 1` a calendar spread has a negative price.

The library supplies `SVI.bsSmile_ssvi_calendar_free_iff`.

## References

* [Gatheral and Jacquier, *Arbitrage-free SVI volatility surfaces*][GatheralJacquier2014], §4,
  Theorem 4.1, Example 4.2, Lemma 4.2 and Remark 4.4

## Tags

SSVI, power-law skew, calendar spread arbitrage, implied volatility, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.Examples.PowerLawSkewSurface

open MathFinLib.SVI Set

/-- The call of strike `K` and maturity `t` at forward one on the SSVI surface with at-the-money
total variance `v t` and skew-scale `η θ^(−γ)`. -/
noncomputable def callPrice (v η γ ρ K t : ℝ) : ℝ :=
  bsSmile (ssviParams (v * t) (η * (v * t) ^ (-γ)) ρ) K

private theorem hasDerivAt_mul_powerLaw (η γ : ℝ) {ϑ : ℝ} (hϑ : 0 < ϑ) :
    HasDerivAt (fun u ↦ u * (η * u ^ (-γ))) ((1 - γ) * (η * ϑ ^ (-γ))) ϑ := by
  refine ((hasDerivAt_id ϑ).mul
    ((Real.hasDerivAt_rpow_const (.inl hϑ.ne')).const_mul η)).congr_deriv ?_
  have : ϑ ^ (-γ) = ϑ * ϑ ^ (-γ - 1) := by
    rw [Real.rpow_sub_one hϑ.ne', mul_div_cancel₀ _ hϑ.ne']
  simp only [id_eq]
  rw [this]
  ring

/-- **The calendar-free range of exponents.** For `ρ² < 1`, every call gains value with
maturity exactly when `γ ≤ 1` and, for `ρ ≠ 0`, `1 − γ ≤ (1 + √(1 − ρ²))/ρ²`. -/
theorem calls_monotone_iff {v η γ ρ : ℝ} (hv : 0 < v) (hη : 0 < η) (hρ : ρ ^ 2 < 1) :
    (∀ K, 0 < K → MonotoneOn (callPrice v η γ ρ K) (Ioi 0)) ↔
      γ ≤ 1 ∧ (ρ ≠ 0 → 1 - γ ≤ 1 / ρ ^ 2 * (1 + Real.sqrt (1 - ρ ^ 2))) := by
  have hpos (ϑ : ℝ) (hϑ : 0 < ϑ) : 0 < η * ϑ ^ (-γ) := mul_pos hη (Real.rpow_pos_of_pos hϑ _)
  have hθ : (fun t ↦ v * t) '' Ioi 0 = Ioi 0 := by
    simpa using image_mul_left_Ioi hv (0 : ℝ)
  have hcond : SSVICalendarCondition (fun ϑ ↦ η * ϑ ^ (-γ)) ρ ↔
      γ ≤ 1 ∧ (ρ ≠ 0 → 1 - γ ≤ 1 / ρ ^ 2 * (1 + Real.sqrt (1 - ρ ^ 2))) := by
    have hat (ϑ : ℝ) (hϑ : 0 < ϑ) :
        (0 ≤ deriv (fun u ↦ u * (η * u ^ (-γ))) ϑ ↔ γ ≤ 1) ∧
        (deriv (fun u ↦ u * (η * u ^ (-γ))) ϑ ≤
          1 / ρ ^ 2 * (1 + Real.sqrt (1 - ρ ^ 2)) * (η * ϑ ^ (-γ)) ↔
            1 - γ ≤ 1 / ρ ^ 2 * (1 + Real.sqrt (1 - ρ ^ 2))) := by
      rw [(hasDerivAt_mul_powerLaw η γ hϑ).deriv, mul_nonneg_iff_of_pos_right (hpos ϑ hϑ),
        mul_le_mul_iff_left₀ (hpos ϑ hϑ), sub_nonneg]
      exact ⟨.rfl, .rfl⟩
    refine ⟨fun h ↦ ?_, fun h ϑ hϑ ↦ ?_⟩
    · exact ⟨(hat 1 one_pos).1.1 (h 1 one_pos).1,
        fun h0 ↦ (hat 1 one_pos).2.1 ((h 1 one_pos).2 h0)⟩
    · exact ⟨(hat ϑ hϑ).1.2 h.1, fun h0 ↦ (hat ϑ hϑ).2.2 (h.2 h0)⟩
  rw [← hcond]
  refine (bsSmile_ssvi_calendar_free_iff (θ := fun t ↦ v * t) (φ := fun ϑ ↦ η * ϑ ^ (-γ))
    (fun ϑ hϑ ↦ ?_) hpos hρ hθ).trans
    (and_iff_right fun _ _ _ _ hab ↦ mul_le_mul_of_nonneg_left hab hv.le)
  exact ((Real.hasDerivAt_rpow_const (.inl (ne_of_gt hϑ))).const_mul
    η).differentiableAt.differentiableWithinAt

/-- **Every exponent in `[0, 1]` is calendar-free, for every correlation `ρ² < 1`**, since
`(1 + √(1 − ρ²))/ρ² ≥ 1`. -/
theorem calls_monotone {v η γ ρ : ℝ} (hv : 0 < v) (hη : 0 < η) (hρ : ρ ^ 2 < 1) (h0 : 0 ≤ γ)
    (h1 : γ ≤ 1) {K : ℝ} (hK : 0 < K) : MonotoneOn (callPrice v η γ ρ K) (Ioi 0) := by
  refine (calls_monotone_iff hv hη hρ).2 ⟨h1, fun hρ0 ↦ ?_⟩ K hK
  have hinv : 1 ≤ 1 / ρ ^ 2 := (one_le_div (by positivity)).2 hρ.le
  nlinarith [Real.sqrt_nonneg (1 - ρ ^ 2)]

/-- Above `γ = 1` some calendar spread, long the later call and short the earlier one at one strike,
has a negative price. -/
theorem exists_negative_calendar_spread {v η γ ρ : ℝ} (hv : 0 < v) (hη : 0 < η) (hρ : ρ ^ 2 < 1)
    (hγ : 1 < γ) :
    ∃ K s t : ℝ, 0 < K ∧ 0 < s ∧ s < t ∧ callPrice v η γ ρ K t - callPrice v η γ ρ K s < 0 := by
  by_contra! hcon
  refine hγ.not_ge ((calls_monotone_iff hv hη hρ).1 fun K hK s hs t _ hst ↦ ?_).1
  rcases hst.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact sub_nonneg.1 (hcon K s t hK hs hlt)

end MathFinLib.Examples.PowerLawSkewSurface
