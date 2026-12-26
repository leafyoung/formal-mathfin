/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFin.Models.ModelFree.SVI.TailCondition
public import MathFin.Models.ModelFree.MarketCallPrice

/-!
# SSVI slices are raw SVI slices

The surface SVI (SSVI) parametrisation writes the total implied variance at log-moneyness `k` of
a slice with at-the-money total variance `θ` as

  `w(k) = (θ/2) · (1 + ρ φ k + √((φ k + ρ)² + 1 − ρ²))`,

where `φ = φ(θ)` is the surface's skew-scale function evaluated at the slice. For `φ > 0` and
`ρ² ≤ 1` this is the raw SVI variance (`SVI.variance`) at the parameters read off `(θ, φ, ρ)`:

  `a = θ(1 − ρ²)/2`, `b = θφ/2`, `ρ`, `m = −ρ/φ`, `σ = √(1 − ρ²)/φ`.

So every result proved for raw SVI slices applies to an SSVI slice by instantiation; the tail
condition is one example (`tendsto_bsSmile_ssviParams_zero_iff`). This file is the slice-wise
statement: the surface (the dependence of `φ` on `θ`) and its calendar-spread conditions are not
formalised.

## Main definitions

* `ssviVariance`: the SSVI total variance of one slice.
* `ssviParams`: the raw SVI parameters of that slice.

## Main results

* `ssviVariance_eq_variance`: for `φ > 0` and `ρ² ≤ 1`, `variance (ssviParams θ φ ρ) k` is
  `ssviVariance θ φ ρ k`.
* `tendsto_bsSmile_ssviParams_zero_iff`: for `θ ≥ 0`, `φ > 0`, `ρ² ≤ 1` and positive variance,
  the SSVI-smiled call tends to `0` at large strikes iff `θ φ (1 + ρ) < 4`.
* `ssvi_tail_of_isPricingMeasure`: a pricing measure whose normalised calls are the SSVI-smiled
  call forces `θ φ (1 + ρ) < 4`.

## References

* [Gatheral and Jacquier, *Arbitrage-free SVI volatility surfaces*][GatheralJacquier2014], §4

## Tags

SSVI, surface SVI, implied variance, volatility surface, raw SVI, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFin
namespace SVI

open Filter Topology Set
open scoped NNReal

/-- The SSVI total variance of the slice with at-the-money variance `θ`, skew-scale `φ` and
correlation `ρ`, at log-moneyness `k`. -/
noncomputable def ssviVariance (θ φ ρ k : ℝ) : ℝ :=
  θ / 2 * (1 + ρ * φ * k + Real.sqrt ((φ * k + ρ) ^ 2 + 1 - ρ ^ 2))

/-- The raw SVI parameters of an SSVI slice: `a = θ(1 − ρ²)/2`, `b = θφ/2`, `ρ`, `m = −ρ/φ`,
`σ = √(1 − ρ²)/φ`. -/
noncomputable def ssviParams (θ φ ρ : ℝ) : Params where
  a := θ * (1 - ρ ^ 2) / 2
  b := θ * φ / 2
  rho := ρ
  m := -ρ / φ
  sigma := Real.sqrt (1 - ρ ^ 2) / φ

/-- **An SSVI slice is a raw SVI slice**: for `φ > 0` and `ρ² ≤ 1`, the SSVI variance is the raw
SVI variance at `ssviParams θ φ ρ`. The square root is `φ` times the raw one, since
`(φk + ρ)² + 1 − ρ² = φ²((k − m)² + σ²)`. -/
theorem ssviVariance_eq_variance {θ φ ρ : ℝ} (hφ : 0 < φ) (hρ : ρ ^ 2 ≤ 1) (k : ℝ) :
    variance (ssviParams θ φ ρ) k = ssviVariance θ φ ρ k := by
  have hσ : (Real.sqrt (1 - ρ ^ 2) / φ) ^ 2 = (1 - ρ ^ 2) / φ ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by linarith)]
  have hφm : φ * (-ρ / φ) = -ρ := mul_div_cancel₀ _ hφ.ne'
  have hφ0 := hφ.ne'
  have hrad : (φ * k + ρ) ^ 2 + 1 - ρ ^ 2
      = φ ^ 2 * ((k - -ρ / φ) ^ 2 + (Real.sqrt (1 - ρ ^ 2) / φ) ^ 2) := by
    rw [hσ]
    field_simp
    ring
  have hs : Real.sqrt ((φ * k + ρ) ^ 2 + 1 - ρ ^ 2)
      = φ * Real.sqrt ((k - -ρ / φ) ^ 2 + (Real.sqrt (1 - ρ ^ 2) / φ) ^ 2) := by
    rw [hrad, Real.sqrt_mul (sq_nonneg φ), Real.sqrt_sq hφ.le]
  simp only [variance, ssviParams, ssviVariance]
  linear_combination (-(θ * ρ) / 2) * hφm + (-θ / 2) * hs

/-- **The SSVI tail condition**: for `θ ≥ 0`, `φ > 0`, `ρ² ≤ 1` and positive variance everywhere,
the SSVI-smiled call tends to `0` at large strikes iff `θ φ (1 + ρ) < 4`. The instance of
`tendsto_bsSmile_zero_iff` at `b = θφ/2`. -/
theorem tendsto_bsSmile_ssviParams_zero_iff {θ φ ρ : ℝ} (hθ : 0 ≤ θ) (hφ : 0 < φ)
    (hρ : ρ ^ 2 ≤ 1) (hw : ∀ k : ℝ, 0 < ssviVariance θ φ ρ k) :
    Tendsto (bsSmile (ssviParams θ φ ρ)) atTop (𝓝 0) ↔ θ * φ * (1 + ρ) < 4 := by
  have hw' (k : ℝ) : 0 < variance (ssviParams θ φ ρ) k := by
    rw [ssviVariance_eq_variance hφ hρ]; exact hw k
  rw [tendsto_bsSmile_zero_iff _ (by simp only [ssviParams]; positivity) hw']
  simp only [ssviParams]
  constructor <;> intro h <;> linarith

/-- **A market that prices an SSVI slice satisfies the tail condition.** In a market with unit
numéraire and a positive asset, priced at `T` by `Q`, if the calls at the strikes `k F`, in units
of the forward `F`, have the SSVI-smiled Black price at every `k > 0` (with `θ ≥ 0`, `φ > 0`,
`ρ² ≤ 1` and positive variance), then `θ φ (1 + ρ) < 4`: the market's normalised calls vanish at
large strikes (`Market.IsPricingMeasure.isNormalizedCallPrice`), so the smiled call does, and
`tendsto_bsSmile_ssviParams_zero_iff` turns that into the condition. -/
theorem ssvi_tail_of_isPricingMeasure {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {M : Market Unit Ω} {T : ℝ≥0} {Q : MeasureTheory.Measure Ω} {θ φ ρ : ℝ} (hθ : 0 ≤ θ)
    (hφ : 0 < φ) (hρ : ρ ^ 2 ≤ 1) (hw : ∀ k : ℝ, 0 < ssviVariance θ φ ρ k)
    (hQ : M.IsPricingMeasure T Q) (hN : ∀ t ω, M.numeraire t ω = 1)
    (hpos : ∀ ω, 0 < M.asset () T ω) {F : ℝ} (hF : F = M.price Q (.pay T (.obs () T)))
    (hsmile : ∀ k > 0,
      M.price Q (Contracts.europeanCall (k * F) T) / F = bsSmile (ssviParams θ φ ρ) k) :
    θ * φ * (1 + ρ) < 4 :=
  (tendsto_bsSmile_ssviParams_zero_iff hθ hφ hρ hw).1
    ((hQ.isNormalizedCallPrice hN hpos hF).of_eqOn fun j hj ↦ hsmile j hj).tendsto_zero

/-! ### The surface and its calendar condition -/

/-- The θ-conditions of the calendar theorem on the skew-scale function `φ` and the correlation
`ρ`. The paper takes `φ` smooth and positive on `θ > 0` and requires, at every `θ > 0`,
`0 ≤ ∂_θ(θφ(θ))` and `∂_θ(θφ(θ)) ≤ (1/ρ²)(1 + √(1 − ρ²))φ(θ)`. As printed, the upper bound is
infinite when `ρ = 0`; in Lean's total division it is gated on `ρ ≠ 0`. -/
def ssviCalendarCondition (φ : ℝ → ℝ) (ρ : ℝ) : Prop :=
  DifferentiableOn ℝ φ (Ioi 0) ∧ (∀ θ : ℝ, 0 < θ → 0 < φ θ) ∧
    ∀ θ : ℝ, 0 < θ → 0 ≤ deriv (fun ζ ↦ ζ * φ ζ) θ ∧
      ρ ≠ 0 → deriv (fun ζ ↦ ζ * φ ζ) θ ≤ (1 + Real.sqrt (1 - ρ ^ 2)) / ρ ^ 2 * φ θ

/-- `ψ₀(x, ρ) = 1 + (1 + ρx)/√(x² + 2ρx + 1)`, the first function of the proof of the
calendar theorem. -/
private noncomputable def ssviPsi0 (x ρ : ℝ) : ℝ :=
  1 + (1 + ρ * x) / Real.sqrt (x ^ 2 + 2 * ρ * x + 1)

/-- `ψ₁(x, ρ) = x((x + ρ)/√(x² + 2ρx + 1) + ρ)`, the second function of the proof of the
calendar theorem. -/
private noncomputable def ssviPsi1 (x ρ : ℝ) : ℝ :=
  x * ((x + ρ) / Real.sqrt (x ^ 2 + 2 * ρ * x + 1) + ρ)

/-- `ψ₀ ≥ 0` for `|ρ| < 1`: after multiplying by the positive square root, the numerator is
`√(x² + 2ρx + 1) + 1 + ρx`, and `√(x² + 2ρx + 1) ≥ |1 + ρx|` because the squared comparison
reads `x²(1 − ρ²) ≥ 0`. -/
private theorem ssviPsi0_nonneg {x ρ : ℝ} (habs : |ρ| < 1) : 0 ≤ ssviPsi0 x ρ := by
  rcases abs_lt.mp habs with ⟨h1, h2⟩
  have hρ2 : ρ ^ 2 < 1 := by nlinarith
  have hrad : 0 < x ^ 2 + 2 * ρ * x + 1 := by nlinarith [sq_nonneg (x + ρ), hρ2]
  have hR0 : 0 < Real.sqrt (x ^ 2 + 2 * ρ * x + 1) := Real.sqrt_pos.mpr hrad
  have hnum : 0 ≤ Real.sqrt (x ^ 2 + 2 * ρ * x + 1) + (1 + ρ * x) := by
    by_cases hx : 0 ≤ 1 + ρ * x
    · have := sq_nonneg (Real.sqrt (x ^ 2 + 2 * ρ * x + 1))
      linarith
    · have hsq : (1 + ρ * x) ^ 2 ≤ x ^ 2 + 2 * ρ * x + 1 := by
        have hexp : (1 + ρ * x) ^ 2 = 1 + 2 * (ρ * x) + ρ ^ 2 * x ^ 2 := by ring
        have hkey : ρ ^ 2 * x ^ 2 ≤ x ^ 2 :=
          le_trans (mul_le_mul_of_nonneg_right hρ2.le (sq_nonneg x)) (by rw [one_mul])
        rw [hexp]
        linarith
      have hle : |1 + ρ * x| ≤ Real.sqrt (x ^ 2 + 2 * ρ * x + 1) := by
        have hs : Real.sqrt ((1 + ρ * x) ^ 2) ≤ Real.sqrt (x ^ 2 + 2 * ρ * x + 1) :=
          Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq_eq_abs] at hs
      linarith [abs_le.mp hle]
  rw [ssviPsi0]
  have hform : (Real.sqrt (x ^ 2 + 2 * ρ * x + 1) + (1 + ρ * x))
      / Real.sqrt (x ^ 2 + 2 * ρ * x + 1)
        = 1 + (1 + ρ * x) / Real.sqrt (x ^ 2 + 2 * ρ * x + 1) := by
    rw [add_div, div_self hR0.ne']
  rw [← hform]
  exact div_nonneg hnum hR0.le

/-- The endpoint of the proof of the calendar theorem: with `γ` at its largest value
`(1 + √(1 − ρ²))/ρ²`, the combination `ψ₀ + γψ₁` is still nonnegative. The paper's proof takes
an infimum attained at `x = −ρ`; the algebra here: with `R = √(x² + 2ρx + 1)` and
`s = √(1 − ρ²)`, `R(ρ²ψ₀ + (1 + s)ψ₁) = P + QR` where `P = ρ²(1 + ρx) + (1 + s)x(x + ρ)` and
`Q = ρ² + (1 + s)ρx`; `P` is an explicit square plus `ρ²s²(3 − s)/4 ≥ 0`, and
`P² − Q²R² = (1 + s)²s²x²(x + ρ)² ≥ 0`, so `P ≥ |Q|R`. -/
private theorem ssviPsi_endpoint_nonneg {x ρ : ℝ} (hρ2 : ρ ^ 2 < 1) (hρ0 : ρ ≠ 0) :
    0 ≤ ssviPsi0 x ρ + (1 + Real.sqrt (1 - ρ ^ 2)) / ρ ^ 2 * ssviPsi1 x ρ := by
  have hs0 : 0 < Real.sqrt (1 - ρ ^ 2) := Real.sqrt_pos.mpr (by linarith)
  have hle1 : Real.sqrt (1 - ρ ^ 2) ≤ 1 := Real.sqrt_le_one.mpr (by linarith [sq_nonneg ρ])
  have hρ2' : 0 < 1 - ρ ^ 2 := by linarith
  have hrad : 0 < x ^ 2 + 2 * ρ * x + 1 := by nlinarith [sq_nonneg (x + ρ), hρ2']
  have hR0 : 0 < Real.sqrt (x ^ 2 + 2 * ρ * x + 1) := Real.sqrt_pos.mpr hrad
  have hρ20 : 0 < ρ ^ 2 := by
    rw [← sq_abs ρ]
    exact pow_pos (abs_pos.mpr hρ0) 2
  set s : ℝ := Real.sqrt (1 - ρ ^ 2) with hsdef
  set R : ℝ := Real.sqrt (x ^ 2 + 2 * ρ * x + 1) with hRdef
  have hs2 : s ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt (by linarith)
  set P : ℝ := ρ ^ 2 * (1 + ρ * x) + (1 + s) * x * (x + ρ) with hPdef
  set Q : ℝ := ρ ^ 2 + (1 + s) * ρ * x with hQdef
  have h1 : R * ssviPsi0 x ρ = R + (1 + ρ * x) := by
    rw [ssviPsi0, ← hRdef, mul_add, mul_one, ← mul_div_assoc, mul_comm R (1 + ρ * x),
      mul_div_cancel_right₀ _ hR0.ne']
  have h2 : R * ssviPsi1 x ρ = x * (x + ρ) + ρ * x * R := by
    rw [ssviPsi1, ← hRdef, mul_left_comm, mul_add, mul_add, ← mul_div_assoc,
      mul_comm R (x + ρ), mul_div_cancel_right₀ _ hR0.ne']
    ring
  have hsplit : ρ ^ 2 * R * ssviPsi0 x ρ + (1 + s) * R * ssviPsi1 x ρ = P + Q * R := by
    rw [hQdef, hPdef, mul_add]
    linear_combination ρ ^ 2 * h1 + (1 + s) * h2
  have hP : 0 ≤ P := by
    have h4 : 4 * (1 + s) * P
        = (2 * (1 + s) * x + ρ * (1 + s + ρ ^ 2)) ^ 2 + (1 + s) * ρ ^ 2 * (1 - ρ ^ 2) * (3 - s) := by
      rw [hPdef]
      ring_nf
      rw [hs2]
      ring
    have hnum : 0 ≤ (2 * (1 + s) * x + ρ * (1 + s + ρ ^ 2)) ^ 2
        + (1 + s) * ρ ^ 2 * (1 - ρ ^ 2) * (3 - s) := by
      refine add_nonneg (sq_nonneg _)
        (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hρ20.le) hρ2'.le) (by linarith))
    have hc4 : (4:ℝ) * (1 + s) ≠ 0 := mul_ne_zero (by norm_num) (by linarith)
    calc P = 4 * (1 + s) * P / (4 * (1 + s)) := (mul_div_cancel_left₀ P hc4).symm
      _ = ((2 * (1 + s) * x + ρ * (1 + s + ρ ^ 2)) ^ 2
            + (1 + s) * ρ ^ 2 * (1 - ρ ^ 2) * (3 - s)) / (4 * (1 + s)) := by rw [h4]
      _ ≥ 0 := div_nonneg hnum (by linarith)
  have hPP : Q ^ 2 * R ^ 2 ≤ P ^ 2 := by
    have hId : P ^ 2 - Q ^ 2 * R ^ 2 = (1 + s) ^ 2 * (1 - ρ ^ 2) * x ^ 2 * (x + ρ) ^ 2 := by
      rw [hPdef, hQdef, hRdef, Real.sq_sqrt hrad.le]
      ring_nf
      rw [hs2]
      ring
    have hsq : 0 ≤ (1 + s) ^ 2 * (1 - ρ ^ 2) * x ^ 2 * (x + ρ) ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hρ2'.le) (sq_nonneg _)) (sq_nonneg _)
    linarith [hId, hsq]
  have hQR : |Q * R| ≤ P := by
    refine nonneg_le_nonneg_of_sq_le_sq hP ?_
    have h2' : |Q * R| * |Q * R| = Q ^ 2 * R ^ 2 := by
      rw [← pow_two, sq_abs (Q * R)]
      ring
    rw [h2', ← pow_two]
    exact hPP
  have hsum : 0 ≤ P + Q * R := by
    rcases le_or_gt 0 (Q * R) with h | h
    · exact add_nonneg hP (by linarith)
    · linarith [abs_le.mp hQR]
  have hfac : ρ ^ 2 * R * ssviPsi0 x ρ + (1 + s) * R * ssviPsi1 x ρ
      = R * (ρ ^ 2 * ssviPsi0 x ρ + (1 + s) * ssviPsi1 x ρ) := by ring
  rw [← hsplit, hfac] at hsum
  have hT : 0 ≤ ρ ^ 2 * ssviPsi0 x ρ + (1 + s) * ssviPsi1 x ρ :=
    nonneg_of_mul_nonneg_right hsum hR0
  have hTrho : ssviPsi0 x ρ + (1 + s) / ρ ^ 2 * ssviPsi1 x ρ
      = (ρ ^ 2 * ssviPsi0 x ρ + (1 + s) * ssviPsi1 x ρ) / ρ ^ 2 := by
    conv_rhs => rw [add_div, mul_div_cancel_left₀ _ hρ20.ne', ← div_mul_eq_mul_div]
  rw [hTrho]
  exact div_nonneg hT hρ20.le

/-- The θ-derivative of the SSVI slice: for `φ` differentiable at `θ` and `|ρ| < 1`, the
derivative is `(1 + ρ·φ(θ)k + R + θ·φ'(θ)·k·(ρ + (φ(θ)k + ρ)/R))/2`, with the radicand
`≥ 1 − ρ² > 0` so `√` is differentiable there. -/
private theorem hasDerivAt_ssviVariance_theta {φ : ℝ → ℝ} {ρ k θ : ℝ} (hφ : DifferentiableAt ℝ φ θ)
    (habs : |ρ| < 1) :
    HasDerivAt (fun θ ↦ ssviVariance θ (φ θ) ρ k)
      ((1 / 2) * (1 + ρ * φ θ * k + Real.sqrt ((φ θ * k + ρ) * (φ θ * k + ρ) + (1 - ρ ^ 2)))
        + θ / 2 * (ρ * (deriv φ θ * k)
          + ((deriv φ θ * k) * (φ θ * k + ρ) + (φ θ * k + ρ) * (deriv φ θ * k))
            / (2 * Real.sqrt ((φ θ * k + ρ) * (φ θ * k + ρ) + (1 - ρ ^ 2))))) θ := by
  rcases abs_lt.mp habs with ⟨h1, h2⟩
  have hρ2 : ρ ^ 2 < 1 := by nlinarith
  have hφd := hφ.hasDerivAt
  have hφk : HasDerivAt (fun θ ↦ φ θ * k) (deriv φ θ * k) θ := hφd.mul_const k
  have hu : HasDerivAt (fun θ ↦ φ θ * k + ρ) (deriv φ θ * k) θ := hφk.add_const ρ
  have hr : HasDerivAt (fun θ ↦ (φ θ * k + ρ) * (φ θ * k + ρ))
      ((deriv φ θ * k) * (φ θ * k + ρ) + (φ θ * k + ρ) * (deriv φ θ * k)) θ := hu.mul hu
  have hrad : (φ θ * k + ρ) * (φ θ * k + ρ) + (1 - ρ ^ 2) ≠ 0 := by
    have := mul_self_nonneg (φ θ * k + ρ)
    linarith
  exact ((hasDerivAt_id θ).div_const 2).mul
    (((hasDerivAt_const (1:ℝ) θ).add ((hasDerivAt_const ρ θ).mul hφk)).add (hr.sqrt hrad))

/-- **The θ-conditions make the slice non-decreasing in the total variance** (the
`∂_θ w ≥ 0` step of the proof of the calendar theorem): for `|ρ| < 1` and `φ` satisfying the
θ-conditions, the SSVI slice at log-moneyness `k` is non-decreasing in `θ` on `θ > 0`. At
`ρ = 0` the printed upper bound is infinite and only `0 ≤ ∂_θ(θφ(θ))` is used. -/
theorem monotoneOn_ssviVariance_theta {φ : ℝ → ℝ} {ρ : ℝ} (habs : |ρ| < 1)
    (hcond : ssviCalendarCondition φ ρ) (k : ℝ) :
    MonotoneOn (fun θ ↦ ssviVariance θ (φ θ) ρ k) (Ioi 0) := by
  have hρ2 : ρ ^ 2 < 1 := by
    rcases abs_lt.mp habs with ⟨h1, h2⟩
    nlinarith
  have hd : ∀ θ : ℝ, 0 < θ → 0 ≤ deriv (fun θ ↦ ssviVariance θ (φ θ) ρ k) θ := by
    intro θ hθ
    have hφp : 0 < φ θ := hcond.2.1 θ hθ
    have hφd : DifferentiableAt ℝ φ θ :=
      (hcond.1 θ (mem_Ioi.mpr hθ)).differentiableAt (Ioi_mem_nhds hθ)
    have hGprod : deriv (fun ζ ↦ ζ * φ ζ) θ = φ θ + θ * deriv φ θ := by
      rw [deriv_mul (show DifferentiableAt ℝ (fun ζ ↦ ζ) θ from differentiableAt_id) hφd,
        deriv_id]
      simp only [one_mul]
      ring
    have hrad0 : 0 ≤ (φ θ * k) ^ 2 + 2 * ρ * (φ θ * k) + 1 := by
      have := sq_nonneg (φ θ * k + ρ)
      linarith
    have hrad0' : 0 ≤ (φ θ * k + ρ) * (φ θ * k + ρ) + (1 - ρ ^ 2) := by
      have := sq_nonneg (φ θ * k + ρ)
      linarith
    set R : ℝ := Real.sqrt ((φ θ * k) ^ 2 + 2 * ρ * (φ θ * k) + 1) with hRdef
    have hR0' : 0 < R := Real.sqrt_pos.mpr (by nlinarith [sq_nonneg (φ θ * k + ρ), hρ2])
    have hR2 : R ^ 2 = (φ θ * k) ^ 2 + 2 * ρ * (φ θ * k) + 1 := Real.sq_sqrt hrad0
    have hRstar : Real.sqrt ((φ θ * k + ρ) * (φ θ * k + ρ) + (1 - ρ ^ 2)) = R := by
      rw [hRdef]
      congr 1
      ring
    have h2eq : 2 * (ssviPsi0 (φ θ * k) ρ
        + deriv (fun ζ ↦ ζ * φ ζ) θ / φ θ * ssviPsi1 (φ θ * k) ρ)
        = (1 / 2) * (1 + ρ * φ θ * k
            + Real.sqrt ((φ θ * k + ρ) * (φ θ * k + ρ) + (1 - ρ ^ 2)))
          + θ / 2 * (ρ * (deriv φ θ * k)
            + ((deriv φ θ * k) * (φ θ * k + ρ) + (φ θ * k + ρ) * (deriv φ θ * k))
              / (2 * Real.sqrt ((φ θ * k + ρ) * (φ θ * k + ρ) + (1 - ρ ^ 2)))) := by
      rw [ssviPsi0, ssviPsi1, hGprod, hRstar]
      field_simp [hφp.ne', hR0'.ne']
      ring_nf
      rw [hR2]
      ring
    have hpos : 0 ≤ φ θ * ssviPsi0 (φ θ * k) ρ
        + deriv (fun ζ ↦ ζ * φ ζ) θ * ssviPsi1 (φ θ * k) ρ := by
      have hG := hcond.2.2 θ hθ
      by_cases hρ0 : ρ = 0
      · subst hρ0
        have hpsi1 : 0 ≤ ssviPsi1 (φ θ * k) 0 := by
          rw [ssviPsi1]
          have hform : φ θ * k * ((φ θ * k + 0) / Real.sqrt ((φ θ * k) ^ 2 + 2 * 0 * (φ θ * k) + 1)
              + 0) = (φ θ * k) ^ 2 / Real.sqrt ((φ θ * k) ^ 2 + 2 * 0 * (φ θ * k) + 1) := by
            field_simp [show Real.sqrt ((φ θ * k) ^ 2 + 2 * 0 * (φ θ * k) + 1) ≠ 0 from by
              positivity]
            ring
          rw [hform]
          exact div_nonneg (sq_nonneg _) (by positivity)
        exact add_nonneg (mul_nonneg hφp.le (ssviPsi0_nonneg habs)) (mul_nonneg hG.1 hpsi1)
      · have hpsi0 : 0 ≤ ssviPsi0 (φ θ * k) ρ := ssviPsi0_nonneg habs
        by_cases hpsi1 : 0 ≤ ssviPsi1 (φ θ * k) ρ
        · exact add_nonneg (mul_nonneg hφp.le hpsi0) (mul_nonneg hG.1 hpsi1)
        · have hbound : deriv (fun ζ ↦ ζ * φ ζ) θ
              ≤ (1 + Real.sqrt (1 - ρ ^ 2)) / ρ ^ 2 * φ θ := hG.2 hρ0
          have hneg : ssviPsi1 (φ θ * k) ρ < 0 := by linarith
          have hstep : deriv (fun ζ ↦ ζ * φ ζ) θ * ssviPsi1 (φ θ * k) ρ
              ≤ (1 + Real.sqrt (1 - ρ ^ 2)) / ρ ^ 2 * φ θ * ssviPsi1 (φ θ * k) ρ :=
            mul_le_mul_of_nonpos_right hbound hneg.le
          have hcore : 0 ≤ ssviPsi0 (φ θ * k) ρ
              + (1 + Real.sqrt (1 - ρ ^ 2)) / ρ ^ 2 * ssviPsi1 (φ θ * k) ρ :=
            ssviPsi_endpoint_nonneg hρ2 hρ0
          have hprod : φ θ * (ssviPsi0 (φ θ * k) ρ
              + (1 + Real.sqrt (1 - ρ ^ 2)) / ρ ^ 2 * ssviPsi1 (φ θ * k) ρ)
              = φ θ * ssviPsi0 (φ θ * k) ρ
                + (1 + Real.sqrt (1 - ρ ^ 2)) / ρ ^ 2 * φ θ * ssviPsi1 (φ θ * k) ρ := by ring
          rw [hprod] at hcore
          linarith
    have hW := hasDerivAt_ssviVariance_theta hφd habs
    rw [hW.deriv, ← h2eq]
    have hpsi : 0 ≤ ssviPsi0 (φ θ * k) ρ
        + deriv (fun ζ ↦ ζ * φ ζ) θ / φ θ * ssviPsi1 (φ θ * k) ρ := by
      calc 0 ≤ (φ θ * ssviPsi0 (φ θ * k) ρ
            + deriv (fun ζ ↦ ζ * φ ζ) θ * ssviPsi1 (φ θ * k) ρ) / φ θ :=
            div_nonneg hpos hφp.le
        _ = ssviPsi0 (φ θ * k) ρ
            + deriv (fun ζ ↦ ζ * φ ζ) θ / φ θ * ssviPsi1 (φ θ * k) ρ := by
            rw [add_div, mul_div_cancel_left₀ _ hφp.ne', ← div_mul_eq_mul_div]
    exact mul_nonneg (by norm_num) hpsi
  intro a ha b hb hab
  have hDiff : ∀ θ : ℝ, 0 < θ → DifferentiableAt ℝ (fun θ ↦ ssviVariance θ (φ θ) ρ k) θ :=
    fun θ hθ =>
      (hasDerivAt_ssviVariance_theta ((hcond.1 θ (mem_Ioi.mpr hθ)).differentiableAt) habs).differentiableAt
  have hcW : ContinuousOn (fun θ ↦ ssviVariance θ (φ θ) ρ k) (Ioi 0) :=
    fun θ hθ => (hDiff θ hθ).continuousAt.continuousWithinAt
  have hdW : DifferentiableOn ℝ (fun θ ↦ ssviVariance θ (φ θ) ρ k) (Ioi 0) :=
    fun θ hθ => (hDiff θ hθ).differentiableWithinAt
  rw [interior_Ioi] at *
  exact monotoneOn_of_deriv_nonneg convex_Ioi hcW hdW hd

end SVI
end MathFin
