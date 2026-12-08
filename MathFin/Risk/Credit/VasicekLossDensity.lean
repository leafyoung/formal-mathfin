/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFin.Probability.Gaussian.NormalQuantile
public import MathFin.Risk.Credit.BernoulliMixture

/-!
# The density and the mode of the large-pool loss

In the one-factor Gaussian threshold model (`Risk/Credit/BernoulliMixture.lean`) the loss of a
very large portfolio concentrates on the conditional default probability `oneFactorPD π ρ F`,
where `F` is the standard normal systematic factor. This file proves the distributional side of
that law, the companion of the quantile side in `Risk/Credit/VasicekIRB.lean`:

* the distribution function of the loss is the Vasicek curve
  `Φ((√(1 − ρ) Φ⁻¹(x) − Φ⁻¹(π))/√ρ)` (`prob_oneFactorPD_le_eq`, Vasicek 2002 eq. (5)), and the
  probability under any law is the value of this curve (`prob_oneFactorPD_le`);
* the curve has the density printed after eq. (5) of Vasicek 2002,
  `√((1 − ρ)/ρ) · exp(−(1/(2ρ))·(√(1 − ρ) Φ⁻¹(x) − Φ⁻¹(π))² + ½·Φ⁻¹(x)²)`, as its derivative on
  `(0, 1)` (`hasDerivAt_largePoolLossCDF`, `deriv_largePoolLossCDF`);
* when `ρ < 1/2` the density peaks at `Φ(√(1 − ρ) Φ⁻¹(π)/(1 − 2ρ))`, strictly off that point —
  unimodal when `ρ < 1/2`, as Vasicek states (`deriv_largePoolLossCDF_le_at_mode`,
  `deriv_largePoolLossCDF_lt_at_mode`).

The derivative of the normal quantile `hasDerivAt_PhiInv` (`Probability/Gaussian/
NormalQuantile.lean`) is the inverse-function input the density rests on.

## Main definitions

* `largePoolLossCDF`: the distribution function of the large-pool loss, the probability that
  `oneFactorPD π ρ F` is at most `x`.
* `largePoolLossDensity`: the density of the large-pool loss, the derivative of
  `largePoolLossCDF π ρ` on `(0, 1)`.
* `largePoolLossMode`: the mode `Φ(√(1 − ρ) Φ⁻¹(π)/(1 − 2ρ))` of the density.

## Main results

* `prob_oneFactorPD_le_eq`: the Vasicek distribution function, `P[oneFactorPD π ρ F ≤ x] =
  Φ((√(1 − ρ) Φ⁻¹(x) − Φ⁻¹(π))/√ρ)` on `(0, 1)`.
* `prob_oneFactorPD_le`: the probability under any law equals `largePoolLossCDF π ρ x`.
* `hasDerivAt_largePoolLossCDF`, `deriv_largePoolLossCDF`: the loss density is the derivative of
  the distribution function on `(0, 1)`.
* `deriv_largePoolLossCDF_le_at_mode`, `deriv_largePoolLossCDF_lt_at_mode`: for `ρ < 1/2` the
  density peaks at `largePoolLossMode π ρ`, strictly off it.

## References

* [O. Vasicek, *Loan portfolio value*][Vasicek2002], eq. (4) and (5), and the density and the
  mode stated after eq. (5)
* [A. J. McNeil, R. Frey and P. Embrechts, *Quantitative Risk Management: Concepts, Techniques
  and Tools*][McNeilFreyEmbrechts], Section 11.3.2

## Tags

Vasicek loss distribution, large pool, loss density, loss mode, one-factor Gaussian model,
portfolio credit risk, MSC 91G40, MSC 60E05, JEL G28, JEL G32
-/

@[expose] public section

namespace MathFin

open MeasureTheory ProbabilityTheory Set Filter Topology

variable {π ρ : ℝ}

/-! ### The distribution function of the large-pool loss -/

/-- The **distribution function of the large-pool loss**: the probability that the conditional
default probability `oneFactorPD π ρ F` of a standard normal factor `F` is at most `x`. On
`π, ρ, x ∈ (0, 1)` this is the Vasicek loss distribution `F(x; π, ρ)` of Vasicek 2002 eq. (5),
proved in `prob_oneFactorPD_le_eq`; outside that cube the value is junk. -/
noncomputable def largePoolLossCDF (π ρ x : ℝ) : ℝ :=
  (gaussianReal 0 1).real {f | oneFactorPD π ρ f ≤ x}

/-- The event `oneFactorPD π ρ f ≤ x` is the event `f ≥ (Φ⁻¹(π) − √(1 − ρ) Φ⁻¹(x))/√ρ`:
`Φ⁻¹` unfolds the threshold model and `Φ` is strictly increasing. -/
private lemma oneFactorPD_le_iff (hρ : ρ ∈ Ioo 0 1) {x : ℝ} (hx : x ∈ Ioo 0 1) (f : ℝ) :
    oneFactorPD π ρ f ≤ x ↔ (PhiInv π - √(1 - ρ) * PhiInv x) / √ρ ≤ f := by
  have hsρ : 0 < √ρ := Real.sqrt_pos.2 hρ.1
  have hs1 : 0 < √(1 - ρ) := Real.sqrt_pos.2 (sub_pos.2 hρ.2)
  constructor
  · intro h
    rw [oneFactorPD, ← Phi_PhiInv hx, strictMono_Phi.le_iff_le,
      div_le_iff₀ hs1, mul_comm (PhiInv x) (√(1 - ρ))] at h
    rw [div_le_iff₀ hsρ, mul_comm f (√ρ)]
    linarith
  · intro h
    rw [div_le_iff₀ hsρ, mul_comm f (√ρ)] at h
    rw [oneFactorPD, ← Phi_PhiInv hx, strictMono_Phi.le_iff_le, div_le_iff₀ hs1,
      mul_comm (PhiInv x) (√(1 - ρ))]
    linarith

/-- **The Vasicek distribution function of the large-pool loss** (Vasicek 2002, eq. (5)): on
`ρ ∈ (0, 1)` and `x ∈ (0, 1)`,
`P[oneFactorPD π ρ F ≤ x] = Φ((√(1 − ρ) Φ⁻¹(x) − Φ⁻¹(π))/√ρ)`. -/
theorem prob_oneFactorPD_le_eq (hρ : ρ ∈ Ioo 0 1) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    largePoolLossCDF π ρ x = Phi ((√(1 - ρ) * PhiInv x - PhiInv π) / √ρ) := by
  have htail : ∀ y : ℝ, (gaussianReal 0 1).real (Neg.neg ⁻¹' Set.Iic (-y)) = Phi (-y) := by
    intro y
    have hmap : (gaussianReal 0 1).map Neg.neg = gaussianReal 0 1 := by
      rw [gaussianReal_map_neg, neg_zero]
    rw [← map_measureReal_apply_of_aemeasurable measurable_neg.aemeasurable measurableSet_Iic,
      hmap, ← cdf_gaussianReal_zero_one, cdf_eq_real]
  have hweq : -((PhiInv π - √(1 - ρ) * PhiInv x) / √ρ)
      = (√(1 - ρ) * PhiInv x - PhiInv π) / √ρ := by
    rw [neg_div', neg_sub]
  rw [largePoolLossCDF]
  have hz : {f | oneFactorPD π ρ f ≤ x} =
      Neg.neg ⁻¹' Set.Iic (-((PhiInv π - √(1 - ρ) * PhiInv x) / √ρ)) := by
    ext f
    have hiff := oneFactorPD_le_iff (π := π) hρ hx f
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iic]
    constructor <;> intro h
    · linarith [hiff.1 h]
    · exact hiff.mpr (by linarith)
  rw [hz, htail, hweq]

/-- The distribution function of the loss is the same probability read off any law carrying a
standard normal factor: `P[oneFactorPD π ρ F ≤ x] = largePoolLossCDF π ρ x`. -/
theorem prob_oneFactorPD_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Ω → ℝ} (hF : HasLaw F (gaussianReal 0 1) P) {x : ℝ} :
    P.real {ω | oneFactorPD π ρ (F ω) ≤ x} = largePoolLossCDF π ρ x := by
  rw [hF.measureReal_eq (measurableSet_le (measurable_oneFactorPD π ρ)
    (measurable_const : Measurable fun _ : ℝ => x))]
  rfl

/-! ### The density of the large-pool loss -/

/-- The **density of the large-pool loss**, the derivative of `largePoolLossCDF π ρ` on
`(0, 1)`: `√((1 − ρ)/ρ) · exp(−(1/(2ρ))·(√(1 − ρ) Φ⁻¹(x) − Φ⁻¹(π))² + ½·Φ⁻¹(x)²)`, the density
printed after eq. (5) of Vasicek 2002. The credit reading needs `ρ ∈ (0, 1)`; at `ρ ∉ (0, 1)`
the value is junk. -/
noncomputable def largePoolLossDensity (π ρ x : ℝ) : ℝ :=
  √((1 - ρ) / ρ) * Real.exp (-(√(1 - ρ) * PhiInv x - PhiInv π) ^ 2 / (2 * ρ) + PhiInv x ^ 2 / 2)

/-- The density's exponential form is the chain-rule value `ϕ(g(x))·g′(x)` of the distribution
function's derivative. -/
private lemma largePoolLossDensity_eq_mul (hρ : ρ ∈ Ioo 0 1) (x : ℝ) :
    largePoolLossDensity π ρ x =
      gaussianPDFReal 0 1 ((√(1 - ρ) * PhiInv x - PhiInv π) / √ρ) *
        (√(1 - ρ) * (gaussianPDFReal 0 1 (PhiInv x))⁻¹ / √ρ) := by
  have hρ1 : 0 < 1 - ρ := sub_pos.2 hρ.2
  have hpdf : ∀ z : ℝ, gaussianPDFReal 0 1 z
      = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(z ^ 2) / 2) := by
    intro z
    unfold gaussianPDFReal
    simp only [NNReal.coe_one, mul_one, sub_zero]
  have hA : ((√(1 - ρ) * PhiInv x - PhiInv π) / √ρ) ^ 2
      = (√(1 - ρ) * PhiInv x - PhiInv π) ^ 2 / ρ := by
    rw [div_pow, Real.sq_sqrt hρ.1.le]
  have hdiv : -((√(1 - ρ) * PhiInv x - PhiInv π) ^ 2 / ρ) / 2
      = -((√(1 - ρ) * PhiInv x - PhiInv π) ^ 2 / (2 * ρ)) := by
    ring
  have hneg2 : -PhiInv x ^ 2 / 2 = -(PhiInv x ^ 2 / 2) := by ring
  have hinv : ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(PhiInv x ^ 2 / 2)))⁻¹
      = Real.sqrt (2 * Real.pi) * Real.exp (PhiInv x ^ 2 / 2) := by
    rw [mul_inv_rev, inv_inv, ← Real.exp_neg, neg_neg, mul_comm]
  rw [hpdf ((√(1 - ρ) * PhiInv x - PhiInv π) / √ρ), hpdf (PhiInv x), hneg2, hinv, hA, hdiv]
  show √((1 - ρ) / ρ) * Real.exp (-(√(1 - ρ) * PhiInv x - PhiInv π) ^ 2 / (2 * ρ)
      + PhiInv x ^ 2 / 2) = _
  rw [Real.sqrt_div hρ1.le ρ, Real.exp_add]
  have hc0 : Real.sqrt (2 * Real.pi) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by positivity))
  have hsρ0 : √ρ ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hρ.1)
  field_simp

/-- **The density of the large-pool loss** is the derivative of the Vasicek distribution
function on `(0, 1)`: the chain rule at `Φ(g(x))` with the derivative `1/ϕ(Φ⁻¹ x)` of the normal
quantile (`hasDerivAt_PhiInv`). -/
theorem hasDerivAt_largePoolLossCDF (hρ : ρ ∈ Ioo 0 1) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    HasDerivAt (largePoolLossCDF π ρ) (largePoolLossDensity π ρ x) x := by
  have hEq : largePoolLossCDF π ρ =ᶠ[nhds x]
      fun y ↦ Phi ((√(1 - ρ) * PhiInv y - PhiInv π) / √ρ) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact prob_oneFactorPD_le_eq hρ hy
  have hg : HasDerivAt (fun y ↦ (√(1 - ρ) * PhiInv y - PhiInv π) / √ρ)
      (√(1 - ρ) * (gaussianPDFReal 0 1 (PhiInv x))⁻¹ / √ρ) x := by
    simpa using (((hasDerivAt_PhiInv hx).const_mul (√(1 - ρ))).sub_const (PhiInv π)).div_const (√ρ)
  have hD : HasDerivAt (fun y ↦ Phi ((√(1 - ρ) * PhiInv y - PhiInv π) / √ρ))
      (gaussianPDFReal 0 1 ((√(1 - ρ) * PhiInv x - PhiInv π) / √ρ) *
        (√(1 - ρ) * (gaussianPDFReal 0 1 (PhiInv x))⁻¹ / √ρ)) x :=
    HasDerivAt.comp _ (hasDerivAt_Phi _) hg
  rw [largePoolLossDensity_eq_mul hρ x]
  exact hD.congr_of_eventuallyEq hEq

/-- The density is the derivative of the distribution function. -/
theorem deriv_largePoolLossCDF (hρ : ρ ∈ Ioo 0 1) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    deriv (largePoolLossCDF π ρ) x = largePoolLossDensity π ρ x :=
  (hasDerivAt_largePoolLossCDF hρ hx).deriv

/-! ### The mode of the density -/

/-- The **mode of the large-pool loss density**: `Φ(√(1 − ρ) Φ⁻¹(π)/(1 − 2ρ))`, the point the
density of Vasicek 2002 (after eq. (5)) peaks at when `ρ < 1/2`
(`deriv_largePoolLossCDF_le_at_mode`). At `ρ = 1/2` the denominator vanishes; there the density
is monotone and has no mode. The credit reading needs `π ∈ (0, 1)`, where `Φ⁻¹(π)` is the
default-probability quantile; at `π ∉ (0, 1)` the value is junk. -/
noncomputable def largePoolLossMode (π ρ : ℝ) : ℝ :=
  Phi (√(1 - ρ) * PhiInv π / (1 - 2 * ρ))

/-- **The mode of the large-pool loss density** (Vasicek 2002, after eq. (5)): for `ρ < 1/2` the
density is at most its value at `largePoolLossMode π ρ` — the Vasicek curve is unimodal. The
algebra is the completed square of the exponent, which is a quadratic in `Φ⁻¹(x)`. -/
theorem deriv_largePoolLossCDF_le_at_mode (hρ : ρ ∈ Ioo 0 (1 / 2)) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    deriv (largePoolLossCDF π ρ) x ≤ deriv (largePoolLossCDF π ρ) (largePoolLossMode π ρ) := by
  have hr0 : 0 < ρ := hρ.1
  have hpos : 0 < 1 - 2 * ρ := by linarith [hρ.2]
  have hρ01 : ρ ∈ Ioo 0 1 := ⟨hρ.1, by linarith [hρ.2]⟩
  have hxu : x = Phi (PhiInv x) := (Phi_PhiInv hx).symm
  rw [largePoolLossMode, deriv_largePoolLossCDF hρ01 hx,
    deriv_largePoolLossCDF hρ01 (Phi_mem_Ioo _), hxu]
  have key : ∀ u : ℝ, largePoolLossDensity π ρ (Phi u) = √((1 - ρ) / ρ) *
      Real.exp (-(√(1 - ρ) * u - PhiInv π) ^ 2 / (2 * ρ) + u ^ 2 / 2) := fun u ↦ by
    simp only [largePoolLossDensity, PhiInv_Phi]
  rw [key (PhiInv x), key (√(1 - ρ) * PhiInv π / (1 - 2 * ρ))]
  have hle : (0:ℝ) ≤ 1 - ρ := by linarith [hρ.2]
  have hd2 : 1 - 2 * ρ ≠ 0 := by linarith [hρ.2]
  have hEu : ∀ v : ℝ, (2 * ρ) * (-(√(1 - ρ) * v - PhiInv π) ^ 2 / (2 * ρ) + v ^ 2 / 2)
      = -(√(1 - ρ) * v - PhiInv π) ^ 2 + ρ * v ^ 2 := by
    intro v
    field_simp
  have hAu : (√(1 - ρ) * (√(1 - ρ) * PhiInv π / (1 - 2 * ρ)) - PhiInv π) ^ 2
      = ρ ^ 2 * PhiInv π ^ 2 / (1 - 2 * ρ) ^ 2 := by
    have h0 : √(1 - ρ) * (√(1 - ρ) * PhiInv π / (1 - 2 * ρ)) - PhiInv π
        = ρ * PhiInv π / (1 - 2 * ρ) := by
      rw [eq_div_iff hd2, sub_mul, mul_assoc, div_mul_cancel₀ (√(1 - ρ) * PhiInv π) hd2,
        ← mul_assoc, Real.mul_self_sqrt hle]
      ring
    rw [h0, div_pow, mul_pow]
  have huv : (√(1 - ρ) * PhiInv π / (1 - 2 * ρ)) ^ 2
      = (1 - ρ) * PhiInv π ^ 2 / (1 - 2 * ρ) ^ 2 := by
    rw [div_pow, mul_pow, pow_two, Real.mul_self_sqrt hle]
  have hs2 : (0:ℝ) < (1 - 2 * ρ) ^ 2 := by
    rw [pow_two]
    exact mul_pos (by linarith) (by linarith)
  have hC : (0:ℝ) < 2 * ρ * (1 - 2 * ρ) ^ 2 := mul_pos (by linarith) hs2
  have hmain : ∀ u : ℝ, (1 - 2 * ρ) ^ 2 * ((2 * ρ) *
      ((-(√(1 - ρ) * (√(1 - ρ) * PhiInv π / (1 - 2 * ρ)) - PhiInv π) ^ 2 / (2 * ρ)
            + (√(1 - ρ) * PhiInv π / (1 - 2 * ρ)) ^ 2 / 2) -
          (-(√(1 - ρ) * u - PhiInv π) ^ 2 / (2 * ρ) + u ^ 2 / 2))) =
      (1 - 2 * ρ) * ((1 - 2 * ρ) * u - √(1 - ρ) * PhiInv π) ^ 2 := by
    intro u
    rw [mul_sub, hEu (√(1 - ρ) * PhiInv π / (1 - 2 * ρ)), hAu, huv, hEu u]
    field_simp
    have hsq2n : √(1 - ρ) ^ 2 = 1 - ρ := by
      rw [pow_two]
      exact Real.mul_self_sqrt hle
    simp only [sub_sq, mul_pow, hsq2n]
    ring
  have hD : (-(√(1 - ρ) * (√(1 - ρ) * PhiInv π / (1 - 2 * ρ)) - PhiInv π) ^ 2 / (2 * ρ) +
        (√(1 - ρ) * PhiInv π / (1 - 2 * ρ)) ^ 2 / 2) -
      (-(√(1 - ρ) * PhiInv x - PhiInv π) ^ 2 / (2 * ρ) + PhiInv x ^ 2 / 2) =
      (1 - 2 * ρ) * ((1 - 2 * ρ) * PhiInv x - √(1 - ρ) * PhiInv π) ^ 2 /
        (2 * ρ * (1 - 2 * ρ) ^ 2) := by
    rw [eq_div_iff hC.ne']
    linear_combination hmain (PhiInv x)
  have hDpos : 0 ≤ (-(√(1 - ρ) * (√(1 - ρ) * PhiInv π / (1 - 2 * ρ)) - PhiInv π) ^ 2 / (2 * ρ) +
        (√(1 - ρ) * PhiInv π / (1 - 2 * ρ)) ^ 2 / 2) -
      (-(√(1 - ρ) * PhiInv x - PhiInv π) ^ 2 / (2 * ρ) + PhiInv x ^ 2 / 2) := by
    rw [hD]
    exact div_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) hC.le
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [hDpos]))
    (Real.sqrt_nonneg _)

/-- The mode is the **unique** maximizer: for `ρ < 1/2`, at any other point of `(0, 1)` the
density is strictly below its value at `largePoolLossMode π ρ`. -/
theorem deriv_largePoolLossCDF_lt_at_mode (hρ : ρ ∈ Ioo 0 (1 / 2)) {x : ℝ} (hx : x ∈ Ioo 0 1)
    (hne : x ≠ largePoolLossMode π ρ) :
    deriv (largePoolLossCDF π ρ) x < deriv (largePoolLossCDF π ρ) (largePoolLossMode π ρ) := by
  have hr0 : 0 < ρ := hρ.1
  have hpos : 0 < 1 - 2 * ρ := by linarith [hρ.2]
  have hρ01 : ρ ∈ Ioo 0 1 := ⟨hρ.1, by linarith [hρ.2]⟩
  have hxu : x = Phi (PhiInv x) := (Phi_PhiInv hx).symm
  have hnu : PhiInv x ≠ √(1 - ρ) * PhiInv π / (1 - 2 * ρ) := by
    intro h
    exact hne (by rw [hxu, h, largePoolLossMode])
  rw [largePoolLossMode, deriv_largePoolLossCDF hρ01 hx,
    deriv_largePoolLossCDF hρ01 (Phi_mem_Ioo _), hxu]
  have key : ∀ u : ℝ, largePoolLossDensity π ρ (Phi u) = √((1 - ρ) / ρ) *
      Real.exp (-(√(1 - ρ) * u - PhiInv π) ^ 2 / (2 * ρ) + u ^ 2 / 2) := fun u ↦ by
    simp only [largePoolLossDensity, PhiInv_Phi]
  rw [key (PhiInv x), key (√(1 - ρ) * PhiInv π / (1 - 2 * ρ))]
  have hle : (0:ℝ) ≤ 1 - ρ := by linarith [hρ.2]
  have hd2 : 1 - 2 * ρ ≠ 0 := by linarith [hρ.2]
  have hnuN : (1 - 2 * ρ) * PhiInv x - √(1 - ρ) * PhiInv π ≠ 0 := by
    intro h
    refine hnu ?_
    rw [eq_div_iff hd2, mul_comm (PhiInv x) (1 - 2 * ρ)]
    linarith [h]
  have hEu : ∀ v : ℝ, (2 * ρ) * (-(√(1 - ρ) * v - PhiInv π) ^ 2 / (2 * ρ) + v ^ 2 / 2)
      = -(√(1 - ρ) * v - PhiInv π) ^ 2 + ρ * v ^ 2 := by
    intro v
    field_simp
  have hAu : (√(1 - ρ) * (√(1 - ρ) * PhiInv π / (1 - 2 * ρ)) - PhiInv π) ^ 2
      = ρ ^ 2 * PhiInv π ^ 2 / (1 - 2 * ρ) ^ 2 := by
    have h0 : √(1 - ρ) * (√(1 - ρ) * PhiInv π / (1 - 2 * ρ)) - PhiInv π
        = ρ * PhiInv π / (1 - 2 * ρ) := by
      rw [eq_div_iff hd2, sub_mul, mul_assoc, div_mul_cancel₀ (√(1 - ρ) * PhiInv π) hd2,
        ← mul_assoc, Real.mul_self_sqrt hle]
      ring
    rw [h0, div_pow, mul_pow]
  have huv : (√(1 - ρ) * PhiInv π / (1 - 2 * ρ)) ^ 2
      = (1 - ρ) * PhiInv π ^ 2 / (1 - 2 * ρ) ^ 2 := by
    rw [div_pow, mul_pow, pow_two, Real.mul_self_sqrt hle]
  have hs2 : (0:ℝ) < (1 - 2 * ρ) ^ 2 := by
    rw [pow_two]
    exact mul_pos (by linarith) (by linarith)
  have hC : (0:ℝ) < 2 * ρ * (1 - 2 * ρ) ^ 2 := mul_pos (by linarith) hs2
  have hmain : ∀ u : ℝ, (1 - 2 * ρ) ^ 2 * ((2 * ρ) *
      ((-(√(1 - ρ) * (√(1 - ρ) * PhiInv π / (1 - 2 * ρ)) - PhiInv π) ^ 2 / (2 * ρ)
            + (√(1 - ρ) * PhiInv π / (1 - 2 * ρ)) ^ 2 / 2) -
          (-(√(1 - ρ) * u - PhiInv π) ^ 2 / (2 * ρ) + u ^ 2 / 2))) =
      (1 - 2 * ρ) * ((1 - 2 * ρ) * u - √(1 - ρ) * PhiInv π) ^ 2 := by
    intro u
    rw [mul_sub, hEu (√(1 - ρ) * PhiInv π / (1 - 2 * ρ)), hAu, huv, hEu u]
    field_simp
    have hsq2n : √(1 - ρ) ^ 2 = 1 - ρ := by
      rw [pow_two]
      exact Real.mul_self_sqrt hle
    simp only [sub_sq, mul_pow, hsq2n]
    ring
  have hD : (-(√(1 - ρ) * (√(1 - ρ) * PhiInv π / (1 - 2 * ρ)) - PhiInv π) ^ 2 / (2 * ρ) +
        (√(1 - ρ) * PhiInv π / (1 - 2 * ρ)) ^ 2 / 2) -
      (-(√(1 - ρ) * PhiInv x - PhiInv π) ^ 2 / (2 * ρ) + PhiInv x ^ 2 / 2) =
      (1 - 2 * ρ) * ((1 - 2 * ρ) * PhiInv x - √(1 - ρ) * PhiInv π) ^ 2 /
        (2 * ρ * (1 - 2 * ρ) ^ 2) := by
    rw [eq_div_iff hC.ne']
    linear_combination hmain (PhiInv x)
  have hDpos : 0 < (-(√(1 - ρ) * (√(1 - ρ) * PhiInv π / (1 - 2 * ρ)) - PhiInv π) ^ 2 / (2 * ρ) +
        (√(1 - ρ) * PhiInv π / (1 - 2 * ρ)) ^ 2 / 2) -
      (-(√(1 - ρ) * PhiInv x - PhiInv π) ^ 2 / (2 * ρ) + PhiInv x ^ 2 / 2) := by
    rw [hD]
    exact div_pos (mul_pos (by linarith) (sq_pos_of_ne_zero hnuN)) hC
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (by linarith [hDpos]))
    (Real.sqrt_pos.2 (div_pos (by linarith [hρ.2] : (0:ℝ) < 1 - ρ) hρ.1))

end MathFin
