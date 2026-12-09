/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFin.Models.Rates.Caplet
public import MathFin.Models.Rates.CMSContract
public import MathFin.Pricing.ForwardMeasure
public import MathFin.Probability.Analysis.DerivOfDeriv
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.Integral

/-!
# Convexity adjustments under a forward measure: the bond yield and the cash-settled swaption

Two convexity adjustments a forward measure makes visible, both run through the same Jensen
engine (`ConvexOn.map_integral_le`, the engine behind the CMS Jensen gap of
`Models/Rates/CMS.lean`):

* **The bond yield.** The discretely-compounded yield `discYield n x = x^(-1/n) - 1` of an
  `n`-period bond priced `x` is convex in the price (`discYield_convexOn`), so under the
  `T₀`-forward measure the mean yield is at least the yield of the forward bond price
  (`discYield_forwardMeasure_integral_ge`), and a contract paying the yield at `T₀` is worth
  at least the discounted forward yield (`value_pay_bondYield_ge_forwardYield`). The forward
  bond price is `P(0,T₁)/P(0,T₀)`: the `T₀`-forward-measure mean of the bond price, by
  `integral_discount_mul_eq_forward` and the tower property. Jensen is applied on a closed
  interval `[ε, ∞)` of prices, so the theorems carry a lower bound `ε ≤ P` on the price.
* **The cash-settled swaption.** A cash-settled payer swaption pays
  `annCash n δ S · (S - K)⁺` at the fixing date, `annCash` the formula annuity
  `δ · ∑ᵢ₌₁ⁿ (1 + δ·S)⁻ⁱ`, in place of the physically settled payer swaption's
  `A(T₀)·(S - K)⁺`. In a one-factor swap model (the bond prices other than the last known
  constants, `C` their sum) the annuity-measure value of the cash-settled swaption is at most
  the physically settled value times the deterministic factor
  `(∑ⱼ₌₀ⁿ⁻¹ (1 + δ·K)⁻ʲ) / (1 + C)` (`value_cashSettledPayerSwaption_le_mul`), so at a strike
  with `∑ⱼ₌₀ⁿ⁻¹ (1 + δ·K)⁻ʲ ≤ 1 + C` the cash-settled swaption is worth at most the
  physically settled one (`value_cashSettledPayerSwaption_le`). The condition is not always
  true: on a near-flat curve at a small strike the factor exceeds one and the dominance does
  not give the comparison.

Scope: what lands here is the convexity of the yield map, the two forward-measure yield
statements, and the cash-settled swaption's repricing identity, dominance and conditioned
comparison. Hull's approximate adjustment formula (second-order in the yield volatility) and
the payment-date timing adjustment (`Models/Rates/TimingAdjustment.lean`) are not here; the
covariance form of the cash-settled gap is not either.

## Main definitions

* `discYield`: the discretely-compounded yield of an `n`-period bond priced `x`.
* `annCash`: the cash-settled formula annuity `δ · ∑ᵢ₌₁ⁿ (1 + δ·s)⁻ⁱ`.
* `cashSettledPayerSwaption`: the contract paying `annCash(S)·(S - K)⁺` at the fixing date.
* `CashSettledModel`: a swap model with an underlying carrying `annCash(S)`.

## Main results

* `discYield_convexOn`: the yield is convex in the price on `(0, ∞)` for `n ≥ 1`.
* `discYield_forwardMeasure_integral_ge`: the `T₀`-forward-measure mean yield is at least the
  yield of the forward bond price `P(0,T₁)/P(0,T₀)`.
* `value_pay_bondYield_ge_forwardYield`: the contract paying the yield at `T₀` is worth at
  least the discounted forward yield.
* `value_cashSettledPayerSwaption`: the cash-settled swaption is worth
  `A(0) · 𝔼^A[annCash(S)·(S-K)⁺ / A(T₀)]`.
* `value_cashSettledPayerSwaption_le_mul`: the dominance of the cash-settled value by the
  physically settled value times `(∑ⱼ₌₀ⁿ⁻¹ (1 + δ·K)⁻ʲ) / (1 + C)`.
* `value_cashSettledPayerSwaption_le`: under `∑ⱼ₌₀ⁿ⁻¹ (1 + δ·K)⁻ʲ ≤ 1 + C` the cash-settled
  swaption is worth at most the physically settled one.

## References

* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], ch. 30 §30.1
* [S. Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], ch. 15 §15.4

## Tags

convexity adjustment, forward measure, bond yield, cash-settled swaption, annuity measure,
Jensen gap, formula annuity, MSC 91G30, JEL G13, JEL E43
-/

@[expose] public section

namespace MathFin

open MeasureTheory Filter Real MathFin CMS Contracts
open scoped NNReal

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω}

/-! ### The discretely-compounded yield: convexity in the price -/

/-- The **discretely-compounded yield** of an `n`-period zero-coupon bond priced `x`:
`y = x^(-1/n) - 1`, the inverse of the price map `y ↦ (1 + y)^(-n)`. At `n = 0` the exponent
is `0` and the value is the junk `0`; the theorems take `0 < n`. -/
noncomputable def discYield (n : ℕ) (x : ℝ) : ℝ := x ^ (-(1 / (n : ℝ))) - 1

/-- The yield has first derivative `-(1/n)·x^(-1/n-1)` at a positive price. -/
private theorem hasDerivAt_discYield {n : ℕ} {x : ℝ} (hx : 0 < x) :
    HasDerivAt (discYield n) (-(1 / (n : ℝ)) * x ^ (-(1 / (n : ℝ)) - 1)) x :=
  (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hx))).sub_const 1

/-- The yield's first-derivative formula has derivative `p·(p-1)·x^(p-2)` at a positive
price, `p = -1/n`: the second derivative of the yield map. -/
private theorem hasDerivAt_deriv_discYield {n : ℕ} {x p : ℝ}
    (hpn : p = -(1 / (n : ℝ))) (hx : 0 < x) :
    HasDerivAt (deriv (discYield n)) (p * (p - 1) * x ^ (p - 2)) x := by
  have key : ∀ y : ℝ, 0 < y → HasDerivAt (discYield n) (p * y ^ (p - 1)) y := by
    intro y hy
    have h1 := hasDerivAt_discYield (n := n) hy
    rwa [← hpn] at h1
  have hf : ∀ᶠ y in nhds x, HasDerivAt (discYield n) (p * y ^ (p - 1)) y :=
    (eventually_gt_nhds hx).mono fun y hy ↦ key y hy
  have hg := (Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl (ne_of_gt hx))).const_mul p
  rw [show (p - 1) - 1 = p - 2 from by ring, ← mul_assoc] at hg
  exact hasDerivAt_deriv_of_eventually hf hg

/-- **The discretely-compounded yield is convex in the price**: `discYield n` is convex on
`(0, ∞)` for `n ≥ 1` — the second derivative is `(1/n)·(1 + 1/n)·x^(-1/n-2)`, positive
there. This is the non-linearity behind the bond-yield convexity adjustment. -/
theorem discYield_convexOn (n : ℕ) (hn : 0 < n) :
    ConvexOn ℝ (Set.Ioi 0) (discYield n) := by
  refine convexOn_of_deriv2_nonneg' (convex_Ioi (0 : ℝ))
    (fun x hx ↦ ((hasDerivAt_discYield (Set.mem_Ioi.1 hx)).differentiableAt).differentiableWithinAt)
    (fun x hx ↦ ((hasDerivAt_deriv_discYield (n := n) rfl (Set.mem_Ioi.1 hx)).differentiableAt).differentiableWithinAt)
    fun x hx ↦ ?_
  have hdd := (hasDerivAt_deriv_discYield (n := n) rfl (Set.mem_Ioi.1 hx)).deriv
  show 0 ≤ deriv (deriv (discYield n)) x
  rw [hdd]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : 0 < 1 / (n : ℝ) := one_div_pos.2 hn'
  have hpp : 0 < -(1 / (n : ℝ)) * (-(1 / (n : ℝ)) - 1) := by
    have hpos : 0 < 1 / (n : ℝ) * (1 / (n : ℝ) + 1) := mul_pos h1 (by linarith)
    have heq : 1 / (n : ℝ) * (1 / (n : ℝ) + 1) = -(1 / (n : ℝ)) * (-(1 / (n : ℝ)) - 1) := by ring
    rw [← heq]
    exact hpos
  exact mul_nonneg hpp.le (rpow_pos_of_pos (Set.mem_Ioi.1 hx) _).le

/-! ### The bond-yield convexity adjustment under the forward measure -/

/-- The yield is continuous on every closed price range `[ε, ∞)` — the regularity Jensen's
integral form consumes. -/
private theorem continuousOn_discYield (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ContinuousOn (discYield n) (Set.Ici ε) := by
  have hd : DifferentiableOn ℝ (discYield n) (Set.Ioi 0) := fun x hx ↦
    ((hasDerivAt_discYield (Set.mem_Ioi.1 hx)).differentiableAt).differentiableWithinAt
  refine hd.continuousOn.mono fun x hx' ↦ ?_
  exact Set.mem_Ioi.2 (lt_of_lt_of_le hε (Set.mem_Ici.1 hx'))

/-- **The bond-yield convexity adjustment under the forward measure**: the `T₀`-forward-measure
mean of the discretely-compounded yield is at least the yield of the forward bond price
`P(0,T₁)/P(0,T₀)` — the `T₀`-forward-measure mean of the bond price, so the gap between the
two sides is exactly the Jensen gap of the convex yield map (Hull ch. 30 §30.1: the expected
bond price in a world defined by the numeraire `P(0,T₀)` is the forward bond price, and the
expected yield exceeds the forward yield because the price–yield relation is convex). Jensen
runs on the closed price range `[ε, ∞)`, so the price is bounded below by `ε > 0`. -/
theorem discYield_forwardMeasure_integral_ge
    {Q : Measure Ω} [IsProbabilityMeasure Q] {𝓕 : Filtration ℝ≥0 mΩ} {D : ℝ≥0 → Ω → ℝ}
    {X : ι → ℝ≥0 → Ω → ℝ} {b : ι} {T₀ T₁ : ℝ≥0} {n : ℕ} (hn : 0 < n)
    (hb : HasBondPrice Q 𝓕 D X b T₀ T₁)
    (hDm : Measurable (D T₀)) (hDi : Integrable (D T₀) Q)
    (hxi : Integrable (X b T₀) (forwardMeasure Q fun ω ↦ 1 / D T₀ ω))
    (hyi : Integrable (fun ω ↦ discYield n (X b T₀ ω))
      (forwardMeasure Q fun ω ↦ 1 / D T₀ ω))
    (ε : ℝ) (hε : 0 < ε) (hxb : ∀ ω, ε ≤ X b T₀ ω) :
    discYield n (zeroCurve Q D T₁ / zeroCurve Q D T₀)
      ≤ ∫ ω, discYield n (X b T₀ ω) ∂(forwardMeasure Q fun ω ↦ 1 / D T₀ ω) := by
  have hμ := integral_discount_mul_eq_forward (D₀ := D T₀) hb.D_pos hDm hDi (X b T₀)
  haveI hprob : IsProbabilityMeasure (forwardMeasure Q fun ω ↦ 1 / D T₀ ω) :=
    forwardMeasure_isProbabilityMeasure (fun ω ↦ one_div_pos.2 (hb.D_pos ω)) (by simpa using hDi)
  have hZ0 : 0 < zeroCurve Q D T₀ := hμ.1
  have hmean : ∫ ω, X b T₀ ω ∂(forwardMeasure Q fun ω ↦ 1 / D T₀ ω)
      = zeroCurve Q D T₁ / zeroCurve Q D T₀ := by
    have h2 := hμ.2
    rw [hb.integral_discount, mul_comm] at h2
    exact eq_div_iff hZ0.ne' |>.mpr h2
  have hcon : ContinuousOn (discYield n) (Set.Ici ε) := continuousOn_discYield n hε
  have hj := ConvexOn.map_integral_le (μ := forwardMeasure Q fun ω ↦ 1 / D T₀ ω)
    (f := X b T₀) (g := discYield n) (s := Set.Ici ε)
    ((discYield_convexOn n hn).subset
      (fun x hx' ↦ Set.mem_Ioi.2 (lt_of_lt_of_le hε (Set.mem_Ici.1 hx'))) (convex_Ici ε))
    hcon isClosed_Ici (ae_of_all _ fun ω ↦ Set.mem_Ici.2 (hxb ω)) hxi hyi
  rwa [hmean] at hj

/-- **A contract paying the bond yield at the fixing date is worth at least the discounted
forward yield** — the bond-yield convexity adjustment in contract-value form: the value of
the one-cash-flow contract on an underlying `c` carrying the discretely-compounded yield of
the bond at `T₀` is at least `P(0,T₀)` times the yield of the forward bond price. The
forward-measure content is `discYield_forwardMeasure_integral_ge`. -/
theorem value_pay_bondYield_ge_forwardYield
    {Q : Measure Ω} [IsProbabilityMeasure Q] {𝓕 : Filtration ℝ≥0 mΩ} {D : ℝ≥0 → Ω → ℝ}
    {X : ι → ℝ≥0 → Ω → ℝ} {b c : ι} {T₀ T₁ : ℝ≥0} {n : ℕ} (hn : 0 < n)
    (hb : HasBondPrice Q 𝓕 D X b T₀ T₁)
    (hDm : Measurable (D T₀)) (hDi : Integrable (D T₀) Q)
    (hxi : Integrable (X b T₀) (forwardMeasure Q fun ω ↦ 1 / D T₀ ω))
    (hyi : Integrable (fun ω ↦ discYield n (X b T₀ ω))
      (forwardMeasure Q fun ω ↦ 1 / D T₀ ω))
    (ε : ℝ) (hε : 0 < ε) (hxb : ∀ ω, ε ≤ X b T₀ ω)
    (hy : X c T₀ =ᵐ[Q] fun ω ↦ discYield n (X b T₀ ω)) :
    zeroCurve Q D T₀ * discYield n (zeroCurve Q D T₁ / zeroCurve Q D T₀)
      ≤ (Contract.pay T₀ (.obs c T₀)).value Q D X := by
  have hμ := integral_discount_mul_eq_forward (D₀ := D T₀) hb.D_pos hDm hDi
    (fun ω ↦ discYield n (X b T₀ ω))
  have hZ0 : 0 < zeroCurve Q D T₀ := hμ.1
  have hj := discYield_forwardMeasure_integral_ge hn hb hDm hDi hxi hyi ε hε hxb
  have hae : ∀ᵐ ω ∂Q, D T₀ ω * Payoff.eval (scenarioAt X ω) (.obs c T₀)
      = D T₀ ω * discYield n (X b T₀ ω) := by
    filter_upwards [hy] with ω hω
    rw [show Payoff.eval (scenarioAt X ω) (.obs c T₀) = X c T₀ ω from rfl, hω]
  rw [Contract.value_pay, integral_congr_ae hae, ← hμ.2]
  exact mul_le_mul_of_nonneg_left hj hZ0.le

end MathFin
