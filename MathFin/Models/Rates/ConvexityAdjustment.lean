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

* [P. Bilokon, *The Contract Is Not the Model*][Bilokon2026]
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
is `0` and the value is the junk `0`; at `x ≤ 0` the total `Real.rpow` also carries no
financial meaning (the price-yield map is defined on positive prices only); the theorems take
`0 < n` and `x > 0`. -/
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
  have hf' : DifferentiableOn ℝ (discYield n) (Set.Ioi 0) := fun x hx ↦
    ((hasDerivAt_discYield (Set.mem_Ioi.1 hx)).differentiableAt).differentiableWithinAt
  have hf'' : DifferentiableOn ℝ (deriv (discYield n)) (Set.Ioi 0) := fun x hx ↦
    ((hasDerivAt_deriv_discYield rfl (Set.mem_Ioi.1 hx)).differentiableAt).differentiableWithinAt
  refine convexOn_of_deriv2_nonneg' (convex_Ioi (0 : ℝ)) hf' hf'' fun x hx ↦ ?_
  change 0 ≤ deriv (deriv (discYield n)) x
  rw [(hasDerivAt_deriv_discYield (n := n) rfl (Set.mem_Ioi.1 hx)).deriv]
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
  have hprob := forwardMeasure_isProbabilityMeasure (fun ω ↦ one_div_pos.2 (hb.D_pos ω))
    (by simpa using hDi)
  have hZ0 : 0 < zeroCurve Q D T₀ := hμ.1
  have hmean : ∫ ω, X b T₀ ω ∂(forwardMeasure Q fun ω ↦ 1 / D T₀ ω)
      = zeroCurve Q D T₁ / zeroCurve Q D T₀ := by
    have h2 := hμ.2
    rw [hb.integral_discount, mul_comm] at h2
    exact eq_div_iff hZ0.ne' |>.mpr h2
  have hcon : ContinuousOn (discYield n) (Set.Ici ε) := continuousOn_discYield n hε
  have hj := ConvexOn.map_integral_le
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

/-! ### The cash-settled swaption against the physically settled one -/

/-- The **cash-settled formula annuity** (Bagaria ch. 15 §15.4's `Anncash`): the annuity of a
flat curve discounted at the swap rate itself, `\delta \cdot \sum_{i=1}^{n} (1 + \delta s)^{-i}` --
the function of the
single rate standing in for the sum of discount factors of a cash-settled swaption. At
`s = -1/δ` the base vanishes and the value is the junk `0`; on the one-factor region the rate
gives `1 + δ·s = (1+C)/(C+u) > 0`, and the theorems carry positivity. -/
noncomputable def annCash (n : ℕ) (δ s : ℝ) : ℝ :=
  δ * ∑ i ∈ Finset.range n, (1 + δ * s) ^ (-(↑(i + 1) : ℤ))

/-- **The one-factor par identity**: with `P₀ = 1`, `1 + δ·S(x) = (1 + C)/(C + x)` -- the `δ`
cancels, which is what makes the formula annuity a closed form in the price. -/
private theorem one_add_delta_mul_cmsCurveRate {δ C x : ℝ} (hδ : δ ≠ 0) (hx : C + x ≠ 0) :
    1 + δ * CMS.cmsCurveRate 1 δ C x = (1 + C) / (C + x) := by
  rw [CMS.cmsCurveRate]
  field_simp
  ring

/-- The formula annuity over the true annuity, in the one-factor setting, is a geometric sum
in the price: `annCash(S(x))/A(x) = (∑ⱼ₌₀ⁿ⁻¹ ((C+x)/(1+C))ʲ)/(1 + C)`. -/
private theorem annCash_div_annuity_eq {n : ℕ} {δ C u : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C)
    (hu : 0 < u) :
    annCash n δ (CMS.cmsCurveRate 1 δ C u) / (δ * (C + u))
      = (∑ j ∈ Finset.range n, ((C + u) / (1 + C)) ^ (j : ℕ)) / (1 + C) := by
  have hx : C + u ≠ 0 := ne_of_gt (by linarith)
  have h1C : (0 : ℝ) < 1 + C := by linarith
  have h1 := one_add_delta_mul_cmsCurveRate hδ.ne' hx
  have hterm : ∀ i ∈ Finset.range n, (1 + δ * CMS.cmsCurveRate 1 δ C u) ^ (-(↑(i + 1) : ℤ))
      = ((C + u) / (1 + C)) ^ (i + 1 : ℕ) := by
    intro i _
    rw [h1, zpow_neg, div_zpow, zpow_natCast, zpow_natCast]
    have hp1 : (1 + C) ^ (i + 1 : ℕ) ≠ 0 := pow_ne_zero _ h1C.ne'
    have hp2 : (C + u) ^ (i + 1 : ℕ) ≠ 0 := pow_ne_zero _ hx
    field_simp [hp1, hp2]
    rw [div_pow, mul_div_cancel₀ _ hp1]
  have hdelta : (δ * ∑ i ∈ Finset.range n, (1 + δ * CMS.cmsCurveRate 1 δ C u) ^ (-(↑(i + 1) : ℤ)))
      / (δ * (C + u))
      = ∑ i ∈ Finset.range n, ((C + u) / (1 + C)) ^ (i + 1 : ℕ) / (C + u) := by
    rw [mul_div_mul_left (∑ i ∈ Finset.range n,
        (1 + δ * CMS.cmsCurveRate 1 δ C u) ^ (-(↑(i + 1) : ℤ)))
      (C + u) hδ.ne', ← Finset.sum_div, Finset.sum_congr rfl hterm]
  rw [annCash, hdelta, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hr : ((C + u) / (1 + C)) / (C + u) = 1 / (1 + C) := by field_simp
  rw [pow_succ ((C + u) / (1 + C)) (j : ℕ), mul_div_assoc, hr, one_div, ← div_eq_mul_inv]

/-! ### The one-factor strike price and the statewise dominance -/

/-- The one-factor strike price: the bond price whose par rate is the strike `K`,
`(1 - \delta K C)/(1 + \delta K)`. -/
private noncomputable def strikePrice (δ C K : ℝ) : ℝ := (1 - δ * K * C) / (1 + δ * K)

private theorem strikePrice_parRate {δ C K : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C)
    (hKp : (0 : ℝ) < 1 + δ * K) :
    CMS.cmsCurveRate 1 δ C (strikePrice δ C K) = K := by
  have hden : δ * (C + (1 - δ * K * C) / (1 + δ * K)) = δ * (1 + C) / (1 + δ * K) := by
    field_simp
    ring
  have hnum : (1 - (1 - δ * K * C) / (1 + δ * K)) * (1 + δ * K) = δ * K * (1 + C) := by
    field_simp
    ring
  rw [CMS.cmsCurveRate, strikePrice, hden, div_div_eq_mul_div, hnum]
  field_simp

private theorem lt_strikePrice_of_parRate_lt {δ C K u : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ)
    (hu : 0 < u) (hKp : (0 : ℝ) < 1 + δ * K) (hS : K < CMS.cmsCurveRate 1 δ C u) :
    u < strikePrice δ C K := by
  have hd : (0 : ℝ) < δ * (C + u) := mul_pos hδ (by linarith)
  rw [CMS.cmsCurveRate, lt_div_iff₀ hd] at hS
  rw [strikePrice, lt_div_iff₀ hKp]
  ring_nf at hS
  nlinarith

private theorem strikePrice_rid {C K : ℝ} {δ : ℝ} (hC : 0 ≤ C) (hKp : (0 : ℝ) < 1 + δ * K) :
    (C + strikePrice δ C K) / (1 + C) = 1 / (1 + δ * K) := by
  simp only [strikePrice]
  have h : (1 + δ * K) * (C + (1 - δ * K * C) / (1 + δ * K)) = 1 + C := by
    field_simp
    ring
  rw [div_eq_iff (by linarith : (1:ℝ) + C ≠ 0), mul_comm (1 / (1 + δ * K)) (1 + C),
    mul_div_assoc' (1 + C), mul_one, eq_comm, div_eq_iff hKp.ne',
    mul_comm (C + (1 - δ * K * C) / (1 + δ * K)) (1 + δ * K)]
  exact h.symm

/-- The **statewise dominance**: at every price the formula-annuity-weighted payer payoff
divided by the annuity is at most the payer payoff times the deterministic factor
`(∑ⱼ₌₀ⁿ⁻¹ (1 + δ·K)⁻ʲ)/(1 + C)`. -/
private theorem annCash_pay_div_annuity_le {n : ℕ} {δ C K u : ℝ} (hδ : 0 < δ)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hu : 0 < u) :
    annCash n δ (CMS.cmsCurveRate 1 δ C u) * max (CMS.cmsCurveRate 1 δ C u - K) 0
        / (δ * (C + u))
      ≤ (∑ j ∈ Finset.range n, (1 + δ * K) ^ (-(j : ℤ))) / (1 + C)
        * max (CMS.cmsCurveRate 1 δ C u - K) 0 := by
  have hKp : (0 : ℝ) < 1 + δ * K := by nlinarith
  rcases le_or_gt (CMS.cmsCurveRate 1 δ C u) K with hSK | hSK
  · rw [max_eq_right (show CMS.cmsCurveRate 1 δ C u - K ≤ 0 from by linarith), mul_zero,
      zero_div, mul_zero]
  · have hfx : max (CMS.cmsCurveRate 1 δ C u - K) 0 = CMS.cmsCurveRate 1 δ C u - K :=
      max_eq_left (show (0:ℝ) ≤ CMS.cmsCurveRate 1 δ C u - K from by linarith)
    have hult : u ≤ strikePrice δ C K :=
      le_of_lt (lt_strikePrice_of_parRate_lt hC hδ hu hKp hSK)
    have hdiv := annCash_div_annuity_eq (n := n) hδ hC hu
    have hH : (∑ j ∈ Finset.range n, ((C + strikePrice δ C K) / (1 + C)) ^ (j : ℕ))
        = (∑ j ∈ Finset.range n, (1 + δ * K) ^ (-(j : ℤ))) :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [strikePrice_rid hC hKp, one_div_pow (1 + δ * K) (j : ℕ), one_div,
          ← zpow_natCast (1 + δ * K) (j : ℕ), ← zpow_neg (1 + δ * K) ((j : ℕ) : ℤ)]
    calc annCash n δ (CMS.cmsCurveRate 1 δ C u) * max (CMS.cmsCurveRate 1 δ C u - K) 0
          / (δ * (C + u))
        = max (CMS.cmsCurveRate 1 δ C u - K) 0
            * (annCash n δ (CMS.cmsCurveRate 1 δ C u) / (δ * (C + u))) := by
          rw [mul_comm (annCash n δ (CMS.cmsCurveRate 1 δ C u))
            (max (CMS.cmsCurveRate 1 δ C u - K) 0), mul_div_assoc, hfx]
      _ ≤ max (CMS.cmsCurveRate 1 δ C u - K) 0
            * ((∑ j ∈ Finset.range n, ((C + strikePrice δ C K) / (1 + C)) ^ (j : ℕ))
              / (1 + C)) := by
          refine mul_le_mul_of_nonneg_left ?_ (le_max_right _ _)
          rw [hdiv]
          refine (div_le_div_iff_of_pos_right (show (0 : ℝ) < 1 + C from by linarith)).2
            (Finset.sum_le_sum fun j _ ↦ ?_)
          refine pow_le_pow_left₀ (div_nonneg (by linarith) (by linarith)) ?_ j
          exact (div_le_div_iff_of_pos_right (show (0 : ℝ) < 1 + C from by linarith)).2
            (by linarith)
      _ ≤ (∑ j ∈ Finset.range n, (1 + δ * K) ^ (-(j : ℤ))) / (1 + C)
            * max (CMS.cmsCurveRate 1 δ C u - K) 0 := by
          rw [hH, mul_comm (max (CMS.cmsCurveRate 1 δ C u - K) 0)
            ((∑ j ∈ Finset.range n, (1 + δ * K) ^ (-(j : ℤ))) / (1 + C))]

/-! ### The cash-settled payer swaption -/

/-- A swap model together with an underlying `η` carrying the **cash-settled annuity**: the
formula annuity `annCash n δ S` of the swap rate observed at the fixing date, standing in
for the annuity itself. -/
structure CashSettledModel (Q : Measure Ω) (𝓕 : Filtration ℝ≥0 mΩ) (D : ℝ≥0 → Ω → ℝ)
    (X : ι → ℝ≥0 → Ω → ℝ) (σ η : ι) (b : ℕ → ι) (T : ℕ → ℝ≥0) (n : ℕ) (δ : ℝ) : Prop where
  swap : SwapModel Q 𝓕 D X σ b T n δ
  cash_eq : X η (T 0) =ᵐ[Q] fun ω ↦ annCash n δ (X σ (T 0) ω)

/-- A **cash-settled payer swaption**: pays, at the fixing date `T₀`, the formula-annuity
weighted payoff `annCash(S)·(S − K)⁺` — the cash amount computed from the swap rate alone.
The payoff language has no division (and no negative powers), so the formula annuity enters
through the observed underlying `η`, as the swap rate itself does. -/
noncomputable def cashSettledPayerSwaption (σ η : ι) (T₀ : ℝ≥0) (K : ℝ) : Contract ι :=
  .pay T₀ (.mul (.obs η T₀) (.max (.sub (.obs σ T₀) (.const K)) (.const 0)))

variable {Q : Measure Ω} [IsProbabilityMeasure Q] {𝓕 : Filtration ℝ≥0 mΩ}
  {D : ℝ≥0 → Ω → ℝ} {X : ι → ℝ≥0 → Ω → ℝ} {σ η : ι} {b : ℕ → ι} {T : ℕ → ℝ≥0} {n : ℕ}
  {δ : ℝ}

/-- **The cash-settled swaption's repricing identity**: `A(0) · 𝔼^A[annCash(S)·(S−K)⁺ /
A(T₀)]` — the same annuity-measure repricing the physically settled swaption satisfies, with
the formula annuity weighting the payoff. -/
theorem value_cashSettledPayerSwaption (h : CashSettledModel Q 𝓕 D X σ η b T n δ) (K : ℝ) :
    (cashSettledPayerSwaption σ η (T 0) K).value Q D X
      = annuity δ (fun i ↦ zeroCurve Q D (T i)) (Finset.Icc 1 n)
        * ∫ ω, annCash n δ (X σ (T 0) ω) * max (X σ (T 0) ω - K) 0
            / CMS.annuityRandom δ (swapCurve X b (T 0)) (Finset.Icc 1 n) ω
          ∂(swapAnnuityMeasure Q D X b T n δ) := by
  rw [h.swap.annuity0_mul_integral (fun ω ↦ annCash n δ (X σ (T 0) ω)
      * max (X σ (T 0) ω - K) 0 / CMS.annuityRandom δ (swapCurve X b (T 0)) (Finset.Icc 1 n) ω)]
  simp only [cashSettledPayerSwaption, Contract.value_pay, Payoff.eval, scenarioAt]
  refine integral_congr_ae ?_
  filter_upwards [h.cash_eq] with ω hω
  rw [hω, div_mul_cancel₀ _ (h.swap.annuity_pos ω).ne']

/-- **The dominance**: the cash-settled swaption is worth at most the physically settled
payer swaption times the deterministic factor `(∑ⱼ₌₀ⁿ⁻¹ (1 + δ·K)⁻ʲ)/(1 + C)`, in a one-factor
swap model (the bond prices other than the last known constants `c i`, their sum `C ≥ 0`; the
last bond price is positive, which is what the bound needs at `C = 0`). The factor does not
depend on the measure. -/
theorem value_cashSettledPayerSwaption_le_mul (h : CashSettledModel Q 𝓕 D X σ η b T n δ)
    {c : ℕ → ℝ}
    (hc : ∀ i ∈ (Finset.Icc 1 n).erase n, ∀ᵐ ω ∂Q, X (b i) (T 0) ω = c i)
    (hC : 0 ≤ ∑ i ∈ (Finset.Icc 1 n).erase n, c i) (K : ℝ) (hK : 0 ≤ K)
    (hf : Integrable (fun ω ↦ max (X σ (T 0) ω - K) 0)
      (swapAnnuityMeasure Q D X b T n δ))
    (hg : Integrable (fun ω ↦ annCash n δ (X σ (T 0) ω) * max (X σ (T 0) ω - K) 0
        / CMS.annuityRandom δ (swapCurve X b (T 0)) (Finset.Icc 1 n) ω)
      (swapAnnuityMeasure Q D X b T n δ)) :
    (cashSettledPayerSwaption σ η (T 0) K).value Q D X
      ≤ (∑ j ∈ Finset.range n, (1 + δ * K) ^ (-(j : ℤ)))
          / (1 + ∑ i ∈ (Finset.Icc 1 n).erase n, c i)
        * (payerSwaption b (T 0) n δ K).value Q D X := by
  have hδ : 0 < δ := h.swap.δ_pos
  have hapos : (0 : ℝ) < annuity δ (fun i ↦ zeroCurve Q D (T i)) (Finset.Icc 1 n) :=
    h.swap.annuity0_pos
  have hac : swapAnnuityMeasure Q D X b T n δ ≪ Q := withDensity_absolutelyContinuous _ _
  have hSx : X σ (T 0) =ᵐ[swapAnnuityMeasure Q D X b T n δ]
      fun ω ↦ CMS.cmsCurveRate 1 δ (∑ i ∈ (Finset.Icc 1 n).erase n, c i)
        (X (b n) (T 0) ω) :=
    hac.ae_eq (h.swap.rate_eq_cmsCurveRate hc)
  have hAx : CMS.annuityRandom δ (swapCurve X b (T 0)) (Finset.Icc 1 n)
      =ᵐ[swapAnnuityMeasure Q D X b T n δ]
      fun ω ↦ δ * ((∑ i ∈ (Finset.Icc 1 n).erase n, c i) + X (b n) (T 0) ω) :=
    hac.ae_eq (h.swap.annuity_ae_eq hc)
  have hbound : ∀ᵐ ω ∂(swapAnnuityMeasure Q D X b T n δ),
      annCash n δ (X σ (T 0) ω) * max (X σ (T 0) ω - K) 0
        / CMS.annuityRandom δ (swapCurve X b (T 0)) (Finset.Icc 1 n) ω
      ≤ (∑ j ∈ Finset.range n, (1 + δ * K) ^ (-(j : ℤ)))
          / (1 + ∑ i ∈ (Finset.Icc 1 n).erase n, c i)
        * max (X σ (T 0) ω - K) 0 := by
    filter_upwards [hSx, hAx] with ω hω hAω
    have hxpos : 0 < X (b n) (T 0) ω :=
      h.swap.bond_pos ω n (Finset.mem_Icc.2 ⟨h.swap.n_pos, le_rfl⟩)
    rw [hω, hAω]
    exact annCash_pay_div_annuity_le hδ hC hK hxpos
  have hmono : ∫ ω, annCash n δ (X σ (T 0) ω) * max (X σ (T 0) ω - K) 0
        / CMS.annuityRandom δ (swapCurve X b (T 0)) (Finset.Icc 1 n) ω
      ∂(swapAnnuityMeasure Q D X b T n δ)
      ≤ (∑ j ∈ Finset.range n, (1 + δ * K) ^ (-(j : ℤ)))
          / (1 + ∑ i ∈ (Finset.Icc 1 n).erase n, c i)
        * ∫ ω, max (X σ (T 0) ω - K) 0 ∂(swapAnnuityMeasure Q D X b T n δ) := by
    rw [← integral_const_mul ((∑ j ∈ Finset.range n, (1 + δ * K) ^ (-(j : ℤ)))
      / (1 + ∑ i ∈ (Finset.Icc 1 n).erase n, c i))]
    exact integral_mono_ae hg (hf.const_mul _) hbound
  rw [value_cashSettledPayerSwaption h K, value_payerSwaption h.swap K]
  calc annuity δ (fun i ↦ zeroCurve Q D (T i)) (Finset.Icc 1 n)
        * ∫ ω, annCash n δ (X σ (T 0) ω) * max (X σ (T 0) ω - K) 0
            / CMS.annuityRandom δ (swapCurve X b (T 0)) (Finset.Icc 1 n) ω
          ∂(swapAnnuityMeasure Q D X b T n δ)
      ≤ annuity δ (fun i ↦ zeroCurve Q D (T i)) (Finset.Icc 1 n)
          * ((∑ j ∈ Finset.range n, (1 + δ * K) ^ (-(j : ℤ)))
              / (1 + ∑ i ∈ (Finset.Icc 1 n).erase n, c i)
            * ∫ ω, max (X σ (T 0) ω - K) 0 ∂(swapAnnuityMeasure Q D X b T n δ)) :=
        mul_le_mul_of_nonneg_left hmono hapos.le
    _ = (∑ j ∈ Finset.range n, (1 + δ * K) ^ (-(j : ℤ)))
          / (1 + ∑ i ∈ (Finset.Icc 1 n).erase n, c i)
        * (annuity δ (fun i ↦ zeroCurve Q D (T i)) (Finset.Icc 1 n)
          * ∫ ω, max (X σ (T 0) ω - K) 0 ∂(swapAnnuityMeasure Q D X b T n δ)) := by
      ring

/-- **The cash-settled payer swaption is worth at most the physically settled one**, in a
one-factor swap model, under the deterministic strike condition
`∑ⱼ₌₀ⁿ⁻¹ (1 + δ·K)⁻ʲ ≤ 1 + C` — satisfied at every strike for one period (`n = 1`, where the
factor is `1` and the two settlements coincide). The condition is a genuine restriction in
general: without it the comparison can fail (on a near-flat curve at a small strike the
dominance factor exceeds one). -/
theorem value_cashSettledPayerSwaption_le (h : CashSettledModel Q 𝓕 D X σ η b T n δ)
    {c : ℕ → ℝ}
    (hc : ∀ i ∈ (Finset.Icc 1 n).erase n, ∀ᵐ ω ∂Q, X (b i) (T 0) ω = c i)
    (hC : 0 ≤ ∑ i ∈ (Finset.Icc 1 n).erase n, c i) (K : ℝ) (hK : 0 ≤ K)
    (hcond : (∑ j ∈ Finset.range n, (1 + δ * K) ^ (-(j : ℤ)))
      ≤ 1 + ∑ i ∈ (Finset.Icc 1 n).erase n, c i)
    (hf : Integrable (fun ω ↦ max (X σ (T 0) ω - K) 0)
      (swapAnnuityMeasure Q D X b T n δ))
    (hg : Integrable (fun ω ↦ annCash n δ (X σ (T 0) ω) * max (X σ (T 0) ω - K) 0
        / CMS.annuityRandom δ (swapCurve X b (T 0)) (Finset.Icc 1 n) ω)
      (swapAnnuityMeasure Q D X b T n δ)) :
    (cashSettledPayerSwaption σ η (T 0) K).value Q D X
      ≤ (payerSwaption b (T 0) n δ K).value Q D X := by
  have hd := value_cashSettledPayerSwaption_le_mul h hc hC K hK hf hg
  refine le_trans hd ?_
  have hvpos : 0 ≤ (payerSwaption b (T 0) n δ K).value Q D X := by
    rw [value_payerSwaption h.swap K]
    refine mul_nonneg h.swap.annuity0_pos.le (integral_nonneg fun _ ↦ le_max_right _ _)
  have hHle : (∑ j ∈ Finset.range n, (1 + δ * K) ^ (-(j : ℤ)))
        / (1 + ∑ i ∈ (Finset.Icc 1 n).erase n, c i) ≤ 1 :=
    (div_le_one (show (0:ℝ) < 1 + ∑ i ∈ (Finset.Icc 1 n).erase n, c i from by linarith)).2 hcond
  calc (∑ j ∈ Finset.range n, (1 + δ * K) ^ (-(j : ℤ)))
        / (1 + ∑ i ∈ (Finset.Icc 1 n).erase n, c i)
      * (payerSwaption b (T 0) n δ K).value Q D X
      ≤ 1 * (payerSwaption b (T 0) n δ K).value Q D X :=
        mul_le_mul_of_nonneg_right hHle hvpos
    _ = (payerSwaption b (T 0) n δ K).value Q D X := by rw [one_mul]

end MathFin
