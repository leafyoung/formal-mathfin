/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# The terminal slope of inventory quote skew

With symmetric sides and no linear inventory term, the bid and ask offsets coincide at expiry.
Their half-difference's terminal time derivative is proportional to inventory, risk aversion
and the variance per unit time of the deflated price move.
The result holds for either common exponential-intensity quote constant. It does not verify a
trading strategy against the stochastic control problem.

## Main results

* `InventoryQuoteSkew.hasDerivAt_skew_terminal`: the terminal time derivative of the quote
  half-difference is `γ q Var[ΔS; Q] / T`.
* `InventoryQuoteSkew.riskNeutral_optimal_offsets_skew`: under the risk-neutral fill objective,
  the two strictly optimal offsets have the stated signed inventory half-difference.

## References

* [Bergault et al., *Closed-form approximations in multi-asset market
  making*][BergaultEtAlMarketMaking], Propositions 1 and 2.

## Tags

market making, quote skew, inventory risk, covariance rate, worked example, MSC 91G80, JEL G14
-/

@[expose] public section

namespace MathFinLib.Examples.InventoryQuoteSkew

open Matrix MeasureTheory ProbabilityTheory
open scoped NNReal

/-- With `B = 0`, the terminal derivative of the ask offset minus the bid offset, divided by
two, is inventory times risk aversion
and the covariance rate of the deflated mid-price. Thus the local skew sensitivity is the same
for CARA and risk-neutral fill objectives with a common quote constant on the two sides. -/
theorem hasDerivAt_skew_terminal {Ω : Type*} {mΩ : MeasurableSpace Ω} {M : Market (Fin 1) Ω}
    {T : ℝ≥0} {Q : Measure Ω} {C₀ : Matrix (Fin 1) (Fin 1) ℝ}
    (hC : M.HasCovarianceRate T Q fun _ _ ↦ C₀) (hQ : M.IsPricingMeasure T Q) (hT : 0 < T)
    {d γ : ℝ} (hd : 0 < d) (hγ : 0 ≤ γ) (z c q : ℝ) :
    let g : Fin 1 → ℝ := fun _ ↦ Real.sqrt (γ * d * C₀ 0 0)
    let A := fun s ↦ mmMatrixValueCoeff (fun _ ↦ d) (isHermitian_diagonal g) (T : ℝ) s 0 0
    HasDerivAt (fun s ↦ (mmQuoteAsk A (fun _ ↦ 0) z c s q - mmQuoteBid A (fun _ ↦ 0) z c s q) / 2)
      (γ * q * (Var[fun ω ↦ M.deflated 0 T ω - M.deflated 0 0 ω; Q] / (T : ℝ))) (T : ℝ) := by
  intro g A
  have hAt : A (T : ℝ) = 0 := by
    have h := mmMatrixValueCoeff_terminal (fun _ ↦ d) (isHermitian_diagonal g) (T : ℝ)
    exact congrArg (fun N : Matrix (Fin 1) (Fin 1) ℝ ↦ N 0 0) h
  have hA : HasDerivAt A (2 * d * A (T : ℝ) ^ 2 - γ * C₀ 0 0 / 2) (T : ℝ) :=
    hC.hasDerivAt_mmMatrixValueCoeff_fin_one hQ hT hd hγ (T : ℝ)
  have hSkew : (fun s ↦
      (mmQuoteAsk A (fun _ ↦ 0) z c s q - mmQuoteBid A (fun _ ↦ 0) z c s q) / 2) =
      fun s ↦ A s * (-2 * q) := by
    funext s
    rw [mmSkew_linear]
    ring
  have hT' : (T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  rw [hSkew, hC.variance_deflated_gain_fin_one hQ hT, mul_div_cancel_right₀ _ hT']
  apply (hA.mul_const (-2 * q)).congr_deriv
  rw [hAt]
  ring

/-- The ask and bid **offsets** each strictly maximize their own risk-neutral fill objective.
Their half-difference is the displacement of the quote midpoint from the original mid-price,
not the quoted half-spread. The reservation gain is computed from the matrix value ansatz;
the quoting coefficient uses the variance in that same market. -/
theorem riskNeutral_optimal_offsets_skew {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {M : Market (Fin 1) Ω} {T : ℝ≥0} {Q : Measure Ω} {C₀ : Matrix (Fin 1) (Fin 1) ℝ}
    (hC : M.HasCovarianceRate T Q fun _ _ ↦ C₀) (hQ : M.IsPricingMeasure T Q) (hT : 0 < T)
    {d γ z k : ℝ} (hd : 0 < d) (hγ : 0 < γ) (hz : 0 < z) (hk : 0 < k) (t q : ℝ) :
    let g : Fin 1 → ℝ := fun _ ↦ Real.sqrt (γ * d * C₀ 0 0)
    let A := fun s ↦ mmMatrixValueCoeff (fun _ ↦ d) (isHermitian_diagonal g) (T : ℝ) s 0 0
    let v := Var[fun ω ↦ M.deflated 0 T ω - M.deflated 0 0 ω; Q] / (T : ℝ)
    let Avar := fun s ↦ riccatiCoeff (Real.sqrt (γ * d * v)) (T : ℝ) s / (2 * d)
    let θ := fun x ↦ -A t * x ^ 2
    let F := fun (bid : Bool) δ ↦
      Real.exp (-(k * δ)) * (δ - (θ q - θ (if bid then q + z else q - z)) / z)
    let opt := fun (bid : Bool) ↦ if bid then mmQuoteBid Avar (fun _ ↦ 0) z (quoteConstB k) t q
      else mmQuoteAsk Avar (fun _ ↦ 0) z (quoteConstB k) t q
    (∀ bid δ, δ ≠ opt bid → F bid δ < F bid (opt bid)) ∧
      (opt false - opt true) / 2 = -2 * Avar t * q := by
  intro g A v Avar θ F opt
  constructor
  · intro bid δ hδ
    have hm := hC.objective_lt_at_mmQuote_fin_one hQ hT hd hγ hz hk
      (ξ := 0) (Or.inl rfl) (fun _ ↦ 0) (fun _ ↦ 0) t q bid
    have hs : ∀ δ, δ ≠ opt bid → F bid δ < F bid (opt bid) := by
      simpa only [g, A, v, Avar, θ, F, opt, if_pos rfl, if_true, zero_mul, sub_zero] using hm
    exact hs δ hδ
  · change (mmQuoteAsk Avar (fun _ ↦ 0) z (quoteConstB k) t q -
        mmQuoteBid Avar (fun _ ↦ 0) z (quoteConstB k) t q) / 2 = -2 * Avar t * q
    rw [mmSkew_linear]
    ring

end MathFinLib.Examples.InventoryQuoteSkew
