/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# The fair forward strike in a rough Heston market

A desk takes a fractional Heston solution with nonnegative variance under a candidate pricing law. Its stock
pays no dividends, and its bank account accrues at a constant rate. If the integrated variance
satisfies Novikov's condition, the law prices this market: the discounted stock is a true
martingale. A contract delivering one share against cash at maturity is then worth zero exactly
at the cost-of-carry strike. This conclusion does not use the distribution of the terminal spot,
set `H = 1/2`, or assume that volatility of variance is zero.

The solution, equivalence with the reference measure, and exponential variance moment are inputs;
this example does not establish them or give the characteristic function needed for vanilla calls.
-/

@[expose] public section

noncomputable section

namespace MathFinLib.Examples.RoughHestonPricing

open MeasureTheory ProbabilityTheory MathFinLib.Contracts MathFinLib.FilteredIto MathFinLib.Heston
open MathFinLib.ItoIntegralL2 (timeMeasure)
open scoped NNReal ENNReal

/-- **A rough Heston desk's fair forward strike.** For a given state satisfying the stated
Novikov condition, the unique zero-value delivery strike is `S₀ exp(r T)`. The asset and
constant-rate bank account are those of the existing contract market. -/
theorem forward_at_cost_of_carry {Ω : Type*} [mΩ : MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {M : Market Unit Ω} {B : Fin 2 → ℝ≥0 → Ω → ℝ}
    {hB : IsBrownianFamily B M.𝓕 Q} {T : ℝ≥0} {H x₀ v₀ : ℝ} {p : Parameters}
    {Z : ℝ≥0 → Ω → Fin 2 → ℝ}
    (hZ : IsRoughHestonState H p hB T x₀ v₀ Z) (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hρ : |p.rho| ≤ 1) (hn : ∀ᵐ ω ∂Q, ∀ t ≤ T, 0 ≤ Z t ω 1)
    (hNov : ∫⁻ ω, ENNReal.ofReal (Real.exp (2⁻¹ *
      ∫ u in Set.Ioc 0 T, Z u ω 1 ∂timeMeasure)) ∂Q ≠ ∞)
    (hQ : IsEquivProbMeasure M.P Q) (hq : p.q = 0) (hN : M.IsMoneyMarket p.r)
    (hS : ∀ t ≤ T, M.asset () t =ᵐ[Q] fun ω ↦ Real.exp (Z t ω 0)) (F : ℝ) :
    M.IsPricingMeasure T Q ∧
      (M.price Q (.pay T (.sub (.obs () T) (.const F))) = 0 ↔
        F = Real.exp (x₀ + p.r * (T : ℝ))) := by
  have hmarket := hZ.isPricingMeasure_of_novikov hBc hρ hn hNov hQ hq hN hS
  have hN₀ (ω : Ω) : M.numeraire 0 ω = 1 := by simp [hN.numeraire_eq]
  have hS₀ : ∀ᵐ ω ∂Q, M.asset () 0 ω = Real.exp x₀ := by
    filter_upwards [hS 0 zero_le, IsVolterraSolution.zero_ae hBc hZ] with ω he hs
    exact he.trans (congrArg Real.exp (congrFun hs (0 : Fin 2)))
  have hconst : M.deflator T = fun _ ↦ Real.exp (-p.r * (T : ℝ)) :=
    funext (Market.deflator_of_numeraire_exp hN T)
  have hD : Integrable (M.deflator T) Q := by rw [hconst]; exact integrable_const _
  have hZCB : M.price Q (zeroCouponBond T) = Real.exp (-p.r * (T : ℝ)) := by
    rw [M.price_zeroCouponBond, hconst, integral_const, probReal_univ, one_smul]
  have hZCB₀ : M.price Q (zeroCouponBond T) ≠ 0 := by rw [hZCB]; exact (Real.exp_pos _).ne'
  have hstrike : Real.exp x₀ / Real.exp (-p.r * (T : ℝ)) = Real.exp (x₀ + p.r * (T : ℝ)) := by
    rw [← Real.exp_sub]
    congr 1
    ring
  refine ⟨hmarket, (Market.price_forward_eq_zero_iff hD
    (hmarket.integrable_deflator_mul_asset hN₀ ()) hZCB₀ F).trans ?_⟩
  rw [hmarket.price_pay_obs_of_ae_eq hN₀ () hS₀ le_rfl, hZCB, hstrike]

end MathFinLib.Examples.RoughHestonPricing
