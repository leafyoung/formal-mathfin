/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla, Yang Ye, Raphael Coelho
-/
module

public import MathFinLib.Pricing.ContinuousSelfFinancing
public import MathFinLib.Probability.Brownian.SDE.LinearEquation
public import MathFinLib.Probability.Martingales.ChangeOfMeasure

/-!
# Self-financing trading does not depend on the numéraire

Holdings are self-financing in the prices `Sⁱ` if and only if they are self-financing in the prices
`Sⁱ / N`, for an Itô process `N` that almost surely has no zero on `[0, T]`. The market has finitely
many assets and a finite Brownian family; `N` may be a bank account, a bond, a stock, or a process
that is not traded.

The reason is the product rule. If `dV = ∑ᵢ φⁱ dSⁱ` and `V = ∑ᵢ φⁱ Sⁱ`, then for every Itô process
`M` the rule for `d(VM)` is the sum of `φⁱ` times the rule for `d(SⁱM)`, with the covariation terms
included. The quotient is the case `M = 1/N`, and the converse is the case `M = N`.

## Which gains have to be integrable

`IsSelfFinancingPortfolio` asks that the gain of the whole portfolio be integrable along almost
every path: `∑ᵢ φⁱ bⁱ` in `L¹(0, T]` and `∑ᵢ φⁱ σⁱʲ` in `L²(0, T]`. In this form nothing has to be
assumed on the other side: the integrability is carried over by the product rule, in both
directions.

## The numéraire of a market price of risk

Let assets solve `dSⁱ = Sⁱ (aⁱ dt + ∑ⱼ σⁱʲ dBʲ)`, let `ρ` be a short rate and `θ` a market price of
risk, `∑ⱼ σⁱʲ θʲ = aⁱ - ρ`, and let `dN = N ((ρ + ∑ⱼ (θʲ)²) dt + ∑ⱼ θʲ dBʲ)`. Then no asset and no
self-financing wealth has a drift in units of `N`. For bounded predictable `σ` and `θ`, and under
integrability at time zero, the prices in units of `N` are martingales, and the measure with density
the bank account divided by `N`, normalised at time zero, is an equivalent martingale measure for
the prices in units of the account.

## Main results

* `isSelfFinancingPortfolio_div_iff`: invariance under a change of numéraire.
* `isSelfFinancingPortfolio_option_iff`: with holdings in the numéraire, the deflated wealth moves
  only through the other deflated assets.
* `isSelfFinancingPortfolio_bank_iff`: the bank account as numéraire.
* `div_driftless`, `wealth_div_driftless`: a process with a market price of risk and a
  self-financing wealth have no drift in units of `N`.
* `exists_isLocalMartingale_wealth_div`, `exists_supermartingale_wealth_div`: the wealth in units of
  `N` is a local martingale, and a supermartingale if it is nonnegative with an integrable initial
  value.
* `exists_martingale_asset_div`: an asset in units of `N` is a martingale.
* `isEMM_asset_div_bank`: the equivalent martingale measure.

## References

* [S. E. Shreve, *Stochastic Calculus for Finance II: Continuous-Time Models*][ShreveSCFII],
  §4.5 (the discounted portfolio value) and §9.2 (numéraires)
* [H. Geman, N. El Karoui and J.-C. Rochet, *Changes of Numéraire, Changes of Probability Measure
  and Option Pricing*][GemanElKarouiRochet1995]
* [J. M. Harrison and S. R. Pliska, *Martingales and Stochastic Integrals in the Theory of
  Continuous Trading*][HarrisonPliska1981]
* [J. B. Long, *The numeraire portfolio*][Long1990]

## Tags

numéraire, self-financing strategy, discounting, bank account, Itô product rule, market price of
risk, equivalent martingale measure, supermartingale deflator, MSC 91G10, MSC 60G44, MSC 60H05,
JEL G11
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open MathFinLib.FilteredIto
open MathFinLib.ItoLocalMartingale (nullsAlg)
open scoped NNReal ENNReal

namespace MathFinLib.ContinuousMarket

section Portfolio

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {J ι : Type*} [Fintype J] [Fintype ι] {B : J → ℝ≥0 → Ω → ℝ}
  {hB : IsBrownianFamily B ℱ μ} {T : ℝ≥0} {S φ : ι → ℝ≥0 → Ω → ℝ}

variable (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
include hBc

/-! The results below ask that the Brownian paths be continuous and that the null events be known at
time zero. -/

variable (h0 : nullsAlg mΩ μ ≤ ℱ 0)
include h0

/-- **A change of the unit of account keeps the holdings self-financing.** If all prices are
multiplied by one process `M` with an Itô differential, self-financing holdings stay
self-financing (continuous Brownian paths, null events known at time zero). `M` may be an exchange
rate or the reciprocal of a numéraire, and may be zero or negative. -/
theorem IsSelfFinancingPortfolio.mul {M m : ℝ≥0 → Ω → ℝ} {κ : J → ℝ≥0 → Ω → ℝ}
    (h : IsSelfFinancingPortfolio hB T S φ) (hM : HasItoDifferential hB T M m κ) :
    IsSelfFinancingPortfolio hB T (fun i t ω ↦ S i t ω * M t ω) φ := by
  obtain ⟨hφ, b, σ, hS, hV⟩ := h
  refine ⟨hφ, _, _, fun i ↦ (hS i).mul hBc h0 hM, (hV.mul hBc h0 hM).congr
    (ae_of_all _ fun ω t _ ↦ ?_) (ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ ?_)
    fun j ↦ ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ ?_⟩
  · simp only [Finset.sum_mul, mul_assoc]
  · simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm (γ := J)]
    congr 1
    · congr 1 <;> exact Finset.sum_congr rfl fun i _ ↦ by ring
    · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  · simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- **Self-financing does not depend on the numéraire.** Let `N` have an Itô differential
`dN = ν dt + ∑ⱼ ηⱼ dBʲ` and, almost surely, no zero on `[0, T]`; a positive price is the case of
interest. Holdings are self-financing in the prices `Sⁱ` if and only if they are self-financing in
the prices `Sⁱ / N`. `N` may be one of the `Sⁱ`, and need not be.

Nothing is assumed about integrability on either side: that the prices `Sⁱ / N` have Itô
differentials when the `Sⁱ` have, that the gain of the portfolio is integrable in one unit when it
is in the other, and the converses, are part of the statement. The Brownian paths are continuous
and the null events are known at time zero, as for every result of this section. -/
theorem isSelfFinancingPortfolio_div_iff {N ν : ℝ≥0 → Ω → ℝ} {η : J → ℝ≥0 → Ω → ℝ}
    (hN : HasItoDifferential hB T N ν η) (hN0 : ∀ᵐ ω ∂μ, ∀ t ≤ T, N t ω ≠ 0) :
    IsSelfFinancingPortfolio hB T (fun i t ω ↦ S i t ω / N t ω) φ ↔
      IsSelfFinancingPortfolio hB T S φ := by
  refine ⟨fun h ↦ (h.mul hBc h0 hN).congr ?_, fun h ↦ ?_⟩
  · filter_upwards [hN0] with ω h t ht i
    exact div_mul_cancel₀ _ (h t ht)
  · simpa only [div_eq_mul_inv] using h.mul hBc h0 (hN.inv hBc h0 hN0)

/-- **Holdings of the assets and of the numéraire.** With `φⁱ` units of the assets `Sⁱ` and `ψ`
units of the numéraire `N`, which almost surely has no zero on `[0, T]`, the wealth
`V = ψ N + ∑ᵢ φⁱ Sⁱ` is self-financing if and only if the holdings are predictable and the
wealth in units of `N` moves only through the deflated assets: `d(V/N) = ∑ᵢ φⁱ d(Sⁱ/N)`. The
numéraire holdings have dropped out of the gain. The differentials
`d(Sⁱ/N) = bⁱ dt + ∑ⱼ σⁱʲ dBʲ` are given; `HasItoDifferential.div` computes them (continuous
Brownian paths, null events known at time zero). -/
theorem isSelfFinancingPortfolio_option_iff {N ν ψ : ℝ≥0 → Ω → ℝ} {η : J → ℝ≥0 → Ω → ℝ}
    {b : ι → ℝ≥0 → Ω → ℝ} {σ : ι → J → ℝ≥0 → Ω → ℝ}
    (hN : HasItoDifferential hB T N ν η) (hN0 : ∀ᵐ ω ∂μ, ∀ t ≤ T, N t ω ≠ 0)
    (hS : ∀ i, HasItoDifferential hB T (fun t ω ↦ S i t ω / N t ω) (b i) (σ i)) :
    IsSelfFinancingPortfolio hB T (fun k : Option ι ↦ k.elim N S) (fun k ↦ k.elim ψ φ) ↔
      (IsStronglyPredictable ℱ ψ ∧ ∀ i, IsStronglyPredictable ℱ (φ i)) ∧
      HasItoDifferential hB T (fun t ω ↦ (ψ t ω * N t ω + ∑ i, φ i t ω * S i t ω) / N t ω)
        (fun s ω ↦ ∑ i, φ i s ω * b i s ω) fun j s ω ↦ ∑ i, φ i s ω * σ i j s ω := by
  have hprice (k : Option ι) : HasItoDifferential hB T
      (fun t ω ↦ (k.elim N S : ℝ≥0 → Ω → ℝ) t ω / N t ω) (k.elim (fun _ _ ↦ 0) b)
      (k.elim (fun _ _ _ ↦ 0) σ) := by
    cases k with
    | none =>
      refine (HasItoDifferential.const hB hBc T 1).congr ?_
        (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl)
        fun _ ↦ ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl
      filter_upwards [hN0] with ω h t ht
      exact (div_self (h t ht)).symm
    | some i => exact hS i
  rw [← isSelfFinancingPortfolio_div_iff hBc h0 hN hN0, isSelfFinancingPortfolio_iff hBc hprice,
    Option.forall]
  simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, mul_zero, zero_add, add_div,
    Finset.sum_div, mul_div_assoc]

/-- **The bank account as numéraire.** Let `dN = r N dt` be a bank account that almost surely has no
zero on `[0, T]`, with a short rate `r`, and `dSⁱ = bⁱ dt + ∑ⱼ σⁱʲ dBʲ`. Only the product `r N` is
used of the rate: it has a predictable version integrable in time. Predictable holdings `φ` of the
assets and `ψ` of the account are self-financing if and only if the discounted wealth satisfies
`d(V/N) = ∑ᵢ φⁱ (bⁱ - r Sⁱ)/N dt + ∑ⱼ (∑ᵢ φⁱ σⁱʲ/N) dBʲ`, which is `∑ᵢ φⁱ d(Sⁱ/N)` (continuous
Brownian paths, null events known at time zero). -/
theorem isSelfFinancingPortfolio_bank_iff {N r ψ : ℝ≥0 → Ω → ℝ} {b : ι → ℝ≥0 → Ω → ℝ}
    {σ : ι → J → ℝ≥0 → Ω → ℝ}
    (hN : HasItoDifferential hB T N (fun s ω ↦ r s ω * N s ω) fun _ _ _ ↦ 0)
    (hN0 : ∀ᵐ ω ∂μ, ∀ t ≤ T, N t ω ≠ 0)
    (hS : ∀ i, HasItoDifferential hB T (S i) (b i) (σ i)) :
    IsSelfFinancingPortfolio hB T (fun k : Option ι ↦ k.elim N S) (fun k ↦ k.elim ψ φ) ↔
      (IsStronglyPredictable ℱ ψ ∧ ∀ i, IsStronglyPredictable ℱ (φ i)) ∧
      HasItoDifferential hB T (fun t ω ↦ (ψ t ω * N t ω + ∑ i, φ i t ω * S i t ω) / N t ω)
        (fun s ω ↦ ∑ i, φ i s ω * ((b i s ω - r s ω * S i s ω) / N s ω))
        fun j s ω ↦ ∑ i, φ i s ω * (σ i j s ω / N s ω) := by
  refine isSelfFinancingPortfolio_option_iff hBc h0 hN hN0 fun i ↦
    ((hS i).div hBc h0 hN hN0).congr (ae_of_all _ fun _ _ _ ↦ rfl) ?_
      fun j ↦ ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ by simp
  filter_upwards [hN0] with ω h
  refine (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_
  have := h s hs.2
  simp only [mul_zero, Finset.sum_const_zero, zero_div, add_zero]
  field_simp

/-! ### The numéraire of a market price of risk -/

section MarketPriceOfRisk

variable {ρ N : ℝ≥0 → Ω → ℝ} {θ : J → ℝ≥0 → Ω → ℝ}
  (hN : HasItoDifferential hB T N (fun s ω ↦ N s ω * (ρ s ω + ∑ j, θ j s ω ^ 2))
    fun j s ω ↦ N s ω * θ j s ω)
include hN

/-- **A process with a market price of risk has no drift in units of `N`.** Let
`dX = a dt + ∑ⱼ bʲ dBʲ` and `dN = N ((ρ + ∑ⱼ (θʲ)²) dt + ∑ⱼ θʲ dBʲ)`, with `N` almost surely
without zeros on `[0, T]`. If `∑ⱼ bʲ θʲ = a - ρ X`, then `d(X/N) = ∑ⱼ (bʲ - X θʲ)/N dBʲ`
(continuous Brownian paths, null events known at time zero). -/
theorem div_driftless {X a : ℝ≥0 → Ω → ℝ} {b : J → ℝ≥0 → Ω → ℝ}
    (hX : HasItoDifferential hB T X a b) (hN0 : ∀ᵐ ω ∂μ, ∀ t ≤ T, N t ω ≠ 0)
    (hθ : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, ∑ j, b j s ω * θ j s ω = a s ω - ρ s ω * X s ω) :
    HasItoDifferential hB T (fun t ω ↦ X t ω / N t ω) (fun _ _ ↦ 0)
      fun j s ω ↦ (b j s ω - X s ω * θ j s ω) / N s ω := by
  refine (hX.div hBc h0 hN hN0).congr (ae_of_all _ fun _ _ _ ↦ rfl) ?_ fun j ↦ ?_
  · filter_upwards [hN0, hθ] with ω h1 h2
    filter_upwards [ae_restrict_mem measurableSet_Ioc, h2] with s hs h3
    have hNs := h1 s hs.2
    have h4 (j : J) : (X s ω / N s ω * (N s ω * θ j s ω) - b j s ω) * (N s ω * θ j s ω)
        = N s ω * (X s ω * θ j s ω ^ 2 - b j s ω * θ j s ω) := by
      field_simp
    simp only [h4, ← Finset.mul_sum, Finset.sum_sub_distrib, h3]
    field_simp
    ring
  · filter_upwards [hN0] with ω h1
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hNs := h1 s hs.2
    field_simp

/-- `div_driftless` for a price `dX = X (α dt + ∑ⱼ ηʲ dBʲ)`. -/
private theorem div_driftless_price {X α : ℝ≥0 → Ω → ℝ} {η : J → ℝ≥0 → Ω → ℝ}
    (hX : HasItoDifferential hB T X (fun s ω ↦ X s ω * α s ω) fun j s ω ↦ X s ω * η j s ω)
    (hN0 : ∀ᵐ ω ∂μ, ∀ t ≤ T, N t ω ≠ 0)
    (hθ : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, ∑ j, η j s ω * θ j s ω = α s ω - ρ s ω) :
    HasItoDifferential hB T (fun t ω ↦ X t ω / N t ω) (fun _ _ ↦ 0)
      fun j s ω ↦ (η j s ω - θ j s ω) * (X s ω / N s ω) := by
  refine (div_driftless hBc h0 hN hX hN0 ?_).congr (ae_of_all _ fun _ _ _ ↦ rfl)
    (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl)
    fun j ↦ ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ by ring
  filter_upwards [hθ] with ω h1
  filter_upwards [h1] with s h2
  simp only [mul_assoc, ← Finset.mul_sum, h2]
  ring

variable {S a φ : ι → ℝ≥0 → Ω → ℝ} {σ : ι → J → ℝ≥0 → Ω → ℝ}

section Wealth

variable (hS : ∀ i, HasItoDifferential hB T (S i) (fun s ω ↦ S i s ω * a i s ω)
    fun j s ω ↦ S i s ω * σ i j s ω)
  (hθ : ∀ i, ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, ∑ j, σ i j s ω * θ j s ω = a i s ω - ρ s ω)
  (hφ : IsSelfFinancingPortfolio hB T S φ)
include hS hθ hφ

/-- **A self-financing wealth in units of `N` has no drift.** The holdings are self-financing in
the prices `Sⁱ / N` as well (`isSelfFinancingPortfolio_div_iff`), and those have no drift
(`div_driftless`). Neither `σ`, `a` nor `θ` is assumed bounded. -/
theorem wealth_div_driftless (hN0 : ∀ᵐ ω ∂μ, ∀ t ≤ T, N t ω ≠ 0) :
    HasItoDifferential hB T (fun t ω ↦ (∑ i, φ i t ω * S i t ω) / N t ω) (fun _ _ ↦ 0)
      fun j s ω ↦ ∑ i, φ i s ω * ((σ i j s ω - θ j s ω) * (S i s ω / N s ω)) := by
  refine ((isSelfFinancingPortfolio_iff hBc fun i ↦
    div_driftless_price hBc h0 hN (hS i) hN0 (hθ i)).1
    ((isSelfFinancingPortfolio_div_iff hBc h0 hN hN0).2 hφ)).2.congr
    (ae_of_all _ fun ω t _ ↦ ?_) (ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ by simp)
    fun _ ↦ ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl
  simp only [Finset.sum_div, mul_div_assoc]

/-- **A self-financing wealth in units of `N` is a local martingale.** Almost surely the ratio,
stopped at the horizon, agrees at all times with a continuous adapted local martingale (continuous
Brownian paths, null events known at time zero). -/
theorem exists_isLocalMartingale_wealth_div (hN0 : ∀ᵐ ω ∂μ, ∀ t ≤ T, N t ω ≠ 0) :
    ∃ Y : ℝ≥0 → Ω → ℝ, IsLocalMartingale Y ℱ μ ∧ StronglyAdapted ℱ Y ∧
      (∀ ω, Continuous fun t ↦ Y t ω) ∧
      ∀ᵐ ω ∂μ, ∀ t, (∑ i, φ i (min t T) ω * S i (min t T) ω) / N (min t T) ω = Y t ω :=
  (wealth_div_driftless hBc h0 hN hS hθ hφ hN0).exists_isLocalMartingale_of_drift_eq_zero h0 hBc

/-- **The numéraire property.** A self-financing wealth which is nonnegative up to the horizon, with
an integrable initial value in units of `N > 0`, is a supermartingale in units of `N` (continuous
Brownian paths, null events known at time zero). -/
theorem exists_supermartingale_wealth_div (hN0 : ∀ᵐ ω ∂μ, ∀ t ≤ T, 0 < N t ω)
    (hV : ∀ᵐ ω ∂μ, ∀ t ≤ T, 0 ≤ ∑ i, φ i t ω * S i t ω)
    (hi : Integrable (fun ω ↦ (∑ i, φ i 0 ω * S i 0 ω) / N 0 ω) μ) :
    ∃ Y : ℝ≥0 → Ω → ℝ, IsLocalMartingale Y ℱ μ ∧ Supermartingale Y ℱ μ ∧
      (∀ ω, Continuous fun t ↦ Y t ω) ∧
      ∀ᵐ ω ∂μ, ∀ t, (∑ i, φ i (min t T) ω * S i (min t T) ω) / N (min t T) ω = Y t ω := by
  refine (wealth_div_driftless hBc h0 hN hS hθ hφ
    (hN0.mono fun ω h t ht ↦ (h t ht).ne')).exists_supermartingale_of_drift_eq_zero h0 hBc ?_ hi
  filter_upwards [hN0, hV] with ω h1 h2 t ht
  exact div_nonneg (h2 t ht) (h1 t ht).le

end Wealth

/-- A price in units of `N` is its initial value times a positive martingale from one. -/
private theorem exists_martingale_price_div_eq_mul {X α : ℝ≥0 → Ω → ℝ} {η : J → ℝ≥0 → Ω → ℝ}
    (hX : HasItoDifferential hB T X (fun s ω ↦ X s ω * α s ω) fun j s ω ↦ X s ω * η j s ω)
    (hN0 : ∀ᵐ ω ∂μ, ∀ t ≤ T, N t ω ≠ 0)
    (hθ : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, ∑ j, η j s ω * θ j s ω = α s ω - ρ s ω)
    (hv : ∀ j, PredictableMemLp ℱ μ T 2 fun s ω ↦ η j s ω - θ j s ω) {K : ℝ}
    (hK : CondIntegralLE ℱ μ T (fun s ω ↦ ∑ j, (η j s ω - θ j s ω) ^ 2) K) :
    ∃ E : ℝ≥0 → Ω → ℝ, Martingale E ℱ μ ∧ (∀ ω, Continuous fun t ↦ E t ω) ∧
      (∀ t ω, 0 < E t ω) ∧ (∀ ω, E 0 ω = 1) ∧
      ∀ᵐ ω ∂μ, ∀ t, X (min t T) ω / N (min t T) ω = X 0 ω / N 0 ω * E t ω :=
  (div_driftless_price hBc h0 hN hX hN0 hθ).exists_martingale_eq_mul hBc h0 hv hK

/-- **A price in units of `N` is a martingale.** Let `dX = X (α dt + ∑ⱼ ηʲ dBʲ)` with the market
price of risk `θ`, that is `∑ⱼ ηʲ θʲ = α - ρ`. Let the `ηʲ - θʲ` be predictable and square
integrable in time with `E[∫_t^T ∑ⱼ (ηʲ - θʲ)² ds | ℱ_t] ≤ K`, and `X_0 / N_0` integrable. Then
almost surely `X / N`, stopped at `T`, agrees at all times with a continuous martingale (continuous
Brownian paths, null events known at time zero). -/
theorem exists_martingale_asset_div {X α : ℝ≥0 → Ω → ℝ} {η : J → ℝ≥0 → Ω → ℝ}
    (hX : HasItoDifferential hB T X (fun s ω ↦ X s ω * α s ω) fun j s ω ↦ X s ω * η j s ω)
    (hN0 : ∀ᵐ ω ∂μ, ∀ t ≤ T, N t ω ≠ 0)
    (hθ : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, ∑ j, η j s ω * θ j s ω = α s ω - ρ s ω)
    (hv : ∀ j, PredictableMemLp ℱ μ T 2 fun s ω ↦ η j s ω - θ j s ω) {K : ℝ}
    (hK : CondIntegralLE ℱ μ T (fun s ω ↦ ∑ j, (η j s ω - θ j s ω) ^ 2) K)
    (hi : Integrable (fun ω ↦ X 0 ω / N 0 ω) μ) :
    ∃ Y : ℝ≥0 → Ω → ℝ, Martingale Y ℱ μ ∧ (∀ ω, Continuous fun t ↦ Y t ω) ∧
      ∀ᵐ ω ∂μ, ∀ t, X (min t T) ω / N (min t T) ω = Y t ω :=
  (div_driftless_price hBc h0 hN hX hN0 hθ).exists_martingale_of_linear_drift_eq_zero hBc h0 hv hK
    hi

omit [Fintype ι] in
/-- **The equivalent martingale measure of the numéraire.** Let `dβ = ρ β dt` be a bank account
and `dSⁱ = Sⁱ (aⁱ dt + ∑ⱼ σⁱʲ dBʲ)`, with `∑ⱼ σⁱʲ θʲ = aⁱ - ρ`, where `σ` and `θ` are predictable
and bounded, `β` and the prices are adapted, `β_0 ≠ 0`, `N` has no zero on `[0, T]` and every
`Sⁱ_0 / β_0` is integrable. Then the measure with density `(β_T / N_T) / (β_0 / N_0)` is a
probability equivalent to `μ`, under which every `Sⁱ / β`, stopped at `T`, is a martingale
(continuous Brownian paths, null events known at time zero). -/
theorem isEMM_asset_div_bank {β : ℝ≥0 → Ω → ℝ}
    (hβ : HasItoDifferential hB T β (fun s ω ↦ ρ s ω * β s ω) fun _ _ _ ↦ 0)
    (hβa : StronglyAdapted ℱ β) (hβ0 : ∀ᵐ ω ∂μ, β 0 ω ≠ 0)
    (hS : ∀ i, HasItoDifferential hB T (S i) (fun s ω ↦ S i s ω * a i s ω)
      fun j s ω ↦ S i s ω * σ i j s ω)
    (hSa : ∀ i, StronglyAdapted ℱ (S i)) (hN0 : ∀ᵐ ω ∂μ, ∀ t ≤ T, N t ω ≠ 0)
    (hθ : ∀ i, ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, ∑ j, σ i j s ω * θ j s ω = a i s ω - ρ s ω)
    (hθp : ∀ j, IsStronglyPredictable ℱ (θ j)) (hσp : ∀ i j, IsStronglyPredictable ℱ (σ i j))
    {C : ℝ} (hθC : ∀ j, ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, |θ j s ω| ≤ C)
    (hσC : ∀ i j, ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, |σ i j s ω| ≤ C)
    (hi : ∀ i, Integrable (fun ω ↦ S i 0 ω / β 0 ω) μ) :
    let Q := μ.withDensity fun ω ↦ ENNReal.ofReal (β T ω / N T ω / (β 0 ω / N 0 ω))
    IsEquivProbMeasure μ Q ∧ ∀ i, IsEMM ℱ μ (fun t ω ↦ S i t ω / β t ω) T Q := by
  intro Q
  have hbdd (u : J → ℝ≥0 → Ω → ℝ) (hu : ∀ j, IsStronglyPredictable ℱ (u j)) (D : ℝ)
      (hD : ∀ j, ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, |u j s ω| ≤ D) :
      (∀ j, PredictableMemLp ℱ μ T 2 (u j)) ∧
        CondIntegralLE ℱ μ T (fun s ω ↦ ∑ j, u j s ω ^ 2) (Fintype.card J * D ^ 2 * T) := by
    refine ⟨fun j ↦ .of_ae_abs_le (hu j) (hD j), .of_le_const (by positivity) ?_⟩
    filter_upwards [ae_all_iff.2 hD] with ω h1
    filter_upwards [ae_all_iff.2 h1] with s h2
    refine (Finset.sum_le_card_nsmul _ _ (D ^ 2) fun j _ ↦ ?_).trans_eq (by simp)
    exact sq_le_sq' (abs_le.1 (h2 j)).1 (abs_le.1 (h2 j)).2
  -- the bank account in units of `N`
  have hb := hbdd (fun j s ω ↦ 0 - θ j s ω) (fun j ↦ by
      have e : (fun s ω ↦ 0 - θ j s ω) = -θ j := by
        funext s ω
        simp
      exact e ▸ (hθp j).neg)
    C fun j ↦ by simpa only [zero_sub, abs_neg] using hθC j
  obtain ⟨Z, hZ, -, hZpos, hZ1, hZe⟩ := exists_martingale_price_div_eq_mul hBc h0 hN (X := β)
    (α := ρ) (η := fun _ _ _ ↦ 0) (hβ.congr (ae_of_all _ fun _ _ _ ↦ rfl)
      (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ mul_comm _ _)
      fun _ ↦ ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ (mul_zero _).symm) hN0
    (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ by simp) hb.1 hb.2
  have hZT : (fun ω ↦ β T ω / N T ω / (β 0 ω / N 0 ω)) =ᵐ[μ] Z T := by
    filter_upwards [hZe, hβ0, hN0] with ω h1 h2 h3
    have h4 := h1 T
    rw [min_self] at h4
    rw [h4, mul_div_cancel_left₀ _ (div_ne_zero h2 (h3 0 zero_le))]
  have hQ : Q = μ.withDensity fun ω ↦ ENNReal.ofReal (Z T ω) :=
    withDensity_congr_ae (hZT.fun_comp ENNReal.ofReal)
  have hequiv : IsEquivProbMeasure μ Q := by
    rw [hQ]
    refine isEquivProbMeasure_withDensity μ (hZpos T) (hZ.integrable T) ?_
    have h := hZ.setIntegral_eq (zero_le : 0 ≤ T) MeasurableSet.univ
    simpa [setIntegral_univ, hZ1] using h.symm
  refine ⟨hequiv, fun i ↦ ⟨hequiv, ?_⟩⟩
  -- the asset in units of `N`
  have hs := hbdd (fun j s ω ↦ σ i j s ω - θ j s ω)
    (fun j ↦ continuous_sub.comp_stronglyMeasurable ((hσp i j).prodMk (hθp j))) (C + C)
    fun j ↦ by
      filter_upwards [hσC i j, hθC j] with ω h1 h2
      filter_upwards [h1, h2] with s h3 h4
      exact (abs_sub _ _).trans (add_le_add h3 h4)
  obtain ⟨E, hE, -, hEpos, hE1, hEe⟩ :=
    exists_martingale_price_div_eq_mul hBc h0 hN (hS i) hN0 (hθ i) hs.1 hs.2
  have hM := hE.mul_of_integrable_bot (fun t ↦ .of_forall fun ω ↦ (hEpos t ω).le)
    (g := fun ω ↦ S i 0 ω / β 0 ω) (by rw [bot_eq_zero]; exact (hSa i 0).div (hβa 0))
    (by simpa only [bot_eq_zero, hE1, mul_one] using hi i)
  have hD (u : ℝ≥0) : StronglyMeasurable[ℱ u] fun ω ↦ S i u ω / β u ω := (hSa i u).div (hβa u)
  have hZD (u : ℝ≥0) (hu : u ≤ T) : (fun ω ↦ Z u ω * (S i u ω / β u ω))
      =ᵐ[μ] fun ω ↦ S i 0 ω / β 0 ω * E u ω := by
    filter_upwards [hZe, hEe, hβ0, hN0] with ω h1 h2 h3 h4
    have h5 := h1 u
    have h6 := h2 u
    rw [min_eq_left hu] at h5 h6
    have hNu := h4 u hu
    have hN00 := h4 0 zero_le
    have h7 : β u ω = β 0 ω / N 0 ω * Z u ω * N u ω := by rw [← h5, div_mul_cancel₀ _ hNu]
    have h8 : S i u ω = S i 0 ω / N 0 ω * E u ω * N u ω := by rw [← h6, div_mul_cancel₀ _ hNu]
    have := (hZpos u ω).ne'
    rw [h7, h8]
    field_simp
  rw [hQ]
  exact martingale_min_withDensity_of_ae_martingale T (fun ω ↦ (hZpos T ω).le) hD hZ hM hZD

end MarketPriceOfRisk

end Portfolio

end MathFinLib.ContinuousMarket
