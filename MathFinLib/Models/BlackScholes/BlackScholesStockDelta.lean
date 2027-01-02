/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, Yang Ye
-/
module

public import MathFinLib.Models.BlackScholes.BlackScholesHedge
public import MathFinLib.Models.BlackScholes.BlackScholesStockHedge

/-!
# The holdings that replicate the Black–Scholes call and put in the stock are their deltas

`europeanCall_hedge_in_stock` (`BlackScholesStockHedge`) gives a unique holding `ψ` in the
discounted stock, in the `L²` integral against `stockVol`, whose terminal wealth is the call's
discounted payoff at initial wealth `bsCallPrice`. `europeanCall_deltaHedge` (`BlackScholesHedge`)
gives the delta hedge as an Itô differential on `[0, T]`. This file joins the two: `ψ` is the delta
`Φ(d₁(S_t, T − t))` (`hedgeDelta`), almost everywhere for the bracket measure of the stock.

* The integrand `Δ σ S̃` of the delta hedge is predictable, and bounded in absolute value by the
  volatility `σ S̃` of the stock, so it is square-integrable on `(0, T] × Ω`
  (`memLp_two_deltaHedge`). A differential with a square-integrable coefficient and no drift is an
  `L²` Itô integral (`HasItoDifferential.ae_eq_add_itoProcessCLM`), so at every date the discounted
  call price is `bsCallPrice` plus the `L²` integral of `Δ σ S̃` up to that date
  (`discounted_bsCallPrice_ae_eq`), and at `T` this is the discounted payoff
  (`europeanCall_payoff_eq_value_add_itoIntegral`).
* A holding `ψ` with the same terminal wealth has `ψ φ` and the class of `Δ σ S̃` equal, by
  injectivity of the Itô isometry, hence `ψ = Δ` wherever `φ = σ S̃ ≠ 0`
  (`ae_eq_hedgeDelta_of_replicates`).
* The put's holding is the call's less one share, by put–call parity: one share held to `T` gains
  the increment of the discounted stock, so the put is replicated from `bsPutPrice` by `Δ − 1`
  (`europeanPut_hedge_in_stock_eq_delta`).

## Main definitions

* `deltaHedgeLp` is the class of `Δ σ S̃` in `L²(trimMeasureT T)`.

## Main results

* `BlackScholes.discounted_bsCallPrice_ae_eq`: the discounted call price at a date is `bsCallPrice`
  plus the `L²` Itô integral of `Δ σ S̃` up to that date.
* `BlackScholes.europeanCall_payoff_eq_value_add_itoIntegral`: the same at the maturity, for the
  discounted payoff of the contract.
* `BlackScholes.europeanCall_hedge_in_stock_eq_delta`: the holding that replicates the call in the
  stock exists and is unique, and every replicating holding is `Φ(d₁(S_t, T − t))` almost
  everywhere for the bracket measure.
* `BlackScholes.europeanPut_hedge_in_stock_eq_delta`: the holding that replicates the put in the
  stock exists and is unique, and every replicating holding is `Φ(d₁(S_t, T − t)) − 1` almost
  everywhere for the bracket measure.

## References

* [F. Black and M. Scholes, *The pricing of options and corporate liabilities*][BlackScholes1973]
* [S. E. Shreve, *Stochastic Calculus for Finance II: Continuous-Time Models*][ShreveSCFII], 4.5
* [P. Bilokon, *The Contract Is Not the Model*][Bilokon2026]

## Tags

delta hedging, replication, put–call parity, Black–Scholes model, stochastic integral against price,
bracket measure, MSC 91G20, MSC 60H05, JEL G13
-/

@[expose] public section

open MathFinLib.FilteredIto (itoIntegralCLM itoIntegralCLM_norm itoProcessCLM
  itoProcessCLM_terminal_eq trimMeasureT IsBrownianFamily)

open MathFinLib.ItoIntegralL2 (natFiltration)
open MeasureTheory ProbabilityTheory Filter
open MathFinLib ItoIntegralAgainstMartingale ItoIntegralL2
  LpMulIsometry
open scoped NNReal

namespace MathFinLib.Contracts.BlackScholes

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ}

/-! ### The delta hedge in the `L²` integral -/

/-- **The integrand of the delta hedge is square-integrable** on `(0, T] × Ω`: `Δ σ S̃` is
predictable, and dominated by the volatility `σ S̃` of the discounted stock
(`memLp_two_diffusion_pathAssets`) because the delta is in `[0, 1]`. -/
theorem memLp_two_deltaHedge (hB : IsMeasurablePathPreBrownian B μ)
    (hBcont : ∀ ω, Continuous fun s : ℝ≥0 ↦ B s ω) (T : ℝ≥0) (K r σ S_0 : ℝ) :
    MemLp (Function.uncurry fun (s : ℝ≥0) ω ↦
        hedgeDelta K r σ T (pathAssets S_0 r σ B ()) s ω * (σ * pathAssets S_0 0 σ B () s ω)) 2
      (trimMeasureT (μ := μ) T (natFiltration hB.measurable)) := by
  have hS (m : ℝ) :=
    isStronglyPredictable_pathAssets (stronglyAdapted_natFiltration hB.measurable) hBcont S_0 m σ
  have hp : IsStronglyPredictable (natFiltration hB.measurable) fun (s : ℝ≥0) ω ↦
      hedgeDelta K r σ T (pathAssets S_0 r σ B ()) s ω * (σ * pathAssets S_0 0 σ B () s ω) :=
    (isStronglyPredictable_hedgeDelta (hS r)).mul (stronglyMeasurable_const.mul (hS 0))
  refine (memLp_two_diffusion_pathAssets hB hBcont T S_0 0 σ).of_le hp.aestronglyMeasurable
    (ae_of_all _ fun z ↦ ?_)
  exact (norm_mul_le _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (norm_hedgeDelta_le_one z.1 z.2))

/-- **The class of the integrand of the delta hedge** in `L²(trimMeasureT T)`: `Δ_s σ S̃_s` with the
delta `Δ_s = Φ(d₁(S_s, T − s))`. -/
noncomputable def deltaHedgeLp (hB : IsMeasurablePathPreBrownian B μ)
    (hBcont : ∀ ω, Continuous fun s : ℝ≥0 ↦ B s ω) (T : ℝ≥0) (K r σ S_0 : ℝ) :
    Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hB.measurable)) :=
  (memLp_two_deltaHedge hB hBcont T K r σ S_0).toLp _

/-- The class `deltaHedgeLp` is `Δ σ S̃` almost everywhere. -/
theorem deltaHedgeLp_ae_eq (hB : IsMeasurablePathPreBrownian B μ)
    (hBcont : ∀ ω, Continuous fun s : ℝ≥0 ↦ B s ω) (T : ℝ≥0) (K r σ S_0 : ℝ) :
    deltaHedgeLp hB hBcont T K r σ S_0 =ᵐ[trimMeasureT (μ := μ) T (natFiltration hB.measurable)]
      Function.uncurry fun (s : ℝ≥0) ω ↦
        hedgeDelta K r σ T (pathAssets S_0 r σ B ()) s ω * (σ * pathAssets S_0 0 σ B () s ω) :=
  MemLp.coeFn_toLp _

/-- **The discounted call price is an `L²` Itô integral.** At every date `t ≤ T`, almost surely,
`e^{−rt} C(t, S_t) = C(0, S₀) + ∫₀ᵗ Δ σ S̃ dB`. -/
theorem discounted_bsCallPrice_ae_eq (hB : IsMeasurablePathPreBrownian B μ)
    (hBcont : ∀ ω, Continuous fun s : ℝ≥0 ↦ B s ω) {T : ℝ≥0} (hT : 0 < (T : ℝ)) {S_0 K r σ : ℝ}
    (hS₀ : 0 < S_0) (hK : 0 < K) (hσ : 0 < σ) {t : ℝ≥0} (ht : t ≤ T) :
    (fun ω ↦ Real.exp (-r * t) * bsCallPrice K r σ (pathAssets S_0 r σ B () t ω) (T - t))
      =ᵐ[μ] fun ω ↦ bsCallPrice K r σ S_0 T
        + (itoProcessCLM hB.isFilteredPreBrownian_natural T t
          (deltaHedgeLp hB hBcont T K r σ S_0) : Ω → ℝ) ω := by
  have hF := hB.isFilteredPreBrownian_natural
  obtain ⟨h1, h2, -⟩ := europeanCall_deltaHedge (K := K) (r := r)
    ((IsBrownianFamily.singleton hF).nullAugmentation.filtered ()) hBcont le_sup_right
    (NNReal.coe_pos.1 hT) hS₀ hK hσ
  have h3 : Measurable[natFiltration hB.measurable 0] fun ω ↦
      Real.exp (-r * (0 : ℝ≥0)) * bsCallPrice K r σ (pathAssets S_0 r σ B () 0 ω)
        (T - (0 : ℝ≥0)) :=
    (((measurable_bsCallPrice K r σ).comp (measurable_id.prodMk measurable_const)).comp
      (measurable_pathAssets_natFiltration hB.measurable S_0 r σ () 0)).const_mul _
  filter_upwards [HasItoDifferential.ae_eq_add_itoProcessCLM hF hBcont h2 h3
    (memLp_two_deltaHedge hB hBcont T K r σ S_0) ht, h1] with ω h4 h5
  rw [value_europeanCall_pathAssets hB.toIsPreBrownianReal hT] at h5
  rw [← h5]
  exact h4

/-- **The call's discounted payoff is its price plus the `L²` Itô integral of the delta hedge.**
Almost surely, the discounted payoff of `europeanCall K T` on the Black–Scholes stock is
`bsCallPrice K r σ S₀ T + ∫₀ᵀ Δ σ S̃ dB`. -/
theorem europeanCall_payoff_eq_value_add_itoIntegral (hB : IsMeasurablePathPreBrownian B μ)
    (hBcont : ∀ ω, Continuous fun s : ℝ≥0 ↦ B s ω) {T : ℝ≥0} (hT : 0 < (T : ℝ)) {S_0 K r σ : ℝ}
    (hS₀ : 0 < S_0) (hK : 0 < K) (hσ : 0 < σ) :
    (fun ω ↦ (europeanCall K T).pathPV (fun u ↦ Real.exp (-r * u))
        (scenarioAt (pathAssets S_0 r σ B) ω))
      =ᵐ[μ] fun ω ↦ bsCallPrice K r σ S_0 T
        + (itoIntegralCLM hB.isFilteredPreBrownian_natural T
          (deltaHedgeLp hB hBcont T K r σ S_0) : Ω → ℝ) ω := by
  rw [← itoProcessCLM_terminal_eq hB.isFilteredPreBrownian_natural T]
  filter_upwards [discounted_bsCallPrice_ae_eq (r := r) hB hBcont hT hS₀ hK hσ
    (le_refl T)] with ω h
  rw [← exp_neg_mul_bsCallPrice_maturity K r σ T, h]

/-! ### The holding is the delta -/

/-- **A holding with the call's terminal wealth is the delta.** If `ψ` replicates the discounted
payoff of `europeanCall K T` at initial wealth `bsCallPrice` in the price `S₀ + (stockVol●B)`, then
`ψ` is
almost everywhere, for the bracket measure of `stockVol`, the delta process
`Φ(d₁(S_t, T − t))`. The holding times the volatility `φ = σ S̃` and the class of the delta hedge
integrand have the same terminal integral, hence are equal (the Itô isometry is injective); and
the hedge integrand is the delta times `φ`, with `φ ≠ 0`. -/
theorem ae_eq_hedgeDelta_of_replicates (hB : IsMeasurablePathPreBrownian B μ)
    (hBcont : ∀ ω, Continuous fun s : ℝ≥0 ↦ B s ω) {T : ℝ≥0} (hT : 0 < (T : ℝ)) {S_0 K r σ : ℝ}
    (hS₀ : 0 < S_0) (hK : 0 < K) (hσ : 0 < σ)
    (ψ : Lp ℝ 2 (bracketMeasure (μ := μ) T (stockVol hB hBcont T S_0 σ)))
    (hψ : (fun ω ↦ (europeanCall K T).pathPV (fun u ↦ Real.exp (-r * u))
      (scenarioAt (pathAssets S_0 r σ B) ω)) =ᵐ[μ] fun ω ↦ bsCallPrice K r σ S_0 T +
        (itoIntegralAgainstCLM hB.isFilteredPreBrownian_natural T
          (stockVol hB hBcont T S_0 σ) ψ : Ω → ℝ) ω) :
    ⇑ψ =ᵐ[bracketMeasure (μ := μ) T (stockVol hB hBcont T S_0 σ)]
      fun z ↦ hedgeDelta K r σ T (pathAssets S_0 r σ B ()) z.1 z.2 := by
  have hφm : Measurable[(natFiltration hB.measurable).predictable] ⇑(stockVol hB hBcont T S_0 σ) :=
    (Lp.stronglyMeasurable (stockVol hB hBcont T S_0 σ)).measurable
  -- the two terminal integrals agree
  have h1 : itoIntegralCLM hB.isFilteredPreBrownian_natural T
      (mulLI (trimMeasureT (μ := μ) T (natFiltration hB.measurable)) hφm
      ψ)
      = itoIntegralCLM hB.isFilteredPreBrownian_natural T
        (deltaHedgeLp hB hBcont T K r σ S_0) := by
    refine Lp.ext ?_
    have hA := itoIntegralAgainstCLM_apply (hB := hB.isFilteredPreBrownian_natural) T
      (stockVol hB hBcont T S_0 σ) ψ
    filter_upwards [hψ, europeanCall_payoff_eq_value_add_itoIntegral hB hBcont hT hS₀ hK
      hσ] with ω h h'
    rw [hA] at h
    exact add_left_cancel (h.symm.trans h')
  -- so `φ ψ` is the class of the hedge integrand
  have h2 : mulLI (trimMeasureT (μ := μ) T (natFiltration hB.measurable)) hφm ψ
      = deltaHedgeLp hB hBcont T K r σ S_0 := by
    have h := itoIntegralCLM_norm hB.isFilteredPreBrownian_natural T
      (mulLI (trimMeasureT (μ := μ) T (natFiltration hB.measurable)) hφm ψ
        - deltaHedgeLp hB hBcont T K r σ S_0)
    rw [map_sub, h1, sub_self, norm_zero] at h
    exact sub_eq_zero.1 (norm_eq_zero.1 h.symm)
  -- hence `ψ = Δ` wherever `φ ≠ 0`, which is `trimMeasureT`-almost everywhere
  have h3 : ∀ᵐ z ∂(trimMeasureT (μ := μ) T (natFiltration hB.measurable)), (ψ : ℝ≥0 × Ω → ℝ) z
      = hedgeDelta K r σ T (pathAssets S_0 r σ B ()) z.1 z.2 := by
    filter_upwards [coeFn_mulLI (trimMeasureT (μ := μ) T (natFiltration hB.measurable)) hφm ψ,
      deltaHedgeLp_ae_eq hB hBcont T K r σ S_0,
      stockVol_ae_eq hB hBcont T S_0 σ,
      stockVol_ne_zero hB hBcont T hS₀ hσ.ne'] with z hz1 hz2 hz3 hz4
    rw [h2] at hz1
    refine mul_left_cancel₀ hz4 ?_
    refine hz1.symm.trans (hz2.trans ?_)
    rw [hz3]
    exact mul_comm _ _
  have hac : bracketMeasure (μ := μ) T (stockVol hB hBcont T S_0 σ)
      ≪ trimMeasureT (μ := μ) T (natFiltration hB.measurable) :=
    withDensity_absolutelyContinuous _ _
  exact h3.filter_mono hac.ae_le

/-- **In Black–Scholes the call is replicated by the delta, held in the stock.** Let `B` be a
Brownian motion with continuous paths, `T > 0`, and `S₀, K, σ > 0`. Then

* there is a unique holding `ψ` in the price `S₀ + (stockVol●B)` — the discounted stock — such that
  the discounted payoff of `europeanCall K T` is `bsCallPrice K r σ S₀ T + ∫₀ᵀ ψ dS̃` almost surely;
* every such holding is the delta: `ψ_t = Φ(d₁(S_t, T − t))` for the bracket measure of the stock,
  that is almost everywhere on `(0, T] × Ω` for the predictable measure weighted by `(σ S̃)²`.

The `L²` class `ψ` is only defined up to that measure, and so is the identification: it is not a
pathwise statement about the delta at each `(t, ω)`. -/
theorem europeanCall_hedge_in_stock_eq_delta (hB : IsMeasurablePathPreBrownian B μ)
    (hBcont : ∀ ω, Continuous fun s : ℝ≥0 ↦ B s ω) {T : ℝ≥0} (hT : 0 < (T : ℝ)) {S_0 K r σ : ℝ}
    (hS₀ : 0 < S_0) (hK : 0 < K) (hσ : 0 < σ) :
    (∃! ψ : Lp ℝ 2 (bracketMeasure (μ := μ) T (stockVol hB hBcont T S_0 σ)),
      (fun ω ↦ (europeanCall K T).pathPV (fun u ↦ Real.exp (-r * u))
          (scenarioAt (pathAssets S_0 r σ B) ω)) =ᵐ[μ]
        fun ω ↦ bsCallPrice K r σ S_0 T
          + (itoIntegralAgainstCLM hB.isFilteredPreBrownian_natural T
            (stockVol hB hBcont T S_0 σ) ψ : Ω → ℝ) ω) ∧
    ∀ ψ : Lp ℝ 2 (bracketMeasure (μ := μ) T (stockVol hB hBcont T S_0 σ)),
      (fun ω ↦ (europeanCall K T).pathPV (fun u ↦ Real.exp (-r * u))
          (scenarioAt (pathAssets S_0 r σ B) ω)) =ᵐ[μ]
        (fun ω ↦ bsCallPrice K r σ S_0 T
          + (itoIntegralAgainstCLM hB.isFilteredPreBrownian_natural T
            (stockVol hB hBcont T S_0 σ) ψ : Ω → ℝ) ω) →
      ⇑ψ =ᵐ[bracketMeasure (μ := μ) T (stockVol hB hBcont T S_0 σ)]
        fun z ↦ hedgeDelta K r σ T (pathAssets S_0 r σ B ()) z.1 z.2 :=
  ⟨(europeanCall_hedge_in_stock hB hBcont hT hS₀ hK hσ).2,
    ae_eq_hedgeDelta_of_replicates hB hBcont hT hS₀ hK hσ⟩

/-! ### The put, by parity -/

/-- The gain of one share held on `(0, T]` is the increment of the discounted stock. -/
private theorem itoIntegralAgainstCLM_stockVol_one (hB : IsMeasurablePathPreBrownian B μ)
    (hBcont : ∀ ω, Continuous fun s : ℝ≥0 ↦ B s ω) (T : ℝ≥0) (S_0 r σ : ℝ) :
    (itoIntegralAgainstCLM hB.isFilteredPreBrownian_natural T (stockVol hB hBcont T S_0 σ)
        (Lp.const 2 _ (1 : ℝ)) : Ω → ℝ)
      =ᵐ[μ] fun ω ↦ Real.exp (-r * T) * pathAssets S_0 r σ B () T ω - S_0 := by
  have hone := (ae_withDensity_iff (measurable_sqDensity
    (Lp.stronglyMeasurable (stockVol hB hBcont T S_0 σ)).measurable)).1
    (Lp.coeFn_const 2 (bracketMeasure (μ := μ) T (stockVol hB hBcont T S_0 σ)) (1 : ℝ))
  rw [itoIntegralAgainst_eq_itoIntegral T _ _ (stockVol hB hBcont T S_0 σ) (by
    filter_upwards [hone] with z hz
    by_cases h : (stockVol hB hBcont T S_0 σ : ℝ≥0 × Ω → ℝ) z = 0
    · rw [h, zero_mul]
    · rw [hz (sqDensity_ne_zero h), Function.const_apply, mul_one]),
    ← itoProcessCLM_terminal_eq]
  filter_upwards [pricePath_stockVol_ae_eq_discounted hB hBcont T S_0 r σ le_rfl] with ω h
  rw [← h, MarketCompletenessInPrice.pricePath, add_sub_cancel_left]

/-- A holding replicates the put exactly when the holding with one more share replicates the call:
`(S_T − K)⁺ − (K − S_T)⁺ = S_T − K` on the payoffs and `C − P = S₀ − K e^{−rT}` on the prices. -/
private theorem replicates_europeanPut_iff (hB : IsMeasurablePathPreBrownian B μ)
    (hBcont : ∀ ω, Continuous fun s : ℝ≥0 ↦ B s ω) (T : ℝ≥0) (S_0 K r σ : ℝ)
    (ψ : Lp ℝ 2 (bracketMeasure (μ := μ) T (stockVol hB hBcont T S_0 σ))) :
    ((fun ω ↦ (europeanPut K T).pathPV (fun u ↦ Real.exp (-r * u))
          (scenarioAt (pathAssets S_0 r σ B) ω)) =ᵐ[μ]
        fun ω ↦ bsPutPrice K r σ S_0 T
          + (itoIntegralAgainstCLM hB.isFilteredPreBrownian_natural T
            (stockVol hB hBcont T S_0 σ) ψ : Ω → ℝ) ω) ↔
      (fun ω ↦ (europeanCall K T).pathPV (fun u ↦ Real.exp (-r * u))
          (scenarioAt (pathAssets S_0 r σ B) ω)) =ᵐ[μ]
        fun ω ↦ bsCallPrice K r σ S_0 T
          + (itoIntegralAgainstCLM hB.isFilteredPreBrownian_natural T
            (stockVol hB hBcont T S_0 σ) (ψ + Lp.const 2 (bracketMeasure (μ := μ) T
              (stockVol hB hBcont T S_0 σ)) (1 : ℝ)) : Ω → ℝ) ω := by
  have hprice := bsCallPrice_sub_bsPutPrice K r σ S_0 T
  rw [Real.toNNReal_coe] at hprice
  have hpay (ω : Ω) : (europeanCall K T).pathPV (fun u ↦ Real.exp (-r * u))
        (scenarioAt (pathAssets S_0 r σ B) ω)
      - (europeanPut K T).pathPV (fun u ↦ Real.exp (-r * u))
        (scenarioAt (pathAssets S_0 r σ B) ω)
      = Real.exp (-r * T) * (pathAssets S_0 r σ B () T ω - K) := by
    simp only [europeanCall, europeanPut, Contract.pathPV_pay, ← mul_sub]
    exact congrArg _ (Payoff.eval_call_sub_put _ _ K)
  rw [map_add]
  refine eventually_congr ?_
  filter_upwards [itoIntegralAgainstCLM_stockVol_one hB hBcont T S_0 r σ,
    Lp.coeFn_add (itoIntegralAgainstCLM hB.isFilteredPreBrownian_natural T
      (stockVol hB hBcont T S_0 σ) ψ) (itoIntegralAgainstCLM
        hB.isFilteredPreBrownian_natural T (stockVol hB hBcont T S_0 σ)
          (Lp.const 2 _ (1 : ℝ)))] with ω h1 h2
  rw [h2, Pi.add_apply, h1]
  constructor <;> intro h <;> linarith [hpay ω]

/-- **In Black–Scholes the put is replicated by the delta minus one, held in the stock.** Under the
hypotheses of `europeanCall_hedge_in_stock_eq_delta`,

* there is a unique holding `ψ` in the price `S₀ + (stockVol●B)` — the discounted stock — such that
  the discounted payoff of `europeanPut K T` is `bsPutPrice K r σ S₀ T + ∫₀ᵀ ψ dS̃` almost surely;
* every such holding is the put's delta: `ψ_t = Φ(d₁(S_t, T − t)) − 1` almost everywhere for the
  bracket measure of the stock.

By put–call parity the holdings of the put are those of the call less one share, whose gain is the
increment of the discounted stock. As for the call, the identification is one of `L²` classes. -/
theorem europeanPut_hedge_in_stock_eq_delta (hB : IsMeasurablePathPreBrownian B μ)
    (hBcont : ∀ ω, Continuous fun s : ℝ≥0 ↦ B s ω) {T : ℝ≥0} (hT : 0 < (T : ℝ)) {S_0 K r σ : ℝ}
    (hS₀ : 0 < S_0) (hK : 0 < K) (hσ : 0 < σ) :
    (∃! ψ : Lp ℝ 2 (bracketMeasure (μ := μ) T (stockVol hB hBcont T S_0 σ)),
      (fun ω ↦ (europeanPut K T).pathPV (fun u ↦ Real.exp (-r * u))
          (scenarioAt (pathAssets S_0 r σ B) ω)) =ᵐ[μ]
        fun ω ↦ bsPutPrice K r σ S_0 T
          + (itoIntegralAgainstCLM hB.isFilteredPreBrownian_natural T
            (stockVol hB hBcont T S_0 σ) ψ : Ω → ℝ) ω) ∧
    ∀ ψ : Lp ℝ 2 (bracketMeasure (μ := μ) T (stockVol hB hBcont T S_0 σ)),
      (fun ω ↦ (europeanPut K T).pathPV (fun u ↦ Real.exp (-r * u))
          (scenarioAt (pathAssets S_0 r σ B) ω)) =ᵐ[μ]
        (fun ω ↦ bsPutPrice K r σ S_0 T
          + (itoIntegralAgainstCLM hB.isFilteredPreBrownian_natural T
            (stockVol hB hBcont T S_0 σ) ψ : Ω → ℝ) ω) →
      ⇑ψ =ᵐ[bracketMeasure (μ := μ) T (stockVol hB hBcont T S_0 σ)]
        fun z ↦ hedgeDelta K r σ T (pathAssets S_0 r σ B ()) z.1 z.2 - 1 := by
  refine ⟨((Equiv.addRight (Lp.const 2 _ (1 : ℝ))).existsUnique_congr
    (replicates_europeanPut_iff hB hBcont T S_0 K r σ)).2
    (europeanCall_hedge_in_stock hB hBcont hT hS₀ hK hσ).2, fun ψ hψ ↦ ?_⟩
  filter_upwards [ae_eq_hedgeDelta_of_replicates hB hBcont hT hS₀ hK hσ _
      ((replicates_europeanPut_iff hB hBcont T S_0 K r σ ψ).1 hψ),
    Lp.coeFn_add ψ (Lp.const 2 _ (1 : ℝ)), Lp.coeFn_const 2
    (bracketMeasure (μ := μ) T (stockVol hB hBcont T S_0 σ)) (1 : ℝ)] with z h h1 h2
  rw [← h, h1, Pi.add_apply, h2, Function.const_apply, add_sub_cancel_right]

end MathFinLib.Contracts.BlackScholes
