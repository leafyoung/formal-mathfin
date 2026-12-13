/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFin.Models.BlackScholes.BlackScholesStockHedge
public import MathFin.Models.BlackScholes.BlackScholesStockDelta
public import MathFin.Probability.Brownian.Ito.ItoIntegralAgainstMartingale

/-!
# The exact discrete-rebalancing error of the Black-Scholes delta hedge

Rebalancing the delta hedge only at the `n` dates `t_k = kT/n` of the uniform partition, and
holding `Δ_k = Φ(d₁(t_k, S_{t_k}))` shares over each cell `(t_k, t_{k+1}]`, leaves at expiry the
discounted hedging error `discreteHedgeError`: the call's discounted payoff, less its price, less
the frozen-strategy gains `discGainsFrozen`.

* **The exact identity** (`discreteHedgeError_eq_itoIntegral`): almost surely, the error is the
  terminal Itô integral of the slippage class `slipClass` - the delta hedge integrand less the
  frozen cell integrands `Δ_k · σ S̃` (each supported on its own cell). The proof assembles the
  frozen-cell law `frozenCellIntegral_eq_of` - the `𝓕_{t_k}`-measurable frozen delta passes
  through the band integral (`itoIntegralCLM_smulAdapted`), and the band integral of the stock's
  volatility is the stock's increment (`itoIntegralCLM_bandRestrict`, `pricePath_stockVol_ae_eq`)
  - on top of the payoff identity `europeanCall_payoff_eq_value_add_itoIntegral`.
* **Centeredness** (`discreteHedgeError_integral_eq_zero`): the error has mean zero, each frozen
  cell gain being a martingale increment (`integral_itoIntegralCLM`).

## Scope

The exact identity and its mean are here; the size of the error is not. The expected shortfall of
the hedged position with an explicit rebalancing rate stays in `docs/blueprint_frontier.toml`
(the node `thm:discrete-hedge-expected-shortfall`): for the vanilla call the gamma spike is
expected to carry a `1/τ` factor into the instantaneous second moment at expiry, which is in
turn expected to force a log factor into any uniform-grid L² rate.

## Main definitions

* `frozenCellClass`: the `k`-th cell's integrand class, the stock's volatility band-restricted to
  `(t_k, t_{k+1}]` and multiplied after `t_k` by the frozen delta.
* `discGainsFrozen`: the frozen-strategy discounted gains, `∑_k Δ_k (e^{-rt_{k+1}} S_{t_{k+1}} -
  e^{-rt_k} S_{t_k})` in stock units, self-financing over each cell.
* `discreteHedgeError`: the discounted terminal hedging error of the `n`-date strategy.
* `slipClass`: the slippage class, the delta hedge class less the frozen cell classes.

## Main results

* `frozenCellIntegral_eq`, `frozenCellIntegral_eq_of`: the frozen cell integral is the frozen
  delta times the stock's increment over the cell.
* `discreteHedgeError_eq_itoIntegral`: the hedging error is the slippage integral.
* `discreteHedgeError_integral_eq_zero`: the hedging error is centered.

## References

* [S. E. Shreve, *Stochastic Calculus for Finance II: Continuous-Time Models*][ShreveSCFII], 4.5
* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], 19.2

## Tags

delta hedge, discrete rebalancing, hedging error, slippage, Itô integral, MSC 60H05, MSC 91G20
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set
open MathFin.ItoIntegralL2 (natFiltration stronglyAdapted_natFiltration)
open MathFin.FilteredIto.CommonPredictable (trimMeasureT)
open MathFin.ItoIntegralCLM
open MathFin.ItoIntegralProcessGeneral (itoProcessCLM integral_itoIntegralCLM)
open scoped NNReal

namespace MathFin

open MathFin.Contracts.BlackScholes (hedgeDelta pathAssets deltaHedgeLp stockVol
  pricePath_stockVol_ae_eq europeanCall_payoff_eq_value_add_itoIntegral)
open MathFin.Contracts (europeanCall scenarioAt)
open MathFin.ItoIntegralAgainstMartingale (bandRestrict bandRestrict_eq_zero_of_le
  itoIntegralCLM_bandRestrict)
open MathFin.FilteredIto.CommonLocality (smulAdapted)

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B μ) (hBmeas : ∀ t, Measurable (B t))
  (hBcont : ∀ ω, Continuous fun s : ℝ≥0 ↦ B s ω)

/-- The frozen cell class: the discounted stock's volatility `σ S̃`, band-restricted to the
`k`-th cell of the uniform partition, multiplied after `t_k` by the frozen delta `Δ_k`. -/
noncomputable def frozenCellClass (K r σ S₀ : ℝ) (T : ℝ≥0) (n k : ℕ)
    (hΔm : Measurable[natFiltration hBmeas (unifPart T n k)]
      (hedgeDelta K r σ S₀ T B (unifPart T n k)))
    (hΔb : ∀ ω, |hedgeDelta K r σ S₀ T B (unifPart T n k) ω| ≤ 1) :
    Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas)) :=
  smulAdapted T (unifPart T n k) hBmeas (hedgeDelta K r σ S₀ T B (unifPart T n k)) hΔm 1 hΔb
    (bandRestrict T (unifPart T n k) (unifPart T n (k + 1)) hBmeas
      (stockVol hB hBmeas hBcont T S₀ σ))

/-- **Frozen-cell law**: the Itô integral of the frozen cell class is the frozen delta times the
discounted stock's increment over the cell. -/
theorem frozenCellIntegral_eq (hB : IsPreBrownianReal B μ) (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous fun s : ℝ≥0 ↦ B s ω) {K r σ S₀ : ℝ} (T : ℝ≥0) {n : ℕ} {k : ℕ}
    (hk : k < n)
    (hΔm : Measurable[natFiltration hBmeas (unifPart T n k)]
      (hedgeDelta K r σ S₀ T B (unifPart T n k)))
    (hΔb : ∀ ω, |hedgeDelta K r σ S₀ T B (unifPart T n k) ω| ≤ 1) :
    (itoIntegralCLM hB T hBmeas
        (frozenCellClass hB hBmeas hBcont K r σ S₀ T n k hΔm hΔb) : Ω → ℝ)
      =ᵐ[μ] fun ω ↦ hedgeDelta K r σ S₀ T B (unifPart T n k) ω *
        (pathAssets S₀ 0 σ B () (unifPart T n (k + 1)) ω -
          pathAssets S₀ 0 σ B () (unifPart T n k) ω) := by
  have hab : unifPart T n k ≤ unifPart T n (k + 1) := unifPart_mono T n (Nat.le_succ k)
  have hbT : unifPart T n (k + 1) ≤ T := unifPart_le_T (Nat.succ_le_of_lt hk)
  simp only [frozenCellClass]
  have h1 := itoIntegralCLM_smulAdapted (hB := hB) T (unifPart T n k) hBmeas
    (hedgeDelta K r σ S₀ T B (unifPart T n k)) hΔm 1 hΔb
    (bandRestrict T (unifPart T n k) (unifPart T n (k + 1)) hBmeas
      (stockVol hB hBmeas hBcont T S₀ σ))
    (bandRestrict_eq_zero_of_le T (unifPart T n k) (unifPart T n (k + 1)) hab hBmeas
      (stockVol hB hBmeas hBcont T S₀ σ))
  have h2 := itoIntegralCLM_bandRestrict (hB := hB) T hBmeas (stockVol hB hBmeas hBcont T S₀ σ)
    hab hbT
  have h2ae : (itoIntegralCLM hB T hBmeas (bandRestrict T (unifPart T n k)
      (unifPart T n (k + 1)) hBmeas (stockVol hB hBmeas hBcont T S₀ σ)) : Ω → ℝ)
      =ᵐ[μ] fun ω ↦ (itoProcessCLM hB T (unifPart T n (k + 1)) hBmeas
          (stockVol hB hBmeas hBcont T S₀ σ) : Ω → ℝ) ω -
        (itoProcessCLM hB T (unifPart T n k) hBmeas
          (stockVol hB hBmeas hBcont T S₀ σ) : Ω → ℝ) ω := by
    rw [h2]
    exact Lp.coeFn_sub _ _
  have hp (j : ℕ) (hj : j ≤ n) :
      (MarketCompletenessInPrice.pricePath hB T hBmeas S₀
          (stockVol hB hBmeas hBcont T S₀ σ) (unifPart T n j) : Ω → ℝ)
      =ᵐ[μ] fun ω ↦ pathAssets S₀ 0 σ B () (unifPart T n j) ω :=
    pricePath_stockVol_ae_eq hB hBmeas hBcont T S₀ σ (unifPart_le_T hj)
  filter_upwards [h1, h2ae, hp (k + 1) (Nat.succ_le_of_lt hk),
    hp k (Nat.le_of_lt hk)] with ω h1ω h2ω h3ω' h3ω
  rw [h1ω, h2ω, ← h3ω', ← h3ω]
  simp only [MarketCompletenessInPrice.pricePath]
  ring

omit [IsProbabilityMeasure μ] in
/-- A finite family of almost-sure equalities sums to one. -/
private lemma finset_sum_ae {ι : Type*} {f g : ι → Ω → ℝ} {s : Finset ι}
    (h : ∀ k ∈ s, f k =ᵐ[μ] g k) :
    (∑ k ∈ s, f k) =ᵐ[μ] ∑ k ∈ s, g k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk]
    exact (h k (Finset.mem_insert_self k s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- The frozen delta `Φ(d₁(t, S_t))` is measurable for the natural Brownian filtration. -/
lemma measurable_hedgeDelta_natFiltration (hBmeas : ∀ t, Measurable (B t))
    {K r σ S₀ T : ℝ} (hσ : 0 < σ) {s : ℝ≥0} (hsT : s < (T : ℝ)) :
    Measurable[natFiltration hBmeas s] (hedgeDelta K r σ S₀ T B s) := by
  have hBs : Measurable[natFiltration hBmeas s] (B s) :=
    (stronglyAdapted_natFiltration hBmeas s).measurable
  have hgbm : Measurable[natFiltration hBmeas s] (pathAssets S₀ r σ B () s) := by
    have hc : Continuous fun x : ℝ ↦ S₀ * Real.exp ((r - σ ^ 2 / 2) * (s : ℝ) + σ * x) := by
      fun_prop
    exact hc.measurable.comp hBs
  have hden : σ * Real.sqrt (T - s) ≠ 0 := by
    have hpos : 0 ≤ T - s := by linarith [hsT]
    exact mul_ne_zero (ne_of_gt hσ) ((sqrt_ne_zero hpos).mpr (by linarith))
  have hmb : Measurable fun x : ℝ ↦ bsd1 x K r σ (T - s) := by
    simp only [bsd1]
    exact Measurable.div (Measurable.add (Real.measurable_log.comp
      (measurable_id.div measurable_const)) measurable_const) measurable_const
  have hc : Measurable fun x : ℝ ↦ Phi (bsd1 x K r σ (T - s)) :=
    continuous_Phi.measurable.comp hmb
  show Measurable[natFiltration hBmeas s]
    (fun ω ↦ Phi (bsd1 (pathAssets S₀ r σ B () s ω) K r σ (T - s)))
  exact hc.comp hgbm

/-- Every grid node before the last one is strictly before `T`. Public because the cell classes
of this module are built on it and later cell-based hedge analyses are expected to reuse it; its
natural home in a later pass is beside `unifPart`'s other lemmas. -/
theorem unifPart_lt_T {T : ℝ≥0} (hT : 0 < (T : ℝ)) {n : ℕ} (hn : n ≠ 0) {k : ℕ}
    (hk : k < n) : unifPart T n k < T := by
  have hpos : (0 : ℝ≥0) < (n : ℝ≥0) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have h1 : (k : ℝ≥0) / (n : ℝ≥0) < 1 := by
    rw [div_lt_iff₀ hpos, one_mul]
    exact Nat.cast_lt.2 hk
  calc unifPart T n k = (k : ℝ≥0) / (n : ℝ≥0) * T := rfl
    _ < 1 * T := by exact mul_lt_mul_of_pos_right h1 (by exact_mod_cast hT)
    _ = T := by ring

/-- The frozen-strategy discounted gains: `∑_k Δ_k (S̃_{t_{k+1}} - S̃_{t_k})`, the self-financing
wealth gain of the strategy that holds `Δ_k = Φ(d₁(t_k, S_{t_k}))` shares over the `k`-th cell
(`S̃_t` the discounted stock `pathAssets S₀ 0 σ B`). -/
noncomputable def discGainsFrozen (K r σ S₀ : ℝ) (T : ℝ≥0) (B : ℝ≥0 → Ω → ℝ)
    (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range n, hedgeDelta K r σ S₀ T B (unifPart T n k) ω *
    (pathAssets S₀ 0 σ B () (unifPart T n (k + 1)) ω - pathAssets S₀ 0 σ B () (unifPart T n k) ω)

/-- The hedging error of the `n`-date rebalanced delta hedge: the call's discounted payoff, less
its price, less the frozen-strategy gains. -/
noncomputable def discreteHedgeError (K r σ S₀ : ℝ) (T : ℝ≥0) (B : ℝ≥0 → Ω → ℝ)
    (n : ℕ) (ω : Ω) : ℝ :=
  (europeanCall K T).pathPV (fun u ↦ Real.exp (-(r * u)))
      (scenarioAt (pathAssets S₀ r σ B) ω) - bsV K r σ S₀ T - discGainsFrozen K r σ S₀ T B n ω

omit mΩ in
/-- The frozen delta is bounded by one: `0 ≤ Φ ≤ 1`. -/
theorem abs_hedgeDelta_le_one {K r σ S₀ T : ℝ} {B : ℝ≥0 → Ω → ℝ} {s : ℝ≥0} (ω : Ω) :
    |hedgeDelta K r σ S₀ T B s ω| ≤ 1 := by
  simp only [hedgeDelta]
  exact abs_le.2 ⟨by linarith [Phi_nonneg (bsd1 (pathAssets S₀ r σ B () s ω) K r σ (T - s))],
    Phi_le_one _⟩

/-- The frozen cell class on the `k`-th cell, with its measurability and boundedness side
conditions discharged. -/
noncomputable def frozenCellClassOf (K r σ S₀ : ℝ) {T : ℝ≥0} (hT : 0 < (T : ℝ)) {n : ℕ}
    (hn : n ≠ 0) (hσ : 0 < σ) (k : ℕ) (hk : k < n) :
    Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas)) :=
  frozenCellClass hB hBmeas hBcont K r σ S₀ T n k
    (measurable_hedgeDelta_natFiltration hBmeas hσ
      (NNReal.coe_lt_coe.2 (unifPart_lt_T hT hn hk)))
    abs_hedgeDelta_le_one

/-- **The frozen-cell law, side conditions discharged**: the Itô integral of the frozen cell
class is the frozen delta times the discounted stock's increment over the cell. -/
theorem frozenCellIntegral_eq_of (hB : IsPreBrownianReal B μ) (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous fun s : ℝ≥0 ↦ B s ω) {K r σ S₀ : ℝ} {T : ℝ≥0} (hT : 0 < (T : ℝ))
    {n : ℕ} (hn : n ≠ 0) (hσ : 0 < σ) {k : ℕ} (hk : k < n) :
    (itoIntegralCLM hB T hBmeas
        (frozenCellClassOf hB hBmeas hBcont K r σ S₀ hT hn hσ k hk) : Ω → ℝ)
      =ᵐ[μ] fun ω ↦ hedgeDelta K r σ S₀ T B (unifPart T n k) ω *
        (pathAssets S₀ 0 σ B () (unifPart T n (k + 1)) ω -
          pathAssets S₀ 0 σ B () (unifPart T n k) ω) :=
  frozenCellIntegral_eq hB hBmeas hBcont T hk
    (measurable_hedgeDelta_natFiltration hBmeas hσ
      (NNReal.coe_lt_coe.2 (unifPart_lt_T hT hn hk)))
    abs_hedgeDelta_le_one

/-- The slippage class: the delta hedge class less the frozen cell classes. -/
noncomputable def slipClass (K r σ S₀ : ℝ) {T : ℝ≥0} (hT : 0 < (T : ℝ)) {n : ℕ}
    (hn : n ≠ 0) (hσ : 0 < σ) :
    Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas)) :=
  deltaHedgeLp hB hBmeas hBcont T K r σ S₀ T -
    ∑ k ∈ (Finset.range n).attach, frozenCellClassOf hB hBmeas hBcont K r σ S₀ hT hn hσ k.1
      (Finset.mem_range.mp k.2)

/-- **The discrete hedging error is the slippage integral.** Almost surely, the discounted
terminal hedging error of the `n`-date rebalanced delta hedge is the terminal Itô integral of the
slippage class. -/
theorem discreteHedgeError_eq_itoIntegral (hB : IsPreBrownianReal B μ)
    (hBmeas : ∀ t, Measurable (B t)) (hBcont : ∀ ω, Continuous fun s : ℝ≥0 ↦ B s ω)
    {K r σ S₀ : ℝ} (hK : 0 < K) (hσ : 0 < σ) (hS₀ : 0 < S₀) {T : ℝ≥0} (hT : 0 < (T : ℝ))
    {n : ℕ} (hn : n ≠ 0) :
    discreteHedgeError K r σ S₀ T B n
      =ᵐ[μ] (itoIntegralCLM hB T hBmeas
        (slipClass hB hBmeas hBcont K r σ S₀ hT hn hσ) : Ω → ℝ) := by
  classical
  -- the slippage class splits into the delta hedge class less the frozen cell integrals
  have eR : (itoIntegralCLM hB T hBmeas
        (slipClass hB hBmeas hBcont K r σ S₀ hT hn hσ) : Ω → ℝ)
      =ᵐ[μ] fun ω ↦ (itoIntegralCLM hB T hBmeas
          (deltaHedgeLp hB hBmeas hBcont T K r σ S₀ T) : Ω → ℝ) ω -
        ∑ k ∈ (Finset.range n).attach, (itoIntegralCLM hB T hBmeas
          (frozenCellClassOf hB hBmeas hBcont K r σ S₀ hT hn hσ k.1
            (Finset.mem_range.mp k.2)) : Ω → ℝ) ω := by
    rw [slipClass, map_sub, map_sum]
    refine (Lp.coeFn_sub _ _).trans ?_
    filter_upwards [Lp.coeFn_fun_finsetSum ((Finset.range n).attach)
      (fun k : {x // x ∈ Finset.range n} ↦ itoIntegralCLM hB T hBmeas
        (frozenCellClassOf hB hBmeas hBcont K r σ S₀ hT hn hσ k.1
          (Finset.mem_range.mp k.2)))] with ω h2
    rw [Pi.sub_apply, h2]
  -- the error is the delta hedge integral less the frozen-strategy gains
  have eL : discreteHedgeError K r σ S₀ T B n
      =ᵐ[μ] fun ω ↦ (itoIntegralCLM hB T hBmeas
          (deltaHedgeLp hB hBmeas hBcont T K r σ S₀ T) : Ω → ℝ) ω -
        discGainsFrozen K r σ S₀ T B n ω := by
    filter_upwards
      [europeanCall_payoff_eq_value_add_itoIntegral (μ := μ) (B := B) hB hBmeas hBcont
        (T := T) hT (S_0 := S₀) (K := K) (r := r) (σ := σ) hS₀ hK hσ] with ω hω
    simp only [discreteHedgeError]
    linear_combination (norm := ring_nf) hω
  -- the frozen-strategy gains are the sum of the frozen cell integrals
  have eF : (∑ k ∈ (Finset.range n).attach, (itoIntegralCLM hB T hBmeas
          (frozenCellClassOf hB hBmeas hBcont K r σ S₀ hT hn hσ k.1
            (Finset.mem_range.mp k.2)) : Ω → ℝ))
      =ᵐ[μ] discGainsFrozen K r σ S₀ T B n :=
    (finset_sum_ae
      (f := fun (k : {x // x ∈ Finset.range n}) ↦ (itoIntegralCLM hB T hBmeas
          (frozenCellClassOf hB hBmeas hBcont K r σ S₀ hT hn hσ k.1
            (Finset.mem_range.mp k.2)) : Ω → ℝ))
      (g := fun (k : {x // x ∈ Finset.range n}) ↦ fun ω ↦
        hedgeDelta K r σ S₀ T B (unifPart T n k.1) ω *
        (pathAssets S₀ 0 σ B () (unifPart T n (k.1 + 1)) ω -
          pathAssets S₀ 0 σ B () (unifPart T n k.1) ω))
      (fun k _ ↦ frozenCellIntegral_eq_of hB hBmeas hBcont hT hn hσ
        (Finset.mem_range.mp k.2))).trans
      (by
        refine Filter.Eventually.of_forall fun ω ↦ ?_
        rw [Finset.sum_apply, discGainsFrozen]
        exact Finset.sum_attach (Finset.range n) (fun (k : ℕ) ↦
          hedgeDelta K r σ S₀ T B (unifPart T n k) ω *
            (pathAssets S₀ 0 σ B () (unifPart T n (k + 1)) ω -
              pathAssets S₀ 0 σ B () (unifPart T n k) ω)))
  filter_upwards [eR, eL, eF] with ω eRω eLω eFω
  rw [eRω, eLω, ← Finset.sum_apply, eFω]

/-- **Mean zero**: the hedging error has expectation zero - the slippage integral is centered,
each frozen cell gain being a martingale increment. -/
theorem discreteHedgeError_integral_eq_zero (hB : IsPreBrownianReal B μ)
    (hBmeas : ∀ t, Measurable (B t)) (hBcont : ∀ ω, Continuous fun s : ℝ≥0 ↦ B s ω)
    {K r σ S₀ : ℝ} (hK : 0 < K) (hσ : 0 < σ) (hS₀ : 0 < S₀)
    {T : ℝ≥0} (hT : 0 < (T : ℝ)) {n : ℕ} (hn : n ≠ 0) :
    ∫ ω, discreteHedgeError K r σ S₀ T B n ω ∂μ = 0 := by
  rw [MeasureTheory.integral_congr_ae
    (discreteHedgeError_eq_itoIntegral hB hBmeas hBcont hK hσ hS₀ hT hn)]
  exact integral_itoIntegralCLM hB T hBmeas _

end MathFin
