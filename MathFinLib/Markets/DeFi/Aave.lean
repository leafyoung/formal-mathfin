/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye, Raphael Coelho
-/
module

public import MathFinLib.Models.Rates.PeriodicCompounding
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Algebra.Order.Star.Real

/-!
# Aave v2: kinked interest-rate model, health factor, liquidity index

Adapted from the Aave v2 whitepaper (Aave, "Aave Protocol V2", 2020,
<https://github.com/aave/protocol-v2/blob/master/aave-v2-whitepaper.pdf>),
§5 ("Formal Definitions"), which states the kinked borrow-rate model and the
health factor; the liquidity-index recurrence is §3.1 ("aTokens").

## Main definitions

* `kinkedRate`: the piecewise-linear Aave v2 borrow rate in the utilization `U`, with optimal
  utilization `Uopt` and slopes `slope1`, `slope2`.
* `healthFactorV1`: the single-asset health factor
  `collateral * liquidationThreshold / (borrows + fees)`.
* `healthFactorV2`: the multi-asset health factor summed over `i ∈ s`.
* `liquidityIndexStep`: the per-period growth factor `R * U * ΔT / Tyear + 1` of the liquidity
  index.
* `stableRateUpdate`: the stable-rate weighted average after a new stable-rate borrow.

## Main results

* `kinkedRate_apply_optimal`: the rate at the kink is `R₀ + slope1`, for
  `Uopt ≠ 0` (the value of the `U ≤ Uopt` branch).
* `kinkedRate_eq_affine_add_hinge`: for `Uopt ≠ 0` the kinked curve is an affine rate plus
  `(slope2/(1 − Uopt) − slope1/Uopt) · max (U − Uopt) 0`, a call payoff on utilization struck
  at the kink; hence `continuous_kinkedRate`, the curve is continuous (at the kink included).
* `kinkedRate_monotone`: the curve is monotone nondecreasing on `[0, 1]`
  when `0 < Uopt < 1` and both slopes are nonnegative.
* `healthFactorV1`, `healthFactorV2`: the single-asset and multi-asset
  (summed) health-factor definitions; `healthFactorV1_lt_one_iff`, the liquidation criterion
  `Hf < 1 ↔ collateral · LT < debt` (whitepaper §5: below `1` the loan "can be liquidated").
  The probability of `Hf < 1` at a horizon, for lognormal collateral, is
  `prob_healthFactorV1_lt_one_eq_kmvPD` in
  `MathFinLib/Markets/DeFi/LiquidationAsStructuralDefault.lean`.
* `liquidityIndexStep`, `liquidityIndex_eq_prod_mul`: the linear recurrence
  `LI_t = (R_t·U_t·ΔT/T_year + 1)·LI_{t-1}`
  and its closed-form (product) solution, matching the whitepaper's
  `LiquidityRate_t = BorrowRate_t·U_t` exactly (`R` here stands for
  `BorrowRate`). **Scope disclosure**: the deployed
  `DefaultReserveInterestRateStrategy` contract additionally multiplies by
  `(1 − reserveFactor)`, a refinement not in the whitepaper and not modeled
  here (equivalently, the `reserveFactor = 0` simplification relative to the
  on-chain contract).
* `liquidityIndex_eq_pow_mul`, `tendsto_liquidityIndexStep_pow`: at a constant borrow rate and
  utilization the index grows by a power of one step factor, and splitting a horizon into `n`
  equal update intervals, that power tends to `1 / zcbPrice (R·U) 0 (T/Tyear)` — continuous
  compounding at the liquidity rate, the library's zero-coupon bond
  (`Models/Rates/PeriodicCompounding.lean`). Time-varying rates are not covered by the limit.
* `tendsto_liquidityIndexStep_rpow_sub_threeTerm`: the whitepaper's §4.1 three-term binomial
  truncation of the compounded growth factor is asymptotically exact — compounding the
  growth factor to a real exponent `α` along ever finer periods, the part beyond
  `1 + α·x_n + α·(α−1)/2·x_n²` with `x_n = R·U·T/Tyear/n` is `o(x_n²)` as `n → ∞`
  (Taylor's theorem with a Peano remainder). The whitepaper prints the expansion without a
  remainder; the remainder claim is Taylor's.
* `stableRateUpdate`, `stableRateUpdate_mem_interval`: the weighted-average new
  stable rate, shown to lie in `[SRprev, SRnew]` when the new borrower's rate is
  at least the pool's prior average, the prior stable debt is nonnegative and
  the new borrow is positive.

## References

* [Aave, *Aave Protocol V2 whitepaper*][Aave2020], §3.1 (aTokens: the liquidity-index
  recurrence), §4.1 (Implementation of the pow function)
* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], §4.2 (continuous
  compounding)

## Tags

Aave protocol, lending pool, borrow rate, utilization, health factor, liquidation, liquidity index,
MSC 91G80, JEL G23
-/

@[expose] public section

namespace MathFinLib

open Filter Topology

namespace DeFi

namespace Aave

/-- **Aave v2 kinked borrow-rate model** (whitepaper §5, Formal Definitions): below the optimal
utilization `U_opt`, the rate rises linearly from `R₀` with slope `slope1/U_opt`;
above it, it rises linearly from `R₀ + slope1` with slope `slope2/(1-U_opt)`.
`U_opt ∈ (0,1)` is the kink location. -/
noncomputable def kinkedRate (R₀ slope1 slope2 Uopt U : ℝ) : ℝ :=
  if U ≤ Uopt then R₀ + U / Uopt * slope1
  else R₀ + slope1 + (U - Uopt) / (1 - Uopt) * slope2

/-- **The rate at the kink** is `R₀ + slope1` — the value the `U ≤ Uopt`
branch takes at `U = Uopt`. That the `else` branch approaches the same value is
`continuous_kinkedRate`. -/
theorem kinkedRate_apply_optimal (R₀ slope1 slope2 Uopt : ℝ) (hU : Uopt ≠ 0) :
    kinkedRate R₀ slope1 slope2 Uopt Uopt = R₀ + slope1 := by
  unfold kinkedRate
  rw [ite_eq_left le_rfl, div_self hU, one_mul]

/-- **The kinked rate is an affine rate plus a call on utilization.** For `Uopt ≠ 0`,

  `kinkedRate R₀ slope1 slope2 Uopt U = R₀ + (slope1/Uopt)·U + c · max (U − Uopt) 0`,

with `c = slope2/(1−Uopt) − slope1/Uopt` the jump in slope at the kink. Below the kink only the
affine part is active; above it the hinge `max (U − Uopt) 0`, the payoff of a call on
utilization struck at `Uopt`, adds the jump. -/
theorem kinkedRate_eq_affine_add_hinge (R₀ slope1 slope2 : ℝ) {Uopt : ℝ} (hU : Uopt ≠ 0)
    (U : ℝ) :
    kinkedRate R₀ slope1 slope2 Uopt U
      = R₀ + slope1 / Uopt * U + (slope2 / (1 - Uopt) - slope1 / Uopt) * max (U - Uopt) 0 := by
  unfold kinkedRate
  split_ifs with h
  · rw [max_eq_right (sub_nonpos.mpr h)]
    ring
  · rw [max_eq_left (sub_nonneg.mpr (not_le.mp h).le)]
    linear_combination -div_mul_cancel₀ slope1 hU

/-- **The kinked rate is continuous** for `Uopt ≠ 0`, at the kink included: by
`kinkedRate_eq_affine_add_hinge` it is an affine function plus a multiple of
`max (U − Uopt) 0`. -/
theorem continuous_kinkedRate (R₀ slope1 slope2 : ℝ) {Uopt : ℝ} (hU : Uopt ≠ 0) :
    Continuous (kinkedRate R₀ slope1 slope2 Uopt) := by
  rw [funext (kinkedRate_eq_affine_add_hinge R₀ slope1 slope2 hU)]
  fun_prop

/-- **Monotonicity on `[0,1]`**: if `0 < Uopt < 1` and both slopes are
nonnegative, the kinked rate is monotone nondecreasing in utilization `U`. -/
theorem kinkedRate_monotone {R₀ slope1 slope2 Uopt : ℝ}
    (hUopt0 : 0 < Uopt) (hUopt1 : Uopt < 1)
    (hs1 : 0 ≤ slope1) (hs2 : 0 ≤ slope2) :
    MonotoneOn (kinkedRate R₀ slope1 slope2 Uopt) (Set.Icc 0 1) := by
  intro U hU V hV hUV
  simp only [Set.mem_Icc] at hU hV
  unfold kinkedRate
  have h1mUopt : 0 < 1 - Uopt := by linarith
  by_cases hUle : U ≤ Uopt <;> by_cases hVle : V ≤ Uopt
  · rw [ite_eq_left hUle, ite_eq_left hVle]
    gcongr
  · rw [ite_eq_left hUle, ite_eq_right hVle]
    have h1 : U / Uopt * slope1 ≤ slope1 :=
      mul_le_of_le_one_left hs1 ((div_le_one hUopt0).mpr hUle)
    have h2 : 0 ≤ (V - Uopt) / (1 - Uopt) * slope2 :=
      mul_nonneg (div_nonneg (by linarith [not_le.mp hVle]) h1mUopt.le) hs2
    linarith
  · exact absurd ((not_le.mp hUle).trans_le (hUV.trans hVle)) (lt_irrefl _)
  · rw [ite_eq_right hUle, ite_eq_right hVle]
    have : (U - Uopt) / (1 - Uopt) ≤ (V - Uopt) / (1 - Uopt) :=
      (div_le_div_iff_of_pos_right h1mUopt).mpr (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right this hs2]

/-- **Aave v1/v2 single-asset health factor**: collateral weighted by its
liquidation threshold, over total debt (borrows plus accrued fees). Values
`> 1` indicate a safe position. -/
noncomputable def healthFactorV1 (collateral liquidationThreshold borrows fees : ℝ) : ℝ :=
  collateral * liquidationThreshold / (borrows + fees)

/-- **Health factor safety criterion**: `1 < Hf ↔ debt < collateral·LT`, when
total debt is positive. -/
theorem one_lt_healthFactorV1_iff
    {collateral liquidationThreshold borrows fees : ℝ} (hdebt : 0 < borrows + fees) :
    1 < healthFactorV1 collateral liquidationThreshold borrows fees ↔
      borrows + fees < collateral * liquidationThreshold := by
  unfold healthFactorV1
  rw [lt_div_iff₀ hdebt, one_mul]

/-- **Liquidation criterion**: `Hf < 1 ↔ collateral·LT < debt`, when total debt is positive.
The Aave v2 whitepaper (§5, Formal Definitions) calls a loan with `Hf < 1` undercollateralised
and liquidatable. -/
theorem healthFactorV1_lt_one_iff
    {collateral liquidationThreshold borrows fees : ℝ} (hdebt : 0 < borrows + fees) :
    healthFactorV1 collateral liquidationThreshold borrows fees < 1 ↔
      collateral * liquidationThreshold < borrows + fees := by
  rw [healthFactorV1, div_lt_one hdebt]

/-- **Aave v2 multi-asset health factor**: summed over the borrower's
assets `i ∈ s`, collateral weighted by each asset's liquidation threshold
over total borrows across assets. -/
noncomputable def healthFactorV2 {ι : Type*} (s : Finset ι)
    (collateral liquidationThreshold borrows : ι → ℝ) : ℝ :=
  (∑ i ∈ s, collateral i * liquidationThreshold i) / ∑ i ∈ s, borrows i

/-- **Multi-asset health factor safety criterion**, the `healthFactorV2`
analogue of `one_lt_healthFactorV1_iff`. -/
theorem one_lt_healthFactorV2_iff {ι : Type*} {s : Finset ι}
    {collateral liquidationThreshold borrows : ι → ℝ}
    (hdebt : 0 < ∑ i ∈ s, borrows i) :
    1 < healthFactorV2 s collateral liquidationThreshold borrows ↔
      ∑ i ∈ s, borrows i < ∑ i ∈ s, collateral i * liquidationThreshold i := by
  unfold healthFactorV2
  rw [lt_div_iff₀ hdebt, one_mul]

/-- **Aave v2 liquidity-index recurrence** (whitepaper §3.1, aTokens): the
index accrues each period by the per-period yield `R · U · ΔT / T_year`,
where `R` stands for the borrow rate, matching the whitepaper's
`LiquidityRate_t = BorrowRate_t·U_t` exactly. **Scope disclosure**: the
deployed `DefaultReserveInterestRateStrategy` contract additionally
multiplies by `(1 − reserveFactor)`, a refinement not in the whitepaper and
not modeled here. -/
noncomputable def liquidityIndexStep (R U ΔT Tyear : ℝ) : ℝ :=
  R * U * ΔT / Tyear + 1

/-- **Closed form of the liquidity-index recurrence**: given a sequence
`LI` satisfying `LI (n+1) = liquidityIndexStep (R (n+1)) (U (n+1)) ΔT Tyear * LI n`
for every step, the index after `n` steps equals the initial index times the
product of all per-step growth factors. Proved by induction on `n`. -/
theorem liquidityIndex_eq_prod_mul
    (LI R U : ℕ → ℝ) (ΔT Tyear : ℝ)
    (hrec : ∀ n, LI (n + 1) = liquidityIndexStep (R (n + 1)) (U (n + 1)) ΔT Tyear * LI n) :
    ∀ n, LI n = (∏ t ∈ Finset.range n, liquidityIndexStep (R (t + 1)) (U (t + 1)) ΔT Tyear) * LI 0
  | 0 => by simp
  | (n + 1) => by
      rw [hrec n, liquidityIndex_eq_prod_mul LI R U ΔT Tyear hrec n,
        Finset.prod_range_succ]
      ring

/-- **Constant rates: the index grows by a power of one step factor.** If the borrow rate `R`
and utilization `U` do not change, `liquidityIndex_eq_prod_mul` collapses to
`LI n = liquidityIndexStep R U ΔT Tyear ^ n · LI 0`. -/
theorem liquidityIndex_eq_pow_mul (LI : ℕ → ℝ) (R U ΔT Tyear : ℝ)
    (hrec : ∀ n, LI (n + 1) = liquidityIndexStep R U ΔT Tyear * LI n) (n : ℕ) :
    LI n = liquidityIndexStep R U ΔT Tyear ^ n * LI 0 := by
  simpa using liquidityIndex_eq_prod_mul LI (fun _ ↦ R) (fun _ ↦ U) ΔT Tyear hrec n

/-- **Frequent updates converge to continuous compounding at the liquidity rate.** At a constant
borrow rate `R` and utilization `U`, splitting a horizon `T` into `n` equal update intervals
`T / n` gives the index growth `liquidityIndexStep R U (T / n) Tyear ^ n`, which tends to
`1 / zcbPrice (R·U) 0 (T / Tyear) = exp (R·U·T/Tyear)` as `n → ∞`. Each step accrues linear
interest; the limit is the zero-coupon bond's continuous compounding. -/
theorem tendsto_liquidityIndexStep_pow (R U T Tyear : ℝ) :
    Tendsto (fun n : ℕ ↦ liquidityIndexStep R U (T / n) Tyear ^ n) atTop
      (𝓝 (zcbPrice (R * U) 0 (T / Tyear))⁻¹) := by
  have h (n : ℕ) : liquidityIndexStep R U (T / n) Tyear = 1 + R * U * (T / Tyear) / n := by
    unfold liquidityIndexStep
    ring
  simpa only [h] using tendsto_one_add_div_pow_inv_zcbPrice (R * U) (T / Tyear)

/-- The three-term truncation applied to the liquidity-index growth factor as the period's
year fraction shrinks: the scaled remainder tends to `0`, i.e. the part of the compounded
growth factor beyond `1 + α·x + α·(α−1)/2·x²` with `x = R·U·ΔT/Tyear` is `o(x²)` as
`ΔT → 0` (Taylor's theorem with a Peano remainder on `x > −1`; the value at `0` is junk
and outside the claim). -/
private theorem tendsto_liquidityIndexStep_rpow_sub_threeTerm_deltaT
    (R U Tyear α : ℝ) :
    Tendsto (fun ΔT : ℝ ↦ ((liquidityIndexStep R U ΔT Tyear) ^ α
          - 1 - α * (R * U * ΔT / Tyear)
            - α * (α - 1) / 2 * (R * U * ΔT / Tyear) ^ 2)
        / (R * U * ΔT / Tyear) ^ 2) (𝓝 0) (𝓝 0) := by
  have hstep : ∀ y : ℝ, liquidityIndexStep R U y Tyear = 1 + R * U * y / Tyear := by
    intro y
    simp only [liquidityIndexStep]
    ring
  have hpos : ∀ x : ℝ, -1 < x → (0:ℝ) < 1 + x := by
    intro x hx
    linarith
  have h1 : ∀ y : ℝ, deriv (fun z : ℝ ↦ (1:ℝ) + z) y = 1 := by
    intro y
    simp
  have hdiff1 : ∀ y : ℝ, DifferentiableAt ℝ (fun z : ℝ ↦ (1:ℝ) + z) y := by
    intro y
    fun_prop
  have hC2 : ContDiffOn ℝ 2 (fun x : ℝ ↦ (1 + x) ^ α) (Set.Ioi (-1)) :=
    (contDiffOn_const.add contDiffOn_id).rpow_const_of_ne
      fun x hx ↦ ne_of_gt (hpos x (Set.mem_Ioi.mp hx))
  have hdiv : ∀ x : ℝ, -1 < x → deriv (fun y : ℝ ↦ (1 + y) ^ α) x
      = α * (1 + x) ^ (α - 1) := by
    intro x hx
    rw [deriv_rpow_const (hdiff1 x) (Or.inl (ne_of_gt (hpos x hx))), h1 x]
    ring
  have hgeq : (fun x : ℝ ↦ deriv (fun y : ℝ ↦ (1 + y) ^ α) x)
      =ᶠ[𝓝 (0:ℝ)] (fun x : ℝ ↦ α * (1 + x) ^ (α - 1)) := by
    have hmem : Set.Ioi (-1 : ℝ) ∈ (𝓝 (0:ℝ)) :=
      isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr (by norm_num))
    filter_upwards [hmem] with x hx
    exact hdiv x hx
  have hd1 : deriv (fun y : ℝ ↦ (1 + y) ^ α) 0 = α := by
    rw [hdiv 0 (by norm_num)]
    simp
  have hd2 : deriv (deriv (fun y : ℝ ↦ (1 + y) ^ α)) 0 = α * (α - 1) := by
    have hinner : deriv (fun y : ℝ ↦ (1 + y) ^ (α - 1)) 0
        = deriv (fun z : ℝ ↦ (1:ℝ) + z) 0 * (α - 1) * (1 + 0) ^ (α - 1 - 1) :=
      deriv_rpow_const (hdiff1 0) (Or.inl (show (1:ℝ) + 0 ≠ 0 by norm_num))
    rw [Filter.EventuallyEq.deriv_eq hgeq, deriv_const_mul_field (u := (α:ℝ)), hinner, h1 0]
    simp
  have hpolyEq : (fun x : ℝ ↦ taylorWithinEval (fun y : ℝ ↦ (1 + y) ^ α) 2 (Set.Ioi (-1)) 0 x)
      = fun x : ℝ ↦ 1 + α * x + α * (α - 1) / 2 * x ^ 2 := by
    funext x
    have h0 : (0:ℝ) ∈ Set.Ioi (-1) := Set.mem_Ioi.mpr (by norm_num)
    have hEq : ∀ k : ℕ, iteratedDerivWithin k (fun y : ℝ ↦ (1 + y) ^ α) (Set.Ioi (-1)) 0
        = iteratedDeriv k (fun y : ℝ ↦ (1 + y) ^ α) 0 := by
      intro k
      have hE := iteratedDerivWithin_of_isOpen (n := k) (f := fun y : ℝ ↦ (1 + y) ^ α)
        (s := Set.Ioi (-1)) isOpen_Ioi
      exact hE h0
    rw [taylor_within_apply]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hEq, iteratedDeriv_zero,
      iteratedDeriv_one, hd1,
      show iteratedDeriv 2 (fun y : ℝ ↦ (1 + y) ^ α) 0
        = deriv (deriv (fun y : ℝ ↦ (1 + y) ^ α)) 0 from by
        rw [iteratedDeriv_succ, iteratedDeriv_one], hd2, add_zero, Real.one_rpow]
    ring
  have htaylor := Real.taylor_tendsto (f := fun x : ℝ ↦ (1 + x) ^ α) (x₀ := 0) (n := 2)
    (s := Set.Ioi (-1)) (convex_Ioi (-1)) (Set.mem_Ioi.mpr (by norm_num)) hC2
  rw [nhdsWithin_eq_nhds.2 (isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr (by norm_num)))] at htaylor
  simp only [hpolyEq, sub_zero] at htaylor
  have hxT : Tendsto (fun ΔT : ℝ ↦ R * U * ΔT / Tyear) (𝓝 0) (𝓝 0) := by
    have hc : ContinuousAt (fun ΔT : ℝ ↦ R * U * ΔT / Tyear) 0 := by fun_prop
    simpa using hc.tendsto
  refine (htaylor.comp hxT).congr' (Filter.Eventually.of_forall fun ΔT ↦ ?_)
  change ((1 + R * U * ΔT / Tyear) ^ α
        - (1 + α * (R * U * ΔT / Tyear)
          + α * (α - 1) / 2 * (R * U * ΔT / Tyear) ^ 2))
      / (R * U * ΔT / Tyear) ^ 2
    = (liquidityIndexStep R U ΔT Tyear ^ α - 1 - α * (R * U * ΔT / Tyear)
        - α * (α - 1) / 2 * (R * U * ΔT / Tyear) ^ 2)
      / (R * U * ΔT / Tyear) ^ 2
  rw [hstep]
  ring

/-- **Frequent-update truncation of the compounded liquidity index** (whitepaper §4.1,
"Implementation of the pow function": the protocol evaluates compounded interest by the
first three terms of the binomial expansion of `(1 + x)^α`). Splitting a horizon `T` into
`n` equal periods and writing the year-fraction step `x_n = R·U·T/Tyear/n`, the part of
the compounded growth factor `liquidityIndexStep R U (T / n) Tyear ^ α` beyond the
three-term truncation `1 + α·x_n + α·(α−1)/2·x_n²` is `o(x_n²)` as `n → ∞`. The whitepaper
prints the expansion without a remainder; the remainder claim is Taylor's. -/
theorem tendsto_liquidityIndexStep_rpow_sub_threeTerm (R U T Tyear α : ℝ) :
    Tendsto (fun n : ℕ ↦ ((liquidityIndexStep R U (T / n) Tyear) ^ α
          - 1 - α * (R * U * T / Tyear / n)
            - α * (α - 1) / 2 * (R * U * T / Tyear / n) ^ 2)
        / (R * U * T / Tyear / n) ^ 2) atTop (𝓝 0) := by
  have hxstep : ∀ n : ℕ, liquidityIndexStep R U (T / n) Tyear
      = 1 + R * U * T / Tyear / n := by
    intro n
    simp only [liquidityIndexStep]
    ring
  have hxT : Tendsto (fun n : ℕ ↦ (T : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    Filter.Tendsto.const_div_atTop tendsto_natCast_atTop_atTop T
  refine (tendsto_liquidityIndexStep_rpow_sub_threeTerm_deltaT R U Tyear α |>.comp
    hxT).congr' (Filter.Eventually.of_forall fun n ↦ ?_)
  change (liquidityIndexStep R U (T / (n: ℝ)) Tyear ^ α
        - 1 - α * (R * U * (T / (n: ℝ)) / Tyear)
        - α * (α - 1) / 2 * (R * U * (T / (n: ℝ)) / Tyear) ^ 2)
      / (R * U * (T / (n: ℝ)) / Tyear) ^ 2
    = (liquidityIndexStep R U (T / n) Tyear ^ α - 1 - α * (R * U * T / Tyear / n)
        - α * (α - 1) / 2 * (R * U * T / Tyear / n) ^ 2)
      / (R * U * T / Tyear / n) ^ 2
  rw [hxstep n]
  ring

/-- **Aave v2 stable-rate weighted average** (whitepaper §3.4): when a new
stable-rate borrow of size `SBnew` at rate `SRnew` joins an existing stable
debt pool `SDprev` at average rate `SRprev`, the new pool average is the
debt-weighted mean of the two rates. -/
noncomputable def stableRateUpdate (SRprev SDprev SRnew SBnew : ℝ) : ℝ :=
  (SRprev * SDprev + SRnew * SBnew) / (SDprev + SBnew)

/-- **The updated stable rate lies between** the previous average and the new
borrower's rate **when the new borrower's rate is at least the prior average**
(`hle : SRprev ≤ SRnew`), the prior stable debt is nonnegative and the new borrow
is positive. It is a weighted average with nonnegative weights and positive total
weight, so it cannot exceed (resp. fall below) the larger (resp. smaller) of the
two inputs. -/
theorem stableRateUpdate_mem_interval
    {SRprev SDprev SRnew SBnew : ℝ}
    (hSDprev : 0 ≤ SDprev) (hSBnew : 0 < SBnew) (hle : SRprev ≤ SRnew) :
    SRprev ≤ stableRateUpdate SRprev SDprev SRnew SBnew ∧
      stableRateUpdate SRprev SDprev SRnew SBnew ≤ SRnew := by
  unfold stableRateUpdate
  have hden : 0 < SDprev + SBnew := by linarith
  constructor
  · rw [le_div_iff₀ hden]; nlinarith
  · rw [div_le_iff₀ hden]; nlinarith

end Aave

end DeFi

end MathFinLib
