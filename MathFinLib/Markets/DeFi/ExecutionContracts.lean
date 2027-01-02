/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Markets.DeFi.LiquidationSettlement
public import MathFinLib.Markets.DeFi.LiquidityShares
public import MathFinLib.Markets.DeFi.ProtocolCashflows
public import MathFinLib.Markets.DeFi.SwapExecution

/-!
# Settlement claims on execution and changes in pool ownership

An order pays out in a token whose later price is observable. A rebate depends on whether a
two-pool route can fill at a fixed reserve snapshot. A liquidator pays the repayment now and
sells the seized collateral later. Treasury LP shares receive part of the pool's terminal value.

## Main definitions

* `swapDelivery`, `routeFillRebate`: marked token delivery and a contingent cash rebate.
* `liquidatorPosition`, `treasuryLPClaim`: collateral liquidation and protocol fee ownership.

## Main results

* `parallel_delivery_optimal`: for two pools quoting the same price with the same fee, the
  proportional split maximizes the marked delivery value.
* `routeFillRebate_settlement`: the rebate pays precisely on a successful route, when the target
  is below the second pool's reserve and the first pool can supply the input it needs.
* `liquidator_settlement_health`: settlement and the borrower's health after an accepted order.
* `treasuryLPClaim_settlement`: post-mint treasury proceeds as a fraction of pool NAV.

## References

* [Adams, Zinsmeister and Robinson, *Uniswap v2 Core*][AdamsZinsmeisterRobinson2020]
* [Aave, *Aave Protocol V2*][Aave2020], liquidation

## Tags

swap settlement, liquidation proceeds, treasury shares, market value, MSC 91G20
-/

@[expose] public section

namespace MathFinLib.DeFi

open Contracts
open scoped NNReal

variable {ι : Type*}

/-- Terminal mark of the output tokens bought at fixed pool reserves. -/
noncomputable def swapDelivery (i : ι) (T : ℝ≥0) (x y a γ : ℝ) : Contract ι :=
  (.pay T (.obs i T) : Contract ι).scale (swapOutputWithFee x y a γ)

/-- When the output token and discount factor are positive, a proportional split is the unique
optimal allocation at equal spot ratios and fees. -/
theorem parallel_delivery_optimal (i : ι) (T : ℝ≥0) (D : ℝ≥0 → ℝ) (s : Scenario ι)
    {x u q γ a b : ℝ} (hx : 0 < x) (hu : 0 < u) (hq : 0 < q) (hγ : 0 < γ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hD : 0 < D T) (hS : 0 < s i T) :
    let split := ((swapDelivery i T x (q*x) a γ).both (swapDelivery i T u (q*u) b γ)).pathPV D s
    let pooled := (swapDelivery i T (x+u) (q*(x+u)) (a+b) γ).pathPV D s
    split ≤ pooled ∧ (split = pooled ↔ u*a = x*b) := by
  obtain ⟨h, he⟩ := parallelPools_best_split hx hu hq hγ ha hb
  simp only [swapDelivery, Contract.pathPV_scale, Contract.pathPV_both, Contract.pathPV_pay,
    Payoff.eval, ← add_mul]
  exact ⟨mul_le_mul_of_nonneg_right h (mul_pos hD hS).le,
    (mul_left_inj' (mul_pos hD hS).ne').trans he⟩

/-- A cash rebate for a routed target order. Its trigger compares the offered input to the
backwards exact-output quote for the two reserve snapshots. -/
noncomputable def routeFillRebate (offer : Payoff ι) (T : ℝ≥0) (cash x y u v target γ η : ℝ) :
    Contract ι :=
  let threshold := swapInputForOutput x y (swapInputForOutput u v target η) γ
  .pay T (.mul (.const cash) (.sub (.const 1) (.indicatorLt offer (.const threshold))))

theorem routeFillRebate_settlement (offer : Payoff ι) (T : ℝ≥0) (s : Scenario ι) (D : ℝ≥0 → ℝ)
    (cash : ℝ) {x y u v target γ η : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (hu : 0 < u)
    (ha : 0 ≤ offer.eval s) (ht : target < v) (hγ : 0 < γ) (hη : 0 < η)
    (hm : swapInputForOutput u v target η < y) :
    (routeFillRebate offer T cash x y u v target γ η).pathPV D s =
      if target ≤ swapOutputWithFee u v (swapOutputWithFee x y (offer.eval s) γ) η
      then D T * cash else 0 := by
  simp only [twoPool_target_iff hx hy hu ha ht hγ hη hm]
  by_cases h : swapInputForOutput x y (swapInputForOutput u v target η) γ ≤ offer.eval s
  all_goals simp [routeFillRebate, Contract.pathPV_pay, Payoff.eval, not_lt_of_ge,
    lt_of_not_ge, *]

/-- A liquidator pays accepted debt at execution and sells seized collateral at the close mark.
The opening oracle is the quote-currency price per collateral token. -/
noncomputable def liquidatorPosition (i : ι) (openDate closeDate : ℝ≥0)
    (offered C D f g oracle : ℝ) : Contract ι :=
  let r := Aave.liquidationRepayment offered C D f g
  (.pay openDate (.const (-r)) : Contract ι).both
    ((.pay closeDate (.obs i closeDate) : Contract ι).scale (g*r/oracle))

theorem liquidator_settlement_health (i : ι) (t T : ℝ≥0) (df : ℝ≥0 → ℝ) (s : Scenario ι)
    {offered C D f g oracle θ : ℝ} (hθ : 0 < θ) (hg : 0 < g)
    (hr : 0 < Aave.liquidationRepayment offered C D f g) (hD : 0 < D) (hf : f < 1)
    (ho : 0 < oracle) :
    let r := Aave.liquidationRepayment offered C D f g
    (liquidatorPosition i t T offered C D f g oracle).pathPV df s =
      r * (g * (s i T / oracle) * df T - df t) ∧
      (Aave.healthFactorV1 C θ D 0 < Aave.healthFactorV1 (C-g*r) θ (D-r) 0 ↔ g*D < C) := by
  have hcap := (Aave.le_liquidationRepayment_iff hg).mp
    (le_refl (Aave.liquidationRepayment offered C D f g))
  refine ⟨?_, Aave.healthFactor_increases_iff hθ hr
    (hcap.2.1.trans_lt (mul_lt_of_lt_one_left hD hf))⟩
  simp only [liquidatorPosition, Contract.pathPV_both, Contract.pathPV_pay,
    Contract.pathPV_scale, Payoff.eval]
  field_simp
  ring

/-- The post-mint treasury owns newly issued shares out of the diluted supply. -/
noncomputable def treasuryLPClaim (poolNAV : Payoff ι) (T : ℝ≥0) (supply k₀ k₁ φ : ℝ) :
    Contract ι :=
  let m := protocolMint supply (φ * lpFeeShare k₀ k₁)
  (.pay T poolNAV : Contract ι).scale (m / (supply + m))

theorem treasuryLPClaim_settlement (poolNAV : Payoff ι) (T : ℝ≥0) (D : ℝ≥0 → ℝ)
    (s : Scenario ι) {supply k₀ k₁ φ : ℝ} (hs : 0 < supply) (h0 : 0 < k₀)
    (hk : k₀ ≤ k₁) (hφ : φ ∈ Set.Icc 0 1) :
    (treasuryLPClaim poolNAV T supply k₀ k₁ φ).pathPV D s =
      (φ * lpFeeShare k₀ k₁) * (D T * poolNAV.eval s) := by
  simp only [treasuryLPClaim, Contract.pathPV_scale, Contract.pathPV_pay,
    (protocolMint_feeGrowth hs h0 hk hφ).2]

end MathFinLib.DeFi
