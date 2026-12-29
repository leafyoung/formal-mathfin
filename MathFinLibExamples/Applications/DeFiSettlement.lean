/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# Executing swaps, funding and lending transactions

A two-pool route turns 100 units into 50 through two fees. Below this input the target is
missed. A partial liquidation improves one borrower's health while leaving the position below
threshold. Deposits, fee minting and dated cash flows use actual quantities and rates.

## What the library supplies

* Exact-output inequalities, integer vault conversions and pro-rata liquidity shares.
* The close-factor liquidation bounds and the repayment threshold for solvency.
* Reified lending, funding and LP-insurance contracts.

## Source

Illustrative reserves, balances and dates. The pool fee calculation follows *Uniswap v2 Core*.
-/

@[expose] public section

namespace MathFinLib.Examples.DeFiSettlement

open MathFinLib MathFinLib.DeFi MathFinLib.Contracts
open scoped NNReal

/-- Two retained fractions of 90% and 80% make 100 initial units the exact target threshold. -/
theorem routed_limit {a : ℝ} (ha : 0 ≤ a) :
    50 ≤ swapOutputWithFee 40 100 (swapOutputWithFee 90 100 a (9/10)) (4/5) ↔ 100 ≤ a := by
  rw [twoPool_target_iff (by norm_num) (by norm_num) (by norm_num) ha (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [swapInputForOutput])]
  norm_num [swapInputForOutput]

/-- At the limit the first fill produces 50 intermediate tokens and the second also pays 50. -/
theorem routed_fills :
    swapOutputWithFee 90 100 100 (9/10) = 50 ∧ swapOutputWithFee 40 100 50 (4/5) = 50 := by
  norm_num [swapOutputWithFee, swapOutput]

/-- A 30-unit order across pools with reserves (100,200) and (200,400) cannot beat 600/11.
Putting ten units in the first pool attains this amount. -/
theorem parallel_route {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b = 30) :
    swapOutputWithFee 100 200 a 1 + swapOutputWithFee 200 400 b 1 ≤ 600/11 ∧
      swapOutputWithFee 100 200 10 1 + swapOutputWithFee 200 400 20 1 = 600/11 := by
  have bound := (parallel_delivery_optimal () 1 (fun _ ↦ 1) (fun _ _ ↦ 1)
    (x := 100) (u := 200) (q := 2) (γ := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ha hb (by norm_num) (by norm_num)).1
  simp only [swapDelivery, Contract.pathPV_scale, Contract.pathPV_both, Contract.pathPV_pay,
    Payoff.eval, mul_one] at bound
  rw [h] at bound
  constructor
  · norm_num [swapOutputWithFee, swapOutput] at bound ⊢
    exact bound
  · norm_num [swapOutputWithFee, swapOutput]

/-- Adding reserves in a 1:2 ratio returns 10% of the old supply; an unbalanced second
deposit is limited by its smaller token leg. -/
theorem mint_limits :
    liquidityMint 100 200 50 10 20 = 5 ∧ liquidityMint 100 200 50 10 12 = 3 := by
  norm_num [liquidityMint]

/-- Growth from square-root liquidity nine to ten mints one treasury share against 59 old ones. -/
theorem fee_switch :
    protocolMint 59 ((1/6)*lpFeeShare 81 100) = 1 ∧ protocolMint 59 0 = 0 := by
  have h : Real.sqrt (81 / 100 : ℝ) = 9 / 10 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
  norm_num [protocolMint, lpFeeShare, h]

/-- Two deposited asset units mint one share, then return one asset. A deposit of one mints none. -/
theorem vault_rounding :
    VaultShares.deposit 5 3 2 = 1 ∧ VaultShares.redeem 7 4 1 = 1 ∧
      VaultShares.deposit 5 3 1 = 0 := by
  decide

/-- The close-factor cap binds. The remaining collateral is 60 against residual debt of 50. -/
theorem liquidation_short_of_restoration :
    Aave.liquidationRepayment 80 115 100 (1/2) (11/10) = 50 ∧
    Aave.healthFactorV1 115 (4/5) 100 0 = 23/25 ∧
    Aave.healthFactorV1 60 (4/5) 50 0 = 24/25 ∧
    (100-115*(4/5 : ℝ))/(1-(4/5)*(11/10)) = 200/3 := by
  norm_num [Aave.liquidationRepayment, Aave.healthFactorV1]

/-- At a three-quarter close factor, a funded offer of 70 restores this borrower's health. -/
theorem liquidation_restores :
    let r := Aave.liquidationRepayment 70 115 100 (3/4) (11/10)
    1 ≤ Aave.healthFactorV1 (115 - (11/10)*r) (4/5) (100-r) 0 := by
  apply (Aave.accepted_restores_health_iff (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).2
  norm_num

/-- With a smaller funded offer or less collateral, the other two caps each bind. -/
theorem liquidation_caps :
    Aave.liquidationRepayment 20 115 100 (1/2) (11/10) = 20 ∧
    Aave.liquidationRepayment 90 22 100 (1/2) (11/10) = 20 := by
  norm_num [Aave.liquidationRepayment]

/-- At 90% utilization the borrow rate is 14%. The supplier keeps 90% of 90% of that interest. -/
theorem borrower_and_supplier :
    (utilizationCoupon () 1 0 (4/100) (20/100) (4/5)).eval (fun _ _ ↦ 9/10) = 14/100 ∧
    (supplierCoupon () 1 0 (4/100) (20/100) (4/5) (1/10) 1).eval
      (fun _ _ ↦ 9/10) = 567/5000 := by
  norm_num [eval_utilizationCoupon _ _ _ _ _ _ (by norm_num : (4/5 : ℝ) ≠ 0),
    eval_supplierCoupon _ _ _ _ _ _ (by norm_num : (4/5 : ℝ) ≠ 0),
    Aave.kinkedRate, Aave.liquidityIndexStep]

/-- In a two-unit long, a move from 100 to 110 earns 20; the preceding 1% funding on 100 costs 2. -/
theorem perpetual_long :
    (fundedPerpPosition true false (fun _ ↦ 1) (fun _ ↦ 1) 100 2 2 1).pathPV
      (fun _ ↦ 1) (fun i t ↦ if i then (if t = 1 then 100 else 110) else 1/100) = 18 := by
  norm_num [pathPV_fundedPerpPosition, Finset.sum_range_succ]

/-- With negative funding and an unchanged spot the long receives two units. -/
theorem perpetual_negative_funding :
    (fundedPerpPosition true false (fun _ ↦ 1) (fun _ ↦ 1) 100 2 2 1).pathPV
      (fun _ ↦ 1) (fun i _ ↦ if i then 100 else -(1/100)) = 2 := by
  norm_num [pathPV_fundedPerpPosition, Finset.sum_range_succ]

/-- A 10% reserve receives 1.26% per deposit when utilization is 90% and borrowing costs 14%.
A collar strikes the same borrowing rate at 5% and 10%. -/
theorem reserve_and_collar :
    (poolReserveCoupon () 1 0 (4/100) (20/100) (4/5) (1/10) 1).eval
      (fun _ _ ↦ 9/10) = 63/5000 ∧
    (borrowRateCollar () 1 2 0 (4/100) (20/100) (4/5) (5/100) (10/100)).pathPV
      (fun _ ↦ 1) (fun _ _ ↦ 9/10) = 4/100 := by
  norm_num [poolReserveCoupon, borrowRateCollar, Contract.pathPV_pay, Payoff.eval,
    eval_utilizationCoupon _ _ _ _ _ _ (by norm_num : (4/5 : ℝ) ≠ 0), Aave.kinkedRate,
    utilizationCoupon, Payoff.call, Payoff.put]

/-- A two-unit long gains 20 on the mark and locks funding at three. Its net payoff is 17
for every observed floating funding rate. -/
theorem locked_funding (r : ℝ) :
    ((fundedPerpPosition true false (fun _ ↦ 1) (fun _ ↦ 1) 100 2 2 1).both
      (fixedFundingSwap true false (fun _ ↦ 1) (fun _ ↦ 1) 2 (fun _ ↦ 3) 1)).pathPV
      (fun _ ↦ 1) (fun i t ↦ if i then (if t = 1 then 100 else 110) else r) = 17 := by
  rw [hedgedPerp_pathPV]
  norm_num [Finset.sum_range_succ]

/-- After a fourfold move in X, holding one X and one Y pays five units of Y. The insured LP
settles for the same amount. -/
theorem insured_pool :
    ((.pay 1 (constantProductPayoff (1*1) 1) : Contract Unit).both (lpDivergenceCover 1 1 1)).pathPV
      (fun _ ↦ 1) (fun _ _ ↦ 4) = 5 := by
  rw [insuredLP_pathPV (by norm_num) (by norm_num) _ _ (by norm_num)]
  norm_num

/-- A seven-unit rebate on the routed order first pays at 100 units of input. -/
theorem rebate_at_threshold :
    let rebate := fun a : ℝ ↦ (routeFillRebate (.const a : Payoff Unit) 1 7
      90 100 40 100 50 (9/10) (4/5)).pathPV (fun _ ↦ 1) (fun _ _ ↦ 1)
    rebate 99 = 0 ∧ rebate 100 = 7 := by
  norm_num [routeFillRebate, Contract.pathPV_pay, Payoff.eval, swapInputForOutput]

/-- Fifty of debt buys 55 of collateral at the initial oracle. Selling 10% higher yields 10.5. -/
theorem liquidator_closing_gain :
    (liquidatorPosition () 1 2 80 115 100 (1/2) (11/10) 100).pathPV
      (fun _ ↦ 1) (fun _ _ ↦ 110) = 21/2 := by
  norm_num [liquidatorPosition, Aave.liquidationRepayment, Contract.pathPV_pay,
    Contract.pathPV_scale, Contract.pathPV_both, Payoff.eval]

/-- The treasury owns one of sixty post-mint shares and receives ten on a pool NAV of 600. -/
theorem treasury_settlement :
    (treasuryLPClaim (.const 600 : Payoff Unit) 1 59 81 100 (1/6)).pathPV
      (fun _ ↦ 1) (fun _ _ ↦ 0) = 10 := by
  simp only [treasuryLPClaim, Contract.pathPV_scale, Contract.pathPV_pay, Payoff.eval, fee_switch.1]
  norm_num

end MathFinLib.Examples.DeFiSettlement
