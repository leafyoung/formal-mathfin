/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Contracts.Instruments.StructuredNotes
public import MathFinLib.Markets.DeFi.Aave
public import MathFinLib.Markets.DeFi.LPContract
public import MathFinLib.Markets.DeFi.VaultShares

/-!
# Dated claims on lending pools, vaults and perpetual futures

A utilization-indexed lending leg fixes the borrower's rate before each payment. A perpetual
position here has a specified close date and pays discrete funding on observed mark and signed
rate. The holder of a vault can retain its capped principal or its residual yield at redemption.
A separate insurance claim makes up the fee-free constant-product LP's shortfall against holding
its initial reserves. Economic calendars use fixing ≤ payment, with all funding paid by close.
All contracts settle in one currency. The vault strips here settle once, at redemption.

## Main definitions

* `utilizationCoupon`, `utilizationLoanLeg`: a kinked rate fixing and the loan's interest schedule.
* `poolReserveCoupon`, `borrowRateCollar`: the treasury's lending income and a borrower's hedge.
* `fundingLeg`, `fundedPerpPosition`, `fixedFundingSwap`: discrete funding and its fixed-rate hedge.
* `vaultYieldStrip`, `lpDivergenceCover`: residual vault proceeds and LP shortfall protection.

## Main results

* `pathPV_utilizationLoanLeg`, `pathPV_fundedPerpPosition`: discounted fixing-by-fixing valuations.
* `roundedVaultStrips_le_deposit`: immediate redemption bounds the combined principal and yield.
* `insuredLP_price`: a fee-free LP with shortfall cover has the same market price as holding
  the original tokens on positive terminal price paths.

## References

* [Aave, *Aave Protocol Whitepaper*][Aave2020], utilization-based interest rates
* [Pendle, *Yield Tokenization*][PendleYield], principal and yield claims
* [Santoro et al., *Tokenized Vaults*][ERC4626], share redemption
* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], fixed and floating legs
* [Adams, Zinsmeister and Robinson, *Uniswap v2 Core*][AdamsZinsmeisterRobinson2020]

## Tags

decentralized finance, funding payment, yield token, utilization, impermanent loss, MSC 91G20
-/

@[expose] public section

namespace MathFinLib.DeFi

open Contracts MeasureTheory
open scoped NNReal

variable {ι : Type*}

/-- The borrower rate as cash, linear exposure to utilization, and a call at the optimal level. -/
noncomputable def utilizationCoupon (i : ι) (fixing : ℝ≥0) (base s₁ s₂ kink : ℝ) : Payoff ι :=
  let u : Payoff ι := .obs i fixing
  .add (.add (.const base) (.mul (.const (s₁ / kink)) u))
    (.mul (.const (s₂ / (1 - kink) - s₁ / kink)) (u.call kink))

theorem eval_utilizationCoupon (s : Scenario ι) (i : ι) (t : ℝ≥0) (base s₁ s₂ : ℝ)
    {kink : ℝ} (hk : kink ≠ 0) :
    (utilizationCoupon i t base s₁ s₂ kink).eval s = Aave.kinkedRate base s₁ s₂ kink (s i t) := by
  simp [utilizationCoupon, Payoff.eval, Aave.kinkedRate_eq_affine_add_hinge _ _ _ hk]

/-- Gross interest paid by the borrower to the pool. The exposure is the outstanding
notional times the accrual fraction for each period. -/
noncomputable def utilizationLoanLeg (i : ι) (fixing payment : ℕ → ℝ≥0)
    (exposure : ℕ → ℝ) (base s₁ s₂ kink : ℝ) (n : ℕ) : Contract ι :=
  payFlows payment (fun j ↦ .mul (.const (exposure j))
    (utilizationCoupon i (fixing j) base s₁ s₂ kink)) n

theorem pathPV_utilizationLoanLeg (D : ℝ≥0 → ℝ) (s : Scenario ι) (i : ι)
    (fixing payment : ℕ → ℝ≥0) (exposure : ℕ → ℝ) (base s₁ s₂ : ℝ) {kink : ℝ}
    (hk : kink ≠ 0) (n : ℕ) :
    (utilizationLoanLeg i fixing payment exposure base s₁ s₂ kink n).pathPV D s =
      ∑ j ∈ Finset.range n, D (payment j) *
        (exposure j * Aave.kinkedRate base s₁ s₂ kink (s i (fixing j))) := by
  simp only [utilizationLoanLeg, pathPV_payFlows, Payoff.eval,
    eval_utilizationCoupon _ _ _ _ _ _ hk]

/-- A supplier's interest per unit deposited, for one fixing. The pool retains the fraction
`reserve` of gross interest, and only the utilized fraction of deposits earns the borrow rate. -/
noncomputable def supplierCoupon (i : ι) (fixing : ℝ≥0) (base s₁ s₂ kink reserve accrual : ℝ) :
    Payoff ι :=
  .mul (.const ((1-reserve)*accrual)) (.mul (.obs i fixing)
    (utilizationCoupon i fixing base s₁ s₂ kink))

/-- With a year as time unit, the supplier receives the non-retained part of the pool's one-step
liquidity index increment. -/
theorem eval_supplierCoupon (s : Scenario ι) (i : ι) (t : ℝ≥0) (base s₁ s₂ : ℝ)
    {kink : ℝ} (hk : kink ≠ 0) (reserve accrual : ℝ) :
    (supplierCoupon i t base s₁ s₂ kink reserve accrual).eval s =
      (1-reserve) * (Aave.liquidityIndexStep (Aave.kinkedRate base s₁ s₂ kink (s i t))
        (s i t) accrual 1 - 1) := by
  simp [supplierCoupon, Payoff.eval, eval_utilizationCoupon _ _ _ _ _ _ hk, Aave.liquidityIndexStep]
  ring

/-- Treasury income per unit deposited. The reserve receives its share of interest earned on
utilized deposits over the accrual period. -/
noncomputable def poolReserveCoupon (i : ι) (fixing : ℝ≥0) (base s₁ s₂ kink reserve accrual : ℝ) :
    Payoff ι :=
  .mul (.const (reserve*accrual)) (.mul (.obs i fixing)
    (utilizationCoupon i fixing base s₁ s₂ kink))

/-- The treasury and depositors divide the gross interest earned on the utilized balance. -/
theorem supplier_add_reserve (s : Scenario ι) (i : ι) (t : ℝ≥0) (base s₁ s₂ : ℝ)
    {kink : ℝ} (hk : kink ≠ 0) (reserve accrual : ℝ) :
    (supplierCoupon i t base s₁ s₂ kink reserve accrual).eval s +
      (poolReserveCoupon i t base s₁ s₂ kink reserve accrual).eval s =
      accrual * s i t * Aave.kinkedRate base s₁ s₂ kink (s i t) := by
  simp only [supplierCoupon, poolReserveCoupon, Payoff.eval, eval_utilizationCoupon _ _ _ _ _ _ hk]
  ring

/-- A borrower receives the call above the cap and writes the put below the floor on the
utilization-implied borrowing rate. Each leg has unit rate exposure. -/
noncomputable def borrowRateCollar (i : ι) (fixing payment : ℝ≥0) (base s₁ s₂ kink lo hi : ℝ) :
    Contract ι :=
  let rate := utilizationCoupon i fixing base s₁ s₂ kink
  .pay payment (.sub (rate.call hi) (rate.put lo))

/-- Net of the collar settlement, the borrowing rate is clipped to the negotiated interval. -/
theorem rate_net_collar (s : Scenario ι) (i : ι) (t T : ℝ≥0) (base s₁ s₂ : ℝ)
    {kink : ℝ} (hk : kink ≠ 0) {lo hi : ℝ} (h : lo ≤ hi) :
    let r := Aave.kinkedRate base s₁ s₂ kink (s i t)
    r - (borrowRateCollar i t T base s₁ s₂ kink lo hi).pathPV (fun _ ↦ 1) s =
      min hi (max lo r) := by
  dsimp only
  simp only [borrowRateCollar, Contract.pathPV_pay, Payoff.eval, one_mul,
    eval_utilizationCoupon _ _ _ _ _ _ hk]
  grind

/-- Positive funding is received by the short and paid by the long. `rate` is already the
signed rate for the fixing interval. -/
noncomputable def fundingLeg (mark rate : ι) (fixing payment : ℕ → ℝ≥0)
    (size : ℝ) (n : ℕ) : Contract ι :=
  payFlows payment (fun j ↦ .mul (.const size) (.mul (.obs mark (fixing j))
    (.obs rate (fixing j)))) n

/-- P&L for a signed number of base units closed at `T` against the mark, net of the funding leg. -/
noncomputable def fundedPerpPosition (mark rate : ι) (fixing payment : ℕ → ℝ≥0)
    (entry size : ℝ) (T : ℝ≥0) (n : ℕ) : Contract ι :=
  (.pay T (.mul (.const size) (.sub (.obs mark T) (.const entry))) : Contract ι).both
    ((fundingLeg mark rate fixing payment size n).scale (-1))

theorem pathPV_fundedPerpPosition (D : ℝ≥0 → ℝ) (s : Scenario ι) (mark rate : ι)
    (fixing payment : ℕ → ℝ≥0) (entry size : ℝ) (T : ℝ≥0) (n : ℕ) :
    (fundedPerpPosition mark rate fixing payment entry size T n).pathPV D s =
      D T * (size * (s mark T - entry)) - ∑ j ∈ Finset.range n,
        D (payment j) * (size * (s mark (fixing j) * s rate (fixing j))) := by
  simp [fundedPerpPosition, fundingLeg, Contract.pathPV_both, Contract.pathPV_scale,
    Contract.pathPV_pay, pathPV_payFlows, Payoff.eval, sub_eq_add_neg]

/-- A long hedges floating funding by receiving the mark-based funding leg and paying a fixed
cash amount at each payment. The fixed amounts can incorporate the hedged notional. -/
noncomputable def fixedFundingSwap (mark rate : ι) (fixing payment : ℕ → ℝ≥0)
    (size : ℝ) (fixed : ℕ → ℝ) (n : ℕ) : Contract ι :=
  (fundingLeg mark rate fixing payment size n).both
    ((fixedFlows payment fixed n).scale (-1))

/-- Holding a long together with its funding swap removes all floating funding exposure at
the actual payment dates. The close-date mark and the agreed fixed payments remain. -/
theorem hedgedPerp_pathPV (D : ℝ≥0 → ℝ) (s : Scenario ι) (mark rate : ι)
    (fixing payment : ℕ → ℝ≥0) (entry size : ℝ) (fixed : ℕ → ℝ) (T : ℝ≥0) (n : ℕ) :
    ((fundedPerpPosition mark rate fixing payment entry size T n).both
      (fixedFundingSwap mark rate fixing payment size fixed n)).pathPV D s =
      D T * (size * (s mark T - entry)) - ∑ j ∈ Finset.range n, D (payment j) * fixed j := by
  simp only [fundedPerpPosition, fixedFundingSwap, Contract.pathPV_both, Contract.pathPV_scale,
    Contract.pathPV_pay, pathPV_fixedFlows, Payoff.eval]
  ring

/-- Principal is the secured redemption of the vault asset payoff at face `face`. This strip
owns its excess above face, with all proceeds paid at redemption. -/
noncomputable def vaultYieldStrip (proceeds : Payoff ι) (face : ℝ) (T : ℝ≥0) : Contract ι :=
  .pay T (proceeds.call face)

/-- When both strips are issued on the shares just purchased, their combined immediate payout
uses the vault's updated backing and supply, and cannot exceed the deposited whole units. -/
theorem roundedVaultStrips_le_deposit {assets supply amount : ℕ} (ha : 0 < assets) (hs : 0 < supply)
    (T : ℝ≥0) (face : ℝ) (s : Scenario ι) :
    let m := VaultShares.deposit assets supply amount
    let u : Payoff ι := .const (VaultShares.redeem (assets+amount) (supply+m) m)
    ((securedRedemption u face T).both (vaultYieldStrip u face T)).pathPV
      (fun _ ↦ 1) s ≤ amount := by
  dsimp only
  rw [show ∀ u : Payoff ι, ((securedRedemption u face T).both (vaultYieldStrip u face T)).pathPV
      (fun _ ↦ 1) s = u.eval s from fun u ↦
    (securedRedemption_add_residual u face T (fun _ ↦ 1) s).trans (by simp [Contract.pathPV_pay])]
  change (VaultShares.redeem _ _ _ : ℝ) ≤ _
  exact_mod_cast VaultShares.redeem_after_deposit_le (amount := amount) ha hs

/-- Cover for a constant-product LP's shortfall against holding its initial reserves. -/
noncomputable def lpDivergenceCover (x y : ℝ) (T : ℝ≥0) : Contract Unit :=
  .pay T (.max (.sub (hodlPayoff x y T) (constantProductPayoff (x * y) T)) (.const 0))

theorem insuredLP_pathPV {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (T : ℝ≥0)
    (s : Scenario Unit) (hs : 0 < s () T) (D : ℝ≥0 → ℝ) :
    ((.pay T (constantProductPayoff (x*y) T) : Contract Unit).both
      (lpDivergenceCover x y T)).pathPV D s = D T * (x * s () T + y) := by
  have h := impermanentLoss_nonpos (r := s () T * x / y) (by positivity)
  have hhold : 0 ≤ x * s () T + y := by positivity
  simp only [lpDivergenceCover, Contract.pathPV_both, Contract.pathPV_pay, Payoff.eval,
    eval_hodlPayoff, eval_constantProductPayoff_eq_hodl_mul hx hy T s hs]
  rw [max_eq_left (by nlinarith [mul_nonpos_of_nonneg_of_nonpos hhold h])]
  ring

/-- The entire insured position can be priced as one hold portfolio, since their discounted
cash flows agree on the model's price paths. -/
theorem insuredLP_price {Ω : Type*} [MeasurableSpace Ω] (M : Market Unit Ω) (Q : Measure Ω)
    (T : ℝ≥0) (hs : ∀ ω, 0 < M.asset () T ω) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    M.price Q ((.pay T (constantProductPayoff (x*y) T) : Contract Unit).both
      (lpDivergenceCover x y T)) = M.price Q (.pay T (hodlPayoff x y T)) := by
  simp only [Market.price_contract, Contract.value]
  apply integral_congr_ae
  filter_upwards with ω
  simp only [HasCashflows.pathPV_contract]
  rw [insuredLP_pathPV hx hy T (scenarioAt M.asset ω) (hs ω), Contract.pathPV_pay, eval_hodlPayoff]

end MathFinLib.DeFi
