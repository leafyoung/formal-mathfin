/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Markets.DeFi.Compound

/-!
# Integer conversion in a funded share vault

A fee-free proportional vault holds a positive balance and has circulating shares. Deposits and
redemptions round down in the smallest units. The backing and supply used by a quotation are
taken at the same instant. The real-valued exchange rate uses Compound's existing definition.

## Main definitions

* `VaultShares.deposit` and `VaultShares.redeem`: the two integer conversions.

## Main results

* `VaultShares.deposit_bounds`: the shares issued bracket the exact pro-rata claim.
* `VaultShares.deposit_preserves_backing`: a deposit preserves or increases backing per old share.
* `VaultShares.redeem_after_deposit_le`: immediate redemption at the updated totals returns
  at most the amount paid, including vaults with nonintegral exchange ratios.

## References

* [Santoro et al., *Tokenized Vaults*][ERC4626], convertToShares and convertToAssets
* [Leshner and Hayes, *Compound: The Money Market Protocol*][LeshnerHayes2019], §2

## Tags

tokenized vault, shares, redemption, exchange rate, integer rounding, MSC 91G80, JEL G23
-/

@[expose] public section

namespace MathFinLib.DeFi.VaultShares

/-- Whole shares for a deposit at the prevailing proportional exchange rate. -/
def deposit (assets supply amount : ℕ) : ℕ := amount * supply / assets

/-- Whole asset units returned by redeeming shares at the prevailing exchange rate. -/
def redeem (assets supply shares : ℕ) : ℕ := shares * assets / supply

theorem deposit_bounds {assets supply amount : ℕ} (h : 0 < assets) :
    deposit assets supply amount * assets ≤ amount * supply ∧
      amount * supply < (deposit assets supply amount + 1) * assets := by
  exact ⟨(Nat.le_div_iff_mul_le h).mp le_rfl,
    (Nat.div_lt_iff_lt_mul h).mp (Nat.lt_succ_self _)⟩

/-- An investor obtains at least the requested number of shares precisely when the deposit
covers their pro-rata backing. -/
theorem le_deposit_iff {assets supply amount shares : ℕ} (h : 0 < assets) :
    shares ≤ deposit assets supply amount ↔ shares * assets ≤ amount * supply :=
  Nat.le_div_iff_mul_le h

/-- Minting rounded-down shares keeps the real exchange rate of outstanding shares from falling. -/
theorem deposit_preserves_backing {assets supply amount : ℕ} (ha : 0 < assets) (hs : 0 < supply) :
    Compound.exchangeRate assets 0 0 supply ≤
      Compound.exchangeRate (assets + amount : ℕ) 0 0
        (supply + deposit assets supply amount : ℕ) := by
  have h : (deposit assets supply amount : ℝ) * assets ≤ (amount : ℝ) * supply := by
    exact_mod_cast (deposit_bounds (supply := supply) (amount := amount) ha).1
  have hs' : 0 < (supply : ℝ) := by exact_mod_cast hs
  simp only [Compound.exchangeRate, add_zero, sub_zero, Nat.cast_add]
  rw [div_le_div_iff₀ hs' (by positivity)]
  linarith only [h]

/-- The updated denominator includes the minted shares. This is a sequential deposit and
redemption with no intervening yield, fees, transfers or other users. -/
theorem redeem_after_deposit_le {assets supply amount : ℕ} (ha : 0 < assets) (hs : 0 < supply) :
    let minted := deposit assets supply amount
    redeem (assets + amount) (supply + minted) minted ≤ amount := by
  let m := deposit assets supply amount
  change m * (assets + amount) / (supply + m) ≤ amount
  have h := (deposit_bounds (supply := supply) (amount := amount) ha).1
  change m * assets ≤ amount * supply at h
  have denom : 0 < supply + m := by omega
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul denom).mpr
  nlinarith

end MathFinLib.DeFi.VaultShares
