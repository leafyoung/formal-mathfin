/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Markets.DeFi.UniswapMechanics

/-!
# Pool shares for proportional liquidity

For a funded two-token pool, the smaller of the two deposit ratios determines how many shares
can be issued without diluting either reserve. Matching deposits leave the pool price unchanged.
Growth of the constant product between fee collections supports a mint to a protocol treasury.
Its post-mint ownership fraction is the agreed share of fee growth measured in square-root
liquidity. Amounts are real and rounding is excluded.

## Main definitions

* `liquidityMint`: shares against both deposited amounts in an existing pool.
* `protocolMint`: shares issued to deliver a fraction of post-mint supply.

## Main results

* `le_liquidityMint_iff`: the two simultaneous reserve constraints are necessary and sufficient.
* `proportional_join_exit`: a matched join preserves price and immediate pro-rata exit recovers
  both deposits.
* `protocolMint_feeGrowth`: the treasury receives its specified fraction of the fee-growth
  measure `lpFeeShare`.

## References

* [Adams, Zinsmeister and Robinson, *Uniswap v2 Core*][AdamsZinsmeisterRobinson2020], §2.4

## Tags

liquidity provision, constant product, protocol fee, share dilution, MSC 91G80
-/

@[expose] public section

namespace MathFinLib.DeFi

/-- Pro-rata share issuance limited by both amounts received. -/
noncomputable def liquidityMint (x y supply dx dy : ℝ) : ℝ :=
  supply * min (dx / x) (dy / y)

theorem le_liquidityMint_iff {x y supply dx dy shares : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hs : 0 < supply) :
    shares ≤ liquidityMint x y supply dx dy ↔
      shares * x ≤ dx * supply ∧ shares * y ≤ dy * supply := by
  rw [liquidityMint, ← div_le_iff₀' hs, le_min_iff, div_le_div_iff₀ hs hx, div_le_div_iff₀ hs hy]

/-- A deposit in the reserve ratio mints exactly the same proportion of the old supply. It
preserves spot price and both newly deposited amounts are redeemable from the updated reserves. -/
theorem proportional_join_exit {x y supply a : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hs : 0 < supply) (ha : 0 ≤ a) :
    let m := liquidityMint x y supply (a*x) (a*y)
    m = a*supply ∧ internalPrice (x+a*x) (y+a*y) = internalPrice x y ∧
      m / (supply+m) * (x+a*x) = a*x ∧ m / (supply+m) * (y+a*y) = a*y := by
  have h1 : 0 < 1 + a := by positivity
  have hm : liquidityMint x y supply (a*x) (a*y) = a*supply := by
    simp [liquidityMint, hx.ne', hy.ne', mul_comm supply]
  dsimp only
  rw [hm]
  simp only [internalPrice, ← one_add_mul, mul_div_mul_left _ _ h1.ne']
  refine ⟨trivial, trivial, ?_, ?_⟩ <;> field_simp

/-- Number of new shares whose post-mint ownership is the requested fraction. -/
noncomputable def protocolMint (supply fraction : ℝ) : ℝ := supply * fraction / (1 - fraction)

/-- A fee switch takes a fraction `φ` of the increase in square-root liquidity between positive
products `k₀ ≤ k₁`. Existing shares are diluted by exactly that slice of total value. -/
theorem protocolMint_feeGrowth {supply k₀ k₁ φ : ℝ} (hs : 0 < supply) (h0 : 0 < k₀)
    (hk : k₀ ≤ k₁) (hφ : φ ∈ Set.Icc 0 1) :
    let f := φ * lpFeeShare k₀ k₁
    let m := protocolMint supply f
    0 ≤ m ∧ m / (supply + m) = f := by
  let f := φ * lpFeeShare k₀ k₁
  have hf : 0 ≤ f := mul_nonneg hφ.1 (lpFeeShare_nonneg _ _ (h0.trans_le hk) hk)
  have hlt : f < 1 := calc
    f ≤ lpFeeShare k₀ k₁ := mul_le_of_le_one_left (lpFeeShare_nonneg _ _ (h0.trans_le hk) hk) hφ.2
    _ < 1 := sub_lt_self _ (Real.sqrt_pos.2 (div_pos h0 (h0.trans_le hk)))
  change 0 ≤ protocolMint supply f ∧ protocolMint supply f / (supply + protocolMint supply f) = f
  have hd := sub_pos.mpr hlt
  have hn : 0 ≤ protocolMint supply f := div_nonneg (mul_nonneg hs.le hf) hd.le
  refine ⟨hn, (div_eq_iff (add_pos_of_pos_of_nonneg hs hn).ne').2 ?_⟩
  unfold protocolMint
  field_simp [hd.ne']
  ring

end MathFinLib.DeFi
