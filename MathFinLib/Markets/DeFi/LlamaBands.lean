/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Init
public import MathFinLib.Markets.DeFi.ConstantProductAMM
public import Mathlib.Data.Fin.VecNotation

/-!
# crvUSD LLAMMA: band prices and the per-band constant-product reduction

The LLAMMA (the whitepaper's "Lending-Liquidating AMM Algorithm") of the crvUSD
stablecoin concentrates a collateral/stablecoin pool into discrete price **bands**.
This module transcribes the band algebra of the whitepaper and proves its identities:
the band edge prices and their order, the edge shared by consecutive bands, the virtual
balances and the amplified invariant, the pool's price at the two one-sided states, and
the reduction of a single band to the library's constant-product AMM at shifted reserves.

Notation follows the whitepaper. A band with index `n` (a natural number) has top edge
price `bandUpperPrice` (the whitepaper's `p↑(n)`) and bottom edge `bandLowerPrice`
(`p↓(n)`), both obtained from a base price `p_base` by powers of the band ratio
`(A − 1)/A`, where `A > 1` measures the concentration of liquidity. The ratio of the two
edges of one band is the whitepaper's eq. (2) (`bandEdges_ratio`). For `A > 1` and
`p_base > 0` higher indices sit at lower prices (`bandUpperPrice_lt_of_lt`). Consecutive
bands share an edge (`bandUpperPrice_succ_eq_bandLowerPrice`), so at one oracle price the
"current up" price of a band is the "current down" price of the next, eq. (12) and (13)
(`currentUp_eq_currentDown_succ`).

Inside one band, trading works on **virtual balances**. For stablecoin amount `x`,
collateral amount `y`, oracle price `p_o`, band top `p_up` and deposit measure `y₀`, the
virtual balances are `virtualF` and `virtualG` (eq. (3)). Their product is
`p_o · A · (A − 1) · y₀²` for `p_up ≠ 0` (`virtualF_mul_virtualG`). At the band's top,
where `p_o = p_up` and the band holds only collateral (`x = 0`, `y = y₀`), the invariant
equals `p_o · A² · y₀²` (eq. (4), `llammaInvariant_at_top`). With the invariant of
band `n` at that value, `A > 1`, `p_base > 0` and `p_o`, `y₀` nonzero, the pool's price is
`p_o³/p↑(n)²` when the band holds only collateral and `p_o³/p↓(n)²` when it holds only
stablecoin (eq. (8), `spotPrice_all_collateral`, `spotPrice_all_stablecoin`). So the pool's
price in band `n` holding only stablecoin is the pool's price in band `n + 1` holding only
collateral (`spotPrice_no_gap`). These are identities for nonzero parameters; the values are
prices when `p_o` and `y₀` are also positive, which makes the shifted reserves positive.

The per-band reduction: at a fixed oracle price the band trades on the curve of the
library's constant-product pool of `ConstantProductAMM.lean` at the **shifted reserves**
`(x + f, y + g)`. For positive shifted reserves and a deposit `Δ > 0` of stablecoin, the
amplified invariant `llammaInvariant x y f g = (x + f) · (y + g)` is
the squared two-token constant-mean invariant at those reserves (`bandInvariantSq_eq`), the
equal-weight constant-mean out-amount there is the constant-product one
(`bandSwapOut_eq`), a swap with that out-amount preserves the invariant
(`bandSwap_preserves_invariant`), and the spot price is the pool's internal price
(`bandSpotPrice_eq`; the whitepaper's eq. (5) prints the reciprocal ratio). The virtual
balance `g` cannot be paid out: a swap is one the band can settle only if its out-amount is
at most the collateral `y` the band holds. The identities do not need that condition and do
not assume it. They apply `constantMeanInvariant_two_sq_eq`, `swapOut_two_eq_swapOutput`,
`swap_preserves_invariant` and `spotPrice_two_eq_internalPrice` at the shifted reserves.

Scope: the quadratic that determines `y₀` from the balances (eq. (6) and (7)) is not
covered, so the pool-price theorems on eq. (8), (12) and (13) take the invariant's value
as a hypothesis. Also not covered are the adiabatic end states (eq. (9) and (10)), fees, trades
across several bands and the liquidation dynamic.

## Main definitions

* `bandUpperPrice A p_base n`: the band's top edge price `((A − 1)/A)^n · p_base`,
  the whitepaper's `p↑(n)` (eq. (11)).
* `bandLowerPrice A p_base n`: the band's bottom edge price
  `((A − 1)/A)^(n+1) · p_base`, the whitepaper's `p↓(n)` (eq. (11)).
* `virtualF A p_o p_up y₀`: the virtual stablecoin balance
  `(p_o²/p_up) · A · y₀` (eq. (3)).
* `virtualG A p_o p_up y₀`: the virtual collateral balance
  `(p_up/p_o) · (A − 1) · y₀` (eq. (3)).
* `currentDownPrice p_o p_up`: the band's "current down" price `p_o³/p_up²`,
  the whitepaper's `p_cd` (eq. (8)).
* `currentUpPrice p_o p_down`: the band's "current up" price `p_o³/p_down²`,
  the whitepaper's `p_cu` (eq. (8)).
* `llammaInvariant x y f g`: the amplified invariant `(x + f) · (y + g)`
  of eq. (1).

## Main results

* `bandEdges_ratio`: the two edges of one band are in the constant ratio
  `(A − 1)/A` (eq. (2)), for `A > 1` and `p_base > 0`.
* `bandUpperPrice_pos`, `bandUpperPrice_lt_of_lt`: band top prices are
  positive and strictly decreasing in the band index `n`, for `A > 1` and `p_base > 0`.
* `bandUpperPrice_succ_eq_bandLowerPrice`: adjacent bands share an edge.
* `currentUp_eq_currentDown_succ`: at one oracle price, the "current up" price of
  band `n` equals the "current down" price of band `n + 1` (eq. (12) and (13)).
* `virtualF_mul_virtualG`: `f · g = p_o · A · (A − 1) · y₀²`, for `p_up ≠ 0`.
* `llammaInvariant_at_top`: at the band top, where the band holds only collateral
  (`x = 0`, `y = y₀`, `p_o = p_up`), the invariant is `p_o · A² · y₀²` (eq. (4)).
* `spotPrice_all_collateral`: for `A`, `p_o`, `p_up`, `y₀` nonzero and the invariant at
  `p_o · A² · y₀²`, the pool's price at `x = 0` is `p_cd` (eq. (8)).
* `spotPrice_all_stablecoin`: for `A > 1`, `p_base > 0`, `p_o`, `y₀` nonzero and the invariant
  of band `n` at that value, the pool's price at `y = 0` is `p_cu` (eq. (8)).
* `spotPrice_no_gap`: under those conditions in bands `n` and `n + 1`, the two prices at the
  shared edge are equal (eq. (12) and (13)). In these three, the values are prices for
  `A > 1` and `p_o`, `p_up`, `y₀` positive.
* `bandInvariantSq_eq`, `bandSwapOut_eq`, `bandSwap_preserves_invariant`,
  `bandSpotPrice_eq`: the per-band reduction to the constant-product pool
  at positive shifted reserves `(x + f, y + g)`, with a deposit `Δ > 0` for the swaps.

## References

* [M. Egorov, *Curve stablecoin design*][Egorov2022], eq. (1)–(5), (8),
  (11)–(13)

## Tags

LLAMMA, crvUSD, stablecoin, liquidity bands, lending protocol, automated market maker,
MSC 91G80, JEL G23
-/

@[expose] public section

namespace MathFinLib

namespace DeFi

/-- **Band top edge price** `p↑(n)`: the base price `p_base` scaled by one band
ratio `(A − 1)/A` per band index, `((A − 1)/A)^n · p_base` (eq. (11)). A price where
`A > 1` and `p_base > 0` (`bandUpperPrice_pos`); at `A = 0` the ratio is junk. -/
noncomputable def bandUpperPrice (A p_base : ℝ) (n : ℕ) : ℝ :=
  ((A - 1) / A) ^ n * p_base

/-- **Band bottom edge price** `p↓(n)`: one more band ratio below the top edge,
`((A − 1)/A)^(n+1) · p_base` (eq. (11)). A price under the same conditions as
`bandUpperPrice`. -/
noncomputable def bandLowerPrice (A p_base : ℝ) (n : ℕ) : ℝ :=
  ((A - 1) / A) ^ (n + 1) * p_base

/-- **Virtual stablecoin balance** `f`: at oracle price `p_o`, band top `p_up` and
deposit measure `y₀` (the band's deposits denominated in collateral), the constant
across the band `(p_o²/p_up) · A · y₀` (eq. (3)). Junk where `p_up = 0`. -/
noncomputable def virtualF (A p_o p_up y₀ : ℝ) : ℝ :=
  p_o ^ 2 / p_up * A * y₀

/-- **Virtual collateral balance** `g`: the constant across the band
`(p_up/p_o) · (A − 1) · y₀` (eq. (3)). Junk where `p_o = 0`. -/
noncomputable def virtualG (A p_o p_up y₀ : ℝ) : ℝ :=
  p_up / p_o * (A - 1) * y₀

/-- **Current down price** `p_cd`: the price the band trades down to, `p_o³/p_up²` —
the pool's price at the all-collateral state `x = 0` (eq. (8),
`spotPrice_all_collateral`). A price for `p_o, p_up > 0`. -/
noncomputable def currentDownPrice (p_o p_up : ℝ) : ℝ :=
  p_o ^ 3 / p_up ^ 2

/-- **Current up price** `p_cu`: the price the band trades up to, `p_o³/p_down²` —
the pool's price at the all-stablecoin state `y = 0` (eq. (8),
`spotPrice_all_stablecoin`). A price for `p_o, p_down > 0`. -/
noncomputable def currentUpPrice (p_o p_down : ℝ) : ℝ :=
  p_o ^ 3 / p_down ^ 2

/-- **The amplified invariant** of one band: the constant-product shape on the real
balances `x` (stablecoin) and `y` (collateral) shifted by the virtual balances `f`, `g`,
`(x + f) · (y + g)` (eq. (1), written there as `I = (x + f)(y + g)` with the shifted
balances `x′ = x + f`, `y′ = y + g`). The invariant while the oracle price stays
fixed. -/
noncomputable def llammaInvariant (x y f g : ℝ) : ℝ :=
  (x + f) * (y + g)

/-- **The two edges of one band are in the constant ratio** `(A − 1)/A` (eq. (2),
`p↓/p↑ = (A−1)/A`), for `A > 1` and `p_base > 0`. -/
theorem bandEdges_ratio (A p_base : ℝ) (hA : 1 < A) (hp : 0 < p_base) (n : ℕ) :
    bandLowerPrice A p_base n / bandUpperPrice A p_base n = (A - 1) / A := by
  have hA0 : A ≠ 0 := by linarith
  have hp0 : p_base ≠ 0 := ne_of_gt hp
  have hr0 : (A - 1) / A ≠ 0 := div_ne_zero (by linarith) hA0
  have hAr : A * ((A - 1) / A) = A - 1 := by
    field_simp
  unfold bandLowerPrice bandUpperPrice
  field_simp [pow_succ]
  rw [pow_succ, ← mul_assoc, mul_right_comm, hAr]

/-- **Band top prices are positive**: for `A > 1` and `p_base > 0`, every band's top
edge price is positive. -/
theorem bandUpperPrice_pos (A p_base : ℝ) (hA : 1 < A) (hp : 0 < p_base) (n : ℕ) :
    0 < bandUpperPrice A p_base n := by
  have hr : 0 < (A - 1) / A := div_pos (by linarith) (by linarith)
  exact mul_pos (pow_pos hr n) hp

/-- **Band top prices strictly decrease in the band index**: `m < n` puts band `n`
strictly below band `m` in price (higher indices are lower down the price axis). The
`(0, 1)` band ratio `(A − 1)/A` (`A > 1`) raised to a higher power is smaller;
`p_base > 0` passes the order to the price. -/
theorem bandUpperPrice_lt_of_lt (A p_base : ℝ) (hA : 1 < A) (hp : 0 < p_base)
    {m n : ℕ} (hmn : m < n) :
    bandUpperPrice A p_base n < bandUpperPrice A p_base m := by
  have hr : 0 < (A - 1) / A := div_pos (by linarith) (by linarith)
  have hr1 : (A - 1) / A < 1 := by
    rw [div_lt_iff₀ (by linarith : (0 : ℝ) < A)]
    linarith
  exact mul_lt_mul_of_pos_right (pow_lt_pow_right_of_lt_one₀ hr hr1 hmn) hp

/-- **Adjacent bands share an edge**: band `n + 1`'s top price is band `n`'s bottom
price. This is the arithmetic behind eq. (12) and (13). -/
theorem bandUpperPrice_succ_eq_bandLowerPrice (A p_base : ℝ) (n : ℕ) :
    bandUpperPrice A p_base (n + 1) = bandLowerPrice A p_base n :=
  rfl

/-- **The price formulas agree at a shared edge** (behind eq. (12) and (13)): at one oracle
price `p_o`, the "current up" price of band `n`, evaluated at its bottom edge `p↓(n)`, equals
the "current down" price of band `n + 1`, evaluated at its top edge `p↑(n + 1)`. The two edges
are the same price by `bandUpperPrice_succ_eq_bandLowerPrice`. The whitepaper prints `p_cd(n) =
p_cu(n − 1)` (eq. (12)) and `p_cu(n) = p_cd(n + 1)` (eq. (13)); the second is the form here, and
the first is the same identity with the index shifted. `spotPrice_no_gap` states it for the
pools. -/
theorem currentUp_eq_currentDown_succ (A p_base p_o : ℝ) (n : ℕ) :
    currentUpPrice p_o (bandLowerPrice A p_base n)
      = currentDownPrice p_o (bandUpperPrice A p_base (n + 1)) :=
  rfl

/-- **The product of the virtual balances** is `f · g = p_o · A · (A − 1) · y₀²`, for
`p_up ≠ 0`. At `p_o = 0` both sides vanish, so no condition on `p_o` is needed. The
product is not the invariant: eq. (4) gives the invariant the value `p_o · A² · y₀²`. -/
theorem virtualF_mul_virtualG (A p_o p_up y₀ : ℝ) (hp_up : p_up ≠ 0) :
    virtualF A p_o p_up y₀ * virtualG A p_o p_up y₀ = p_o * A * (A - 1) * y₀ ^ 2 := by
  unfold virtualF virtualG
  field_simp

/-- **The invariant at the band top** (eq. (4)): at `p_o = p_up` — the point where
the band holds only collateral, `x = 0` and `y = y₀` — the amplified invariant is
`p_o · A² · y₀²`. At `p_o = 0` both sides vanish, so no condition on `p_o` is
needed. -/
theorem llammaInvariant_at_top (A p_o y₀ : ℝ) :
    llammaInvariant 0 y₀ (virtualF A p_o p_o y₀) (virtualG A p_o p_o y₀)
      = p_o * A ^ 2 * y₀ ^ 2 := by
  rcases eq_or_ne p_o 0 with rfl | hp_o
  · simp [llammaInvariant, virtualF, virtualG]
  · unfold llammaInvariant virtualF virtualG
    field_simp
    ring

/-- **The pool's price at the all-collateral state is the current down price** (eq. (8),
first formula): for `A`, `p_o`, `p_up` and `y₀` nonzero, with `x = 0` and the invariant at the
value `p_o · A² · y₀²` of eq. (4), the price `(x + f)/(y + g)` of eq. (5) is `p_o³/p_up²`. It is
the library's spot price of the equal-weight two-token pool with the collateral reserve first,
stablecoin per collateral. The identity needs only nonzero parameters; the value is a price for
`A`, `p_o`, `p_up` and `y₀` positive, where both shifted reserves are positive. -/
theorem spotPrice_all_collateral (A p_o p_up y₀ y : ℝ) (hA : A ≠ 0) (hp_o : p_o ≠ 0)
    (hp_up : p_up ≠ 0) (hy₀ : y₀ ≠ 0)
    (hI : llammaInvariant 0 y (virtualF A p_o p_up y₀) (virtualG A p_o p_up y₀)
      = p_o * A ^ 2 * y₀ ^ 2) :
    spotPrice (![y + virtualG A p_o p_up y₀, 0 + virtualF A p_o p_up y₀] : Fin 2 → ℝ)
        ![1 / 2, 1 / 2] 0 1
      = currentDownPrice p_o p_up := by
  have hf : 0 + virtualF A p_o p_up y₀ ≠ 0 := by
    rw [zero_add, virtualF]
    positivity
  have hy : y + virtualG A p_o p_up y₀
      = p_o * A ^ 2 * y₀ ^ 2 / (0 + virtualF A p_o p_up y₀) := by
    rw [eq_div_iff hf, mul_comm]
    exact hI
  rw [spotPrice_two_eq_internalPrice, internalPrice, hy, zero_add, virtualF, currentDownPrice]
  field_simp

/-- **The pool's price at the all-stablecoin state is the current up price** (eq. (8), second
formula): for `A > 1`, `p_base > 0` and `p_o`, `y₀` nonzero, with `y = 0` and the invariant of
band `n` at the value `p_o · A² · y₀²` of eq. (4), the price `(x + f)/(y + g)` of eq. (5) is
`p_o³/p↓(n)²`. The spot price is read as in `spotPrice_all_collateral`, and is a price for `p_o`
and `y₀` positive. -/
theorem spotPrice_all_stablecoin (A p_base p_o y₀ x : ℝ) (n : ℕ) (hA : 1 < A)
    (hp : 0 < p_base) (hp_o : p_o ≠ 0) (hy₀ : y₀ ≠ 0)
    (hI : llammaInvariant x 0 (virtualF A p_o (bandUpperPrice A p_base n) y₀)
      (virtualG A p_o (bandUpperPrice A p_base n) y₀) = p_o * A ^ 2 * y₀ ^ 2) :
    spotPrice (![0 + virtualG A p_o (bandUpperPrice A p_base n) y₀,
        x + virtualF A p_o (bandUpperPrice A p_base n) y₀] : Fin 2 → ℝ) ![1 / 2, 1 / 2] 0 1
      = currentUpPrice p_o (bandLowerPrice A p_base n) := by
  have hA0 : A ≠ 0 := by linarith
  have hA1 : A - 1 ≠ 0 := by linarith
  have hp_up : bandUpperPrice A p_base n ≠ 0 := (bandUpperPrice_pos A p_base hA hp n).ne'
  have hratio := bandEdges_ratio A p_base hA hp n
  rw [div_eq_iff hp_up] at hratio
  have hg : 0 + virtualG A p_o (bandUpperPrice A p_base n) y₀ ≠ 0 := by
    rw [zero_add, virtualG]
    positivity
  have hx : x + virtualF A p_o (bandUpperPrice A p_base n) y₀
      = p_o * A ^ 2 * y₀ ^ 2 / (0 + virtualG A p_o (bandUpperPrice A p_base n) y₀) := by
    rw [eq_div_iff hg]
    exact hI
  rw [spotPrice_two_eq_internalPrice, internalPrice, hx, zero_add, virtualG, currentUpPrice,
    hratio]
  field_simp

/-- **No gaps between the bands' pools** (eq. (12) and (13)): at one oracle price, the pool's
price in band `n` holding only stablecoin equals the pool's price in band `n + 1` holding only
collateral. Each band has its own deposit measure, `y₀` and `y₀'`, and its invariant at the value
of eq. (4). The conditions are `A > 1`, `p_base > 0` and `p_o`, `y₀`, `y₀'` nonzero; the two
values are prices for `p_o`, `y₀` and `y₀'` positive. -/
theorem spotPrice_no_gap (A p_base p_o y₀ y₀' x y : ℝ) (n : ℕ) (hA : 1 < A)
    (hp : 0 < p_base) (hp_o : p_o ≠ 0) (hy₀ : y₀ ≠ 0) (hy₀' : y₀' ≠ 0)
    (hI : llammaInvariant x 0 (virtualF A p_o (bandUpperPrice A p_base n) y₀)
      (virtualG A p_o (bandUpperPrice A p_base n) y₀) = p_o * A ^ 2 * y₀ ^ 2)
    (hI' : llammaInvariant 0 y (virtualF A p_o (bandUpperPrice A p_base (n + 1)) y₀')
      (virtualG A p_o (bandUpperPrice A p_base (n + 1)) y₀') = p_o * A ^ 2 * y₀' ^ 2) :
    spotPrice (![0 + virtualG A p_o (bandUpperPrice A p_base n) y₀,
        x + virtualF A p_o (bandUpperPrice A p_base n) y₀] : Fin 2 → ℝ) ![1 / 2, 1 / 2] 0 1
      = spotPrice (![y + virtualG A p_o (bandUpperPrice A p_base (n + 1)) y₀',
        0 + virtualF A p_o (bandUpperPrice A p_base (n + 1)) y₀'] : Fin 2 → ℝ)
          ![1 / 2, 1 / 2] 0 1 := by
  rw [spotPrice_all_stablecoin A p_base p_o y₀ x n hA hp hp_o hy₀ hI,
    spotPrice_all_collateral A p_o _ y₀' y (by linarith) hp_o
      (bandUpperPrice_pos A p_base hA hp (n + 1)).ne' hy₀' hI',
    currentUp_eq_currentDown_succ]

/-- **The band invariant is the squared two-token constant-mean invariant at the shifted
reserves**: for positive shifted reserves, `(x + f) · (y + g)` is the square of
`constantMeanInvariant ![x + f, y + g] ![1/2, 1/2]`. This is
`constantMeanInvariant_two_sq_eq` at the reserves `(x + f, y + g)`. -/
theorem bandInvariantSq_eq (x y f g : ℝ) (hx : 0 < x + f) (hy : 0 < y + g) :
    (constantMeanInvariant (![x + f, y + g] : Fin 2 → ℝ) ![1 / 2, 1 / 2]) ^ 2
      = llammaInvariant x y f g :=
  constantMeanInvariant_two_sq_eq (x + f) (y + g) hx hy

/-- **The out-amount at the shifted reserves is the constant-product one**: for a deposit
`Δ` of stablecoin with `0 < x + f + Δ`, the equal-weight constant-mean out-amount at reserves
`(x + f, y + g)` is `swapOutput (x + f) (y + g) Δ` of collateral (`swapOut_two_eq_swapOutput`).
It is an amount the band can pay only when it is at most the collateral `y` the band holds,
since `g` is virtual; the identity does not assume this. -/
theorem bandSwapOut_eq (x y f g Δ : ℝ) (h : 0 < x + f + Δ) :
    swapOut (![x + f, y + g] : Fin 2 → ℝ) ![1 / 2, 1 / 2] 0 1 Δ
      = swapOutput (x + f) (y + g) Δ :=
  swapOut_two_eq_swapOutput (x + f) (y + g) Δ h

/-- **A swap at the shifted reserves preserves the amplified invariant**: with the shift
`(f, g)` fixed, `0 < x + f` and `0 < Δ`, moving `Δ` stablecoin in and
`swapOutput (x + f) (y + g) Δ` collateral out keeps `(x + f) · (y + g)` constant
(`swap_preserves_invariant` at the shifted reserves). The swap is one the band can settle when
the out-amount is at most `y`; otherwise the remaining collateral is negative. -/
theorem bandSwap_preserves_invariant (x y f g Δ : ℝ) (hx : 0 < x + f) (hΔ : 0 < Δ) :
    llammaInvariant (x + Δ) (y - swapOutput (x + f) (y + g) Δ) f g
      = llammaInvariant x y f g := by
  have e1 : x + Δ + f = x + f + Δ := by ring
  have e2 : y - swapOutput (x + f) (y + g) Δ + g
      = y + g - swapOutput (x + f) (y + g) Δ := by ring
  unfold llammaInvariant
  rw [e1, e2]
  exact swap_preserves_invariant (x + f) (y + g) Δ hx hΔ

/-- **The spot price at the shifted reserves is the pool's internal price**: the
equal-weight two-token spot price `spotPrice ![x + f, y + g] ![1/2, 1/2] 0 1` is the
constant-product internal price `(y + g)/(x + f)` (`spotPrice_two_eq_internalPrice`). This is
collateral out per stablecoin in; the whitepaper's eq. (5) prints the reciprocal,
`p = (f + x)/(g + y)`. It is a price for positive shifted reserves; at `x + f = 0` it is junk. -/
theorem bandSpotPrice_eq (x y f g : ℝ) :
    spotPrice (![x + f, y + g] : Fin 2 → ℝ) ![1 / 2, 1 / 2] 0 1
      = internalPrice (x + f) (y + g) :=
  spotPrice_two_eq_internalPrice (x + f) (y + g)

end DeFi

end MathFinLib
