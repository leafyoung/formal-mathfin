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

The LLAMMA (liquid market maker) of the crvUSD stablecoin concentrates a
collateral/stablecoin pool into discrete price **bands**. This module
formalises the band algebra of the whitepaper: the band edge prices and
their monotonicity, the no-gap adjacency of consecutive bands, the virtual
balances and the amplified invariant, and the reduction of a single band
to the library's constant-product AMM at shifted reserves.

Notation follows the whitepaper. A band with index `n` (a natural number)
has top edge price `bandUpperPrice` (the whitepaper's `p↑(n)`) and bottom
edge `bandLowerPrice` (`p↓(n)`), both grown from a base price `p_base` by
the band ratio `(A − 1)/A`, where `A > 1` is the concentration parameter
(`bandEdges_ratio` is the whitepaper's eq. (2), the two edges of one band).
Higher bands sit at lower prices: the band prices are strictly decreasing
in `n` (`bandUpperPrice_lt_of_lt`). Consecutive bands share an edge
(`bandUpperPrice_succ_eq_bandLowerPrice`), which makes the whitepaper's
"current up" and "current down" prices of neighbouring bands agree —
the no-gap condition, eq. (12)/(13) (`currentUp_eq_currentDown_succ`).

Inside one band, trading works on **virtual balances**. For stablecoin
amount `x`, collateral amount `y`, oracle price `p_o`, band top `p_up` and
deposit measure `y₀`, the virtual balances are `virtualF` and `virtualG`
(eq. (3)); their product is `p_o · A · (A − 1) · y₀²`
(`virtualF_mul_virtualG`), and at the band's top, where `p_o = p_up` and the band
holds only collateral (`x = 0`, `y = y₀`), the invariant equals `p_o · A² · y₀²`
(eq. (4), `llammaInvariant_at_top`). With the invariant at that value, the pool's price is
`p_o³/p_up²` when the band holds only collateral and `p_o³/p_down²` when it holds only
stablecoin (eq. (8), `internalPrice_all_collateral`, `internalPrice_all_stablecoin`).

The per-band reduction: at a fixed oracle price the band is exactly the
library's constant-product pool of `ConstantProductAMM.lean` on the
**shifted reserves** `(x + f, y + g)`. The amplified invariant
`llammaInvariant x y f g = (x + f) · (y + g)` is the squared two-token
constant-mean invariant at those reserves (`bandInvariantSq_eq`), a swap
inside the band has the constant-product out-amount at those reserves
(`bandSwapOut_eq`) and preserves the invariant (`bandSwap_preserves_invariant`),
and the band's price is the pool's internal price (`bandSpotPrice_eq`; the whitepaper's
eq. (5) prints the reciprocal ratio).
The statements name the tagged two-token specialisations
(`constantMeanInvariant_two_sq_eq`, `spotPrice_two_eq_internalPrice`,
`swapOut_two_eq_swapOutput`) applied at the shifted reserves.

Scope: the adiabatic end-state formulas (whitepaper eq. (9)/(10)) and the
liquidation dynamic are not covered. Neither is the quadratic for `y₀` (eq. (6)/(7)): the
theorems on eq. (8) take the invariant's value as a hypothesis on the balances.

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
  `(A − 1)/A` (eq. (2)).
* `bandUpperPrice_pos`, `bandUpperPrice_lt_of_lt`: band top prices are
  positive and strictly decreasing in the band index `n`, for `A > 1` and `p_base > 0`.
* `bandUpperPrice_succ_eq_bandLowerPrice`: adjacent bands share an edge.
* `currentUp_eq_currentDown_succ`: the "current up" price of band `n`
  equals the "current down" price of band `n + 1` — the no-gap condition
  of eq. (12)/(13).
* `virtualF_mul_virtualG`: `f · g = p_o · A · (A − 1) · y₀²`.
* `llammaInvariant_at_top`: at the band top, where the band holds only collateral
  (`x = 0`, `y = y₀`, `p_o = p_up`), the invariant is `p_o · A² · y₀²` (eq. (4)).
* `internalPrice_all_collateral`, `internalPrice_all_stablecoin`: with the invariant at
  `p_o · A² · y₀²`, the pool's prices at the two one-sided states are `p_cd` and `p_cu` (eq. (8)).
* `bandInvariantSq_eq`, `bandSwapOut_eq`, `bandSwap_preserves_invariant`,
  `bandSpotPrice_eq`: the per-band reduction to the constant-product pool
  at shifted reserves `(x + f, y + g)`.

## References

* [M. Egorov, *Curve stablecoin design*][Egorov2022], eq. (1)–(13)

## Tags

LLAMMA, crvUSD, stablecoin, liquidity bands, lending protocol, automated market maker,
MSC 91G80, JEL G23
-/

@[expose] public section

namespace MathFinLib

namespace DeFi

/-- **Band top edge price** `p↑(n)`: grown from the base price `p_base` by one band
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
`internalPrice_all_collateral`). A price for `p_o, p_up > 0`. -/
noncomputable def currentDownPrice (p_o p_up : ℝ) : ℝ :=
  p_o ^ 3 / p_up ^ 2

/-- **Current up price** `p_cu`: the price the band trades up to, `p_o³/p_down²` —
the pool's price at the all-stablecoin state `y = 0` (eq. (8),
`internalPrice_all_stablecoin`). A price for `p_o, p_down > 0`. -/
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
`p↓/p↑ = (A−1)/A`), for `A > 1` and `p_base > 0`. This ratio is the concentration
parameter's whole role in the band lattice: `A > 1` makes it lie in `(0, 1)`, which
is what orders the bands. -/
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
price. The bands tile the price axis without overlap, and this identity is the
arithmetic behind the no-gap condition of eq. (12)/(13). -/
theorem bandUpperPrice_succ_eq_bandLowerPrice (A p_base : ℝ) (n : ℕ) :
    bandUpperPrice A p_base (n + 1) = bandLowerPrice A p_base n :=
  rfl

/-- **No gaps between bands** (eq. (12)/(13)): the "current up" price `p_cu` of band
`n`, which trades on band `n`'s bottom edge `p↓(n)`, equals the "current down" price
`p_cd` of band `n + 1`, which trades on that band's top edge `p↑(n + 1)` — the two
edges are the same price by `bandUpperPrice_succ_eq_bandLowerPrice`. The whitepaper
prints this as `p_cd(n) = p_cu(n − 1)` (eq. (12)) and `p_cu(n) = p_cd(n + 1)` (eq.
(13)); the `n + 1` form here is the same identity with the natural-number index
shifted so that no band `−1` is named. -/
theorem currentUp_eq_currentDown_succ (A p_base p_o : ℝ) (n : ℕ) :
    currentUpPrice p_o (bandLowerPrice A p_base n)
      = currentDownPrice p_o (bandUpperPrice A p_base (n + 1)) :=
  rfl

/-- **The virtual balances multiply to the band's liquidity constant**: `f · g =
p_o · A · (A − 1) · y₀²`, for `p_up ≠ 0` (the junk point of `virtualF`'s ratio). At
`p_o = 0` both sides vanish, so no condition on `p_o` is needed. The product is
constant across the band, as is the invariant `I = p_o · A ^ 2 * y₀ ^ 2` that the
shifted constant-product curve carries (eq. (4)); the two differ by the factor
`A / (A - 1)`. -/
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
first formula): with `x = 0` and the invariant at the value `p_o · A² · y₀²` of eq. (4), the
price `(x + f)/(y + g)` of eq. (5) is `p_o³/p_up²`. `internalPrice` is applied with the
collateral reserve first, which gives the whitepaper's stablecoin-per-collateral direction. -/
theorem internalPrice_all_collateral (A p_o p_up y₀ y : ℝ) (hA : A ≠ 0) (hp_o : p_o ≠ 0)
    (hp_up : p_up ≠ 0) (hy₀ : y₀ ≠ 0)
    (hI : llammaInvariant 0 y (virtualF A p_o p_up y₀) (virtualG A p_o p_up y₀)
      = p_o * A ^ 2 * y₀ ^ 2) :
    internalPrice (y + virtualG A p_o p_up y₀) (0 + virtualF A p_o p_up y₀)
      = currentDownPrice p_o p_up := by
  have hf : 0 + virtualF A p_o p_up y₀ ≠ 0 := by
    rw [zero_add, virtualF]
    positivity
  have hy : y + virtualG A p_o p_up y₀
      = p_o * A ^ 2 * y₀ ^ 2 / (0 + virtualF A p_o p_up y₀) := by
    rw [eq_div_iff hf, mul_comm]
    exact hI
  rw [internalPrice, hy, zero_add, virtualF, currentDownPrice]
  field_simp

/-- **The pool's price at the all-stablecoin state is the current up price** (eq. (8), second
formula): with `y = 0` and the invariant at the value `p_o · A² · y₀²` of eq. (4), the price
`(x + f)/(y + g)` of eq. (5) is `p_o³/p_down²`, where the band's bottom edge `p_down` is in the
ratio of eq. (2) to its top edge. -/
theorem internalPrice_all_stablecoin (A p_o p_up p_down y₀ x : ℝ) (hA : 1 < A)
    (hp_o : p_o ≠ 0) (hp_up : p_up ≠ 0) (hy₀ : y₀ ≠ 0)
    (hratio : p_down / p_up = (A - 1) / A)
    (hI : llammaInvariant x 0 (virtualF A p_o p_up y₀) (virtualG A p_o p_up y₀)
      = p_o * A ^ 2 * y₀ ^ 2) :
    internalPrice (0 + virtualG A p_o p_up y₀) (x + virtualF A p_o p_up y₀)
      = currentUpPrice p_o p_down := by
  have hA0 : A ≠ 0 := by linarith
  have hA1 : A - 1 ≠ 0 := by linarith
  have hg : 0 + virtualG A p_o p_up y₀ ≠ 0 := by
    rw [zero_add, virtualG]
    positivity
  have hx : x + virtualF A p_o p_up y₀
      = p_o * A ^ 2 * y₀ ^ 2 / (0 + virtualG A p_o p_up y₀) := by
    rw [eq_div_iff hg]
    exact hI
  rw [div_eq_iff hp_up] at hratio
  rw [internalPrice, hx, zero_add, virtualG, currentUpPrice, hratio]
  field_simp

/-- **The band invariant is the squared two-token constant-mean invariant at the
shifted reserves**: with the virtual balances `f`, `g` fixed (the oracle price fixed),
`(x + f) · (y + g)` is `constantMeanInvariant ![x + f, y + g] ![1/2, 1/2]` squared.
This is the per-band reduction: a band is the equal-weight two-token constant-mean
pool of `ConstantProductAMM.lean`, i.e. the tagged two-token specialisation
`constantMeanInvariant_two_sq_eq` applied at the shifted reserves — the affine shift
by `(f, g)` is the whole difference. -/
theorem bandInvariantSq_eq (x y f g : ℝ) (hx : 0 < x + f) (hy : 0 < y + g) :
    (constantMeanInvariant (![x + f, y + g] : Fin 2 → ℝ) ![1 / 2, 1 / 2]) ^ 2
      = llammaInvariant x y f g :=
  constantMeanInvariant_two_sq_eq (x + f) (y + g) hx hy

/-- **A band swap is the constant-product swap at the shifted reserves**: depositing
`Δ` of stablecoin returns exactly `swapOutput (x + f) (y + g) Δ` of collateral, the
out-amount the tagged two-token specialisation `swapOut_two_eq_swapOutput` gives the
equal-weight constant-mean pool at reserves `(x + f, y + g)`. Meaningful where
`0 < x + f + Δ`, the positivity the out-amount formula trades under. -/
theorem bandSwapOut_eq (x y f g Δ : ℝ) (h : 0 < x + f + Δ) :
    swapOut (![x + f, y + g] : Fin 2 → ℝ) ![1 / 2, 1 / 2] 0 1 Δ
      = swapOutput (x + f) (y + g) Δ :=
  swapOut_two_eq_swapOutput (x + f) (y + g) Δ h

/-- **Trading inside a band preserves the amplified invariant**: the shift `(f, g)`
fixed, a swap that moves `Δ` stablecoin in and `swapOutput (x + f) (y + g) Δ`
collateral out keeps `(x + f) · (y + g)` constant. This is the library's
`swap_preserves_invariant` applied at the shifted reserves — the band is the
constant-product pool, with eq. (1) as its invariant. -/
theorem bandSwap_preserves_invariant (x y f g Δ : ℝ) (hx : 0 < x + f) (hΔ : 0 < Δ) :
    llammaInvariant (x + Δ) (y - swapOutput (x + f) (y + g) Δ) f g
      = llammaInvariant x y f g := by
  have e1 : x + Δ + f = x + f + Δ := by ring
  have e2 : y - swapOutput (x + f) (y + g) Δ + g
      = y + g - swapOutput (x + f) (y + g) Δ := by ring
  unfold llammaInvariant
  rw [e1, e2]
  exact swap_preserves_invariant (x + f) (y + g) Δ hx hΔ

/-- **The band's price is the pool's internal price at the shifted reserves**: the
equal-weight two-token constant-mean spot price `spotPrice ![x + f, y + g] ![1/2, 1/2]
0 1` is the constant-product internal price `(y + g)/(x + f)` — the tagged
specialisation `spotPrice_two_eq_internalPrice` at the shifted reserves. This is the
collateral-out per stablecoin-in direction; the whitepaper's eq. (5) prints the band's
price as `p = (f + x)/(g + y)`, the same ratio reciprocated (stablecoin-out per
collateral-in). The price reading is for positive reserves `(x + f, y + g)`; on a zero
shifted stablecoin reserve the internal price is junk. -/
theorem bandSpotPrice_eq (x y f g : ℝ) :
    spotPrice (![x + f, y + g] : Fin 2 → ℝ) ![1 / 2, 1 / 2] 0 1
      = internalPrice (x + f) (y + g) :=
  spotPrice_two_eq_internalPrice (x + f) (y + g)

end DeFi

end MathFinLib
