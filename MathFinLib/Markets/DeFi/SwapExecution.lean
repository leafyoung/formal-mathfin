/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Markets.DeFi.UniswapMechanics

/-!
# Exact-output orders and execution through two pools

A trader pays the full input. Each constant-product pool credits a positive fraction of it
towards the output. Two distinct pools exchange A for B and B for C, with no intermediate
inventory left over. Reserves and token quantities are real numbers.

## Main definitions

* `swapInputForOutput`: input needed to receive a specified amount of the output reserve.

## Main results

* `target_le_swapOutputWithFee_iff`: a limit order fills precisely above its input threshold.
* `twoPool_output`: the composite execution curve including both fees.
* `twoPool_target_iff`: working backwards through two pools gives the input threshold.
* `parallelPools_best_split`: at equal initial prices and fees, splitting in proportion to input
  reserves attains the pooled quote. Every other split is strictly worse.

## References

* [Adams, Zinsmeister and Robinson, *Uniswap v2 Core*][AdamsZinsmeisterRobinson2020], §3

## Tags

constant product, liquidity pool, exact output, exchange rate, MSC 91G80, JEL G12
-/

@[expose] public section

namespace MathFinLib.DeFi

/-- Required gross input for a positive retained fraction and a target below the output reserve. -/
noncomputable def swapInputForOutput (x y target γ : ℝ) : ℝ :=
  x * target / (γ * (y - target))

/-- The output meets the target exactly on the upper interval of gross inputs starting at the
inverse quote. The target may be zero. -/
theorem target_le_swapOutputWithFee_iff {x y amount target γ : ℝ} (hx : 0 < x)
    (ha : 0 ≤ amount) (ht : target < y) (hγ : 0 < γ) :
    target ≤ swapOutputWithFee x y amount γ ↔ swapInputForOutput x y target γ ≤ amount := by
  have hd : 0 < x + γ * amount := by positivity
  have he := mul_pos hγ (sub_pos.mpr ht)
  simp only [swapOutputWithFee, swapOutput, swapInputForOutput, le_div_iff₀ hd, div_le_iff₀ he]
  constructor <;> intro h <;> linarith only [h]

/-- The inverse quote buys exactly the target at constant reserves. -/
theorem swapOutputWithFee_inverse {x y target γ : ℝ} (hx : 0 < x) (ht : 0 ≤ target)
    (hy : target < y) (hγ : 0 < γ) :
    swapOutputWithFee x y (swapInputForOutput x y target γ) γ = target := by
  have he := mul_pos hγ (sub_pos.mpr hy)
  have ha : 0 ≤ swapInputForOutput x y target γ := div_nonneg (mul_nonneg hx.le ht) he.le
  have hd := add_pos_of_pos_of_nonneg hx (mul_nonneg hγ.le ha)
  rw [swapOutputWithFee, swapOutput, div_eq_iff hd.ne']
  dsimp [swapInputForOutput]
  field_simp [hγ.ne', (sub_pos.mpr hy).ne']
  ring

/-- Two pools with reserves `(x,y)`, `(u,v)` and retained input fractions `γ,η` execute
against a single rational curve. The pools have distinct reserves. -/
theorem twoPool_output {x y u v amount γ η : ℝ} (hx : 0 < x) (hy : 0 ≤ y)
    (hu : 0 < u) (ha : 0 ≤ amount) (hγ : 0 < γ) (hη : 0 < η) :
    swapOutputWithFee u v (swapOutputWithFee x y amount γ) η =
      v * η * γ * y * amount / (u * x + γ * (u + η * y) * amount) := by
  have hd : 0 < x + γ * amount := by positivity
  have hm : 0 ≤ y * (γ * amount) / (x + γ * amount) := by positivity
  have he := add_pos_of_pos_of_nonneg hu (mul_nonneg hη.le hm)
  have hf : 0 < u * x + γ * (u + η * y) * amount := by positivity
  simp only [swapOutputWithFee, swapOutput]
  field_simp [hd.ne', he.ne', hf.ne']
  ring

/-- A route meets a final target precisely when the trader can fund the two successive inverse
quotes. Feasibility requires enough intermediate inventory in the first pool. -/
theorem twoPool_target_iff {x y u v amount target γ η : ℝ}
    (hx : 0 < x) (hy : 0 ≤ y) (hu : 0 < u) (ha : 0 ≤ amount)
    (ht : target < v) (hγ : 0 < γ) (hη : 0 < η) (hmid : swapInputForOutput u v target η < y) :
    target ≤ swapOutputWithFee u v (swapOutputWithFee x y amount γ) η ↔
      swapInputForOutput x y (swapInputForOutput u v target η) γ ≤ amount := by
  have hm : 0 ≤ swapOutputWithFee x y amount γ := by
    unfold swapOutputWithFee swapOutput
    positivity
  rw [target_le_swapOutputWithFee_iff hu hm ht hη, target_le_swapOutputWithFee_iff hx ha hmid hγ]

/-- Executing inverse quotes backwards leaves exactly the specified final output. -/
theorem twoPool_exact_output {x y u v t γ η : ℝ} (hx : 0 < x) (hu : 0 < u) (ht : 0 ≤ t)
    (hv : t < v) (hγ : 0 < γ) (hη : 0 < η) (hm : swapInputForOutput u v t η < y) :
    swapOutputWithFee u v
      (swapOutputWithFee x y (swapInputForOutput x y (swapInputForOutput u v t η) γ) γ) η = t := by
  have hm₀ : 0 ≤ swapInputForOutput u v t η :=
    div_nonneg (mul_nonneg hu.le ht) (mul_nonneg hη.le (sub_nonneg.mpr hv.le))
  rw [swapOutputWithFee_inverse hx hm₀ hm hγ, swapOutputWithFee_inverse hu ht hv hη]

/-- For parallel pools with the same spot reserve ratio and fee, the difference between the
pooled quote and a split order is a square. The bound is attained precisely by allocating
input in proportion to the two input reserves. -/
theorem parallelPools_best_split {x u q γ a b : ℝ} (hx : 0 < x) (hu : 0 < u)
    (hq : 0 < q) (hγ : 0 < γ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    let split := swapOutputWithFee x (q*x) a γ + swapOutputWithFee u (q*u) b γ
    let pooled := swapOutputWithFee (x+u) (q*(x+u)) (a+b) γ
    split ≤ pooled ∧ (split = pooled ↔ u*a = x*b) := by
  let d := (x+γ*a) * (u+γ*b) * (x+u+γ*(a+b))
  have hd₁ : 0 < x+γ*a := by positivity
  have hd₂ : 0 < u+γ*b := by positivity
  have hd₃ : 0 < x+u+γ*(a+b) := by positivity
  have hd : 0 < d := mul_pos (mul_pos hd₁ hd₂) hd₃
  dsimp only
  have e : swapOutputWithFee (x+u) (q*(x+u)) (a+b) γ -
      (swapOutputWithFee x (q*x) a γ + swapOutputWithFee u (q*u) b γ) =
      q * γ^2 * (u*a-x*b)^2 / d := by
    unfold swapOutputWithFee swapOutput d
    field_simp [hd₁.ne', hd₂.ne', hd₃.ne']
    ring
  have hp : 0 < q * γ^2 := by positivity
  constructor
  · apply sub_nonneg.mp
    rw [e]
    positivity
  · rw [← sub_eq_zero, ← neg_sub, neg_eq_zero, e, div_eq_zero_iff]
    simp [hd.ne', hp.ne', sub_eq_zero]

end MathFinLib.DeFi
