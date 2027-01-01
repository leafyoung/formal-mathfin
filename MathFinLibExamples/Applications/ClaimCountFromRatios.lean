/-
Copyright (c) 2026 Amadeo Rodríguez Ribas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Amadeo Rodríguez Ribas
-/
module

public import MathFinLib

/-!
# A claim count from two ratios

An insurer models the number of claims of a policy with a law in the `(a, b, 0)` class. One claim is
half as likely as none, and two claims are `3/8` as likely as one. What is the law of the number of
claims, and how likely is a total loss of at most `2`, if a claim costs `1` or `2` with equal
probability?

The two ratios are `a + b` and `a + b / 2`, so `a = b = 1/4`. The Sundt–Jewell theorem leaves one
law, the negative binomial law of shape `2`: `P(N = n) = (9/16) (n + 1) / 4ⁿ` (`claimCount_eq`). A
Poisson count with the same probability ratio of one claim to none would have the second ratio
`1/4`. Panjer's recursion then gives the total loss: it is `0`, `1`, `2` with the probabilities
`9/16`, `9/64`, `171/1024` (`loss_zero`, `loss_one`, `loss_two`), so it is at most `2` with
probability `891/1024`, about `87%` (`loss_le_two`).
At argument `1/2` the count has probability generating function `36/49`, which is also
the iterated Poisson–Gamma integral at shape `2` and scale `1/3` (`countPgf_half`).

## Scope

The ratios are illustrative and taken as exact. That the count is in the `(a, b, 0)` class is an
assumption, not a conclusion from two ratios. The total loss is given by its mass function
`compoundMass`, which is the law of the sum of the claims when they are independent of each other
and of their number (`MathFinLib.measureReal_compoundSum_eq`).

## What the library supplies

* `MathFinLib.isAB0_iff`: the laws in the `(a, b, 0)` class.
* `MathFinLib.tsum_negBinomialMass_mul_pow_eq_mixture`: the Poisson–Gamma PGF bridge.
* `MathFinLib.compoundMass_panjer`, `MathFinLib.compoundMass_zero`: Panjer's recursion.

## References

* [B. Sundt and W. S. Jewell, *Further results on recursive evaluation of compound
  distributions*][SundtJewell1981], Theorem 1
* [Klugman, Panjer and Willmot, *Loss Models*][KlugmanPanjerWillmot], §6.5

## Tags

claim count, (a, b, 0) class, negative binomial distribution, Panjer recursion, aggregate loss,
MSC 91G05, MSC 60E05, JEL G22
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory MathFinLib

namespace MathFinLib.Examples.ClaimCountFromRatios

/-- The claim count: a probability mass function in the `(a, b, 0)` class for which one claim is
half as likely as none, and two claims are `3/8` as likely as one. -/
structure IsClaimCount (a b : ℝ) (p : ℕ → ℝ) : Prop where
  nonneg : ∀ n, 0 ≤ p n
  hasSum : HasSum p 1
  isAB0 : IsAB0 a b p
  one : p 1 = 1 / 2 * p 0
  two : p 2 = 3 / 8 * p 1

/-- The size of a claim: `1` or `2` with equal probability. -/
noncomputable def claimSize (j : ℕ) : ℝ := if j = 1 ∨ j = 2 then 1 / 2 else 0

variable {a b : ℝ} {p : ℕ → ℝ}

/-- The two ratios determine the parameters. -/
theorem parameters (h : IsClaimCount a b p) : a = 1 / 4 ∧ b = 1 / 4 := by
  have h0 := h.isAB0.zero_pos h.nonneg h.hasSum
  have h1 := h.isAB0 0
  have h2 := h.isAB0 1
  norm_num [h.two, h.one, h0.ne'] at h1 h2
  constructor <;> linarith

/-- The ratios select the shape-two negative binomial branch of Sundt–Jewell. -/
theorem claimCount_negBinomialMass (h : IsClaimCount a b p) :
    p = negBinomialMass 2 (1 / 4) := by
  obtain ⟨rfl, rfl⟩ := parameters h
  obtain h' | h' | h' | h' := (isAB0_iff h.nonneg h.hasSum).1 h.isAB0
  · norm_num at h'
  · norm_num at h'
  · have hr : ((1 / 4 + 1 / 4) / (1 / 4) : ℝ) = 2 := by norm_num
    simpa only [hr] using h'.2.2.2
  · norm_num at h'

/-- **The law of the claim count** is negative binomial of shape `2`:
`P(N = n) = (9/16) (n + 1) / 4ⁿ`. -/
theorem claimCount_eq (h : IsClaimCount a b p) (n : ℕ) :
    p n = 9 / 16 * ((n : ℝ) + 1) * (1 / 4) ^ n := by
  rw [claimCount_negBinomialMass h, negBinomialMass]
  have hfac : (ascPochhammer ℝ n).eval 2 = ((n + 1).factorial : ℝ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ (n + 1)]
      push_cast
      ring
  rw [hfac, Nat.factorial_succ, Real.rpow_ofNat]
  push_cast
  field_simp
  norm_num

/-- The count's PGF at `1/2` is the shape-two, scale-`1/3` mixture integral and equals `36/49`. -/
theorem countPgf_half (h : IsClaimCount a b p) :
    (∑' n, p n * (1 / 2 : ℝ) ^ n) =
        (∫ lam, (∫ n, (1 / 2 : ℝ) ^ n ∂poissonMeasure lam.toNNReal) ∂gammaMeasure 2 3) ∧
      (∑' n, p n * (1 / 2 : ℝ) ^ n) = 36 / 49 := by
  have hparam : ((1 / 3) / (1 + 1 / 3) : ℝ) = 1 / 4 := by norm_num
  have hrate : (1 / (1 / 3) : ℝ) = 3 := by norm_num
  have hpgf := tsum_negBinomialMass_mul_pow_eq_mixture (r := 2) (β := 1 / 3) (z := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  rw [hparam, hrate] at hpgf
  have hval : (∫ lam, (∫ n, (1 / 2 : ℝ) ^ n ∂poissonMeasure lam.toNNReal)
      ∂gammaMeasure 2 3) = 36 / 49 := by
    rw [GammaPoissonMixturePgf.integral_integral_pow_poissonMeasure_gammaMeasure
      (by norm_num) (by norm_num) (by norm_num), Real.rpow_ofNat]
    norm_num
  rw [claimCount_negBinomialMass h]
  exact ⟨hpgf, hpgf.trans hval⟩

/-- No loss has probability `9/16`. -/
theorem loss_zero (h : IsClaimCount a b p) : compoundMass p claimSize 0 = 9 / 16 := by
  rw [compoundMass_zero (by simp [claimSize]), claimCount_eq h]
  norm_num

/-- A total loss of `1` has probability `9/64`. -/
theorem loss_one (h : IsClaimCount a b p) : compoundMass p claimSize 1 = 9 / 64 := by
  rw [compoundMass_panjer h.isAB0 (by simp [claimSize]) one_pos, Icc_self, sum_singleton,
    Nat.sub_self, loss_zero h, (parameters h).1, (parameters h).2]
  norm_num [claimSize]

/-- A total loss of `2` has probability `171/1024`. -/
theorem loss_two (h : IsClaimCount a b p) : compoundMass p claimSize 2 = 171 / 1024 := by
  rw [compoundMass_panjer h.isAB0 (by simp [claimSize]) two_pos,
    show Icc 1 2 = {1, 2} from rfl, sum_pair (by norm_num), Nat.sub_self, loss_zero h,
    show 2 - 1 = 1 from rfl, loss_one h, (parameters h).1, (parameters h).2]
  norm_num [claimSize]

/-- **The total loss is at most `2` with probability `891/1024`.** -/
theorem loss_le_two (h : IsClaimCount a b p) :
    ∑ s ∈ range 3, compoundMass p claimSize s = 891 / 1024 := by
  rw [sum_range_succ, sum_range_succ, sum_range_one, loss_zero h, loss_one h, loss_two h]
  norm_num

/-- **Such a claim count exists.** -/
theorem exists_isClaimCount : ∃ p, IsClaimCount (1 / 4) (1 / 4) p := by
  have hp : IsAB0 (1 / 4) (1 / 4) (negBinomialMass 2 (1 / 4)) := by
    convert isAB0_negBinomialMass 2 (1 / 4) using 1
    norm_num
  refine ⟨_, negBinomialMass_nonneg (by norm_num) (by norm_num) (by norm_num),
    hasSum_negBinomialMass 2 (by norm_num) (by norm_num), hp, ?_, ?_⟩
  · have := hp 0
    norm_num at this ⊢
    exact this
  · have := hp 1
    norm_num at this ⊢
    exact this

end MathFinLib.Examples.ClaimCountFromRatios
