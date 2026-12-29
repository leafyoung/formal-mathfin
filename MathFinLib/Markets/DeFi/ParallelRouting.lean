/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Markets.DeFi.ExecutionContracts

/-!
# Optimal routing across parallel constant-product pools

Each pool exchanges the same pair of tokens at its own positive reserves and fee retention.
At the unique optimal split of a positive order, every used pool has the same marginal output.
An unused pool has initial marginal output at most this common level. The rule also maximizes
the discounted value of the delivered tokens at a positive common mark.

## Main definitions

* `swapMarginal`: marginal output per gross input unit, including the retained input fraction.
* `parallelAllocation`: the inverse marginal allocation at a common positive parameter.

## Main results

* `hasDerivAt_swapOutputWithFee`: the pool's output derivative.
* `parallel_output_optimal_of_marginal`: a marginal-rate certificate of the unique optimum.
* `existsUnique_optimal_parallelRoute`: a nonnegative order has a unique optimal allocation.
* `parallel_delivery_optimal_of_marginal`: the certificate also applies to marked deliveries.
* `existsUnique_optimal_parallelDelivery`: the marked optimum exists and is unique.

## References

* [Adams, Zinsmeister and Robinson, *Uniswap v2 Core*][AdamsZinsmeisterRobinson2020], §3

## Tags

constant product, marginal execution price, optimal order routing, MSC 91G80, JEL G12
-/

@[expose] public section

namespace MathFinLib.DeFi

open Contracts Finset Set
open scoped NNReal

/-- Output derivative with respect to gross input. -/
noncomputable def swapMarginal (x y a γ : ℝ) : ℝ := x * y * γ / (x + γ * a) ^ 2

theorem hasDerivAt_swapOutputWithFee {x y a γ : ℝ} (h : x + γ * a ≠ 0) :
    HasDerivAt (fun b ↦ swapOutputWithFee x y b γ) (swapMarginal x y a γ) a := by
  simpa [swapOutputWithFee, Function.comp_def, swapMarginal, div_mul_eq_mul_div] using
    (hasDerivAt_swapOutput y h).comp a ((hasDerivAt_id a).const_mul γ)

/-- Subtracting the tangent leaves a negative multiple of the squared change in trade size. -/
theorem swapOutputWithFee_tangent {x y a b γ : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hγ : 0 < γ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    swapOutputWithFee x y b γ ≤ swapOutputWithFee x y a γ + swapMarginal x y a γ * (b-a) ∧
      (b ≠ a → swapOutputWithFee x y b γ <
        swapOutputWithFee x y a γ + swapMarginal x y a γ * (b-a)) := by
  have hd : 0 < x + γ*a := by positivity
  have he : 0 < x + γ*b := by positivity
  have hgap : swapOutputWithFee x y a γ + swapMarginal x y a γ * (b-a) -
      swapOutputWithFee x y b γ = x*y*γ^2*(b-a)^2 / ((x+γ*a)^2*(x+γ*b)) := by
    unfold swapOutputWithFee swapOutput swapMarginal
    field_simp [hd.ne', he.ne']
    ring
  refine ⟨sub_nonneg.mp ?_, fun h ↦ sub_pos.mp ?_⟩
  · rw [hgap]
    positivity
  · rw [hgap]
    exact div_pos (mul_pos (by positivity) (sq_pos_of_ne_zero (sub_ne_zero.mpr h)))
      (by positivity)

variable {κ : Type*} [Fintype κ] {x y γ a b : κ → ℝ}

/-- Equal marginal output on active pools and the idle-pool bound certify optimality and
uniqueness among nonnegative allocations of the same total order. -/
theorem parallel_output_optimal_of_marginal (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hγ : ∀ i, 0 < γ i) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hbudget : ∑ i, b i = ∑ i, a i) {rate : ℝ}
    (hrate : ∀ i, swapMarginal (x i) (y i) (a i) (γ i) ≤ rate ∧
      (0 < a i → swapMarginal (x i) (y i) (a i) (γ i) = rate)) :
    let value := fun c : κ → ℝ ↦ ∑ i, swapOutputWithFee (x i) (y i) (c i) (γ i)
    value b ≤ value a ∧ (value b = value a ↔ b = a) := by
  classical
  let f := fun i t ↦ swapOutputWithFee (x i) (y i) t (γ i)
  let g := fun i ↦ f i (a i) + rate * (b i - a i)
  have hmargin (i : κ) :
      swapMarginal (x i) (y i) (a i) (γ i) * (b i - a i) ≤ rate * (b i - a i) := by
    rcases (ha i).eq_or_lt with h | h
    · have hm := (hrate i).1
      rw [← h, sub_zero]
      exact mul_le_mul_of_nonneg_right (by simpa only [← h] using hm) (hb i)
    · rw [(hrate i).2 h]
  have hle (i : κ) : f i (b i) ≤ g i :=
    ((swapOutputWithFee_tangent (hx i) (hy i) (hγ i) (ha i) (hb i)).1).trans
      (add_le_add_right (hmargin i) _)
  have hsum : ∑ i, g i = ∑ i, f i (a i) := by
    simp [g, sum_add_distrib, ← mul_sum, sum_sub_distrib, hbudget]
  change (∑ i, f i (b i)) ≤ (∑ i, f i (a i)) ∧
    ((∑ i, f i (b i)) = (∑ i, f i (a i)) ↔ b = a)
  refine ⟨(sum_le_sum fun i _ ↦ hle i).trans_eq hsum, ?_⟩
  refine ⟨fun he ↦ funext fun i ↦ ?_, fun h ↦ by rw [h]⟩
  by_contra hn
  have hlt : f i (b i) < g i :=
    ((swapOutputWithFee_tangent (hx i) (hy i) (hγ i) (ha i) (hb i)).2 hn).trans_le
      (add_le_add_right (hmargin i) _)
  exact ((sum_lt_sum (fun j _ ↦ hle j) ⟨i, mem_univ i, hlt⟩).trans_eq hsum).ne he

/-- Invert each active pool's marginal rate at `w⁻²` and truncate negative input to zero. -/
noncomputable def parallelAllocation (x y γ : κ → ℝ) (w : ℝ) (i : κ) : ℝ :=
  max 0 ((w * Real.sqrt (x i * y i * γ i) - x i) / γ i)

omit [Fintype κ] in
theorem parallelAllocation_marginal (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hγ : ∀ i, 0 < γ i) {w : ℝ} (hw : 0 < w) (i : κ) :
    let a := parallelAllocation x y γ w i
    swapMarginal (x i) (y i) a (γ i) ≤ w⁻¹ ^ 2 ∧
      (0 < a → swapMarginal (x i) (y i) a (γ i) = w⁻¹ ^ 2) := by
  let c := w * Real.sqrt (x i * y i * γ i)
  let a := parallelAllocation x y γ w i
  have hp := mul_pos (mul_pos (hx i) (hy i)) (hγ i)
  have hc : 0 < c := mul_pos hw (Real.sqrt_pos.2 hp)
  have hsq : c ^ 2 = w ^ 2 * (x i * y i * γ i) := by
    dsimp [c]
    rw [mul_pow, Real.sq_sqrt hp.le]
  have hmax : x i + γ i * a = max (x i) c := by
    dsimp [a, parallelAllocation, c]
    rw [mul_max_of_nonneg _ _ (hγ i).le, mul_zero, ← mul_div_assoc,
      mul_div_cancel_left₀ _ (hγ i).ne', add_max, add_zero, add_sub_cancel]
  have eqM : x i * y i * γ i / c^2 = w⁻¹ ^ 2 := by
    rw [hsq, inv_pow]
    field_simp [(hx i).ne', (hy i).ne', (hγ i).ne', hw.ne']
  change swapMarginal (x i) (y i) a (γ i) ≤ w⁻¹ ^ 2 ∧
    (0 < a → swapMarginal (x i) (y i) a (γ i) = w⁻¹ ^ 2)
  rw [swapMarginal, hmax, ← eqM]
  refine ⟨div_le_div_of_nonneg_left hp.le (sq_pos_of_ne_zero hc.ne') ?_, ?_⟩
  · exact pow_le_pow_left₀ hc.le (le_max_right _ _) _
  · intro ha
    have ht : x i < c := by
      simpa [a, parallelAllocation, c, lt_max_iff, div_pos_iff_of_pos_right (hγ i), sub_pos]
        using ha
    rw [max_eq_right ht.le]

/-- A finite nonempty collection can execute any positive gross input. The resulting common
marginal parameter yields an allocation that sums to the budget. -/
theorem exists_parallelAllocation [Nonempty κ] (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hγ : ∀ i, 0 < γ i) {total : ℝ} (ht : 0 < total) :
    ∃ w : ℝ, 0 < w ∧ ∑ i, parallelAllocation x y γ w i = total := by
  classical
  let i : κ := Classical.choice inferInstance
  let gain := fun i ↦ Real.sqrt (x i * y i * γ i)
  let bound := (x i + γ i * total) / gain i
  let f := fun w ↦ ∑ i, parallelAllocation x y γ w i
  have hg : 0 < gain i := Real.sqrt_pos.2 (mul_pos (mul_pos (hx i) (hy i)) (hγ i))
  have hbound : 0 < bound := div_pos (add_pos (hx i) (mul_pos (hγ i) ht)) hg
  have hcont : Continuous f := by
    apply continuous_finsetSum
    intro j _
    exact continuous_const.max
      (((continuous_id.mul continuous_const).sub continuous_const).div_const _)
  have hzero : f 0 = 0 := by
    apply sum_eq_zero
    intro j _
    simp [parallelAllocation, max_eq_left (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hx j).le)
      (hγ j).le)]
  have hlast : total ≤ f bound := by
    have he : parallelAllocation x y γ bound i = total := by
      unfold parallelAllocation
      change max 0 ((bound * gain i - x i) / γ i) = total
      rw [show bound * gain i = x i + γ i * total from div_mul_cancel₀ _ hg.ne']
      rw [add_sub_cancel_left, mul_div_cancel_left₀ _ (hγ i).ne', max_eq_right ht.le]
    rw [← he]
    change parallelAllocation x y γ bound i ≤ ∑ j, parallelAllocation x y γ bound j
    exact single_le_sum (f := fun j ↦ parallelAllocation x y γ bound j)
      (fun j _ ↦ le_max_left _ _) (mem_univ i)
  obtain ⟨w, hw, hv⟩ := intermediate_value_Icc hbound.le hcont.continuousOn
    (show total ∈ Icc (f 0) (f bound) from ⟨by rw [hzero]; exact ht.le, hlast⟩)
  refine ⟨w, hw.1.lt_of_ne' ?_, hv⟩
  intro e
  rw [e, hzero] at hv
  exact ht.ne' hv.symm

/-- The optimal feasible split of a nonnegative order exists and is unique. -/
theorem existsUnique_optimal_parallelRoute [Nonempty κ] (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hγ : ∀ i, 0 < γ i) {total : ℝ} (ht : 0 ≤ total) :
    ∃! a : κ → ℝ, (∀ i, 0 ≤ a i) ∧ (∑ i, a i) = total ∧
      ∀ b : κ → ℝ, (∀ i, 0 ≤ b i) → (∑ i, b i) = total →
        (∑ i, swapOutputWithFee (x i) (y i) (b i) (γ i)) ≤
          ∑ i, swapOutputWithFee (x i) (y i) (a i) (γ i) := by
  rcases ht.eq_or_lt with hz | ht
  · subst total
    have hzero (b : κ → ℝ) (hb : ∀ i, 0 ≤ b i) (hs : ∑ i, b i = 0) : b = 0 :=
      funext fun i ↦ (sum_eq_zero_iff_of_nonneg (fun j _ ↦ hb j)).mp hs i (mem_univ i)
    refine ⟨0, ⟨fun _ ↦ le_rfl, by simp, fun b hb hs ↦ ?_⟩, fun b h ↦ hzero b h.1 h.2.1⟩
    rw [hzero b hb hs]
  obtain ⟨w, hw, hsum⟩ := exists_parallelAllocation hx hy hγ ht
  let a := parallelAllocation x y γ w
  have ha (i : κ) : 0 ≤ a i := le_max_left _ _
  have hrate (i : κ) := parallelAllocation_marginal hx hy hγ hw i
  refine ⟨a, ⟨ha, hsum, fun b hb h ↦ ?_⟩, ?_⟩
  · exact (parallel_output_optimal_of_marginal hx hy hγ ha hb (h.trans hsum.symm) hrate).1
  · intro b ⟨hb, h, hopt⟩
    obtain ⟨hle, heq⟩ := parallel_output_optimal_of_marginal
      hx hy hγ ha hb (h.trans hsum.symm) hrate
    exact heq.mp (le_antisymm hle (hopt a ha hsum))

/-- Marking every delivery with the same positive token price and discount preserves the
optimal allocation and its uniqueness. -/
theorem parallel_delivery_optimal_of_marginal {ι : Type*} (i : ι) (T : ℝ≥0) (D : ℝ≥0 → ℝ)
    (s : Scenario ι) (hD : 0 < D T) (hS : 0 < s i T)
    (hx : ∀ j, 0 < x j) (hy : ∀ j, 0 < y j) (hγ : ∀ j, 0 < γ j)
    (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j) (hbudget : ∑ j, b j = ∑ j, a j)
    {rate : ℝ} (hrate : ∀ j, swapMarginal (x j) (y j) (a j) (γ j) ≤ rate ∧
      (0 < a j → swapMarginal (x j) (y j) (a j) (γ j) = rate)) :
    let pv := fun c : κ → ℝ ↦ ∑ j,
      (swapDelivery i T (x j) (y j) (c j) (γ j)).pathPV D s
    pv b ≤ pv a ∧ (pv b = pv a ↔ b = a) := by
  obtain ⟨h, he⟩ := parallel_output_optimal_of_marginal hx hy hγ ha hb hbudget hrate
  simp only [swapDelivery, Contract.pathPV_scale, Contract.pathPV_pay, Payoff.eval, ← sum_mul]
  exact ⟨mul_le_mul_of_nonneg_right h (mul_pos hD hS).le,
    (mul_left_inj' (mul_pos hD hS).ne').trans he⟩

/-- A common positive mark and discount produce a unique optimal marked split of every
nonnegative order across nonempty parallel pools. -/
theorem existsUnique_optimal_parallelDelivery [Nonempty κ] {ι : Type*}
    (i : ι) (T : ℝ≥0) (D : ℝ≥0 → ℝ) (s : Scenario ι) (hD : 0 < D T) (hS : 0 < s i T)
    (hx : ∀ j, 0 < x j) (hy : ∀ j, 0 < y j) (hγ : ∀ j, 0 < γ j)
    {total : ℝ} (ht : 0 ≤ total) :
    let pv := fun c : κ → ℝ ↦ ∑ j,
      (swapDelivery i T (x j) (y j) (c j) (γ j)).pathPV D s
    ∃! a : κ → ℝ, (∀ j, 0 ≤ a j) ∧ (∑ j, a j) = total ∧
      ∀ b : κ → ℝ, (∀ j, 0 ≤ b j) → (∑ j, b j) = total → pv b ≤ pv a := by
  simpa only [swapDelivery, Contract.pathPV_scale, Contract.pathPV_pay, Payoff.eval, ← sum_mul,
    mul_le_mul_iff_of_pos_right (mul_pos hD hS)] using
    existsUnique_optimal_parallelRoute hx hy hγ ht

end MathFinLib.DeFi
