/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.ModelFree.SingleMaturityCalibration

/-!
# Finite bid–ask calibration at two maturities

With unit discount factors, a shadow stock has to be a martingale between the two dates.
Each terminal cell keeps the exercise patterns at both dates. Its parent keeps the aggregate
mass and the shadow moment of its children. The certificate is linear for a fixed occupied
support, with strict positivity of shadow moments on that support.

## Main definitions

* `FitsTwoDates`: two finite sheets coupled by conservation at each parent node.
* `TwoDateCertificate`: mass and fixing moments indexed by pairs of exercise patterns.

## Main results

* `finite_two_maturity_calibration_iff` characterizes feasible finite trees by their cell moments.
* `lee_no_two_date_certificate` rejects Lee's two-date sheet.

## References

* [Gerhold and Gülüm, *Consistency of option prices under bid–ask spreads*][GerholdGulum2020],
  Definition 2.4
* [M. Lee, *Multi-maturity consistency of option prices*][LeeBidAsk2026], Theorem 3.2

## Tags

option calibration, exercise history, bid–ask spread, martingale transport, MSC 91G20
-/

@[expose] public section

namespace MathFinLib.BidAskCalls

open Finset Set MathFinLib

variable {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
  {K₁ bid₁ ask₁ : ι₁ → ℝ} {K₂ bid₂ ask₂ : ι₂ → ℝ} {ε sb sa : ℝ}
  {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]

/-- Finite two-date model with one initial shadow price in the stock quote. The terminal
law induces the masses at the first date. Shadow stock value is conserved at each parent. -/
structure FitsTwoDates (K₁ bid₁ ask₁ : ι₁ → ℝ) (K₂ bid₂ ask₂ : ι₂ → ℝ) (ε sb sa : ℝ)
    (parent : α → β) (p x₂ y₂ : α → ℝ) (x₁ y₁ : β → ℝ) : Prop where
  first : FitsSheet K₁ bid₁ ask₁ ε sb sa (cellSum parent p) x₁ y₁
  second : FitsSheet K₂ bid₂ ask₂ ε sb sa p x₂ y₂
  martingale : ∀ b, cellSum parent (fun a ↦ p a * y₂ a) b = cellSum parent p b * y₁ b

/-- A terminal cell records both exercise patterns. At the first date its row's shadow moment
equals the initial shadow moment of that row. Empty cells have zero mass and moments. -/
structure TwoDateCertificate (K₁ bid₁ ask₁ : ι₁ → ℝ) (K₂ bid₂ ask₂ : ι₂ → ℝ) (ε sb sa : ℝ)
    (p u₂ v₂ : Finset ι₁ × Finset ι₂ → ℝ) (u₁ v₁ : Finset ι₁ → ℝ) : Prop where
  first : ExerciseCertificate id K₁ bid₁ ask₁ ε sb sa (fun c ↦ ∑ d, p (c, d)) u₁ v₁
  second : ExerciseCertificate Prod.snd K₂ bid₂ ask₂ ε sb sa p u₂ v₂
  martingale : ∀ c, ∑ d, v₂ (c, d) = v₁ c

private theorem cellSum_comp {γ : Type} [DecidableEq γ] (key : α → β) (label : β → γ)
    (f : α → ℝ) (c : γ) :
    cellSum label (cellSum key f) c = cellSum (label ∘ key) f c := by
  unfold cellSum
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_def] using
    (sum_fiberwise_eq_sum_filter (univ : Finset α) (univ.filter fun b ↦ label b = c) key f)

omit [Fintype β] in
private theorem cellSum_fst {γ : Type} [Fintype γ] [DecidableEq γ] (key : α → β × γ)
    (f : α → ℝ) (c : β) :
    ∑ d, cellSum key f (c,d) = cellSum (fun a ↦ (key a).1) f c := by
  unfold cellSum
  simpa only [sum_product, sum_singleton, mem_product, Finset.mem_singleton, Finset.mem_univ,
    and_true] using
    (sum_fiberwise_eq_sum_filter (univ : Finset α) ({c} ×ˢ (univ : Finset γ)) key f)

/-- Collapse each date by exercise history, preserving the parent's shadow moment. -/
theorem FitsTwoDates.certificate {parent : α → β} {p x₂ y₂ : α → ℝ} {x₁ y₁ : β → ℝ}
    (h : FitsTwoDates K₁ bid₁ ask₁ K₂ bid₂ ask₂ ε sb sa parent p x₂ y₂ x₁ y₁) :
    ∃ p' u₂ v₂ u₁ v₁, TwoDateCertificate K₁ bid₁ ask₁ K₂ bid₂ ask₂ ε sb sa p' u₂ v₂ u₁ v₁ := by
  classical
  let key₁ := fun b ↦ univ.filter (fun i ↦ K₁ i ≤ x₁ b)
  let key₂ := fun a ↦ univ.filter (fun i ↦ K₂ i ≤ x₂ a)
  let path := fun a ↦ (key₁ (parent a), key₂ a)
  have h₁ := h.first.certificate_partition key₁ id (fun b i ↦ by simp [key₁])
  have h₂ := h.second.certificate_partition path Prod.snd (fun a i ↦ by simp [path, key₂])
  refine ⟨_, _, _, cellSum key₁ (fun b ↦ cellSum parent p b * x₁ b),
    cellSum key₁ (fun b ↦ cellSum parent p b * y₁ b), ⟨?_, h₂, ?_⟩⟩
  · have hp : (fun c ↦ ∑ d, cellSum path p (c,d)) = cellSum key₁ (cellSum parent p) := by
      funext c
      rw [cellSum_fst, cellSum_comp]
      rfl
    rw [hp]
    exact h₁
  · intro c
    rw [cellSum_fst]
    change cellSum (key₁ ∘ parent) _ c = _
    rw [← cellSum_comp parent key₁]
    exact congrArg (fun f ↦ cellSum key₁ f c) (funext h.martingale)

/-- Each occupied cell yields its two fixings by division by its mass. The row
constraints make the shadow stock a martingale even when some leaves are empty. -/
theorem TwoDateCertificate.fit {p u₂ v₂ : Finset ι₁ × Finset ι₂ → ℝ} {u₁ v₁ : Finset ι₁ → ℝ}
    (h : TwoDateCertificate K₁ bid₁ ask₁ K₂ bid₂ ask₂ ε sb sa p u₂ v₂ u₁ v₁) :
    FitsTwoDates K₁ bid₁ ask₁ K₂ bid₂ ask₂ ε sb sa Prod.fst p
      (fun a ↦ u₂ a / p a) (fun a ↦ v₂ a / p a)
      (fun c ↦ u₁ c / (∑ d, p (c,d))) (fun c ↦ v₁ c / (∑ d, p (c,d))) := by
  classical
  let row := fun c ↦ ∑ d, p (c,d)
  have hrow (f : Finset ι₁ × Finset ι₂ → ℝ) (c : Finset ι₁) :
      cellSum Prod.fst f c = ∑ d, f (c,d) := by
    simp only [cellSum, sum_filter, Fintype.sum_prod_type]
    rw [sum_comm]
    simp
  have hleaf (a : Finset ι₁ × Finset ι₂) : p a * (v₂ a / p a) = v₂ a := by
    rcases (h.second.nonneg a).eq_or_lt with hz | hp
    · simp [← hz, (h.second.empty a hz.symm).2]
    · field_simp
  refine ⟨?_, h.second.fit, ?_⟩
  · rw [funext (hrow p)]
    exact h.first.fit
  · intro c
    rw [hrow, hrow]
    simp only [hleaf, h.martingale]
    change v₁ c = row c * (v₁ c / row c)
    rcases (h.first.nonneg c).eq_or_lt with hz | hp
    · rw [show row c = 0 from hz.symm, (h.first.empty c hz.symm).2, zero_mul]
    · rw [← mul_div_assoc, mul_div_cancel_left₀ _ (show row c ≠ 0 from hp.ne')]

/-- Feasibility over arbitrary finite two-date trees is equivalent to a certificate indexed by
pairs of exercise patterns, irrespective of the original tree size. -/
theorem finite_two_maturity_calibration_iff :
    (∃ (α β : Type) (_ : Fintype α) (_ : Fintype β) (_ : DecidableEq β)
      (parent : α → β) (p x₂ y₂ : α → ℝ) (x₁ y₁ : β → ℝ),
      FitsTwoDates K₁ bid₁ ask₁ K₂ bid₂ ask₂ ε sb sa parent p x₂ y₂ x₁ y₁) ↔
      ∃ p u₂ v₂ u₁ v₁, TwoDateCertificate K₁ bid₁ ask₁ K₂ bid₂ ask₂ ε sb sa p u₂ v₂ u₁ v₁ := by
  constructor
  · rintro ⟨α, β, _, _, _, parent, p, x₂, y₂, x₁, y₁, h⟩
    exact h.certificate
  · rintro ⟨p, u₂, v₂, u₁, v₁, h⟩
    exact ⟨Finset ι₁ × Finset ι₂, Finset ι₁, inferInstance, inferInstance, inferInstance,
      Prod.fst, p, _, _, _, _, h.fit⟩

/-- Conservation of conditional means makes the adaptive stock sale in Lee's example
have zero expected trading gain. The quoted stock ask and call interval endpoints make
its nonnegative terminal cash have strictly negative expected value. -/
theorem FitsTwoDates.false_of_lee_quotes {bid₁ ask₁ bid₂ ask₂ : Unit → ℝ}
    {parent : α → β} {p x₂ y₂ : α → ℝ} {x₁ y₁ : β → ℝ}
    (h : FitsTwoDates (fun _ ↦ 3*ε) bid₁ ask₁ (fun _ ↦ 5*ε) bid₂ ask₂
      ε sb sa parent p x₂ y₂ x₁ y₁)
    (hε : 0 < ε) (hs : sa ≤ 601*ε/100) (h₁ : 499*ε/100 ≤ bid₁ ())
    (h₂ : ask₂ () ≤ 201*ε/100) : False := by
  classical
  let n := fun b ↦ max (x₁ b - 3*ε) 0
  let f := fun a ↦ max (x₂ a - 5*ε) 0
  let Δ := fun a ↦ if x₁ (parent a) < 3*ε then 0 else (y₁ (parent a) - y₂ a)/3
  have hzero : ∑ a, p a * Δ a = 0 := by
    rw [← sum_fiberwise univ parent (fun a ↦ p a * Δ a)]
    refine sum_eq_zero fun b _ ↦ ?_
    have e : ∑ a ∈ univ.filter (fun a ↦ parent a = b), p a * Δ a =
        ∑ a ∈ univ.filter (fun a ↦ parent a = b),
          p a * (if x₁ b < 3*ε then 0 else (y₁ b - y₂ a)/3) :=
      sum_congr rfl fun a ha ↦ by simp only [Δ, (mem_filter.mp ha).2]
    rw [e]
    by_cases hb : x₁ b < 3*ε
    · simp [hb]
    · simp only [ite_eq_right hb, ← mul_div_assoc, mul_sub, ← sum_div, sum_sub_distrib, ← sum_mul]
      change (cellSum parent p b * y₁ b - cellSum parent (fun a ↦ p a * y₂ a) b) / 3 = 0
      rw [h.martingale, sub_self, zero_div]
  have push (u : β → ℝ) : ∑ a, p a * u (parent a) =
      statePricePricing univ (cellSum parent p) u := by
    rw [← sum_fiberwise univ parent (fun a ↦ p a * u (parent a))]
    refine sum_congr rfl fun b _ ↦ ?_
    rw [show cellSum parent p b * u b = ∑ a ∈ univ.filter (fun a ↦ parent a = b), p a * u b by
      rw [cellSum, sum_mul]]
    exact sum_congr rfl fun a ha ↦ by rw [(mem_filter.mp ha).2]
  have hn (a : α) : 0 ≤ p a * leeTerminalCash ε (x₁ (parent a)) (y₁ (parent a)) (x₂ a) (y₂ a) := by
    rcases (h.second.nonneg a).eq_or_lt with ha | ha
    · simp [← ha]
    · have hm : 0 < cellSum parent p (parent a) := ha.trans_le
        (single_le_sum (f := p) (fun j _ ↦ h.second.nonneg j) (mem_filter.mpr ⟨mem_univ _, rfl⟩))
      obtain ⟨_, hy₁, hs₁⟩ := h.first.fixing (parent a) hm
      have hs₂ := (abs_le.mp (h.second.fixing a ha).2.2).1
      exact mul_nonneg ha.le (leeTerminalCash_nonneg hy₁.le
        (by linarith [(abs_le.mp hs₁).2]) (by linarith))
  have hpay (a : α) :
      leeTerminalCash ε (x₁ (parent a)) (y₁ (parent a)) (x₂ a) (y₂ a) =
        (2/3)*y₁ (parent a) - n (parent a) + Δ a + f a/3 := by
    simp only [leeTerminalCash, n, f, Δ]
    split_ifs with ha
    · rw [max_eq_right (sub_nonpos.mpr ha.le)]
      ring
    · ring
  have hsum : 0 ≤
      (2/3)*statePricePricing univ (cellSum parent p) y₁ -
        statePricePricing univ (cellSum parent p) n + statePricePricing univ p f / 3 := by
    have hnonneg := sum_nonneg (s := (univ : Finset α)) fun a _ ↦ hn a
    simp_rw [hpay, mul_add, mul_sub, ← mul_div_assoc,
      mul_left_comm (p _) (2/3 : ℝ), sum_add_distrib, sum_sub_distrib, ← mul_sum,
      ← sum_div, push, hzero, add_zero] at hnonneg
    exact hnonneg
  have hstock := h.first.stock.2.trans hs
  have hnear := h₁.trans (h.first.calls ()).1
  have hfar := (h.second.calls ()).2.trans h₂
  change 499*ε/100 ≤ statePricePricing univ (cellSum parent p) n at hnear
  change statePricePricing univ p f ≤ 201*ε/100 at hfar
  linarith [(lee_negative_setup ε hε).1, (lee_negative_setup ε hε).2]

/-- Lee's near and far quotes have no positive finite joint shadow model, so their
two-date exercise-history certificate is infeasible. -/
theorem lee_no_two_date_certificate (hε : 0 < ε) :
    ¬ ∃ p u₂ v₂ u₁ v₁, TwoDateCertificate
      (fun _ : Unit ↦ 3*ε) (fun _ ↦ 499*ε/100) (fun _ ↦ 501*ε/100)
      (fun _ : Unit ↦ 5*ε) (fun _ ↦ 199*ε/100) (fun _ ↦ 201*ε/100)
      ε (599*ε/100) (601*ε/100) p u₂ v₂ u₁ v₁ := by
  rintro ⟨p, u₂, v₂, u₁, v₁, h⟩
  exact h.fit.false_of_lee_quotes hε le_rfl le_rfl le_rfl

end MathFinLib.BidAskCalls
