/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib
public import MathFinLibExamples.Applications.FairCoin

/-!
# Choosing consumption today and tomorrow with a savings account

A household has two units of capital and values the two consumption dates equally by log
utility. Its cash account doubles between dates and is implicit in the discounting. The only
trading coordinate has constant zero price. A fair coin is revealed tomorrow, and the claim
on its outcome cannot be replicated.

The finite consumption duality theorem gives an optimal funded plan. The budget bounds the sum
of current consumption and half of tomorrow's consumption by two. Strict log concavity then
identifies one unit today and two tomorrow in both states, with value `log 2 / 2`.

## Main results

* `bondOnly_incomplete` shows why the account does not complete the market.
* `log_optimal_withdrawals` computes the funded optimizer and its value.

## References

* [H. Föllmer and A. Schied, *Stochastic Finance*][FollmerSchied], chapter 5.

## Tags

consumption choice, savings, log utility, incomplete market, MSC 91G10, JEL D91
-/

@[expose] public section

open MeasureTheory Filter

namespace MathFinLib.Examples.DiscountedConsumptionChoice

open DCF FiniteConsumption

local notation "𝓕" => Filtration.twoStep Bool

/-- A dummy trading coordinate with zero discounted price. -/
def prices : ℕ → Bool → ℝ := fun _ _ ↦ 0

/-- The savings account has gross return two in each period. -/
def rates : ℕ → ℝ := fun _ ↦ 1

/-- The two consumption dates have equal utility weight. -/
noncomputable def dateWeight (_ : Fin 2) : ℝ := 1 / 2

private theorem dateWeight_pos (i : Fin 2) : 0 < dateWeight i := by norm_num [dateWeight]

private theorem sum_dateWeight : ∑ i, dateWeight i = 1 := by
  norm_num [Fin.sum_univ_two, dateWeight]

private theorem law_pos (b : Bool) : 0 < FairCoin.law {b} := pos_iff_ne_zero.mpr fun h ↦ by
  have hmass := FairCoin.real_singleton b
  rw [measureReal_def, h] at hmass
  norm_num at hmass

private theorem gain_zero (φ : ℕ → Bool → ℝ) (n : ℕ) (b : Bool) :
    martingaleTransform φ prices n b = 0 := by simp [martingaleTransform, prices]

private theorem arbitrageFree : NoArbitrage 𝓕 FairCoin.law prices 1 := by
  intro φ _ _ _
  exact ae_of_all _ fun b ↦ gain_zero φ 1 b

/-- Cash alone cannot replicate a coin-dependent payment. -/
theorem bondOnly_incomplete : ¬ IsCompleteMarket 𝓕 FairCoin.law prices 1 := by
  intro h
  let H : Bool → ℝ := fun b ↦ if b then 1 else 0
  have hH : StronglyMeasurable[𝓕 1] H := by
    rw [Filtration.twoStep_of_ne_zero (by decide : (1 : ℕ) ≠ 0)]
    exact (measurable_of_finite H).stronglyMeasurable
  obtain ⟨x, φ, -, -, hrep⟩ := h H hH ⟨1, fun b ↦ by cases b <;> norm_num [H]⟩
  have ht := congrFun (FairCoin.eq_of_ae hrep) true
  have hf := congrFun (FairCoin.eq_of_ae hrep) false
  norm_num [H, gain_zero] at ht hf
  linarith

private theorem denom (n : ℕ) : discountDenom rates 0 n = 2 ^ n := by
  change discountDenom (fun _ ↦ (1 : ℝ)) 0 n = 2 ^ n
  rw [discountDenom_zero_eq_pow (fun _ _ ↦ rfl)]
  norm_num

private theorem payments_one (C : ℕ → Bool → ℝ) (b : Bool) :
    discountedPayments rates C 1 b = C 0 b + C 1 b / 2 := by
  norm_num [discountedPayments, Finset.sum_range_succ, denom, smul_eq_mul, div_eq_mul_inv]
  ring

private def plan (i : ℕ) (_ : Bool) : ℝ := if i = 0 then 1 else 2

private theorem plan_pos (b : Bool) (i : ℕ) (_ : i ≤ 1) : 0 < plan i b := by
  by_cases h : i = 0 <;> norm_num [plan, h]

private theorem plan_funded : IsFunded 𝓕 FairCoin.law prices 1 rates 2 plan := by
  refine ⟨0, fun _ _ ↦ stronglyMeasurable_const, fun i hi ↦ ae_of_all _ fun b ↦ ?_⟩
  have h : i = 0 ∨ i = 1 := by omega
  rcases h with rfl | rfl
  · norm_num [gain_zero, discountedPayments, Finset.sum_range_succ, denom, plan, smul_eq_mul]
  · norm_num [gain_zero, payments_one, plan]

private theorem budget_of_funded {C : ℕ → Bool → ℝ}
    (hC : IsFunded 𝓕 FairCoin.law prices 1 rates 2 C) (b : Bool) : C 0 b + C 1 b / 2 ≤ 2 := by
  obtain ⟨φ, -, h⟩ := hC
  have h' := (ae_iff_forall_of_singleton_ne_zero fun b ↦ (law_pos b).ne').mp (h 1 le_rfl) b
  change 0 ≤ 2 + martingaleTransform φ prices 1 b - discountedPayments rates C 1 b at h'
  simpa only [gain_zero, add_zero, payments_one, sub_nonneg] using h'

private theorem log_pair {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a + b / 2 ≤ 2) :
    Real.log a + Real.log b ≤ Real.log 2 ∧
      (Real.log a + Real.log b = Real.log 2 → a = 1 ∧ b = 2) := by
  have hb' : 0 < b / 2 := div_pos hb (by norm_num)
  have hlog := Real.log_div hb.ne' (by norm_num : (2 : ℝ) ≠ 0)
  have h₁ := Real.log_le_sub_one_of_pos ha
  have h₂ := Real.log_le_sub_one_of_pos hb'
  rw [hlog] at h₂
  refine ⟨by linarith, fun he ↦ ⟨?_, ?_⟩⟩
  · by_contra hn
    linarith [Real.log_lt_sub_one_of_pos ha hn]
  · by_contra hn
    have hn' : b / 2 ≠ 1 := fun h ↦ hn (by linarith)
    have hs := Real.log_lt_sub_one_of_pos hb' hn'
    rw [hlog] at hs
    linarith

private theorem expected_log (C : ℕ → Bool → ℝ) (hC : ∀ i ≤ 1, Measurable[𝓕 i] (C i))
    (hpos : ∀ b i, i ≤ 1 → 0 < C i b) :
    erealIntegral (stateLaw 𝓕 dateWeight FairCoin.law)
      (fun a ↦ extendedUtility Real.log (allocation C a)) =
      (((Real.log (C 0 true) + Real.log (C 1 true) +
        (Real.log (C 0 false) + Real.log (C 1 false))) / 4 : ℝ) : EReal) := by
  have : IsProbabilityMeasure (stateLaw 𝓕 dateWeight FairCoin.law) :=
    isProbabilityMeasure_stateLaw dateWeight FairCoin.law
      (fun i ↦ (dateWeight_pos i).le) sum_dateWeight
  have h (a : Node 𝓕 1) : extendedUtility Real.log (allocation C a) =
      (Real.log (allocation C a) : EReal) :=
    extendedUtility_of_pos _ (hpos a.2.rep a.1 (Nat.lt_succ_iff.mp a.1.isLt))
  have hEval (i : Fin 2) (b : Bool) : allocation C (nodeAt 𝓕 i b) = C i b :=
    allocation_nodeAt i (hC i (Nat.lt_succ_iff.mp i.isLt)) b
  have hDate (i : Fin 2) : (∫ b, Real.log (allocation C (nodeAt 𝓕 i b)) ∂FairCoin.law) =
      Real.log (C i true) / 2 + Real.log (C i false) / 2 := by
    rw [FairCoin.integral_eq, hEval i true, hEval i false]
  rw [erealIntegral_congr (ae_of_all _ h), erealIntegral_coe Integrable.of_finite,
    integral_stateLaw _ _ (fun i ↦ (dateWeight_pos i).le) sum_dateWeight, EReal.coe_eq_coe_iff]
  simp only [dateWeight, hDate]
  change (∑ i : Fin 2, (1 / 2 : ℝ) * (Real.log (C i true) / 2 + Real.log (C i false) / 2)) = _
  rw [Fin.sum_univ_two]
  change (1 / 2) * (Real.log (C 0 true) / 2 + Real.log (C 0 false) / 2) +
    (1 / 2) * (Real.log (C 1 true) / 2 + Real.log (C 1 false) / 2) = _
  ring

/-- The funded log-utility optimizer spends one unit now and two tomorrow in both states. -/
theorem log_optimal_withdrawals :
    ∃ C : ℕ → Bool → ℝ, IsFunded 𝓕 FairCoin.law prices 1 rates 2 C ∧
      (∀ b, C 0 b = 1 ∧ C 1 b = 2) ∧
      erealIntegral (stateLaw 𝓕 dateWeight FairCoin.law)
        (fun a ↦ extendedUtility Real.log (allocation C a)) = ((Real.log 2 / 2 : ℝ) : EReal) ∧
      ∀ C' : ℕ → Bool → ℝ, (∀ i ≤ 1, Measurable[𝓕 i] (C' i)) →
        (∀ᵐ b ∂FairCoin.law, ∀ i ≤ 1, 0 ≤ C' i b) →
        IsFunded 𝓕 FairCoin.law prices 1 rates 2 C' →
        erealIntegral (stateLaw 𝓕 dateWeight FairCoin.law)
          (fun a ↦ extendedUtility Real.log (allocation C' a)) ≤
            ((Real.log 2 / 2 : ℝ) : EReal) := by
  have hr : ∀ j < (1 : ℕ), 0 < 1 + rates j := fun _ _ ↦ by norm_num [rates]
  obtain ⟨-, _, -, -, _, -, -, -, C, hC, hCpos, hfund, -, -, -, hbest⟩ :=
    FiniteConsumption.exists_optimal (r := rates) (w := dateWeight) law_pos
      (fun _ _ ↦ stronglyMeasurable_const) arbitrageFree hr
      dateWeight_pos sum_dateWeight isInadaUtility_log (by norm_num : (0 : ℝ) < 2)
  have hcmp := hbest plan (fun _ _ ↦ measurable_const)
    (ae_of_all _ fun b i hi ↦ (plan_pos b i hi).le) plan_funded
  rw [expected_log plan (fun _ _ ↦ measurable_const) plan_pos, expected_log C hC hCpos,
    EReal.coe_le_coe_iff] at hcmp
  norm_num [plan, Real.log_one] at hcmp
  have hc (b : Bool) :=
    log_pair (hCpos b 0 (by decide)) (hCpos b 1 le_rfl) (budget_of_funded hfund b)
  have heq (b : Bool) : C 0 b = 1 ∧ C 1 b = 2 := by
    apply (hc b).2
    cases b <;> linarith [(hc true).1, (hc false).1]
  have hv : erealIntegral (stateLaw 𝓕 dateWeight FairCoin.law)
      (fun a ↦ extendedUtility Real.log (allocation C a)) = ((Real.log 2 / 2 : ℝ) : EReal) := by
    rw [expected_log C hC hCpos, (heq true).1, (heq true).2, (heq false).1, (heq false).2,
      EReal.coe_eq_coe_iff, Real.log_one]
    ring
  exact ⟨C, hfund, heq, hv, fun C' hm hz hF ↦ (hbest C' hm hz hF).trans_eq hv⟩

end MathFinLib.Examples.DiscountedConsumptionChoice
