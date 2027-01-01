/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib
public import MathFinLibExamples.Applications.FairCoin

/-!
# Optimal state-dependent log consumption on a fair coin

The unit-capital budget buys any nonnegative state-contingent rate of mean at most one. A state
gets utility `log c` on tails and `3 log c` on heads. The rates `1/2` and `3/2` have common marginal
utility `2`, and exhaust the budget at the unit pricing density. The random Fenchel certificate
proves primal and dual attainment and computes both values at these multipliers.

This is an abstract complete budget on two states, not a claim about attainable rates for a
general stochastic clock or about market no-arbitrage.

## Main definitions

* `budget`, `dualBudget`: the unit-capital polar budget and its dual.
* `utility`, `rate`: the weighted logarithm and its proposed optimal rate.

## Main results

* `mem_budget_iff`: admissibility is nonnegativity and the mean budget constraint.
* `weightedLog_optimum`: both rates attain their objectives, the budget binds, and the primal
  value is `((3 log (3/2)) + log (1/2)) / 2`.

## References

* [O. Mostovyi, *Necessary and sufficient conditions in the problem of optimal investment with
  intermediate consumption*][Mostovyi2015IntermediateConsumption], Theorem 3.2.

## Tags

random utility, logarithmic utility, complete budget, optimal consumption, MSC 91G10, MSC 91B16
-/

@[expose] public section

namespace MathFinLib.Examples.RandomLogConsumption

open MeasureTheory Filter Set
open scoped ENNReal

/-- The preference weight is three on heads and one on tails. -/
def weight (b : Bool) : ℝ := if b then 3 else 1

/-- The utility is the state weight times log consumption. -/
noncomputable def utility (b : Bool) (z : ℝ) : ℝ := weight b * Real.log z

/-- Consume half the preference weight in each state. -/
noncomputable def rate (b : Bool) : ℝ := weight b / 2

/-- The polar of the unit pricing density. -/
noncomputable def budget : Set (Bool → ℝ) := polarL0 FairCoin.law {fun _ ↦ 1}

/-- The dual budget of the single complete budget constraint. -/
noncomputable def dualBudget : Set (Bool → ℝ) := polarL0 FairCoin.law budget

/-- The optimal expected utility at unit capital. -/
noncomputable def optimalValue : ℝ := (3 * Real.log (3 / 2) + Real.log (1 / 2)) / 2

private theorem weight_pos (b : Bool) : 0 < weight b := by cases b <;> norm_num [weight]

private theorem rate_pos (b : Bool) : 0 < rate b := div_pos (weight_pos b) (by norm_num)

private theorem isInadaUtility_weightedLog {a : ℝ} (ha : 0 < a) :
    IsInadaUtility (fun z ↦ a * Real.log z) where
  strictConcaveOn := ⟨strictConcaveOn_log_Ioi.1, fun _ hx _ hy hxy _ _ hb hc hbc ↦ by
    simpa only [smul_eq_mul, mul_add, mul_left_comm a] using
      mul_lt_mul_of_pos_left (strictConcaveOn_log_Ioi.2 hx hy hxy hb hc hbc) ha⟩
  differentiableAt z hz := (Real.differentiableAt_log hz.ne').const_mul a
  tendsto_deriv_zero := by
    rw [deriv_const_mul_field']
    exact isInadaUtility_log.tendsto_deriv_zero.const_mul_atTop ha
  tendsto_deriv_atTop := by
    rw [deriv_const_mul_field']
    simpa only [mul_zero] using isInadaUtility_log.tendsto_deriv_atTop.const_mul a

private theorem randomUtility : IsRandomInadaUtility utility :=
  ⟨fun b ↦ isInadaUtility_weightedLog (weight_pos b), fun _ _ ↦ measurable_of_finite _⟩

/-- With the fair-coin law, belonging to the polar of the unit pricing density is exactly
nonnegativity and mean consumption at most one. -/
theorem mem_budget_iff {f : Bool → ℝ} :
    f ∈ budget ↔ (0 ≤ᵐ[FairCoin.law] f) ∧ (∫ b, f b ∂FairCoin.law) ≤ 1 := by
  have hI (hf : 0 ≤ᵐ[FairCoin.law] f) :
      (∫⁻ b, ENNReal.ofReal (f b) ∂FairCoin.law) ≤ 1 ↔ (∫ b, f b ∂FairCoin.law) ≤ 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal Integrable.of_finite hf, ENNReal.ofReal_le_one]
  refine ⟨fun hf ↦ ⟨hf.1.2, (hI hf.1.2).mp ?_⟩, ?_⟩
  · simpa only [one_mul] using hf.2 _ (Set.mem_singleton _)
  · rintro ⟨hf, hmean⟩
    refine ⟨⟨(measurable_of_finite f).aemeasurable, hf⟩, ?_⟩
    rintro g hg
    rw [Set.mem_singleton_iff] at hg
    subst g
    simpa only [one_mul] using (hI hf).mpr hmean

private theorem one_mem_dualBudget : (fun _ ↦ (1 : ℝ)) ∈ dualBudget :=
  subset_polarL0_polarL0 (singleton_subset_iff.2 ⟨aemeasurable_const, ae_of_all _ fun _ ↦ zero_le_one⟩)
    (Set.mem_singleton _)

private theorem dualPair : IsUtilityDualPair FairCoin.law budget dualBudget :=
  ⟨(polarL0_polarL0_polarL0 (singleton_subset_iff.2
    ⟨aemeasurable_const, ae_of_all _ fun _ ↦ zero_le_one⟩)).symm,
    rfl, mem_budget_iff.mpr ⟨ae_of_all _ fun _ ↦ zero_le_one, by simp⟩,
    ⟨_, one_mem_dualBudget, ae_of_all _ fun _ ↦ zero_lt_one⟩⟩

private theorem fenchel (b : Bool) : extendedUtility (utility b) (rate b) =
    utilityConjugate (utility b) 2 + ((rate b * 2 : ℝ) : EReal) := by
  have hd : deriv (utility b) (rate b) = 2 := by
    change deriv (fun z ↦ weight b * Real.log z) (rate b) = 2
    rw [deriv_const_mul_field, Real.deriv_log]
    change weight b * (weight b / 2)⁻¹ = 2
    rw [inv_div, mul_comm, div_mul_cancel₀ _ (weight_pos b).ne']
  have hI : inverseMarginal (utility b) 2 = rate b := by
    rw [← hd, (randomUtility.inada b).inverseMarginal_deriv (rate_pos b)]
  rw [extendedUtility_of_pos _ (rate_pos b),
    (randomUtility.inada b).utilityConjugate_eq (by norm_num : (0 : ℝ) < 2), hI,
    ← EReal.coe_add, sub_add_cancel]

/-- At unit capital, the rates `1/2` on tails and `3/2` on heads attain the random primal value.
At multiplier `2`, the unit density attains the dual value and the pair exhausts the budget. -/
theorem weightedLog_optimum :
    rate ∈ budget ∧ (fun _ ↦ (1 : ℝ)) ∈ dualBudget ∧
      (∫ b, rate b * 2 ∂FairCoin.law) = 2 ∧
      erealIntegral FairCoin.law (fun b ↦ extendedUtility (utility b) (rate b)) =
        randomPrimalUtilityValue FairCoin.law utility budget 1 ∧
      randomPrimalUtilityValue FairCoin.law utility budget 1 = (optimalValue : EReal) ∧
      erealIntegral FairCoin.law (fun b ↦ utilityConjugate (utility b) 2) =
        randomDualUtilityValue FairCoin.law utility dualBudget 2 ∧
      randomDualUtilityValue FairCoin.law utility dualBudget 2 = ((optimalValue - 2 : ℝ) : EReal) := by
  have hrate : rate ∈ budget := mem_budget_iff.mpr
    ⟨ae_of_all _ fun b ↦ (rate_pos b).le, by rw [FairCoin.integral_eq]; norm_num [rate, weight]⟩
  have hs : (∫ b, rate b * 2 ∂FairCoin.law) = 2 := by
    rw [FairCoin.integral_eq]
    norm_num [rate, weight]
  have hp : erealIntegral FairCoin.law (fun b ↦ extendedUtility (utility b) (rate b)) =
      (optimalValue : EReal) := by
    simp_rw [extendedUtility_of_pos _ (rate_pos _)]
    rw [erealIntegral_coe Integrable.of_finite, FairCoin.integral_eq, EReal.coe_eq_coe_iff]
    norm_num [optimalValue, utility, rate, weight]
    ring
  have hpos : 0 ≤ᵐ[FairCoin.law] rate := ae_of_all _ fun b ↦ (rate_pos b).le
  have he := randomUtility.erealIntegral_extendedUtility_eq_add (c := rate) (Y := fun _ ↦ 2)
    (measurable_of_finite rate).aemeasurable hpos aemeasurable_const Integrable.of_finite
    (ae_of_all _ fenchel)
  rw [hp, hs] at he
  have hq : erealIntegral FairCoin.law (fun b ↦ utilityConjugate (utility b) 2) =
      ((optimalValue - 2 : ℝ) : EReal) := by
    rw [EReal.coe_sub, he, EReal.add_sub_cancel_right]
  have hu : ⊥ < randomPrimalUtilityValue FairCoin.law utility budget 1 := by
    refine (EReal.bot_lt_coe optimalValue).trans_le ?_
    rw [← hp]
    exact le_iSup₂_of_le rate hrate (by simp only [one_mul, le_refl])
  have ht : erealIntegral FairCoin.law (fun b ↦ utilityConjugate (utility b) 2) < ⊤ :=
    hq ▸ EReal.coe_lt_top _
  obtain ⟨-, hp', hq'⟩ := (dualPair.randomUtilityValues_eq_iff_budget_saturated randomUtility
    (y := 2) zero_lt_one (by norm_num) hrate one_mem_dualBudget hu
    (by simpa only [mul_one] using ht)
    (by simpa only [one_mul, mul_one] using ae_of_all _ fenchel)).mp
    (by simpa only [one_mul, mul_one] using hs)
  simp only [one_mul, mul_one] at hp' hq'
  exact ⟨hrate, one_mem_dualBudget, hs, hp', hp'.symm.trans hp, hq', hq'.symm.trans hq⟩

end MathFinLib.Examples.RandomLogConsumption
