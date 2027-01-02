/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib
public import MathFinLibExamples.Applications.FairCoin

/-!
# Efficient hedging of an underfunded put

The fair-coin stock starts at five and ends at eight or two. The strike-three put costs one
half, while the trader has only one quarter. With quadratic shortfall loss, the efficient
strategy pays one half in the down state and zero in the up state.

## Main definitions

* `stock` gives the one-period discounted stock price.
* `claim` is the payoff of the strike-three put.

## Main results

* `efficientPut` extracts the funded optimizer and computes its terminal payment and loss.

## References

* [H. Föllmer and P. Leukert, *Efficient hedging: cost versus shortfall risk*][FollmerLeukert2000],
  section 3.

## Tags

binomial hedging, put option, shortfall risk, budget, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.Examples.UnderfundedBinomialPut

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal

local notation "𝓕" => Filtration.twoStep Bool

/-- The discounted stock prices when the fair coin is revealed at date one. -/
def stock (n : ℕ) (ω : Bool) : ℝ := if n = 0 then 5 else FairCoin.stockValue ω

/-- The strike-three put pays one only when the stock falls. -/
def claim (ω : Bool) : ℝ := max (3 - stock 1 ω) 0

private noncomputable def loss (z : ℝ) : ℝ := z ^ 2 / 2

private theorem emm : IsEMM 𝓕 FairCoin.law stock 1 FairCoin.law := by
  refine IsEMM.of_condExp_succ ⟨inferInstance, .rfl, .rfl⟩ (fun n _ ↦ ?_)
    (fun _ _ ↦ Integrable.of_finite) (fun n hn ↦ ?_)
  · by_cases h : n = 0
    · subst n
      change StronglyMeasurable[𝓕 0] (fun _ : Bool ↦ (5 : ℝ))
      exact stronglyMeasurable_const
    · rw [Filtration.twoStep_of_ne_zero h]
      exact (measurable_of_finite (stock n)).stronglyMeasurable
  · have hn0 : n = 0 := by omega
    subst n
    rw [Filtration.twoStep_zero, condExp_bot, FairCoin.integral_eq]
    norm_num [stock, FairCoin.stockValue]
    exact .of_forall fun _ ↦ rfl

private theorem complete : IsCompleteMarket 𝓕 FairCoin.law stock 1 := by
  intro X _ _
  let shares := (X true - X false) / 6
  refine ⟨(X true + X false) / 2, fun _ _ ↦ shares, fun _ _ ↦ stronglyMeasurable_const,
    ⟨‖shares‖, fun _ _ _ ↦ le_rfl⟩, ae_of_all _ fun b ↦ ?_⟩
  cases b <;> norm_num [martingaleTransform, stock, FairCoin.stockValue, shares] <;> ring

/-- The optimal hedge of the underfunded put is solvent, pays half the put claim and has expected
half-square shortfall loss `1/16`. -/
theorem efficientPut :
    ∃ φ : ℕ → Bool → ℝ,
      (∀ i < 1, StronglyMeasurable[𝓕 i] (φ (i + 1))) ∧
      (∀ n ≤ 1, 0 ≤ᵐ[FairCoin.law] fun ω ↦ 1 / 4 + martingaleTransform φ stock n ω) ∧
      (∀ ω, 1 / 4 + martingaleTransform φ stock 1 ω = claim ω / 2) ∧
      (∫ ω, (max (claim ω - (1 / 4 + martingaleTransform φ stock 1 ω)) 0) ^ 2 / 2
          ∂FairCoin.law) = 1 / 16 := by
  have hP (b : Bool) : 0 < FairCoin.law {b} := pos_iff_ne_zero.mpr fun h ↦ by
    have hmass := FairCoin.real_singleton b
    rw [measureReal_def, h] at hmass
    norm_num at hmass
  have hL : ConvexOn ℝ (Ici 0) loss := by
    have h := (convexOn_pow (𝕜 := ℝ) 2).smul (by norm_num : 0 ≤ (2 : ℝ)⁻¹)
    convert h using 1
    funext z
    change z ^ 2 / 2 = (2 : ℝ)⁻¹ * z ^ 2
    ring
  have hd (a : ℝ≥0) : HasDerivAt loss ((OrderIso.refl ℝ≥0) a : ℝ) a := by
    convert ((hasDerivAt_id (a : ℝ)).pow 2).div_const 2 using 1
    · rfl
    · simp
  have hcost : (∫ ω, claim ω ∂FairCoin.law) = 1 / 2 := by
    rw [FairCoin.integral_eq]
    norm_num [claim, stock, FairCoin.stockValue]
  obtain ⟨Z, y, -, -, -, hVcost, ⟨φ, hφ, -, hsolvent, hterminal⟩, hbest⟩ :=
    complete.exists_efficientShortfallHedge (H := claim) emm
      (Filtration.twoStep_of_ne_zero (by decide : (1 : ℕ) ≠ 0)) hP
      (fun _ ↦ le_max_right _ _) hL hd (by norm_num : (0 : ℝ) < 1 / 4)
      (by rw [hcost]; norm_num)
  let V := efficientShortfallPayoff (OrderIso.refl ℝ≥0) claim Z y
  have hVpos (ω : Bool) : 0 ≤ V ω := le_max_right _ _
  have hVsum : V true / 2 + V false / 2 = 1 / 4 := by
    rw [← FairCoin.integral_eq]
    exact hVcost
  have hvf : V false ≤ 1 / 2 := by linarith [hVpos true]
  have putLoss : (∫ ω, loss (max (claim ω - V ω) 0) ∂FairCoin.law) =
      (1 - V false) ^ 2 / 4 := by
    rw [FairCoin.integral_eq]
    norm_num [claim, stock, FairCoin.stockValue, max_eq_right (neg_nonpos.mpr (hVpos true)),
      max_eq_left (by linarith : 0 ≤ 1 - V false), loss]
    ring
  let half (ω : Bool) := claim ω / 2
  have hc : (∫ ω, half ω ∂FairCoin.law) ≤ 1 / 4 := by
    rw [FairCoin.integral_eq]
    norm_num [half, claim, stock, FairCoin.stockValue]
  have hlim := hbest half (fun _ ↦ div_nonneg (le_max_right _ _) (by norm_num)) hc
  change (∫ ω, loss (max (claim ω - V ω) 0) ∂FairCoin.law) ≤ _ at hlim
  rw [putLoss, FairCoin.integral_eq] at hlim
  norm_num [half, loss, claim, stock, FairCoin.stockValue] at hlim
  have hvf' : V false = 1 / 2 := by
    have hsq : (1 - V false) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by linarith
    have ht := (sq_le_sq₀ (by linarith : 0 ≤ 1 - V false) (by norm_num)).mp hsq
    linarith
  have hvt : V true = 0 := by linarith
  have hbind (ω : Bool) : V ω = claim ω / 2 := by
    cases ω <;> norm_num [claim, stock, FairCoin.stockValue, hvf', hvt]
  have hRep := FairCoin.eq_of_ae hterminal
  refine ⟨φ, hφ, hsolvent, fun ω ↦ (congrFun hRep ω).symm.trans (hbind ω), ?_⟩
  change (∫ ω, loss (max (claim ω - (1 / 4 + martingaleTransform φ stock 1 ω)) 0)
      ∂FairCoin.law) = 1 / 16
  calc
    _ = ∫ ω, loss (max (claim ω - V ω) 0) ∂FairCoin.law :=
      integral_congr_ae (.of_forall fun ω ↦
        congrArg (fun payment : ℝ ↦ loss (max (claim ω - payment) 0)) (congrFun hRep ω).symm)
    _ = 1 / 16 := by
      rw [putLoss, hvf']
      norm_num

end MathFinLib.Examples.UnderfundedBinomialPut
