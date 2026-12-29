/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib
public import MathFinLibExamples.Applications.FairCoin

/-!
# Choosing a deductible by distorted layer prices

An insurer faces losses of 2 and 8 in two equally likely states. The insurer measures retained
risk by expected shortfall at level 3/4. The reinsurer charges the mean cession plus a 50%
loading. The cost of retaining the first two units is two. The cost of ceding the next six
units is nine halves. Transferring precisely the excess over two therefore gives the
minimum total cost of thirteen halves.

The loss amounts, loading and risk level are illustrative. The minimization is over every
cession on the two states whose ceded and retained losses are nonnegative and increase with
the original loss. The proof reuses the fair-coin law and the general finite optimizer.

## Main results

* `deductible_isOptimal` gives an attained cost floor and identifies the deductible attaining it.
* `sameShortfall_cost_eq` shows that with the same expected-shortfall level on both sides and
  zero loading, every admissible cession costs eight.

## References

* [W. Cui, J. Yang, L. Wu, *Optimal reinsurance minimizing the distortion risk measure
  under general reinsurance premium principles*][CuiYangWu2013].

## Tags

reinsurance, deductible, expected shortfall, expected value premium, MSC 91G05, JEL G22
-/

@[expose] public section

namespace MathFinLib.Examples.DistortionReinsurance

open Finset MeasureTheory Set

/-- The two possible claims in the illustrative insurance book. -/
noncomputable def loss : Bool → ℝ := fun b ↦ if b then 8 else 2

/-- The actual ceded cash flow at deductible two. -/
noncomputable def deductible : Bool → ℝ := fun b ↦ max (loss b - 2) 0

/-- Ceded expected-value premium plus retained expected shortfall. -/
noncomputable def cost (C : Bool → ℝ) : ℝ :=
  expectedShortfall (fun b ↦ loss b - C b) FairCoin.law (3 / 4) +
    expectedValuePremium (1 / 2) (∫ b, C b ∂FairCoin.law)

private theorem monotone_finTwoEquiv {Y : Bool → ℝ} (hY : Y false ≤ Y true) :
    Monotone (Y ∘ finTwoEquiv) := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all [finTwoEquiv]

private theorem enumTail_one : enumTail finTwoEquiv 1 = {true} := by
  ext b
  cases b <;> decide

private theorem identity_distortion : IsConcaveDistortion (id : ℝ → ℝ) :=
  ⟨concaveOn_id (convex_Icc 0 1), monotone_id.monotoneOn (Set.Icc 0 1), rfl, rfl⟩

private theorem distortionRisk_id_eq_mean {C : Bool → ℝ} (hC : C false ≤ C true) :
    distortionRisk id FairCoin.law C = ∫ b, C b ∂FairCoin.law := by
  rw [distortionRisk_eq_sum_layers finTwoEquiv identity_distortion (monotone_finTwoEquiv hC),
    sum_range_succ _ 1, sum_range_one, enumTail_zero, enumTail_one, FairCoin.integral_eq]
  simp only [distortedCapacity, id_eq, Finset.coe_univ, Finset.coe_singleton,
    probReal_univ, FairCoin.real_singleton]
  norm_num [lossLayerWidth, orderedLossLevel, finTwoEquiv]
  ring

private theorem alpha : (3 / 4 : ℝ) ∈ Set.Ioo 0 1 := by norm_num

private theorem cost_eq_distortion {C : Bool → ℝ} (hC : IsAdmissibleCession loss C) :
    cost C = distortionReinsuranceCost FairCoin.law (esDistortion (3 / 4)) id (1 / 2) loss C := by
  have h01 : C false ≤ C true := hC.cede_mono (by norm_num [loss])
  rw [cost, distortionReinsuranceCost, distortionRisk_esDistortion alpha,
    distortionRisk_id_eq_mean h01, expectedValuePremium]

private theorem least_cost : IsLeast (cost '' {C | IsAdmissibleCession loss C}) (13 / 2) := by
  have hg := isConcaveDistortion_esDistortion (show (3 / 4 : ℝ) ∈ Set.Ico 0 1 by norm_num)
  have h := isLeast_distortionReinsuranceCost (P := FairCoin.law) finTwoEquiv hg
    identity_distortion (1 / 2)
    (monotone_finTwoEquiv (show loss false ≤ loss true by norm_num [loss]))
    (fun b ↦ by cases b <;> norm_num [loss])
  have hvalue : (∑ k ∈ range 2,
      min (distortedCapacity (esDistortion (3 / 4)) FairCoin.law (enumTail finTwoEquiv k))
        ((1 + 1 / 2) * distortedCapacity id FairCoin.law (enumTail finTwoEquiv k)) *
          lossLayerWidth finTwoEquiv loss k) = 13 / 2 := by
    rw [sum_range_succ _ 1, sum_range_one, enumTail_zero, enumTail_one]
    simp only [distortedCapacity, id_eq, Finset.coe_univ, Finset.coe_singleton,
      probReal_univ, FairCoin.real_singleton]
    norm_num [lossLayerWidth, orderedLossLevel, finTwoEquiv, loss, esDistortion]
  rw [hvalue] at h
  obtain ⟨C, hC, hv⟩ := h.1
  refine ⟨⟨C, hC, (cost_eq_distortion hC).trans hv⟩, ?_⟩
  rintro _ ⟨D, hD, rfl⟩
  rw [cost_eq_distortion hD]
  exact h.2 ⟨D, hD, rfl⟩

private theorem retained (b : Bool) : loss b - deductible b = 2 := by
  cases b <;> norm_num [loss, deductible]

/-- The deductible at two is feasible, costs exactly 13/2, and attains the minimum
among all admissible cessions on this book. -/
theorem deductible_isOptimal :
    IsAdmissibleCession loss deductible ∧ cost deductible = 13 / 2 ∧
      ∀ C, IsAdmissibleCession loss C → cost deductible ≤ cost C := by
  have hD : IsAdmissibleCession loss deductible :=
    ⟨fun _ ↦ le_max_right _ _, fun b ↦ by rw [retained]; norm_num,
      fun _ _ hab ↦ max_le_max_right 0 (sub_le_sub_right hab 2),
      fun a b _ ↦ by rw [retained a, retained b]⟩
  have hpay : cost deductible = 13 / 2 := by
    rw [cost, show (fun b ↦ loss b - deductible b) = (fun _ ↦ 2) from funext retained,
      expectedShortfall_const _ alpha, FairCoin.integral_eq, expectedValuePremium]
    norm_num [deductible, loss]
  refine ⟨hD, hpay, fun C hC ↦ ?_⟩
  rw [hpay]
  exact least_cost.2 ⟨C, hC, rfl⟩

/-- If the reinsurer charges the same expected shortfall without loading, the total cost is
eight for every admissible cession. -/
theorem sameShortfall_cost_eq {C : Bool → ℝ} (hC : IsAdmissibleCession loss C) :
    expectedShortfall (fun b ↦ loss b - C b) FairCoin.law (3 / 4) +
      expectedShortfall C FairCoin.law (3 / 4) = 8 := by
  have hg := isConcaveDistortion_esDistortion (show (3 / 4 : ℝ) ∈ Set.Ico 0 1 by norm_num)
  have hX := monotone_finTwoEquiv (show loss false ≤ loss true by norm_num [loss])
  rw [hC.expectedShortfall_add (P := FairCoin.law) alpha,
    ← distortionRisk_esDistortion (P := FairCoin.law) (X := loss) alpha,
    distortionRisk_eq_sum_layers finTwoEquiv hg hX, sum_range_succ _ 1, sum_range_one,
    enumTail_zero, enumTail_one]
  simp only [distortedCapacity, Finset.coe_univ, Finset.coe_singleton, probReal_univ,
    FairCoin.real_singleton]
  norm_num [lossLayerWidth, orderedLossLevel, finTwoEquiv, loss, esDistortion]

end MathFinLib.Examples.DistortionReinsurance
