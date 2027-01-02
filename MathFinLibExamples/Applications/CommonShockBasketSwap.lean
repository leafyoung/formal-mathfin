/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# A one-payment first-to-default basket swap

The two idiosyncratic shocks and the shared shock are independent unit-rate exponential clocks.
Each name has individual hazard two. The basket has hazard three, since one shared event can
trigger both defaults. Two independent rate-two names have the same marginal laws and a basket
hazard of four. Cash is undiscounted, recovery is zero and the only payment date is one.

## Main definitions

* `law` is the product law of the three unit-rate exponential clocks.
* `independentLaw` is the product law of two rate-two exponential default times.
* `dates` gives the zero and one dates of the contract.

## Main results

* `fairRate` computes the unique spread that makes the protection buyer's contract worth zero.
* `matchedNameLaws` identifies the marginal default laws of the two baskets.
* `independentFairRate` values the same contract in the independent basket at `exp 4 - 1`.
* `fairRate_lt_independent` compares the two par spreads.

## References

* [A. W. Marshall and I. Olkin, *A multivariate exponential distribution*][MarshallOlkin1967].
* [D. Lando, *Credit Risk Modeling*][Lando2004], chapter 5.

## Tags

basket default swap, common shock, par spread, MSC 91G40, JEL G33
-/

@[expose] public section

namespace MathFinLib.Examples.CommonShockBasketSwap

open MeasureTheory ProbabilityTheory Contracts
open scoped NNReal ENNReal

private theorem productExpClocks {n : ℕ} {r : ℝ} (hr : 0 < r) :
    (∀ i : Fin n, HasLaw (fun ω : Fin n → ℝ ↦ ω i) (expMeasure r)
      (Measure.pi fun _ : Fin n ↦ expMeasure r)) ∧
    iIndepFun (fun (i : Fin n) (ω : Fin n → ℝ) ↦ ω i)
      (Measure.pi fun _ : Fin n ↦ expMeasure r) := by
  have hprob : ∀ _ : Fin n, IsProbabilityMeasure (expMeasure r) := fun _ ↦
    isProbabilityMeasure_expMeasure hr
  exact ⟨fun i ↦ (@measurePreserving_eval _ _ _ _ (fun _ : Fin n ↦ expMeasure r) hprob i).hasLaw,
    @iIndepFun_pi _ _ _ _ (fun _ : Fin n ↦ expMeasure r) hprob _ _
      (fun _ : Fin n ↦ id) (fun _ ↦ aemeasurable_id)⟩

/-- The product law of the three shock clocks. -/
noncomputable def law : Measure (Fin 3 → ℝ) :=
  Measure.pi (fun _ : Fin 3 ↦ expMeasure 1)

instance : IsProbabilityMeasure law := by
  have : ∀ _ : Fin 3, IsProbabilityMeasure (expMeasure 1) := fun _ ↦
    isProbabilityMeasure_expMeasure one_pos
  unfold law
  infer_instance

/-- The product law of independent default times with rate two for each name. -/
noncomputable def independentLaw : Measure (Fin 2 → ℝ) :=
  Measure.pi (fun _ : Fin 2 ↦ expMeasure 2)

instance : IsProbabilityMeasure independentLaw := by
  have : ∀ _ : Fin 2, IsProbabilityMeasure (expMeasure 2) := fun _ ↦
    isProbabilityMeasure_expMeasure (by norm_num)
  unfold independentLaw
  infer_instance

/-- The dates zero and one are used by the one-payment buyer's contract. -/
def dates (n : ℕ) : ℝ≥0 := n

local notation "sharedDefault" =>
  (fun ω : Fin 3 → ℝ ↦ min (min (ω 0) (ω 2)) (min (ω 1) (ω 2)))
local notation "independentDefault" => (fun ω : Fin 2 → ℝ ↦ min (ω 0) (ω 1))

private theorem gridSpread_eq (r : ℝ) :
    cdsParSpreadGrid (fun _ ↦ 1) (survivalFromIntensity fun _ ↦ r) dates 0 1 =
      Real.exp r - 1 := by
  norm_num [cdsParSpreadGrid, cdsLossesGrid, cdsAnnuityGrid, dates,
    survivalFromIntensity_const_exp, Finset.sum_range_one]
  rw [Real.exp_neg]
  field_simp [Real.exp_ne_zero]

/-- The one-period, zero-recovery buyer's contract has par spread `exp 3 - 1`. -/
theorem fairRate (s : ℝ) :
    (cdsBuyer dates s 0 1).value law (fun _ _ ↦ 1) (defaultIndicator sharedDefault)
        = 0 ↔ s = Real.exp 3 - 1 := by
  obtain ⟨hclock, hind⟩ := productExpClocks (n := 3) (r := 1) one_pos
  rw [value_cdsBuyer_marshallOlkin_eq_zero_iff (Q := law) (rate := fun _ ↦ 1)
    (fun i ↦ measurable_pi_apply i) (fun _ ↦ one_pos) hclock hind _ _ _ _ _
    Nat.zero_lt_one (fun _ _ ↦ one_pos) (fun i _ ↦ by
      simpa only [dates, Nat.cast_lt] using Nat.lt_succ_self i), gridSpread_eq]
  norm_num

/-- Each name's default time has the same law under shared shocks and under independence. -/
theorem matchedNameLaws (i : Fin 2) :
    Measure.map (fun ω : Fin 3 → ℝ ↦ min (ω i.castSucc) (ω 2)) law =
      Measure.map (fun ω : Fin 2 → ℝ ↦ ω i) independentLaw := by
  obtain ⟨hclock, hind⟩ := productExpClocks (n := 3) (r := 1) one_pos
  have hi : i.castSucc ≠ (2 : Fin 3) := by
    intro h
    exact (Nat.ne_of_lt i.isLt) (congrArg Fin.val h)
  have hs := hasLaw_min_expMeasure (P := law) (rate := fun _ ↦ 1)
    (fun _ ↦ one_pos) hclock hind hi
  calc
    _ = expMeasure 2 := by simpa only [show (1 : ℝ) + 1 = 2 by norm_num] using hs.map_eq
    _ = _ := ((productExpClocks (n := 2) (r := 2) (by norm_num)).1 i).map_eq.symm

private theorem independentDefault_measurable : Measurable independentDefault :=
  (measurable_pi_apply 0).min (measurable_pi_apply 1)

private theorem independentDefault_cdf (u : ℝ≥0) :
    independentLaw.real {ω | independentDefault ω ≤ u} =
      1 - survivalFromIntensity (fun _ ↦ 4) u := by
  obtain ⟨hclock, hind⟩ := productExpClocks (n := 2) (r := 2) (by norm_num)
  have h := firstToDefault_survival (μ := independentLaw) (rates := fun _ : Fin 2 ↦ 2)
    (τ := fun i ω ↦ ω i) (fun _ ↦ by norm_num) (fun i ↦ (hclock i).map_eq) hind
    (fun i ↦ measurable_pi_apply i) (by decide) u.coe_nonneg
  have hmin : {ω | (u : ℝ) < independentDefault ω} =
      {ω | (u : ℝ) < Finset.univ.inf' ⟨(0 : Fin 2), Finset.mem_univ _⟩
        (fun i : Fin 2 ↦ ω i)} := by
    rw [setOf_lt_inf'_eq_iInter_preimage (τ := fun i (ω : Fin 2 → ℝ) ↦ ω i)
      (by decide : 0 < 2) (u : ℝ)]
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_Ioi,
      lt_min_iff, Fin.forall_fin_two]
  have hsurv : independentLaw {ω | (u : ℝ) < independentDefault ω} =
      ENNReal.ofReal (survivalFromIntensity (fun _ ↦ 4) u) := by
    rw [hmin]
    simpa only [Fin.sum_univ_two, show (2 : ℝ) + 2 = 4 by norm_num,
      survivalFromIntensity_const_eq_survivalProbability] using h
  have hcomp : {ω | independentDefault ω ≤ u} = {ω | (u : ℝ) < independentDefault ω}ᶜ := by
    ext ω
    change independentDefault ω ≤ (u : ℝ) ↔ ¬(u : ℝ) < independentDefault ω
    exact not_lt.symm
  rw [hcomp, probReal_compl_eq_one_sub (measurableSet_lt measurable_const
    independentDefault_measurable), measureReal_def, hsurv,
    ENNReal.toReal_ofReal (survivalFromIntensity_pos _ _).le]

/-- The same buyer's contract has par spread `exp 4 - 1` under independence. -/
theorem independentFairRate (s : ℝ) :
    (cdsBuyer dates s 0 1).value independentLaw (fun _ _ ↦ 1)
      (defaultIndicator independentDefault) = 0 ↔ s = Real.exp 4 - 1 := by
  have hA : cdsAnnuityGrid (fun _ ↦ 1) (survivalFromIntensity fun _ ↦ 4) dates 1 ≠ 0 := by
    simpa [cdsAnnuityGrid, dates, Finset.sum_range_one] using
      (survivalFromIntensity_pos (fun _ ↦ 4) 1).ne'
  rw [value_cdsBuyer_eq_zero_iff independentDefault_measurable independentDefault_cdf
    _ _ _ _ _ hA, gridSpread_eq]

/-- With the same default law for each name, the shared-shock basket has a lower par spread. -/
theorem fairRate_lt_independent {s₁ s₂ : ℝ}
    (h₁ : (cdsBuyer dates s₁ 0 1).value law (fun _ _ ↦ 1) (defaultIndicator sharedDefault) = 0)
    (h₂ : (cdsBuyer dates s₂ 0 1).value independentLaw (fun _ _ ↦ 1)
      (defaultIndicator independentDefault) = 0) : s₁ < s₂ := by
  rw [(fairRate s₁).1 h₁, (independentFairRate s₂).1 h₂]
  exact sub_lt_sub_right (Real.exp_lt_exp.mpr (by norm_num)) _

end MathFinLib.Examples.CommonShockBasketSwap
