/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.DynamicValue
public import MathFinLib.Probability.Martingales.StoppingRule

/-!
# Cashflows elected on an adapted finite schedule

A rule can elect a branch whose payments continue after the election. The selector is known
at the date of the selected branch, not necessarily before that date. Conditional cum-dividend
marks can replace realized cashflows inside the time-zero expectation. The cutoff includes
an exercise-date settlement and excludes payments that have already been made.

## Main definitions

* `Market.cashflowChoiceValuesAt`: the values attained by informed elections between two streams.

## Main results

* `Market.valueOf_electedCashflows_eq_integral_cumDividendPriceAt`: finite adapted elections.
* `Market.valueOf_stoppingRule_cashflows_eq_integral_cumDividendPriceAt`: the same identity for
  a stopping rule valued on an injective finite schedule.
* `Market.isGreatest_cashflowChoiceAt`: the holder attains the value of the better conditional
  mark by making the choice on the information available at the exercise date.

## References

* [S. E. Shreve, *Stochastic Calculus for Finance I*][ShreveSCFI], Chapters 4 and 6.

## Tags

cashflow election, compound option, Bermudan exercise, conditional valuation, MSC 91G20
-/

@[expose] public section

open MeasureTheory Set MathFinLib.Contracts
open scoped NNReal BigOperators

namespace MathFinLib.Market

variable {ι Ω C J : Type*} {m : MeasurableSpace Ω} [HasCashflows ι C]
  {Q : Measure Ω} [IsFiniteMeasure Q] (M : Market ι Ω)

/-- Replacing each selected branch's at-and-after cashflows by its conditional mark preserves
value. The selection event for a branch must be known at that branch's election date. -/
theorem valueOf_electedCashflows_eq_integral_cumDividendPriceAt [Fintype J]
    (date : J → ℝ≥0) (claim : J → C) (choose : Ω → J)
    (hchoose : ∀ j, MeasurableSet[M.𝓕 (date j)] {ω | choose ω = j})
    (hclaim : ∀ j, Integrable (M.cumDividendPV (date j) (claim j)) Q) :
    HasCashflows.valueOf Q (fun u ω ↦ if date (choose ω) ≤ u then M.deflator u ω else 0)
      M.asset (claim ∘ choose) =
      ∫ ω, M.deflator (date (choose ω)) ω *
        M.cumDividendPriceAt Q (date (choose ω)) (claim (choose ω)) ω ∂Q := by
  classical
  let A (j : J) : Set Ω := {ω | choose ω = j}
  let f (j : J) := M.cumDividendPV (date j) (claim j)
  let g (j : J) := Q[f j | M.𝓕 (date j)]
  have hm (j : J) : MeasurableSet (A j) := M.𝓕.le _ _ (hchoose j)
  have hsum (u : J → Ω → ℝ) (hu : ∀ j, Integrable (u j) Q) :
      (∫ ω, u (choose ω) ω ∂Q) = ∑ j, ∫ ω in A j, u j ω ∂Q := by
    have hsplit : (fun ω ↦ u (choose ω) ω) = ∑ j, (A j).indicator (u j) := by
      funext ω
      rw [Finset.sum_apply]
      calc
        u (choose ω) ω = (A (choose ω)).indicator (u (choose ω)) ω :=
          (indicator_of_mem (s := A (choose ω)) rfl _).symm
        _ = _ := (Finset.sum_eq_single (choose ω) (fun j _ hj ↦
          indicator_of_notMem (s := A j) (Ne.symm hj) _) (by simp)).symm
    have hpoint : (fun ω ↦ u (choose ω) ω) = fun ω ↦ ∑ j, (A j).indicator (u j) ω := by
      simp only [hsplit, ← Finset.sum_apply]
    rw [hpoint, integral_finsetSum _ (fun j _ ↦ (hu j).indicator (hm j))]
    exact Finset.sum_congr rfl fun j _ ↦ integral_indicator (hm j)
  calc
    _ = ∫ ω, f (choose ω) ω ∂Q := by
      exact integral_congr_ae (.of_forall fun ω ↦
        (M.cumDividendPV_eq_pathPV (date (choose ω)) (claim (choose ω)) ω).symm)
    _ = ∑ j, ∫ ω in A j, f j ω ∂Q := hsum f hclaim
    _ = ∑ j, ∫ ω in A j, g j ω ∂Q := by
      exact Finset.sum_congr rfl fun j _ ↦
        (setIntegral_condExp (M.𝓕.le _) (hclaim j) (hchoose j)).symm
    _ = ∫ ω, g (choose ω) ω ∂Q := (hsum g fun _ ↦ integrable_condExp).symm
    _ = _ := integral_congr_ae (.of_forall fun ω ↦
      (congrFun (M.deflator_mul_cumDividendPriceAt (Q := Q) (c := claim (choose ω))
        (date (choose ω))) ω).symm)

/-- On an injective finite date grid the index of an exercised branch is known at its date.
Thus a stopping rule can be valued using the conditional marks of the remaining claims. -/
theorem valueOf_stoppingRule_cashflows_eq_integral_cumDividendPriceAt [Fintype J]
    {T : ℝ≥0} (θ : StoppingRule M.𝓕 T) (date : J → ℝ≥0) (hdate : Function.Injective date)
    (claim : J → C) (choose : Ω → J) (hθ : ∀ ω, θ.time ω = date (choose ω))
    (hclaim : ∀ j, Integrable (M.cumDividendPV (date j) (claim j)) Q) :
    HasCashflows.valueOf Q (fun u ω ↦ if θ.time ω ≤ u then M.deflator u ω else 0)
      M.asset (claim ∘ choose) =
      ∫ ω, M.deflator (θ.time ω) ω *
        M.cumDividendPriceAt Q (θ.time ω) (claim (choose ω)) ω ∂Q := by
  simp only [hθ]
  refine M.valueOf_electedCashflows_eq_integral_cumDividendPriceAt date claim choose
    (fun j ↦ ?_) hclaim
  have hE : {ω | choose ω = j} = {ω | (θ.time ω : WithTop ℝ≥0) = (date j : WithTop ℝ≥0)} := by
    ext ω
    simp only [mem_ofPred_eq, hθ, WithTop.coe_inj, hdate.eq_iff]
  rw [hE]
  exact θ.stopping.measurableSet_eq _

open Classical in
/-- The values of two alternative streams, with an election at `t` based only on its information.
Both streams are interpreted from `t` onward and all dates before `t` are excluded. -/
noncomputable def cashflowChoiceValuesAt (Q : Measure Ω) (t : ℝ≥0) (a b : C) : Set ℝ :=
  (fun E : Set Ω ↦ HasCashflows.valueOf Q (fun u ω ↦ if t ≤ u then M.deflator u ω else 0)
    M.asset (E.piecewise (fun _ ↦ a) fun _ ↦ b)) '' {E | MeasurableSet[M.𝓕 t] E}

/-- Choosing one of two payment streams at `t` is worth the expected larger deflated
conditional mark. The optimum is attained by choosing the first stream where it is worth at
least the second. The election does not change any payments made before `t`. -/
theorem isGreatest_cashflowChoiceAt (t : ℝ≥0) (a b : C)
    (ha : Integrable (M.cumDividendPV t a) Q) (hb : Integrable (M.cumDividendPV t b) Q) :
    IsGreatest (M.cashflowChoiceValuesAt Q t a b)
      (∫ ω, max (M.deflator t ω * M.cumDividendPriceAt Q t a ω)
        (M.deflator t ω * M.cumDividendPriceAt Q t b ω) ∂Q) := by
  classical
  unfold cashflowChoiceValuesAt
  let f := Q[M.cumDividendPV t a | M.𝓕 t]
  let g := Q[M.cumDividendPV t b | M.𝓕 t]
  simp only [show ∀ ω, M.deflator t ω * M.cumDividendPriceAt Q t a ω = f ω from
    congrFun (M.deflator_mul_cumDividendPriceAt t),
    show ∀ ω, M.deflator t ω * M.cumDividendPriceAt Q t b ω = g ω from
      congrFun (M.deflator_mul_cumDividendPriceAt t)]
  have he (E : Set Ω) (hE : MeasurableSet[M.𝓕 t] E) :
      HasCashflows.valueOf Q (fun u ω ↦ if t ≤ u then M.deflator u ω else 0) M.asset
        (E.piecewise (fun _ ↦ a) fun _ ↦ b) = ∫ ω, E.piecewise f g ω ∂Q := by
    let rule (ω : Ω) : Bool := if ω ∈ E then true else false
    let claim (b' : Bool) : C := if b' then a else b
    have hr (j : Bool) : MeasurableSet[M.𝓕 t] {ω | rule ω = j} := by
      cases j
      · simpa [rule, Set.compl_def] using hE.compl
      · simpa [rule] using hE
    have hC (j : Bool) : Integrable (M.cumDividendPV t (claim j)) Q := by
      cases j
      · simpa [claim] using hb
      · simpa [claim] using ha
    have hc : claim ∘ rule = E.piecewise (fun _ ↦ a) fun _ ↦ b := by
      funext ω
      by_cases hω : ω ∈ E <;> simp [claim, rule, piecewise, hω]
    rw [← hc, M.valueOf_electedCashflows_eq_integral_cumDividendPriceAt
      (fun _ : Bool ↦ t) claim rule hr hC]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    by_cases hω : ω ∈ E
    · simpa [f, rule, claim, piecewise, hω] using
        congrFun (M.deflator_mul_cumDividendPriceAt (Q := Q) (c := a) t) ω
    · simpa [g, rule, claim, piecewise, hω] using
        congrFun (M.deflator_mul_cumDividendPriceAt (Q := Q) (c := b) t) ω
  let E : Set Ω := {ω | g ω ≤ f ω}
  have hE : MeasurableSet[M.𝓕 t] E :=
    measurableSet_le stronglyMeasurable_condExp.measurable stronglyMeasurable_condExp.measurable
  have hmax : (∫ ω, E.piecewise f g ω ∂Q) = ∫ ω, max (f ω) (g ω) ∂Q := by
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    by_cases hω : g ω ≤ f ω
    · simp [E, piecewise, hω]
    · simp [E, piecewise, hω, max_eq_right (le_of_not_ge hω)]
  refine ⟨⟨E, hE, (he E hE).trans hmax⟩, ?_⟩
  rintro _ ⟨D, hD, rfl⟩
  refine (le_of_eq (he D hD)).trans ?_
  have hf : Integrable f Q := integrable_condExp
  have hg : Integrable g Q := integrable_condExp
  refine integral_mono
    (Integrable.piecewise (M.𝓕.le _ _ hD).nullMeasurableSet hf.integrableOn hg.integrableOn)
    (hf.sup hg) fun ω ↦ ?_
  by_cases hω : ω ∈ D <;> simp [piecewise, hω]

end MathFinLib.Market
