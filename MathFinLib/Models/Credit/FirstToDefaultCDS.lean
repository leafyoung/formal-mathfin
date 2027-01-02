/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.Credit.DefaultTime
public import MathFinLib.Probability.Dependence.MarshallOlkin

/-!
# A first-to-default swap with a common shock

Two names default on their own exponential clocks or on a shared exponential clock, whichever
arrives first. The basket swap inherits the Marshall–Olkin first-default survival law. On the
payment grid the buyer receives protection at `t (i + 1)` for a first default in
`(t i, t (i + 1)]` and pays the coupon on survival to that payment date. The supplied law
is used for valuation, with deterministic
discount factors on the grid.

## Main results

* `value_cdsBuyer_marshallOlkin` prices both legs of the basket swap using the basket survival law.
* `value_cdsBuyer_marshallOlkin_eq_zero_iff` gives its unique fair spread on a nonempty grid of
  increasing dates with positive discount factors.

## References

* [A. W. Marshall and I. Olkin, *A multivariate exponential distribution*][MarshallOlkin1967].
* [D. Lando, *Credit Risk Modeling*][Lando2004], chapter 5.

## Tags

first-to-default, credit default swap, common shock, hazard rate, MSC 91G40, JEL G33
-/

@[expose] public section

namespace MathFinLib.Contracts

open MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
  {clock : Fin 3 → Ω → ℝ} {rate : Fin 3 → ℝ}

local notation "basketDefault" =>
  (fun ω ↦ min (min (clock 0 ω) (clock 2 ω)) (min (clock 1 ω) (clock 2 ω)))
local notation "basketSurvival" => survivalFromIntensity (fun _ ↦ rate 0 + rate 1 + rate 2)

private theorem cdf_marshallOlkin_basket (hmeas : ∀ i, Measurable (clock i))
    (hrate : ∀ i, 0 < rate i) (hclock : ∀ i, HasLaw (clock i) (expMeasure (rate i)) Q)
    (hind : iIndepFun clock Q) (u : ℝ≥0) :
    Q.real {ω | basketDefault ω ≤ u} = 1 - basketSurvival u := by
  have hτ : Measurable basketDefault := (hmeas 0).min (hmeas 2) |>.min ((hmeas 1).min (hmeas 2))
  have hcomp : {ω | basketDefault ω ≤ u} = {ω | (u : ℝ) < basketDefault ω}ᶜ := by
    ext ω
    change basketDefault ω ≤ (u : ℝ) ↔ ¬ (u : ℝ) < basketDefault ω
    exact not_lt.symm
  rw [hcomp, probReal_compl_eq_one_sub (measurableSet_lt measurable_const hτ),
    marshallOlkin_firstToDefault_survival hrate hclock hind u.coe_nonneg,
    survivalFromIntensity_const_exp]

/-- The Marshall–Olkin basket uses one copy of the shared hazard in both legs of its grid CDS. -/
theorem value_cdsBuyer_marshallOlkin (hmeas : ∀ i, Measurable (clock i))
    (hrate : ∀ i, 0 < rate i) (hclock : ∀ i, HasLaw (clock i) (expMeasure (rate i)) Q)
    (hind : iIndepFun clock Q) (D : ℝ≥0 → ℝ) (t : ℕ → ℝ≥0) (s R : ℝ) (n : ℕ) :
    (cdsBuyer t s R n).value Q (fun u _ ↦ D u) (defaultIndicator basketDefault) =
      (1 - R) * cdsLossesGrid D basketSurvival t n - s * cdsAnnuityGrid D basketSurvival t n := by
  have hτ : Measurable basketDefault := (hmeas 0).min (hmeas 2) |>.min ((hmeas 1).min (hmeas 2))
  exact value_cdsBuyer hτ (cdf_marshallOlkin_basket hmeas hrate hclock hind) D t s R n

/-- With positive discount factors and increasing dates, the basket annuity is positive and
the buyer's CDS has zero value at exactly the basket par spread. -/
theorem value_cdsBuyer_marshallOlkin_eq_zero_iff (hmeas : ∀ i, Measurable (clock i))
    (hrate : ∀ i, 0 < rate i) (hclock : ∀ i, HasLaw (clock i) (expMeasure (rate i)) Q)
    (hind : iIndepFun clock Q) (D : ℝ≥0 → ℝ) (t : ℕ → ℝ≥0) (s R : ℝ) (n : ℕ)
    (hn : 0 < n) (hD : ∀ i < n, 0 < D (t (i + 1))) (ht : ∀ i < n, t i < t (i + 1)) :
    (cdsBuyer t s R n).value Q (fun u _ ↦ D u) (defaultIndicator basketDefault) = 0 ↔
      s = cdsParSpreadGrid D basketSurvival t R n := by
  have hA : 0 < cdsAnnuityGrid D basketSurvival t n := by
    refine Finset.sum_pos (fun i hi ↦ ?_) (Finset.nonempty_range_iff.mpr hn.ne')
    have hin := Finset.mem_range.mp hi
    exact mul_pos (hD i hin) (mul_pos (sub_pos.mpr (NNReal.coe_lt_coe.mpr (ht i hin)))
      (survivalFromIntensity_pos _ _))
  have hτ : Measurable basketDefault := (hmeas 0).min (hmeas 2) |>.min ((hmeas 1).min (hmeas 2))
  exact value_cdsBuyer_eq_zero_iff hτ (cdf_marshallOlkin_basket hmeas hrate hclock hind)
    D t s R n hA.ne'

end MathFinLib.Contracts
