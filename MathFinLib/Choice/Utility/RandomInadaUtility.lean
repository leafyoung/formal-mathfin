/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Choice.Utility.InadaUtility

import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic

/-!
# Measurability of random Inada utilities

The state space can carry any σ-algebra, including the optional σ-algebra on time and states.
Measurability at fixed positive consumption and the pointwise Inada conditions suffice to evaluate
utility, marginal utility, inverse marginal utility and the conjugate at measurable rates. The
conjugate result also covers zero dual rates, where the value can be infinite. No finiteness of
expected utility or attainment over a budget is asserted.

## Main definitions

* `IsRandomInadaUtility`: pointwise Inada utilities with measurable positive-consumption sections.

## Main results

* `IsRandomInadaUtility.measurable_utility`: evaluation at a measurable positive consumption rate.
* `IsRandomInadaUtility.measurable_deriv`, `IsRandomInadaUtility.measurable_inverseMarginal`:
  evaluation of the marginal or inverse marginal at a measurable positive rate.
* `IsRandomInadaUtility.measurable_utilityConjugate`,
  `IsRandomInadaUtility.aemeasurable_utilityConjugate`: evaluation of the extended-real conjugate.
* `IsRandomInadaUtility.measurable_extendedUtility`: utility including the zero-consumption value.

## References

* [O. Mostovyi, *Necessary and sufficient conditions in the problem of optimal investment with
  intermediate consumption*][Mostovyi2015IntermediateConsumption], §2.

## Tags

random utility, Inada conditions, measurability, optimal consumption, MSC 91G10, MSC 91B16
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory Filter Set
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {U : Ω → ℝ → ℝ}

/-- An Inada utility in each state with a measurable state section at every positive consumption.
The values of `U` at nonpositive consumption are immaterial. -/
structure IsRandomInadaUtility (U : Ω → ℝ → ℝ) : Prop where
  inada : ∀ ω, IsInadaUtility (U ω)
  measurable_eval : ∀ x : ℝ, 0 < x → Measurable fun ω ↦ U ω x

namespace IsRandomInadaUtility

variable (hU : IsRandomInadaUtility U) {c Y : Ω → ℝ} {μ : Measure Ω}
include hU

/-- Utility evaluated at a measurable positive consumption rate is measurable. -/
theorem measurable_utility (hc : Measurable c) (hpos : ∀ ω, 0 < c ω) :
    Measurable (fun ω ↦ U ω (c ω)) := by
  let u (x : Ioi (0 : ℝ)) (ω : Ω) := U ω x
  have hu : Measurable (Function.uncurry u) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun ω ↦ (hU.inada ω).continuousOn.domRestrict) (fun x ↦ hU.measurable_eval x x.2)
  exact hu.comp (hc.subtype_mk (h := hpos) |>.prodMk measurable_id)

/-- The marginal utility at a measurable positive rate is measurable, as a limit of forward
  difference quotients at positive consumption rates. -/
theorem measurable_deriv (hc : Measurable c) (hpos : ∀ ω, 0 < c ω) :
    Measurable (fun ω ↦ deriv (U ω) (c ω)) := by
  let d (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hd (n : ℕ) : 0 < d n := by dsimp [d]; positivity
  refine measurable_of_tendsto_metrizable
    (f := fun n ω ↦ (d n)⁻¹ • (U ω (c ω + d n) - U ω (c ω))) (fun n ↦ ?_) ?_
  · exact ((hU.measurable_utility (hc.add_const _) fun ω ↦ add_pos (hpos ω) (hd n)).sub
      (hU.measurable_utility hc hpos)).const_mul _
  · have ht : Tendsto d atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall hd⟩
    exact tendsto_pi_nhds.2 fun ω ↦
      ((hU.inada ω).differentiableAt (c ω) (hpos ω)).hasDerivAt.tendsto_slope_zero_right.comp ht

/-- The inverse marginal at a measurable positive dual rate is measurable. Its strict sublevel sets
at positive thresholds are comparisons between the dual rate and the marginal at that threshold. -/
theorem measurable_inverseMarginal (hY : Measurable Y) (hpos : ∀ ω, 0 < Y ω) :
    Measurable (fun ω ↦ inverseMarginal (U ω) (Y ω)) := by
  refine measurable_of_Iio fun a ↦ ?_
  by_cases ha : 0 < a
  · have he : (fun ω ↦ inverseMarginal (U ω) (Y ω)) ⁻¹' Iio a =
        {ω | deriv (U ω) a < Y ω} := by
      ext ω
      change inverseMarginal (U ω) (Y ω) < a ↔ deriv (U ω) a < Y ω
      simpa only [(hU.inada ω).deriv_inverseMarginal (hpos ω)] using
        ((hU.inada ω).strictAntiOn_deriv.lt_iff_gt ha
          ((hU.inada ω).inverseMarginal_pos (hpos ω))).symm
    rw [he]
    exact measurableSet_lt (hU.measurable_deriv measurable_const fun _ ↦ ha) hY
  · have he : (fun ω ↦ inverseMarginal (U ω) (Y ω)) ⁻¹' Iio a = ∅ := by
      ext ω
      exact iff_false_intro fun h ↦ ha ((hU.inada ω).inverseMarginal_pos (hpos ω) |>.trans h)
    rw [he]
    exact MeasurableSet.empty

/-- An almost everywhere measurable and positive dual rate gives an almost everywhere measurable
inverse marginal, with no completeness assumption on the state space. -/
theorem aemeasurable_inverseMarginal (hY : AEMeasurable Y μ) (hpos : ∀ᵐ ω ∂μ, 0 < Y ω) :
    AEMeasurable (fun ω ↦ inverseMarginal (U ω) (Y ω)) μ := by
  let Z (ω : Ω) := if 0 < hY.mk Y ω then hY.mk Y ω else 1
  have hZ : Measurable Z := Measurable.ite (measurableSet_lt measurable_const hY.measurable_mk)
    hY.measurable_mk measurable_const
  have hZpos (ω : Ω) : 0 < Z ω := by dsimp [Z]; split_ifs <;> first | assumption | exact one_pos
  refine (hU.measurable_inverseMarginal hZ hZpos).aemeasurable.congr ?_
  filter_upwards [hY.ae_eq_mk, hpos] with ω he hp
  simp [Z, ← he, hp]

/-- The conjugate at any measurable dual rate is measurable. By continuity on positive
consumption, the defining supremum can be taken over positive rationals, including when it is
infinite. -/
theorem measurable_utilityConjugate (hY : Measurable Y) :
    Measurable (fun ω ↦ utilityConjugate (U ω) (Y ω)) := by
  let Q := ((↑) : ℚ → ℝ) ⁻¹' Ioi (0 : ℝ)
  have he (ω : Ω) : utilityConjugate (U ω) (Y ω) =
      ⨆ q : Q, ((U ω (q : ℚ) - (q : ℚ) * Y ω : ℝ) : EReal) := by
    let f (x : ℝ) : EReal := (U ω x - x * Y ω : ℝ)
    have hf : ContinuousOn f (Ioi 0) := continuous_coe_real_ereal.comp_continuousOn
      ((hU.inada ω).continuousOn.sub (continuous_id.mul continuous_const).continuousOn)
    have hd : Ioi (0 : ℝ) ⊆ closure (((↑) : ℚ → ℝ) '' Q) :=
      Rat.denseRange_cast.subset_closure_image_preimage_of_isOpen isOpen_Ioi
    have hs : ((↑) : ℚ → ℝ) '' Q ⊆ Ioi (0 : ℝ) :=
      fun _ ⟨_, hq, heq⟩ ↦ heq ▸ hq
    refine le_antisymm (iSup₂_le fun x hx ↦ ?_) (iSup_le fun q ↦ le_utilityConjugate q.2 (Y ω))
    exact ((hf x hx).mono hs).closure_le (hd hx) continuousWithinAt_const
      (fun _ ⟨q, hq, heq⟩ ↦ heq ▸ le_iSup (fun q : Q ↦ f q.1) ⟨q, hq⟩)
  simp_rw [he]
  exact Measurable.iSup fun q ↦ ((hU.measurable_eval _ q.2).sub (hY.const_mul _)).coe_real_ereal

/-- The conjugate can be evaluated at an almost everywhere measurable dual rate, including one
which vanishes on a set of positive measure. -/
theorem aemeasurable_utilityConjugate (hY : AEMeasurable Y μ) :
    AEMeasurable (fun ω ↦ utilityConjugate (U ω) (Y ω)) μ :=
  (hU.measurable_utilityConjugate hY.measurable_mk).aemeasurable.congr
    (hY.ae_eq_mk.mono fun ω he ↦ congrArg (utilityConjugate (U ω)) he.symm)

/-- The extended utility at a measurable consumption rate is measurable, even when consumption
vanishes and utility at zero is `-∞`. -/
theorem measurable_extendedUtility (hc : Measurable c) :
    Measurable (fun ω ↦ extendedUtility (U ω) (c ω)) := by
  have hz (ω : Ω) : (⨅ x ∈ Ioi (0 : ℝ), (U ω x : EReal)) =
      ⨅ q : {q : ℚ | 0 < (q : ℝ)}, (U ω (q : ℚ) : EReal) := by
    refine le_antisymm (le_iInf fun q ↦ iInf₂_le ((q : ℚ) : ℝ) q.2) (le_iInf₂ fun x hx ↦ ?_)
    obtain ⟨q, hq, hqx⟩ := exists_rat_btwn (show 0 < x from hx)
    exact (iInf_le (fun q : {q : ℚ | 0 < (q : ℝ)} ↦ (U ω (q : ℚ) : EReal)) ⟨q, hq⟩).trans
      (EReal.coe_le_coe_iff.2 ((hU.inada ω).strictMonoOn.monotoneOn hq hx hqx.le))
  let c' (ω : Ω) := if 0 < c ω then c ω else 1
  have hp : MeasurableSet {ω | 0 < c ω} := measurableSet_lt measurable_const hc
  have hc' : Measurable c' := Measurable.ite hp hc measurable_const
  have hpos (ω : Ω) : 0 < c' ω := by dsimp [c']; split_ifs <;> first | assumption | exact one_pos
  have he (ω : Ω) : extendedUtility (U ω) (c ω) =
      if 0 < c ω then (U ω (c' ω) : EReal) else
        if c ω = 0 then ⨅ q : {q : ℚ | 0 < (q : ℝ)}, (U ω (q : ℚ) : EReal) else ⊥ := by
    rw [extendedUtility, hz]
    by_cases h : 0 < c ω <;> simp [c', h]
  simp_rw [he]
  exact Measurable.ite hp (hU.measurable_utility hc' hpos).coe_real_ereal
    (Measurable.ite (measurableSet_eq_fun hc measurable_const)
      (Measurable.iInf fun q ↦ (hU.measurable_eval _ q.2).coe_real_ereal) measurable_const)

/-- Extended utility preserves almost everywhere measurability of the consumption rate. -/
theorem aemeasurable_extendedUtility (hc : AEMeasurable c μ) :
    AEMeasurable (fun ω ↦ extendedUtility (U ω) (c ω)) μ :=
  (hU.measurable_extendedUtility hc.measurable_mk).aemeasurable.congr
    (hc.ae_eq_mk.mono fun ω he ↦ congrArg (extendedUtility (U ω)) he.symm)

end IsRandomInadaUtility

end MathFinLib
