/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Choice.Utility.RandomInadaUtility
public import MathFinLib.Choice.Utility.UtilityDuality

/-!
# Weak duality for random Inada utility

For a state-dependent utility on a measurable space, the existing polar budgets and extended-real
integral define the primal and dual values. To integrate the Fenchel bound, subtract the integrable
cost from utility first: superadditivity of the extended integral gives the inequality without
assuming that the negative part of the conjugate is integrable. Pointwise Fenchel equality then
integrates to equality with the actual cost. Thus a feasible pair satisfying pointwise equality and
exhausting the budget certifies both optima and equality of the values at the given multipliers.

## Main definitions

* `randomPrimalUtilityValue`, `randomDualUtilityValue`: values on scaled primal and dual sets for a
  state-dependent utility.

## Main results

* `IsRandomInadaUtility.erealIntegral_extendedUtility_le_add`: integrated Fenchel inequality.
* `IsUtilityDualPair.randomPrimalUtilityValue_le_add`: weak duality on a polar pair.
* `IsUtilityDualPair.randomUtilityValues_eq_iff_budget_saturated`: for a feasible Fenchel-equal pair
  in the finite regime, saturation is equivalent to both attainments and equality of the values at
  the stated multipliers. This does not assert the existence of such a pair.

## References

* [O. Mostovyi, *Necessary and sufficient conditions in the problem of optimal investment with
  intermediate consumption*][Mostovyi2015IntermediateConsumption], Theorem 3.2.

## Tags

random utility, optimal consumption, weak duality, polar budget, MSC 91G10, MSC 91B16
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {U : Ω → ℝ → ℝ}
  {C D : Set (Ω → ℝ)} {c Y g h : Ω → ℝ} {x y : ℝ}

/-- The supremum of expected state-dependent utility over consumption rates in `x C`. -/
noncomputable def randomPrimalUtilityValue (μ : Measure Ω) (U : Ω → ℝ → ℝ)
    (C : Set (Ω → ℝ)) (x : ℝ) : EReal :=
  ⨆ g ∈ C, erealIntegral μ (fun ω ↦ extendedUtility (U ω) (x * g ω))

/-- The infimum of expected state-dependent conjugate utility over dual rates in `y D`. -/
noncomputable def randomDualUtilityValue (μ : Measure Ω) (U : Ω → ℝ → ℝ)
    (D : Set (Ω → ℝ)) (y : ℝ) : EReal :=
  ⨅ h ∈ D, erealIntegral μ (fun ω ↦ utilityConjugate (U ω) (y * h ω))

namespace IsRandomInadaUtility

variable (hU : IsRandomInadaUtility U)
include hU

/-- The integrated Fenchel bound with the actual cost, even when a utility or conjugate integral
is infinite. The cost is the only term required to be integrable. -/
theorem erealIntegral_extendedUtility_le_add (hc : AEMeasurable c μ) (hc₀ : 0 ≤ᵐ[μ] c)
    (hi : Integrable (fun ω ↦ c ω * Y ω) μ) :
    erealIntegral μ (fun ω ↦ extendedUtility (U ω) (c ω)) ≤
      erealIntegral μ (fun ω ↦ utilityConjugate (U ω) (Y ω)) +
        ((∫ ω, c ω * Y ω ∂μ : ℝ) : EReal) := by
  rw [← EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _)),
    sub_eq_add_neg, ← EReal.coe_neg, ← integral_neg,
    ← erealIntegral_coe (f := fun ω ↦ -(c ω * Y ω)) hi.neg]
  refine (le_erealIntegral_add (hU.aemeasurable_extendedUtility hc)
    hi.neg.aemeasurable.coe_real_ereal).trans (erealIntegral_mono ?_)
  filter_upwards [hc₀] with ω hω
  simpa only [Pi.neg_apply, EReal.coe_neg, ← sub_eq_add_neg] using
    EReal.sub_le_of_le_add (extendedUtility_le_add hω (Y ω))

/-- With pointwise Fenchel equality, expected utility is expected conjugate utility plus the actual
cost. No integrability of the separate utility terms is needed for this extended-real identity. -/
theorem erealIntegral_extendedUtility_eq_add (hc : AEMeasurable c μ) (hc₀ : 0 ≤ᵐ[μ] c)
    (hY : AEMeasurable Y μ) (hi : Integrable (fun ω ↦ c ω * Y ω) μ)
    (he : ∀ᵐ ω ∂μ, extendedUtility (U ω) (c ω) =
      utilityConjugate (U ω) (Y ω) + ((c ω * Y ω : ℝ) : EReal)) :
    erealIntegral μ (fun ω ↦ extendedUtility (U ω) (c ω)) =
      erealIntegral μ (fun ω ↦ utilityConjugate (U ω) (Y ω)) +
        ((∫ ω, c ω * Y ω ∂μ : ℝ) : EReal) := by
  refine (hU.erealIntegral_extendedUtility_le_add hc hc₀ hi).antisymm ?_
  rw [← erealIntegral_coe hi]
  exact (le_erealIntegral_add (hU.aemeasurable_utilityConjugate hY)
    hi.aemeasurable.coe_real_ereal).trans_eq (erealIntegral_congr (he.mono fun _ h ↦ h.symm))

end IsRandomInadaUtility

namespace IsUtilityDualPair

variable (hCD : IsUtilityDualPair μ C D) (hU : IsRandomInadaUtility U)
include hCD hU

omit hU in
private theorem scaledBudget (hx : 0 < x) (hy : 0 < y) (hg : g ∈ C) (hh : h ∈ D) :
    Integrable (fun ω ↦ (x * g ω) * (y * h ω)) μ ∧
      ∫ ω, (x * g ω) * (y * h ω) ∂μ ≤ x * y := by
  have he (ω : Ω) : x * g ω * (y * h ω) = (x * y) * (g ω * h ω) := by ring
  simp_rw [he]
  rw [integral_const_mul]
  exact ⟨(hCD.integrable_mul hg hh).const_mul _,
    (mul_le_mul_of_nonneg_left (hCD.integral_mul_le_one hg hh) (mul_pos hx hy).le).trans_eq
      (mul_one _)⟩

/-- Weak duality `u(x) ≤ v(y) + x y` for random utility on a polar pair, with no finiteness or
probability-normalisation assumption on the measure. -/
theorem randomPrimalUtilityValue_le_add (hx : 0 < x) (hy : 0 < y) :
    randomPrimalUtilityValue μ U C x ≤
      randomDualUtilityValue μ U D y + ((x * y : ℝ) : EReal) := by
  refine iSup₂_le fun g hg ↦ ?_
  rw [← EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))]
  refine le_iInf₂ fun h hh ↦ ?_
  apply EReal.sub_le_of_le_add
  obtain ⟨hi, hb⟩ := hCD.scaledBudget hx hy hg hh
  have h₀ := (hCD.left_subset hg).2.mono fun ω hw ↦ mul_nonneg hx.le hw
  exact (hU.erealIntegral_extendedUtility_le_add ((hCD.left_subset hg).1.const_mul x) h₀ hi).trans
    (add_le_add_right (EReal.coe_le_coe_iff.2 hb) _)

/-- A primal value above `-∞` at positive capital rules out `-∞` dual values at positive prices,
without a deterministic lower bound for utility in each state. -/
theorem bot_lt_randomDualUtilityValue (hx : 0 < x) (hy : 0 < y)
    (hu : ⊥ < randomPrimalUtilityValue μ U C x) : ⊥ < randomDualUtilityValue μ U D y := by
  refine bot_lt_iff_ne_bot.2 fun hv ↦ hu.not_ge ?_
  simpa only [hv, EReal.bot_add] using hCD.randomPrimalUtilityValue_le_add hU hx hy

/-- A feasible pair satisfying pointwise Fenchel equality attains both values with zero duality
gap if it exhausts the budget. Conversely, in the finite regime zero gap and both attainments force
this pair to exhaust the budget. Finiteness here follows from the primal value being above `-∞`
and the conjugate expectation of the proposed dual rate being below `∞`. -/
theorem randomUtilityValues_eq_iff_budget_saturated (hx : 0 < x) (hy : 0 < y)
    (hg : g ∈ C) (hh : h ∈ D) (hu : ⊥ < randomPrimalUtilityValue μ U C x)
    (ht : erealIntegral μ (fun ω ↦ utilityConjugate (U ω) (y * h ω)) < ⊤)
    (he : ∀ᵐ ω ∂μ, extendedUtility (U ω) (x * g ω) =
      utilityConjugate (U ω) (y * h ω) + ((x * g ω * (y * h ω) : ℝ) : EReal)) :
    (∫ ω, x * g ω * (y * h ω) ∂μ) = x * y ↔
      randomPrimalUtilityValue μ U C x = randomDualUtilityValue μ U D y + ((x * y : ℝ) : EReal) ∧
      erealIntegral μ (fun ω ↦ extendedUtility (U ω) (x * g ω)) =
        randomPrimalUtilityValue μ U C x ∧
      erealIntegral μ (fun ω ↦ utilityConjugate (U ω) (y * h ω)) =
        randomDualUtilityValue μ U D y := by
  let u := randomPrimalUtilityValue μ U C x
  let v := randomDualUtilityValue μ U D y
  let p := erealIntegral μ (fun ω ↦ extendedUtility (U ω) (x * g ω))
  let q := erealIntegral μ (fun ω ↦ utilityConjugate (U ω) (y * h ω))
  let I := ∫ ω, x * g ω * (y * h ω) ∂μ
  change I = x * y ↔ u = v + ((x * y : ℝ) : EReal) ∧ p = u ∧ q = v
  have hp : p ≤ u := le_iSup₂_of_le g hg le_rfl
  have hq : v ≤ q := iInf₂_le h hh
  have hw : u ≤ v + ((x * y : ℝ) : EReal) := hCD.randomPrimalUtilityValue_le_add hU hx hy
  have h₀ := (hCD.left_subset hg).2.mono fun ω hg₀ ↦ mul_nonneg hx.le hg₀
  have hE : p = q + (I : EReal) := hU.erealIntegral_extendedUtility_eq_add
    ((hCD.left_subset hg).1.const_mul x) h₀ ((hCD.right_subset hh).1.const_mul y)
    (hCD.scaledBudget hx hy hg hh).1 he
  constructor
  · intro hs
    rw [hs] at hE
    have hq' : q = v := ((EReal.addLECancellable_coe _).add_le_add_iff_right.1
      (hE.symm.le.trans (hp.trans hw))).antisymm hq
    rw [hq'] at hE
    have hp' := hp.antisymm (hw.trans hE.symm.le)
    exact ⟨hp'.symm.trans hE, hp', hq'⟩
  · rintro ⟨hval, hp', hq'⟩
    have hq₀ : q ≠ ⊥ := ((hCD.bot_lt_randomDualUtilityValue hU hx hy hu).trans_le hq).ne'
    have hsum : q + (I : EReal) = q + ((x * y : ℝ) : EReal) := by
      rw [← hE, hp', hval, hq']
    have hqt : q ≠ ⊤ := ht.ne
    rw [← EReal.coe_toReal hqt hq₀, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_eq_coe_iff] at hsum
    exact add_left_cancel hsum

end IsUtilityDualPair

end MathFinLib
