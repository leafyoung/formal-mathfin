/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Choice.Utility.RandomUtilityConjugacy
public import MathFinLib.Probability.Martingales.OptionalSection

/-!
# Realising optional utility optimisers through trading budgets

An abstract pair of normalized utility domains identifies two optimizers. With an exact
trading budget, optional representatives yield a genuinely financeable primal optimizer,
with dual support and uniqueness on the optional measure.

## Main definitions

* `HasOptionalUtilityOptimum`: an attained financed utility optimum and its matched
  positive optional dual rate, unique on the clock measure, with a saturated budget.

## Main results

* `hasOptionalUtilityOptimum_of_budget`: identify the optimal rates without choosing a horizon.

## References

* [H. N. Chau, A. Cosso, C. Fontana and O. Mostovyi, *Optimal investment with intermediate
  consumption under no unbounded profit with bounded risk*][ChauCossoFontanaMostovyi2017],
  Lemma 3.1.

## Tags

optional utility, financed consumption, primal and dual optimisers, MSC 91G10
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped NNReal Topology

namespace MathFinLib

variable {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}

/-- An almost everywhere nonnegative, optionally a.e. measurable rate has a pointwise
nonnegative optional representative. -/
theorem exists_optional_nonneg_rep
    {μ : @Measure (ℝ≥0 × Ω) (optionalSigmaAlgebra 𝓕)} {f : ℝ≥0 × Ω → ℝ}
    (hf : letI : MeasurableSpace (ℝ≥0 × Ω) := optionalSigmaAlgebra 𝓕
      AEMeasurable f μ) (hf₀ : 0 ≤ᵐ[μ] f) :
    ∃ f₀, IsOptionalProcess 𝓕 (curry f₀) ∧ (∀ z, 0 ≤ f₀ z) ∧ f₀ =ᵐ[μ] f := by
  let : MeasurableSpace (ℝ≥0 × Ω) := optionalSigmaAlgebra 𝓕
  let f₀ z := max (hf.mk f z) 0
  refine ⟨f₀, hf.measurable_mk.max measurable_const, fun _ ↦ le_max_right _ _, ?_⟩
  filter_upwards [hf.ae_eq_mk, hf₀] with z he hz
  change max (hf.mk f z) 0 = f z
  rw [← he]
  exact max_eq_left hz

/-- Actual optimal financing, with the optional dual price rate in the polar of the normalized
primal domain. Both rates are unique on the clock measure. -/
def HasOptionalUtilityOptimum
    (μ : @Measure (ℝ≥0 × Ω) (optionalSigmaAlgebra 𝓕))
    (finances : (ℝ≥0 × Ω → ℝ) → Prop) (x : ℝ)
    (U : (ℝ≥0 × Ω) → ℝ → ℝ) (C : Set (ℝ≥0 × Ω → ℝ)) : Prop :=
  letI : MeasurableSpace (ℝ≥0 × Ω) := optionalSigmaAlgebra 𝓕
  let D := polarL0 μ C
  let u := randomPrimalUtilityValue μ U C
  let v := randomDualUtilityValue μ U D
  let y := deriv (fun a ↦ (u a).toReal) x
  0 < y ∧ u x = (⨅ b ∈ Ioi (0 : ℝ), v b + ((x * b : ℝ) : EReal)) ∧
    u x = v y + ((x * y : ℝ) : EReal) ∧
    ∃ Z ∈ D, IsOptionalProcess 𝓕 (curry Z) ∧ (∀ᵐ z ∂μ, 0 < Z z) ∧
      erealIntegral μ (fun z ↦ utilityConjugate (U z) (y * Z z)) = v y ∧
      (∀ R ∈ D, erealIntegral μ (fun z ↦ utilityConjugate (U z) (y * R z)) = v y → R =ᵐ[μ] Z) ∧
      ∃ c : ℝ≥0 × Ω → ℝ, IsOptionalProcess 𝓕 (curry c) ∧ (∀ z, 0 ≤ c z) ∧
        finances c ∧
        (∀ᵐ z ∂μ, 0 < c z ∧ deriv (U z) (c z) = y * Z z) ∧
        (∫ z, c z * (y * Z z) ∂μ) = x * y ∧
        erealIntegral μ (fun z ↦ extendedUtility (U z) (c z)) = u x ∧
        ∀ f : ℝ≥0 × Ω → ℝ, IsOptionalProcess 𝓕 (curry f) → (∀ z, 0 ≤ f z) →
          finances f →
          erealIntegral μ (fun z ↦ extendedUtility (U z) (f z)) ≤ u x ∧
          (erealIntegral μ (fun z ↦ extendedUtility (U z) (f z)) = u x ↔ f =ᵐ[μ] c)

/-- Transfer the optimizers of an optional dual pair to an actual financeable class using
its exact budget equivalence. The proof is independent of the horizon and market model. -/
theorem hasOptionalUtilityOptimum_of_budget
    {μ : @Measure (ℝ≥0 × Ω) (optionalSigmaAlgebra 𝓕)}
    {finances : (ℝ≥0 × Ω → ℝ) → Prop} {C : Set (ℝ≥0 × Ω → ℝ)}
    {U : (ℝ≥0 × Ω) → ℝ → ℝ} {x : ℝ}
    (hfin : @IsFiniteMeasure _ (optionalSigmaAlgebra 𝓕) μ) (hμ : μ ≠ 0)
    (hU : @IsRandomInadaUtility _ (optionalSigmaAlgebra 𝓕) U) (hx : 0 < x)
    (hCD : letI : MeasurableSpace (ℝ≥0 × Ω) := optionalSigmaAlgebra 𝓕
      IsUtilityDualPair μ C (polarL0 μ C))
    (hu : letI : MeasurableSpace (ℝ≥0 × Ω) := optionalSigmaAlgebra 𝓕
      ∀ a > 0, ⊥ < randomPrimalUtilityValue μ U C a)
    (hv : letI : MeasurableSpace (ℝ≥0 × Ω) := optionalSigmaAlgebra 𝓕
      ∀ b > 0, randomDualUtilityValue μ U (polarL0 μ C) b < ⊤)
    (hbudget : ∀ c : ℝ≥0 × Ω → ℝ, IsOptionalProcess 𝓕 (curry c) → (∀ z, 0 ≤ c z) →
      (finances (fun z ↦ x * c z) ↔ c ∈ C)) :
    HasOptionalUtilityOptimum μ finances x U C := by
  let : MeasurableSpace (ℝ≥0 × Ω) := optionalSigmaAlgebra 𝓕
  let D := polarL0 μ C
  let u := randomPrimalUtilityValue μ U C
  let v := randomDualUtilityValue μ U D
  let y := deriv (fun a ↦ (u a).toReal) x
  let : NeZero μ := ⟨hμ⟩
  let : IsFiniteMeasure μ := hfin
  have hI := hCD.isInadaUtility_randomPrimalUtilityValue hU hu hv
  have hy : 0 < y := hI.deriv_pos hx
  have hgap : u x = v y + ((x * y : ℝ) : EReal) := by
    change _ = randomDualUtilityValue μ U D y + _
    rw [hCD.randomDualUtilityValue_eq_utilityConjugate hU hu hv hy, hI.utilityConjugate_eq hy,
      show inverseMarginal (fun a ↦ (u a).toReal) y = x from hI.inverseMarginal_deriv hx,
      ← EReal.coe_add, sub_add_cancel]
    exact (hCD.coe_toReal_randomPrimalUtilityValue hU hx (hu x hx) (hv 1 one_pos)).symm
  obtain ⟨Z, hZ, hZpos, hZv, hZUnique, g, hg, hgMarg, hgBudget, hgVal, hgUnique⟩ :=
    hCD.exists_randomUtilityOptimisers hU hu hv hx
  obtain ⟨Z₀, hZ₀opt, _, hZe⟩ := exists_optional_nonneg_rep
    (hCD.right_subset hZ).1 (hCD.right_subset hZ).2
  obtain ⟨g₀, hg₀opt, hg₀nonneg, hge⟩ := exists_optional_nonneg_rep
    (hCD.left_subset hg).1 (hCD.left_subset hg).2
  let c : ℝ≥0 × Ω → ℝ := fun z ↦ x * g₀ z
  have hce : c =ᵐ[μ] fun z ↦ x * g z := hge.fun_comp (x * ·)
  have hval : erealIntegral μ (fun z ↦ extendedUtility (U z) (c z)) = u x :=
    (erealIntegral_congr (hce.mono fun z hz ↦ congrArg (extendedUtility (U z)) hz)).trans hgVal
  have hdual : erealIntegral μ (fun z ↦ utilityConjugate (U z) (y * Z₀ z)) = v y :=
    (erealIntegral_congr (hZe.mono fun z hz ↦ congrArg (fun r ↦ utilityConjugate (U z) (y * r)) hz)
      ).trans hZv
  have hg₀m : Measurable g₀ := hg₀opt
  refine ⟨hy, hCD.randomPrimalUtilityValue_eq_iInf hU hu hv hx, hgap, Z₀,
    hCD.isConvexSolidClosed_right.congr_ae hZ hZe, hZ₀opt, ?_, hdual, ?_, c, hg₀m.const_mul x,
    fun z ↦ mul_nonneg hx.le (hg₀nonneg z), ?_, ?_, ?_, hval, ?_⟩
  · filter_upwards [hZe, hZpos] with z he hp
    rwa [he]
  · exact fun R hR hRval ↦ (hZUnique R hR hRval).trans hZe.symm
  · exact (hbudget g₀ hg₀opt hg₀nonneg).2 (hCD.isConvexSolidClosed_left.congr_ae hg hge)
  · filter_upwards [hce, hZe, hgMarg] with z he hZeω hm
    simpa only [he, hZeω] using hm
  · refine (integral_congr_ae ?_).trans hgBudget
    filter_upwards [hce, hZe] with z he hZeω
    rw [he, hZeω]
  · intro f hf hf₀ hfF
    let j : ℝ≥0 × Ω → ℝ := fun z ↦ f z / x
    have hfm : Measurable f := hf
    have hjopt : IsOptionalProcess 𝓕 (curry j) := show Measurable j from hfm.div_const x
    have hjx (z) : x * j z = f z := mul_div_cancel₀ _ hx.ne'
    have hj : j ∈ C := (hbudget j hjopt (fun z ↦ div_nonneg (hf₀ z) hx.le)).1
      (by simpa only [hjx] using hfF)
    have hjVal : erealIntegral μ (fun z ↦ extendedUtility (U z) (x * j z)) ≤ u x :=
      le_iSup₂_of_le j hj le_rfl
    refine ⟨by simpa only [hjx] using hjVal, ?_⟩
    constructor
    · intro he
      have he' : erealIntegral μ (fun z ↦ extendedUtility (U z) (x * j z)) = u x := by
        simpa only [hjx] using he
      filter_upwards [hgUnique j hj he', hce] with z hjg hcEq
      rw [← hjx z, hjg, hcEq]
    · intro he
      exact (erealIntegral_congr
        (he.mono fun z hz ↦ congrArg (extendedUtility (U z)) hz)).trans hval

end MathFinLib
