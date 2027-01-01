/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.FTAP.NondominatedBellman
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Probability.Kernel.Composition.WithDensity

/-!
# Mixtures of two-step nondominated pricing laws

The weights of the conditional mixture are the Radon–Nikodym derivatives of the weighted initial
laws with respect to their sum. A branch contributes conditional integrability, centering, and a
prior witness only where its weight is nonzero. Directedness provides a common prior for the active
branches. To choose a dominating Markov kernel under the initial reference law, require fibrewise
domination on the support of the pricing marginal's density and allow any admissible prior off it.

## Main results

* `MeasureTheory.Measure.isProbabilityMeasure_smul_add`: probability normalization of a mixture.
* `MeasureTheory.Measure.exists_markovKernel_compProd_add`: a Markov kernel for the sum of two
  products, with conditional weights given by the marginal densities.
* `Nondominated.exists_twoStepPricingMeasures_smul_add`: a two-law mixture is a two-step pricing
  law with a single allowed dominating product.
* `Nondominated.convex_twoStepPricingMeasures`: convexity of the two-step pricing laws as measures.

## References

* [B. Bouchard and M. Nutz, *Arbitrage and duality in nondominated discrete-time
  models*][BouchardNutz2015], §4.

## Tags

nondominated priors, calibrated products, Radon–Nikodym derivative, MSC 91G20, JEL G13
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace MathFinLib.Nondominated

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]

/-- A nonnegative measure mixture with weights adding to one is a probability measure. -/
theorem _root_.MeasureTheory.Measure.isProbabilityMeasure_smul_add {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {a b : ℝ≥0∞} (hab : a + b = 1) :
    IsProbabilityMeasure (a • μ + b • ν) :=
  ⟨by simpa only [_root_.add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one] using hab⟩

private theorem pricingMeasures_smul_add {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {priors : Set (ProbabilityMeasure X)} {Y : X → F} {Q₁ Q₂ : ProbabilityMeasure X}
    {a b : ℝ≥0∞} (hab : a + b = 1)
    (hdir : DirectedOn (fun P R : ProbabilityMeasure X ↦ (P : Measure X) ≪ (R : Measure X)) priors)
    (h₁ : a ≠ 0 → Q₁ ∈ pricingMeasures priors Y) (h₂ : b ≠ 0 → Q₂ ∈ pricingMeasures priors Y) :
    (⟨a • (Q₁ : Measure X) + b • (Q₂ : Measure X), Measure.isProbabilityMeasure_smul_add hab⟩ :
      ProbabilityMeasure X) ∈ pricingMeasures priors Y := by
  let Q : ProbabilityMeasure X :=
    ⟨_, Measure.isProbabilityMeasure_smul_add (μ := Q₁) (ν := Q₂) hab⟩
  change Q ∈ pricingMeasures priors Y
  by_cases ha : a = 0
  · have hb : b = 1 := by simpa only [ha, zero_add] using hab
    have hQ : Q = Q₂ := ProbabilityMeasure.toMeasure_injective (by simp [Q, ha, hb])
    rw [hQ]
    exact h₂ (by simp [hb])
  by_cases hb : b = 0
  · have ha' : a = 1 := by simpa only [hb, add_zero] using hab
    have hQ : Q = Q₁ := ProbabilityMeasure.toMeasure_injective (by simp [Q, ha', hb])
    rw [hQ]
    exact h₁ ha
  have hfin : a < ∞ ∧ b < ∞ := ENNReal.add_lt_top.mp (by rw [hab]; exact ENNReal.one_lt_top)
  obtain ⟨hI₁, hz₁, P₁, hP₁, hQ₁P₁⟩ := h₁ ha
  obtain ⟨hI₂, hz₂, P₂, hP₂, hQ₂P₂⟩ := h₂ hb
  obtain ⟨P, hP, hP₁P, hP₂P⟩ := hdir P₁ hP₁ P₂ hP₂
  have hI₁' := hI₁.smul_measure hfin.1.ne
  have hI₂' := hI₂.smul_measure hfin.2.ne
  refine ⟨hI₁'.add_measure hI₂', ?_, P, hP,
    ((hQ₁P₁.trans hP₁P).smul_left a).add_left ((hQ₂P₂.trans hP₂P).smul_left b)⟩
  change (∫ x, Y x ∂(a • (Q₁ : Measure X) + b • (Q₂ : Measure X))) = 0
  rw [integral_add_measure hI₁' hI₂', integral_smul_measure, integral_smul_measure, hz₁, hz₂]
  simp

/-- A sum of two finite products with Markov kernels is a product of the sum of their
marginals with a Markov kernel. The conditional weights are the two densities with respect
to the sum of the marginals. -/
theorem _root_.MeasureTheory.Measure.exists_markovKernel_compProd_add
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (κ η : Kernel X Ω) [IsMarkovKernel κ] [IsMarkovKernel η] :
    ∃ (τ : Kernel X Ω) (_ : IsMarkovKernel τ),
      (μ + ν) ⊗ₘ τ = μ ⊗ₘ κ + ν ⊗ₘ η ∧
      ∀ᵐ x ∂(μ + ν), μ.rnDeriv (μ + ν) x + ν.rnDeriv (μ + ν) x = 1 ∧
        τ x = μ.rnDeriv (μ + ν) x • κ x + ν.rnDeriv (μ + ν) x • η x := by
  classical
  let ρ := μ + ν
  let u := μ.rnDeriv ρ
  let v := ν.rnDeriv ρ
  have hu : Measurable u := Measure.measurable_rnDeriv _ _
  have hv : Measurable v := Measure.measurable_rnDeriv _ _
  have hsum : ∀ᵐ x ∂ρ, u x + v x = 1 := by
    filter_upwards [Measure.rnDeriv_add μ ν ρ, Measure.rnDeriv_self ρ] with x h₁ h₂
    exact h₁.symm.trans h₂
  let A := {x | u x + v x = 1}
  have hA : MeasurableSet A := measurableSet_eq_fun (hu.add hv) measurable_const
  let w := A.piecewise u (fun _ ↦ 1)
  let z := A.piecewise v (fun _ ↦ 0)
  have hw : Measurable w := Measurable.piecewise hA hu measurable_const
  have hz : Measurable z := Measurable.piecewise hA hv measurable_const
  have hwz (x : X) : w x + z x = 1 := by
    by_cases hx : x ∈ A
    · have he : u x + v x = 1 := hx
      simpa only [w, z, Set.piecewise_eq_of_mem A _ _ hx] using he
    · simp [w, z, hx]
  have hw' : Measurable (Function.uncurry (fun (x : X) (_ : Ω) ↦ w x)) := hw.comp measurable_fst
  have hz' : Measurable (Function.uncurry (fun (x : X) (_ : Ω) ↦ z x)) := hz.comp measurable_fst
  let : IsFiniteKernel (κ.withDensity (fun x _ ↦ w x)) :=
    Kernel.isFiniteKernel_withDensity_of_bounded κ ENNReal.one_ne_top (fun x _ ↦
      (show w x ≤ w x + z x from le_self_add).trans_eq (hwz x))
  let : IsFiniteKernel (η.withDensity (fun x _ ↦ z x)) :=
    Kernel.isFiniteKernel_withDensity_of_bounded η ENNReal.one_ne_top (fun x _ ↦
      (show z x ≤ w x + z x from le_add_self).trans_eq (hwz x))
  let τ := κ.withDensity (fun x _ ↦ w x) + η.withDensity (fun x _ ↦ z x)
  have hτ (x : X) : τ x = w x • κ x + z x • η x := by
    change κ.withDensity (fun y _ ↦ w y) x + η.withDensity (fun y _ ↦ z y) x = _
    simp only [Kernel.withDensity_apply _ hw', Kernel.withDensity_apply _ hz', withDensity_const]
  letI : IsMarkovKernel τ := ⟨fun x ↦ by
    rw [hτ]
    exact Measure.isProbabilityMeasure_smul_add (hwz x)⟩
  have hw_eq : w =ᵐ[ρ] u := hsum.mono fun x hx ↦ Set.piecewise_eq_of_mem A _ _ hx
  have hz_eq : z =ᵐ[ρ] v := hsum.mono fun x hx ↦ Set.piecewise_eq_of_mem A _ _ hx
  have hμ : ρ.withDensity w = μ := (withDensity_congr_ae hw_eq).trans
    (Measure.withDensity_rnDeriv_eq μ ρ (Measure.le_add_right le_rfl).absolutelyContinuous)
  have hν : ρ.withDensity z = ν := (withDensity_congr_ae hz_eq).trans
    (Measure.withDensity_rnDeriv_eq ν ρ (Measure.le_add_left le_rfl).absolutelyContinuous)
  refine ⟨τ, inferInstance, ?_, ?_⟩
  · change ρ ⊗ₘ (κ.withDensity (fun x _ ↦ w x) + η.withDensity (fun x _ ↦ z x)) = _
    rw [Measure.compProd_add_right, Measure.compProd_withDensity hw',
      Measure.compProd_withDensity hz', ← Measure.withDensity_compProd hw,
      ← Measure.withDensity_compProd hz, hμ, hν]
  · filter_upwards [hsum, hw_eq, hz_eq] with x hs hwx hzx
    exact ⟨hs, by rw [hτ, hwx, hzx]⟩

variable [StandardBorelSpace Ω] [Nonempty Ω]
  {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  {priors : Set (ProbabilityMeasure X)} {𝒟 : Set (X × ProbabilityMeasure Ω)}
  {Y₀ : X → F} {Y₁ : X × Ω → G}

/-- The mixture of two calibrated product laws is a calibrated product dominated by a single
allowed product. Only the active branches of the conditional mixture must be calibrated at a
history. No joint integrability of the second increment is required. -/
theorem exists_twoStepPricingMeasures_smul_add
    (hD : IsMeasurableAnalytic 𝒟)
    (hdir₀ : DirectedOn (fun P R : ProbabilityMeasure X ↦ (P : Measure X) ≪ (R : Measure X)) priors)
    (hne₁ : ∀ x, ({R | (x, R) ∈ 𝒟} : Set (ProbabilityMeasure Ω)).Nonempty)
    (hdir₁ : ∀ x, DirectedOn (fun P R : ProbabilityMeasure Ω ↦ (P : Measure Ω) ≪ (R : Measure Ω))
      {R | (x, R) ∈ 𝒟})
    {S₁ S₂ : ProbabilityMeasure (X × Ω)} (hS₁ : S₁ ∈ twoStepPricingMeasures priors 𝒟 Y₀ Y₁)
    (hS₂ : S₂ ∈ twoStepPricingMeasures priors 𝒟 Y₀ Y₁) {a b : ℝ≥0∞} (hab : a + b = 1) :
    ∃ S ∈ twoStepPricingMeasures priors 𝒟 Y₀ Y₁,
      (S : Measure (X × Ω)) = a • (S₁ : Measure (X × Ω)) + b • (S₂ : Measure (X × Ω)) := by
  obtain ⟨Q₁, hQ₁, κ₁, _, hκ₁, e₁, -⟩ := hS₁
  obtain ⟨Q₂, hQ₂, κ₂, _, hκ₂, e₂, -⟩ := hS₂
  let μ := a • (Q₁ : Measure X)
  let ν := b • (Q₂ : Measure X)
  have hfin : a < ∞ ∧ b < ∞ := ENNReal.add_lt_top.mp (by rw [hab]; exact ENNReal.one_lt_top)
  letI : IsFiniteMeasure μ := (Q₁ : Measure X).smul_finite hfin.1.ne
  letI : IsFiniteMeasure ν := (Q₂ : Measure X).smul_finite hfin.2.ne
  let Q : ProbabilityMeasure X :=
    ⟨a • (Q₁ : Measure X) + b • (Q₂ : Measure X), Measure.isProbabilityMeasure_smul_add hab⟩
  have hQ : Q ∈ pricingMeasures priors Y₀ :=
    pricingMeasures_smul_add hab hdir₀ (fun _ ↦ hQ₁) (fun _ ↦ hQ₂)
  obtain ⟨P, hP, hQP⟩ := hQ.2.2
  obtain ⟨κ, _, hcomp, hκ⟩ := Measure.exists_markovKernel_compProd_add μ ν κ₁ κ₂
  have hc₁ := Measure.ae_rnDeriv_ne_zero_imp_of_ae (μ + ν) (Measure.ae_smul_measure hκ₁ a)
  have hc₂ := Measure.ae_rnDeriv_ne_zero_imp_of_ae (μ + ν) (Measure.ae_smul_measure hκ₂ b)
  have hlocal : ∀ᵐ x ∂(Q : Measure X),
      (x, (⟨κ x, inferInstance⟩ : ProbabilityMeasure Ω)) ∈ localPricingGraph 𝒟 Y₁ := by
    filter_upwards [hκ, hc₁, hc₂] with x hx hx₁ hx₂
    have he : (⟨κ x, inferInstance⟩ : ProbabilityMeasure Ω) =
        ⟨_, Measure.isProbabilityMeasure_smul_add (μ := κ₁ x) (ν := κ₂ x) hx.1⟩ :=
      ProbabilityMeasure.toMeasure_injective hx.2
    rw [he]
    exact pricingMeasures_smul_add (Y := fun ω ↦ Y₁ (x, ω))
      (Q₁ := ⟨κ₁ x, inferInstance⟩) (Q₂ := ⟨κ₂ x, inferInstance⟩) hx.1 (hdir₁ x) hx₁ hx₂
  let d := (Q : Measure X).rnDeriv (P : Measure X)
  have hd : MeasurableSet {x | d x ≠ 0} :=
    (measurableSet_eq_fun (Measure.measurable_rnDeriv _ _) measurable_const).compl
  have hw : ∀ᵐ x ∂(Q : Measure X), ∃ R : ProbabilityMeasure Ω, (x, R) ∈ 𝒟 ∧
      κ x ≪ (R : Measure Ω) := hlocal.mono fun _ hx ↦ hx.2.2
  obtain ⟨η, _, hη⟩ := exists_markov_prior_on hD P κ hd (by
    filter_upwards [Measure.ae_rnDeriv_ne_zero_imp_of_ae (P : Measure X) hw] with x hx
    by_cases hzero : d x = 0
    · obtain ⟨R, hR⟩ := hne₁ x
      exact ⟨R, hR, fun h ↦ (h hzero).elim⟩
    · obtain ⟨R, hR, hac⟩ := hx hzero
      exact ⟨R, hR, fun _ ↦ hac⟩)
  have hκη : ∀ᵐ x ∂(Q : Measure X), κ x ≪ η x := by
    filter_upwards [hQP.ae_le hη, Measure.rnDeriv_pos hQP] with x hx hpos
    exact hx.2 hpos.ne'
  let S : ProbabilityMeasure (X × Ω) := ⟨(Q : Measure X) ⊗ₘ κ, inferInstance⟩
  refine ⟨S, ⟨Q, hQ, κ, inferInstance, hlocal, rfl, P, hP, η, inferInstance,
    hη.mono (fun _ hx ↦ hx.1), hQP.compProd hκη⟩, ?_⟩
  change (μ + ν) ⊗ₘ κ = _
  rw [e₁, e₂]
  simpa only [μ, ν, Measure.compProd_smul_left] using hcomp

/-- Under the analytic and domination-directed prior assumptions, the measure-valued image of
the two-step pricing family is convex. This does not add calibration at any other trading date. -/
theorem convex_twoStepPricingMeasures
    (hD : IsMeasurableAnalytic 𝒟)
    (hdir₀ : DirectedOn (fun P R : ProbabilityMeasure X ↦ (P : Measure X) ≪ (R : Measure X)) priors)
    (hne₁ : ∀ x, ({R | (x, R) ∈ 𝒟} : Set (ProbabilityMeasure Ω)).Nonempty)
    (hdir₁ : ∀ x, DirectedOn (fun P R : ProbabilityMeasure Ω ↦ (P : Measure Ω) ≪ (R : Measure Ω))
      {R | (x, R) ∈ 𝒟}) :
    Convex ℝ≥0∞ ((fun S : ProbabilityMeasure (X × Ω) ↦ (S : Measure (X × Ω))) ''
      twoStepPricingMeasures priors 𝒟 Y₀ Y₁) := by
  refine convex_iff_add_mem.2 ?_
  rintro _ ⟨S₁, hS₁, rfl⟩ _ ⟨S₂, hS₂, rfl⟩ a b _ _ hab
  exact exists_twoStepPricingMeasures_smul_add hD hdir₀ hne₁ hdir₁ hS₁ hS₂ hab

end MathFinLib.Nondominated
