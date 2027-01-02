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
# Mixtures of nondominated pricing laws

The weights of the conditional mixture are the Radon–Nikodym derivatives of the weighted initial
laws with respect to their sum. A branch needs to be a pricing law only where its weight is
nonzero, and directedness provides a common prior for the two branches.

## Main results

* `MeasureTheory.Measure.isProbabilityMeasure_smul_add`: probability normalization of a mixture.
* `MeasureTheory.Measure.exists_markovKernel_compProd_add`: a Markov kernel for the sum of two
  products, with conditional weights given by the marginal densities.
* `Nondominated.pricingMeasures_smul_add`: a mixture of pricing laws is a pricing law.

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

/-- A mixture of pricing laws is a pricing law. Only the branches with positive weight need be
pricing laws, and directedness gives one prior dominating both. -/
theorem pricingMeasures_smul_add {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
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

end MathFinLib.Nondominated
