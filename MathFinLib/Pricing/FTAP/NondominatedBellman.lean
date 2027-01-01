/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.FTAP.NondominatedProduct
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Two-step nondominated pricing duality

For a bounded upper semianalytic terminal claim, the conditional dual values give finite cash
levels. To recover the initial dual price, paste near-maximizing conditional laws with an initial
pricing law. The product law is dominated by a product of allowed priors, not just by a family
of unrelated conditional witnesses. Boundedness of the claim justifies integration under the
product. Conditional integrability and centering of the traded increments suffice for the
reverse bound; this is not an assertion of joint integrability of the increments.

## Main definitions

* `Nondominated.TwoStepSuperhedges`: one constant initial holding and one universally measurable
  continuation holding at the initial cash level.
* `Nondominated.twoStepPricingMeasures`: dominated product laws with initial and conditional
  calibration of the corresponding gains.

## Main results

* `Nondominated.TwoStepSuperhedges.integral_le`: the price bound under an actual pricing product.
* `Nondominated.twoStepSuperhedges_iff_forall_integral_le`: the bounded-terminal price dual.

## References

* [B. Bouchard and M. Nutz, *Arbitrage and duality in nondominated discrete-time
  models*][BouchardNutz2015], §4.

## Tags

nondominated priors, dynamic superhedging, Bellman recursion, calibrated products, MSC 91G20,
JEL G13
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace

namespace MathFinLib.Nondominated

variable {X Ω F G : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- A single predictable two-step strategy superhedges under every allowed product of a
first-stage prior and an admissible conditional Markov kernel. -/
def TwoStepSuperhedges (priors : Set (ProbabilityMeasure X))
    (𝒟 : Set (X × ProbabilityMeasure Ω)) (Y₀ : X → F) (Y₁ : X × Ω → G)
    (f : X × Ω → ℝ) (x : ℝ) [MeasurableSpace G] : Prop :=
  ∃ H₀ : F, ∃ H₁ : X → G, Measurable[universalCompletion X] H₁ ∧
    ∀ (P : ProbabilityMeasure X), P ∈ priors → ∀ (κ : Kernel X Ω) [IsMarkovKernel κ],
      (∀ᵐ a ∂(P : Measure X), (a, (⟨κ a, inferInstance⟩ : ProbabilityMeasure Ω)) ∈ 𝒟) →
      ∀ᵐ p ∂((P : Measure X) ⊗ₘ κ), f p ≤ x + inner ℝ H₀ (Y₀ p.1) + inner ℝ (H₁ p.1) (Y₁ p)

/-- Product pricing laws center each traded gain at its own information date and are dominated
by an allowed product law. The second increment is required to be integrable conditionally. -/
def twoStepPricingMeasures (priors : Set (ProbabilityMeasure X))
    (𝒟 : Set (X × ProbabilityMeasure Ω)) (Y₀ : X → F) (Y₁ : X × Ω → G) :
    Set (ProbabilityMeasure (X × Ω)) := {S |
  ∃ Q₀ ∈ pricingMeasures priors Y₀, ∃ (κ : Kernel X Ω) (_ : IsMarkovKernel κ),
    (∀ᵐ a ∂(Q₀ : Measure X),
      (a, (⟨κ a, inferInstance⟩ : ProbabilityMeasure Ω)) ∈ localPricingGraph 𝒟 Y₁) ∧
    (S : Measure (X × Ω)) = (Q₀ : Measure X) ⊗ₘ κ ∧
    ∃ P ∈ priors, ∃ (η : Kernel X Ω) (_ : IsMarkovKernel η),
      (∀ᵐ a ∂(P : Measure X), (a, (⟨η a, inferInstance⟩ : ProbabilityMeasure Ω)) ∈ 𝒟) ∧
        (S : Measure (X × Ω)) ≪ (P : Measure X) ⊗ₘ η}

/-- A two-step hedge bounds the expectation of any integrable claim under each of the
dominated pricing products. No second-position integrability on the whole product is needed. -/
theorem TwoStepSuperhedges.integral_le [MeasurableSpace G] [CompleteSpace F] [CompleteSpace G]
    {priors : Set (ProbabilityMeasure X)} {𝒟 : Set (X × ProbabilityMeasure Ω)}
    {Y₀ : X → F} {Y₁ : X × Ω → G} {f : X × Ω → ℝ} {x : ℝ}
    (hh : TwoStepSuperhedges priors 𝒟 Y₀ Y₁ f x) {S : ProbabilityMeasure (X × Ω)}
    (hS : S ∈ twoStepPricingMeasures priors 𝒟 Y₀ Y₁) (hf : Integrable f (S : Measure (X × Ω))) :
    ∫ p, f p ∂(S : Measure (X × Ω)) ≤ x := by
  obtain ⟨H₀, H₁, -, hH⟩ := hh
  obtain ⟨Q₀, hQ₀, κ, _, hκ, hS, P, hP, η, _, hη, hdom⟩ := hS
  rw [hS] at hf hdom ⊢
  have hκ' : ∀ᵐ a ∂(Q₀ : Measure X), Integrable (fun ω ↦ Y₁ (a, ω)) (κ a) ∧
      ∫ ω, Y₁ (a, ω) ∂κ a = 0 := hκ.mono fun _ h ↦ ⟨h.1, h.2.1⟩
  have hh : ∀ᵐ p ∂((Q₀ : Measure X) ⊗ₘ κ),
      f p ≤ x + inner ℝ H₀ (Y₀ p.1) + inner ℝ (H₁ p.1) (Y₁ p) :=
    hdom.ae_le (hH P hP η hη)
  exact integral_le_of_twoStep_superhedge Q₀ κ hQ₀.1 hQ₀.2.1 hκ' hf hh

private theorem integrable_of_abs_bound {E : Type*} [MeasurableSpace E] {μ : Measure E}
    [IsProbabilityMeasure μ] {f : E → ℝ} (hf : IsUpperSemianalytic f) {C : ℝ}
    (hC : ∀ z, |f z| ≤ C) : Integrable f μ :=
  .of_bound (hf.aemeasurable_of_sFinite μ).aestronglyMeasurable C <|
    ae_of_all _ fun z ↦ by simpa only [Real.norm_eq_abs] using hC z

variable [StandardBorelSpace Ω] [Nonempty Ω] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
  [MeasurableSpace F] [BorelSpace F] [MeasurableSpace G] [BorelSpace G]
  {priors : Set (ProbabilityMeasure X)} {𝒟 : Set (X × ProbabilityMeasure Ω)}
  {Y₀ : X → F} {Y₁ : X × Ω → G} {f : X × Ω → ℝ}

/-- For a bounded upper semianalytic terminal claim, the two-step hedge exists exactly when
its initial cash bounds the expectations under the calibrated, dominated product laws. Local
no-arbitrage and directedness are used at both dates. The strategy works under each allowed
product, and the law witnessing a dual expectation need not dominate the other priors. -/
theorem twoStepSuperhedges_iff_forall_integral_le
    (hD : IsMeasurableAnalytic 𝒟) (hY₀ : Measurable Y₀) (hY₁ : Measurable Y₁)
    (hf : IsUpperSemianalytic f) {C : ℝ} (hC : ∀ p, |f p| ≤ C)
    (hne₀ : priors.Nonempty)
    (hdir₀ : DirectedOn (fun P R : ProbabilityMeasure X ↦ (P : Measure X) ≪ (R : Measure X)) priors)
    (hNA₀ : NoArbitrage priors Y₀)
    (hne₁ : ∀ a, ({R | (a, R) ∈ 𝒟} : Set (ProbabilityMeasure Ω)).Nonempty)
    (hdir₁ : ∀ a, DirectedOn (fun P R : ProbabilityMeasure Ω ↦ (P : Measure Ω) ≪ (R : Measure Ω))
      {R | (a, R) ∈ 𝒟})
    (hNA₁ : ∀ a, NoArbitrage {R | (a, R) ∈ 𝒟} (fun ω ↦ Y₁ (a, ω))) {x : ℝ} :
    TwoStepSuperhedges priors 𝒟 Y₀ Y₁ f x ↔
      ∀ S ∈ twoStepPricingMeasures priors 𝒟 Y₀ Y₁, ∫ p, f p ∂(S : Measure (X × Ω)) ≤ x := by
  constructor
  · exact fun hh _ hS ↦ hh.integral_le hS (integrable_of_abs_bound hf hC)
  · intro hprices
    let u (a : X) : EReal := upperExpectation (localPricingGraph 𝒟 Y₁) (fun p ↦ ↑(f p)) a
    let c (a : X) : ℝ := (u a).toReal
    have hfE : IsUpperSemianalytic (fun p ↦ (f p : EReal)) :=
      hf.comp_monotone (φ := Real.toEReal) EReal.coe_strictMono.monotone
        measurable_id.coe_real_ereal
    have hIfib (a : X) (S : Measure Ω) [IsProbabilityMeasure S] :
        Integrable (fun ω ↦ f (a, ω)) S :=
      integrable_of_abs_bound (hf.comp_measurable measurable_prodMk_left) (fun ω ↦ hC (a, ω))
    have hub (a : X) : (-(C : ℝ) : EReal) ≤ u a ∧ u a ≤ (C : EReal) := by
      constructor
      · obtain ⟨R, hR⟩ := hne₁ a
        obtain ⟨Q, hQ, -⟩ := (noArbitrage_iff (hY₁.comp measurable_prodMk_left) (hdir₁ a)).1
          (hNA₁ a) R hR
        have h : -C ≤ ∫ ω, f (a, ω) ∂(Q : Measure Ω) := by
          simpa only [integral_const, probReal_univ, one_smul] using
            integral_mono (integrable_const (-C)) (hIfib a Q) (fun ω ↦ (abs_le.mp (hC (a, ω))).1)
        refine le_trans ?_ (erealIntegral_le_upperExpectation
          (𝒟 := localPricingGraph 𝒟 Y₁) (f := fun p ↦ (f p : EReal)) hQ)
        rw [erealIntegral_coe (hIfib a Q)]
        exact EReal.coe_le_coe_iff.mpr h
      · change (⨆ S, ⨆ (_ : (a, S) ∈ localPricingGraph 𝒟 Y₁),
          erealIntegral (S : Measure Ω) (fun ω ↦ (f (a, ω) : EReal))) ≤ (C : EReal)
        refine iSup_le fun S ↦ iSup_le fun _ ↦ ?_
        rw [erealIntegral_coe (hIfib a S), EReal.coe_le_coe_iff]
        simpa only [integral_const, probReal_univ, one_smul] using
          integral_mono (hIfib a S) (integrable_const C) (fun ω ↦ (abs_le.mp (hC (a, ω))).2)
    have hut (a : X) : u a ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top C) (hub a).2
    have hubot (a : X) : u a ≠ ⊥ := by
      intro he
      have hl := (hub a).1
      rw [he] at hl
      exact EReal.coe_ne_bot (-C) (by simpa only [EReal.coe_neg] using le_bot_iff.1 hl)
    have hcast (a : X) : (c a : EReal) = u a := EReal.coe_toReal (hut a) (hubot a)
    have hc : IsUpperSemianalytic c := by
      intro r
      have he : {a | r < c a} = {a | (r : EReal) < u a} := by
        ext a
        change (r < c a) ↔ (r : EReal) < u a
        rw [← hcast a, EReal.coe_lt_coe_iff]
      rw [he]
      exact (IsUpperSemianalytic.upperExpectation (isMeasurableAnalytic_localPricingGraph hD hY₁)
        hfE) (r : EReal)
    refine exists_twoStep_superhedge hD hY₀ hY₁ hf hc.measurable_universalCompletion
      hne₀ hdir₀ hNA₀ hne₁ hdir₁ hNA₁ (fun a ↦ (hcast a).ge) ?_
    intro Q₀ hQ₀ hI
    obtain ⟨P, hP, hQP⟩ := hQ₀.2.2
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨U, hUm, hU⟩ := exists_nearOptimalPricingKernel hD hY₁ hfE hε
    have hLocal (a : X) := hU a ⟨hne₁ a, hdir₁ a, hNA₁ a⟩
    obtain ⟨κ, η, _, _, hvalid, hdom⟩ := exists_dominated_markov_versions hD P hUm
      (ae_of_all _ fun a ↦ (hLocal a).1.2.2)
    have hQκ : ∀ᵐ a ∂(Q₀ : Measure X), κ a = (U a : Measure Ω) :=
      hQP.ae_le (hvalid.mono fun _ hv ↦ hv.2.1)
    have hκ : ∀ᵐ a ∂(Q₀ : Measure X),
        (a, (⟨κ a, inferInstance⟩ : ProbabilityMeasure Ω)) ∈ localPricingGraph 𝒟 Y₁ := by
      filter_upwards [hQκ] with a ha
      rw [show (⟨κ a, inferInstance⟩ : ProbabilityMeasure Ω) = U a from
        ProbabilityMeasure.toMeasure_injective ha]
      exact (hLocal a).1
    let S : ProbabilityMeasure (X × Ω) := ⟨(Q₀ : Measure X) ⊗ₘ κ, inferInstance⟩
    have hS : S ∈ twoStepPricingMeasures priors 𝒟 Y₀ Y₁ :=
      ⟨Q₀, hQ₀, κ, inferInstance, hκ, rfl, P, hP, η, inferInstance,
        hvalid.mono (fun _ hv ↦ hv.1), hdom Q₀ hQP⟩
    have hSInt : Integrable f (S : Measure (X × Ω)) := integrable_of_abs_bound hf hC
    have hOuter : Integrable (fun a ↦ ∫ ω, f (a, ω) ∂κ a) (Q₀ : Measure X) := by
      change Integrable f ((Q₀ : Measure X) ⊗ₘ κ) at hSInt
      rw [Measure.compProd] at hSInt
      simpa only [Kernel.const_apply, Kernel.prodMkLeft_apply] using hSInt.integral_compProd
    have hnear : ∀ᵐ a ∂(Q₀ : Measure X), c a ≤ (∫ ω, f (a, ω) ∂κ a) + ε := by
      filter_upwards [hQκ] with a ha
      have he := (hLocal a).2.1 (hut a)
      change u a ≤ erealIntegral (U a : Measure Ω) (fun ω ↦ (f (a, ω) : EReal)) + ε at he
      rw [← hcast a, erealIntegral_coe (hIfib a (U a)), ← EReal.coe_add, EReal.coe_le_coe_iff] at he
      rw [ha]
      exact he
    calc
      ∫ a, c a ∂(Q₀ : Measure X) ≤ ∫ a, (∫ ω, f (a, ω) ∂κ a) + ε ∂(Q₀ : Measure X) :=
        integral_mono_ae hI (hOuter.add (integrable_const ε)) hnear
      _ = (∫ p, f p ∂(S : Measure (X × Ω))) + ε := by
        rw [integral_add hOuter (integrable_const ε), ← Measure.integral_compProd hSInt,
          integral_const, probReal_univ, one_smul]
        rfl
      _ ≤ x + ε := add_le_add (hprices S hS) le_rfl

end MathFinLib.Nondominated
