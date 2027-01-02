/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.FTAP.NondominatedProductMixture

/-!
# Nondominated markets over finitely many dates

At date `t` the history is `a : Fin t → Ω`, and `𝒟 t` is the analytic graph of the laws allowed
for the next state. A prior over `n` dates is the product of an initial part with an allowed Markov
kernel at every date. A pricing law is a product of conditional laws, each integrating and
centring the next traded increment and dominated by an allowed law, and the product is itself
dominated by one product prior. No single law need dominate the priors. Both families are built by
adding one date at a time, so a statement about them is proved by induction on the number of dates.

The kernels here are Borel, with the graph constraint almost everywhere. That universally measurable
selections give the same products, by a Borel version under each law, is not formalized, and neither
is the converse that every martingale law dominated by a prior is a pricing law in this sense.

## Main definitions

* `Nondominated.extendPriors`, `Nondominated.extendPricing`: add one date.
* `Nondominated.productPriors`, `Nondominated.productPricing`: the priors and pricing laws over
  `n` dates.
* `Nondominated.gain`: the gain of a predictable strategy over `n` dates.

## Main results

* `Nondominated.exists_dominating_kernel`: one allowed kernel dominates finitely many products.
* `Nondominated.exists_prior_of_mem_productPricing`: each pricing law is dominated by a prior.
* `Nondominated.map_snoc_mem_productPriors`, `Nondominated.map_snoc_mem_productPricing`: one step
  after a history whose Dirac law is a prior, or a prior and a pricing law.
* `Nondominated.twoStepPricingMeasures_eq_extendPricing`: the two-date pricing laws are one
  extension of the one-date ones.
* `Nondominated.exists_extendPricing_smul_add`: extended pricing laws are closed under mixtures.
* `Nondominated.exists_twoStepPricingMeasures_smul_add`: a two-law mixture is a two-step pricing
  law with a single allowed dominating product.
* `Nondominated.convex_twoStepPricingMeasures`: convexity of the two-step pricing laws as measures.

## References

* [B. Bouchard and M. Nutz, *Arbitrage and duality in nondominated
  discrete-time models*][BouchardNutz2015], §§1.2 and 4.

## Tags

nondominated priors, product kernels, predictable trading, MSC 91G20, JEL G13
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace

namespace MathFinLib.Nondominated

variable {X Ω F : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-! ### One more date -/

/-- The priors after one more date: a prior on histories followed by an allowed Markov kernel. -/
def extendPriors (priors : Set (ProbabilityMeasure X)) (𝒟 : Set (X × ProbabilityMeasure Ω)) :
    Set (ProbabilityMeasure (X × Ω)) := {S |
  ∃ P ∈ priors, ∃ (κ : Kernel X Ω) (_ : IsMarkovKernel κ),
    (∀ᵐ a ∂(P : Measure X), (a, (⟨κ a, inferInstance⟩ : ProbabilityMeasure Ω)) ∈ 𝒟) ∧
      (S : Measure (X × Ω)) = (P : Measure X) ⊗ₘ κ}

/-- The pricing laws after one more date: a pricing law on histories followed by a kernel of
one-date pricing laws, the product being dominated by a prior. -/
def extendPricing (pricing priors : Set (ProbabilityMeasure X))
    (𝒟 : Set (X × ProbabilityMeasure Ω)) (Y : X × Ω → F) : Set (ProbabilityMeasure (X × Ω)) := {S |
  ∃ Q ∈ pricing, ∃ (κ : Kernel X Ω) (_ : IsMarkovKernel κ),
    (∀ᵐ a ∂(Q : Measure X),
      (a, (⟨κ a, inferInstance⟩ : ProbabilityMeasure Ω)) ∈ localPricingGraph 𝒟 Y) ∧
    (S : Measure (X × Ω)) = (Q : Measure X) ⊗ₘ κ ∧
    ∃ R ∈ extendPriors priors 𝒟, (S : Measure (X × Ω)) ≪ (R : Measure (X × Ω))}

/-- The two-date pricing laws are the one-date pricing laws extended by one date. -/
theorem twoStepPricingMeasures_eq_extendPricing {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] (priors : Set (ProbabilityMeasure X))
    (𝒟 : Set (X × ProbabilityMeasure Ω)) (Y₀ : X → F) (Y₁ : X × Ω → G) :
    twoStepPricingMeasures priors 𝒟 Y₀ Y₁ =
      extendPricing (pricingMeasures priors Y₀) priors 𝒟 Y₁ := by
  ext S
  constructor
  · rintro ⟨Q, hQ, κ, hm, hκ, hS, P, hP, η, _, hη, hdom⟩
    exact ⟨Q, hQ, κ, hm, hκ, hS, ⟨(P : Measure X) ⊗ₘ η, inferInstance⟩,
      ⟨P, hP, η, inferInstance, hη, rfl⟩, hdom⟩
  · rintro ⟨Q, hQ, κ, hm, hκ, hS, R, ⟨P, hP, η, _, hη, hR⟩, hdom⟩
    exact ⟨Q, hQ, κ, hm, hκ, hS, P, hP, η, inferInstance, hη, hR ▸ hdom⟩

/-- One allowed kernel, under a given law `P` on histories, dominates finitely many products
`μ i ⊗ κ i` whose marginals are dominated by `P` and whose kernels are fibrewise dominated by
allowed laws. Directedness is used only at the histories where several marginals are active. -/
theorem exists_dominating_kernel [StandardBorelSpace Ω] [Nonempty Ω] {ι : Type*} [Finite ι]
    {𝒟 : Set (X × ProbabilityMeasure Ω)} (hD : IsMeasurableAnalytic 𝒟)
    (hne : ∀ a, ({R | (a, R) ∈ 𝒟} : Set (ProbabilityMeasure Ω)).Nonempty)
    (hdir : ∀ a, DirectedOn (fun P R : ProbabilityMeasure Ω ↦ (P : Measure Ω) ≪ (R : Measure Ω))
      {R | (a, R) ∈ 𝒟})
    (P : ProbabilityMeasure X) (μ : ι → Measure X) [∀ i, IsFiniteMeasure (μ i)]
    (hμ : ∀ i, μ i ≪ (P : Measure X)) (κ : ι → Kernel X Ω) [∀ i, IsMarkovKernel (κ i)]
    (hκ : ∀ i, ∀ᵐ a ∂μ i, ∃ R : ProbabilityMeasure Ω, (a, R) ∈ 𝒟 ∧ κ i a ≪ (R : Measure Ω)) :
    ∃ (η : Kernel X Ω) (_ : IsMarkovKernel η),
      (∀ᵐ a ∂(P : Measure X), (a, (⟨η a, inferInstance⟩ : ProbabilityMeasure Ω)) ∈ 𝒟) ∧
        ∀ i, μ i ⊗ₘ κ i ≪ (P : Measure X) ⊗ₘ η := by
  classical
  let K (i : ι) (a : X) : ProbabilityMeasure Ω := ⟨κ i a, inferInstance⟩
  have hK (i : ι) : Measurable (K i) := (κ i).measurable.subtype_mk
  let A (i : ι) : Set X := {a | (μ i).rnDeriv (P : Measure X) a ≠ 0}
  have hA (i : ι) : MeasurableSet (A i) :=
    (measurableSet_eq_fun (Measure.measurable_rnDeriv _ _) measurable_const).compl
  let G : Set (X × ProbabilityMeasure Ω) :=
    {p | p ∈ 𝒟 ∧ ∀ i, p.1 ∈ A i → κ i p.1 ≪ (p.2 : Measure Ω)}
  have hG : IsMeasurableAnalytic G := by
    have h : G = 𝒟 ∩ ⋂ i, ((Prod.fst ⁻¹' A i)ᶜ ∪ {p | κ i p.1 ≪ (p.2 : Measure Ω)}) := by
      ext p
      simp only [G, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_union, mem_compl_iff,
        mem_preimage, imp_iff_not_or]
    rw [h]
    refine hD.inter (MeasurableSet.iInter fun i ↦ ?_).isMeasurableAnalytic
    exact ((hA i).preimage measurable_fst).compl.union
      (ProbabilityMeasure.measurableSet_family_absolutelyContinuous
        ((hK i).comp measurable_fst) measurable_snd)
  let : Nonempty (ProbabilityMeasure Ω) :=
    ⟨⟨Measure.dirac (Classical.arbitrary Ω), inferInstance⟩⟩
  obtain ⟨R, hRm, hR⟩ := hG.exists_selection
  have hRa := measurable_universalCompletion_iff.1 hRm (P : Measure X) P.2
  let R' := hRa.mk R
  let η : Kernel X Ω := ⟨fun a ↦ (R' a : Measure Ω),
    measurable_subtype_coe.comp hRa.measurable_mk⟩
  let : IsMarkovKernel η := ⟨fun a ↦ (R' a).2⟩
  have hex : ∀ᵐ a ∂(P : Measure X), ∀ i, a ∈ A i →
      ∃ T : ProbabilityMeasure Ω, (a, T) ∈ 𝒟 ∧ κ i a ≪ (T : Measure Ω) :=
    ae_all_iff.2 fun i ↦ Measure.ae_rnDeriv_ne_zero_imp_of_ae (P : Measure X) (hκ i)
  have hvalid : ∀ᵐ a ∂(P : Measure X), (a, (⟨η a, inferInstance⟩ : ProbabilityMeasure Ω)) ∈ G := by
    filter_upwards [hex, hRa.ae_eq_mk] with a ha hr
    have he : (⟨η a, inferInstance⟩ : ProbabilityMeasure Ω) = R a :=
      ProbabilityMeasure.toMeasure_injective
        (congrArg (fun s : ProbabilityMeasure Ω ↦ (s : Measure Ω)) hr.symm)
    have hf (i : ι) : ∃ T : {R : ProbabilityMeasure Ω | (a, R) ∈ 𝒟},
        a ∈ A i → κ i a ≪ ((T : ProbabilityMeasure Ω) : Measure Ω) := by
      by_cases hi : a ∈ A i
      · obtain ⟨T, hT, hac⟩ := ha i hi
        exact ⟨⟨T, hT⟩, fun _ ↦ hac⟩
      · obtain ⟨T, hT⟩ := hne a
        exact ⟨⟨T, hT⟩, fun h ↦ (hi h).elim⟩
    choose f hf using hf
    let : Nonempty {R : ProbabilityMeasure Ω | (a, R) ∈ 𝒟} := (hne a).to_subtype
    let : IsTrans (ProbabilityMeasure Ω) (fun P R ↦ (P : Measure Ω) ≪ (R : Measure Ω)) :=
      ⟨fun _ _ _ h h' ↦ h.trans h'⟩
    obtain ⟨T, hT⟩ := (hdir a).directed_val.finite_le f
    rw [he]
    exact hR a ⟨(a, T), ⟨T.2, fun i hi ↦ (hf i hi).trans (hT i)⟩, rfl⟩
  refine ⟨η, inferInstance, hvalid.mono fun _ h ↦ h.1, fun i ↦ (hμ i).compProd ?_⟩
  filter_upwards [(hμ i).ae_le hvalid, Measure.rnDeriv_pos (hμ i)] with a ha hpos
  exact ha.2 i hpos.ne'

/-! ### Mixtures -/

/-- A mixture of extended pricing laws is an extended pricing law, provided the pricing laws on
histories are closed under the same mixture and each of them is dominated by a prior. -/
theorem exists_extendPricing_smul_add [StandardBorelSpace Ω] [Nonempty Ω]
    {pricing priors : Set (ProbabilityMeasure X)} {𝒟 : Set (X × ProbabilityMeasure Ω)}
    {Y : X × Ω → F} (hD : IsMeasurableAnalytic 𝒟)
    (hne : ∀ x, ({R | (x, R) ∈ 𝒟} : Set (ProbabilityMeasure Ω)).Nonempty)
    (hdir : ∀ x, DirectedOn (fun P R : ProbabilityMeasure Ω ↦ (P : Measure Ω) ≪ (R : Measure Ω))
      {R | (x, R) ∈ 𝒟})
    {a b : ℝ≥0∞} (hab : a + b = 1)
    (hmix : ∀ Q₁ ∈ pricing, ∀ Q₂ ∈ pricing, ∃ Q ∈ pricing,
      (Q : Measure X) = a • (Q₁ : Measure X) + b • (Q₂ : Measure X))
    (hprior : ∀ Q ∈ pricing, ∃ P ∈ priors, (Q : Measure X) ≪ (P : Measure X))
    {S₁ S₂ : ProbabilityMeasure (X × Ω)} (hS₁ : S₁ ∈ extendPricing pricing priors 𝒟 Y)
    (hS₂ : S₂ ∈ extendPricing pricing priors 𝒟 Y) :
    ∃ S ∈ extendPricing pricing priors 𝒟 Y,
      (S : Measure (X × Ω)) = a • (S₁ : Measure (X × Ω)) + b • (S₂ : Measure (X × Ω)) := by
  obtain ⟨Q₁, hQ₁, κ₁, _, hκ₁, e₁, -⟩ := hS₁
  obtain ⟨Q₂, hQ₂, κ₂, _, hκ₂, e₂, -⟩ := hS₂
  obtain ⟨Q, hQ, hQe⟩ := hmix Q₁ hQ₁ Q₂ hQ₂
  let μ := a • (Q₁ : Measure X)
  let ν := b • (Q₂ : Measure X)
  have hfin : a < ∞ ∧ b < ∞ := ENNReal.add_lt_top.mp (by rw [hab]; exact ENNReal.one_lt_top)
  let : IsFiniteMeasure μ := (Q₁ : Measure X).smul_finite hfin.1.ne
  let : IsFiniteMeasure ν := (Q₂ : Measure X).smul_finite hfin.2.ne
  obtain ⟨κ, _, hcomp, hκ⟩ := Measure.exists_markovKernel_compProd_add μ ν κ₁ κ₂
  have hc₁ := Measure.ae_rnDeriv_ne_zero_imp_of_ae (μ + ν) (Measure.ae_smul_measure hκ₁ a)
  have hc₂ := Measure.ae_rnDeriv_ne_zero_imp_of_ae (μ + ν) (Measure.ae_smul_measure hκ₂ b)
  have hlocal : ∀ᵐ x ∂(Q : Measure X),
      (x, (⟨κ x, inferInstance⟩ : ProbabilityMeasure Ω)) ∈ localPricingGraph 𝒟 Y := by
    rw [hQe]
    filter_upwards [hκ, hc₁, hc₂] with x hx hx₁ hx₂
    have he : (⟨κ x, inferInstance⟩ : ProbabilityMeasure Ω) =
        ⟨_, Measure.isProbabilityMeasure_smul_add (μ := κ₁ x) (ν := κ₂ x) hx.1⟩ :=
      ProbabilityMeasure.toMeasure_injective hx.2
    rw [he]
    exact pricingMeasures_smul_add (Y := fun w ↦ Y (x, w))
      (Q₁ := ⟨κ₁ x, inferInstance⟩) (Q₂ := ⟨κ₂ x, inferInstance⟩) hx.1 (hdir x) hx₁ hx₂
  obtain ⟨P, hP, hQP⟩ := hprior Q hQ
  obtain ⟨η, _, hη, hdom⟩ := exists_dominating_kernel (ι := Unit) hD hne hdir P
    (fun _ ↦ (Q : Measure X)) (fun _ ↦ hQP) (fun _ ↦ κ) (fun _ ↦ hlocal.mono fun _ hx ↦ hx.2.2)
  let T : ProbabilityMeasure (X × Ω) := ⟨(Q : Measure X) ⊗ₘ κ, inferInstance⟩
  let R : ProbabilityMeasure (X × Ω) := ⟨(P : Measure X) ⊗ₘ η, inferInstance⟩
  refine ⟨T, ⟨Q, hQ, κ, inferInstance, hlocal, rfl, R, ⟨P, hP, η, inferInstance, hη, rfl⟩,
    hdom ()⟩, ?_⟩
  change (Q : Measure X) ⊗ₘ κ = _
  rw [hQe, e₁, e₂]
  simpa only [μ, ν, Measure.compProd_smul_left] using hcomp

section TwoStep

variable [StandardBorelSpace Ω] [Nonempty Ω]
  {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  {priors : Set (ProbabilityMeasure X)} {𝒟 : Set (X × ProbabilityMeasure Ω)}
  {Y₀ : X → F} {Y₁ : X × Ω → G}

/-- The mixture of two calibrated product laws is a calibrated product dominated by a single
allowed product. No joint integrability of the second increment is required. -/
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
  rw [twoStepPricingMeasures_eq_extendPricing] at hS₁ hS₂ ⊢
  exact exists_extendPricing_smul_add hD hne₁ hdir₁ hab
    (fun _ h₁ _ h₂ ↦
      ⟨_, pricingMeasures_smul_add hab hdir₀ (fun _ ↦ h₁) (fun _ ↦ h₂), rfl⟩)
    (fun _ hQ ↦ hQ.2.2) hS₁ hS₂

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

end TwoStep

/-! ### Finitely many dates -/

theorem measurable_finInit (n : ℕ) : Measurable (Fin.init : (Fin (n + 1) → Ω) → Fin n → Ω) :=
  measurable_pi_iff.2 fun i ↦ measurable_pi_apply i.castSucc

variable (Ω) in
/-- Append the next state to a history. -/
def snocEquiv (n : ℕ) : (Fin n → Ω) × Ω ≃ᵐ (Fin (n + 1) → Ω) where
  toFun p := Fin.snoc p.1 p.2
  invFun ω := (Fin.init ω, ω (Fin.last n))
  left_inv p := by simp
  right_inv ω := Fin.snoc_init_self ω
  measurable_toFun := by
    refine measurable_pi_iff.2 fun i ↦ ?_
    induction i using Fin.lastCases with
    | last =>
      change Measurable fun p : (Fin n → Ω) × Ω ↦
        (Fin.snoc p.1 p.2 : Fin (n + 1) → Ω) (Fin.last n)
      simp only [Fin.snoc_last]
      exact measurable_snd
    | cast j =>
      change Measurable fun p : (Fin n → Ω) × Ω ↦
        (Fin.snoc p.1 p.2 : Fin (n + 1) → Ω) j.castSucc
      simp only [Fin.snoc_castSucc]
      exact (measurable_pi_apply j).comp measurable_fst
  measurable_invFun := (measurable_finInit n).prodMk (measurable_pi_apply _)

@[simp]
theorem snocEquiv_apply (n : ℕ) (p : (Fin n → Ω) × Ω) : snocEquiv Ω n p = Fin.snoc p.1 p.2 := rfl

theorem measurable_finSnoc {n : ℕ} (a : Fin n → Ω) :
    Measurable (fun w : Ω ↦ (Fin.snoc a w : Fin (n + 1) → Ω)) :=
  (snocEquiv Ω n).measurable.comp measurable_prodMk_left

/-- Appending a state and then dropping it leaves the law of the history. -/
theorem map_finInit_map_snocEquiv {n : ℕ} (μ : Measure ((Fin n → Ω) × Ω)) :
    (μ.map (snocEquiv Ω n)).map Fin.init = μ.fst := by
  rw [Measure.map_map (measurable_finInit n) (snocEquiv Ω n).measurable,
    show Fin.init ∘ snocEquiv Ω n = Prod.fst from funext fun p ↦ Fin.init_snoc _ _]
  rfl

variable (𝒟 : ∀ t, Set ((Fin t → Ω) × ProbabilityMeasure Ω))

/-- The priors over `n` dates: products of allowed kernels. With no date there is only the Dirac
law of the empty history. -/
noncomputable def productPriors : (n : ℕ) → Set (ProbabilityMeasure (Fin n → Ω))
  | 0 => univ
  | n + 1 => (fun S ↦ S.map (snocEquiv Ω n)) '' extendPriors (productPriors n) (𝒟 n)

/-- The pricing laws of product form over `n` dates: one conditional pricing law at each date, with
the product dominated by a product prior. -/
noncomputable def productPricing (Y : ∀ t, (Fin t → Ω) × Ω → F) :
    (n : ℕ) → Set (ProbabilityMeasure (Fin n → Ω))
  | 0 => univ
  | n + 1 => (fun S ↦ S.map (snocEquiv Ω n)) ''
      extendPricing (productPricing Y n) (productPriors 𝒟 n) (𝒟 n) (Y n)

/-- The gain over `n` dates of the holdings `H t`, chosen on the history at date `t`, on the traded
increments `Y t`. -/
noncomputable def gain (Y : ∀ t, (Fin t → Ω) × Ω → F) (H : ∀ t, (Fin t → Ω) → F) :
    (n : ℕ) → (Fin n → Ω) → ℝ
  | 0, _ => 0
  | n + 1, ω => gain Y H n (Fin.init ω) +
      inner ℝ (H n (Fin.init ω)) (Y n (Fin.init ω, ω (Fin.last n)))

variable {𝒟} {Y : ∀ t, (Fin t → Ω) × Ω → F} {H H' : ∀ t, (Fin t → Ω) → F}

omit [MeasurableSpace Ω] in
theorem gain_snoc (n : ℕ) (a : Fin n → Ω) (w : Ω) :
    gain Y H (n + 1) (Fin.snoc a w) = gain Y H n a + inner ℝ (H n a) (Y n (a, w)) := by
  simp only [gain, Fin.init_snoc, Fin.snoc_last]

omit [MeasurableSpace Ω] in
/-- The gain is the sum over the dates of the holding times the next increment. -/
theorem gain_eq_sum (n : ℕ) (ω : Fin n → Ω) :
    gain Y H n ω = ∑ t : Fin n, inner ℝ (H t fun i ↦ ω (i.castLE t.isLt.le))
      (Y t (fun i ↦ ω (i.castLE t.isLt.le), ω t)) := by
  induction n with
  | zero => simp [gain]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, gain, ih]
    rfl

omit [MeasurableSpace Ω] in
/-- The gain over `n` dates uses only the holdings at dates before `n`. -/
theorem gain_congr {n : ℕ} (h : ∀ t < n, H t = H' t) (ω : Fin n → Ω) :
    gain Y H n ω = gain Y H' n ω := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [gain, gain, ih (fun t ht ↦ h t (ht.trans (Nat.lt_succ_self n))), h n (Nat.lt_succ_self n)]

variable [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F]

/-- The gain of universally measurable holdings on Borel increments is universally measurable. -/
theorem measurable_gain (hY : ∀ t, Measurable (Y t))
    (hH : ∀ t, Measurable[universalCompletion (Fin t → Ω)] (H t)) (n : ℕ) :
    Measurable[universalCompletion (Fin n → Ω)] (gain Y H n) := by
  induction n with
  | zero => exact @measurable_const ℝ (Fin 0 → Ω) _ (universalCompletion _) 0
  | succ n ih =>
    have hi := measurable_finInit (Ω := Ω) n
    have hu := measurable_universalCompletion hi
    have hY' : Measurable (fun ω : Fin (n + 1) → Ω ↦ Y n (Fin.init ω, ω (Fin.last n))) :=
      (hY n).comp (hi.prodMk (measurable_pi_apply _))
    exact (ih.comp hu).add
      (((hH n).comp hu).inner (hY'.mono le_universalCompletion le_rfl))

variable [StandardBorelSpace Ω] [Nonempty Ω]

omit [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F] in
/-- Every prior over `n` dates is the initial part of a prior over `n + 1` dates. -/
theorem exists_productPriors_succ (hD : ∀ t, IsMeasurableAnalytic (𝒟 t))
    (hne : ∀ t a, ({R | (a, R) ∈ 𝒟 t} : Set (ProbabilityMeasure Ω)).Nonempty) {n : ℕ}
    {P : ProbabilityMeasure (Fin n → Ω)} (hP : P ∈ productPriors 𝒟 n) :
    ∃ R ∈ productPriors 𝒟 (n + 1), (R : Measure (Fin (n + 1) → Ω)).map Fin.init = P := by
  obtain ⟨η, _, hη⟩ := exists_markov_prior_on (hD n) P
    (Kernel.const (Fin n → Ω) (Measure.dirac (Classical.arbitrary Ω))) (A := ∅)
    MeasurableSet.empty (ae_of_all _ fun a ↦ by
      obtain ⟨R, hR⟩ := hne n a
      exact ⟨R, hR, fun h ↦ h.elim⟩)
  let S : ProbabilityMeasure ((Fin n → Ω) × Ω) :=
    ⟨(P : Measure (Fin n → Ω)) ⊗ₘ η, inferInstance⟩
  refine ⟨S.map (snocEquiv Ω n),
    ⟨S, ⟨P, hP, η, inferInstance, hη.mono fun _ h ↦ h.1, rfl⟩, rfl⟩, ?_⟩
  exact (map_finInit_map_snocEquiv _).trans (Measure.fst_compProd _ _)

omit [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F] [StandardBorelSpace Ω]
  [Nonempty Ω] in
/-- Every prior over `n + 1` dates projects to a prior over `n` dates. -/
theorem exists_productPriors_init {n : ℕ} {R : ProbabilityMeasure (Fin (n + 1) → Ω)}
    (hR : R ∈ productPriors 𝒟 (n + 1)) :
    ∃ Q ∈ productPriors 𝒟 n, (R : Measure (Fin (n + 1) → Ω)).map Fin.init = Q := by
  obtain ⟨S, ⟨Q, hQ, κ, _, -, hS⟩, rfl⟩ := hR
  refine ⟨Q, hQ, ?_⟩
  change ((S : Measure _).map (snocEquiv Ω n)).map Fin.init = _
  rw [map_finInit_map_snocEquiv, hS]
  exact Measure.fst_compProd _ _

omit [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F] in
/-- There is a prior over any number of dates. -/
theorem productPriors_nonempty (hD : ∀ t, IsMeasurableAnalytic (𝒟 t))
    (hne : ∀ t a, ({R | (a, R) ∈ 𝒟 t} : Set (ProbabilityMeasure Ω)).Nonempty) (n : ℕ) :
    (productPriors 𝒟 n).Nonempty := by
  induction n with
  | zero => exact ⟨⟨Measure.dirac fun i ↦ i.elim0, inferInstance⟩, mem_univ _⟩
  | succ n ih =>
    obtain ⟨P, hP⟩ := ih
    obtain ⟨R, hR, -⟩ := exists_productPriors_succ hD hne hP
    exact ⟨R, hR⟩

omit [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F] [StandardBorelSpace Ω]
  [Nonempty Ω] in
/-- Every pricing law over `n` dates is dominated by a prior over `n` dates. -/
theorem exists_prior_of_mem_productPricing {n : ℕ} {S : ProbabilityMeasure (Fin n → Ω)}
    (hS : S ∈ productPricing 𝒟 Y n) :
    ∃ P ∈ productPriors 𝒟 n, (S : Measure (Fin n → Ω)) ≪ (P : Measure (Fin n → Ω)) := by
  cases n with
  | zero => exact ⟨S, mem_univ _, Measure.AbsolutelyContinuous.rfl⟩
  | succ n =>
    obtain ⟨S', ⟨Q, -, κ, _, -, -, R, hR, hac⟩, rfl⟩ := hS
    exact ⟨R.map (snocEquiv Ω n), ⟨R, hR, rfl⟩, hac.map (snocEquiv Ω n).measurable⟩

/-! ### Steps after a history which is certain -/

omit [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F] [StandardBorelSpace Ω]
  [Nonempty Ω] in
private theorem exists_extendPriors_dirac [MeasurableSingletonClass Ω] {n : ℕ} {a : Fin n → Ω}
    (ha : (⟨Measure.dirac a, inferInstance⟩ : ProbabilityMeasure (Fin n → Ω)) ∈ productPriors 𝒟 n)
    {ν : ProbabilityMeasure Ω} (hν : (a, ν) ∈ 𝒟 n) :
    ∃ R ∈ extendPriors (productPriors 𝒟 n) (𝒟 n),
      (R : Measure ((Fin n → Ω) × Ω)) = Measure.dirac a ⊗ₘ Kernel.const _ (ν : Measure Ω) ∧
        R.map (snocEquiv Ω n) = ν.map (fun w ↦ Fin.snoc a w) := by
  refine ⟨⟨Measure.dirac a ⊗ₘ Kernel.const _ (ν : Measure Ω), inferInstance⟩,
    ⟨_, ha, Kernel.const _ (ν : Measure Ω), inferInstance, ?_, rfl⟩, rfl, ?_⟩
  · change ∀ᵐ x ∂Measure.dirac a, (x, ν) ∈ 𝒟 n
    rwa [ae_dirac_eq, Filter.eventually_pure]
  · apply ProbabilityMeasure.toMeasure_injective
    change (Measure.dirac a ⊗ₘ Kernel.const _ (ν : Measure Ω)).map (snocEquiv Ω n) =
      (ν : Measure Ω).map (fun w ↦ Fin.snoc a w)
    rw [Measure.compProd_const, Measure.dirac_prod,
      Measure.map_map (snocEquiv Ω n).measurable measurable_prodMk_left]
    rfl

omit [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F] [StandardBorelSpace Ω]
  [Nonempty Ω] in
/-- If the Dirac law of a history is a prior, an allowed law of the next state, appended to that
history, is a prior. -/
theorem map_snoc_mem_productPriors [MeasurableSingletonClass Ω] {n : ℕ} {a : Fin n → Ω}
    (ha : (⟨Measure.dirac a, inferInstance⟩ : ProbabilityMeasure (Fin n → Ω)) ∈ productPriors 𝒟 n)
    {ν : ProbabilityMeasure Ω} (hν : (a, ν) ∈ 𝒟 n) :
    ν.map (fun w ↦ Fin.snoc a w) ∈ productPriors 𝒟 (n + 1) := by
  obtain ⟨R, hR, -, he⟩ := exists_extendPriors_dirac ha hν
  exact ⟨R, hR, he⟩

omit [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F] [StandardBorelSpace Ω]
  [Nonempty Ω] in
/-- An allowed Dirac step after a Dirac prior is a Dirac prior. -/
theorem dirac_snoc_mem_productPriors [MeasurableSingletonClass Ω] {n : ℕ} {a : Fin n → Ω}
    (ha : (⟨Measure.dirac a, inferInstance⟩ : ProbabilityMeasure (Fin n → Ω)) ∈ productPriors 𝒟 n)
    {w : Ω} (hw : (a, (⟨Measure.dirac w, inferInstance⟩ : ProbabilityMeasure Ω)) ∈ 𝒟 n) :
    (⟨Measure.dirac (Fin.snoc a w), inferInstance⟩ : ProbabilityMeasure (Fin (n + 1) → Ω)) ∈
      productPriors 𝒟 (n + 1) := by
  have h : (⟨Measure.dirac (Fin.snoc a w), inferInstance⟩ :
        ProbabilityMeasure (Fin (n + 1) → Ω)) =
      ProbabilityMeasure.map ⟨Measure.dirac w, inferInstance⟩ (fun w ↦ Fin.snoc a w) :=
    ProbabilityMeasure.toMeasure_injective (Measure.map_dirac' (measurable_finSnoc a) w).symm
  exact h ▸ map_snoc_mem_productPriors ha hw

omit [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F] [StandardBorelSpace Ω]
  [Nonempty Ω] in
/-- If the Dirac law of a history is a prior and a pricing law, an allowed law of the next state
under which the next increment is integrable and centred, appended to that history, is a pricing
law. -/
theorem map_snoc_mem_productPricing [MeasurableSingletonClass Ω] {n : ℕ} {a : Fin n → Ω}
    (ha : (⟨Measure.dirac a, inferInstance⟩ : ProbabilityMeasure (Fin n → Ω)) ∈ productPriors 𝒟 n)
    (hp : (⟨Measure.dirac a, inferInstance⟩ : ProbabilityMeasure (Fin n → Ω)) ∈
      productPricing 𝒟 Y n)
    {ν : ProbabilityMeasure Ω} (hν : (a, ν) ∈ 𝒟 n)
    (hI : Integrable (fun w ↦ Y n (a, w)) (ν : Measure Ω))
    (h0 : ∫ w, Y n (a, w) ∂(ν : Measure Ω) = 0) :
    ν.map (fun w ↦ Fin.snoc a w) ∈ productPricing 𝒟 Y (n + 1) := by
  obtain ⟨R, hR, hRe, he⟩ := exists_extendPriors_dirac ha hν
  refine ⟨R, ⟨_, hp, Kernel.const _ (ν : Measure Ω), inferInstance, ?_, hRe, R, hR,
    Measure.AbsolutelyContinuous.rfl⟩, he⟩
  change ∀ᵐ x ∂Measure.dirac a, (x, ν) ∈ localPricingGraph (𝒟 n) (Y n)
  rw [ae_dirac_eq, Filter.eventually_pure]
  exact ⟨hI, h0, ν, hν, Measure.AbsolutelyContinuous.rfl⟩

end MathFinLib.Nondominated
