/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, axknxla
-/
module

public import MathFinLib.Probability.Discrete.WaldIdentity
public import MathFinLib.Probability.Jumps.PoissonPgf

/-!
# The compound sum `∑_{i<N} Xᵢ`

The aggregate loss of a compound model is the sum of the first `N` summands, `N` a random count:
`compoundSum N X ω = ∑_{i<N ω} X i ω`. The collective risk model, the jump part of a
jump-diffusion and the aggregate claims of the Cramér–Lundberg process all read it as the same
object. This file holds the definition and the facts about it that need nothing but the sum
itself and, for its mean, an independent count:

* it is measurable as a function of the count and the summands (`measurable_sum_range_marks`,
  `measurable_compoundSum`);
* lattice summands have a lattice sum (`ae_lattice_compoundSum`);
* for an integrable count independent of identically distributed integrable summands the sum is
  integrable with mean `𝔼[N]·𝔼[X₀]` (`integral_compoundSum_of_indepFun`): Wald's identity, for the
  information that holds the count from the start.

The model the sum is taken in, a `Poisson(Λ)` count independent of i.i.d. summands, is one
structure (`IsCompoundPoisson`) that the compound-Poisson laws, moments and moment-generating
functions read; `JumpDiffusionHyp` carries it as a part (`JumpDiffusionHyp.isCompoundPoisson`).

The moment generating function of the sum is in `Probability/Jumps/CompoundPoissonMGF.lean`,
its risk in `Risk/CompoundPoissonCVaR.lean`.

## Main definitions

* `compoundSum N X`: the compound sum `ω ↦ ∑_{i<N ω} X i ω`.
* `IsCompoundPoisson μ Λ N X`: the compound-Poisson random sum, a `Poisson(Λ)` count independent of
  i.i.d. summands.

## Main results

* `integral_compoundSum_of_indepFun`: the mean of a random sum with an independent count.
* `integrable_compoundPoisson`: the compound sum of a Poisson count is integrable.
* `ae_lattice_compoundSum`: lattice summands have a lattice compound sum.

## References

* [Klugman, Panjer and Willmot, *Loss Models*][KlugmanPanjerWillmot], Ch. 9

## Tags

compound sum, random sum, compound Poisson, aggregate loss, Wald identity, collective risk model,
MSC 60G50, MSC 91G05, JEL G22
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- The **compound sum** `∑_{i < N ω} X i ω` of the claims `X i` up to the random count `N`: the
aggregate loss of a compound-Poisson (or any compound) model. -/
def compoundSum {Ω : Type*} (N : Ω → ℕ) (X : ℕ → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range (N ω), X i ω

/-- The compound sum at `ω` is the sum of the first `N ω` summands. -/
theorem compoundSum_apply {Ω : Type*} (N : Ω → ℕ) (X : ℕ → Ω → ℝ) (ω : Ω) :
    compoundSum N X ω = ∑ i ∈ Finset.range (N ω), X i ω := rfl

/-- The sum of a function of the first `n` marks is measurable in `n` and the marks together: the
count takes countably many values. -/
lemma measurable_sum_range_marks {α E : Type*} [MeasurableSpace α] [AddCommMonoid E]
    [MeasurableSpace E] [MeasurableAdd₂ E] {g : α → E} (hg : Measurable g) :
    Measurable fun p : ℕ × (ℕ → α) ↦ ∑ i ∈ Finset.range p.1, g (p.2 i) := by
  refine measurable_from_prod_countable_right fun n ↦ ?_
  change Measurable fun y : ℕ → α ↦ ∑ i ∈ Finset.range n, g (y i)
  exact Finset.measurable_fun_sum _ fun i _ ↦ hg.comp (measurable_pi_apply i)

/-- The sum of the first `n` summands is measurable as a function of the count `n` and the
summands. -/
lemma measurable_sum_range_prod :
    Measurable fun p : ℕ × (ℕ → ℝ) ↦ ∑ i ∈ Finset.range p.1, p.2 i :=
  measurable_sum_range_marks measurable_id

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {N : Ω → ℕ} {X : ℕ → Ω → ℝ}

/-- The compound sum of measurable summands up to a measurable count is measurable. -/
lemma measurable_compoundSum (hN : Measurable N) (hX : ∀ i, Measurable (X i)) :
    Measurable (compoundSum N X) :=
  measurable_sum_range_prod.comp (hN.prodMk (Measurable.of_eval hX))

/-- **The compound-Poisson random sum model**: a `Poisson(Λ)` count `N` independent of the whole
sequence of summands `Xᵢ`, which are independent and identically distributed. Then `∑_{i<N} Xᵢ` is a
compound-Poisson variable (`IsCompoundPoisson.hasLaw_compoundSum` in
`Probability/Jumps/CompoundPoissonLaw.lean`). -/
structure IsCompoundPoisson (μ : Measure Ω) (Λ : ℝ≥0) (N : Ω → ℕ) (X : ℕ → Ω → ℝ) : Prop where
  hasLaw_N : HasLaw N (poissonMeasure Λ) μ
  iIndepFun_X : iIndepFun X μ
  identDistrib_X : ∀ i, IdentDistrib (X i) (X 0) μ μ
  indepFun_N_X : IndepFun N (fun ω i ↦ X i ω) μ

namespace IsCompoundPoisson

variable {Λ : ℝ≥0}

/-- The summands are jointly a.e.-measurable. -/
lemma aemeasurable_X (h : IsCompoundPoisson μ Λ N X) : AEMeasurable (fun ω i ↦ X i ω) μ :=
  .of_eval fun i ↦ (h.identDistrib_X i).aemeasurable_fst

/-- The model lives on a probability space. -/
lemma isProbabilityMeasure (h : IsCompoundPoisson μ Λ N X) : IsProbabilityMeasure μ :=
  h.iIndepFun_X.isProbabilityMeasure

end IsCompoundPoisson

/-- **Lattice summands have a lattice compound sum**: if every summand `Xᵢ` lies in `hℤ` almost
surely, so does `∑_{i<N} Xᵢ`. -/
theorem ae_lattice_compoundSum {h : ℝ} (hlat : ∀ i, ∀ᵐ ω ∂μ, ∃ k : ℤ, X i ω = k * h) :
    ∀ᵐ ω ∂μ, ∃ n : ℤ, compoundSum N X ω = n * h := by
  filter_upwards [ae_all_iff.2 hlat] with ω hω
  have (m : ℕ) : ∃ n : ℤ, ∑ i ∈ Finset.range m, X i ω = n * h := by
    induction m with
    | zero => exact ⟨0, by simp⟩
    | succ m ih =>
      obtain ⟨n, hn⟩ := ih
      obtain ⟨k, hk⟩ := hω m
      exact ⟨n + k, by rw [Finset.sum_range_succ, hn, hk]; push_cast; ring⟩
  exact this (N ω)

/-- **The mean of a random sum with an independent count** is `𝔼[N]·𝔼[X₀]`, and the sum is
integrable: the count `N` is integrable and independent of each of the identically distributed
integrable summands. It is Wald's identity (`integral_sum_range_stoppingTime`) for the information
that holds `N` from the start, in which `N` is a stopping time. No independence between the summands
is assumed. -/
theorem integral_compoundSum_of_indepFun [IsProbabilityMeasure μ]
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hX : Integrable (X 0) μ) (hN : AEMeasurable N μ)
    (hNi : Integrable (fun ω ↦ (N ω : ℝ)) μ) (hNX : ∀ i, IndepFun N (X i) μ) :
    Integrable (compoundSum N X) μ ∧
      ∫ ω, compoundSum N X ω ∂μ = (∫ ω, (N ω : ℝ) ∂μ) * ∫ ω, X 0 ω ∂μ := by
  have hXm (i : ℕ) : AEMeasurable (X i) μ := (hident i).aemeasurable_fst
  have hXe (i : ℕ) : IdentDistrib (X i) ((hXm i).mk (X i)) μ μ :=
    .of_ae_eq (hXm i) (hXm i).ae_eq_mk
  have hS : compoundSum (hN.mk N) (fun i ↦ (hXm i).mk (X i)) =ᵐ[μ] compoundSum N X := by
    filter_upwards [hN.ae_eq_mk, ae_all_iff.2 fun i ↦ (hXm i).ae_eq_mk] with ω h1 h2
    simp only [compoundSum, ← h1, ← h2]
  have hNe : (fun ω ↦ (N ω : ℝ)) =ᵐ[μ] fun ω ↦ ((hN.mk N ω : ℕ) : ℝ) :=
    hN.ae_eq_mk.fun_comp (Nat.cast : ℕ → ℝ)
  let 𝓕 : Filtration ℕ mΩ :=
    ⟨fun _ ↦ MeasurableSpace.comap (hN.mk N) inferInstance, monotone_const,
      fun _ ↦ hN.measurable_mk.comap_le⟩
  obtain ⟨hi, he⟩ := integral_sum_range_stoppingTime (𝓕 := 𝓕)
    (τ := fun ω ↦ ((hN.mk N ω : ℕ) : WithTop ℕ)) (X := fun i ↦ (hXm i).mk (X i))
    (fun i ↦ (hXm i).measurable_mk)
    (fun i ↦ (IndepFun_iff_Indep _ _ _).1 ((hNX i).congr hN.ae_eq_mk (hXm i).ae_eq_mk).symm)
    (fun i ↦ ((hXe i).symm.trans (hident i)).trans (hXe 0)) (hX.congr (hXm 0).ae_eq_mk)
    (fun i ↦ ⟨{n | (n : WithTop ℕ) ≤ i}, .of_discrete, rfl⟩)
    (.of_forall fun _ ↦ WithTop.coe_ne_top) (hNi.congr hNe)
  refine ⟨Integrable.congr hi hS, ?_⟩
  rw [← integral_congr_ae hS, integral_congr_ae hNe, integral_congr_ae (hXm 0).ae_eq_mk]
  exact he

/-- **The compound-Poisson aggregate loss is integrable.** For a claim count `N ∼ Poisson(Λ)`
independent of identically distributed integrable claims, `∑_{i<N} Xᵢ` is integrable. No
independence between the claims is assumed. -/
theorem integrable_compoundPoisson [IsProbabilityMeasure μ] {Λ : ℝ≥0}
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hX : Integrable (X 0) μ)
    (hN : HasLaw N (poissonMeasure Λ) μ) (hNX : IndepFun N (fun ω i ↦ X i ω) μ) :
    Integrable (compoundSum N X) μ :=
  (integral_compoundSum_of_indepFun hident hX hN.aemeasurable
    (hN.integrable_comp (PoissonPgf.integrable_natCast_poissonMeasure Λ))
    fun i ↦ hNX.comp measurable_id (measurable_pi_apply i)).1

end MathFinLib
