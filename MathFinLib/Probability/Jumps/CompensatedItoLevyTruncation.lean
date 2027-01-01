/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Analysis.DominatedConvergence
public import MathFinLib.Probability.Analysis.LpIndicator
public import MathFinLib.Probability.Jumps.PoissonCompensatedProcess

/-!
# Finite-intensity mark truncations of the compensated integral

A measurable restriction on the marks preserves the closed domain of the compensated-Poisson
operator. The difference of the full and truncated stochastic integrals has second moment
bounded by the squared integrand energy on the excluded marks, uniformly in the time slab.

## Main definitions

* `levyMarkClip`: restriction of the closed integrand domain to a measurable set of marks.

## Main results

* `indicator_mem_levyClosure`: the ambient `L²` mark restriction preserves the closed domain.
* `exists_levyMarkClip_simple`: restriction on the marks of an elementary integrand is elementary.
* `norm_levySlabIntegral_sub_markClip_sq_le`: the stochastic truncation error is bounded by
  the second-moment tail, without a first-moment bound.
* `tendsto_levyMarkClip`: an increasing exhaustion of the marks gives convergence in the
  integrand domain, hence for every slab and uniformly in the slabs in `L²`.

## References

* [D. Applebaum, *Lévy Processes and Stochastic Calculus*][Applebaum2009], §4.2

## Tags

compensated Poisson integral, mark truncation, square integrability, MSC 60H05, MSC 60G51
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory Filter Set
open scoped ENNReal Topology

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]

private def markBoxClip (A : Set E) (b : ℝ × ℝ × Set E) : ℝ × ℝ × Set E :=
  (b.1, b.2.1, b.2.2 ∩ A)

private noncomputable def markClipSimple (N : PoissonRandomMeasure P ν) {A : Set E}
    (hA : MeasurableSet A) (V : levySimpleModule N) : levySimpleModule N := by
  refine ⟨Finsupp.mapDomain (markBoxClip A) V.1, ?_⟩
  unfold Finsupp.mapDomain Finsupp.sum
  refine Submodule.sum_mem _ fun b hb ↦ ?_
  obtain ⟨C, _, hC⟩ := V.2.bound_coe
  exact isLevySimple_single N (markBoxClip A b) (V.2.measurable_coe b)
    ((V.2.markMeasurable b hb).inter hA)
    (measure_ne_top_of_subset inter_subset_left (V.2.markFinite b hb)) (hC b)

private theorem embFun_markClipSimple (N : PoissonRandomMeasure P ν) {A : Set E}
    (hA : MeasurableSet A) (V : levySimpleModule N) (p : Ω × (ℝ × E)) :
    embFun N (markClipSimple N hA V) p = (A.indicator (fun _ ↦ (1 : ℝ)) p.2.2) * embFun N V p := by
  unfold embFun
  change ((Finsupp.mapDomain (markBoxClip A) V.1).sum fun b φ (q : Ω × (ℝ × E)) ↦
    φ q.1 * (indexBox b).indicator (fun _ ↦ (1 : ℝ)) q.2) p = _
  rw [Finsupp.sum_mapDomain_index (fun b ↦ by funext q; simp)
    (fun b f g ↦ by funext q; simp [add_mul])]
  simp only [Finsupp.sum, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have he : p.2 ∈ indexBox (markBoxClip A b) ↔ p.2 ∈ indexBox b ∧ p.2.2 ∈ A := by
    simp only [markBoxClip, indexBox, mem_prod, mem_inter_iff, and_assoc]
  by_cases h : p.2.2 ∈ A <;> by_cases hb : p.2 ∈ indexBox b <;> simp [h, hb, he]

private theorem indicator_emb_eq_markClipSimple (N : PoissonRandomMeasure P ν) {A : Set E}
    (hA : MeasurableSet A) (V : levySimpleModule N) :
    indicatorLpTwoCLM ((measurable_snd.comp measurable_snd) hA) (emb N V)
      = emb N (markClipSimple N hA V) := by
  rw [indicatorLpTwoCLM_eq_iff]
  filter_upwards [(memLp_embFun N V).coeFn_toLp,
    (memLp_embFun N (markClipSimple N hA V)).coeFn_toLp] with p h hp
  change emb N V p = _ at h
  change emb N (markClipSimple N hA V) p = _ at hp
  rw [hp, embFun_markClipSimple]
  by_cases ha : p.2.2 ∈ A
  · have ha' : p ∈ (Prod.snd ∘ Prod.snd : Ω × (ℝ × E) → E) ⁻¹' A := ha
    rw [indicator_of_mem ha, one_mul, indicator_of_mem ha', h]
  · have ha' : p ∉ (Prod.snd ∘ Prod.snd : Ω × (ℝ × E) → E) ⁻¹' A := ha
    rw [indicator_of_notMem ha, zero_mul, indicator_of_notMem ha']

/-- Multiplying by a measurable mark indicator preserves the closed integrand domain. -/
theorem indicator_mem_levyClosure (N : PoissonRandomMeasure P ν) {A : Set E}
    (hA : MeasurableSet A) (H : levyClosure N) :
    indicatorLpTwoCLM ((measurable_snd.comp measurable_snd) hA) H.1 ∈ levyClosure N := by
  have hS : MeasurableSet ((fun p : Ω × (ℝ × E) ↦ p.2.2) ⁻¹' A) :=
    (measurable_snd.comp measurable_snd) hA
  refine (embCorestrict_denseRange N).induction_on
    (p := fun G ↦ indicatorLpTwoCLM hS G.1 ∈ levyClosure N) H
    ((Submodule.isClosed_topologicalClosure _).preimage
      ((indicatorLpTwoCLM hS).continuous.comp continuous_subtype_val)) fun V ↦ ?_
  change indicatorLpTwoCLM ((measurable_snd.comp measurable_snd) hA) (emb N V) ∈ levyClosure N
  rw [indicator_emb_eq_markClipSimple]
  exact (embCorestrict N (markClipSimple N hA V)).2

/-- The closed domain of the compensated-Poisson integral is stable under restricting the marks.
`A` need not have finite intensity. -/
noncomputable def levyMarkClip (N : PoissonRandomMeasure P ν) {A : Set E} (hA : MeasurableSet A)
    (H : levyClosure N) : levyClosure N :=
  ⟨indicatorLpTwoCLM ((measurable_snd.comp measurable_snd) hA) H.1,
    indicator_mem_levyClosure N hA H⟩

/-- A simple integrand restricted to a measurable mark set has a simple representative,
obtained by intersecting each box's mark component with that set. -/
theorem exists_levyMarkClip_simple (N : PoissonRandomMeasure P ν) {A : Set E}
    (hA : MeasurableSet A) (V : levySimpleModule N) :
    ∃ W : levySimpleModule N, levyMarkClip N hA (embCorestrict N V) = embCorestrict N W ∧
      ∀ p, embFun N W p =
        ((fun q : Ω × (ℝ × E) ↦ q.2.2) ⁻¹' A).indicator (embFun N V) p := by
  refine ⟨markClipSimple N hA V, Subtype.ext (indicator_emb_eq_markClipSimple N hA V), fun p ↦ ?_⟩
  rw [embFun_markClipSimple]
  by_cases hp : p.2.2 ∈ A <;> simp [hp]

/-- Complementary restrictions account for the full integrand. -/
theorem sub_levyMarkClip (N : PoissonRandomMeasure P ν) {A : Set E} (hA : MeasurableSet A)
    (H : levyClosure N) : H - levyMarkClip N hA H = levyMarkClip N hA.compl H := by
  apply Subtype.ext
  change H.1 - (levyMarkClip N hA H).1 = (levyMarkClip N hA.compl H).1
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub H.1 (levyMarkClip N hA H).1,
    coeFn_indicatorLpTwoCLM ((measurable_snd.comp measurable_snd) hA) H.1,
    coeFn_indicatorLpTwoCLM ((measurable_snd.comp measurable_snd) hA.compl) H.1] with p h hs ht
  change (levyMarkClip N hA H).1 p = _ at hs
  change (levyMarkClip N hA.compl H).1 p = _ at ht
  rw [h, Pi.sub_apply, hs, ht]
  by_cases hp : p.2.2 ∈ A <;> simp [hp]

/-- The second moment of the error after keeping the marks in `A` is bounded by the
integrand's energy on the discarded marks. The estimate does not depend on the slab. -/
theorem norm_levySlabIntegral_sub_markClip_sq_le (N : PoissonRandomMeasure P ν)
    {A : Set E} (hA : MeasurableSet A) (H : levyClosure N) (a c : ℝ) :
    ‖levySlabIntegral N a c H - levySlabIntegral N a c (levyMarkClip N hA H)‖ ^ 2
      ≤ ∫ p in (fun p : Ω × (ℝ × E) ↦ p.2.2) ⁻¹' Aᶜ, (H.1 p) ^ 2
        ∂(P.prod (referenceIntensity ν)) := by
  rw [← map_sub, sub_levyMarkClip N hA H]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_levySlabIntegral_le N a c _) 2).trans_eq ?_
  rw [← Submodule.norm_coe]
  exact indicatorLpTwoCLM_norm_sq ((measurable_snd.comp measurable_snd) hA.compl) H.1

/-- Exhausting the marks gives convergence in the stochastic integrand space, even when the
integrand has infinite first moment. Each set in `spanningSets ν` has finite intensity. -/
theorem tendsto_levyMarkClip (N : PoissonRandomMeasure P ν) (H : levyClosure N)
    {A : ℕ → Set E} (hA : ∀ n, MeasurableSet (A n)) (hmono : Monotone A)
    (hcover : ⋃ n, A n = univ) :
    Tendsto (fun n ↦ levyMarkClip N (hA n) H) atTop (𝓝 H) := by
  let S (n : ℕ) := (fun p : Ω × (ℝ × E) ↦ p.2.2) ⁻¹' A n
  have hS (n : ℕ) : MeasurableSet (S n) := (measurable_snd.comp measurable_snd) (hA n)
  have hlim (p : Ω × (ℝ × E)) : Tendsto (fun n ↦ (S n).indicator ⇑H.1 p) atTop (𝓝 (H.1 p)) := by
    obtain ⟨n, hn⟩ := mem_iUnion.1 (show p.2.2 ∈ ⋃ n, A n by rw [hcover]; trivial)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop n] with k hk
    exact (indicator_of_mem (show p ∈ S k from hmono hk hn) ⇑H.1).symm
  refine tendsto_subtype_rng.2 ?_
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mpr
  refine (tendsto_eLpNorm_sub_of_dominated_convergence (by simp) _
    (fun n ↦ (Lp.memLp H.1).aestronglyMeasurable.indicator (hS n)) (Lp.memLp H.1).norm
    (fun _ ↦ ae_of_all _ fun p ↦ norm_indicator_le_norm_self ⇑H.1 p)
    (ae_of_all _ hlim)).congr fun n ↦ ?_
  exact eLpNorm_congr_ae ((coeFn_indicatorLpTwoCLM (hS n) H.1).symm.sub .rfl)

/-- The `L²` convergence of all the time slabs is uniform in their endpoints. -/
theorem eventually_norm_levySlabIntegral_sub_markClip_lt (N : PoissonRandomMeasure P ν)
    (H : levyClosure N) {A : ℕ → Set E} (hA : ∀ n, MeasurableSet (A n))
    (hmono : Monotone A) (hcover : ⋃ n, A n = univ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ a c, ‖levySlabIntegral N a c H
      - levySlabIntegral N a c (levyMarkClip N (hA n) H)‖ < ε := by
  filter_upwards [(Metric.tendsto_nhds.1 (tendsto_levyMarkClip N H hA hmono hcover)) ε hε]
    with n hn a c
  rw [dist_comm, dist_eq_norm] at hn
  rw [← map_sub]
  exact (norm_levySlabIntegral_le N a c _).trans_lt hn

end MathFinLib
