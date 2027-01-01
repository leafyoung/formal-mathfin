/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Jumps.CompensatedItoLevyTruncation
public import MathFinLib.Probability.Jumps.PoissonStochasticIntegral

/-!
# Agreement of compensated integrals on finite-intensity slabs

For a predictable marked field represented by an element of the existing compensated-Poisson
`L²` domain, the finite-intensity truncation agrees with the pathwise compensated mark integral.
The proof first evaluates the elementary marked integral, then transfers `L²` approximation on
the finite slab to `L¹` approximation of both integrals by the compensation formula.

## Main results

* `PoissonRandomMeasure.integrableOn_ae_and_markClip_agreement`: the pathwise integrals exist
  and the two compensated integrals agree on each finite-intensity slab.

## References

* [D. Applebaum, *Lévy Processes and Stochastic Calculus*][Applebaum2009], §4.2

## Tags

compensated Poisson integral, predictable marks, intensity, stochastic integration, MSC 60H05
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

variable {Ω E : Type*} [mΩ : MeasurableSpace Ω] [mE : MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]
  {𝓕 : Filtration ℝ≥0 mΩ}

private abbrev ambientField (G : (ℝ≥0 × Ω) × E → ℝ) (p : Ω × (ℝ × E)) : ℝ :=
  G (markPoint p.1 p.2)

private theorem measurable_ambientField {G : (ℝ≥0 × Ω) × E → ℝ}
    (hG : Measurable[𝓕.predictable.prod mE] G) : Measurable (ambientField G) :=
  (hG.mono (prod_predictable_le 𝓕) le_rfl).comp measurable_markPoint_uncurry

private noncomputable def simpleMarkedField (N : PoissonRandomMeasure P ν) (W : levySimpleModule N)
    (q : (ℝ≥0 × Ω) × E) : ℝ := embFun N W (q.1.2, ((q.1.1 : ℝ), q.2))

private theorem simpleMarkedField_markPoint (N : PoissonRandomMeasure P ν) (W : levySimpleModule N)
    (ω : Ω) (z : ℝ × E) (hz : 0 ≤ z.1) :
    simpleMarkedField N W (markPoint ω z) = embFun N W (ω, z) := by
  rcases z with ⟨s, e⟩
  simp only [simpleMarkedField, markPoint, Real.coe_toNNReal _ hz]

private theorem measurable_simpleMarkedField (N : PoissonRandomMeasure P ν)
    (h𝓕 : ∀ u, N.history u ≤ 𝓕 u) (W : levySimpleModule N)
    (hstart : ∀ b ∈ W.1.support, 0 ≤ b.1) :
    Measurable[𝓕.predictable.prod mE] (simpleMarkedField N W) := by
  have measurable_timeBox {a b : ℝ≥0} {φ : Ω → ℝ} (hφ : Measurable[𝓕 a] φ) :
      Measurable[𝓕.predictable] (fun p : ℝ≥0 × Ω ↦ (Ioc a b).indicator (fun _ ↦ φ p.2) p.1) := by
    intro B hB
    have hE : (fun p : ℝ≥0 × Ω ↦ (Ioc a b).indicator (fun _ ↦ φ p.2) p.1) ⁻¹' B =
        (Ioc a b ×ˢ (φ ⁻¹' B)) ∪ ((Ioc a b ×ˢ (univ : Set Ω))ᶜ ∩ (fun _ ↦ (0 : ℝ)) ⁻¹' B) := by
      ext p
      by_cases hp : p.1 ∈ Ioc a b <;> simp [hp]
    rw [hE]
    exact (measurableSet_predictable_Ioc_prod a b (hφ hB)).union
      ((measurableSet_predictable_Ioc_prod a b MeasurableSet.univ).compl.inter
        (measurable_const hB))
  let _ : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
  classical
  change Measurable (fun q : (ℝ≥0 × Ω) × E ↦ embFun N W (q.1.2, ((q.1.1 : ℝ), q.2)))
  simp only [embFun, Finsupp.sum, Finset.sum_apply]
  refine Finset.measurable_fun_sum _ fun b hb ↦ ?_
  by_cases hst : b.1 < b.2.1
  · have h0 := hstart b hb
    have h1 : 0 ≤ b.2.1 := h0.trans hst.le
    have hle := h𝓕 b.1.toNNReal
    change N.pastFiltration ((b.1.toNNReal : ℝ≥0) : ℝ) ≤ 𝓕 b.1.toNNReal at hle
    rw [Real.coe_toNNReal _ h0] at hle
    have hφ := (W.2.measurable_coe b).mono hle le_rfl
    have ht := measurable_timeBox (b := b.2.1.toNNReal) hφ
    have hm : Measurable (b.2.2.indicator (fun _ : E ↦ (1 : ℝ))) :=
      measurable_const.indicator (W.2.markMeasurable b hb)
    have hmeas : Measurable (fun p : (ℝ≥0 × Ω) × E ↦
        (Ioc b.1.toNNReal b.2.1.toNNReal).indicator
          (fun _ ↦ W.1 b p.1.2) p.1.1 * b.2.2.indicator (fun _ ↦ (1 : ℝ)) p.2) :=
      (ht.comp measurable_fst).mul (hm.comp measurable_snd)
    convert hmeas using 1
    funext p
    have he : p.1.1 ∈ Ioc b.1.toNNReal b.2.1.toNNReal ↔
        (p.1.1 : ℝ) ∈ Ioc b.1 b.2.1 := by
      simp only [mem_Ioc, ← NNReal.coe_lt_coe, ← NNReal.coe_le_coe,
        Real.coe_toNNReal _ h0, Real.coe_toNNReal _ h1]
    by_cases hp : (p.1.1 : ℝ) ∈ Ioc b.1 b.2.1 <;> by_cases hq : p.2 ∈ b.2.2 <;>
      simp [Function.comp_apply, indexBox, he, hp, hq]
  · have he : indexBox b = ∅ := by simp [indexBox, Ioc_eq_empty hst]
    simpa only [he, indicator_empty, Pi.zero_apply, mul_zero] using
      (measurable_const (a := (0 : ℝ)))

private theorem intAssembly_ae_eq_compensatedMarkedField (N : PoissonRandomMeasure P ν)
    (W : levySimpleModule N) (t : ℝ≥0)
    (hout : ∀ p : Ω × (ℝ × E), p.2 ∉ Ioc (0 : ℝ) t ×ˢ (univ : Set E) → embFun N W p = 0) :
    ⇑(intAssembly N W) =ᵐ[P] compensatedMarkIntegral N.N ν (simpleMarkedField N W) t := by
  have hbox (b : ℝ × ℝ × Set E) (hb : b ∈ W.1.support) : MeasurableSet (indexBox b) :=
    measurableSet_Ioc.prod (W.2.markMeasurable b hb)
  have hν (b : ℝ × ℝ × Set E) (hb : b ∈ W.1.support) :
      referenceIntensity ν (indexBox b) ≠ ⊤ := referenceIntensity_box_ne_top (W.2.markFinite b hb)
  filter_upwards [intAssembly_ae_eq N W, (eventually_all_finset _).2 fun b hb ↦
    ae_count_ne_top N (hbox b hb) (hν b hb)] with ω hi hcount
  have hEval (μ : Measure (ℝ × E)) (hμ : ∀ b ∈ W.1.support, μ (indexBox b) ≠ ⊤) :
      (∫ z in Ioc (0 : ℝ) t ×ˢ univ, simpleMarkedField N W (markPoint ω z) ∂μ) =
        ∑ b ∈ W.1.support, W.1 b ω * (μ (indexBox b)).toReal := by
    calc
      _ = ∫ z in Ioc (0 : ℝ) t ×ˢ univ, embFun N W (ω, z) ∂μ :=
        setIntegral_congr_fun (measurableSet_Ioc.prod .univ) fun z hz ↦
          simpleMarkedField_markPoint N W ω z hz.1.1.le
      _ = ∫ z, embFun N W (ω, z) ∂μ :=
        setIntegral_eq_integral_of_ae_compl_eq_zero (ae_of_all _ fun z hz ↦ hout (ω, z) hz)
      _ = _ := by
        simp only [embFun, Finsupp.sum, Finset.sum_apply]
        rw [integral_finsetSum _ fun b hb ↦ ((integrable_indicator_iff (hbox b hb)).2
          (integrableOn_const (hs := hμ b hb))).const_mul _]
        refine Finset.sum_congr rfl fun b hb ↦ ?_
        rw [integral_const_mul, integral_indicator_const _ (hbox b hb), smul_eq_mul, mul_one,
          measureReal_def]
  rw [hi]
  simp only [compensatedMarkIntegral, markIntegral, hEval _ hcount, hEval _ hν, intSum,
    Finsupp.sum, Finset.sum_apply, PoissonRandomMeasure.compensated, mul_sub,
    Finset.sum_sub_distrib]

private noncomputable def intensityMean (P : Measure Ω) (ν : Measure E) (t : ℝ≥0)
    (G : (ℝ≥0 × Ω) × E → ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ∫⁻ z in Ioc (0 : ℝ) t ×ˢ univ, ‖G (markPoint ω z)‖ₑ ∂referenceIntensity ν ∂P

omit [IsProbabilityMeasure P] in
private theorem intensityMean_eq_eLpNorm {A : Set E} (hA : MeasurableSet A) (t : ℝ≥0)
    {G : (ℝ≥0 × Ω) × E → ℝ} (hG : Measurable[𝓕.predictable.prod mE] G)
    (hGA : ∀ p, p.2 ∉ A → G p = 0) :
    intensityMean P ν t G =
      eLpNorm (ambientField G) 1
        (P.prod ((referenceIntensity ν).restrict (Ioc (0 : ℝ) t ×ˢ A))) := by
  have hm := measurable_ambientField hG
  rw [intensityMean, eLpNorm_one_eq_lintegral_eNorm hm.aestronglyMeasurable,
    lintegral_prod (fun p : Ω × (ℝ × E) ↦ ‖ambientField G p‖ₑ)
      (continuous_eNorm.measurable.comp hm).aemeasurable]
  refine lintegral_congr fun ω ↦ ?_
  rw [← lintegral_indicator (measurableSet_Ioc.prod (MeasurableSet.univ (α := E))),
    ← lintegral_indicator (measurableSet_Ioc.prod hA)]
  refine lintegral_congr fun z ↦ ?_
  by_cases ht : z.1 ∈ Ioc (0 : ℝ) t <;> by_cases hz : z.2 ∈ A
  · simp [ht, hz, ambientField]
  · simp [ht, hz, ambientField, hGA (markPoint ω z) hz]
  · simp [ht, ambientField]
  · simp [ht, ambientField]

private theorem eLpNorm_compensatedMarkIntegral_sub_le {m : Ω → Measure (ℝ × E)}
    (hN : HasJumpIntensity 𝓕 P m ν)
    (t : ℝ≥0) {G K : (ℝ≥0 × Ω) × E → ℝ} (hG : Measurable[𝓕.predictable.prod mE] G)
    (hK : Measurable[𝓕.predictable.prod mE] K) (hGi : intensityMean P ν t G ≠ ∞)
    (hKi : intensityMean P ν t K ≠ ∞) :
    eLpNorm (compensatedMarkIntegral m ν G t - compensatedMarkIntegral m ν K t) 1 P ≤
      2 * intensityMean P ν t (G - K) := by
  have href := hasJumpIntensity_referenceIntensity (ν := ν) 𝓕 P
  obtain ⟨hGm, hGI, -⟩ := hN.integrable_and_integral_eq hG hGi
  obtain ⟨hKm, hKI, -⟩ := hN.integrable_and_integral_eq hK hKi
  obtain ⟨hGr, hGR, -⟩ := href.integrable_and_integral_eq hG hGi
  obtain ⟨hKr, hKR, -⟩ := href.integrable_and_integral_eq hK hKi
  have hMe := hN.aestronglyMeasurable_lintegral_and_eq t
    (continuous_eNorm.measurable.comp (hG.sub hK))
  have hMeas : AEMeasurable
      (fun ω ↦ ∫⁻ z in Ioc (0 : ℝ) t ×ˢ univ, ‖(G - K) (markPoint ω z)‖ₑ ∂m ω) P :=
    (hMe.1.mono (𝓕.le t)).aemeasurable
  have hMean : (∫⁻ ω, ∫⁻ z in Ioc (0 : ℝ) t ×ˢ univ, ‖(G - K) (markPoint ω z)‖ₑ ∂m ω ∂P) =
      intensityMean P ν t (G - K) := hMe.2
  have hI : Integrable (compensatedMarkIntegral m ν G t - compensatedMarkIntegral m ν K t) P :=
    (hGI.sub hGR).sub (hKI.sub hKR)
  rw [eLpNorm_one_eq_lintegral_eNorm hI.aestronglyMeasurable]
  refine (lintegral_mono_ae (g := fun ω ↦
    (∫⁻ z in Ioc (0 : ℝ) t ×ˢ univ, ‖(G - K) (markPoint ω z)‖ₑ ∂m ω) +
      ∫⁻ z in Ioc (0 : ℝ) t ×ˢ univ, ‖(G - K) (markPoint ω z)‖ₑ ∂referenceIntensity ν)
    ?_).trans_eq ?_
  · filter_upwards [hGm, hKm, hGr, hKr] with ω hGmω hKmω hGrω hKrω
    have e (μ : Measure (ℝ × E))
        (h1 : IntegrableOn (fun z ↦ G (markPoint ω z)) (Ioc (0 : ℝ) t ×ˢ univ) μ)
        (h2 : IntegrableOn (fun z ↦ K (markPoint ω z)) (Ioc (0 : ℝ) t ×ˢ univ) μ) :
        (∫ z in Ioc (0 : ℝ) t ×ˢ univ, (G - K) (markPoint ω z) ∂μ) =
          (∫ z in Ioc (0 : ℝ) t ×ˢ univ, G (markPoint ω z) ∂μ) -
            ∫ z in Ioc (0 : ℝ) t ×ˢ univ, K (markPoint ω z) ∂μ :=
      integral_sub h1 h2
    simp only [compensatedMarkIntegral, Pi.sub_apply, markIntegral]
    rw [sub_sub_sub_comm, ← e _ hGmω hKmω, ← e _ hGrω hKrω]
    exact eNorm_sub_le.trans (add_le_add (eNorm_integral_le_lintegral_eNorm _)
      (eNorm_integral_le_lintegral_eNorm _))
  · rw [lintegral_add_left' hMeas, hMean]
    exact (two_mul (intensityMean P ν t (G - K))).symm

/-- For a predictable field represented by an element of the closed `L²` domain, restriction
to a set of finite intensity has a finite mean absolute intensity integral and finite pathwise
integrals on each time slab. The compensated difference agrees with the `L²` slab integral. -/
theorem PoissonRandomMeasure.integrableOn_ae_and_markClip_agreement
    (N : PoissonRandomMeasure P ν) (hN : HasJumpIntensity 𝓕 P N.N ν)
    (h𝓕 : ∀ u, N.history u ≤ 𝓕 u) {G : (ℝ≥0 × Ω) × E → ℝ}
    (hG : Measurable[𝓕.predictable.prod mE] G) (H : levyClosure N)
    (hH : ⇑H.1 =ᵐ[P.prod (referenceIntensity ν)] fun p ↦ G (markPoint p.1 p.2))
    {A : Set E} (hA : MeasurableSet A) (hAν : ν A ≠ ∞) (t : ℝ≥0) :
    (∫⁻ ω, ∫⁻ z in Ioc (0 : ℝ) t ×ˢ univ, ‖(univ ×ˢ A).indicator G (markPoint ω z)‖ₑ
      ∂referenceIntensity ν ∂P ≠ ∞) ∧
    (∀ᵐ ω ∂P, IntegrableOn (fun z ↦ G (markPoint ω z)) (Ioc (0 : ℝ) t ×ˢ A) (N.N ω)) ∧
    (∀ᵐ ω ∂P, IntegrableOn (fun z ↦ G (markPoint ω z)) (Ioc (0 : ℝ) t ×ˢ A)
      (referenceIntensity ν)) ∧
    compensatedMarkIntegral N.N ν ((univ ×ˢ A).indicator G) t =ᵐ[P]
      ⇑(levySlabIntegral N 0 t (levyMarkClip N hA H)) := by
  let S := Ioc (0 : ℝ) t ×ˢ A
  let μ := P.prod (referenceIntensity ν)
  let μS := P.prod ((referenceIntensity ν).restrict S)
  let Γ := (univ ×ˢ A).indicator G
  have hΓ : Measurable[𝓕.predictable.prod mE] Γ := by
    let _ : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
    exact hG.indicator (MeasurableSet.univ.prod hA)
  have hΓA (p : (ℝ≥0 × Ω) × E) (hp : p.2 ∉ A) : Γ p = 0 :=
    indicator_of_notMem (show p ∉ univ ×ˢ A from fun h ↦ hp h.2) G
  have hS : MeasurableSet S := measurableSet_Ioc.prod hA
  have hμSle : μS ≤ μ := Measure.prod_mono le_rfl Measure.restrict_le_self
  have : IsFiniteMeasure ((referenceIntensity ν).restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (referenceIntensity_box_ne_top hAν).lt_top⟩
  have : IsFiniteMeasure μS := inferInstanceAs
    (IsFiniteMeasure (P.prod ((referenceIntensity ν).restrict S)))
  have hSae : ∀ᵐ p ∂μS, p.2 ∈ S := by
    have e : μS = μ.restrict (univ ×ˢ S) := by
      simp only [μS, μ, ← Measure.prod_restrict, Measure.restrict_univ]
    rw [e]
    exact (ae_restrict_mem (MeasurableSet.univ.prod hS)).mono fun _ hp ↦ hp.2
  have hΓeq : ⇑H.1 =ᵐ[μS] ambientField Γ := by
    filter_upwards [hH.filter_mono (ae_mono hμSle), hSae] with p hp hSp
    rw [hp]
    exact (indicator_of_mem (show markPoint p.1 p.2 ∈ univ ×ˢ A from ⟨mem_univ _, hSp.2⟩) G).symm
  have hΓi : MemLp (ambientField Γ) 2 μS := ((Lp.memLp H.1).mono_measure hμSle).ae_eq hΓeq
  have hΓf : intensityMean P ν t Γ ≠ ∞ := by
    rw [intensityMean_eq_eLpNorm hA t hΓ hΓA]
    exact (hΓi.mono_exponent one_le_two).eLpNorm_lt_top.ne
  obtain ⟨u, hu, huLim⟩ := mem_closure_iff_seq_limit.1
    ((embCorestrict_denseRange N).closure_range.ge (mem_univ H))
  choose V hV using hu
  have hVlim : Tendsto (fun n ↦ embCorestrict N (V n)) atTop (𝓝 H) := by
    simpa only [hV] using huLim
  choose W hW hWval using fun n ↦ exists_levyMarkClip_simple N hA (V n)
  let Gn (n : ℕ) := simpleMarkedField N (clipSimple N 0 t (W n))
  have hGn (n : ℕ) : Measurable[𝓕.predictable.prod mE] (Gn n) :=
    measurable_simpleMarkedField N h𝓕 _ (clipSimple_support_start N 0 t (W n))
  have hGnA (n : ℕ) (p : (ℝ≥0 × Ω) × E) (hp : p.2 ∉ A) : Gn n p = 0 := by
    simp only [Gn, simpleMarkedField, embFun_clipSimple, hWval]
    rw [indicator_of_notMem (show (p.1.2, ((p.1.1 : ℝ), p.2)) ∉
      (fun q : Ω × (ℝ × E) ↦ q.2.2) ⁻¹' A from hp), mul_zero]
  have hGneq (n : ℕ) : ⇑(emb N (V n)) =ᵐ[μS] ambientField (Gn n) := by
    filter_upwards [((memLp_embFun N (V n)).coeFn_toLp).filter_mono (ae_mono hμSle), hSae]
      with p hp hSp
    change emb N (V n) p = embFun N (V n) p at hp
    rw [hp, show ambientField (Gn n) p = _ from simpleMarkedField_markPoint N _ _ _ hSp.1.1.le,
      embFun_clipSimple, indicator_of_mem (show p.2 ∈ Ioc (0 : ℝ) t ×ˢ (univ : Set E) from
        ⟨hSp.1, mem_univ _⟩), one_mul, hWval,
      indicator_of_mem (show p ∈ (fun q : Ω × (ℝ × E) ↦ q.2.2) ⁻¹' A from hSp.2)]
  have hGni (n : ℕ) : MemLp (ambientField (Gn n)) 2 μS :=
    ((Lp.memLp (emb N (V n))).mono_measure hμSle).ae_eq (hGneq n)
  have hGnf (n : ℕ) : intensityMean P ν t (Gn n) ≠ ∞ := by
    rw [intensityMean_eq_eLpNorm hA t (hGn n) (hGnA n)]
    exact ((hGni n).mono_exponent one_le_two).eLpNorm_lt_top.ne
  have hDn (n : ℕ) : Measurable[𝓕.predictable.prod mE] (Gn n - Γ) := (hGn n).sub hΓ
  have hDzero (n : ℕ) (p : (ℝ≥0 × Ω) × E) (hp : p.2 ∉ A) : (Gn n - Γ) p = 0 := by
    simp only [Pi.sub_apply, hGnA n p hp, hΓA p hp, sub_self]
  have hVlimAmbient : Tendsto (fun n ↦ emb N (V n)) atTop (𝓝 H.1) :=
    (continuous_subtype_val.tendsto H).comp hVlim
  have hLim2 : Tendsto (fun n ↦ eLpNorm (ambientField (Gn n - Γ)) 2 μS) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 hVlimAmbient) (fun _ ↦ zero_le) fun n ↦ ?_
    have heq : ambientField (Gn n - Γ) =ᵐ[μS] ⇑(emb N (V n)) - ⇑H.1 :=
      (hGneq n).symm.sub hΓeq.symm
    exact (eLpNorm_congr_ae heq).trans_le (eLpNorm_mono_measure _ hμSle)
  have hLim1 : Tendsto (fun n ↦ intensityMean P ν t (Gn n - Γ)) atTop (𝓝 0) := by
    let c : ℝ≥0∞ := μS univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal)
    have hc : c ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top μS _)
    have h := ENNReal.Tendsto.mul_const (b := c) hLim2 (.inr hc)
    rw [zero_mul] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le)
      fun n ↦ ?_
    rw [intensityMean_eq_eLpNorm hA t (hDn n) (hDzero n)]
    exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ one_le_two
      (measurable_ambientField (hDn n)).aestronglyMeasurable
  have hpath : TendstoInMeasure P (fun n ↦ compensatedMarkIntegral N.N ν (Gn n) t) atTop
      (compensatedMarkIntegral N.N ν Γ t) := by
    apply tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero
    have h := ENNReal.Tendsto.const_mul (a := 2) hLim1 (.inr (by simp))
    rw [mul_zero] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le)
      fun n ↦ eLpNorm_compensatedMarkIntegral_sub_le hN t (hGn n) hΓ (hGnf n) hΓf
  have hClip : Tendsto (fun n ↦ levyMarkClip N hA (embCorestrict N (V n))) atTop
      (𝓝 (levyMarkClip N hA H)) := by
    apply tendsto_subtype_rng.2
    exact ((indicatorLpTwoCLM
      ((measurable_snd.comp measurable_snd) hA)).continuous.tendsto H.1).comp hVlimAmbient
  have hop : Tendsto (fun n ↦ levySlabIntegral N 0 t (levyMarkClip N hA (embCorestrict N (V n))))
      atTop (𝓝 (levySlabIntegral N 0 t (levyMarkClip N hA H))) :=
    ((levySlabIntegral N 0 t).continuous.tendsto _).comp hClip
  have hagree (n : ℕ) : ⇑(levySlabIntegral N 0 t (levyMarkClip N hA (embCorestrict N (V n))))
      =ᵐ[P] compensatedMarkIntegral N.N ν (Gn n) t := by
    rw [hW n, levySlabIntegral_embCorestrict]
    refine intAssembly_ae_eq_compensatedMarkedField N _ t fun p hp ↦ ?_
    rw [embFun_clipSimple, indicator_of_notMem hp, zero_mul]
  have hsq := tendstoInMeasure_of_tendsto_Lp hop
  have hInt {ω : Ω} {ρ : Measure (ℝ × E)}
      (h : IntegrableOn (fun z ↦ Γ (markPoint ω z)) (Ioc (0 : ℝ) t ×ˢ univ) ρ) :
      IntegrableOn (fun z ↦ G (markPoint ω z)) (Ioc (0 : ℝ) t ×ˢ A) ρ := by
    have he : (fun z ↦ Γ (markPoint ω z)) =
        (univ ×ˢ A).indicator (fun z ↦ G (markPoint ω z)) := by
      funext z
      by_cases hz : z.2 ∈ A <;> simp [Γ, markPoint, hz]
    rw [he, IntegrableOn, integrable_indicator_iff (MeasurableSet.univ.prod hA),
      IntegrableOn, Measure.restrict_restrict (MeasurableSet.univ.prod hA), prod_inter_prod,
      univ_inter, inter_univ] at h
    exact h
  have hμInt := (hN.integrable_and_integral_eq hΓ hΓf).1
  have hνInt := ((hasJumpIntensity_referenceIntensity (ν := ν) 𝓕 P).integrable_and_integral_eq
    hΓ hΓf).1
  exact ⟨hΓf, hμInt.mono fun _ h ↦ hInt h, hνInt.mono fun _ h ↦ hInt h,
    tendstoInMeasure_ae_unique hpath (hsq.congr_left hagree)⟩

end MathFinLib
