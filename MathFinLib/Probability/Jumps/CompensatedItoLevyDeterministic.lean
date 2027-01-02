/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Jumps.CompensatedItoLevyTruncation
public import MathFinLib.Probability.Jumps.JumpIntensity

/-!
# Agreement of the two compensated integrals for deterministic finite marks

For a deterministic weight on finitely many marks, constant up to a fixed time horizon, the
pathwise compensated integral and the `L²` slab integral agree. The proof evaluates the existing
marked simple-integrand operator; it does not define another stochastic integral.

## Main definitions

* `deterministicMarkField`: deterministic mark weights on a bounded time interval.

## Main results

* `exists_levyClosure_deterministicMarkField`: square-integrable deterministic weights on a
  finite horizon belong to the existing closed domain, given a finite mark exhaustion.
* `levySlabIntegral_markClip_ae_eq_compensatedMarkIntegral`: the agreement for the restriction
  of a given deterministic integrand to a finite set of marks.
* `ae_lintegral_marks_eq_top_of_not_integrable`: nonnegative square-integrable weights of infinite
  first moment have almost surely infinite uncompensated jump mass on each positive horizon.

## References

* [D. Applebaum, *Lévy Processes and Stochastic Calculus*][Applebaum2009], §4.2

## Tags

compensated Poisson integral, finitely supported marks, square integrability, MSC 60H05
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
  [MeasurableSingletonClass E] {P : Measure Ω} [IsProbabilityMeasure P]
  {ν : Measure E} [SigmaFinite ν]

/-- The deterministic mark weight `g` during `(0,T]`, zero at all other times. -/
noncomputable def deterministicMarkField (T : ℝ≥0) (g : E → ℝ) (p : (ℝ≥0 × Ω) × E) : ℝ :=
  (Ioc 0 T).indicator (fun _ ↦ g p.2) p.1.1

private def detBoxIdx (T : ℝ≥0) (e : E) : ℝ × ℝ × Set E := (0, T, {e})

private noncomputable def detBoxSimple (N : PoissonRandomMeasure P ν) (T : ℝ≥0) (e : E)
    (hν : ν {e} ≠ ⊤) (c : ℝ) : levySimpleModule N :=
  ⟨Finsupp.single (detBoxIdx T e) (fun _ ↦ c),
    isLevySimple_single N (detBoxIdx T e) measurable_const (measurableSet_singleton e) hν
      (fun _ ↦ le_rfl)⟩

private theorem embFun_detBoxSimple (N : PoissonRandomMeasure P ν) (T : ℝ≥0) (e : E)
    (hν : ν {e} ≠ ⊤) (c : ℝ) (p : Ω × (ℝ × E)) :
    embFun N (detBoxSimple N T e hν c) p =
      (indexBox (detBoxIdx T e)).indicator (fun _ ↦ c) p.2 := by
  change ((Finsupp.single (detBoxIdx T e) (fun _ : Ω ↦ c)).sum fun b φ (q : Ω × (ℝ × E)) ↦
    φ q.1 * (indexBox b).indicator (fun _ ↦ (1 : ℝ)) q.2) p = _
  rw [Finsupp.sum_single_index (by funext q; simp)]
  by_cases hp : p.2 ∈ indexBox (detBoxIdx T e) <;> simp [hp]

private theorem levySlabIntegral_detBoxSimple (N : PoissonRandomMeasure P ν) (T t : ℝ≥0)
    (e : E) (hν : ν {e} ≠ ⊤) (c : ℝ) :
    ⇑(levySlabIntegral N 0 t (embCorestrict N (detBoxSimple N T e hν c))) =ᵐ[P]
      fun ω ↦ c * N.compensated (indexBox (clipIdx 0 t (detBoxIdx T e))) ω := by
  rw [levySlabIntegral_embCorestrict]
  refine (intAssembly_ae_eq N _).trans (ae_of_all _ fun ω ↦ ?_)
  rw [intSum_clipSimple]
  change (Finsupp.single (detBoxIdx T e) (fun _ : Ω ↦ c)).sum
    (fun b φ ↦ φ ω * N.compensated (indexBox (clipIdx 0 t b)) ω) = _
  rw [Finsupp.sum_single_index (by simp)]

omit [MeasurableSpace E] [MeasurableSingletonClass E] in
private theorem sum_detBox (T : ℝ≥0) (g : E → ℝ) (U : Finset E) (z : ℝ × E) :
    (∑ e ∈ U, (indexBox (detBoxIdx T e)).indicator (fun _ ↦ g e) z) =
      (Ioc (0 : ℝ) T ×ˢ (U : Set E)).indicator (fun q ↦ g q.2) z := by
  classical
  by_cases hz : z.1 ∈ Ioc (0 : ℝ) T
  · by_cases hU : z.2 ∈ U
    · rw [indicator_of_mem (show z ∈ Ioc (0 : ℝ) T ×ˢ (U : Set E) from ⟨hz, hU⟩),
        Finset.sum_eq_single_of_mem z.2 hU]
      · simp [indexBox, detBoxIdx, hz]
      · intro e _ he
        simp [indexBox, detBoxIdx, hz, Ne.symm he]
    · rw [indicator_of_notMem (show z ∉ Ioc (0 : ℝ) T ×ˢ (U : Set E) from fun hm ↦ hU hm.2)]
      exact Finset.sum_eq_zero fun e he ↦ by
        have hne : z.2 ≠ e := fun h ↦ hU (h.symm ▸ he)
        simp [indexBox, detBoxIdx, hz, hne]
  · rw [indicator_of_notMem (show z ∉ Ioc (0 : ℝ) T ×ˢ (U : Set E) from fun h ↦ hz h.1)]
    exact Finset.sum_eq_zero fun e _ ↦ by simp [indexBox, detBoxIdx, hz]

private theorem detBox_series_ae_eq (N : PoissonRandomMeasure P ν) (T : ℝ≥0) (g : E → ℝ)
    (U : Finset E) (hν : ∀ e, ν {e} ≠ ⊤) :
    ⇑((∑ e ∈ U, embCorestrict N (detBoxSimple N T e (hν e) (g e)) : levyClosure N).1)
      =ᵐ[P.prod (referenceIntensity ν)]
      fun p : Ω × (ℝ × E) ↦ (Ioc (0 : ℝ) T ×ˢ (U : Set E)).indicator (fun q ↦ g q.2) p.2 := by
  let L (e : E) := emb N (detBoxSimple N T e (hν e) (g e))
  have hp (e : E) : ⇑(L e) =ᵐ[P.prod (referenceIntensity ν)]
      fun p : Ω × (ℝ × E) ↦ (indexBox (detBoxIdx T e)).indicator (fun _ ↦ g e) p.2 :=
    ((memLp_embFun N (detBoxSimple N T e (hν e) (g e))).coeFn_toLp).trans
      (ae_of_all _ (embFun_detBoxSimple N T e (hν e) (g e)))
  have hcoe : (∑ e ∈ U, embCorestrict N (detBoxSimple N T e (hν e) (g e)) : levyClosure N).1 =
      ∑ e ∈ U, L e := map_sum (levyClosure N).subtype _ _
  rw [hcoe]
  filter_upwards [Lp.coeFn_finsetSum U L, (eventually_all_finset _).2 fun e _ ↦ hp e]
    with p h1 h2
  rw [h1, Finset.sum_apply, ← sum_detBox T g U p.2]
  exact Finset.sum_congr rfl fun e he ↦ h2 e he

/-- Square-integrable deterministic weights on a bounded horizon belong to the closed marked
integrand domain. The approximants are finite sums of singleton marked boxes. -/
theorem exists_levyClosure_deterministicMarkField (N : PoissonRandomMeasure P ν) (T : ℝ≥0)
    {g : E → ℝ} (hg : Measurable g) (hg₂ : Integrable (fun e ↦ g e ^ 2) ν)
    (hν : ∀ e, ν {e} ≠ ⊤) {U : ℕ → Finset E} (hmono : Monotone fun n ↦ (U n : Set E))
    (hcover : ⋃ n, (U n : Set E) = univ) :
    ∃ H : levyClosure N, ⇑H.1 =ᵐ[P.prod (referenceIntensity ν)]
      fun p : Ω × (ℝ × E) ↦ (Ioc (0 : ℝ) T).indicator (fun _ ↦ g p.2.2) p.2.1 := by
  let F (p : Ω × (ℝ × E)) := (Ioc (0 : ℝ) T).indicator (fun _ ↦ g p.2.2) p.2.1
  let B (n : ℕ) := ∑ e ∈ U n, embCorestrict N (detBoxSimple N T e (hν e) (g e))
  let S (n : ℕ) := (fun p : Ω × (ℝ × E) ↦ p.2.2) ⁻¹' (U n : Set E)
  have hS (n : ℕ) : MeasurableSet (S n) :=
    (measurable_snd.comp measurable_snd) (U n).finite_toSet.measurableSet
  have hFm : Measurable F := by
    have hm : Measurable (((fun p : Ω × (ℝ × E) ↦ p.2.1) ⁻¹' Ioc (0 : ℝ) T).indicator
        (fun p ↦ g p.2.2)) :=
      (hg.comp (measurable_snd.comp measurable_snd)).indicator
        ((measurable_fst.comp measurable_snd) measurableSet_Ioc)
    convert hm using 1
    funext p
    by_cases h : p.2.1 ∈ Ioc (0 : ℝ) T <;> simp [F, h]
  have hTfin : volume.restrict (Ici (0 : ℝ)) (Ioc (0 : ℝ) T) ≠ ∞ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
      (Measure.restrict_apply_le _ _)
  have hT : Integrable ((Ioc (0 : ℝ) T).indicator fun _ ↦ (1 : ℝ))
      (volume.restrict (Ici (0 : ℝ))) :=
    (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const (hs := hTfin))
  have hprod : Integrable (fun q : ℝ × E ↦
      (Ioc (0 : ℝ) T).indicator (fun _ ↦ (1 : ℝ)) q.1 * g q.2 ^ 2) (referenceIntensity ν) :=
    hT.mul_prod hg₂
  have hF : MemLp F 2 (P.prod (referenceIntensity ν)) := by
    refine (memLp_two_iff_integrable_sq hFm.aestronglyMeasurable).2 ((hprod.comp_snd P).congr ?_)
    refine ae_of_all _ fun p ↦ ?_
    by_cases h : p.2.1 ∈ Ioc (0 : ℝ) T <;> simp [F, h]
  have hB (n : ℕ) : ⇑(B n).1 =ᵐ[P.prod (referenceIntensity ν)] (S n).indicator F := by
    refine (detBox_series_ae_eq N T g (U n) hν).trans (ae_of_all _ fun p ↦ ?_)
    by_cases h : p.2.2 ∈ U n <;> by_cases hs : p.2.1 ∈ Ioc (0 : ℝ) T <;>
      simp [F, S, h, hs]
  have hpoint (p : Ω × (ℝ × E)) :
      Tendsto (fun n ↦ (S n).indicator F p) atTop (𝓝 (F p)) := by
    obtain ⟨n, hn⟩ := mem_iUnion.1 (show p.2.2 ∈ ⋃ n, (U n : Set E) by rw [hcover]; trivial)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop n] with k hk
    exact (indicator_of_mem (show p ∈ S k from hmono hk hn) F).symm
  have hconv : Tendsto (fun n ↦ (B n).1) atTop (𝓝 (hF.toLp F)) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mpr
    refine (tendsto_eLpNorm_sub_of_dominated_convergence (by simp) _
      (fun n ↦ hF.aestronglyMeasurable.indicator (hS n)) hF.norm
      (fun _ ↦ ae_of_all _ fun p ↦ norm_indicator_le_norm_self F p)
      (ae_of_all _ hpoint)).congr fun n ↦ ?_
    exact eLpNorm_congr_ae ((hB n).symm.sub hF.coeFn_toLp.symm)
  have hmem : hF.toLp F ∈ levyClosure N :=
    (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hconv (.of_forall fun n ↦ (B n).2)
  exact ⟨⟨hF.toLp F, hmem⟩, hF.coeFn_toLp⟩

omit [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSingletonClass E] in
private theorem detBox_markPoint_eq (T : ℝ≥0) (g : E → ℝ) (U : Finset E) (ω : Ω) (z : ℝ × E) :
    (univ ×ˢ (U : Set E)).indicator (deterministicMarkField T g) (markPoint ω z) =
      ∑ e ∈ U, (indexBox (detBoxIdx T e)).indicator (fun _ ↦ g e) z := by
  rw [sum_detBox]
  have hz : z.1.toNNReal ∈ Ioc 0 T ↔ z.1 ∈ Ioc (0 : ℝ) (T : ℝ) := by
    simp only [mem_Ioc, Real.toNNReal_pos, Real.toNNReal_le_iff_le_coe]
  by_cases h : z.2 ∈ U <;> by_cases h' : z.1 ∈ Ioc (0 : ℝ) T <;>
    simp [markPoint, deterministicMarkField, h, h', hz]

/-- The absolute intensity integral of a finite truncation of deterministic marks is finite
on each time slab, regardless of first moments on the full mark space. -/
theorem lintegral_deterministicMarkField_markClip_ne_top (T t : ℝ≥0) (g : E → ℝ)
    (U : Finset E) (hν : ∀ e, ν {e} ≠ ⊤) :
    ∫⁻ ω, ∫⁻ z in Ioc (0 : ℝ) t ×ˢ univ,
      ‖(univ ×ˢ (U : Set E)).indicator (deterministicMarkField T g) (markPoint ω z)‖ₑ
        ∂referenceIntensity ν ∂P ≠ ∞ := by
  have hi : IntegrableOn (fun z : ℝ × E ↦
      ∑ e ∈ U, (indexBox (detBoxIdx T e)).indicator (fun _ ↦ g e) z)
      (Ioc (0 : ℝ) t ×ˢ univ) (referenceIntensity ν) :=
    (integrable_finsetSum _ fun e _ ↦ ((integrable_indicator_iff
      (measurableSet_Ioc.prod (measurableSet_singleton e))).2
      (integrableOn_const (hs := referenceIntensity_box_ne_top (hν e))))).integrableOn
  simp_rw [detBox_markPoint_eq T g U]
  simpa only [lintegral_const, measure_univ, mul_one] using hi.2.ne

omit [MeasurableSpace Ω] in
private theorem markIntegral_detBox_series (T t : ℝ≥0) (g : E → ℝ) (U : Finset E)
    (m : Ω → Measure (ℝ × E)) (ω : Ω) (hm : ∀ e ∈ U, m ω (indexBox (detBoxIdx T e)) ≠ ⊤) :
    markIntegral m ((univ ×ˢ (U : Set E)).indicator (deterministicMarkField T g)) t ω =
      ∑ e ∈ U, g e * (m ω (indexBox (clipIdx 0 t (detBoxIdx T e)))).toReal := by
  have hbox (e : E) : MeasurableSet (indexBox (detBoxIdx T e)) :=
    measurableSet_Ioc.prod (measurableSet_singleton e)
  simp only [markIntegral, detBox_markPoint_eq]
  rw [integral_finsetSum _ fun e he ↦
    ((integrable_indicator_iff (hbox e)).2 (integrableOn_const (hs := hm e he))).integrableOn]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [setIntegral_indicator (hbox e), inter_comm, ← indexBox_clipIdx, setIntegral_const,
    smul_eq_mul, measureReal_def, mul_comm]

/-- A restriction to finitely many deterministic marks agrees with the original compensated
mark integral. In particular, this supplies the finite-cutoff agreement needed for the càdlàg
limit when the full `L²` class represents deterministic weights on a fixed horizon. -/
theorem levySlabIntegral_markClip_ae_eq_compensatedMarkIntegral (N : PoissonRandomMeasure P ν)
    (T t : ℝ≥0) (g : E → ℝ) (U : Finset E) (hν : ∀ e, ν {e} ≠ ⊤)
    (H : levyClosure N) (hH : ⇑H.1 =ᵐ[P.prod (referenceIntensity ν)]
      fun p : Ω × (ℝ × E) ↦ (Ioc (0 : ℝ) T).indicator (fun _ ↦ g p.2.2) p.2.1) :
    ⇑(levySlabIntegral N 0 t (levyMarkClip N U.finite_toSet.measurableSet H)) =ᵐ[P]
      compensatedMarkIntegral N.N ν ((univ ×ˢ (U : Set E)).indicator
        (deterministicMarkField T g)) t := by
  let B (e : E) := embCorestrict N (detBoxSimple N T e (hν e) (g e))
  have hU : MeasurableSet ((fun p : Ω × (ℝ × E) ↦ p.2.2) ⁻¹' (U : Set E)) :=
    (measurable_snd.comp measurable_snd) U.finite_toSet.measurableSet
  have hclip : levyMarkClip N U.finite_toSet.measurableSet H = ∑ e ∈ U, B e := by
    apply Subtype.ext
    refine Lp.ext ?_
    filter_upwards [coeFn_indicatorLpTwoCLM hU H.1, hH, detBox_series_ae_eq N T g U hν]
      with p hp hq hr
    change (levyMarkClip N U.finite_toSet.measurableSet H).1 p = _ at hp
    rw [hp, hr]
    by_cases h : p.2.2 ∈ U <;> by_cases hs : p.2.1 ∈ Ioc (0 : ℝ) T <;> simp [h, hs, hq]
  rw [hclip, map_sum]
  have hN (e : E) : ∀ᵐ ω ∂P, N.N ω (indexBox (detBoxIdx T e)) ≠ ⊤ :=
    ae_count_ne_top N (measurableSet_Ioc.prod (measurableSet_singleton e))
      (referenceIntensity_box_ne_top (hν e))
  let F (e : E) := levySlabIntegral N 0 t (B e)
  filter_upwards [Lp.coeFn_finsetSum U F, (eventually_all_finset _).2 fun e _ ↦
    levySlabIntegral_detBoxSimple N T t e (hν e) (g e),
    (eventually_all_finset _).2 fun e (_ : e ∈ U) ↦ hN e] with ω h1 h2 h3
  change (∑ e ∈ U, F e) ω = _
  rw [h1, Finset.sum_apply, compensatedMarkIntegral, markIntegral_detBox_series T t g U _ ω h3,
    markIntegral_detBox_series T t g U _ ω (fun e _ ↦ referenceIntensity_box_ne_top (hν e)),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  rw [show F e ω = _ from h2 e he, PoissonRandomMeasure.compensated, mul_sub]

/-- For nonnegative deterministic jump weights in `L²` but not `L¹`, the uncompensated
mass is infinite almost surely at each fixed positive horizon. Indeed the finite-cutoff
compensated integrals have a convergent subsequence, while the subtracted deterministic
means diverge. -/
theorem ae_lintegral_marks_eq_top_of_not_integrable (N : PoissonRandomMeasure P ν)
    {T : ℝ≥0} (hT : 0 < T) {g : E → ℝ} (hg : Measurable g) (h₀ : ∀ e, 0 ≤ g e)
    (h₂ : Integrable (fun e ↦ g e ^ 2) ν) (h₁ : ¬ Integrable g ν)
    (hν : ∀ e, ν {e} ≠ ⊤) {U : ℕ → Finset E} (hmono : Monotone fun n ↦ (U n : Set E))
    (hcover : ⋃ n, (U n : Set E) = univ) :
    ∀ᵐ ω ∂P, ∫⁻ z in Ioc (0 : ℝ) T ×ˢ univ, ENNReal.ofReal (g z.2) ∂N.N ω = ∞ := by
  let S := Ioc (0 : ℝ) (T : ℝ) ×ˢ (univ : Set E)
  have hS : MeasurableSet S := measurableSet_Ioc.prod MeasurableSet.univ
  let D (n : ℕ) := (Ioc (0 : ℝ) (T : ℝ) ×ˢ (U n : Set E)).indicator (fun z ↦ g z.2)
  have hDm (n : ℕ) : Measurable (D n) :=
    (hg.comp measurable_snd).indicator (measurableSet_Ioc.prod (U n).finite_toSet.measurableSet)
  have hD0 (n : ℕ) (z : ℝ × E) : 0 ≤ D n z := by
    by_cases hz : z ∈ Ioc (0 : ℝ) (T : ℝ) ×ˢ (U n : Set E) <;> simp [D, hz, h₀]
  have hDle (n : ℕ) (z : ℝ × E) : D n z ≤ g z.2 := by
    by_cases hz : z ∈ Ioc (0 : ℝ) (T : ℝ) ×ˢ (U n : Set E) <;> simp [D, hz, h₀]
  have hDmono : Monotone D := fun n k hnk z ↦ by
    by_cases hz : z ∈ Ioc (0 : ℝ) (T : ℝ) ×ˢ (U n : Set E)
    · have hz' : z ∈ Ioc (0 : ℝ) (T : ℝ) ×ˢ (U k : Set E) :=
        ⟨hz.1, hmono hnk hz.2⟩
      simp [D, hz, hz']
    · simpa only [D, indicator_of_notMem hz] using hD0 k z
  have hDi (m : Measure (ℝ × E)) (n : ℕ)
      (hm : ∀ e ∈ U n, m (indexBox (detBoxIdx T e)) ≠ ∞) :
      Integrable (D n) m := by
    have hform : D n = fun z ↦ ∑ e ∈ U n, (indexBox (detBoxIdx T e)).indicator (fun _ ↦ g e) z :=
      funext fun z ↦ (sum_detBox T g (U n) z).symm
    rw [hform]
    exact integrable_finsetSum _ fun e he ↦
      (integrable_indicator_iff (measurableSet_Ioc.prod (measurableSet_singleton e))).2
        (integrableOn_const (hs := hm e he))
  let a (n : ℕ) : ℝ := ∫ z in S, D n z ∂referenceIntensity ν
  have hai (n : ℕ) : IntegrableOn (D n) S (referenceIntensity ν) :=
    (hDi _ n fun e _ ↦ referenceIntensity_box_ne_top (hν e)).integrableOn
  have ha (n : ℕ) : ENNReal.ofReal (a n) =
      ∫⁻ z in S, ENNReal.ofReal (D n z) ∂referenceIntensity ν :=
    ofReal_integral_eq_lintegral_ofReal (hai n) (ae_of_all _ (hD0 n))
  have hgTop : ∫⁻ e, ENNReal.ofReal (g e) ∂ν = ∞ := by
    by_contra hn
    apply h₁
    refine ⟨hg.aestronglyMeasurable, ?_⟩
    change (∫⁻ e, ‖g e‖ₑ ∂ν) < ∞
    calc
      _ = ∫⁻ e, ENNReal.ofReal (g e) ∂ν :=
        lintegral_congr fun e ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (h₀ e)]
      _ < ∞ := lt_top_iff_ne_top.2 hn
  have hTop : (⨆ n, ∫⁻ z in S, ENNReal.ofReal (D n z) ∂referenceIntensity ν) = ∞ := by
    rw [← lintegral_iSup (fun n ↦ (hDm n).ennreal_ofReal)
      (fun n k hnk z ↦ ENNReal.ofReal_le_ofReal (hDmono hnk z))]
    rw [setLIntegral_congr_fun hS (g := fun z ↦ ENNReal.ofReal (g z.2))]
    · dsimp only [S]
      rw [referenceIntensity_restrict_Ioc_prod, Measure.restrict_univ,
        lintegral_prod (fun z : ℝ × E ↦ ENNReal.ofReal (g z.2))
          ((hg.comp measurable_snd).ennreal_ofReal.aemeasurable)]
      simp only [Prod.snd]
      rw [hgTop, lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
        ENNReal.top_mul (ENNReal.ofReal_pos.2 (by exact_mod_cast hT)).ne']
    · intro z hz
      obtain ⟨n, hn⟩ := mem_iUnion.1 (show z.2 ∈ ⋃ n, (U n : Set E) by rw [hcover]; trivial)
      have hz' : D n z = g z.2 :=
        indicator_of_mem (show z ∈ Ioc (0 : ℝ) (T : ℝ) ×ˢ (U n : Set E) from ⟨hz.1, hn⟩) _
      exact (iSup_le fun k ↦ ENNReal.ofReal_le_ofReal (hDle k z)).antisymm
        ((congrArg ENNReal.ofReal hz').symm.le.trans (le_iSup (fun k ↦ ENNReal.ofReal (D k z)) n))
  have halim : Tendsto a atTop atTop := by
    refine tendsto_atTop.2 fun b ↦ ?_
    obtain ⟨n, hn⟩ : ∃ n, b < a n := by
      by_contra! h
      have hle : (⨆ n, ∫⁻ z in S, ENNReal.ofReal (D n z) ∂referenceIntensity ν)
          ≤ ENNReal.ofReal b :=
        iSup_le fun n ↦ (ha n).symm.le.trans (ENNReal.ofReal_le_ofReal (h n))
      rw [hTop] at hle
      exact ENNReal.ofReal_ne_top (top_unique hle)
    filter_upwards [eventually_ge_atTop n] with k hk
    exact hn.le.trans (integral_mono (hai n) (hai k) (hDmono hk))
  obtain ⟨H, hH⟩ := exists_levyClosure_deterministicMarkField N T hg h₂ hν hmono hcover
  let L (n : ℕ) := levySlabIntegral N 0 T (levyMarkClip N (U n).finite_toSet.measurableSet H)
  have hlim : Tendsto L atTop (𝓝 (levySlabIntegral N 0 T H)) :=
    ((levySlabIntegral N 0 T).continuous.tendsto _).comp
      (tendsto_levyMarkClip N H (fun n ↦ (U n).finite_toSet.measurableSet) hmono hcover)
  obtain ⟨φ, hφ, hφlim⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  have hN (e : E) : ∀ᵐ ω ∂P, N.N ω (indexBox (detBoxIdx T e)) ≠ ∞ :=
    ae_count_ne_top N (measurableSet_Ioc.prod (measurableSet_singleton e))
      (referenceIntensity_box_ne_top (hν e))
  have he (n : ℕ) : ∀ᵐ ω ∂P, L n ω + a n = ∫ z in S, D n z ∂N.N ω := by
    filter_upwards [levySlabIntegral_markClip_ae_eq_compensatedMarkIntegral N T T g
      (U n) hν H hH] with ω hω
    change L n ω = _ at hω
    simp only [compensatedMarkIntegral, markIntegral, detBox_markPoint_eq, sum_detBox] at hω
    rw [hω]
    exact sub_add_cancel _ _
  have hNi (n : ℕ) : ∀ᵐ ω ∂P, IntegrableOn (D n) S (N.N ω) :=
    ((eventually_all_finset _).2 fun e (_ : e ∈ U n) ↦ hN e).mono fun ω hω ↦
      (hDi _ n hω).integrableOn
  filter_upwards [hφlim, ae_all_iff.2 he, ae_all_iff.2 hNi] with ω hlimω heω hiω
  by_contra hn
  let c := (∫⁻ z in S, ENNReal.ofReal (g z.2) ∂N.N ω).toReal
  let v := levySlabIntegral N 0 T H ω
  have hf := (tendsto_order.1 hlimω).1 (v - 1) (sub_lt_self _ one_pos)
  obtain ⟨n, hclose, hlarge⟩ :=
    (hf.and ((tendsto_atTop.1 (halim.comp hφ.tendsto_atTop)) (c - v + 1))).exists
  change c - v + 1 ≤ a (φ n) at hlarge
  have hb : L (φ n) ω + a (φ n) ≤ c := by
    rw [heω]
    have hc : ENNReal.ofReal (∫ z in S, D (φ n) z ∂N.N ω) ≤ ENNReal.ofReal c := by
      rw [ofReal_integral_eq_lintegral_ofReal (hiω (φ n)) (ae_of_all _ (hD0 (φ n))),
        ENNReal.ofReal_toReal (show (∫⁻ z in S, ENNReal.ofReal (g z.2) ∂N.N ω) ≠ ∞ from hn)]
      exact lintegral_mono fun z ↦ ENNReal.ofReal_le_ofReal (hDle (φ n) z)
    exact (ENNReal.ofReal_le_ofReal_iff (ENNReal.toReal_nonneg : 0 ≤ c)).1 hc
  linarith

end MathFinLib
