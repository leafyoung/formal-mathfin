/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Martingales.Semimartingale.CommonSupermartingale

/-!
# Fatou limits of deflated processes

Right limits of dense-time nonnegative supermartingales are again supermartingales. The
countable-time hypotheses are sufficient: upcrossings give the càdlàg paths, and bounded caps
pass the supermartingale inequalities to the right limits without uniform integrability.

## Main results

* `MathFinLib.supermartingale_of_dense_rightLimits`: the supermartingale and budget inequalities
  for a strongly adapted right-limit process.
* `MathFinLib.exists_cadlag_dense_rightLimits`: construction of such a càdlàg process.
* `MathFinLib.exists_cadlag_deflated_fatou_majorant_halfLine`: a common càdlàg majorant by forward
  convex combinations and right limits, preserving the deflated supermartingale budgets.

## References

* [D. O. Kramkov, *Optional decomposition of supermartingales*][Kramkov1996]

## Tags

supermartingale, càdlàg, Fatou limit, dense times, MSC 60G44
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped NNReal Topology

namespace MathFinLib

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 m} {D : Set ℝ≥0} {L Y : ℝ≥0 → Ω → ℝ}

private def sample (𝓕 : Filtration ℝ≥0 m) (D : Set ℝ≥0) : Filtration D m where
  seq d := 𝓕 d
  mono' _ _ h := 𝓕.mono h
  le' d := 𝓕.le d

section DenseRightLimits

variable [IsFiniteMeasure P]

/-- A right-limit process of nonnegative supermartingale data on a dense time set is a
supermartingale, and does not increase the initial mean. The data at times outside `D` are
irrelevant. The first date must belong to `D` for the budget conclusion. -/
theorem supermartingale_of_dense_rightLimits (hD : Dense D) (h0D : 0 ∈ D)
    (hLa : ∀ d ∈ D, StronglyMeasurable[𝓕 d] (L d))
    (hLi : ∀ d ∈ D, Integrable (L d) P) (hL0 : ∀ d ∈ D, 0 ≤ᵐ[P] L d)
    (hLs : ∀ s ∈ D, ∀ t ∈ D, s ≤ t → ∀ A, MeasurableSet[𝓕 s] A →
      ∫ ω in A, L t ω ∂P ≤ ∫ ω in A, L s ω ∂P)
    (hYa : StronglyAdapted 𝓕 Y)
    (hY : ∀ t, ∀ᵐ ω ∂P, Tendsto (L · ω) (𝓝[D ∩ Ioi t] t) (𝓝 (Y t ω))) :
    Supermartingale Y 𝓕 P ∧ (∫ ω, Y 0 ω ∂P) ≤ ∫ ω, L 0 ω ∂P := by
  choose r _hrAnti hmem hrlim using fun t ↦ hD.exists_seq_strictAnti_tendsto t
  have hrD (t : ℝ≥0) (n : ℕ) : r t n ∈ D := (hmem t n).2
  have hrt (t : ℝ≥0) (n : ℕ) : t < r t n := (hmem t n).1
  have hr (t : ℝ≥0) : Tendsto (r t) atTop (𝓝[D ∩ Ioi t] t) :=
    tendsto_nhdsWithin_iff.2 ⟨hrlim t, .of_forall fun n ↦ ⟨hrD t n, hrt t n⟩⟩
  have hlim (t : ℝ≥0) : ∀ᵐ ω ∂P, Tendsto (fun n ↦ L (r t n) ω) atTop (𝓝 (Y t ω)) :=
    (hY t).mono fun ω h ↦ h.comp (hr t)
  have hfatou (t : ℝ≥0) : Integrable (Y t) P ∧
      (∫ ω, Y t ω ∂P) ≤ ∫ ω, L 0 ω ∂P := by
    refine integrable_and_integral_le_of_tendsto (fun n ↦ hLi _ (hrD t n))
      (integrable_zero _ _ _) (fun n ↦ hL0 _ (hrD t n)) (.of_forall fun n ↦ ?_)
      tendsto_const_nhds (hlim t)
    simpa only [setIntegral_univ] using hLs 0 h0D _ (hrD t n) zero_le univ .univ
  refine ⟨supermartingale_of_setIntegral_le hYa (fun t ↦ (hfatou t).1) ?_, (hfatou 0).2⟩
  have hY0 (t) : 0 ≤ᵐ[P] Y t := by
    filter_upwards [hlim t, ae_all_iff.2 fun n ↦ hL0 _ (hrD t n)] with ω h hn
    exact ge_of_tendsto' h hn
  let 𝓖 := sample 𝓕 D
  have hsm : Supermartingale (fun d : D ↦ L d) 𝓖 P :=
    supermartingale_of_setIntegral_le (fun d ↦ hLa d d.2) (fun d ↦ hLi d d.2)
      fun s t hst A hA ↦ hLs s s.2 t t.2 hst A hA
  -- The bounded caps converge in the set integrals at both dates, not just by Fatou's lemma.
  have hcap (k : ℕ) : Supermartingale (fun (d : D) ω ↦ min (L d ω) (k : ℝ)) 𝓖 P := by
    have h := (hsm.neg.sup (martingale_const 𝓖 P (-(k : ℝ))).submartingale).neg
    convert h using 1
    ext d ω
    change min (L d ω) (k : ℝ) = -(max (-L d ω) (-(k : ℝ)))
    rcases le_total (L d ω) (k : ℝ) with h | h
    · rw [min_eq_left h, max_eq_left (neg_le_neg h), neg_neg]
    · rw [min_eq_right h, max_eq_right (neg_le_neg h), neg_neg]
  intro s t hst A hA
  rcases hst.eq_or_lt with rfl | hst
  · exact le_rfl
  have htrunc (u : ℝ≥0) (k : ℕ) : Tendsto
      (fun n ↦ ∫ ω in A, min (L (r u n) ω) (k : ℝ) ∂P) atTop
      (𝓝 (∫ ω in A, min (Y u ω) (k : ℝ) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (k : ℝ))
      (fun n ↦ ((hLi _ (hrD u n)).aestronglyMeasurable.inf aestronglyMeasurable_const).restrict)
      (integrable_const _) (fun n ↦ ae_restrict_of_ae ((hL0 _ (hrD u n)).mono fun ω hw ↦ ?_))
      (ae_restrict_of_ae ((hlim u).mono fun ω hw ↦ hw.min tendsto_const_nhds))
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min hw (Nat.cast_nonneg _))]
    exact min_le_right _ _
  have huncap (u : ℝ≥0) : Tendsto (fun k : ℕ ↦ ∫ ω in A, min (Y u ω) (k : ℝ) ∂P) atTop
      (𝓝 (∫ ω in A, Y u ω ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω ↦ ‖Y u ω‖)
      (fun _ ↦ (((hfatou u).1.aestronglyMeasurable).inf aestronglyMeasurable_const).restrict)
      (hfatou u).1.norm.integrableOn (fun _ ↦ ae_restrict_of_ae ((hY0 u).mono fun ω hw ↦ ?_))
      (.of_forall fun ω ↦ ?_)
    · rw [Real.norm_of_nonneg hw, Real.norm_of_nonneg (le_min hw (Nat.cast_nonneg _))]
      exact min_le_left _ _
    · obtain ⟨N, hN⟩ := exists_nat_ge (Y u ω)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      exact (min_eq_left (hN.trans (Nat.cast_le.2 hn))).symm
  refine le_of_tendsto_of_tendsto' (huncap t) (huncap s) fun k ↦
    ge_of_tendsto (htrunc s k) ?_
  filter_upwards [(hr s).mono_right nhdsWithin_le_nhds |>.eventually (gt_mem_nhds hst)] with n hn
  refine le_of_tendsto' (htrunc t k) fun j ↦ ?_
  exact (hcap k).setIntegral_le (i := ⟨r s n, hrD s n⟩) (j := ⟨r t j, hrD t j⟩)
    (hn.le.trans (hrt t j).le) (𝓕.mono (hrt s n).le _ hA)

/-- A nonnegative supermartingale on a countable dense set of times has an adapted càdlàg
right-limit extension under the usual conditions. It need not agree with the original data at
the dense times themselves. The convergence holds simultaneously at all dates off one null set. -/
theorem exists_cadlag_dense_rightLimits [𝓕.IsComplete P] [𝓕.IsRightContinuous]
    (hD : Dense D) (hDc : D.Countable) (h0D : 0 ∈ D)
    (hLa : ∀ d ∈ D, StronglyMeasurable[𝓕 d] (L d))
    (hLi : ∀ d ∈ D, Integrable (L d) P) (hL0 : ∀ d ∈ D, 0 ≤ᵐ[P] L d)
    (hLs : ∀ s ∈ D, ∀ t ∈ D, s ≤ t → ∀ A, MeasurableSet[𝓕 s] A →
      ∫ ω in A, L t ω ∂P ≤ ∫ ω in A, L s ω ∂P) :
    ∃ Y : ℝ≥0 → Ω → ℝ, StronglyAdapted 𝓕 Y ∧ (∀ ω, IsCadlag (Y · ω)) ∧
      (∀ᵐ ω ∂P, ∀ t, Tendsto (L · ω) (𝓝[D ∩ Ioi t] t) (𝓝 (Y t ω))) ∧
      Supermartingale Y 𝓕 P ∧ (∫ ω, Y 0 ω ∂P) ≤ ∫ ω, L 0 ω ∂P := by
  classical
  let : Countable D := hDc.to_subtype
  let : Bot D := ⟨⟨0, h0D⟩⟩
  let : OrderBot D := ⟨fun d ↦ zero_le (a := (d : ℝ≥0))⟩
  have hsm : Supermartingale (fun d : D ↦ L d) (sample 𝓕 D) P :=
    supermartingale_of_setIntegral_le (fun d ↦ hLa d d.2) (fun d ↦ hLi d d.2)
      fun s t hst A hA ↦ hLs s s.2 t t.2 hst A hA
  let G : Set Ω := {ω | ∀ d : D, ω ∈ regularitySet D (-L) (d : ℝ≥0)}
  have hG : ∀ᵐ ω ∂P, ω ∈ G := by
    have hq := hsm.neg.isRealQuasimartingale
    filter_upwards [ae_all_iff.2 fun d : D ↦ ae_mem_regularitySet hq
      (T := univ) (to_countable _) d (mem_univ d)] with ω hω d
    -- An alternation at dates in `D` is also an alternation in the ordered subtype.
    have h := hω d
    refine ⟨fun q p hqp hbad ↦ h.1 q p hqp ?_, ?_⟩
    · change _ ∈ infiniteAlt D _ _ _ _ at hbad
      simp only [infiniteAlt, mem_iInter, mem_iUnion, mem_ofPred_eq, exists_prop] at hbad ⊢
      intro k
      obtain ⟨F, hF, c, hc, hcF, hca, hcb⟩ := hbad k
      let c' (i : ℕ) : D := if hi : i < 2 * k then ⟨c i, (hF (hcF i hi)).1⟩ else ⟨0, h0D⟩
      refine ⟨(Finset.range (2 * k)).image c', ?_, c', ?_, ?_, ?_, ?_⟩
      · intro x hx
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
        have hi' := Finset.mem_range.1 hi
        exact ⟨mem_univ _, Subtype.coe_le_coe.1 (by simpa [c', hi'] using (hF (hcF i hi')).2)⟩
      · intro i hi
        simpa [c', show i < 2 * k by omega, hi] using hc i hi
      · exact fun i hi ↦ Finset.mem_image.2 ⟨i, Finset.mem_range.2 hi, rfl⟩
      · intro i hi
        simpa [c', show 2 * i < 2 * k by omega] using hca i hi
      · intro i hi
        simpa [c', show 2 * i + 1 < 2 * k by omega] using hcb i hi
    · obtain ⟨M, hM⟩ := h.2
      exact ⟨M, fun s hs ↦ hM ⟨s, hs.1⟩ ⟨mem_univ _, hs.2⟩⟩
  have hGm (t : ℝ≥0) : MeasurableSet[𝓕 t] G :=
    (Filtration.IsComplete.measurableSet_of_null (𝓕 := 𝓕) (ae_iff.1 hG) t).of_compl
  have hr {ω : Ω} (hω : ω ∈ G) (t : ℝ≥0) :
      ∃ l, Tendsto (L · ω) (𝓝[D ∩ Ioi t] t) (𝓝 l) := by
    obtain ⟨s, hsD, hts, -⟩ := hD.exists_between (lt_add_one t)
    obtain ⟨l, hl⟩ := right_limit_of_mem_regularitySet t s hts (hω ⟨s, hsD⟩)
    exact ⟨-l, by simpa only [Pi.neg_apply, neg_neg] using hl.neg⟩
  have hl {ω : Ω} (hω : ω ∈ G) (t : ℝ≥0) :
      ∃ l, Tendsto (L · ω) (𝓝[D ∩ Iio t] t) (𝓝 l) := by
    obtain ⟨s, hsD, hts, -⟩ := hD.exists_between (lt_add_one t)
    obtain ⟨l, hl⟩ := left_limit_of_mem_regularitySet t s hts.le (hω ⟨s, hsD⟩)
    exact ⟨-l, by simpa only [Pi.neg_apply, neg_neg] using hl.neg⟩
  let R (t : ℝ≥0) (ω : Ω) := rightLimWithin (L · ω) D t
  let Y (t : ℝ≥0) := G.indicator (R t)
  have hR {ω : Ω} (hω : ω ∈ G) (t : ℝ≥0) :
      Tendsto (L · ω) (𝓝[D ∩ Ioi t] t) (𝓝 (R t ω)) := by
    rw [inter_comm]
    exact tendsto_rightLimWithin_of_tendsto (by rw [inter_comm]; exact hr hω t)
  have hYa : StronglyAdapted 𝓕 Y := fun t ↦ stronglyMeasurable_of_forall_gt fun u htu ↦ by
    have hne := nhdsWithin_Ioi_inter_neBot_of_nhdsGT_neBot hD t
    rw [inter_comm] at hne
    obtain ⟨v, hv⟩ := exists_seq_tendsto (𝓝[D ∩ Ioi t] t)
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hv.eventually
      (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds htu))))
    refine stronglyMeasurable_of_tendsto atTop
      (f := fun n ↦ G.indicator (L (v (n + N)))) (fun n ↦ ?_) (tendsto_pi_nhds.2 fun ω ↦ ?_)
    · have hn := hN _ (Nat.le_add_left N n)
      exact ((hLa _ hn.1.1).mono (𝓕.mono hn.2.le)).indicator (hGm u)
    · by_cases hω : ω ∈ G
      · simpa only [Y, indicator_of_mem hω, Function.comp_def] using
          (hR hω t).comp (hv.comp (tendsto_add_atTop_nat N))
      · simpa only [Y, indicator_of_notMem hω] using tendsto_const_nhds
  have hYc (ω : Ω) : IsCadlag (Y · ω) := by
    by_cases hω : ω ∈ G
    · have he : (Y · ω) = (R · ω) := funext fun t ↦ indicator_of_mem hω _
      rw [he]
      have hiso (t : ℝ≥0) (ht : 𝓝[>] t = ⊥) : t ∈ D :=
        False.elim ((inferInstance : (𝓝[>] t).NeBot).ne ht)
      refine ⟨fun t ↦ continuousWithinAt_Ioi_iff_Ici.2 ?_, fun t ↦ ?_⟩
      · refine continuousWithinAt_rightLimWithin_Ici_of_dense hD (.of_forall hiso) ?_ ?_
        · simpa only [inter_comm (Ioi t)] using hR hω t
        · exact .of_forall fun u ↦ by simpa only [inter_comm (Ioi u)] using hR hω u
      · obtain ⟨l, hlt⟩ := hl hω t
        exact ⟨l, tendsto_rightLim_nhdsLT hD hiso (.of_forall (hR hω))
          (fun u hu ↦ False.elim ((inferInstance : (𝓝[>] u).NeBot).ne hu)) hlt⟩
    · have he : (Y · ω) = fun _ ↦ 0 := funext fun t ↦ indicator_of_notMem hω _
      rw [he]
      exact IsCadlag.const
  have hY : ∀ᵐ ω ∂P, ∀ t, Tendsto (L · ω) (𝓝[D ∩ Ioi t] t) (𝓝 (Y t ω)) :=
    hG.mono fun ω hω t ↦ by simpa only [Y, indicator_of_mem hω] using hR hω t
  have h := supermartingale_of_dense_rightLimits hD h0D hLa hLi hL0 hLs hYa
    (fun t ↦ hY.mono fun _ hw ↦ hw t)
  exact ⟨Y, hYa, hYc, hY, h⟩

end DenseRightLimits

/-- On the whole half-line, nonnegative wealth processes with uniformly bounded deflated
initial means have a common adapted càdlàg majorant of a right-continuous demand which they
eventually dominate at each date. All deflated supermartingale inequalities and initial budgets
are retained. The cutoff in the input may depend on both the path and the date. Only the reference
deflator needs a càdlàg reciprocal. -/
theorem exists_cadlag_deflated_fatou_majorant_halfLine [IsFiniteMeasure P]
    [𝓕.IsComplete P] [𝓕.IsRightContinuous]
    {𝒵 : Set (ℝ≥0 → Ω → ℝ)} {Z₀ A : ℝ≥0 → Ω → ℝ}
    {X : ℕ → ℝ≥0 → Ω → ℝ} {x : ℝ}
    (hZ₀ : Z₀ ∈ 𝒵)
    (hZa : ∀ Z ∈ 𝒵, StronglyAdapted 𝓕 Z)
    (hZr : ∀ Z ∈ 𝒵, ∀ᵐ ω ∂P, IsRightContinuous (Z · ω))
    (hZpos : ∀ Z ∈ 𝒵, ∀ᵐ ω ∂P, ∀ t, 0 < Z t ω)
    (hZinv : ∀ᵐ ω ∂P, IsCadlag (fun t ↦ (Z₀ t ω)⁻¹))
    (hX₀ : ∀ n, ∀ᵐ ω ∂P, ∀ t, 0 ≤ X n t ω)
    (hX : ∀ n, ∀ Z ∈ 𝒵, Supermartingale (fun t ω ↦ Z t ω * X n t ω) 𝓕 P ∧
      (∫ ω, Z 0 ω * X n 0 ω ∂P) ≤ x)
    (hAr : ∀ᵐ ω ∂P, IsRightContinuous (A · ω))
    (hdom : ∀ᵐ ω ∂P, ∀ t, ∀ᶠ n in atTop, A t ω ≤ X n t ω) :
    ∃ Y : ℝ≥0 → Ω → ℝ, StronglyAdapted 𝓕 Y ∧ (∀ ω, IsCadlag (Y · ω)) ∧
      (∀ ω t, 0 ≤ Y t ω) ∧ (∀ᵐ ω ∂P, ∀ t, A t ω ≤ Y t ω) ∧
      ∀ Z ∈ 𝒵, Supermartingale (fun t ω ↦ Z t ω * Y t ω) 𝓕 P ∧
        (∫ ω, Z 0 ω * Y 0 ω ∂P) ≤ x := by
  classical
  let D : Set ℝ≥0 := insert 0 (range (TopologicalSpace.denseSeq ℝ≥0))
  have hD : Dense D := (TopologicalSpace.denseRange_denseSeq ℝ≥0).mono (subset_insert 0 _)
  have hDc : D.Countable := (countable_range _).insert 0
  have hD₀ : 0 ∈ D := mem_insert _ _
  let U₀ (n : ℕ) (t : ℝ≥0) (ω : Ω) := Z₀ t ω * X n t ω
  have hsm (n : ℕ) : Supermartingale (U₀ n) 𝓕 P := (hX n Z₀ hZ₀).1
  obtain ⟨g, W, hg, hW⟩ := exists_convexHull_tendsto_on_countable_times
    (U := U₀) (C := x) hDc
    (fun n d ↦ ((hsm n).stronglyAdapted d |>.mono (𝓕.le d)).measurable)
    (fun n d ↦ (hsm n).integrable d)
    (fun n d ↦ by
      filter_upwards [hZpos Z₀ hZ₀, hX₀ n] with ω hz hx
      exact mul_nonneg (hz d).le (hx d))
    (fun n d ↦ by
      have hb := (hsm n).setIntegral_le (zero_le (a := (d : ℝ≥0))) MeasurableSet.univ
      simp only [setIntegral_univ] at hb
      exact hb.trans (hX n Z₀ hZ₀).2)
  -- The same coefficients work for all deflators, by lifting the reference combinations.
  let B : (ℝ≥0 → Ω → ℝ) →ₗ[ℝ] (Ω × D → ℝ) :=
    { toFun := fun f z ↦ Z₀ z.2 z.1 * f z.2 z.1
      map_add' := fun _ _ ↦ funext fun _ ↦ mul_add _ _ _
      map_smul' := fun _ _ ↦ funext fun _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hgB (n : ℕ) : g n ∈ B '' convexHull ℝ (range fun k ↦ X (n + k)) := by
    rw [B.image_convexHull, ← range_comp]
    simpa only [B, U₀, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_def] using hg n
  choose f hf hfg using hgB
  have hpoint {a : ℝ} {t : ℝ≥0} {ω : Ω} (n : ℕ)
      (h : ∀ k, a ≤ X (n + k) t ω) : a ≤ f n t ω :=
    convexHull_min (t := {v : ℝ≥0 → Ω → ℝ | a ≤ v t ω}) (range_subset_iff.2 h)
      (convex_halfSpace_ge (f := fun v : ℝ≥0 → Ω → ℝ ↦ v t ω)
        ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩ _) (hf n)
  let M (Z : ℝ≥0 → Ω → ℝ) : (ℝ≥0 → Ω → ℝ) →ₗ[ℝ] (ℝ≥0 → Ω → ℝ) :=
    { toFun := fun v t ω ↦ Z t ω * v t ω
      map_add' := fun _ _ ↦ funext fun _ ↦ funext fun _ ↦ mul_add _ _ _
      map_smul' := fun _ _ ↦ funext fun _ ↦ funext fun _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hM (Z : ℝ≥0 → Ω → ℝ) (hZ : Z ∈ 𝒵) (n : ℕ) :
      Supermartingale (M Z (f n)) 𝓕 P ∧ (∫ ω, M Z (f n) 0 ω ∂P) ≤ x := by
    let K : Set (ℝ≥0 → Ω → ℝ) :=
      {v | Supermartingale v 𝓕 P ∧ (∫ ω, v 0 ω ∂P) ≤ x}
    have hK : Convex ℝ K := by
      rintro u ⟨hu, hub⟩ v ⟨hv, hvb⟩ a b ha hb hab
      refine ⟨(hu.smul_nonneg ha).add (hv.smul_nonneg hb), ?_⟩
      change (∫ ω, a * u 0 ω + b * v 0 ω ∂P) ≤ x
      rw [integral_add ((hu.integrable 0).const_mul a) ((hv.integrable 0).const_mul b),
        integral_const_mul, integral_const_mul]
      calc a * (∫ ω, u 0 ω ∂P) + b * (∫ ω, v 0 ω ∂P) ≤ a * x + b * x :=
            add_le_add (mul_le_mul_of_nonneg_left hub ha) (mul_le_mul_of_nonneg_left hvb hb)
        _ = x := by rw [← add_mul, hab, one_mul]
    exact convexHull_min (t := (M Z) ⁻¹' K) (range_subset_iff.2 fun k ↦ hX (n + k) Z hZ)
      (hK.linear_preimage (M Z)) (hf n)
  have hM₀ (Z : ℝ≥0 → Ω → ℝ) (hZ : Z ∈ 𝒵) (n : ℕ) (t : ℝ≥0) :
      0 ≤ᵐ[P] M Z (f n) t := by
    filter_upwards [hZpos Z hZ, ae_all_iff.2 hX₀] with ω hz hx
    exact mul_nonneg (hz t).le (hpoint n fun k ↦ hx (n + k) t)
  let G : Set Ω := {ω | (∀ d, Tendsto (fun n ↦ g n (ω, d)) atTop (𝓝 (W (ω, d)))) ∧
      ∀ t, 0 < Z₀ t ω}
  have hG : ∀ᵐ ω ∂P, ω ∈ G := by
    filter_upwards [hW, hZpos Z₀ hZ₀] with ω hw hz using ⟨hw, hz⟩
  have hGm (t : ℝ≥0) : MeasurableSet[𝓕 t] G :=
    (Filtration.IsComplete.measurableSet_of_null (𝓕 := 𝓕) (ae_iff.1 hG) t).of_compl
  let L (t : ℝ≥0) (ω : Ω) :=
    if ht : t ∈ D then G.indicator (fun ω ↦ W (ω, ⟨t, ht⟩) / Z₀ t ω) ω else 0
  have hflim {ω : Ω} (hw : ω ∈ G) {t : ℝ≥0} (ht : t ∈ D) :
      Tendsto (fun n ↦ f n t ω) atTop (𝓝 (L t ω)) := by
    rw [show L t ω = W (ω, ⟨t, ht⟩) / Z₀ t ω by simp only [L, dite_eq_left ht, indicator_of_mem hw]]
    refine ((hw.1 ⟨t, ht⟩).div_const (Z₀ t ω)).congr fun n ↦ ?_
    rw [← hfg n]
    change Z₀ t ω * f n t ω / Z₀ t ω = _
    rw [mul_comm (Z₀ t ω), mul_div_cancel_right₀ _ (hw.2 t).ne']
  let LZ (Z : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) := Z t ω * L t ω
  have hLlim (Z : ℝ≥0 → Ω → ℝ) {t : ℝ≥0} (ht : t ∈ D) :
      ∀ᵐ ω ∂P, Tendsto (fun n ↦ M Z (f n) t ω) atTop (𝓝 (LZ Z t ω)) :=
    hG.mono fun ω hw ↦ (hflim hw ht).const_mul (Z t ω)
  let : Countable D := hDc.to_subtype
  let : Bot D := ⟨⟨0, hD₀⟩⟩
  let : OrderBot D := ⟨fun d ↦ zero_le (a := (d : ℝ≥0))⟩
  let 𝓖 := sample 𝓕 D
  have hLs (Z : ℝ≥0 → Ω → ℝ) (hZ : Z ∈ 𝒵) : Supermartingale (fun d : D ↦ LZ Z d) 𝓖 P := by
    have ha (d : D) : StronglyMeasurable[𝓕 d] (LZ Z d) := by
      refine stronglyMeasurable_of_tendsto atTop (f := fun n ↦ G.indicator (M Z (f n) d))
        (fun n ↦ ((hM Z hZ n).1.stronglyAdapted d).indicator (hGm d))
        (tendsto_pi_nhds.2 fun ω ↦ ?_)
      by_cases hw : ω ∈ G
      · simp only [indicator_of_mem hw]
        exact (hflim hw d.2).const_mul (Z d ω)
      · simp only [indicator_of_notMem hw, LZ, L, dite_eq_left d.2, mul_zero]
        exact tendsto_const_nhds
    refine supermartingale_of_lower_bounded_limits (fun d ↦ ha d)
      (Y := fun n (d : D) ↦ M Z (f n) d)
      (fun n ↦ ⟨fun d ↦ (hM Z hZ n).1.stronglyAdapted d,
        fun d e hde ↦ (hM Z hZ n).1.condExp_ae_le hde, fun d ↦ (hM Z hZ n).1.integrable d⟩)
      (fun n ↦ (hM Z hZ n).2)
      (fun d ↦ ⟨0, integrable_zero _ _ _, fun n ↦ hM₀ Z hZ n d⟩) (fun d ↦ hLlim Z d.2)
  have hL₀ (Z : ℝ≥0 → Ω → ℝ) (hZ : Z ∈ 𝒵) (t : ℝ≥0) (ht : t ∈ D) : 0 ≤ᵐ[P] LZ Z t := by
    filter_upwards [hLlim Z ht, ae_all_iff.2 fun n ↦ hM₀ Z hZ n t] with ω hw h₀
    exact ge_of_tendsto' hw h₀
  have hLb (Z : ℝ≥0 → Ω → ℝ) (hZ : Z ∈ 𝒵) : (∫ ω, LZ Z 0 ω ∂P) ≤ x :=
    (integrable_and_integral_le_of_tendsto (fun n ↦ (hM Z hZ n).1.integrable 0)
      (integrable_zero _ _ _) (fun n ↦ hM₀ Z hZ n 0) (.of_forall fun n ↦ (hM Z hZ n).2)
      tendsto_const_nhds (hLlim Z hD₀)).2
  obtain ⟨U, hUa, hUc, hUlim, -, -⟩ := exists_cadlag_dense_rightLimits hD hDc hD₀
    (fun d hd ↦ (hLs Z₀ hZ₀).stronglyAdapted ⟨d, hd⟩)
    (fun d hd ↦ (hLs Z₀ hZ₀).integrable ⟨d, hd⟩) (hL₀ Z₀ hZ₀)
    (fun s hs t ht hst E hE ↦
      (hLs Z₀ hZ₀).setIntegral_le (i := ⟨s, hs⟩) (j := ⟨t, ht⟩) hst hE)
  let H : Set Ω := {ω | IsCadlag (fun t ↦ (Z₀ t ω)⁻¹) ∧
      (∀ t, 0 < Z₀ t ω) ∧ (∀ t, 0 ≤ U t ω)}
  have hH : ∀ᵐ ω ∂P, ω ∈ H := by
    filter_upwards [hZinv, hZpos Z₀ hZ₀, hUlim,
      ae_all_iff.2 fun d : D ↦ hL₀ Z₀ hZ₀ d d.2] with ω hc hp hu h₀
    refine ⟨hc, hp, fun t ↦ ?_⟩
    have hne := nhdsWithin_Ioi_inter_neBot_of_nhdsGT_neBot hD t
    rw [inter_comm] at hne
    refine ge_of_tendsto (hu t) ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact h₀ ⟨u, hu.1⟩
  have hHm (t : ℝ≥0) : MeasurableSet[𝓕 t] H :=
    (Filtration.IsComplete.measurableSet_of_null (𝓕 := 𝓕) (ae_iff.1 hH) t).of_compl
  let Y (t : ℝ≥0) := H.indicator fun ω ↦ U t ω * (Z₀ t ω)⁻¹
  have hYa : StronglyAdapted 𝓕 Y := fun t ↦ ((hUa t).mul
    ((hZa Z₀ hZ₀ t).measurable.inv.stronglyMeasurable)).indicator (hHm t)
  have hYc (ω : Ω) : IsCadlag (Y · ω) := by
    by_cases hw : ω ∈ H
    · simp only [Y, indicator_of_mem hw]
      exact (hUc ω).mul hw.1
    · simp only [Y, indicator_of_notMem hw]
      exact IsCadlag.const
  have hY₀ (ω : Ω) (t : ℝ≥0) : 0 ≤ Y t ω := by
    by_cases hw : ω ∈ H
    · simp only [Y, indicator_of_mem hw]
      exact mul_nonneg (hw.2.2 t) (inv_nonneg.2 (hw.2.1 t).le)
    · simp [Y, hw]
  have hright {F : ℝ≥0 → ℝ} (hr : IsRightContinuous F) (t : ℝ≥0) :
      Tendsto F (𝓝[D ∩ Ioi t] t) (𝓝 (F t)) :=
    (hr t).tendsto.mono_left (nhdsWithin_mono _ inter_subset_right)
  have hYlim : ∀ᵐ ω ∂P, ∀ t, Tendsto (L · ω) (𝓝[D ∩ Ioi t] t) (𝓝 (Y t ω)) := by
    filter_upwards [hUlim, hH] with ω hu hw t
    have hv := (hu t).mul (hright hw.1.isRightContinuous t)
    have he (u : ℝ≥0) : LZ Z₀ u ω * (Z₀ u ω)⁻¹ = L u ω := by
      dsimp only [LZ]
      rw [mul_comm (Z₀ u ω), mul_assoc, mul_inv_cancel₀ (hw.2.1 u).ne', mul_one]
    simpa only [Y, indicator_of_mem hw, he] using hv
  have hYA : ∀ᵐ ω ∂P, ∀ t, A t ω ≤ Y t ω := by
    filter_upwards [hdom, hG, hAr, hYlim] with ω hω hw ha hy t
    have hne := nhdsWithin_Ioi_inter_neBot_of_nhdsGT_neBot hD t
    rw [inter_comm] at hne
    have hle (u : ℝ≥0) (hu : u ∈ D) : A u ω ≤ L u ω := by
      obtain ⟨N, hN⟩ := eventually_atTop.1 (hω u)
      refine ge_of_tendsto (hflim hw hu) ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      exact hpoint n fun k ↦ hN (n + k) (hn.trans (Nat.le_add_right n k))
    refine le_of_tendsto_of_tendsto (hright ha t) (hy t) ?_
    filter_upwards [self_mem_nhdsWithin] with u hu using hle u hu.1
  refine ⟨Y, hYa, hYc, hY₀, hYA, fun Z hZ ↦ ?_⟩
  have hZY : Supermartingale (fun t ω ↦ Z t ω * Y t ω) 𝓕 P ∧
      (∫ ω, Z 0 ω * Y 0 ω ∂P) ≤ ∫ ω, LZ Z 0 ω ∂P := by
    refine supermartingale_of_dense_rightLimits hD hD₀
      (fun d hd ↦ (hLs Z hZ).stronglyAdapted ⟨d, hd⟩)
      (fun d hd ↦ (hLs Z hZ).integrable ⟨d, hd⟩) (hL₀ Z hZ)
      (fun s hs t ht hst E hE ↦ (hLs Z hZ).setIntegral_le (i := ⟨s, hs⟩)
        (j := ⟨t, ht⟩) hst hE) ((hZa Z hZ).mul hYa) fun t ↦ ?_
    filter_upwards [hYlim, hZr Z hZ] with ω hy hz
    exact (hright hz t).mul (hy t)
  exact ⟨hZY.1, hZY.2.trans (hLb Z hZ)⟩

/-- A sequence of nonnegative processes whose deflated stopped products are supermartingales
has a single adapted càdlàg majorant of any eventually dominated right-continuous reward.
All deflators retain their supermartingale and initial-budget inequalities. Only the reference
deflator needs a càdlàg stopped reciprocal: positivity at the dates alone need not keep its
left limits away from zero. -/
theorem exists_cadlag_deflated_fatou_majorant [IsProbabilityMeasure P]
    [𝓕.IsComplete P] [𝓕.IsRightContinuous]
    {T : ℝ≥0} {𝒵 : Set (ℝ≥0 → Ω → ℝ)} {Z₀ A : ℝ≥0 → Ω → ℝ}
    {X : ℕ → ℝ≥0 → Ω → ℝ} {x : ℝ}
    (hZ₀ : Z₀ ∈ 𝒵)
    (hZa : ∀ Z ∈ 𝒵, StronglyAdapted 𝓕 Z)
    (hZr : ∀ Z ∈ 𝒵, ∀ᵐ ω ∂P, IsRightContinuous (Z · ω))
    (hZpos : ∀ Z ∈ 𝒵, ∀ᵐ ω ∂P, ∀ t ≤ T, 0 < Z t ω)
    (hZinv : ∀ᵐ ω ∂P, IsCadlag (fun t ↦ (Z₀ (min t T) ω)⁻¹))
    (hX₀ : ∀ n, ∀ᵐ ω ∂P, ∀ t ≤ T, 0 ≤ X n t ω)
    (hX : ∀ n, ∀ Z ∈ 𝒵, Supermartingale
      (fun t ω ↦ Z (min t T) ω * X n (min t T) ω) 𝓕 P ∧
      (∫ ω, Z 0 ω * X n 0 ω ∂P) ≤ x)
    (hAr : ∀ᵐ ω ∂P, IsRightContinuous (A · ω))
    (hdom : ∀ᵐ ω ∂P, ∃ N : ℕ, ∀ n ≥ N, ∀ t ≤ T, A t ω ≤ X n t ω) :
    ∃ Y : ℝ≥0 → Ω → ℝ, StronglyAdapted 𝓕 Y ∧ (∀ ω, IsCadlag (Y · ω)) ∧
      (∀ ω t, 0 ≤ Y t ω) ∧ (∀ᵐ ω ∂P, ∀ t ≤ T, A t ω ≤ Y t ω) ∧
      ∀ Z ∈ 𝒵, Supermartingale (fun t ω ↦ Z (min t T) ω * Y (min t T) ω) 𝓕 P ∧
        (∫ ω, Z 0 ω * Y 0 ω ∂P) ≤ x := by
  let F (Z : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) := Z (min t T)
  have hFm (Z : ℝ≥0 → Ω → ℝ) (hZ : Z ∈ 𝒵) : F Z ∈ F '' 𝒵 := mem_image_of_mem F hZ
  have hFr {Z : ℝ≥0 → Ω → ℝ} {ω : Ω} (hr : IsRightContinuous (Z · ω)) :
      IsRightContinuous (F Z · ω) :=
    hr.comp_of_monotone_of_continuous (monotone_id.min monotone_const)
      (continuous_id.min continuous_const)
  obtain ⟨Y, hYa, hYc, hY₀, hYA, hY⟩ := exists_cadlag_deflated_fatou_majorant_halfLine
    (𝒵 := F '' 𝒵) (Z₀ := F Z₀) (A := F A) (X := fun n ↦ F (X n)) (x := x) (hFm Z₀ hZ₀)
    (by
      rintro _ ⟨Z, hZ, rfl⟩ t
      exact (hZa Z hZ _).mono (𝓕.mono (min_le_left t T)))
    (by
      rintro _ ⟨Z, hZ, rfl⟩
      exact (hZr Z hZ).mono fun ω hw ↦ hFr hw)
    (by
      rintro _ ⟨Z, hZ, rfl⟩
      exact (hZpos Z hZ).mono fun ω hw t ↦ hw _ (min_le_right t T))
    hZinv
    (fun n ↦ (hX₀ n).mono fun ω hw t ↦ hw _ (min_le_right t T))
    (by
      rintro n _ ⟨Z, hZ, rfl⟩
      simpa only [F, min_eq_left (zero_le (a := T))] using hX n Z hZ)
    (hAr.mono fun ω hw ↦ hFr hw)
    (hdom.mono fun ω ⟨N, hN⟩ t ↦ eventually_atTop.2
      ⟨N, fun n hn ↦ hN n hn _ (min_le_right t T)⟩)
  refine ⟨Y, hYa, hYc, hY₀, hYA.mono (fun ω hw t ht ↦ ?_), fun Z hZ ↦ ?_⟩
  · simpa only [F, min_eq_left ht] using hw t
  · obtain ⟨hU, hb⟩ := hY (F Z) (hFm Z hZ)
    have hzmin (t : ℝ≥0) : F Z (min t T) = Z (min t T) :=
      congrArg Z (min_eq_left (min_le_right _ _))
    refine ⟨supermartingale_of_setIntegral_le
      (X := fun t ω ↦ Z (min t T) ω * Y (min t T) ω)
      (fun t ↦ by simpa only [hzmin t] using
        (hU.stronglyAdapted (min t T)).mono (𝓕.mono (min_le_left t T)))
      (fun t ↦ by simpa only [hzmin t] using hU.integrable (min t T))
      (fun s t hst E hE ↦ ?_), ?_⟩
    · rcases le_total T s with hs | hs
      · simp only [min_eq_right hs, min_eq_right (hs.trans hst), le_rfl]
      · simpa only [hzmin t, F, min_eq_left hs] using hU.setIntegral_le (le_min hst hs) hE
    · simpa only [F, min_eq_left (zero_le (a := T))] using hb

end MathFinLib
