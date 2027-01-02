/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Jumps.CompensatedItoLevyTruncation
public import MathFinLib.Probability.Jumps.PoissonRandomMeasureAtoms
public import MathFinLib.Probability.Martingales.Semimartingale.PredictableBracket
public import MathFinLib.Probability.Martingales.Semimartingale.IntegralRules

/-!
# Càdlàg limits of compensated-Poisson truncations

From càdlàg martingale realizations of the finite-mark truncations in a common complete
filtration, Doob's inequality turns the `L²` tail estimate into a limit uniform on compacts
in probability. This limit realizes the compensated-Poisson slab integrals and is a martingale
in the same filtration. If the truncated jumps stabilize, the limiting jumps are those values.

## Main results

* `exists_cadlag_levySlabIntegral_of_markClip`: construction of the càdlàg martingale limit,
  given the finite-mark realizations and their agreement with the slab integrals.
* `TendstoUcp.ae_jump_eq_of_eventually`: jump identification from eventual equality on
  the approximating paths.
* `exists_cadlag_levySlabIntegral_with_jumps`: constructs the limit and identifies its jumps
  from the finite-cutoff agreement between the `L²` operator and the compensated mark integral.

## References

* [D. Applebaum, *Lévy Processes and Stochastic Calculus*][Applebaum2009], §4.2

## Tags

compensated Poisson integral, càdlàg martingale, truncation, Doob inequality, MSC 60H05, MSC 60G51
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology InnerProductSpace

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]
  {𝓕 : Filtration ℝ≥0 mΩ}

/-- Given càdlàg martingale realizations of the truncated integrals in a common complete
filtration, the full integral has a càdlàg martingale realization in that filtration. The
proof uses Doob's `L²` inequality on the truncation differences, not `L¹` of the jump size. -/
theorem exists_cadlag_levySlabIntegral_of_markClip [𝓕.IsComplete P] (N : PoissonRandomMeasure P ν)
    (H : levyClosure N) {A : ℕ → Set E} (hA : ∀ n, MeasurableSet (A n)) (hmono : Monotone A)
    (hcover : ⋃ n, A n = univ) {Y : ℕ → ℝ≥0 → Ω → ℝ} (hY : ∀ n, Martingale (Y n) 𝓕 P)
    (hc : ∀ n ω, IsCadlag (Y n · ω))
    (he : ∀ n (t : ℝ≥0), Y n t =ᵐ[P] ⇑(levySlabIntegral N 0 t (levyMarkClip N (hA n) H))) :
    ∃ M : ℝ≥0 → Ω → ℝ, Martingale M 𝓕 P ∧ (∀ ω, IsCadlag (M · ω)) ∧
      TendstoUcp P Y atTop M ∧ ∀ t : ℝ≥0, M t =ᵐ[P] ⇑(levySlabIntegral N 0 t H) := by
  let V (t : ℝ≥0) := levySlabIntegral N 0 t H
  let Vn (n : ℕ) (t : ℝ≥0) := levySlabIntegral N 0 t (levyMarkClip N (hA n) H)
  have hlim (t : ℝ≥0) : Tendsto (fun n ↦ Vn n t) atTop (𝓝 (V t)) :=
    ((levySlabIntegral N 0 t).continuous.tendsto H).comp (tendsto_levyMarkClip N H hA hmono hcover)
  have hsq (k l : ℕ) (T : ℝ≥0) :
      ∫⁻ ω, ‖(Y k - Y l) T ω‖ₑ ^ 2 ∂P = ‖Vn k T - Vn l T‖ₑ ^ 2 := by
    have h := eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero
      (((hY k).sub (hY l)).integrable T).1
    have heq : (Y k - Y l) T =ᵐ[P] ⇑(Vn k T - Vn l T) := by
      filter_upwards [he k T, he l T, Lp.coeFn_sub (Vn k T) (Vn l T)] with ω hk hl hkl
      simp only [Pi.sub_apply] at hkl ⊢
      rw [hk, hl, hkl]
    rw [Lp.eNorm_def, ← eLpNorm_congr_ae heq]
    simpa using h.symm
  have hCauchy (T : ℝ≥0) (ε : ℝ≥0∞) (hε : 0 < ε) : ∃ K, ∀ k ≥ K, ∀ l ≥ K,
      P {ω | ε ≤ supUpTo T (Y k - Y l) ω} ≤ ε := by
    set a : ℝ≥0∞ := min ε 1
    have ha0 : a ≠ 0 := (lt_min hε one_pos).ne'
    have ha1 : a ≤ 1 := min_le_right _ _
    have hat : a ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top ha1
    obtain ⟨K, hK⟩ := EMetric.cauchySeq_iff.1 (hlim T).cauchySeq (a ^ 2 / 2)
      (ENNReal.half_pos (pow_ne_zero 2 ha0))
    refine ⟨K, fun k hk l hl ↦ ?_⟩
    have hsub : {ω | ε ≤ supUpTo T (Y k - Y l) ω} ⊆
        {ω | a ≤ supUpTo T (Y k - Y l) ω} :=
      fun ω hω ↦ (min_le_left ε 1).trans (show ε ≤ supUpTo T (Y k - Y l) ω from hω)
    refine (measure_mono hsub).trans ?_
    have hr (ω : Ω) : IsRightContinuous ((Y k - Y l) · ω) :=
      ((hc k ω).sub (hc l ω)).isRightContinuous
    have hkl := (hY k).sub (hY l)
    have hsup : AEMeasurable (fun ω ↦ supUpTo T (Y k - Y l) ω ^ 2) P :=
      (((measurable_supUpTo hkl.stronglyAdapted hr T).mono (𝓕.le T) le_rfl).pow_const
        2).aemeasurable
    have hdist : ‖Vn k T - Vn l T‖ₑ ≤ a ^ 2 / 2 := by
      rw [← eDist_eq_eNorm_sub]
      exact (hK k hk l hl).le
    calc
      P {ω | a ≤ supUpTo T (Y k - Y l) ω}
          ≤ P {ω | a ^ 2 ≤ supUpTo T (Y k - Y l) ω ^ 2} :=
        measure_mono fun ω hω ↦ pow_le_pow_left' hω 2
      _ ≤ (4 * (a ^ 2 / 2) ^ 2) / a ^ 2 := by
        refine (meas_ge_le_lintegral_div hsup (pow_ne_zero 2 ha0)
          (ENNReal.pow_ne_top hat)).trans ?_
        gcongr
        exact (lintegral_supUpTo_sq_le_of_martingale hkl hr T).trans
          (mul_le_mul_right ((hsq k l T).trans_le (pow_le_pow_left' hdist 2)) 4)
      _ = a ^ 2 := by
        have h4 : 4 * (a ^ 2 / 2) ^ 2 = a ^ 2 * a ^ 2 := by
          rw [ENNReal.div_eq_inv_mul, mul_pow, ← mul_assoc, show (4 : ℝ≥0∞) = 2 ^ 2 by norm_num,
            ← mul_pow, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow, one_mul,
            sq (a ^ 2)]
        rw [h4, ENNReal.mul_div_cancel_right (pow_ne_zero 2 ha0) (ENNReal.pow_ne_top hat)]
      _ ≤ a := by rw [sq]; exact mul_le_of_le_one_left zero_le ha1
      _ ≤ ε := min_le_left _ _
  obtain ⟨M, hMa, hMc, hU⟩ := exists_tendstoUcp_of_cauchy
    (fun n ↦ (hY n).stronglyAdapted) hc hCauchy
  have hMV (t : ℝ≥0) : M t =ᵐ[P] ⇑(V t) := by
    have h1 : TendstoInMeasure P (fun n ↦ Y n t) atTop (M t) := fun ε hε ↦
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hU t ε hε)
        (fun _ ↦ zero_le) fun n ↦ measure_mono fun ω hω ↦ le_trans
          (show ε ≤ ‖(Y n - M) t ω‖ₑ by simpa [eDist_eq_eNorm_sub] using hω)
          (enorm_le_supUpTo _ le_rfl ω)
    exact tendstoInMeasure_ae_unique h1 ((tendstoInMeasure_of_tendsto_Lp (hlim t)).congr_left
      fun n ↦ (he n t).symm)
  refine ⟨M, martingale_iff_setIntegral_eq.2 ⟨hMa, fun t ↦
    ((Lp.memLp (V t)).integrable one_le_two).congr (hMV t).symm, ?_⟩, hMc, hU, hMV⟩
  intro s t hst B hB
  have hBm := 𝓕.le s B hB
  let e := indicatorConstLp 2 hBm (measure_ne_top P B) (1 : ℝ)
  have hInner (z : Lp ℝ 2 P) : ⟪e, z⟫_ℝ = ∫ ω in B, z ω ∂P :=
    L2.inner_indicatorConstLp_one hBm (measure_ne_top P B) z
  have hSet (r : ℝ≥0) : Tendsto (fun n ↦ ∫ ω in B, Y n r ω ∂P) atTop
      (𝓝 (∫ ω in B, M r ω ∂P)) := by
    rw [integral_congr_ae (ae_restrict_of_ae (hMV r)), ← hInner]
    have hCont : Continuous (fun z : Lp ℝ 2 P ↦ ⟪e, z⟫_ℝ) :=
      continuous_const.inner continuous_id
    refine ((hCont.tendsto (V r)).comp (hlim r)).congr fun n ↦ ?_
    change ⟪e, Vn n r⟫_ℝ = _
    rw [hInner]
    exact integral_congr_ae (ae_restrict_of_ae (he n r).symm)
  exact tendsto_nhds_unique (hSet s) ((hSet t).congr fun n ↦ ((hY n).setIntegral_eq hst hB).symm)

omit [IsProbabilityMeasure P] in
/-- A locally uniform limit in probability of càdlàg processes inherits their stabilized
jumps almost surely, simultaneously at all positive times. In particular, an increasing
mark exhaustion stabilizes a jump as soon as it contains that jump's mark. -/
theorem TendstoUcp.ae_jump_eq_of_eventually {Y : ℕ → ℝ≥0 → Ω → ℝ} {M J : ℝ≥0 → Ω → ℝ}
    (h : TendstoUcp P Y atTop M) (hY : ∀ n ω, IsCadlag (Y n · ω))
    (hM : ∀ ω, IsCadlag (M · ω))
    (hJ : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t → ∀ᶠ n in atTop,
      Y n t ω - leftProcess (Y n) (t, ω) = J t ω) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t → M t ω - leftProcess M (t, ω) = J t ω := by
  obtain ⟨φ, hφ, hU⟩ := h.exists_subseq
  filter_upwards [hU, hJ] with ω hω hj t ht
  have h₁ := tendsto_of_supUpTo le_rfl (hω t)
  have h₂ := tendsto_leftLim_of_supUpTo (fun n ↦ hY (φ n) ω) (hM ω) le_rfl (hω t)
  exact tendsto_nhds_unique (h₁.sub h₂)
    (tendsto_const_nhds.congr' ((hφ.tendsto_atTop.eventually (hj t ht)).mono fun _ hn ↦ hn.symm))

/-- An increasing exhaustion eventually retains the sole mark, if any, at each time.
This statement holds on one event, not merely almost surely at each deterministic time. -/
private theorem ae_eventually_markClip_at_time [StandardBorelSpace E]
    (N : PoissonRandomMeasure P ν) {A : ℕ → Set E} (hmono : Monotone A) (hcover : ⋃ n, A n = univ)
    (G : (ℝ≥0 × Ω) × E → ℝ) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∀ᶠ n in atTop,
      (∫ z in {(t : ℝ)} ×ˢ univ, (univ ×ˢ A n).indicator G (markPoint ω z) ∂N.N ω) =
        ∫ z in {(t : ℝ)} ×ˢ univ, G (markPoint ω z) ∂N.N ω := by
  filter_upwards [N.isPoissonRandomMeasure.ae_exists_eq_count_restrict] with
    ω ⟨Z, hZ, _, hZinj, hN⟩ t
  let S := {(t : ℝ)} ×ˢ (univ : Set E)
  have hS : MeasurableSet S := (measurableSet_singleton _).prod MeasurableSet.univ
  change ∀ᶠ n in atTop, (∫ z in S, (univ ×ˢ A n).indicator G (markPoint ω z) ∂N.N ω) =
    ∫ z in S, G (markPoint ω z) ∂N.N ω
  simp only [hN, Measure.restrict_restrict hS]
  by_cases hnon : (S ∩ Z).Nonempty
  · obtain ⟨z₀, hz₀⟩ := hnon
    obtain ⟨k, hk⟩ := mem_iUnion.1 (show z₀.2 ∈ ⋃ n, A n by rw [hcover]; trivial)
    filter_upwards [eventually_ge_atTop k] with n hn
    refine setIntegral_congr_fun (hS.inter hZ.measurableSet) fun z hz ↦ ?_
    have hz' : z = z₀ := hZinj hz.2 hz₀.2 ((mem_singleton_iff.1 hz.1.1).trans
      (mem_singleton_iff.1 hz₀.1.1).symm)
    subst z
    exact indicator_of_mem (show markPoint ω z₀ ∈ univ ×ˢ A n from ⟨mem_univ _, hmono hn hk⟩) _
  · rw [Set.not_nonempty_iff_eq_empty.1 hnon]
    simp

/-- Construct a càdlàg square-integrable Poisson integral and identify all its jumps, assuming
only the finite-cutoff agreement with the pathwise compensated integrals. The marked field need
not have a first moment on the full mark space. The complete filtration must have the given jump
intensity; no enlargement of the filtration is made by the limit. -/
theorem exists_cadlag_levySlabIntegral_with_jumps [𝓕.IsComplete P] [StandardBorelSpace E]
    (N : PoissonRandomMeasure P ν) (hN : HasJumpIntensity 𝓕 P N.N ν) (H : levyClosure N)
    {G : (ℝ≥0 × Ω) × E → ℝ} (hG : Measurable[𝓕.predictable.prod inferInstance] G)
    {A : ℕ → Set E} (hA : ∀ n, MeasurableSet (A n)) (hmono : Monotone A)
    (hcover : ⋃ n, A n = univ)
    (hGi : ∀ n (t : ℝ≥0), ∫⁻ ω, ∫⁻ z in Ioc (0 : ℝ) t ×ˢ univ,
      ‖(univ ×ˢ A n).indicator G (markPoint ω z)‖ₑ ∂referenceIntensity ν ∂P ≠ ∞)
    (he : ∀ n (t : ℝ≥0), compensatedMarkIntegral N.N ν ((univ ×ˢ A n).indicator G) t
      =ᵐ[P] ⇑(levySlabIntegral N 0 t (levyMarkClip N (hA n) H))) :
    ∃ M : ℝ≥0 → Ω → ℝ, Martingale M 𝓕 P ∧ (∀ ω, IsCadlag (M · ω)) ∧
      (∀ t : ℝ≥0, M t =ᵐ[P] ⇑(levySlabIntegral N 0 t H)) ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t → M t ω - leftProcess M (t, ω) =
        ∫ z in {(t : ℝ)} ×ˢ univ, G (markPoint ω z) ∂N.N ω := by
  let Gn (n : ℕ) := (univ ×ˢ A n).indicator G
  have hGn (n : ℕ) : Measurable[𝓕.predictable.prod inferInstance] (Gn n) :=
    Measurable.indicator hG (@MeasurableSet.prod _ _ 𝓕.predictable _ _ _ MeasurableSet.univ (hA n))
  have hν (n : ℕ) : ∀ᵐ ω ∂P, IsMarkIntegrable (fun _ ↦ referenceIntensity ν) (Gn n) ω := by
    have href := hasJumpIntensity_referenceIntensity (ν := ν) 𝓕 P
    filter_upwards [ae_all_iff.2 fun T : ℕ ↦
      (href.integrable_and_integral_eq (hGn n) (hGi n T)).1] with ω hω t
    obtain ⟨T, hT⟩ := exists_nat_ge t
    exact (hω T).mono_set (prod_mono (Ioc_subset_Ioc_right (by exact_mod_cast hT)) subset_rfl)
  choose hi Y _ hYa hYc hYe using fun n ↦
    hN.exists_isLocalMartingale_compensatedMarkIntegral (hGn n) (hν n)
  have hY (n : ℕ) : Martingale (Y n) 𝓕 P :=
    (hN.martingale_compensatedMarkIntegral (hGn n) (hGi n)).congr (hYa n)
      (fun t ↦ (hYe n).mono fun ω hω ↦ hω t)
  have hcut (n : ℕ) (t : ℝ≥0) :
      Y n t =ᵐ[P] ⇑(levySlabIntegral N 0 t (levyMarkClip N (hA n) H)) := by
    have hYn : Y n t =ᵐ[P] compensatedMarkIntegral N.N ν (Gn n) t :=
      (hYe n).mono fun ω hω ↦ (hω t).symm
    exact hYn.trans (he n t)
  obtain ⟨M, hM, hMc, hU, hMe⟩ :=
    exists_cadlag_levySlabIntegral_of_markClip N H hA hmono hcover hY hYc hcut
  refine ⟨M, hM, hMc, hMe, hU.ae_jump_eq_of_eventually hYc hMc ?_⟩
  have hYn (n : ℕ) : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t →
      Y n t ω - leftProcess (Y n) (t, ω) =
        ∫ z in {(t : ℝ)} ×ˢ univ, Gn n (markPoint ω z) ∂N.N ω := by
    filter_upwards [hi n, hν n, hYe n] with ω hiω hνω heω t ht
    have hePath : (Y n · ω) = (compensatedMarkIntegral N.N ν (Gn n) · ω) :=
      funext fun t ↦ (heω t).symm
    have hl := leftLim_add_mul hiω.isCadlag hνω.isCadlag (-1) t
    rw [hνω.continuous.continuousAt.continuousWithinAt.leftLim_eq] at hl
    simp only [neg_one_mul, ← sub_eq_add_neg] at hl
    rw [leftProcess, hePath, ← heω t]
    simp only [compensatedMarkIntegral]
    rw [hl, sub_sub_sub_cancel_right, hiω.sub_leftLim ht]
  filter_upwards [ae_all_iff.2 hYn, ae_eventually_markClip_at_time N hmono hcover G]
    with ω hω hj t ht
  filter_upwards [hj t] with n hn
  exact (hω n t ht).trans hn

end MathFinLib
