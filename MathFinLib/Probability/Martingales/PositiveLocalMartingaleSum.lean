/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Martingales.Semimartingale.SigmaMartingale
public import MathFinLib.Probability.Martingales.SupermartingaleMaximal

/-!
# Countable sums of nonnegative local martingales

An increasing sequence of nonnegative local martingales whose initial means are bounded
has a càdlàg local martingale limit. The maximal inequality controls the difference of two
members by their difference at time zero. Fatou's lemma then gives integrability at the
limit's level stopping times, including the possible overshoot.

## Main results

* `exists_isLocalMartingale_of_monotone`: increasing nonnegative local martingales with bounded
  initial means converge uniformly on bounded intervals in probability and pointwise almost surely.
* `exists_isLocalMartingale_hasSum`: a countable sum with an integrable bound on the initial
  partial sums has a local martingale version.
* `exists_isLocalMartingale_hasSum_of_summable_means`: the same for summable initial means.

## References

* [P. Protter, *Stochastic Integration and Differential Equations*][Protter2005], chapter IV.

## Tags

nonnegative local martingale, countable sum, maximal inequality, localization, MSC 60G44
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {X : ℕ → ℝ≥0 → Ω → ℝ}

private theorem measure_supUpTo_le_initial {Y : ℝ≥0 → Ω → ℝ}
    (hM : Supermartingale Y 𝓕 P) (hc : ∀ ω, IsRightContinuous (Y · ω))
    (hn : ∀ᵐ ω ∂P, ∀ t, 0 ≤ Y t ω) (T : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) {ε : ℝ≥0∞}
    (hδε : ENNReal.ofReal δ < ε) :
    P {ω | ε ≤ supUpTo T Y ω} ≤ ENNReal.ofReal ((∫ ω, Y 0 ω ∂P) / δ) := by
  refine (measure_mono_ae ?_).trans
    (hM.measure_exists_le_le (fun t ↦ hn.mono fun _ hω ↦ hω t) (.of_forall hc) hδ)
  filter_upwards [hn] with ω hω (h : ε ≤ supUpTo T Y ω)
  obtain ⟨t, ht⟩ := lt_iSup_iff.1 (hδε.trans_le h)
  rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hω t)] at ht
  exact ⟨t, (lt_of_not_ge fun ht' ↦ ht.not_ge (ENNReal.ofReal_le_ofReal ht')).le⟩

/-- Increasing nonnegative càdlàg local martingales with uniformly bounded initial means have a
càdlàg local martingale limit. Both convergence uniformly on bounded intervals in probability and
pointwise convergence at all times on one set of full measure hold. -/
theorem exists_isLocalMartingale_of_monotone [𝓕.IsComplete P]
    (hM : ∀ n, IsLocalMartingale (X n) 𝓕 P) (ha : ∀ n, StronglyAdapted 𝓕 (X n))
    (hc : ∀ n ω, IsCadlag (X n · ω)) (hi : ∀ n, Integrable (X n 0) P)
    (hn : ∀ᵐ ω ∂P, ∀ t n, 0 ≤ X n t ω)
    (hm : ∀ᵐ ω ∂P, ∀ t, Monotone (fun n ↦ X n t ω))
    {C : ℝ} (hC : ∀ n, ∫ ω, X n 0 ω ∂P ≤ C) :
    ∃ Y : ℝ≥0 → Ω → ℝ, StronglyAdapted 𝓕 Y ∧ (∀ ω, IsCadlag (Y · ω)) ∧
      IsLocalMartingale Y 𝓕 P ∧ TendstoUcp P X atTop Y ∧
      ∀ᵐ ω ∂P, ∀ t, Tendsto (fun n ↦ X n t ω) atTop (𝓝 (Y t ω)) := by
  let a (n : ℕ) := ∫ ω, X n 0 ω ∂P
  have ham : Monotone a := fun i j hij ↦
    integral_mono_ae (hi i) (hi j) (hm.mono fun ω hω ↦ hω 0 hij)
  have hab : BddAbove (range a) := ⟨C, forall_mem_range.2 hC⟩
  obtain ⟨Y, hYa, hYc, hY⟩ := exists_tendstoUcp_of_cauchy (P := P) ha hc fun T ε hε ↦ by
    obtain ⟨δ, -, hδ, hδε⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
    have hδ' := ENNReal.ofReal_pos.1 hδ
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_atTop_ciSup ham hab).eventually
      (lt_mem_nhds (sub_lt_self (⨆ i, a i) (mul_pos hδ' hδ'))))
    have htail (i j : ℕ) (hij : i ≤ j) (hNi : N ≤ i) :
        P {ω | ε ≤ supUpTo T (X j - X i) ω} ≤ ε := by
      let D := X j - X i
      have hD : ∀ᵐ ω ∂P, ∀ t, 0 ≤ D t ω :=
        hm.mono fun ω hω t ↦ sub_nonneg.2 (hω t hij)
      have hS : Supermartingale D 𝓕 P := supermartingale_of_isLocalMartingale_of_integrable_le
        (isLocalMartingale_sub (hM j) (hM i)) ((ha j).sub (ha i)) ((hi j).sub (hi i))
        fun _ ↦ ⟨0, integrable_zero _ _ _, hD.mono fun _ hω t _ ↦ hω t⟩
      refine (measure_supUpTo_le_initial hS
        (fun ω ↦ ((hc j ω).sub (hc i ω)).isRightContinuous) hD T hδ' hδε).trans ?_
      change ENNReal.ofReal ((∫ ω, (X j 0 ω - X i 0 ω) ∂P) / δ) ≤ ε
      rw [integral_sub (hi j) (hi i)]
      refine (ENNReal.ofReal_le_ofReal ((div_le_iff₀ hδ').2 ?_)).trans hδε.le
      change a j - a i ≤ δ * δ
      linarith [hN i hNi, le_ciSup hab j]
    refine ⟨N, fun i hiN j hjN ↦ ?_⟩
    rcases le_total j i with hji | hij
    · exact htail j i hji hjN
    · simpa only [supUpTo_sub_comm T (X j) (X i)] using htail i j hij hiN
  obtain ⟨φ, hφ, hsub⟩ := hY.exists_subseq_ae_tendsto
  have hlim : ∀ᵐ ω ∂P, ∀ t, Tendsto (fun n ↦ X n t ω) atTop (𝓝 (Y t ω)) := by
    filter_upwards [hsub, hm] with ω hω hωm t
    exact (tendsto_iff_tendsto_subseq_of_monotone (hωm t) hφ).2 (hω t)
  have hle : ∀ᵐ ω ∂P, ∀ t n, 0 ≤ X n t ω ∧ X n t ω ≤ Y t ω := by
    filter_upwards [hn, hm, hlim] with ω hωn hωm hω t n
    exact ⟨hωn t n, ge_of_tendsto (hω t) ((eventually_ge_atTop n).mono fun _ hk ↦ hωm t hk)⟩
  refine ⟨Y, hYa, hYc, ?_, hY, hlim⟩
  refine isLocalMartingale_of_tendstoUcp hM ha hc hYa hYc hY
    (isLocalizingSequence_supReachTime hYa hYc) fun n T ↦ ?_
  let τ := supReachTime Y n
  have hτ : IsStoppingTime 𝓕 τ :=
    isStoppingTime_supReachTime hYa (fun ω ↦ (hYc ω).isRightContinuous) _
  have hstart (k : ℕ) : stoppedProcess (X k) τ 0 = X k 0 :=
    funext fun _ ↦ stoppedProcess_eq_of_le (show (0 : WithTop ℝ≥0) ≤ τ _ from zero_le)
  have hstop (k : ℕ) : Supermartingale (stoppedProcess (X k) τ) 𝓕 P :=
    supermartingale_of_isLocalMartingale_of_integrable_le
      (isLocalMartingale_stoppedProcess (hM k) (ha k 0) hτ)
      (stronglyAdapted_stoppedProcess (ha k) (fun ω ↦ (hc k ω).isRightContinuous) hτ)
      ((hstart k).symm ▸ hi k)
      fun _ ↦ ⟨0, integrable_zero _ _ _, hn.mono fun _ hω _ _ ↦ hω _ k⟩
  have hiY : Integrable (stoppedProcess Y τ T) P := by
    refine (integrable_and_integral_le_of_tendsto (fun k ↦ (hstop k).integrable T)
      (integrable_zero _ _ _) (fun k ↦ hn.mono fun ω hω ↦ hω _ k)
      (.of_forall fun k ↦ ?_) (tendsto_const_nhds (x := C)) (hlim.mono fun ω hω ↦ hω _)).1
    have h := (hstop k).setIntegral_le (zero_le : 0 ≤ T) MeasurableSet.univ
    rw [setIntegral_univ, setIntegral_univ, hstart k] at h
    exact h.trans (hC k)
  refine ⟨fun ω ↦ 2 * (n + |stoppedProcess Y τ T ω|),
    ((integrable_const _).add hiY.abs).const_mul _, fun k ↦ ?_⟩
  filter_upwards [hle] with ω hω t ht htτ
  have hb (s : ℝ≥0) (hs : s ≤ t) : |X k s ω| ≤ n + |stoppedProcess Y τ T ω| := by
    rw [abs_of_nonneg (hω s k).1]
    refine (hω s k).2.trans ?_
    rcases ((WithTop.coe_le_coe.2 hs).trans htτ).lt_or_eq with h | h
    · exact (le_abs_self _).trans ((abs_le_of_lt_supReachTime (hYc ω).isRightContinuous h).trans
        (le_add_of_nonneg_right (abs_nonneg _)))
    · have e : stoppedProcess Y τ T ω = Y s ω := by
        rw [stoppedProcess_eq_of_ge (h.symm.trans_le (WithTop.coe_le_coe.2 (hs.trans ht))),
          ← h, coe_untopA]
      rw [← e]
      exact (le_abs_self _).trans (le_add_of_nonneg_left n.cast_nonneg)
  have hleft : |leftLim (X k · ω) t| ≤ n + |stoppedProcess Y τ T ω| := by
    rcases eq_zero_or_pos t with rfl | hp
    · rw [leftLim_eq_of_eq_bot _ (by simp)]
      exact hb 0 le_rfl
    · exact abs_leftLim_le_of_forall_lt (hc k ω) hp fun s hs ↦ hb s hs.le
  exact (abs_sub _ _).trans ((add_le_add (hb t le_rfl) hleft).trans_eq (two_mul _).symm)

private theorem exists_isLocalMartingale_hasSum_of_bounded_means [𝓕.IsComplete P]
    (hM : ∀ n, IsLocalMartingale (X n) 𝓕 P) (ha : ∀ n, StronglyAdapted 𝓕 (X n))
    (hc : ∀ n ω, IsCadlag (X n · ω)) (hn : ∀ᵐ ω ∂P, ∀ t n, 0 ≤ X n t ω)
    (hi : ∀ n, Integrable (fun ω ↦ ∑ k ∈ Finset.range n, X k 0 ω) P)
    {C : ℝ} (hC : ∀ n, ∫ ω, (∑ k ∈ Finset.range n, X k 0 ω) ∂P ≤ C) :
    ∃ Y : ℝ≥0 → Ω → ℝ, StronglyAdapted 𝓕 Y ∧ (∀ ω, IsCadlag (Y · ω)) ∧
      IsLocalMartingale Y 𝓕 P ∧
      TendstoUcp P (fun n t ω ↦ ∑ k ∈ Finset.range n, X k t ω) atTop Y ∧
      ∀ᵐ ω ∂P, ∀ t, HasSum (fun n ↦ X n t ω) (Y t ω) := by
  let S (n : ℕ) (t : ℝ≥0) (ω : Ω) := ∑ k ∈ Finset.range n, X k t ω
  have hSc (n : ℕ) (ω : Ω) : IsCadlag (S n · ω) := by
    rw [show (S n · ω) = ∑ k ∈ Finset.range n, (X k · ω) by
      ext t
      simp only [S, Finset.sum_apply]]
    exact Finset.sum_induction (fun k t ↦ X k t ω)
      IsCadlag (fun _ _ ↦ IsCadlag.add) IsCadlag.const (fun k _ ↦ hc k ω)
  obtain ⟨Y, hYa, hYc, hYM, hU, hY⟩ := exists_isLocalMartingale_of_monotone
    (X := S) (fun n ↦ isLocalMartingale_sum _ (fun k _ ↦ hM k))
    (fun n t ↦ by
      simpa only [S, ← Finset.sum_apply] using
        Finset.stronglyMeasurable_sum (Finset.range n) (fun k _ ↦ ha k t)) hSc hi
    (hn.mono fun ω hω t n ↦ Finset.sum_nonneg fun k _ ↦ hω t k)
    (hn.mono fun ω hω t i j hij ↦ Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono hij) fun k _ _ ↦ hω t k) hC
  exact ⟨Y, hYa, hYc, hYM, hU, (hY.and hn).mono fun ω ⟨hω, hωn⟩ t ↦
    (hasSum_iff_tendsto_nat_of_nonneg (hωn t) _).2 (hω t)⟩

/-- The countable sum of nonnegative càdlàg local martingales is a local martingale if the initial
partial sums have one integrable upper bound. The version agrees with the sum at all times almost
surely, and the partial sums converge to it uniformly on bounded intervals in probability. -/
theorem exists_isLocalMartingale_hasSum [𝓕.IsComplete P]
    (hM : ∀ n, IsLocalMartingale (X n) 𝓕 P) (ha : ∀ n, StronglyAdapted 𝓕 (X n))
    (hc : ∀ n ω, IsCadlag (X n · ω)) (hn : ∀ᵐ ω ∂P, ∀ t n, 0 ≤ X n t ω)
    {B : Ω → ℝ} (hB : Integrable B P)
    (hb : ∀ n, ∀ᵐ ω ∂P, ∑ k ∈ Finset.range n, X k 0 ω ≤ B ω) :
    ∃ Y : ℝ≥0 → Ω → ℝ, StronglyAdapted 𝓕 Y ∧ (∀ ω, IsCadlag (Y · ω)) ∧
      IsLocalMartingale Y 𝓕 P ∧
      TendstoUcp P (fun n t ω ↦ ∑ k ∈ Finset.range n, X k t ω) atTop Y ∧
      ∀ᵐ ω ∂P, ∀ t, HasSum (fun n ↦ X n t ω) (Y t ω) := by
  have hi (n : ℕ) : Integrable (fun ω ↦ ∑ k ∈ Finset.range n, X k 0 ω) P := by
    have hm : StronglyMeasurable (fun ω ↦ ∑ k ∈ Finset.range n, X k 0 ω) := by
      simpa only [← Finset.sum_apply] using
        Finset.stronglyMeasurable_sum (Finset.range n) (fun k _ ↦ (ha k 0).mono (𝓕.le 0))
    refine hB.mono' hm.aestronglyMeasurable ?_
    filter_upwards [hn, hb n] with ω hω hωb
    rwa [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun k _ ↦ hω 0 k)]
  exact exists_isLocalMartingale_hasSum_of_bounded_means hM ha hc hn hi fun n ↦
    integral_mono_ae (hi n) hB (hb n)

/-- Integrable initial values with summable means also suffice for countable nonnegative sums.
The version agrees with the sum at all times almost surely, and the partial sums converge to it
uniformly on bounded intervals in probability. -/
theorem exists_isLocalMartingale_hasSum_of_summable_means [𝓕.IsComplete P]
    (hM : ∀ n, IsLocalMartingale (X n) 𝓕 P) (ha : ∀ n, StronglyAdapted 𝓕 (X n))
    (hc : ∀ n ω, IsCadlag (X n · ω)) (hn : ∀ᵐ ω ∂P, ∀ t n, 0 ≤ X n t ω)
    (hi : ∀ n, Integrable (X n 0) P) (hs : Summable (fun n ↦ ∫ ω, X n 0 ω ∂P)) :
    ∃ Y : ℝ≥0 → Ω → ℝ, StronglyAdapted 𝓕 Y ∧ (∀ ω, IsCadlag (Y · ω)) ∧
      IsLocalMartingale Y 𝓕 P ∧
      TendstoUcp P (fun n t ω ↦ ∑ k ∈ Finset.range n, X k t ω) atTop Y ∧
      ∀ᵐ ω ∂P, ∀ t, HasSum (fun n ↦ X n t ω) (Y t ω) := by
  refine exists_isLocalMartingale_hasSum_of_bounded_means hM ha hc hn
    (fun n ↦ integrable_finsetSum (Finset.range n) fun k _ ↦ hi k)
    (C := ∑' n, ∫ ω, X n 0 ω ∂P) fun n ↦ ?_
  rw [integral_finsetSum _ fun k _ ↦ hi k]
  exact hs.sum_le_tsum _ fun k _ ↦ integral_nonneg_of_ae (hn.mono fun ω hω ↦ hω 0 k)

end MathFinLib
