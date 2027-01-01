/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Init
public import BrownianMotion.Continuity.KolmogorovChentsovInequality
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Topology.MetricSpace.Equicontinuity
public import Mathlib.Topology.UniformSpace.Ascoli

/-!
# Tightness of continuous path laws from increment moments

The quantitative Kolmogorov–Chentsov inequality controls a common Hölder bound on a
countable dense set. Continuity extends the inequalities to all pairs of times. A bound
at one time then yields compact containment by Arzelà–Ascoli.

## Main results

* `isCompact_continuousMap_dist_le_rpow`: a common Hölder radius and a bound at an anchor
  define a compact set.
* `exists_isCompact_path_compl_le_of_kolmogorov`: a quantitative common compact set for
  a family of real-valued paths on a compact metric space with bounded covering exponent.
* `exists_coveringExponent_Icc_nnreal`: the closed time interval has covering exponent one.
* `isTightMeasureSet_map_continuousPath_of_increment_moment`: on `[0, T]`, a common
  `p`-th moment at zero and a common increment moment estimate of order `q > 1` give
  tightness in continuous path space. This includes the one-point interval `T = 0`.

## References

* [P. Billingsley, *Convergence of Probability Measures*][Billingsley1999], §7.

## Tags

continuous paths, tightness, Kolmogorov–Chentsov, Arzelà–Ascoli, MSC 60B10, MSC 60G17
-/

@[expose] public section

namespace MathFinLib

open Filter MeasureTheory Metric ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-- The continuous scalar functions with a common Hölder radius and a bound at the anchor form
a compact set for the compact-open topology. -/
theorem isCompact_continuousMap_dist_le_rpow {S : Type*} [MetricSpace S] (t₀ : S)
    {β : ℝ} (hβ : 0 < β) (R : ℝ) :
    IsCompact {f : C(S, ℝ) | dist (f t₀) 0 ≤ R ∧
      ∀ s t, dist (f s) (f t) ≤ R * dist s t ^ β} := by
  let G : Set (S → ℝ) := {f | dist (f t₀) 0 ≤ R ∧
    ∀ s t, dist (f s) (f t) ≤ R * dist s t ^ β}
  have hG_closed : IsClosed G := by
    have hG_eq : G = {f | dist (f t₀) 0 ≤ R} ∩
        ⋂ s, ⋂ t, {f | dist (f s) (f t) ≤ R * dist s t ^ β} := by
      ext f
      simp [G]
    rw [hG_eq]
    exact (isClosed_le ((continuous_apply t₀).dist continuous_const) continuous_const).inter
      (isClosed_iInter fun s ↦ isClosed_iInter fun t ↦
        isClosed_le ((continuous_apply s).dist (continuous_apply t)) continuous_const)
  have hG_compact : IsCompact G := by
    refine (isCompact_pi_infinite (fun t : S ↦
      isCompact_closedBall (0 : ℝ) (R * dist t t₀ ^ β + R))).of_isClosed_subset hG_closed ?_
    intro f hf
    exact fun t ↦ Metric.mem_closedBall.2 <|
      (dist_triangle (f t) (f t₀) 0).trans (add_le_add (hf.2 t t₀) hf.1)
  have hmod : Tendsto (fun r : ℝ ↦ R * r ^ β) (𝓝 0) (𝓝 0) := by
    have hcont := (Real.continuous_rpow_const (q := β) hβ.le).const_mul R
    simpa only [Real.zero_rpow hβ.ne', mul_zero] using (hcont.continuousAt (x := (0 : ℝ))).tendsto
  have hG_eqcont : Equicontinuous (fun f : G ↦ (f : S → ℝ)) :=
    Metric.equicontinuous_of_continuity_modulus _ hmod _ (fun s t f ↦ f.2.2 s t)
  let K : Set C(S, ℝ) := {f | (f : S → ℝ) ∈ G}
  change IsCompact K
  refine ArzelaAscoli.isCompact_of_equicontinuous K ?_ ?_
  · have h_image : ContinuousMap.toFun '' K = G := by
      ext f
      constructor
      · rintro ⟨g, hg, rfl⟩
        exact hg
      · intro hf
        exact ⟨⟨f, hG_eqcont.continuous (⟨f, hf⟩ : G)⟩, hf, rfl⟩
    exact h_image.symm ▸ hG_compact
  · exact hG_eqcont.comp fun f : K ↦ (⟨(f.1 : S → ℝ), f.2⟩ : G)

/-- A bound on the powered increment quotients of a continuous path on a dense set gives
the corresponding Hölder estimate at all pairs of points. -/
theorem _root_.ContinuousMap.dist_le_rpow_of_dense_increment_bound {S : Type*} [MetricSpace S]
    {D : Set S} (hD : Dense D) (f : C(S, ℝ)) {p β : ℝ} (hp : 0 < p) (hβ : 0 < β)
    {R : ℝ≥0∞} (hR : R ≠ ∞)
    (h : ∀ u v : D, edist (f u) (f v) ^ p / edist (u : S) (v : S) ^ (β * p) ≤ R)
    (s t : S) : dist (f s) (f t) ≤ (R ^ p⁻¹).toReal * dist s t ^ β := by
  have hc (s t : S) : edist (f s) (f t) ^ p ≤ R * edist s t ^ (β * p) := by
    refine isClosed_property2
      (p := fun a b ↦ edist (f a) (f b) ^ p ≤ R * edist a b ^ (β * p))
      hD.denseRange_val ?_ (fun u v ↦ ?_) s t
    · exact isClosed_le (ENNReal.continuous_rpow_const.comp
        ((f.continuous.comp continuous_fst).edist (f.continuous.comp continuous_snd)))
        ((ENNReal.continuous_const_mul hR).comp
          (ENNReal.continuous_rpow_const.comp continuous_edist))
    · by_cases huv : (u : S) = (v : S)
      · simp [huv, ENNReal.zero_rpow_of_pos hp]
      · have hd₀ : edist (u : S) (v : S) ^ (β * p) ≠ 0 :=
          (ENNReal.rpow_pos_of_nonneg (edist_pos.2 huv) (mul_nonneg hβ.le hp.le)).ne'
        have hd := ENNReal.rpow_ne_top_of_nonneg (mul_nonneg hβ.le hp.le)
          (edist_ne_top (u : S) (v : S))
        exact (ENNReal.div_le_iff hd₀ hd).1 (h u v)
  have hr : edist (f s) (f t) ≤ R ^ p⁻¹ * edist s t ^ β := by
    apply (ENNReal.rpow_le_rpow_iff hp).1
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ENNReal.rpow_inv_rpow hp.ne', ← ENNReal.rpow_mul]
    exact hc s t
  have hfin := ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.mpr hp.le) hR)
    (ENNReal.rpow_ne_top_of_nonneg hβ.le (edist_ne_top s t))
  simpa only [dist_edist, ENNReal.toReal_mul, ← ENNReal.toReal_rpow] using
    (ENNReal.toReal_mono hfin hr)

/-- A common bound `A` at the anchor and common Kolmogorov data imply a quantitative
compact-containment bound. The compact set uses the Hölder radius `R^(1/p)` and is the same
for every index. For `d < q` and `0 < β < (q - d) / p`, the Chentsov constant is finite
when the covering constant is finite. No modification of the paths is made. -/
theorem exists_isCompact_path_compl_le_of_kolmogorov {S Ω ι : Type*}
    [MetricSpace S] [CompactSpace S] [SecondCountableTopology S] [MeasurableSpace Ω]
    {μ : Measure Ω} {X : ι → Ω → C(S, ℝ)} {c A R : ℝ≥0∞} {M β : ℝ≥0} {p q d : ℝ}
    (hCover : HasCoveringExponent (Set.univ : Set S) c d) (t₀ : S)
    (hd : 0 < d) (hdq : d < q) (hβ : 0 < β) (hp : 0 < p)
    (hR₀ : R ≠ 0) (hR : R ≠ ∞)
    (hX : ∀ i, IsKolmogorovProcess (fun t ω ↦ X i ω t) μ p q M)
    (hAnchor : ∀ i, ∫⁻ ω, edist (X i ω t₀) 0 ^ p ∂μ ≤ A) :
    ∃ K : Set C(S, ℝ), IsCompact K ∧
      ∀ i, (μ.map (X i)) Kᶜ ≤ (A + M * constL c d p q β) / R := by
  obtain ⟨D, hD_count, hD⟩ := TopologicalSpace.exists_countable_dense S
  letI : Countable D := hD_count
  let H (i : ι) (ω : Ω) : ℝ≥0∞ := ⨆ (s : D) (t : D),
    edist (X i ω s) (X i ω t) ^ p / edist (s : S) (t : S) ^ (β * p)
  have hH (i : ι) : Measurable (H i) := by
    exact Measurable.iSup fun s ↦ Measurable.iSup fun t ↦
      (((hX i).measurable_edist (s := (s : S)) (t := (t : S))).pow_const p).div_const _
  have hH_moment (i : ι) : (∫⁻ ω, H i ω ∂μ) ≤ M * constL c d p q β :=
    countable_kolmogorov_chentsov hCover (hX i).IsAEKolmogorovProcess hd hdq hβ D
      (subset_univ D)
  let r := (R ^ p⁻¹).toReal
  have hr : R ^ p⁻¹ ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.mpr hp.le) hR
  let K : Set C(S, ℝ) := {f | dist (f t₀) 0 ≤ r ∧
    ∀ s t, dist (f s) (f t) ≤ r * dist s t ^ (β : ℝ)}
  have hK : IsCompact K := isCompact_continuousMap_dist_le_rpow t₀ (NNReal.coe_pos.2 hβ) r
  refine ⟨K, hK, fun i ↦ ?_⟩
  let V (ω : Ω) := edist (X i ω t₀) 0 ^ p + H i ω
  have hAnchor_meas : Measurable (fun ω ↦ edist (X i ω t₀) 0 ^ p) :=
    (((hX i).measurable t₀).edist measurable_const).pow_const p
  have hMap : Measurable (X i) := ContinuousMap.measurable_iff_eval.2 (hX i).measurable
  rw [Measure.map_apply hMap hK.isClosed.measurableSet.compl]
  calc
    μ (X i ⁻¹' Kᶜ) ≤ μ {ω | R ≤ V ω} := by
      apply measure_mono
      intro ω hω
      change R ≤ V ω
      by_contra! hV
      change X i ω ∉ K at hω
      apply hω
      have hAnchor_le : edist (X i ω t₀) 0 ^ p ≤ R := le_self_add.trans hV.le
      have hH_le : H i ω ≤ R := le_add_self.trans hV.le
      refine ⟨?_, fun s t ↦ ?_⟩
      · rw [dist_edist]
        apply ENNReal.toReal_mono hr
        apply (ENNReal.rpow_le_rpow_iff hp).1
        rwa [ENNReal.rpow_inv_rpow hp.ne']
      · apply (X i ω).dist_le_rpow_of_dense_increment_bound hD hp (NNReal.coe_pos.2 hβ) hR _ s t
        intro u v
        exact (le_iSup₂ (f := fun s t : D ↦ edist (X i ω s) (X i ω t) ^ p /
          edist (s : S) (t : S) ^ (β * p)) u v).trans hH_le
    _ ≤ (∫⁻ ω, V ω ∂μ) / R :=
      meas_ge_le_lintegral_div (hAnchor_meas.add (hH i)).aemeasurable hR₀ hR
    _ ≤ (A + M * constL c d p q β) / R := by
      change (∫⁻ ω, edist (X i ω t₀) 0 ^ p + H i ω ∂μ) / R ≤ _
      rw [lintegral_add_left hAnchor_meas]
      exact ENNReal.div_le_div_right (add_le_add (hAnchor i) (hH_moment i)) R

/-- Every closed nonnegative time interval, as a metric subtype, has covering exponent one
with a finite constant. The degenerate interval at time zero is included. -/
theorem exists_coveringExponent_Icc_nnreal (T : ℝ≥0) :
    ∃ c : ℝ≥0∞, c ≠ ∞ ∧ HasCoveringExponent (univ : Set (Icc (0 : ℝ≥0) T)) c 1 := by
  obtain ⟨n, hn⟩ := exists_nat_gt T
  -- The same inclusion holds for the singleton interval when `T = 0`.
  have hsub : Icc (0 : ℝ≥0) T ⊆ Ico 0 ((n : ℝ≥0) + 1) := fun _ ht ↦
    ⟨ht.1, ht.2.trans_lt (hn.trans_le le_self_add)⟩
  have hcov := (isCoverWithBoundedCoveringNumber_Ico_nnreal.hasBoundedCoveringNumber n).subset
    hsub zero_le_one
  let f : Icc (0 : ℝ≥0) T → ℝ≥0 := Subtype.val
  have hf : Isometry f := isometry_subtype_coe
  have hImage : f '' univ = Icc (0 : ℝ≥0) T := by
    rw [image_univ]
    exact Subtype.range_coe
  have hdiam : Metric.ediam (Icc (0 : ℝ≥0) T) = Metric.ediam (univ : Set (Icc 0 T)) :=
    (congrArg Metric.ediam hImage.symm).trans (hf.ediam_image univ)
  refine ⟨2 ^ (1 : ℝ) * (3 * ((n : ℝ≥0∞) + 1)), by finiteness,
    ⟨hdiam ▸ hcov.ediam_lt_top, fun ε hε ↦ ?_⟩⟩
  calc
    (coveringNumber ε (univ : Set (Icc 0 T)) : ℝ≥0∞) = coveringNumber ε (f '' univ) := by
      rw [hf.coveringNumber_image]
    _ = coveringNumber ε (Icc 0 T) := by rw [hImage]
    _ ≤ _ := hcov.coveringNumber_le ε (hdiam.symm ▸ hε)

/-- **Uniform tightness of real continuous path laws on a compact time interval.**
The set of pushforwards of `μ` by `X i` is tight if the initial moments and the increment
moment constants are bounded independently of `i`. The time exponent must exceed one.
The interval need not have positive length: for `T = 0`, all pairs are diagonal and the
increment constraint is automatic, leaving only the initial moment bound. -/
theorem isTightMeasureSet_map_continuousPath_of_increment_moment {Ω ι : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {T : ℝ≥0} {X : ι → Ω → C(Icc (0 : ℝ≥0) T, ℝ)}
    {A : ℝ≥0∞} {M : ℝ≥0} {p q : ℝ} (hp : 0 < p) (hq : 1 < q)
    (hMeas : ∀ i t, Measurable (fun ω ↦ X i ω t)) (hA : A ≠ ∞)
    (hInitial : ∀ i, ∫⁻ ω, ‖X i ω ⟨0, le_rfl, zero_le⟩‖ₑ ^ p ∂μ ≤ A)
    (hIncr : ∀ i s t, ∫⁻ ω, ‖X i ω s - X i ω t‖ₑ ^ p ∂μ ≤ M * edist s t ^ q) :
    IsTightMeasureSet (Set.range fun i ↦ μ.map (X i)) := by
  obtain ⟨c, hc, hCover⟩ := exists_coveringExponent_Icc_nnreal T
  have hβ₀ : 0 < (q - 1) / (2 * p) := div_pos (sub_pos.2 hq) (mul_pos two_pos hp)
  let β := ((q - 1) / (2 * p)).toNNReal
  have hβeq : (β : ℝ) = (q - 1) / (2 * p) := Real.coe_toNNReal _ hβ₀.le
  have hβ : 0 < β := NNReal.coe_pos.1 (by rw [hβeq]; exact hβ₀)
  have hβ_lt : (β : ℝ) < (q - 1) / p := by
    rw [hβeq]
    exact div_lt_div_of_pos_left (sub_pos.2 hq) hp (by
      simpa only [two_mul] using lt_add_of_pos_left p hp)
  have hKol (i : ι) : IsKolmogorovProcess (fun t ω ↦ X i ω t) μ p q M :=
    IsKolmogorovProcess.mk_of_secondCountableTopology (hMeas i)
      (by simpa only [eDist_eq_eNorm_sub] using hIncr i) hp (zero_lt_one.trans hq)
  let D := A + M * constL c 1 p q β
  have hD : D ≠ ∞ := ENNReal.add_ne_top.2 ⟨hA, ENNReal.mul_ne_top ENNReal.coe_ne_top
    (constL_lt_top hc zero_lt_one hp hq hβ_lt).ne⟩
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  by_cases hε_top : ε = ∞
  · exact ⟨∅, isCompact_empty, fun _ _ ↦ by simp [hε_top]⟩
  let R := D / ε + 1
  have hR₀ : R ≠ 0 := (zero_lt_one.trans_le (show (1 : ℝ≥0∞) ≤ R from le_add_self)).ne'
  have hR : R ≠ ∞ := ENNReal.add_ne_top.2 ⟨ENNReal.div_ne_top hD hε.ne', ENNReal.one_ne_top⟩
  obtain ⟨K, hK, hK_compl⟩ := exists_isCompact_path_compl_le_of_kolmogorov hCover
    ⟨0, le_rfl, zero_le⟩ zero_lt_one hq hβ hp hR₀ hR hKol
    (by simpa only [edist_zero_right] using hInitial)
  refine ⟨K, hK, ?_⟩
  rintro _ ⟨i, rfl⟩
  refine (hK_compl i).trans (ENNReal.div_le_of_le_mul ?_)
  calc
    D = D / ε * ε := (ENNReal.div_mul_cancel hε.ne' hε_top).symm
    _ ≤ ε * R := by rw [mul_comm ε]; exact mul_le_mul_left le_self_add ε

end MathFinLib
