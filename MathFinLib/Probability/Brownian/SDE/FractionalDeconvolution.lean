/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Brownian.SDE.FractionalDriftResolvent
public import MathFinLib.Probability.Brownian.SDE.FractionalResolventMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Sign of a path from its fractional deconvolution

Let `L` be the first-kind resolvent measure of the fractional kernel `K`. A continuous path `x`
is determined by the deconvolved path `z t = ∫_(0,t] (x (t - u) - x 0) L(du)`. The path stays
nonnegative if it starts nonnegative and `z` increases whenever `x` is below a positive level.
The argument is pathwise and needs no stochastic integral: at the start of a negative excursion,
`g = L * x` restarted there is nondecreasing from zero, and `K * g` is the time integral of the
restarted path.

## Main results

* `integral_fractionalKernel_mul_resolvent_convolution`: `K * (L * f) = 1 * f`.
* `eq_zero_of_integral_fractionalResolvent_eq_zero`: the resolvent convolution determines a
  continuous path that starts at zero.
* `nonneg_of_monotone_fractionalDeconvolution`: the sign criterion.

## References

* [E. Abi Jaber, M. Larsson and S. Pulido, *Affine Volterra processes*][AbiJaberLarssonPulido2019],
  the boundary argument of Theorem 3.6.

## Tags

fractional kernel, resolvent of the first kind, invariance, Volterra equation, MSC 45D05,
MSC 60H10
-/

@[expose] public section

noncomputable section

namespace MathFinLib.FilteredIto

open MeasureTheory Set Filter
open MathFinLib.ItoIntegralL2 (timeMeasure timeMeasure_Ioc measurePreserving_add_left_timeMeasure
  measurePreserving_sub_left_timeMeasure)
open scoped ENNReal NNReal Topology

/-- Convolving first with the resolvent measure and then with the fractional kernel gives the
time integral: `K * (L * f) = 1 * f`. -/
theorem integral_fractionalKernel_mul_resolvent_convolution {α : ℝ} (hα : 0 < α) (hα₁ : α < 1)
    {f : ℝ≥0 → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ v, |f v| ≤ C) (h : ℝ≥0) :
    (∫ s in Ioc 0 h, fractionalKernel α (h - s) *
      (∫ u in Ioc 0 s, f (s - u) ∂fractionalResolventMeasure α) ∂timeMeasure) =
      ∫ s in Ioc 0 h, f s ∂timeMeasure := by
  have hfi : IntegrableOn f (Ioc 0 h) timeMeasure := by
    refine IntegrableOn.of_bound ?_ hf.aestronglyMeasurable C (ae_of_all _ fun v ↦ hC v)
    rw [timeMeasure_Ioc]
    exact ENNReal.ofReal_lt_top
  rw [← integral_fractionalResolvent_drift_convolution hα hα₁ hf hfi]
  let μ := timeMeasure.restrict (Ioc 0 h)
  let ν := (fractionalResolventMeasure α).restrict (Ioc 0 h)
  have : IsFiniteMeasure ν := isFiniteMeasure_fractionalResolventMeasure_Ioc hα₁ h
  let F (s u : ℝ≥0) := if u ≤ s then fractionalKernel α (h - s) * f (s - u) else 0
  have hK : Integrable (fun s ↦ fractionalKernel α (h - s)) μ :=
    (measurePreserving_sub_left_timeMeasure h).integrable_comp_of_integrable
      (integrableOn_fractionalKernel hα h)
  have hF : Measurable (Function.uncurry F) :=
    Measurable.ite (measurableSet_le measurable_snd measurable_fst)
      (((measurable_fractionalKernel _).comp (measurable_const.sub measurable_fst)).mul
        (hf.comp (measurable_fst.sub measurable_snd))) measurable_const
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hFi : Integrable (Function.uncurry F) (μ.prod ν) := by
    refine ((hK.mul_const C).comp_fst ν).mono' hF.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    change ‖F p.1 p.2‖ ≤ fractionalKernel α (h - p.1) * C
    have hk := fractionalKernel_nonneg hα (h - p.1)
    by_cases hp : p.2 ≤ p.1
    · simp only [F, ite_eq_left hp, norm_mul, Real.norm_eq_abs, abs_of_nonneg hk]
      exact mul_le_mul_of_nonneg_left (hC _) hk
    · simp only [F, ite_eq_right hp, norm_zero]
      exact mul_nonneg hk hC0
  have hsw := integral_integral_swap hFi
  have hleft : (∫ s, ∫ u, F s u ∂ν ∂μ) =
      ∫ s in Ioc 0 h, fractionalKernel α (h - s) *
        (∫ u in Ioc 0 s, f (s - u) ∂fractionalResolventMeasure α) ∂timeMeasure := by
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have he : (fun u ↦ F s u) =
        (Iic s).indicator (fun u ↦ fractionalKernel α (h - s) * f (s - u)) := by
      funext u
      simp only [F, indicator_apply, mem_Iic]
    have hset : Iic s ∩ Ioc 0 h = Ioc 0 s := by
      ext u
      exact ⟨fun hu ↦ ⟨hu.2.1, hu.1⟩, fun hu ↦ ⟨hu.2, hu.1, hu.2.trans hs.2⟩⟩
    change (∫ u, F s u ∂ν) = _
    rw [he, integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      hset, integral_const_mul]
  have hright : (∫ u, ∫ s, F s u ∂μ ∂ν) =
      ∫ u in Ioc 0 h, (∫ v in Ioc 0 (h - u), fractionalKernel α (h - u - v) * f v ∂timeMeasure)
        ∂fractionalResolventMeasure α := by
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    have he : (fun s ↦ F s u) =
        (Ici u).indicator (fun s ↦ fractionalKernel α (h - s) * f (s - u)) := by
      funext s
      simp only [F, indicator_apply, mem_Ici]
    have hset : Ici u ∩ Ioc 0 h = Icc u h := by
      ext s
      exact ⟨fun hs ↦ ⟨hs.1, hs.2.2⟩, fun hs ↦ ⟨hs.1, hu.1.trans_le hs.1, hs.2⟩⟩
    have hmove := measurePreserving_add_left_timeMeasure u (h - u)
    rw [add_tsub_cancel_of_le hu.2] at hmove
    have hemb : MeasurableEmbedding (u + · : ℝ≥0 → ℝ≥0) :=
      (measurable_const_add u).measurableEmbedding (add_right_injective u)
    change (∫ s, F s u ∂μ) = _
    rw [he, integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
      hset, Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := timeMeasure)).symm,
      ← hmove.integral_comp hemb]
    simp only [add_tsub_cancel_left, tsub_add_eq_tsub_tsub]
  exact hleft.symm.trans (hsw.trans hright)

/-- A continuous path in a Banach space which starts at zero and whose integrals against the
resolvent vanish up to every time `r ≤ t₀` is zero at `t₀`. -/
theorem eq_zero_of_integral_fractionalResolvent_eq_zero {α : ℝ} (hα : 0 < α) (hα₁ : α < 1)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {R : ℝ≥0 → E}
    (hR : Continuous R) (h0 : R 0 = 0) {t₀ : ℝ≥0}
    (hzero : ∀ r ≤ t₀, (∫ u in Ioc 0 r, R (r - u) ∂fractionalResolventMeasure α) = 0) :
    R t₀ = 0 := by
  rcases eq_zero_or_pos t₀ with rfl | ht₀
  · exact h0
  refine SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun φ ↦ ?_
  let f (u : ℝ≥0) : ℝ := φ (R (min u t₀))
  have hfc : Continuous f := φ.continuous.comp (hR.comp (continuous_id.min continuous_const))
  obtain ⟨N, hN⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t₀)).exists_bound_of_continuousOn
    hfc.continuousOn
  have hfN (u : ℝ≥0) : |f u| ≤ N := by
    have h := hN (min u t₀) ⟨zero_le, min_le_right _ _⟩
    simpa only [f, Real.norm_eq_abs, min_eq_left (min_le_right u t₀)] using h
  have hF (h : ℝ≥0) (hh : h ≤ t₀) : (∫ s in Ioc 0 h, f s ∂timeMeasure) = 0 := by
    rw [← integral_fractionalKernel_mul_resolvent_convolution hα hα₁ hfc.measurable hfN h]
    refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
    have hs' : s ≤ t₀ := hs.2.trans hh
    have := isFiniteMeasure_fractionalResolventMeasure_Ioc hα₁ s
    have hint : Integrable (fun u ↦ R (s - u))
        ((fractionalResolventMeasure α).restrict (Ioc 0 s)) := by
      obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := s)).exists_bound_of_continuousOn
        hR.continuousOn
      exact .of_bound (hR.comp (continuous_const.sub continuous_id)).aestronglyMeasurable M
        (ae_of_all _ fun u ↦ hM _ ⟨zero_le, tsub_le_self⟩)
    have h₁ : (fun u ↦ f (s - u)) = fun u ↦ φ (R (s - u)) := by
      funext u
      simp only [f, min_eq_left (tsub_le_self.trans hs' : s - u ≤ t₀)]
    rw [h₁, φ.integral_comp_comm hint, hzero s hs', map_zero, mul_zero]
  have hfi (r : ℝ≥0) : IntegrableOn f (Ioc 0 r) timeMeasure :=
    (hfc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  by_contra hne
  have hf : f t₀ = φ (R t₀) := by simp only [f, min_self]
  have hc : Continuous fun u ↦ f t₀ * f u := continuous_const.mul hfc
  obtain ⟨a, hat, hsub⟩ := exists_Ioc_subset_of_mem_nhds
    ((isOpen_lt continuous_const hc).mem_nhds (mul_self_pos.2 (hf ▸ hne))) ⟨0, ht₀⟩
  have hp : 0 < ∫ s in Ioc a t₀, f t₀ * f s ∂timeMeasure := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_mem measurableSet_Ioc).mono fun w hw ↦ (hsub hw).le)
      (((hfi t₀).mono_set (Ioc_subset_Ioc_left zero_le)).const_mul _)]
    refine lt_of_lt_of_le ?_ (measure_mono fun w (hw : w ∈ Ioc a t₀) ↦ ⟨(hsub hw).ne', hw⟩)
    rw [timeMeasure_Ioc]
    exact ENNReal.ofReal_pos.2 (sub_pos.2 (NNReal.coe_lt_coe.2 hat))
  have hsplit : (∫ s in Ioc 0 t₀, f s ∂timeMeasure) =
      (∫ s in Ioc 0 a, f s ∂timeMeasure) + ∫ s in Ioc a t₀, f s ∂timeMeasure := by
    rw [← Ioc_union_Ioc_eq_Ioc zero_le hat.le,
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc (hfi a)
        ((hfi t₀).mono_set (Ioc_subset_Ioc_left zero_le))]
  rw [hF t₀ le_rfl, hF a hat.le, zero_add] at hsplit
  rw [integral_const_mul, ← hsplit, mul_zero] at hp
  exact lt_irrefl _ hp

/-- **A path stays nonnegative if its deconvolution increases near the boundary.** Let `x` be
continuous with `0 ≤ x 0`, let `δ > 0`, and let
`z t = ∫_(0,t] (x (t - u) - x 0) L(du)`. If `z a ≤ z b` whenever `x ≤ δ` on `[a, b] ⊆ [0, T]`,
then `x` is nonnegative on `[0, T]`. -/
theorem nonneg_of_monotone_fractionalDeconvolution {α : ℝ} (hα : 0 < α) (hα₁ : α < 1)
    {x : ℝ≥0 → ℝ} (hx : Continuous x) (h0 : 0 ≤ x 0) {T : ℝ≥0} {δ : ℝ} (hδ : 0 < δ)
    (hz : ∀ a b : ℝ≥0, a ≤ b → b ≤ T → (∀ s ∈ Icc a b, x s ≤ δ) →
      (∫ u in Ioc 0 a, (x (a - u) - x 0) ∂fractionalResolventMeasure α) ≤
        ∫ u in Ioc 0 b, (x (b - u) - x 0) ∂fractionalResolventMeasure α) :
    ∀ t ≤ T, 0 ≤ x t := by
  intro t ht
  by_contra hneg
  rw [not_le] at hneg
  have hβ : 0 < 1 - α := sub_pos.mpr hα₁
  -- the start of the first negative excursion
  let S : Set ℝ≥0 := {s | s ≤ T ∧ x s < 0}
  have hSne : S.Nonempty := ⟨t, ht, hneg⟩
  have hSb : BddBelow S := OrderBot.bddBelow S
  let τ := sInf S
  have hτt : τ ≤ t := csInf_le hSb ⟨ht, hneg⟩
  have hpast : ∀ s < τ, 0 ≤ x s := fun s hs ↦ le_of_not_gt fun h ↦
    notMem_of_lt_csInf hs hSb ⟨hs.le.trans (hτt.trans ht), h⟩
  have hτle : x τ ≤ 0 := by
    have hm : τ ∈ closure S := csInf_mem_closure hSne hSb
    exact closure_minimal (fun s (hs : s ∈ S) ↦ hs.2.le) (isClosed_le hx continuous_const) hm
  have hτge : 0 ≤ x τ := by
    rcases eq_or_ne τ 0 with h | h
    · rwa [h]
    · have hm : τ ∈ closure (Iio τ) := by
        rw [closure_Iio' ⟨0, pos_iff_ne_zero.2 h⟩]
        exact self_mem_Iic
      exact closure_minimal (show Iio τ ⊆ {s | 0 ≤ x s} from hpast)
        (isClosed_le continuous_const hx) hm
  have hxτ : x τ = 0 := le_antisymm hτle hτge
  have hnn : ∀ s ≤ τ, 0 ≤ x s := fun s hs ↦
    hs.lt_or_eq.elim (hpast s) fun h ↦ h ▸ hτge
  have hτt' : τ < t := hτt.lt_of_ne fun h ↦ by
    rw [← h, hxτ] at hneg
    exact lt_irrefl _ hneg
  -- a window after `τ` on which the path is below `δ`
  obtain ⟨ε, hε, hεt, hεδ⟩ : ∃ ε : ℝ≥0, 0 < ε ∧ τ + ε ≤ t ∧ ∀ s ∈ Icc τ (τ + ε), x s ≤ δ := by
    have hn : {s | x s < δ} ∈ 𝓝 τ :=
      (isOpen_lt hx continuous_const).mem_nhds (by simpa only [mem_ofPred_eq, hxτ] using hδ)
    obtain ⟨b, hb, hsub⟩ := exists_Ico_subset_of_mem_nhds hn ⟨t, hτt'⟩
    obtain ⟨c, hτc, hcb⟩ := exists_between (lt_min hb hτt')
    refine ⟨c - τ, tsub_pos_of_lt hτc, ?_, fun s hs ↦ ?_⟩
    · rw [add_tsub_cancel_of_le hτc.le]
      exact hcb.le.trans (min_le_right _ _)
    · rw [add_tsub_cancel_of_le hτc.le] at hs
      exact (hsub ⟨hs.1, hs.2.trans_lt (hcb.trans_le (min_le_left _ _))⟩).le
  -- the restarted path, frozen after the window
  let f (v : ℝ≥0) := x (τ + min v ε)
  have hfc : Continuous f := hx.comp (continuous_const.add (continuous_id.min continuous_const))
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ v, |f v| ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := τ) (b := τ + ε)).exists_bound_of_continuousOn
      hx.continuousOn
    exact ⟨C, fun v ↦ hC _ ⟨le_self_add, add_le_add le_rfl (min_le_right _ _)⟩⟩
  have hf0 : f 0 = 0 := by simp [f, hxτ]
  have hfe {v : ℝ≥0} (hv : v ≤ ε) : f v = x (τ + v) := by simp only [f, min_eq_left hv]
  -- its convolution with the resolvent
  let g (s : ℝ≥0) := ∫ u in Ioc 0 ε, f (s - u) ∂fractionalResolventMeasure α
  have : IsFiniteMeasure ((fractionalResolventMeasure α).restrict (Ioc 0 ε)) :=
    isFiniteMeasure_fractionalResolventMeasure_Ioc hα₁ ε
  have hgc : Continuous g :=
    continuous_of_dominated
      (fun s ↦ (hfc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (fun s ↦ ae_of_all _ fun u ↦ hC (s - u)) (integrable_const C)
      (ae_of_all _ fun u ↦ hfc.comp (continuous_id.sub continuous_const))
  have hg {s : ℝ≥0} (hs : s ≤ ε) :
      g s = ∫ u in Ioc 0 s, f (s - u) ∂fractionalResolventMeasure α := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
      (Ioc_subset_Ioc_right hs) fun u hu ↦ ?_
    have hsu : s ≤ u := le_of_not_ge fun h ↦ hu.2 ⟨hu.1.1, h⟩
    rw [tsub_eq_zero_of_le hsu, hf0]
  -- `g` is nondecreasing: the increment of `z`, plus two monotone terms from the past
  let l := fractionalKernel (1 - α)
  have hl0 (u : ℝ≥0) : 0 ≤ l u := fractionalKernel_nonneg hβ u
  have hli (r : ℝ≥0) : IntegrableOn l (Ioc 0 r) timeMeasure := integrableOn_fractionalKernel hβ r
  have hlx {y : ℝ≥0 → ℝ} (hy : Continuous y) {s : Set ℝ≥0} {r : ℝ≥0} (hs : s ⊆ Icc 0 r)
      (hsm : MeasurableSet s) {k : ℝ≥0 → ℝ} (hk : IntegrableOn k s timeMeasure) :
      IntegrableOn (fun u ↦ k u * y u) s timeMeasure := by
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := r)).exists_bound_of_continuousOn
      hy.continuousOn
    exact Integrable.mul_bdd hk hy.aestronglyMeasurable
      ((ae_restrict_mem hsm).mono fun u hu ↦ hM u (hs hu))
  have hyc (r : ℝ≥0) : Continuous fun u ↦ x (r - u) := hx.comp (continuous_const.sub continuous_id)
  have hlsh (s : ℝ≥0) : IntegrableOn (fun w ↦ l (s + w)) (Ioc 0 τ) timeMeasure :=
    (measurePreserving_add_left_timeMeasure s τ).integrable_comp_of_integrable
      ((hli (s + τ)).mono_set (Ioc_subset_Ioc_left zero_le))
  let P (s : ℝ≥0) := ∫ w in Ioc 0 τ, l (s + w) * x (τ - w) ∂timeMeasure
  let A (r : ℝ≥0) := ∫ u in Ioc 0 r, l u ∂timeMeasure
  let z (r : ℝ≥0) := ∫ u in Ioc 0 r, (x (r - u) - x 0) ∂fractionalResolventMeasure α
  have hz' (r : ℝ≥0) : z r = ∫ u in Ioc 0 r, l u * (x (r - u) - x 0) ∂timeMeasure :=
    setIntegral_fractionalResolventMeasure hα₁ _ measurableSet_Ioc
  have hdecomp {s : ℝ≥0} (hs : s ≤ ε) : g s = z (τ + s) + x 0 * A (τ + s) - P s := by
    have hi {a b : ℝ≥0} (hab : Ioc a b ⊆ Ioc 0 (τ + s)) :
        IntegrableOn (fun u ↦ l u * (x (τ + s - u) - x 0)) (Ioc a b) timeMeasure :=
      (hlx (y := fun u ↦ x (τ + s - u) - x 0) ((hyc _).sub continuous_const)
        (Ioc_subset_Icc_self (a := 0) (b := τ + s)) measurableSet_Ioc (hli _)).mono_set hab
    have hs' : s ≤ τ + s := le_add_self
    have hsplit : z (τ + s) =
        (∫ u in Ioc 0 s, l u * (x (τ + s - u) - x 0) ∂timeMeasure) +
          ∫ u in Ioc s (τ + s), l u * (x (τ + s - u) - x 0) ∂timeMeasure := by
      rw [hz', ← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hi (Ioc_subset_Ioc_right hs')) (hi (Ioc_subset_Ioc_left zero_le)),
        Ioc_union_Ioc_eq_Ioc zero_le hs']
    have hA : A (τ + s) = A s + ∫ u in Ioc s (τ + s), l u ∂timeMeasure := by
      rw [show A (τ + s) = ∫ u in Ioc 0 (τ + s), l u ∂timeMeasure from rfl,
        ← Ioc_union_Ioc_eq_Ioc zero_le hs',
        setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc (hli s)
          ((hli _).mono_set (Ioc_subset_Ioc_left zero_le))]
    have hnear : (∫ u in Ioc 0 s, l u * (x (τ + s - u) - x 0) ∂timeMeasure) =
        g s - x 0 * A s := by
      have he : (∫ u in Ioc 0 s, l u * (x (τ + s - u) - x 0) ∂timeMeasure) =
          ∫ u in Ioc 0 s, (l u * f (s - u) - x 0 * l u) ∂timeMeasure := by
        refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
        rw [hfe (tsub_le_self.trans hs), add_tsub_assoc_of_le hu.2]
        ring
      have hif : IntegrableOn (fun u ↦ l u * f (s - u)) (Ioc 0 s) timeMeasure :=
        hlx (hfc.comp (continuous_const.sub continuous_id)) Ioc_subset_Icc_self
          measurableSet_Ioc (hli s)
      rw [he, integral_sub hif ((hli s).const_mul _), integral_const_mul, hg hs,
        setIntegral_fractionalResolventMeasure hα₁ _ measurableSet_Ioc]
    have hfar : (∫ u in Ioc s (τ + s), l u * (x (τ + s - u) - x 0) ∂timeMeasure) =
        P s - x 0 * ∫ u in Ioc s (τ + s), l u ∂timeMeasure := by
      have hmove := measurePreserving_add_left_timeMeasure s τ
      have hemb : MeasurableEmbedding (s + · : ℝ≥0 → ℝ≥0) :=
        (measurable_const_add s).measurableEmbedding (add_right_injective s)
      rw [add_comm τ s, ← hmove.integral_comp hemb, ← hmove.integral_comp hemb]
      have he : (∫ w in Ioc 0 τ, l (s + w) * (x (s + τ - (s + w)) - x 0) ∂timeMeasure) =
          ∫ w in Ioc 0 τ, (l (s + w) * x (τ - w) - x 0 * l (s + w)) ∂timeMeasure := by
        refine setIntegral_congr_fun measurableSet_Ioc fun w _ ↦ ?_
        rw [add_tsub_add_eq_tsub_left]
        ring
      have hiP : IntegrableOn (fun w ↦ l (s + w) * x (τ - w)) (Ioc 0 τ) timeMeasure :=
        hlx (hyc τ) Ioc_subset_Icc_self measurableSet_Ioc (hlsh s)
      rw [he, integral_sub hiP ((hlsh s).const_mul _), integral_const_mul]
    rw [hsplit, hnear, hfar, hA]
    ring
  have hP : Antitone P := by
    intro a b hab
    refine setIntegral_mono_on (hlx (hyc τ) Ioc_subset_Icc_self measurableSet_Ioc (hlsh b))
      (hlx (hyc τ) Ioc_subset_Icc_self measurableSet_Ioc (hlsh a)) measurableSet_Ioc
      fun w hw ↦ ?_
    have ha : 0 < a + w := hw.1.trans_le le_add_self
    have hb : a + w ≤ b + w := add_le_add hab le_rfl
    exact mul_le_mul_of_nonneg_right
      (fractionalKernel_antitoneOn hβ (by linarith) ha (ha.trans_le hb) hb)
      (hnn _ tsub_le_self)
  have hA : Monotone A := fun a b hab ↦
    setIntegral_mono_set (hli b) (ae_of_all _ hl0)
      (ae_of_all _ fun _ h ↦ Ioc_subset_Ioc_right hab h)
  have hgm : ∀ a b : ℝ≥0, a ≤ b → b ≤ ε → g a ≤ g b := by
    intro a b hab hb
    rw [hdecomp (hab.trans hb), hdecomp hb]
    have hτab : τ + a ≤ τ + b := add_le_add le_rfl hab
    have hzm : z (τ + a) ≤ z (τ + b) :=
      hz _ _ hτab (((add_le_add le_rfl hb).trans hεt).trans ht)
        fun s hs ↦ hεδ s ⟨le_self_add.trans hs.1, hs.2.trans (add_le_add le_rfl hb)⟩
    exact sub_le_sub (add_le_add hzm (mul_le_mul_of_nonneg_left (hA hτab) h0)) (hP hab)
  have hg0 : g 0 = 0 := by
    rw [hg zero_le]
    simp
  have hgnn {s : ℝ≥0} (hs : s ≤ ε) : 0 ≤ g s := hg0 ▸ hgm 0 s zero_le hs
  -- `K * g` is the time integral of the restarted path, and it is nondecreasing
  let k := fractionalKernel α
  let F (s : ℝ≥0) := ∫ v in Ioc 0 s, f v ∂timeMeasure
  have hF {s : ℝ≥0} (hs : s ≤ ε) : F s = ∫ w in Ioc 0 s, k w * g (s - w) ∂timeMeasure := by
    have h1 := integral_fractionalKernel_mul_resolvent_convolution hα hα₁ hfc.measurable hC s
    have hemb := (measurePreserving_sub_left_timeMeasure s)
    have h2 : (∫ v in Ioc 0 s, k (s - v) *
          (∫ u in Ioc 0 v, f (v - u) ∂fractionalResolventMeasure α) ∂timeMeasure) =
        ∫ v in Ioc 0 s, k (s - v) * g v ∂timeMeasure :=
      setIntegral_congr_fun measurableSet_Ioc fun v hv ↦ by rw [hg (hv.2.trans hs)]
    have h3 : (∫ w in Ioc 0 s, k w * g (s - w) ∂timeMeasure) =
        ∫ v in Ioc 0 s, k (s - v) * g v ∂timeMeasure := by
      have hm : AEStronglyMeasurable (fun v ↦ k (s - v) * g v)
          (timeMeasure.restrict (Ioc 0 s)) :=
        (((measurable_fractionalKernel _).comp (measurable_const.sub measurable_id)).mul
          hgc.measurable).aestronglyMeasurable
      have h4 := integral_map (μ := timeMeasure.restrict (Ioc 0 s)) hemb.measurable.aemeasurable
        (f := fun v ↦ k (s - v) * g v) (by rwa [hemb.map_eq])
      rw [hemb.map_eq] at h4
      rw [h4]
      exact setIntegral_congr_fun measurableSet_Ioc fun w hw ↦ by rw [tsub_tsub_cancel_of_le hw.2]
    exact h1.symm.trans (h2.trans h3.symm)
  have hki (r : ℝ≥0) : IntegrableOn k (Ioc 0 r) timeMeasure := integrableOn_fractionalKernel hα r
  have hkg (s r : ℝ≥0) : IntegrableOn (fun w ↦ k w * g (s - w)) (Ioc 0 r) timeMeasure :=
    hlx (hgc.comp (continuous_const.sub continuous_id)) Ioc_subset_Icc_self measurableSet_Ioc
      (hki r)
  have hFm {a b : ℝ≥0} (hab : a ≤ b) (hb : b ≤ ε) : F a ≤ F b := by
    rw [hF (hab.trans hb), hF hb]
    calc (∫ w in Ioc 0 a, k w * g (a - w) ∂timeMeasure)
        ≤ ∫ w in Ioc 0 a, k w * g (b - w) ∂timeMeasure :=
          setIntegral_mono_on (hkg a a) (hkg b a) measurableSet_Ioc fun w _ ↦
            mul_le_mul_of_nonneg_left (hgm _ _ (tsub_le_tsub_right hab w) (tsub_le_self.trans hb))
              (fractionalKernel_nonneg hα _)
      _ ≤ ∫ w in Ioc 0 b, k w * g (b - w) ∂timeMeasure := by
          refine setIntegral_mono_set (hkg b b) ?_
            (ae_of_all _ fun _ h ↦ Ioc_subset_Ioc_right hab h)
          exact ae_of_all _ fun w ↦ mul_nonneg (fractionalKernel_nonneg hα _)
            (hgnn (tsub_le_self.trans hb))
  -- but the restarted path is negative somewhere in the window
  obtain ⟨s, hsS, hsτ⟩ := exists_lt_of_csInf_lt hSne (lt_add_of_pos_right τ hε)
  have hτs : τ ≤ s := csInf_le hSb hsS
  let v := s - τ
  have hvε : v ≤ ε := tsub_le_iff_left.2 hsτ.le
  have hfv : f v < 0 := by
    rw [hfe hvε, add_tsub_cancel_of_le hτs]
    exact hsS.2
  have hv0 : 0 < v := pos_iff_ne_zero.2 fun h ↦ by
    rw [h, hf0] at hfv
    exact lt_irrefl _ hfv
  obtain ⟨a, hav, hsub⟩ := exists_Ioc_subset_of_mem_nhds
    ((isOpen_lt hfc continuous_const).mem_nhds hfv) ⟨0, hv0⟩
  have hfi (r : ℝ≥0) : IntegrableOn f (Ioc 0 r) timeMeasure :=
    (hfc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hsplit : F v = F a + ∫ w in Ioc a v, f w ∂timeMeasure := by
    rw [show F v = ∫ w in Ioc 0 v, f w ∂timeMeasure from rfl,
      ← Ioc_union_Ioc_eq_Ioc zero_le hav.le,
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc (hfi a)
        ((hfi v).mono_set (Ioc_subset_Ioc_left zero_le))]
  have hpos : 0 < ∫ w in Ioc a v, -f w ∂timeMeasure := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_mem measurableSet_Ioc).mono fun w hw ↦ (neg_pos.2 (hsub hw)).le)
      ((hfi v).mono_set (Ioc_subset_Ioc_left zero_le)).neg]
    refine lt_of_lt_of_le ?_ (measure_mono fun w (hw : w ∈ Ioc a v) ↦
      ⟨(neg_pos.2 (hsub hw)).ne', hw⟩)
    rw [show timeMeasure (Ioc a v) = ENNReal.ofReal ((v : ℝ) - a) from
      ItoIntegralL2.timeMeasure_Ioc a v]
    exact ENNReal.ofReal_pos.2 (sub_pos.2 (NNReal.coe_lt_coe.2 hav))
  rw [integral_neg] at hpos
  linarith only [hFm hav.le hvε, hsplit, hpos]

end MathFinLib.FilteredIto
