/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Brownian.Ito.Filtered.PredictableItoFormula

/-!
# The local Itô integral on a window where the integrand vanishes

The window is random: it is a time interval on which an adapted continuous process `Y` stays
below a level `c`, and the integrand vanishes wherever `Y ≤ c`. The local integral is then
constant on every such interval, on one event of full measure.

## Main results

* `localItoMod_eq_of_zero_window`: constancy of the local Itô integral on the window.

## References

* [D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*][RevuzYor], Chapter IV.

## Tags

local Itô integral, stopping time, localization, MSC 60H05
-/

@[expose] public section

noncomputable section

namespace MathFinLib.FilteredIto.LocalIto

open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped NNReal Topology

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {σ Y : ℝ≥0 → Ω → ℝ}

/-- Almost surely, the local Itô integral is constant on every interval `[a, b] ⊆ [0, T]` on
which `Y < c`, provided the integrand vanishes wherever `Y ≤ c`. -/
theorem localItoMod_eq_of_zero_window (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hσ : PathwiseSquareIntegrable ℱ T σ)
    (hYa : StronglyAdapted ℱ Y) (hYc : ∀ ω, Continuous fun t ↦ Y t ω) {c : ℝ}
    (h0 : ∀ s ω, Y s ω ≤ c → σ s ω = 0) :
    ∀ᵐ ω ∂μ, ∀ a b : ℝ≥0, a ≤ b → b ≤ T → (∀ s ∈ Icc a b, Y s ω < c) →
      localItoMod hB hσ b ω = localItoMod hB hσ a ω := by
  have hstart (q : ℝ≥0) : ∀ᵐ ω ∂μ, ∀ t ≤ T, q ≤ t → (∀ s ∈ Icc q t, Y s ω < c) →
      localItoMod hB hσ t ω = localItoMod hB hσ q ω := by
    let Z (s : ℝ≥0) (ω : Ω) : ℝ≥0 × ℝ := (s, Y s ω)
    let V : Set (ℝ≥0 × ℝ) := {p | p.1 < q ∨ p.2 < c}
    let K : Set (ℝ≥0 × ℝ) := {p | p.1 ≤ q ∨ p.2 ≤ c}
    have hV : IsOpen V :=
      (isOpen_lt continuous_fst continuous_const).union (isOpen_lt continuous_snd continuous_const)
    have hK : IsClosed K :=
      (isClosed_le continuous_fst continuous_const).union
        (isClosed_le continuous_snd continuous_const)
    have hVK : V ⊆ K := fun p hp ↦ hp.imp le_of_lt le_of_lt
    have hZa : StronglyAdapted ℱ Z := fun s ↦ stronglyMeasurable_const.prodMk (hYa s)
    have hZc (ω : Ω) : Continuous fun s ↦ Z s ω := continuous_id.prodMk (hYc ω)
    have hτ : IsStop ℱ (exitCap T Z V) := isStop_exitCap hV hZa hZc
    have hψ := hσ.indicator_Ioi q
    have hzero : PathwiseSquareIntegrable ℱ T fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ) :=
      .ofContinuous (fun _ ↦ stronglyMeasurable_const) fun _ ↦ continuous_const
    have hvan : ∀ᵐ ω ∂μ, ∀ t ∈ Ioc 0 T, t ≤ exitCap T Z V ω →
        (Ioi q).indicator (fun r ↦ σ r ω) t = (0 : ℝ) := by
      refine ae_of_all _ fun ω t _ ht ↦ ?_
      by_cases hq : q < t
      · have hm : Z t ω ∈ K :=
          mem_of_le_exitCap (hZc ω) hK hVK (Or.inl (zero_le : (0 : ℝ≥0) ≤ q)) ht
        rw [indicator_of_mem (mem_Ioi.2 hq)]
        exact h0 t ω (hm.resolve_left (not_le.2 hq))
      · exact indicator_of_notMem (notMem_Ioi.2 (le_of_not_gt hq)) _
    filter_upwards [localItoMod_eq_until hB hBc hψ hzero hτ hvan,
      localItoMod_eq_zero hB hBc hzero,
      localItoMod_indicator_Ioi hB hBc hσ q hψ] with ω h1 h2 h3 t ht hqt hY
    have hle : t ≤ exitCap T Z V ω := by
      refine le_exitCap hV (hZc ω) ht fun s hs ↦ ?_
      rcases lt_or_ge s q with h | h
      · exact Or.inl h
      · exact Or.inr (hY s ⟨h, hs⟩)
    have h := h3 t ht
    rw [h1 t ht hle, h2 t ht, min_eq_right hqt] at h
    exact (sub_eq_zero.1 h.symm)
  filter_upwards [ae_all_iff.2 fun n ↦ hstart (denseSeq ℝ≥0 n),
    localItoMod_continuousOn hB hBc hσ] with ω h hc a b hab hb hY
  rcases hab.eq_or_lt with rfl | hab'
  · rfl
  have hD : Ioo a b ⊆ closure (Ioo a b ∩ range (denseSeq ℝ≥0)) :=
    (denseRange_denseSeq ℝ≥0).open_subset_closure_inter isOpen_Ioo
  have ha : a ∈ closure (Ioo a b ∩ range (denseSeq ℝ≥0)) :=
    closure_minimal hD isClosed_closure
      (by rw [closure_Ioo hab'.ne]; exact left_mem_Icc.2 hab'.le)
  have : (𝓝[Ioo a b ∩ range (denseSeq ℝ≥0)] a).NeBot := mem_closure_iff_nhdsWithin_neBot.1 ha
  have hsub : Ioo a b ∩ range (denseSeq ℝ≥0) ⊆ Icc 0 T := fun q hq ↦
    ⟨zero_le, hq.1.2.le.trans hb⟩
  have hlim := (hc a ⟨zero_le, hab.trans hb⟩).mono hsub
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hlim
  filter_upwards [self_mem_nhdsWithin] with q hq
  obtain ⟨n, rfl⟩ := hq.2
  exact h n b hb hq.1.2.le fun s hs ↦ hY s ⟨hq.1.1.le.trans hs.1, hs.2⟩

end MathFinLib.FilteredIto.LocalIto
