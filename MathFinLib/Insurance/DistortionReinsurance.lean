/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Risk.DistortionRisk
import Mathlib.Algebra.BigOperators.Module

/-!
# Optimal reinsurance on a finite loss space

For a nonnegative loss on a finite space, a cession allocates each increase in the ordered
loss to the insurer or the reinsurer. Requiring both the ceded and retained losses to increase
with the original loss makes such allocations independent across layers. The two prices of a
unit layer are its distorted tail probability under the insurer's distortion and its loaded
distorted tail probability under the reinsurer's distortion.

## Main definitions

* `IsAdmissibleCession` requires nonnegative ceded and retained losses that both increase with
  the original loss.
* `orderedLossLevel` lists the ordered loss levels at indices `1` through `N`, with zero prepended.
* `lossLayerWidth` is the difference between successive ordered levels.
* `distortionReinsuranceCost` adds the retained distortion risk to the loaded ceded premium.

## Main results

* `distortionRisk_eq_sum_layers` values the layers under the existing distortion risk measure.
* `exists_admissibleCession_of_layerWidths` constructs a cession from any allocation of
  layer widths.
* `IsAdmissibleCession.expectedShortfall_add` gives exact additivity when both parties value their
  shares of the loss at the same expected-shortfall level, with zero loading.
* `isLeast_distortionReinsuranceCost` attains the sum of the cheaper charges on each layer.

The optimizer concerns pointwise admissible cessions on a finite outcome space and two
concave distortions. Ties in
loss levels contribute zero layer width, so equally large losses receive the same cession.

## References

* [W. Cui, J. Yang, L. Wu, *Optimal reinsurance minimizing the distortion risk measure
  under general reinsurance premium principles*][CuiYangWu2013].
* [D. Denneberg, *Non-additive measure and integral*][Denneberg1994], Ch. 4.

## Tags

reinsurance, distortion risk, retained loss, insurance layers, Choquet integral, MSC 91G05,
MSC 28A25, JEL G22
-/

@[expose] public section

namespace MathFinLib

open Finset MeasureTheory
open Fin.NatCast

variable {Ω : Type*}

/-- The ceded amount and the retained amount are nonnegative and both increase with the loss. -/
structure IsAdmissibleCession (X C : Ω → ℝ) : Prop where
  cede_nonneg : ∀ ω, 0 ≤ C ω
  retain_nonneg : ∀ ω, 0 ≤ X ω - C ω
  cede_mono : ∀ ⦃ω ω'⦄, X ω ≤ X ω' → C ω ≤ C ω'
  retain_mono : ∀ ⦃ω ω'⦄, X ω ≤ X ω' → X ω - C ω ≤ X ω' - C ω'

variable {N : ℕ} [NeZero N]

/-- The ordered loss levels at indices `1` through `N`, with zero at index `0`. -/
def orderedLossLevel (e : Fin N ≃ Ω) (X : Ω → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => X (e (k : Fin N))

/-- The width of layer `k < N`, with the first layer starting at zero. -/
noncomputable def lossLayerWidth (e : Fin N ≃ Ω) (X : Ω → ℝ) (k : ℕ) : ℝ :=
  orderedLossLevel e X (k + 1) - orderedLossLevel e X k

private theorem lossLayerWidth_sub (e : Fin N ≃ Ω) (X C : Ω → ℝ) (k : ℕ) :
    lossLayerWidth e (fun ω ↦ X ω - C ω) k =
      lossLayerWidth e X k - lossLayerWidth e C k := by
  cases k <;> simp only [lossLayerWidth, orderedLossLevel] <;> ring

private theorem sum_lossLayerWidth (e : Fin N ≃ Ω) (X : Ω → ℝ) (k : ℕ) :
    ∑ j ∈ range k, lossLayerWidth e X j = orderedLossLevel e X k := by
  simpa only [lossLayerWidth, orderedLossLevel, sub_zero] using
    (sum_range_sub (orderedLossLevel e X) k)

private theorem orderedLossLevel_le (e : Fin N ≃ Ω) (X : Ω → ℝ)
    (h : ∀ k < N, 0 ≤ lossLayerWidth e X k) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ N) :
    orderedLossLevel e X i ≤ orderedLossLevel e X j := by
  rw [← sum_lossLayerWidth e X i, ← sum_lossLayerWidth e X j]
  exact sum_le_sum_of_subset_of_nonneg (range_mono hij) fun k hk _ ↦
    h k ((mem_range.1 hk).trans_le hj)

private theorem orderedLossLevel_rep (e : Fin N ≃ Ω) (X : Ω → ℝ) (ω : Ω) :
    orderedLossLevel e X ((e.symm ω : ℕ) + 1) = X ω := by
  simp [orderedLossLevel]

private theorem lossLayerWidth_nonneg (e : Fin N ≃ Ω) {X : Ω → ℝ}
    (hXe : Monotone (X ∘ e)) (hX : ∀ ω, 0 ≤ X ω) (k : ℕ) (hk : k < N) :
    0 ≤ lossLayerWidth e X k := by
  cases k with
  | zero => simpa [lossLayerWidth, orderedLossLevel] using hX (e (0 : Fin N))
  | succ k =>
    have hle : (k : Fin N) ≤ ((k + 1 : ℕ) : Fin N) := by
      rw [Fin.le_iff_val_le_val, Fin.val_cast_of_lt (a := k) (by omega),
        Fin.val_cast_of_lt hk]
      omega
    exact sub_nonneg.2 (hXe hle)

/-- The cession obtained by summing the allocated widths through each outcome's rank has
the original layer allocation. Both the ceded widths and the complementary widths are
nonnegative. Hence both losses increase with the original loss, including at ties. -/
theorem exists_admissibleCession_of_layerWidths (e : Fin N ≃ Ω)
    (X : Ω → ℝ) (z : ℕ → ℝ)
    (hz : ∀ k < N, 0 ≤ z k ∧ z k ≤ lossLayerWidth e X k) :
    ∃ C : Ω → ℝ, IsAdmissibleCession X C ∧ ∀ k < N, lossLayerWidth e C k = z k := by
  let C : Ω → ℝ := fun ω ↦ ∑ k ∈ range ((e.symm ω : ℕ) + 1), z k
  let R := fun ω ↦ X ω - C ω
  have hlevel (k : ℕ) (hk : k ≤ N) : orderedLossLevel e C k = ∑ j ∈ range k, z j := by
    cases k with
    | zero => simp [orderedLossLevel]
    | succ k =>
      have hk' : k < N := by omega
      simp only [orderedLossLevel, C, Equiv.symm_apply_apply, Fin.val_cast_of_lt hk']
  have heq (k : ℕ) (hk : k < N) : lossLayerWidth e C k = z k := by
    rw [lossLayerWidth, hlevel (k + 1) hk, hlevel k hk.le, sum_range_succ]
    ring
  have hC (k : ℕ) (hk : k < N) : 0 ≤ lossLayerWidth e C k := by
    rw [heq k hk]
    exact (hz k hk).1
  have hR (k : ℕ) (hk : k < N) : 0 ≤ lossLayerWidth e R k := by
    rw [show lossLayerWidth e R k = lossLayerWidth e (fun ω ↦ X ω - C ω) k from rfl,
      lossLayerWidth_sub, heq k hk]
    exact sub_nonneg.2 (hz k hk).2
  have hnonneg (Y : Ω → ℝ) (hY : ∀ k < N, 0 ≤ lossLayerWidth e Y k) (ω : Ω) : 0 ≤ Y ω := by
    have h := orderedLossLevel_le e Y hY (Nat.zero_le ((e.symm ω : ℕ) + 1))
      (Nat.succ_le_of_lt (e.symm ω).isLt)
    have hzero : orderedLossLevel e Y 0 = 0 := rfl
    simpa only [orderedLossLevel_rep, hzero] using h
  have hmono (Y : Ω → ℝ) (hY : ∀ k < N, 0 ≤ lossLayerWidth e Y k) {a b : Ω}
      (hab : e.symm a ≤ e.symm b) : Y a ≤ Y b := by
    have h := orderedLossLevel_le e Y hY (Nat.add_le_add_right hab 1)
      (Nat.succ_le_of_lt (e.symm b).isLt)
    simpa only [orderedLossLevel_rep] using h
  have hboth {a b : Ω} (hab : X a ≤ X b) : C a ≤ C b ∧ R a ≤ R b := by
    rcases le_total (e.symm a) (e.symm b) with h | h
    · exact ⟨hmono C hC h, hmono R hR h⟩
    · have hc := hmono C hC h
      have hr := hmono R hR h
      change X b - C b ≤ X a - C a at hr
      change C a ≤ C b ∧ X a - C a ≤ X b - C b
      exact ⟨by linarith, by linarith⟩
  exact ⟨C, ⟨hnonneg C hC, hnonneg R hR, fun _ _ h ↦ (hboth h).1,
    fun _ _ h ↦ (hboth h).2⟩, heq⟩

section Distortion

variable [Fintype Ω]

private theorem choquetAlong_eq_sum_layers (e : Fin N ≃ Ω)
    {ν : Finset Ω → ℝ} (hν : ν ∅ = 0) (X : Ω → ℝ) :
    choquetAlong e ν X = ∑ k ∈ range N, ν (enumTail e k) * lossLayerWidth e X k := by
  let a := fun k ↦ ν (enumTail e k)
  rw [choquetAlong_eq_sum_range]
  change (∑ k ∈ range N, (a k - a (k + 1)) * orderedLossLevel e X (k + 1)) =
    ∑ k ∈ range N, a k * lossLayerWidth e X k
  have h := sum_range_by_parts a (lossLayerWidth e X) N
  simp only [smul_eq_mul, sum_lossLayerWidth] at h
  rw [h]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  have hz : a (n + 1) = 0 := by simp [a, enumTail_card, hν]
  rw [sum_range_succ (f := fun k ↦ (a k - a (k + 1)) * orderedLossLevel e X (k + 1)),
    hz, sub_zero, Nat.succ_sub_one]
  have hsum : (∑ k ∈ range n, (a k - a (k + 1)) * orderedLossLevel e X (k + 1)) =
      -(∑ k ∈ range n, (a (k + 1) - a k) * orderedLossLevel e X (k + 1)) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun k _ ↦ by ring
  rw [hsum]
  ring

variable [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Nonempty Ω]
variable {P : Measure Ω} [IsProbabilityMeasure P]

/-- A concave distortion values the widths between consecutive losses at their corresponding
distorted upper-tail masses. Any enumeration that sorts the losses gives the same sum. -/
theorem distortionRisk_eq_sum_layers (e : Fin N ≃ Ω) {g : ℝ → ℝ}
    (hg : IsConcaveDistortion g) {X : Ω → ℝ} (hX : Monotone (X ∘ e)) :
    distortionRisk g P X =
      ∑ k ∈ range N, distortedCapacity g P (enumTail e k) * lossLayerWidth e X k := by
  classical
  have hν := isSubmodular_distortedCapacity (P := P) hg
  have h0 := distortedCapacity_empty (P := P) hg
  have hbest := isGreatest_choquet hν h0 X
  have h : choquet (distortedCapacity g P) X = choquetAlong e (distortedCapacity g P) X := by
    refine le_antisymm ?_ (hbest.2 ⟨greedyWeight e _, greedyWeight_mem_core e hν h0, rfl⟩)
    obtain ⟨q, hq, hval⟩ := hbest.1
    rw [← hval]
    exact sum_mul_le_choquetAlong e h0 hq hX
  rw [distortionRisk, h, choquetAlong_eq_sum_layers e h0]

/-- The insurer's retained distortion risk plus the loaded distortion premium on the cession. -/
noncomputable def distortionReinsuranceCost (P : Measure Ω) (g h : ℝ → ℝ)
    (θ : ℝ) (X C : Ω → ℝ) : ℝ :=
  distortionRisk g P (fun ω ↦ X ω - C ω) + (1 + θ) * distortionRisk h P C

private theorem distortionReinsuranceCost_eq_sum_layers (e : Fin N ≃ Ω) {g h : ℝ → ℝ}
    (hg : IsConcaveDistortion g) (hh : IsConcaveDistortion h) (θ : ℝ) {X C : Ω → ℝ}
    (hX : Monotone (X ∘ e)) (hC : IsAdmissibleCession X C) :
    distortionReinsuranceCost P g h θ X C =
      ∑ k ∈ range N, (distortedCapacity g P (enumTail e k) *
        (lossLayerWidth e X k - lossLayerWidth e C k) +
        ((1 + θ) * distortedCapacity h P (enumTail e k)) * lossLayerWidth e C k) := by
  have hc : Monotone (C ∘ e) := fun _ _ hij ↦ hC.cede_mono (hX hij)
  have hr : Monotone ((fun ω ↦ X ω - C ω) ∘ e) := fun _ _ hij ↦ hC.retain_mono (hX hij)
  rw [distortionReinsuranceCost, distortionRisk_eq_sum_layers e hg hr,
    distortionRisk_eq_sum_layers e hh hc, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [lossLayerWidth_sub]
  ring

/-- Retained and ceded losses are ordered together by the original loss. Their expected
shortfalls at the same level add to the expected shortfall of the whole loss. -/
theorem IsAdmissibleCession.expectedShortfall_add {X C : Ω → ℝ}
    (hC : IsAdmissibleCession X C) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    expectedShortfall (fun ω ↦ X ω - C ω) P α + expectedShortfall C P α =
      expectedShortfall X P α := by
  let : NeZero (Fintype.card Ω) := ⟨Fintype.card_ne_zero⟩
  have hg : IsConcaveDistortion (esDistortion α) :=
    isConcaveDistortion_esDistortion ⟨hα.1.le, hα.2⟩
  have hX := monotone_sortEnum X
  calc
    expectedShortfall (fun ω ↦ X ω - C ω) P α + expectedShortfall C P α =
        distortionReinsuranceCost P (esDistortion α) (esDistortion α) 0 X C := by
      simp only [distortionReinsuranceCost, add_zero, one_mul, distortionRisk_esDistortion hα]
    _ = distortionRisk (esDistortion α) P X := by
      rw [distortionReinsuranceCost_eq_sum_layers (sortEnum X) hg hg 0 hX hC,
        distortionRisk_eq_sum_layers (sortEnum X) hg hX]
      exact sum_congr rfl fun k _ ↦ by ring
    _ = expectedShortfall X P α := distortionRisk_esDistortion hα

/-- The least finite reinsurance cost is the sum of the cheaper charges for each layer.
The cession can take every layer whose loaded premium is strictly below its retention charge
in full, and retain every other layer. -/
theorem isLeast_distortionReinsuranceCost (e : Fin N ≃ Ω) {g h : ℝ → ℝ}
    (hg : IsConcaveDistortion g) (hh : IsConcaveDistortion h) (θ : ℝ) {X : Ω → ℝ}
    (hXe : Monotone (X ∘ e)) (hX : ∀ ω, 0 ≤ X ω) :
    IsLeast (distortionReinsuranceCost P g h θ X '' {C | IsAdmissibleCession X C})
      (∑ k ∈ range N, min (distortedCapacity g P (enumTail e k))
        ((1 + θ) * distortedCapacity h P (enumTail e k)) * lossLayerWidth e X k) := by
  let a := fun k ↦ distortedCapacity g P (enumTail e k)
  let b := fun k ↦ (1 + θ) * distortedCapacity h P (enumTail e k)
  let z := fun k ↦ if b k < a k then lossLayerWidth e X k else 0
  have hz (k : ℕ) (hk : k < N) : 0 ≤ z k ∧ z k ≤ lossLayerWidth e X k := by
    have hw := lossLayerWidth_nonneg e hXe hX k hk
    dsimp [z]
    split_ifs
    · exact ⟨hw, le_rfl⟩
    · exact ⟨le_rfl, hw⟩
  obtain ⟨C, hC, hwidth⟩ := exists_admissibleCession_of_layerWidths e X z hz
  refine ⟨⟨C, hC, ?_⟩, ?_⟩
  · rw [distortionReinsuranceCost_eq_sum_layers e hg hh θ hXe hC]
    refine sum_congr rfl fun k hk ↦ ?_
    rw [hwidth k (mem_range.1 hk)]
    change a k * (lossLayerWidth e X k - z k) + b k * z k =
      min (a k) (b k) * lossLayerWidth e X k
    by_cases hlt : b k < a k
    · simp only [z, ite_eq_left hlt, min_eq_right hlt.le, sub_self, mul_zero, zero_add]
    · simp only [z, ite_eq_right hlt, min_eq_left (le_of_not_gt hlt), sub_zero, mul_zero, add_zero]
  · rintro _ ⟨D, hD, rfl⟩
    rw [distortionReinsuranceCost_eq_sum_layers e hg hh θ hXe hD]
    refine sum_le_sum fun k hk ↦ ?_
    have hk' := mem_range.1 hk
    have hc := lossLayerWidth_nonneg e (X := D) (fun _ _ hij ↦ hD.cede_mono (hXe hij))
      hD.cede_nonneg k hk'
    have hr := lossLayerWidth_nonneg e (X := fun ω ↦ X ω - D ω)
      (fun _ _ hij ↦ hD.retain_mono (hXe hij)) hD.retain_nonneg k hk'
    rw [lossLayerWidth_sub] at hr
    let x := lossLayerWidth e X k
    let d := lossLayerWidth e D k
    change min (a k) (b k) * x ≤ a k * (x - d) + b k * d
    calc
      min (a k) (b k) * x = min (a k) (b k) * (x - d) + min (a k) (b k) * d := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) hr)
        (mul_le_mul_of_nonneg_right (min_le_right _ _) hc)

end Distortion

end MathFinLib
