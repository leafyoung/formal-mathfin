/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Choice.Utility.RandomUtilityBounds

import MathFinLib.Probability.Analysis.ConvexCombinationLimit

/-!
# Dual attainment for random Inada utility

A primal value above `-∞` at every positive capital lets us choose a feasible utility with
integrable negative part at arbitrarily small capital. Fenchel's inequality bounds every dual
negative part by this integrable function plus the cost of that primal rate under the dual rate.
The polar budget makes this cost uniformly small when the capital is small.

On a finite measure, convex combinations of a dual minimising sequence converge almost everywhere
to a feasible rate. Add the same integrable negative-utility bound and the corresponding cost to
the conjugates and apply Fatou's lemma. The extra cost tends to zero as the primal capital tends to
zero. This proves dual attainment at a fixed positive price with finite dual value.

## Main results

* `IsUtilityDualPair.uniform_negativePart_randomUtilityConjugate`: the dual negative parts have
  uniformly small integrals over sets of small measure.
* `IsUtilityDualPair.exists_randomDualUtilityValue_eq`: the finite random dual value is attained.

## References

* [O. Mostovyi, *Necessary and sufficient conditions in the problem of optimal investment with
  intermediate consumption*][Mostovyi2015IntermediateConsumption], Lemma 3.3.

## Tags

random utility, dual optimiser, Fatou lemma, Komlós theorem, optimal consumption, MSC 91G10
-/

@[expose] public section

namespace MathFinLib

open Filter MeasureTheory Set
open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {U : Ω → ℝ → ℝ}
  {C D : Set (Ω → ℝ)} {x y : ℝ} {g h : Ω → ℝ}

private theorem shiftedConjugate_le_liminf {u : ℝ → ℝ} {z B : ℕ → ℝ} {z₀ B₀ : ℝ}
    (hz : Tendsto z atTop (𝓝 z₀)) (hB : Tendsto B atTop (𝓝 B₀)) :
    (utilityConjugate u z₀ + (B₀ : EReal)).toENNReal ≤
      liminf (fun n ↦ (utilityConjugate u (z n) + (B n : EReal)).toENNReal) atTop := by
  let L := liminf (fun n ↦ (utilityConjugate u (z n) + (B n : EReal)).toENNReal) atTop
  have hV : utilityConjugate u z₀ + (B₀ : EReal) ≤ (L : EReal) := by
    apply (EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))).1
    refine iSup₂_le fun c hc ↦ (EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _))
      (.inl (EReal.coe_ne_top _))).2 ?_
    have ht : Tendsto (fun n ↦ ENNReal.ofReal (u c - c * z n + B n)) atTop
        (𝓝 (ENNReal.ofReal (u c - c * z₀ + B₀))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp (((hz.const_mul c).const_sub (u c)).add hB)
    have hL : ENNReal.ofReal (u c - c * z₀ + B₀) ≤ L := ht.liminf_eq.symm.le.trans
      (liminf_le_liminf (.of_forall fun n ↦ by
        rw [← EReal.real_coe_toENNReal, EReal.coe_add]
        exact EReal.toENNReal_le_toENNReal
          (add_le_add_left (le_utilityConjugate hc (z n)) _)))
    rw [← EReal.coe_add]
    exact (le_max_right (0 : EReal) _).trans (by
      rw [← EReal.coe_toENNReal_eq_max, EReal.coe_ennreal_le_coe_ennreal_iff]
      exact hL)
  simpa only [EReal.toENNReal_coe] using EReal.toENNReal_le_toENNReal hV

namespace IsUtilityDualPair

variable (hCD : IsUtilityDualPair μ C D) (hU : IsRandomInadaUtility U)
include hCD hU

/-- A primal value above `-∞` provides a feasible rate with an integrable lower bound on utility. -/
private theorem exists_randomUtility_anchor (hu : ⊥ < randomPrimalUtilityValue μ U C x) :
    ∃ g ∈ C, ∃ A : Ω → ℝ, Integrable A μ ∧ (0 ≤ᵐ[μ] A) ∧
      ∀ᵐ ω ∂μ, -(A ω : EReal) ≤ extendedUtility (U ω) (x * g ω) := by
  unfold randomPrimalUtilityValue at hu
  obtain ⟨g, hg⟩ := lt_iSup_iff.1 hu
  obtain ⟨hgC, hg⟩ := lt_iSup_iff.1 hg
  let N (ω : Ω) := (-extendedUtility (U ω) (x * g ω)).toENNReal
  have hN : AEMeasurable N μ :=
    (hU.aemeasurable_extendedUtility ((hCD.left_subset hgC).1.const_mul x)).neg.ereal_toENNReal
  have hfin : (∫⁻ ω, N ω ∂μ) ≠ ∞ := fun h ↦ by
    change ⊥ < erealIntegral μ (fun ω ↦ extendedUtility (U ω) (x * g ω)) at hg
    unfold erealIntegral at hg
    change ⊥ < _ - ((∫⁻ ω, N ω ∂μ) : EReal) at hg
    rw [h, EReal.coe_ennreal_top, EReal.sub_top] at hg
    exact (lt_irrefl _ hg)
  refine ⟨g, hgC, fun ω ↦ (N ω).toReal, integrable_toReal_of_lintegral_ne_top hN hfin,
    .of_forall fun _ ↦ ENNReal.toReal_nonneg, ?_⟩
  filter_upwards [ae_lt_top' hN hfin] with ω hω
  have hn : -extendedUtility (U ω) (x * g ω) ≤ (N ω : EReal) := by
    simpa only [N, EReal.coe_toENNReal_eq_max] using
      (le_max_right (0 : EReal) (-extendedUtility (U ω) (x * g ω)))
  rw [← EReal.coe_ennreal_toReal hω.ne] at hn
  simpa only [neg_neg] using EReal.neg_le_neg_iff.2 hn

omit hU in
private theorem randomUtility_budgetCost (hx : 0 < x) (hy : 0 < y) (hg : g ∈ C) (hh : h ∈ D) :
    (0 ≤ᵐ[μ] fun ω ↦ (x * y) * (g ω * h ω)) ∧
      Integrable (fun ω ↦ (x * y) * (g ω * h ω)) μ ∧
      (∫ ω, (x * y) * (g ω * h ω) ∂μ) ≤ x * y := by
  refine ⟨?_, (hCD.integrable_mul hg hh).const_mul _, ?_⟩
  · filter_upwards [(hCD.left_subset hg).2, (hCD.right_subset hh).2] with ω hg₀ hh₀
    exact mul_nonneg (mul_pos hx hy).le (mul_nonneg hg₀ hh₀)
  · rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (hCD.integral_mul_le_one hg hh) (mul_pos hx hy).le).trans_eq
      (mul_one _)

omit hU in
private theorem shifted_randomUtilityConjugate_nonneg (hx : 0 < x) (hg : g ∈ C) {A : Ω → ℝ}
    (hA : ∀ᵐ ω ∂μ, -(A ω : EReal) ≤ extendedUtility (U ω) (x * g ω)) :
    0 ≤ᵐ[μ] fun ω ↦ utilityConjugate (U ω) (y * h ω) +
      ((A ω + (x * y) * (g ω * h ω) : ℝ) : EReal) := by
  filter_upwards [hA, (hCD.left_subset hg).2] with ω hω hg₀
  have he : (x * g ω) * (y * h ω) = (x * y) * (g ω * h ω) := by ring
  have hle := hω.trans (extendedUtility_le_add (mul_nonneg hx.le hg₀) (y * h ω))
  rw [he] at hle
  calc (0 : EReal) = ((-(A ω) + A ω : ℝ) : EReal) := by simp
    _ ≤ (utilityConjugate (U ω) (y * h ω) + ↑((x * y) * (g ω * h ω))) + ↑(A ω) := by
      rw [EReal.coe_add, EReal.coe_neg]
      exact add_le_add_left hle _
    _ = _ := by rw [add_assoc, ← EReal.coe_add, add_comm ((x * y) * (g ω * h ω))]

omit hU in
private theorem negativePart_randomUtilityConjugate_le (hx : 0 < x) (hg : g ∈ C)
    {A : Ω → ℝ}
    (hA : ∀ᵐ ω ∂μ, -(A ω : EReal) ≤ extendedUtility (U ω) (x * g ω)) :
    (fun ω ↦ (-utilityConjugate (U ω) (y * h ω)).toENNReal) ≤ᵐ[μ]
      fun ω ↦ ENNReal.ofReal (A ω + (x * y) * (g ω * h ω)) := by
  filter_upwards [hCD.shifted_randomUtilityConjugate_nonneg (h := h) hx hg hA] with ω hw
  let k := A ω + (x * y) * (g ω * h ω)
  have hn := (EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot k))
    (.inl (EReal.coe_ne_top k))).2 hw
  change (0 : EReal) - ↑k ≤ utilityConjugate (U ω) (y * h ω) at hn
  rw [sub_eq_add_neg, zero_add] at hn
  simpa only [neg_neg, EReal.real_coe_toENNReal] using
    EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.2 hn)

/-- A finite lower bound on the primal value implies that the conjugate has integrable
negative part at every positive price times a feasible dual rate. Thus the signed dual
integral cannot encounter two infinite parts. -/
theorem lintegral_negativePart_randomUtilityConjugate_lt_top
    (hx : 0 < x) (hy : 0 < y) (hu : ⊥ < randomPrimalUtilityValue μ U C x) (hh : h ∈ D) :
    (∫⁻ ω, (-utilityConjugate (U ω) (y * h ω)).toENNReal ∂μ) < ∞ := by
  obtain ⟨g, hg, A, hAi, _, hA⟩ := hCD.exists_randomUtility_anchor hU hu
  have hKi := (hCD.randomUtility_budgetCost hx hy hg hh).2.1
  exact (lintegral_mono_ae (hCD.negativePart_randomUtilityConjugate_le (h := h) hx hg hA)
    ).trans_lt (hAi.add hKi).lintegral_lt_top

/-- The conjugate negative parts are uniformly absolutely continuous over the dual set. The
integrable bound comes from a feasible rate at small positive capital, not from a deterministic
statewise lower bound. -/
theorem uniform_negativePart_randomUtilityConjugate (hy : 0 < y)
    (hu : ∀ x > 0, ⊥ < randomPrimalUtilityValue μ U C x) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ h ∈ D, ∀ s : Set Ω, μ s < δ →
      (∫⁻ ω in s, (-utilityConjugate (U ω) (y * h ω)).toENNReal ∂μ) < ENNReal.ofReal ε := by
  let x := (ε / 2) / y
  have hx : 0 < x := div_pos (half_pos hε) hy
  have hxy : x * y = ε / 2 := div_mul_cancel₀ _ hy.ne'
  obtain ⟨g, hg, A, hAi, hA₀, hA⟩ := hCD.exists_randomUtility_anchor hU (hu x hx)
  obtain ⟨δ, hδ, hsmall⟩ := exists_pos_setLIntegral_lt_of_measure_lt hAi.lintegral_lt_top.ne
    (ε := ENNReal.ofReal (ε / 2)) (ENNReal.ofReal_pos.2 (half_pos hε)).ne'
  refine ⟨δ, hδ, fun h hh s hs ↦ ?_⟩
  let K (ω : Ω) := (x * y) * (g ω * h ω)
  obtain ⟨hK₀, hKi, hK⟩ := hCD.randomUtility_budgetCost hx hy hg hh
  have hneg : (fun ω ↦ (-utilityConjugate (U ω) (y * h ω)).toENNReal) ≤ᵐ[μ]
      fun ω ↦ ENNReal.ofReal (A ω + K ω) :=
    hCD.negativePart_randomUtilityConjugate_le hx hg hA
  have hKsmall : (∫⁻ ω in s, ENNReal.ofReal (K ω) ∂μ) ≤ ENNReal.ofReal (ε / 2) := by
    apply (lintegral_mono' Measure.restrict_le_self le_rfl).trans
    rw [← ofReal_integral_eq_lintegral_ofReal hKi hK₀, ← hxy]
    exact ENNReal.ofReal_le_ofReal hK
  calc (∫⁻ ω in s, (-utilityConjugate (U ω) (y * h ω)).toENNReal ∂μ) ≤
        ∫⁻ ω in s, ENNReal.ofReal (A ω + K ω) ∂μ := lintegral_mono_ae (ae_restrict_of_ae hneg)
    _ = (∫⁻ ω in s, ENNReal.ofReal (A ω) ∂μ) + (∫⁻ ω in s, ENNReal.ofReal (K ω) ∂μ) := by
      rw [← lintegral_add_left' (hAi.restrict.aemeasurable.ennreal_ofReal)]
      exact lintegral_congr_ae (ae_restrict_of_ae ((hA₀.and hK₀).mono fun ω hw ↦
        ENNReal.ofReal_add hw.1 hw.2))
    _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
      (add_le_add_right hKsmall _).trans_lt
        (ENNReal.add_lt_add_right ENNReal.ofReal_ne_top (hsmall s hs))
    _ = ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

private theorem exists_integrable_randomDual (hv : ⊥ < randomDualUtilityValue μ U D y) (hh : h ∈ D)
    (ht : erealIntegral μ (fun ω ↦ utilityConjugate (U ω) (y * h ω)) < ⊤) :
    ∃ φ : Ω → ℝ, Integrable φ μ ∧
      (fun ω ↦ utilityConjugate (U ω) (y * h ω)) =ᵐ[μ] fun ω ↦ (φ ω : EReal) :=
  exists_integrable_of_erealIntegral
    (hU.aemeasurable_utilityConjugate ((hCD.right_subset hh).1.const_mul y))
    (hv.trans_le (iInf₂_le h hh)).ne' ht.ne

private theorem convex_randomDual_sublevel (hv : ⊥ < randomDualUtilityValue μ U D y) (r : ℝ) :
    Convex ℝ {h ∈ D |
      erealIntegral μ (fun ω ↦ utilityConjugate (U ω) (y * h ω)) ≤ (r : EReal)} := by
  intro f hf k hk a b ha hb hab
  obtain ⟨φ, hφ, heφ⟩ := hCD.exists_integrable_randomDual
    hU hv hf.1 (hf.2.trans_lt (EReal.coe_lt_top _))
  obtain ⟨ψ, hψ, heψ⟩ := hCD.exists_integrable_randomDual
    hU hv hk.1 (hk.2.trans_lt (EReal.coe_lt_top _))
  have hφr : (∫ ω, φ ω ∂μ) ≤ r := by
    rw [← EReal.coe_le_coe_iff, ← erealIntegral_coe hφ, ← erealIntegral_congr heφ]
    exact hf.2
  have hψr : (∫ ω, ψ ω ∂μ) ≤ r := by
    rw [← EReal.coe_le_coe_iff, ← erealIntegral_coe hψ, ← erealIntegral_congr heψ]
    exact hk.2
  refine ⟨hCD.isConvexSolidClosed_right.convex hf.1 hk.1 ha hb hab, ?_⟩
  calc
    erealIntegral μ (fun ω ↦ utilityConjugate (U ω) (y * (a • f + b • k) ω)) ≤
        erealIntegral μ (fun ω ↦ ((a * φ ω + b * ψ ω : ℝ) : EReal)) := by
      refine erealIntegral_mono ?_
      filter_upwards [heφ, heψ] with ω h₁ h₂
      have he : y * (a • f + b • k) ω = a * (y * f ω) + b * (y * k ω) := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [he]
      exact utilityConjugate_add_le ha hb hab h₁.le h₂.le
    _ ≤ (r : EReal) := by
      rw [erealIntegral_coe (f := fun ω ↦ a * φ ω + b * ψ ω)
          ((hφ.const_mul a).add (hψ.const_mul b)), EReal.coe_le_coe_iff,
        integral_add (hφ.const_mul a) (hψ.const_mul b), integral_const_mul, integral_const_mul]
      exact (add_le_add (mul_le_mul_of_nonneg_left hφr ha)
        (mul_le_mul_of_nonneg_left hψr hb)).trans_eq
        (by rw [← add_mul, hab, one_mul])

private theorem randomDual_le_of_tendsto (hy : 0 < y)
    (hu : ∀ x > 0, ⊥ < randomPrimalUtilityValue μ U C x) {H : ℕ → Ω → ℝ} {W : Ω → ℝ}
    (hH : ∀ n, H n ∈ D) (hW : W ∈ D) (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ H n ω) atTop (𝓝 (W ω)))
    {b : ℕ → ℝ} {l : ℝ} (hb : Tendsto b atTop (𝓝 l))
    (hle : ∀ n, erealIntegral μ (fun ω ↦ utilityConjugate (U ω) (y * H n ω)) ≤ (b n : EReal)) :
    erealIntegral μ (fun ω ↦ utilityConjugate (U ω) (y * W ω)) ≤ (l : EReal) := by
  have hv := hCD.bot_lt_randomDualUtilityValue hU one_pos hy (hu 1 one_pos)
  by_contra! hn
  obtain ⟨r, hr, hrV⟩ := EReal.lt_iff_exists_real_btwn.1 hn
  let ε := r - l
  have hε : 0 < ε := sub_pos.mpr (EReal.coe_lt_coe_iff.1 hr)
  -- The extra cost of this anchor is at most `x * y = ε` for every dual rate.
  let x := ε / y
  have hx : 0 < x := div_pos hε hy
  have hxy : x * y = ε := div_mul_cancel₀ _ hy.ne'
  obtain ⟨g, hg, A, hAi, _, hA⟩ := hCD.exists_randomUtility_anchor hU (hu x hx)
  let K (h : Ω → ℝ) (ω : Ω) := (x * y) * (g ω * h ω)
  let B (h : Ω → ℝ) (ω : Ω) := A ω + K h ω
  let F (h : Ω → ℝ) (ω : Ω) := utilityConjugate (U ω) (y * h ω) + (B h ω : EReal)
  have hBi (h : Ω → ℝ) (hh : h ∈ D) : Integrable (B h) μ :=
    hAi.add (hCD.randomUtility_budgetCost hx hy hg hh).2.1
  have hm (h : Ω → ℝ) (hh : h ∈ D) : AEMeasurable (F h) μ :=
    (hU.aemeasurable_utilityConjugate ((hCD.right_subset hh).1.const_mul y)).add
      (hBi h hh).aemeasurable.coe_real_ereal
  have hJF (h : Ω → ℝ) : erealIntegral μ (F h) = ((∫⁻ ω, (F h ω).toENNReal ∂μ) : EReal) := by
    unfold erealIntegral
    have he : (fun ω ↦ (-F h ω).toENNReal) =ᵐ[μ] 0 :=
      (hCD.shifted_randomUtilityConjugate_nonneg (h := h) hx hg hA).mono
        fun ω hω ↦ EReal.toENNReal_of_nonpos (EReal.neg_le_zero.2 hω)
    simp only [lintegral_congr_ae he, Pi.zero_apply, lintegral_zero,
      EReal.coe_ennreal_zero, sub_zero]
  have hbound (n : ℕ) :
      erealIntegral μ (F (H n)) ≤ ((b n + (∫ ω, A ω ∂μ) + x * y : ℝ) : EReal) := by
    obtain ⟨φ, hφ, heφ⟩ := hCD.exists_integrable_randomDual hU hv (hH n)
      ((hle n).trans_lt (EReal.coe_lt_top _))
    have hf : F (H n) =ᵐ[μ] fun ω ↦ ((φ ω + B (H n) ω : ℝ) : EReal) := by
      filter_upwards [heφ] with ω hω
      dsimp [F]
      rw [hω, EReal.coe_add]
    have hφb : (∫ ω, φ ω ∂μ) ≤ b n := by
      rw [← EReal.coe_le_coe_iff, ← erealIntegral_coe hφ, ← erealIntegral_congr heφ]
      exact hle n
    have hK := hCD.randomUtility_budgetCost hx hy hg (hH n)
    rw [erealIntegral_congr hf, erealIntegral_coe (f := fun ω ↦ φ ω + B (H n) ω)
        (hφ.add (hBi _ (hH n))), EReal.coe_le_coe_iff, integral_add hφ (hBi _ (hH n))]
    change (∫ ω, φ ω ∂μ) + (∫ ω, A ω + K (H n) ω ∂μ) ≤ _
    rw [integral_add hAi hK.2.1]
    linarith [hK.2.2]
  have hb₀ (n : ℕ) : 0 ≤ b n + (∫ ω, A ω ∂μ) + x * y := EReal.coe_nonneg.1
    ((erealIntegral_nonneg (hCD.shifted_randomUtilityConjugate_nonneg (h := H n) hx hg hA)).trans
      (hbound n))
  have hbl := (hb.add_const (∫ ω, A ω ∂μ)).add_const (x * y)
  have hl₀ : 0 ≤ l + (∫ ω, A ω ∂μ) + x * y := ge_of_tendsto' hbl hb₀
  have hFatou : (∫⁻ ω, (F W ω).toENNReal ∂μ) ≤ ENNReal.ofReal (l + (∫ ω, A ω ∂μ) + x * y) := by
    calc
      (∫⁻ ω, (F W ω).toENNReal ∂μ) ≤
          (∫⁻ ω, liminf (fun n ↦ (F (H n) ω).toENNReal) atTop ∂μ) := by
        refine lintegral_mono_ae (hlim.mono fun ω hω ↦ ?_)
        exact shiftedConjugate_le_liminf (hω.const_mul y)
          (((hω.const_mul (g ω)).const_mul (x * y)).const_add (A ω))
      _ ≤ liminf (fun n ↦ ∫⁻ ω, (F (H n) ω).toENNReal ∂μ) atTop :=
        lintegral_liminf_le' fun n ↦ (hm _ (hH n)).ereal_toENNReal
      _ ≤ liminf (fun n ↦ ENNReal.ofReal (b n + (∫ ω, A ω ∂μ) + x * y)) atTop := by
        refine liminf_le_liminf (.of_forall fun n ↦ ?_)
        simpa only [hJF, EReal.toENNReal_coe, EReal.real_coe_toENNReal] using
          EReal.toENNReal_le_toENNReal (hbound n)
      _ = _ := ((ENNReal.continuous_ofReal.tendsto _).comp hbl).liminf_eq
  have hUpper : erealIntegral μ (F W) ≤ ((l + (∫ ω, A ω ∂μ) + x * y : ℝ) : EReal) := by
    rw [hJF, ← max_eq_left hl₀, ← EReal.coe_ennreal_ofReal, EReal.coe_ennreal_le_coe_ennreal_iff]
    exact hFatou
  have hLower : erealIntegral μ (fun ω ↦ utilityConjugate (U ω) (y * W ω)) +
      ((∫ ω, A ω ∂μ : ℝ) : EReal) ≤ erealIntegral μ (F W) := by
    rw [← erealIntegral_coe hAi]
    refine (le_erealIntegral_add (hU.aemeasurable_utilityConjugate
      ((hCD.right_subset hW).1.const_mul y)) hAi.aemeasurable.coe_real_ereal).trans
      (erealIntegral_mono ?_)
    filter_upwards [(hCD.randomUtility_budgetCost hx hy hg hW).1] with ω hω
    exact add_le_add_right (EReal.coe_le_coe_iff.2 (le_add_of_nonneg_right hω)) _
  apply hrV.not_ge
  apply (EReal.addLECancellable_coe (∫ ω, A ω ∂μ)).add_le_add_iff_right.1
  have he : l + (∫ ω, A ω ∂μ) + x * y = r + (∫ ω, A ω ∂μ) := by
    rw [hxy]
    dsimp [ε]
    ring
  simpa only [← EReal.coe_add, he] using hLower.trans hUpper

/-- At a fixed positive price, the finite random dual value over a polar set on a finite measure
space is attained whenever the primal value is above `-∞` at every positive capital. No primal
attainment, value conjugacy, or strict positivity of the minimiser is asserted. -/
theorem exists_randomDualUtilityValue_eq [IsFiniteMeasure μ] (hy : 0 < y)
    (hu : ∀ x > 0, ⊥ < randomPrimalUtilityValue μ U C x)
    (hv : randomDualUtilityValue μ U D y < ⊤) :
    ∃ h ∈ D, erealIntegral μ (fun ω ↦ utilityConjugate (U ω) (y * h ω)) =
      randomDualUtilityValue μ U D y := by
  have hv₀ := hCD.bot_lt_randomDualUtilityValue hU one_pos hy (hu 1 one_pos)
  let l := (randomDualUtilityValue μ U D y).toReal
  have hvl : (l : EReal) = randomDualUtilityValue μ U D y := EReal.coe_toReal hv.ne hv₀.ne'
  let b (n : ℕ) := l + 1 / ((n : ℝ) + 1)
  have hex (n : ℕ) : ∃ h ∈ D, erealIntegral μ (fun ω ↦ utilityConjugate (U ω) (y * h ω)) <
      (b n : EReal) := by
    have ht : randomDualUtilityValue μ U D y < (b n : EReal) := by
      rw [← hvl, EReal.coe_lt_coe_iff]
      exact lt_add_of_pos_right l (by positivity)
    unfold randomDualUtilityValue at ht
    obtain ⟨h, hh⟩ := iInf_lt_iff.1 ht
    obtain ⟨hhD, hlt⟩ := iInf_lt_iff.1 hh
    exact ⟨h, hhD, hlt⟩
  choose f hfD hfB using hex
  obtain ⟨H, W, hH, _, _, hlim⟩ := exists_convexHull_tendsto_ae_of_integral_le
    (fun n ↦ (hCD.right_subset (hfD n)).2) (fun n ↦ hCD.integrable_right (hfD n))
    (fun n ↦ hCD.integral_right_le_one (hfD n))
  have hHB (n : ℕ) : H n ∈ D ∧
      erealIntegral μ (fun ω ↦ utilityConjugate (U ω) (y * H n ω)) ≤ (b n : EReal) :=
    convexHull_min (t := {h ∈ D | erealIntegral μ (fun ω ↦ utilityConjugate (U ω) (y * h ω)) ≤
      (b n : EReal)})
      (range_subset_iff.2 fun m ↦ ⟨hfD (n + m), (hfB (n + m)).le.trans
        (EReal.coe_le_coe_iff.2
          (add_le_add_right (Nat.one_div_le_one_div (Nat.le_add_right n m)) l))⟩)
      (hCD.convex_randomDual_sublevel hU hv₀ (b n)) (hH n)
  have hWD := hCD.isConvexSolidClosed_right.closed H W (fun n ↦ (hHB n).1) hlim
  have hb : Tendsto b atTop (𝓝 l) := by
    simpa only [add_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add l
  refine ⟨W, hWD, ?_⟩
  rw [← hvl]
  exact (hCD.randomDual_le_of_tendsto hU hy hu (fun n ↦ (hHB n).1) hWD hlim hb
    (fun n ↦ (hHB n).2)).antisymm (hvl.trans_le (iInf₂_le W hWD))

end IsUtilityDualPair

end MathFinLib
