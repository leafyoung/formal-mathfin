/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Choice.Utility.RandomUtilityOptimisers

/-!
# Primal attainment for random Inada utility

At fixed positive capital, a finite dual value at arbitrarily small positive prices gives
integrable upper bounds on primal utility: a conjugate at a feasible dual rate plus the cost of
consumption at that rate. The polar budget bounds the extra cost uniformly. Convex combinations
of a maximising sequence converge almost everywhere to a feasible rate, and Fatou's lemma applied
to the gap below this upper bound proves attainment. The utility at zero is included via its
pointwise supporting-line representation on the closed half-line.

## Main results

* `IsUtilityDualPair.exists_randomPrimalUtilityValue_eq`: at a positive capital with primal value
  above `-∞`, the random primal value is attained if all positive prices have finite dual values.
* `IsUtilityDualPair.randomPrimalOptimiser_ae_eq`, `IsUtilityDualPair.randomDualOptimiser_ae_eq`:
  at a finite value, any two optimisers at the same positive multiplier agree almost everywhere.

## References

* [O. Mostovyi, *Necessary and sufficient conditions in the problem of optimal investment with
  intermediate consumption*][Mostovyi2015IntermediateConsumption], Theorem 3.2.

## Tags

random utility, primal optimiser, Fatou lemma, Komlós theorem, optimal consumption, MSC 91G10
-/

@[expose] public section

namespace MathFinLib

open Filter MeasureTheory Set
open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {U : Ω → ℝ → ℝ}
  {C D : Set (Ω → ℝ)} {x y : ℝ} {g h : Ω → ℝ}

/-- The representation of extended utility by its supporting lines also holds at zero wealth. -/
theorem IsInadaUtility.extendedUtility_eq_iInf_utilityConjugate {u : ℝ → ℝ} (hu : IsInadaUtility u)
    {z : ℝ} (hz : 0 ≤ z) :
    extendedUtility u z = ⨅ p ∈ Ioi (0 : ℝ), (utilityConjugate u p + ((z * p : ℝ) : EReal)) := by
  rcases hz.eq_or_lt with hz | hz
  · subst z
    simp only [zero_mul, EReal.coe_zero, add_zero]
    refine le_antisymm (le_iInf₂ fun p hp ↦ ?_) ?_
    · simpa only [zero_mul, EReal.coe_zero, add_zero] using
        (extendedUtility_le_add (U := u) (x := 0) le_rfl p)
    · rw [extendedUtility, ite_eq_right (lt_irrefl _), ite_eq_left rfl]
      refine le_iInf₂ fun c hc ↦ iInf₂_le_of_le (deriv u c) (hu.deriv_pos hc) ?_
      rw [hu.utilityConjugate_eq (hu.deriv_pos hc), hu.inverseMarginal_deriv hc,
        EReal.coe_le_coe_iff]
      exact sub_le_self _ (mul_nonneg (le_of_lt hc) (hu.deriv_pos hc).le)
  · rw [extendedUtility_of_pos u hz, hu.eq_iInf_utilityConjugate hz]

private theorem shiftedExtendedUtility_le_liminf {u : ℝ → ℝ} (hu : IsInadaUtility u)
    {z B : ℕ → ℝ} {z₀ B₀ : ℝ} (hz : Tendsto z atTop (𝓝 z₀)) (hB : Tendsto B atTop (𝓝 B₀))
    (hz₀ : 0 ≤ z₀) (hzn : ∀ n, 0 ≤ z n) :
    ((B₀ : EReal) - extendedUtility u z₀).toENNReal ≤
      liminf (fun n ↦ ((B n : EReal) - extendedUtility u (z n)).toENNReal) atTop := by
  let L := liminf (fun n ↦ ((B n : EReal) - extendedUtility u (z n)).toENNReal) atTop
  change _ ≤ L
  rcases eq_or_ne L ⊤ with hL | hL
  · rw [hL]
    exact le_top
  have ht : (L : EReal) ≠ ⊤ := by simpa using hL
  rw [← EReal.toENNReal_coe (x := L)]
  apply EReal.toENNReal_le_toENNReal
  refine (EReal.sub_le_iff_le_add (.inr ht) (.inr (EReal.coe_ennreal_ne_bot _))).2 ?_
  rw [add_comm]
  apply (EReal.sub_le_iff_le_add (.inl (EReal.coe_ennreal_ne_bot _)) (.inl ht)).1
  rw [hu.extendedUtility_eq_iInf_utilityConjugate hz₀]
  refine le_iInf₂ fun p hp ↦ ?_
  let a := (utilityConjugate u p).toReal
  have ha : (a : EReal) = utilityConjugate u p := hu.coe_toReal_utilityConjugate hp
  have hlim : Tendsto (fun n ↦ ENNReal.ofReal (B n - (a + z n * p))) atTop
      (𝓝 (ENNReal.ofReal (B₀ - (a + z₀ * p)))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp (hB.sub ((hz.mul_const p).const_add a))
  have hle : ENNReal.ofReal (B₀ - (a + z₀ * p)) ≤ L := hlim.liminf_eq.symm.le.trans
    (liminf_le_liminf (.of_forall fun n ↦ by
      rw [← EReal.real_coe_toENNReal, EReal.coe_sub, EReal.coe_add, ha]
      exact EReal.toENNReal_le_toENNReal
        (EReal.sub_le_sub le_rfl (extendedUtility_le_add (hzn n) p))))
  have hle' : ((B₀ - (a + z₀ * p) : ℝ) : EReal) ≤ (L : EReal) :=
    (le_max_right (0 : EReal) _).trans (by
      rw [← EReal.coe_toENNReal_eq_max, EReal.coe_ennreal_le_coe_ennreal_iff]
      exact hle)
  rw [EReal.coe_sub, EReal.coe_add] at hle'
  rw [← ha]
  apply (EReal.sub_le_iff_le_add (.inl (EReal.coe_ennreal_ne_bot _)) (.inl ht)).2
  rw [add_comm]
  exact (EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))).1 hle'

private theorem erealIntegral_add_integrable {F : Ω → EReal} {B : Ω → ℝ}
    (hF : AEMeasurable F μ) (hB : Integrable B μ) :
    erealIntegral μ (fun ω ↦ F ω + (B ω : EReal)) =
      erealIntegral μ F + ((∫ ω, B ω ∂μ : ℝ) : EReal) := by
  refine le_antisymm ?_ ?_
  · apply (EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))).1
    rw [sub_eq_add_neg, ← EReal.coe_neg, ← integral_neg,
      ← erealIntegral_coe (f := fun ω ↦ -B ω) hB.neg]
    refine (le_erealIntegral_add (hF.add hB.aemeasurable.coe_real_ereal)
      hB.neg.aemeasurable.coe_real_ereal).trans_eq (erealIntegral_congr (.of_forall fun ω ↦ ?_))
    change (F ω + (B ω : EReal)) + ((-B ω : ℝ) : EReal) = F ω
    rw [EReal.coe_neg, ← sub_eq_add_neg, EReal.add_sub_cancel_right]
  · rw [← erealIntegral_coe hB]
    exact le_erealIntegral_add hF hB.aemeasurable.coe_real_ereal

/-- A proper convex combination of two distinct nonnegative rates with finite utilities gives
strictly more than the combination of their utilities, including an endpoint at zero. -/
private theorem eq_of_extendedUtility_le_mix {u : ℝ → ℝ} (hu : IsInadaUtility u)
    {s t a b p q : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hp : (p : EReal) ≤ extendedUtility u s) (hq : (q : EReal) ≤ extendedUtility u t)
    (hmix : extendedUtility u (a * s + b * t) ≤ ((a * p + b * q : ℝ) : EReal)) : s = t := by
  by_contra hst
  let z := a * s + b * t
  have hz : 0 < z := by
    rcases hs.eq_or_lt with h | h
    · exact (show 0 < b * t from mul_pos hb (lt_of_le_of_ne ht (h.trans_ne hst))).trans_le
        (le_add_of_nonneg_left (mul_nonneg ha.le hs))
    · exact (mul_pos ha h).trans_le (le_add_of_nonneg_right (mul_nonneg hb.le ht))
  have hsz : s ≠ z := fun he ↦ hst (mul_left_cancel₀ hb.ne' (by
    dsimp [z] at he
    calc
      b * s = (a + b) * s - a * s := by ring
      _ = b * t := by rw [hab, one_mul]; linarith only [he]))
  let d := deriv u z
  let V := (utilityConjugate u d).toReal
  have hd : 0 < d := hu.deriv_pos hz
  have hV : (V : EReal) = utilityConjugate u d := hu.coe_toReal_utilityConjugate hd
  have hline (c : ℝ) (hc : 0 ≤ c) : extendedUtility u c ≤ ((V + c * d : ℝ) : EReal) := by
    rw [EReal.coe_add, hV]
    exact extendedUtility_le_add hc d
  have hzm : extendedUtility u z = ((V + z * d : ℝ) : EReal) := by
    have hI : inverseMarginal u d = z := hu.inverseMarginal_deriv hz
    rw [EReal.coe_add, hV, hu.utilityConjugate_eq hd, hI, ← EReal.coe_add, sub_add_cancel,
      extendedUtility_of_pos _ hz]
  have hpl : p < V + s * d := EReal.coe_lt_coe_iff.1
    (lt_of_le_of_ne (hp.trans (hline s hs)) fun he ↦
    hsz ((hu.eq_inverseMarginal_of_le hs hd (by rw [← hV, ← EReal.coe_add, ← he]; exact hp)).trans
      (hu.inverseMarginal_deriv hz)))
  have hql := EReal.coe_le_coe_iff.1 (hq.trans (hline t ht))
  have hzl := EReal.coe_le_coe_iff.1 (hzm.symm.le.trans hmix)
  have he : a * (V + s * d) + b * (V + t * d) = V + z * d := by
    dsimp [z]
    linear_combination V * hab
  exact hzl.not_gt ((add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hpl ha)
    (mul_le_mul_of_nonneg_left hql hb.le)).trans_eq he)

private theorem exists_integrable_of_erealIntegral_eq {F : Ω → EReal} {v : EReal}
    (hF : AEMeasurable F μ) (hv₀ : ⊥ < v) (hv₁ : v < ⊤) (he : erealIntegral μ F = v) :
    ∃ φ : Ω → ℝ, Integrable φ μ ∧ F =ᵐ[μ] (fun ω ↦ (φ ω : EReal)) ∧
      ((∫ ω, φ ω ∂μ : ℝ) : EReal) = v := by
  obtain ⟨φ, hφ, heφ⟩ := exists_integrable_of_erealIntegral hF
    (he.symm ▸ hv₀.ne') (he.symm ▸ hv₁.ne)
  exact ⟨φ, hφ, heφ, (erealIntegral_coe hφ).symm.trans ((erealIntegral_congr heφ).symm.trans he)⟩

private theorem ae_eq_coe_of_erealIntegral_eq_of_ae_compare {F : Ω → EReal} {ψ : Ω → ℝ}
    (hF : AEMeasurable F μ) (hψ : Integrable ψ μ)
    (he : erealIntegral μ F = ((∫ ω, ψ ω ∂μ : ℝ) : EReal))
    (hc : (F ≤ᵐ[μ] fun ω ↦ (ψ ω : EReal)) ∨ ((fun ω ↦ (ψ ω : EReal)) ≤ᵐ[μ] F)) :
    F =ᵐ[μ] fun ω ↦ (ψ ω : EReal) := by
  obtain ⟨φ, hφ, heφ, hmean⟩ :=
    exists_integrable_of_erealIntegral_eq hF (EReal.bot_lt_coe _) (EReal.coe_lt_top _) he
  have hm := EReal.coe_eq_coe_iff.1 hmean
  have hφψ : φ =ᵐ[μ] ψ := by
    rcases hc with hc | hc
    · refine (integral_eq_iff_of_ae_le hφ hψ ?_).1 hm
      filter_upwards [hc, heφ] with ω hcω hφω
      exact EReal.coe_le_coe_iff.1 (hφω ▸ hcω)
    · refine ((integral_eq_iff_of_ae_le hψ hφ ?_).1 hm.symm).symm
      filter_upwards [hc, heφ] with ω hcω hφω
      exact EReal.coe_le_coe_iff.1 (hφω ▸ hcω)
  exact heφ.trans (hφψ.fun_comp ((↑) : ℝ → EReal))

namespace IsUtilityDualPair

variable (hCD : IsUtilityDualPair μ C D) (hU : IsRandomInadaUtility U)
include hCD hU

private theorem convex_randomPrimal_superlevel (hx : 0 < x)
    (hu : randomPrimalUtilityValue μ U C x < ⊤) (r : ℝ) :
    Convex ℝ {g ∈ C | (r : EReal) ≤ erealIntegral μ (fun ω ↦ extendedUtility (U ω) (x * g ω))} := by
  intro f hf k hk a b ha hb hab
  rcases ha.eq_or_lt with rfl | ha
  · simpa [show b = 1 by simpa using hab] using hk
  rcases hb.eq_or_lt with rfl | hb
  · simpa [show a = 1 by simpa using hab] using hf
  have hrep {g : Ω → ℝ} (hg : g ∈ C)
      (hr : (r : EReal) ≤ erealIntegral μ (fun ω ↦ extendedUtility (U ω) (x * g ω))) :=
    exists_integrable_of_erealIntegral
      (hU.aemeasurable_extendedUtility ((hCD.left_subset hg).1.const_mul x))
      ((EReal.bot_lt_coe r).trans_le hr).ne'
      ((le_iSup₂_of_le g hg le_rfl).trans_lt hu).ne
  obtain ⟨φ, hφ, heφ⟩ := hrep hf.1 hf.2
  obtain ⟨ψ, hψ, heψ⟩ := hrep hk.1 hk.2
  have hrφ : r ≤ ∫ ω, φ ω ∂μ := by
    rw [← EReal.coe_le_coe_iff, ← erealIntegral_coe hφ, ← erealIntegral_congr heφ]
    exact hf.2
  have hrψ : r ≤ ∫ ω, ψ ω ∂μ := by
    rw [← EReal.coe_le_coe_iff, ← erealIntegral_coe hψ, ← erealIntegral_congr heψ]
    exact hk.2
  refine ⟨hCD.isConvexSolidClosed_left.convex hf.1 hk.1 ha.le hb.le hab, ?_⟩
  calc
    (r : EReal) ≤ erealIntegral μ (fun ω ↦ ((a * φ ω + b * ψ ω : ℝ) : EReal)) := by
      rw [erealIntegral_coe (f := fun ω ↦ a * φ ω + b * ψ ω)
          ((hφ.const_mul a).add (hψ.const_mul b)), EReal.coe_le_coe_iff,
        integral_add (hφ.const_mul a) (hψ.const_mul b), integral_const_mul, integral_const_mul]
      exact (show r = a * r + b * r by rw [← add_mul, hab, one_mul]).le.trans
        (add_le_add (mul_le_mul_of_nonneg_left hrφ ha.le) (mul_le_mul_of_nonneg_left hrψ hb.le))
    _ ≤ erealIntegral μ (fun ω ↦ extendedUtility (U ω) (x * (a • f + b • k) ω)) := by
      refine erealIntegral_mono ?_
      filter_upwards [(hCD.left_subset hf.1).2, (hCD.left_subset hk.1).2, heφ, heψ]
        with ω hf₀ hk₀ h₁ h₂
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, mul_left_comm x]
      exact (hU.inada ω).le_extendedUtility_add (mul_nonneg hx.le hf₀) (mul_nonneg hx.le hk₀)
        ha hb hab h₁.ge h₂.ge

private theorem le_randomPrimal_of_tendsto (hx : 0 < x)
    (hu : ⊥ < randomPrimalUtilityValue μ U C x)
    (hv : ∀ y > 0, randomDualUtilityValue μ U D y < ⊤)
    {H : ℕ → Ω → ℝ} {W : Ω → ℝ} (hH : ∀ n, H n ∈ C) (hW : W ∈ C)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ H n ω) atTop (𝓝 (W ω)))
    {b : ℕ → ℝ} {l : ℝ} (hb : Tendsto b atTop (𝓝 l))
    (hle : ∀ n, (b n : EReal) ≤ erealIntegral μ (fun ω ↦ extendedUtility (U ω) (x * H n ω))) :
    (l : EReal) ≤ erealIntegral μ (fun ω ↦ extendedUtility (U ω) (x * W ω)) := by
  by_contra! hn
  obtain ⟨r, hrU, hrl⟩ := EReal.lt_iff_exists_real_btwn.1 hn
  let ε := l - r
  let y := ε / x
  have hy : 0 < y := div_pos (sub_pos.mpr (EReal.coe_lt_coe_iff.1 hrl)) hx
  have hxy : x * y = ε := by rw [mul_comm]; exact div_mul_cancel₀ _ hx.ne'
  have hv' := hv y hy
  unfold randomDualUtilityValue at hv'
  obtain ⟨h, hlt⟩ := iInf_lt_iff.1 hv'
  obtain ⟨hh, hlt⟩ := iInf_lt_iff.1 hlt
  have hV := (hCD.bot_lt_randomDualUtilityValue hU hx hy hu).trans_le (iInf₂_le h hh)
  obtain ⟨A, hAi, hA⟩ := exists_integrable_of_erealIntegral
    (hU.aemeasurable_utilityConjugate ((hCD.right_subset hh).1.const_mul y)) hV.ne' hlt.ne
  let K (g : Ω → ℝ) (ω : Ω) := (x * y) * (g ω * h ω)
  let B (g : Ω → ℝ) (ω : Ω) := A ω + K g ω
  let P (g : Ω → ℝ) (ω : Ω) := extendedUtility (U ω) (x * g ω)
  let F (g : Ω → ℝ) (ω : Ω) := (B g ω : EReal) - P g ω
  have hBi (g : Ω → ℝ) (hg : g ∈ C) : Integrable (B g) μ :=
    hAi.add ((hCD.integrable_mul hg hh).const_mul (x * y))
  have hP (g : Ω → ℝ) (hg : g ∈ C) : AEMeasurable (P g) μ :=
    hU.aemeasurable_extendedUtility ((hCD.left_subset hg).1.const_mul x)
  have hPB (g : Ω → ℝ) (hg : g ∈ C) : P g ≤ᵐ[μ] fun ω ↦ (B g ω : EReal) := by
    filter_upwards [(hCD.left_subset hg).2, hA] with ω hg₀ hAω
    have hle := extendedUtility_le_add (mul_nonneg hx.le hg₀) (y * h ω) (U := U ω)
    have he : (x * g ω) * (y * h ω) = K g ω := by dsimp [K]; ring
    rwa [he, hAω, ← EReal.coe_add] at hle
  have hF₀ (g : Ω → ℝ) (hg : g ∈ C) : 0 ≤ᵐ[μ] F g := by
    filter_upwards [hPB g hg] with ω hω
    change (0 : EReal) ≤ (B g ω : EReal) - P g ω
    apply (EReal.le_sub_iff_add_le (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))).2
    simpa only [zero_add] using hω
  have hm (g : Ω → ℝ) (hg : g ∈ C) : AEMeasurable (F g) μ := by
    have hm' : AEMeasurable (fun ω ↦ (B g ω : EReal) + -P g ω) μ :=
      (hBi g hg).aemeasurable.coe_real_ereal.add (hP g hg).neg
    simpa only [F, sub_eq_add_neg] using hm'
  have hJF (g : Ω → ℝ) (hg : g ∈ C) : erealIntegral μ (F g) =
      ((∫ ω, B g ω ∂μ : ℝ) : EReal) - erealIntegral μ (P g) := by
    have hpos : (∫⁻ ω, (P g ω).toENNReal ∂μ) ≠ ∞ :=
      ne_top_of_le_ne_top (hBi g hg).lintegral_lt_top.ne (lintegral_mono_ae
        ((hPB g hg).mono fun _ hω ↦ EReal.toENNReal_le_toENNReal hω))
    calc
      erealIntegral μ (F g) = erealIntegral μ (fun ω ↦ -P g ω + (B g ω : EReal)) :=
        erealIntegral_congr (.of_forall fun ω ↦ by simp only [F, sub_eq_add_neg, add_comm])
      _ = erealIntegral μ (fun ω ↦ -P g ω) + ((∫ ω, B g ω ∂μ : ℝ) : EReal) :=
        erealIntegral_add_integrable (hP g hg).neg (hBi g hg)
      _ = _ := by rw [erealIntegral_neg hpos, sub_eq_add_neg, add_comm]
  have hJF' (g : Ω → ℝ) (hg : g ∈ C) : erealIntegral μ (F g) =
      ((∫⁻ ω, (F g ω).toENNReal ∂μ) : EReal) := by
    unfold erealIntegral
    have he : (fun ω ↦ (-F g ω).toENNReal) =ᵐ[μ] 0 := (hF₀ g hg).mono
      fun ω hω ↦ EReal.toENNReal_of_nonpos (EReal.neg_le_zero.2 hω)
    simp only [lintegral_congr_ae he, Pi.zero_apply, lintegral_zero,
      EReal.coe_ennreal_zero, sub_zero]
  have hK (g : Ω → ℝ) (hg : g ∈ C) : (∫ ω, K g ω ∂μ) ≤ x * y := by
    rw [show (∫ ω, K g ω ∂μ) = (x * y) * ∫ ω, g ω * h ω ∂μ from integral_const_mul ..]
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (hCD.integral_mul_le_one hg hh) (mul_pos hx hy).le
  have hBval (g : Ω → ℝ) (hg : g ∈ C) : (∫ ω, B g ω ∂μ) = (∫ ω, A ω ∂μ) + ∫ ω, K g ω ∂μ :=
    integral_add hAi ((hCD.integrable_mul hg hh).const_mul _)
  have hbound (n : ℕ) : erealIntegral μ (F (H n)) ≤ ((∫ ω, A ω ∂μ) + x * y - b n : ℝ) := by
    rw [hJF _ (hH n), EReal.coe_sub, hBval _ (hH n)]
    exact EReal.sub_le_sub (EReal.coe_le_coe_iff.2 (add_le_add_right (hK _ (hH n)) _)) (hle n)
  have hb₀ (n : ℕ) : 0 ≤ (∫ ω, A ω ∂μ) + x * y - b n := EReal.coe_nonneg.1
    ((erealIntegral_nonneg (hF₀ _ (hH n))).trans (hbound n))
  have hbl := hb.const_sub ((∫ ω, A ω ∂μ) + x * y)
  have hl₀ := ge_of_tendsto' hbl hb₀
  have hFatou : (∫⁻ ω, (F W ω).toENNReal ∂μ) ≤ ENNReal.ofReal ((∫ ω, A ω ∂μ) + x * y - l) := by
    calc
      (∫⁻ ω, (F W ω).toENNReal ∂μ) ≤
          (∫⁻ ω, liminf (fun n ↦ (F (H n) ω).toENNReal) atTop ∂μ) := by
        refine lintegral_mono_ae ?_
        filter_upwards [hlim, (hCD.left_subset hW).2,
          ae_all_iff.2 fun n ↦ (hCD.left_subset (hH n)).2]
          with ω hw hw₀ hn₀
        exact shiftedExtendedUtility_le_liminf (hU.inada ω) (hw.const_mul x)
          (((hw.mul_const (h ω)).const_mul (x * y)).const_add (A ω))
          (mul_nonneg hx.le hw₀) (fun n ↦ mul_nonneg hx.le (hn₀ n))
      _ ≤ liminf (fun n ↦ ∫⁻ ω, (F (H n) ω).toENNReal ∂μ) atTop :=
        lintegral_liminf_le' fun n ↦ (hm _ (hH n)).ereal_toENNReal
      _ ≤ liminf (fun n ↦ ENNReal.ofReal ((∫ ω, A ω ∂μ) + x * y - b n)) atTop := by
        refine liminf_le_liminf (.of_forall fun n ↦ ?_)
        simpa only [hJF' _ (hH n), EReal.toENNReal_coe, EReal.real_coe_toENNReal] using
          EReal.toENNReal_le_toENNReal (hbound n)
      _ = _ := ((ENNReal.continuous_ofReal.tendsto _).comp hbl).liminf_eq
  have hUpper : erealIntegral μ (F W) ≤ ((∫ ω, A ω ∂μ) + x * y - l : ℝ) := by
    rw [hJF' _ hW, ← max_eq_left hl₀, ← EReal.coe_ennreal_ofReal,
      EReal.coe_ennreal_le_coe_ennreal_iff]
    exact hFatou
  have hLower : ((∫ ω, A ω ∂μ : ℝ) : EReal) - erealIntegral μ (P W) ≤ erealIntegral μ (F W) := by
    rw [hJF _ hW, hBval _ hW]
    apply EReal.sub_le_sub (EReal.coe_le_coe_iff.2 (le_add_of_nonneg_right ?_)) le_rfl
    refine integral_nonneg_of_ae ?_
    filter_upwards [(hCD.left_subset hW).2, (hCD.right_subset hh).2] with ω hw₀ hh₀
    exact mul_nonneg (mul_pos hx hy).le (mul_nonneg hw₀ hh₀)
  have he : (∫ ω, A ω ∂μ) + x * y - l = (∫ ω, A ω ∂μ) - r := by
    rw [hxy]
    dsimp [ε]
    ring
  have hs := hLower.trans hUpper
  rw [he, EReal.coe_sub, sub_eq_add_neg, sub_eq_add_neg] at hs
  exact hrU.not_ge (EReal.neg_le_neg_iff.1
    ((EReal.addLECancellable_coe _).add_le_add_iff_left.1 hs))

/-- A random primal value above `-∞` at positive capital is attained if every positive price has
finite dual value. This uses the abstract polar budget on a finite measure, not a separating law. -/
theorem exists_randomPrimalUtilityValue_eq [IsFiniteMeasure μ] (hx : 0 < x)
    (hu : ⊥ < randomPrimalUtilityValue μ U C x)
    (hv : ∀ y > 0, randomDualUtilityValue μ U D y < ⊤) :
    ∃ g ∈ C, erealIntegral μ (fun ω ↦ extendedUtility (U ω) (x * g ω)) =
      randomPrimalUtilityValue μ U C x := by
  have hut : randomPrimalUtilityValue μ U C x < ⊤ := by
    refine (hCD.randomPrimalUtilityValue_le_add hU hx one_pos).trans_lt ?_
    rw [lt_top_iff_ne_top, add_comm]
    exact fun h ↦ (hv 1 one_pos).ne (EReal.coe_add_eq_top_iff.1 h)
  let l := (randomPrimalUtilityValue μ U C x).toReal
  have hul : (l : EReal) = randomPrimalUtilityValue μ U C x := EReal.coe_toReal hut.ne hu.ne'
  let b (n : ℕ) := l - 1 / ((n : ℝ) + 1)
  have hex (n : ℕ) : ∃ g ∈ C, (b n : EReal) <
      erealIntegral μ (fun ω ↦ extendedUtility (U ω) (x * g ω)) := by
    have ht : (b n : EReal) < randomPrimalUtilityValue μ U C x := by
      rw [← hul, EReal.coe_lt_coe_iff]
      exact sub_lt_self l (by positivity)
    unfold randomPrimalUtilityValue at ht
    obtain ⟨g, hg⟩ := lt_iSup_iff.1 ht
    obtain ⟨hgC, hlt⟩ := lt_iSup_iff.1 hg
    exact ⟨g, hgC, hlt⟩
  choose f hfC hfB using hex
  have hbdd : BoundedInMeasure μ C := by
    obtain ⟨h, hh, hpos⟩ := hCD.exists_pos
    exact boundedInMeasure_of_pos_mem_polarL0 hCD.left_subset (hCD.right ▸ hh) hpos
  obtain ⟨H, W, hWC, hH, hlim⟩ := hCD.isConvexSolidClosed_left.exists_convexHull_tendsto_ae hbdd hfC
  have hHB (n : ℕ) : H n ∈ C ∧
      (b n : EReal) ≤ erealIntegral μ (fun ω ↦ extendedUtility (U ω) (x * H n ω)) :=
    convexHull_min (t := {g ∈ C | (b n : EReal) ≤
        erealIntegral μ (fun ω ↦ extendedUtility (U ω) (x * g ω))})
      (range_subset_iff.2 fun m ↦ ⟨hfC (n + m),
        (EReal.coe_le_coe_iff.2
          (sub_le_sub_left (Nat.one_div_le_one_div (Nat.le_add_right n m)) l)).trans
          (hfB (n + m)).le⟩)
      (hCD.convex_randomPrimal_superlevel hU hx hut (b n)) (hH n)
  have hb : Tendsto b atTop (𝓝 l) := by
    simpa only [sub_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub l
  exact ⟨W, hWC, (le_iSup₂_of_le W hWC le_rfl).antisymm
    (hul ▸ hCD.le_randomPrimal_of_tendsto hU hx hu hv (fun n ↦ (hHB n).1) hWC hlim hb
      (fun n ↦ (hHB n).2))⟩

/-- Any two primal optimisers at the same positive capital and finite value are almost everywhere
equal. The equality test includes zero consumption. -/
theorem randomPrimalOptimiser_ae_eq (hx : 0 < x)
    (hu₀ : ⊥ < randomPrimalUtilityValue μ U C x) (hu₁ : randomPrimalUtilityValue μ U C x < ⊤)
    {f g : Ω → ℝ} (hf : f ∈ C) (hg : g ∈ C)
    (hfopt : erealIntegral μ (fun ω ↦ extendedUtility (U ω) (x * f ω)) =
      randomPrimalUtilityValue μ U C x)
    (hgopt : erealIntegral μ (fun ω ↦ extendedUtility (U ω) (x * g ω)) =
      randomPrimalUtilityValue μ U C x) : f =ᵐ[μ] g := by
  let w : Ω → ℝ := (1 / 2 : ℝ) • f + (1 / 2 : ℝ) • g
  let P (g : Ω → ℝ) (ω : Ω) := extendedUtility (U ω) (x * g ω)
  have hP (g : Ω → ℝ) (hg : g ∈ C) : AEMeasurable (P g) μ :=
    hU.aemeasurable_extendedUtility ((hCD.left_subset hg).1.const_mul x)
  obtain ⟨φ, hφ, heφ, hφv⟩ := exists_integrable_of_erealIntegral_eq (hP f hf) hu₀ hu₁ hfopt
  obtain ⟨ψ, hψ, heψ, hψv⟩ := exists_integrable_of_erealIntegral_eq (hP g hg) hu₀ hu₁ hgopt
  let R (ω : Ω) : ℝ := (1 / 2 : ℝ) * φ ω + (1 / 2 : ℝ) * ψ ω
  have hRi : Integrable R μ := (hφ.const_mul _).add (hψ.const_mul _)
  have hRv : ((∫ ω, R ω ∂μ : ℝ) : EReal) = randomPrimalUtilityValue μ U C x := by
    simp only [R, ← hφv, EReal.coe_eq_coe_iff]
    rw [integral_add (hφ.const_mul _) (hψ.const_mul _), integral_const_mul, integral_const_mul,
      EReal.coe_eq_coe_iff.1 (hψv.trans hφv.symm), ← add_mul]
    norm_num
  have hw : w ∈ C :=
    hCD.isConvexSolidClosed_left.convex hf hg (by norm_num) (by norm_num) (by norm_num)
  have hRP : (fun ω ↦ (R ω : EReal)) ≤ᵐ[μ] P w := by
    filter_upwards [(hCD.left_subset hf).2, (hCD.left_subset hg).2, heφ, heψ]
      with ω hf₀ hg₀ hφω hψω
    change (R ω : EReal) ≤ extendedUtility (U ω) (x * ((1 / 2 : ℝ) • f + (1 / 2 : ℝ) • g) ω)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, mul_left_comm x]
    exact (hU.inada ω).le_extendedUtility_add (mul_nonneg hx.le hf₀) (mul_nonneg hx.le hg₀)
      (by norm_num) (by norm_num) (by norm_num) hφω.ge hψω.ge
  have hwv : erealIntegral μ (P w) = randomPrimalUtilityValue μ U C x :=
    (le_iSup₂_of_le w hw le_rfl).antisymm (hRv.symm.le.trans
      ((erealIntegral_coe hRi).symm.le.trans (erealIntegral_mono hRP)))
  have hew := ae_eq_coe_of_erealIntegral_eq_of_ae_compare (hP w hw) hRi
    (hwv.trans hRv.symm) (Or.inr hRP)
  filter_upwards [(hCD.left_subset hf).2, (hCD.left_subset hg).2, heφ, heψ, hew]
    with ω hf₀ hg₀ hφω hψω hwω
  apply mul_left_cancel₀ hx.ne'
  apply eq_of_extendedUtility_le_mix (hU.inada ω) (mul_nonneg hx.le hf₀) (mul_nonneg hx.le hg₀)
    (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num) hφω.ge hψω.ge
  simpa only [P, w, R, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, mul_left_comm x]
    using hwω.le

/-- Any two dual optimisers at the same positive price and finite value are almost everywhere
equal. This does not require a separate positivity result for the dual optimisers. -/
theorem randomDualOptimiser_ae_eq (hy : 0 < y)
    (hv₀ : ⊥ < randomDualUtilityValue μ U D y) (hv₁ : randomDualUtilityValue μ U D y < ⊤)
    {f h : Ω → ℝ} (hf : f ∈ D) (hh : h ∈ D)
    (hfopt : erealIntegral μ (fun ω ↦ utilityConjugate (U ω) (y * f ω)) =
      randomDualUtilityValue μ U D y)
    (hhopt : erealIntegral μ (fun ω ↦ utilityConjugate (U ω) (y * h ω)) =
      randomDualUtilityValue μ U D y) : f =ᵐ[μ] h := by
  let w : Ω → ℝ := (1 / 2 : ℝ) • f + (1 / 2 : ℝ) • h
  let Q (h : Ω → ℝ) (ω : Ω) := utilityConjugate (U ω) (y * h ω)
  have hQ (h : Ω → ℝ) (hh : h ∈ D) : AEMeasurable (Q h) μ :=
    hU.aemeasurable_utilityConjugate ((hCD.right_subset hh).1.const_mul y)
  obtain ⟨φ, hφ, heφ, hφv⟩ := exists_integrable_of_erealIntegral_eq (hQ f hf) hv₀ hv₁ hfopt
  obtain ⟨ψ, hψ, heψ, hψv⟩ := exists_integrable_of_erealIntegral_eq (hQ h hh) hv₀ hv₁ hhopt
  let R (ω : Ω) : ℝ := (1 / 2 : ℝ) * φ ω + (1 / 2 : ℝ) * ψ ω
  have hRi : Integrable R μ := (hφ.const_mul _).add (hψ.const_mul _)
  have hRv : ((∫ ω, R ω ∂μ : ℝ) : EReal) = randomDualUtilityValue μ U D y := by
    simp only [R, ← hφv, EReal.coe_eq_coe_iff]
    rw [integral_add (hφ.const_mul _) (hψ.const_mul _), integral_const_mul, integral_const_mul,
      EReal.coe_eq_coe_iff.1 (hψv.trans hφv.symm), ← add_mul]
    norm_num
  have hw : w ∈ D :=
    hCD.isConvexSolidClosed_right.convex hf hh (by norm_num) (by norm_num) (by norm_num)
  have hQR : Q w ≤ᵐ[μ] fun ω ↦ (R ω : EReal) := by
    filter_upwards [heφ, heψ] with ω hφω hψω
    change utilityConjugate (U ω) (y * ((1 / 2 : ℝ) • f + (1 / 2 : ℝ) • h) ω) ≤ (R ω : EReal)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, mul_left_comm y]
    exact utilityConjugate_add_le (by norm_num) (by norm_num) (by norm_num) hφω.le hψω.le
  have hwv : erealIntegral μ (Q w) = randomDualUtilityValue μ U D y :=
    ((erealIntegral_mono hQR).trans ((erealIntegral_coe hRi).le.trans hRv.le)).antisymm
      (iInf₂_le w hw)
  have hew := ae_eq_coe_of_erealIntegral_eq_of_ae_compare (hQ w hw) hRi
    (hwv.trans hRv.symm) (Or.inl hQR)
  filter_upwards [(hCD.right_subset hf).2, (hCD.right_subset hh).2, heφ, heψ, hew]
    with ω hf₀ hh₀ hφω hψω hwω
  apply mul_left_cancel₀ hy.ne'
  apply (hU.inada ω).eq_of_le_utilityConjugate_add (mul_nonneg hy.le hf₀) (mul_nonneg hy.le hh₀)
    (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num) hφω.le hψω.le
  simpa only [Q, w, R, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, mul_left_comm y]
    using hwω.ge

end IsUtilityDualPair

end MathFinLib
