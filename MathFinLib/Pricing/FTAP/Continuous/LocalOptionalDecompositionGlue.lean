/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Martingales.DoleansMeasure
public import MathFinLib.Probability.Martingales.Semimartingale.VectorIntegralClosed

/-!
# Stitching stopped optional decompositions

Use each new stopped integral only after the previous stop. Its withdrawals between those times
are nonnegative, so the existing cushion suffices at the join even when the decompositions differ.

## Main results

* `exists_vectorIntegral_majorant_of_stoppedDecompositionsOn`: the common stitching proof, with a
  finite or infinite deterministic horizon.
* `exists_vectorIntegral_majorant_of_stoppedDecompositions_halfLine`: one integral on the entire
  half-line, from locally exhausting finite stops.
* `exists_vectorIntegral_majorant_of_stoppedDecompositions`: the finite-horizon specialization.

## References

* [H. N. Chau, A. Cosso, C. Fontana and O. Mostovyi, *Optimal investment with intermediate
  consumption under no unbounded profit with bounded risk*][ChauCossoFontanaMostovyi2017],
  Lemma 3.1.

## Tags

optional decomposition, stochastic integral, localization, consumption, MSC 60G44, MSC 91G10
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

variable {Ω ι : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ} {S : ι → ℝ≥0 → Ω → ℝ}

section AllHorizons

variable {V : ℝ≥0 → Ω → ℝ}

/-- Localizing the comparison to `[0, U]` includes paths that reach `U` exactly in the good set. -/
private theorem emerySup_le_measure_of_eq_zero_off {X : ℝ≥0 → Ω → ℝ} {U : ℝ≥0}
    (E : Set Ω) {ε : ℝ≥0∞} (hε : 0 < ε) (h₀ : ∀ᵐ ω ∂P, X 0 ω = 0)
    (h : ∀ᵐ ω ∂P, ω ∉ E → ∀ t ≤ U, X t ω = 0) : emerySup 𝓕 P U ε X ≤ P E := by
  let XU (t : ℝ≥0) := X (min t U)
  have hcut : emerySup 𝓕 P U ε X ≤ emerySup 𝓕 P U ε XU := by
    refine emerySup_le_iff.2 fun I hI ↦ (measure_mono fun ω hω ↦ ?_).trans
      (measure_le_emerySup XU U ε hI)
    refine (show ε ≤ supUpTo U (simpleInt I X) ω from hω).trans
      (supUpTo_le_iff.2 fun t ht ↦ ?_)
    rw [simpleInt_congr_of_forall_le (X := X) (Y := XU) (ω := ω) I (t := t) fun s hs ↦ by
      change X s ω = X (min s U) ω
      rw [min_eq_left (hs.trans ht)]]
    exact enorm_le_supUpTo (simpleInt I XU) ht ω
  classical
  let ρ (ω : Ω) : WithTop ℝ≥0 := if ω ∈ E then 0 else ⊤
  have hρ : {ω | ρ ω ≤ (U : WithTop ℝ≥0)} = E := by
    ext ω
    change (if ω ∈ E then 0 else ⊤) ≤ (U : WithTop ℝ≥0) ↔ ω ∈ E
    by_cases hω : ω ∈ E
    · rw [ite_eq_left hω]
      exact iff_of_true (WithTop.coe_le_coe.2 zero_le) hω
    · rw [ite_eq_right hω]
      exact iff_of_false (not_le_of_gt (WithTop.coe_lt_top U)) hω
  refine hcut.trans ((emerySup_le_add_of_agree (ρ := ρ) (Z := 0) ?_ U ε).trans_eq ?_)
  · filter_upwards [h₀, h] with ω hω₀ hω t ht
    by_cases hE : ω ∈ E
    · have ht0 : t = 0 := by
        simpa only [ρ, ite_eq_left hE, ← WithTop.coe_zero, WithTop.coe_le_coe, nonpos_iff_eq_zero]
          using ht
      simpa only [XU, ht0, min_eq_left (show (0 : ℝ≥0) ≤ U from zero_le), Pi.zero_apply]
        using hω₀
    · exact hω hE (min t U) (min_le_right _ _)
  · rw [hρ, emerySup_zero 𝓕 P U hε, add_zero]

/-- Increasing finite stops bounded by `T` that almost surely reach each finite `U ≤ T` supply
one canonical integral majorizing `V - V₀` at all finite times through `T`, almost surely. The
stopped decompositions need not agree where they overlap. Taking `T = ⊤` gives the half-line
case. -/
theorem exists_vectorIntegral_majorant_of_stoppedDecompositionsOn
    [IsProbabilityMeasure P] [𝓕.IsComplete P] {T : WithTop ℝ≥0} {τ : ℕ → Ω → WithTop ℝ≥0}
    (hτ : ∀ n, IsStoppingTime 𝓕 (τ n)) (hfinite : ∀ n ω, τ n ω ≠ ⊤)
    (hbound : ∀ n ω, τ n ω ≤ T) (hmono : ∀ ω, Monotone (τ · ω))
    (hevent : ∀ U : ℝ≥0, (U : WithTop ℝ≥0) ≤ T →
      ∀ᵐ ω ∂P, ∃ n, (U : WithTop ℝ≥0) ≤ τ n ω)
    (hdec : ∀ n, ∃ H G C, IsVectorIntegral 𝓕 P S H G ∧ IsCadlagIncreasing 𝓕 C ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ T → stoppedProcess V (τ n) t ω =
        V 0 ω + stoppedProcess G (τ n) t ω - C t ω) :
    ∃ H G, IsVectorIntegral 𝓕 P S H G ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ T → V t ω ≤ V 0 ω + G t ω := by
  choose H G C hG hC hdec using hdec
  let B (n : ℕ) := stoppedProcess (G n) (τ n)
  let Y : ℕ → ℝ≥0 → Ω → ℝ := Nat.rec (B 0) fun n prev ↦
    prev + (B (n + 1) - stoppedProcess (B (n + 1)) (τ n))
  have hYsucc (n : ℕ) : Y (n + 1) = Y n + (B (n + 1) - stoppedProcess (B (n + 1)) (τ n)) :=
    rfl
  have hY (n : ℕ) : ∃ K, IsVectorIntegral 𝓕 P S K (Y n) := by
    induction n with
    | zero => exact ⟨_, (hG 0).stoppedProcess (hτ 0)⟩
    | succ n ih =>
      obtain ⟨K, hK⟩ := ih
      have hb := (hG (n + 1)).stoppedProcess (hτ (n + 1))
      have hd := hb.add_smul (hb.stoppedProcess (hτ n)) (-1)
      have hlin : Y (n + 1) = Y n + (1 : ℝ) •
          (B (n + 1) + (-1 : ℝ) • stoppedProcess (B (n + 1)) (τ n)) := by
        simp only [hYsucc n, one_smul, neg_smul, ← sub_eq_add_neg]
      rw [hlin]
      exact ⟨_, hK.add_smul hd 1⟩
  let a (n : ℕ) (ω : Ω) : ℝ≥0 := (τ n ω).untopA
  have ha (n : ℕ) (ω : Ω) : (a n ω : WithTop ℝ≥0) = τ n ω := by
    dsimp only [a]
    cases ht : τ n ω with
    | top => exact (hfinite n ω ht).elim
    | coe _ => rfl
  have haT (n : ℕ) (ω : Ω) : (a n ω : WithTop ℝ≥0) ≤ T := (ha n ω).trans_le (hbound n ω)
  have ham (ω : Ω) : Monotone (a · ω) := fun m n h ↦
    WithTop.coe_le_coe.1 (by rw [ha, ha]; exact hmono ω h)
  have hstop (X : ℝ≥0 → Ω → ℝ) (n : ℕ) (t : ℝ≥0) (ω : Ω) :
      stoppedProcess X (τ n) t ω = X (min t (a n ω)) ω := by
    rw [stoppedProcess, ← ha n ω, ← WithTop.coe_min]
    rfl
  have hstep (n : ℕ) (t : ℝ≥0) (ω : Ω) :
      Y (n + 1) t ω = Y n t ω +
        (G (n + 1) (min t (a (n + 1) ω)) ω - G (n + 1) (min t (a n ω)) ω) := by
    simp only [hYsucc n, Pi.add_apply, Pi.sub_apply, B, hstop, min_assoc,
      min_eq_left (ham ω (Nat.le_succ n))]
  have hfreeze (n : ℕ) (ω : Ω) (t : ℝ≥0) (ht : a n ω ≤ t) :
      Y n t ω = Y n (a n ω) ω := by
    induction n generalizing t with
    | zero =>
      change B 0 t ω = B 0 (a 0 ω) ω
      simp only [B, hstop, min_eq_right ht, min_self]
    | succ n ih =>
      have hle := ham ω (Nat.le_succ n)
      rw [hstep, hstep, min_eq_right ht, min_self, min_eq_right (hle.trans ht), min_eq_right hle,
        ih t (hle.trans ht), ih (a (n + 1) ω) hle]
  -- At the join the new withdrawals are the increment of one increasing process, not a comparison
  -- between the withdrawals (or integrands) of the two decompositions.
  have hmajor : ∀ᵐ ω ∂P, ∀ n (t : ℝ≥0), (t : WithTop ℝ≥0) ≤ T →
      stoppedProcess V (τ n) t ω ≤ V 0 ω + Y n t ω := by
    filter_upwards [ae_all_iff.2 hdec] with ω hω n
    induction n with
    | zero =>
      intro t ht
      have h0 : 0 ≤ C 0 t ω :=
        (hC 0).zero ω ▸ (hC 0).mono ω (zero_le (a := t))
      rw [hω 0 t ht]
      exact sub_le_self _ h0
    | succ n ih =>
      intro t ht
      have hle := ham ω (Nat.le_succ n)
      rcases le_total t (a n ω) with hbefore | hafter
      · rw [hstep, min_eq_left (hbefore.trans hle), min_eq_left hbefore, sub_self, add_zero,
          hstop, min_eq_left (hbefore.trans hle)]
        simpa only [hstop, min_eq_left hbefore] using ih t ht
      · have hold := ih (a n ω) (haT n ω)
        have hprev := hω (n + 1) (a n ω) (haT n ω)
        have hnow := hω (n + 1) t ht
        simp only [hstop, min_self, min_eq_left hle] at hold hprev hnow
        rw [hstep, hfreeze n ω t hafter, min_eq_right hafter, hstop]
        linarith only [hold, hprev, hnow, (hC (n + 1)).mono ω hafter]
  have hstable (ω : Ω) (N : ℕ) (t : ℝ≥0) (ht : min (t : WithTop ℝ≥0) T ≤ τ N ω)
      (k : ℕ) (hk : N ≤ k) : Y k t ω = Y N t ω := by
    have hmin (j : ℕ) (hj : N ≤ j) : min t (a j ω) = min t (a N ω) := by
      apply WithTop.coe_injective
      rw [WithTop.coe_min, WithTop.coe_min, ha j ω, ha N ω]
      exact le_antisymm
        (le_min (min_le_left _ _) ((min_le_min_left _ (hbound j ω)).trans ht))
        (min_le_min_left _ (hmono ω hj))
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      rw [hstep, hmin (k + 1) (hk.trans (Nat.le_succ k)), hmin k hk, sub_self, add_zero, ih]
  let cap (U : ℝ≥0) := (min (U : WithTop ℝ≥0) T).untopA
  have hcap (U : ℝ≥0) : (cap U : WithTop ℝ≥0) = min (U : WithTop ℝ≥0) T :=
    coe_untopA_min U T
  have hcapT (U : ℝ≥0) : (cap U : WithTop ℝ≥0) ≤ T := (hcap U).trans_le (min_le_right _ _)
  -- Each seminorm sees only this horizon. When `T = ⊤`, this is exactly `{τ n < U}`.
  let E (U : ℝ≥0) (n : ℕ) : Set Ω := {ω | τ n ω < (cap U : WithTop ℝ≥0)}
  have hE (U : ℝ≥0) : Tendsto (P ∘ E U) atTop (𝓝 0) := by
    have hnull : P (⋂ n, E U n) = 0 := measure_eq_zero_iff_ae_notMem.2
      ((hevent (cap U) (hcapT U)).mono fun _ ⟨n, hn⟩ h ↦ hn.not_gt (mem_iInter.1 h n))
    simpa only [hnull] using tendsto_measure_iInter_atTop (μ := P) (s := E U)
      (fun n ↦ ((𝓕.le (cap U)) _ ((hτ n).measurableSet_lt (cap U))).nullMeasurableSet)
      (fun _ _ h ω hω ↦ (hmono ω h).trans_lt hω) ⟨0, measure_ne_top _ _⟩
  obtain ⟨K, Z, hZ, hlim⟩ := exists_isVectorIntegral_tendstoEmery_of_cauchy hY fun U ε hε ↦ by
    obtain ⟨N, hN⟩ := ((hE U).eventually (ge_mem_nhds hε)).exists
    refine ⟨N, fun m hm n hn ↦ (emerySup_le_measure_of_eq_zero_off (𝓕 := 𝓕)
      (U := U) (X := Y m - Y n) (E U N) hε ?_ ?_).trans hN⟩
    · filter_upwards [(hY m).choose_spec.zero_ae_eq, (hY n).choose_spec.zero_ae_eq] with ω hm0 hn0
      simp only [Pi.sub_apply, hm0, hn0, sub_self]
    · exact .of_forall fun ω hω t ht ↦ by
        have hgood : (cap U : WithTop ℝ≥0) ≤ τ N ω := le_of_not_gt hω
        have htN : min (t : WithTop ℝ≥0) T ≤ τ N ω :=
          ((min_le_min_right T (WithTop.coe_le_coe.2 ht)).trans_eq (hcap U).symm).trans hgood
        simp only [Pi.sub_apply, hstable ω N t htN m hm, hstable ω N t htN n hn, sub_self]
  obtain ⟨φ, hφ, hφlim⟩ := hlim.tendstoUcp.exists_subseq_ae_tendsto
  have hreach : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ T →
      ∀ᶠ n in atTop, (t : WithTop ℝ≥0) ≤ τ n ω := by
    filter_upwards [ae_all_iff.2 fun k : ℕ ↦ hevent (cap (k : ℝ≥0)) (hcapT (k : ℝ≥0))]
      with ω hω t ht
    obtain ⟨k, hk⟩ := exists_nat_ge t
    obtain ⟨N, hN⟩ := hω k
    refine eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩
    exact ((le_min (WithTop.coe_le_coe.2 hk) ht).trans_eq (hcap (k : ℝ≥0)).symm).trans
      (hN.trans (hmono ω hn))
  refine ⟨K, Z, hZ, ?_⟩
  filter_upwards [hmajor, hreach, hφlim] with ω hmajor hreach hpoint t ht
  refine ge_of_tendsto (tendsto_const_nhds.add (hpoint t)) ?_
  filter_upwards [hφ.eventually (hreach t ht)] with k hk
  simpa only [stoppedProcess_eq_of_le (u := V) (τ := τ (φ k)) hk] using hmajor (φ k) t ht

/-- Locally exhausting finite stops supply one canonical integral majorizing `V - V₀` almost surely
at every finite time simultaneously. The input stopped decompositions need not agree. -/
theorem exists_vectorIntegral_majorant_of_stoppedDecompositions_halfLine
    [IsProbabilityMeasure P] [𝓕.IsComplete P] {τ : ℕ → Ω → WithTop ℝ≥0}
    (hτ : ∀ n, IsStoppingTime 𝓕 (τ n)) (hfinite : ∀ n ω, τ n ω ≠ ⊤)
    (hmono : ∀ ω, Monotone (τ · ω))
    (hevent : ∀ U : ℝ≥0, ∀ᵐ ω ∂P, ∀ᶠ n in atTop, (U : WithTop ℝ≥0) ≤ τ n ω)
    (hdec : ∀ n, ∃ H G C, IsVectorIntegral 𝓕 P S H G ∧ IsCadlagIncreasing 𝓕 C ∧
      ∀ᵐ ω ∂P, ∀ t, stoppedProcess V (τ n) t ω =
        V 0 ω + stoppedProcess G (τ n) t ω - C t ω) :
    ∃ H G, IsVectorIntegral 𝓕 P S H G ∧ ∀ᵐ ω ∂P, ∀ t, V t ω ≤ V 0 ω + G t ω := by
  obtain ⟨H, G, hG, h⟩ := exists_vectorIntegral_majorant_of_stoppedDecompositionsOn
    (S := S) (V := V) (T := ⊤) hτ hfinite (fun _ _ ↦ le_top) hmono
    (fun U _ ↦ (hevent U).mono fun _ hw ↦ hw.exists) (fun n ↦ by
      obtain ⟨H, G, C, hG, hC, h⟩ := hdec n
      exact ⟨H, G, C, hG, hC, h.mono fun ω hw t _ ↦ hw t⟩)
  exact ⟨H, G, hG, h.mono fun ω hw t ↦ hw t le_top⟩

end AllHorizons

variable {T : ℝ≥0} {V : ℝ≥0 → Ω → ℝ}

/-- Stopped optional decompositions along increasing stops that eventually reach `T` almost surely
supply a single canonical integral dominating `V - V₀` on `[0, T]`. The stopped decompositions need
not agree on their overlapping intervals. -/
theorem exists_vectorIntegral_majorant_of_stoppedDecompositions
    [IsProbabilityMeasure P] [𝓕.IsComplete P] {τ : ℕ → Ω → WithTop ℝ≥0}
    (hτ : ∀ n, IsStoppingTime 𝓕 (τ n)) (hbound : ∀ n ω, τ n ω ≤ T)
    (hmono : ∀ ω, Monotone (τ · ω)) (hevent : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, τ n ω = T)
    (hdec : ∀ n, ∃ H G C, IsVectorIntegral 𝓕 P S H G ∧ IsCadlagIncreasing 𝓕 C ∧
      ∀ᵐ ω ∂P, ∀ t ≤ T, stoppedProcess V (τ n) t ω =
        V 0 ω + stoppedProcess G (τ n) t ω - C t ω) :
    ∃ H G, IsVectorIntegral 𝓕 P S H G ∧ ∀ᵐ ω ∂P, ∀ t ≤ T, V t ω ≤ V 0 ω + G t ω := by
  obtain ⟨H, G, hG, h⟩ := exists_vectorIntegral_majorant_of_stoppedDecompositionsOn
    (S := S) (V := V) (T := (T : WithTop ℝ≥0)) hτ
    (fun n ω ↦ ((hbound n ω).trans_lt (WithTop.coe_lt_top T)).ne) hbound hmono
    (fun _ hu ↦ hevent.mono fun _ hw ↦
      let ⟨n, hn⟩ := hw.exists
      ⟨n, hu.trans_eq hn.symm⟩) (fun n ↦ by
        obtain ⟨H, G, C, hG, hC, h⟩ := hdec n
        exact ⟨H, G, C, hG, hC, h.mono fun ω hw t ht ↦ hw t (WithTop.coe_le_coe.1 ht)⟩)
  exact ⟨H, G, hG, h.mono fun ω hw t ht ↦ hw t (WithTop.coe_le_coe.2 ht)⟩

end MathFinLib
