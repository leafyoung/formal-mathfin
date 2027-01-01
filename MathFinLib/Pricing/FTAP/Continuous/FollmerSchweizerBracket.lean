/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Analysis.Pythagoras
public import MathFinLib.Probability.Martingales.Semimartingale.PredictableBracketIntegral

/-!
# The bracket estimate for the Föllmer–Schweizer drift

For a candidate martingale gain `Y = H · M` and a trade-risk martingale `L`, the structure
condition identifies the price drift in coordinate `i` with `⟨Mᵢ, L⟩`. The gain from integrating
`H` against that drift is therefore `⟨Y, L⟩`. Only scalar brackets are needed, even when the
traded martingale has several coordinates.

## Main results

* `IsPredictableBracket.ae_sq_increment_le`: the pathwise squared cross-bracket increment is
  bounded by the product of the two self-bracket increments, on a single conull set for all pairs.
* `IsVectorIntegral.isDriftIntegral_and_ae_sq_increment_le`: the drift identification and estimate
  for a vector martingale gain.
* `IsPredictableBracket.memLp_stoppedValue_sub_and_integral_sq_le`: on a bounded stopping slice,
  a cap on the trade-risk bracket increment controls the mean square drift increment by the
  expected candidate bracket increment.
* `IsPredictableBracket.integrable_self_of_isSquareIntegrable`: integrability of the self-bracket.
* `IsPredictableBracket.memLp_driftIncrement_and_integral_sq_le`: for a square-integrable
  candidate gain from zero, the bound is in terms of the mean square martingale increment.

## References

* [H. Föllmer and M. Schweizer, *Hedging of Contingent Claims*][FollmerSchweizer1991].
* [H. Kunita and S. Watanabe, *On square integrable martingales*][KunitaWatanabe1967].

## Tags

Föllmer–Schweizer decomposition, drift gain, predictable bracket, MSC 91G20, MSC 60G05
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsComplete P] [𝓕.IsRightContinuous]
  {Y L A B D : ℝ≥0 → Ω → ℝ}

/-- The scalar Kunita–Watanabe bound for bracket increments, simultaneously for all pairs of
finite times. The proof tests the self-bracket of `Y + a • L` on a common conull set for rational
`a`, then takes the discriminant of the resulting nonnegative quadratic. -/
theorem IsPredictableBracket.ae_sq_increment_le
    (hB : IsPredictableBracket 𝓕 P Y L B) (hA : IsPredictableBracket 𝓕 P Y Y A)
    (hD : IsPredictableBracket 𝓕 P L L D)
    (hY : IsLocalMartingale Y 𝓕 P) (hYa : StronglyAdapted 𝓕 Y) (hYc : ∀ ω, IsCadlag (Y · ω))
    (hL : IsLocalMartingale L 𝓕 P) (hLa : StronglyAdapted 𝓕 L) (hLc : ∀ ω, IsCadlag (L · ω)) :
    ∀ᵐ ω ∂P, ∀ s t, (B t ω - B s ω) ^ 2 ≤ (A t ω - A s ω) * (D t ω - D s ω) := by
  have hmono (a : ℝ) : ∀ᵐ ω ∂P, Monotone fun t ↦ A t ω + 2 * a * B t ω + a ^ 2 * D t ω := by
    have h := (hA.add_smul_right hB a).add_smul_left (hB.swap.add_smul_right hD a) a
    have hs := isLocalMartingale_add hY (hL.mul_of_measurable_bot (g := fun _ ↦ a) measurable_const)
    filter_upwards [h.ae_monotone hs (fun t ↦ (hYa t).add ((hLa t).const_smul a))
      fun ω ↦ (hYc ω).add ((hLc ω).const_smul a)] with ω hω
    convert hω using 2 with t
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  filter_upwards [ae_all_iff.2 fun q : ℚ ↦ hmono q] with ω hω
  have hordered (s t : ℝ≥0) (hst : s ≤ t) :
      (B t ω - B s ω) ^ 2 ≤ (A t ω - A s ω) * (D t ω - D s ω) := by
    have hquad (a : ℝ) : 0 ≤ (D t ω - D s ω) * (a * a) +
        (2 * (B t ω - B s ω)) * a + (A t ω - A s ω) := by
      refine Rat.denseRange_cast.induction_on (p := fun a : ℝ ↦ 0 ≤
        (D t ω - D s ω) * (a * a) + (2 * (B t ω - B s ω)) * a + (A t ω - A s ω)) a
        (isClosed_le continuous_const (by fun_prop)) fun q ↦ ?_
      nlinarith only [hω q hst]
    have hdisc := discrim_le_zero hquad
    unfold discrim at hdisc
    nlinarith only [hdisc]
  intro s t
  rcases le_total s t with hst | hts
  · exact hordered s t hst
  · simpa only [← neg_sub (B t ω) (B s ω), ← neg_sub (A t ω) (A s ω),
      ← neg_sub (D t ω) (D s ω), neg_sq, neg_mul_neg] using hordered t s hts

/-- Under the coordinatewise bracket form of the structure condition, `⟨Y,L⟩` is a version of
`H` integrated against the price drift. This version satisfies the scalar increment estimate.
In particular the result applies when `L = λ · M` is a local martingale with these brackets. -/
theorem IsVectorIntegral.isDriftIntegral_and_ae_sq_increment_le
    {ι : Type*} [Fintype ι] {M C : ι → ℝ≥0 → Ω → ℝ} {H : ι → ℝ≥0 × Ω → ℝ}
    (hI : IsVectorIntegral 𝓕 P M H Y) (hC : ∀ i, IsPredictableBracket 𝓕 P (M i) L (C i))
    (hB : IsPredictableBracket 𝓕 P Y L B) (hA : IsPredictableBracket 𝓕 P Y Y A)
    (hD : IsPredictableBracket 𝓕 P L L D)
    (hM : ∀ i, IsLocalMartingale (M i) 𝓕 P) (hY : IsLocalMartingale Y 𝓕 P)
    (hL : IsLocalMartingale L 𝓕 P) (hLa : StronglyAdapted 𝓕 L) (hLc : ∀ ω, IsCadlag (L · ω)) :
    IsVectorIntegral 𝓕 P C H B ∧
      ∀ᵐ ω ∂P, ∀ s t, (B t ω - B s ω) ^ 2 ≤ (A t ω - A s ω) * (D t ω - D s ω) :=
  ⟨IsPredictableBracket.isVectorIntegral hC hB hM (fun i ↦ (hI.integrator i).adapted)
      (fun i ↦ (hI.integrator i).cadlag) hL hLa hLc hI hY,
    hB.ae_sq_increment_le hA hD hY hI.adapted hI.cadlag hL hLa hLc⟩

/-- If `⟨L⟩` grows by at most `c` on the ordered stopping slice `(σ, τ]`, then the drift gain on
that slice belongs to `L²` and its mean square is at most `c` times the expected increment of
`⟨Y⟩`. Integrability of `⟨Y⟩` at the deterministic upper horizon suffices; measurability of the
sampled brackets follows from their adapted càdlàg paths and the stopping-time hypotheses. -/
theorem IsPredictableBracket.memLp_stoppedValue_sub_and_integral_sq_le
    (hB : IsPredictableBracket 𝓕 P Y L B) (hA : IsPredictableBracket 𝓕 P Y Y A)
    (hD : IsPredictableBracket 𝓕 P L L D)
    (hY : IsLocalMartingale Y 𝓕 P) (hYa : StronglyAdapted 𝓕 Y) (hYc : ∀ ω, IsCadlag (Y · ω))
    (hL : IsLocalMartingale L 𝓕 P) (hLa : StronglyAdapted 𝓕 L) (hLc : ∀ ω, IsCadlag (L · ω))
    {σ τ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime 𝓕 σ) (hτ : IsStoppingTime 𝓕 τ)
    {T : ℝ≥0} (hστ : ∀ᵐ ω ∂P, σ ω ≤ τ ω) (hτT : ∀ᵐ ω ∂P, τ ω ≤ T)
    (hAT : Integrable (A T) P) {c : ℝ}
    (hcap : ∀ᵐ ω ∂P, stoppedValue D τ ω - stoppedValue D σ ω ≤ c) :
    MemLp (fun ω ↦ stoppedValue B τ ω - stoppedValue B σ ω) 2 P ∧
      (∫ ω, (stoppedValue B τ ω - stoppedValue B σ ω) ^ 2 ∂P) ≤
        c * ∫ ω, (stoppedValue A τ ω - stoppedValue A σ ω) ∂P := by
  have hm {F : ℝ≥0 → Ω → ℝ} (hF : IsCadlagFiniteVariation 𝓕 F) {ρ : Ω → WithTop ℝ≥0}
      (hρ : IsStoppingTime 𝓕 ρ) : StronglyMeasurable (stoppedValue F ρ) :=
    (stronglyMeasurable_stoppedValue
      (hF.adapted.isStronglyProgressive_of_rightContinuous fun ω ↦ (hF.cadlag ω).isRightContinuous)
      (fun ω ↦ (hF.cadlag ω).isRightContinuous) hρ).mono hρ.measurableSpace_le
  have hmA := ((hm hA.finiteVariation hτ).sub
    (hm hA.finiteVariation hσ)).aestronglyMeasurable (μ := P)
  have hmB := ((hm hB.finiteVariation hτ).sub
    (hm hB.finiteVariation hσ)).aestronglyMeasurable (μ := P)
  have htimes : ∀ᵐ ω ∂P, (σ ω).untopA ≤ (τ ω).untopA ∧ (τ ω).untopA ≤ T := by
    filter_upwards [hστ, hτT] with ω hs ht
    refine ⟨WithTop.untopA_le ?_, WithTop.untopA_le ht⟩
    rwa [WithTop.coe_untopA (ne_top_of_le_ne_top WithTop.coe_ne_top ht)]
  have hmono := hA.ae_monotone hY hYa hYc
  have hiA : Integrable (fun ω ↦ stoppedValue A τ ω - stoppedValue A σ ω) P := by
    refine hAT.mono' hmA ?_
    filter_upwards [hmono, htimes] with ω ha ht
    have hzero := hA.finiteVariation.zero ω
    change ‖A (τ ω).untopA ω - A (σ ω).untopA ω‖ ≤ A T ω
    rw [Real.norm_of_nonneg (sub_nonneg.mpr (ha ht.1))]
    exact (sub_le_self _ (hzero.symm.trans_le (ha zero_le))).trans (ha ht.2)
  have hle : ∀ᵐ ω ∂P, (stoppedValue B τ ω - stoppedValue B σ ω) ^ 2 ≤
      c * (stoppedValue A τ ω - stoppedValue A σ ω) := by
    filter_upwards [hB.ae_sq_increment_le hA hD hY hYa hYc hL hLa hLc,
      hmono, htimes, hcap] with ω hb ha ht hc
    exact (hb (σ ω).untopA (τ ω).untopA).trans
      ((mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr (ha ht.1))).trans_eq (mul_comm _ _))
  have hi := hiA.const_mul c
  have hiB : Integrable (fun ω ↦ (stoppedValue B τ ω - stoppedValue B σ ω) ^ 2) P :=
    hi.mono' (hmB.pow 2) (hle.mono fun ω hw ↦ by
      simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hw)
  exact ⟨(memLp_two_iff_integrable_sq hmB).2 hiB,
    (integral_mono_ae hiB hi hle).trans_eq (integral_const_mul _ _)⟩

/-- The self-bracket of a square-integrable martingale from zero is integrable at every
deterministic horizon, by the scalar bracket isometry. -/
theorem IsPredictableBracket.integrable_self_of_isSquareIntegrable
    (hA : IsPredictableBracket 𝓕 P Y Y A)
    (hY : IsSquareIntegrable Y 𝓕 P) (h0 : ∀ᵐ ω ∂P, Y 0 ω = 0) (T : ℝ≥0) :
    Integrable (A T) P := by
  obtain ⟨A', hA'i, hA'⟩ := exists_isCadlagIncreasing_isPredictableBracket
    hY.isLocallySquareIntegrable hY.martingale.stronglyAdapted hY.cadlag
  have hYl : IsLocalMartingale Y 𝓕 P := .of_prop ⟨hY.martingale, hY.cadlag⟩
  have hsq : IsLocalMartingale (fun t ω ↦ Y t ω ^ 2 - A' t ω) 𝓕 P := by
    refine isLocalMartingale_congr_ae hA'.isLocalMartingale
      (fun t ↦ ((hY.martingale.stronglyAdapted t).pow 2).sub (hA'i.adapted t))
      (fun ω ↦ by
        rw [show (fun t ↦ Y t ω ^ 2 - A' t ω) = (Y · ω) * (Y · ω) - (A' · ω) by
          ext t; simp only [sq, Pi.mul_apply, Pi.sub_apply]]
        exact ((hY.cadlag ω).mul (hY.cadlag ω)).sub (hA'i.cadlag ω)) ?_
    filter_upwards [h0] with ω hw t
    simp [hw, sq]
  have h := lintegral_sq_eq_of_martingale hYl h0 hA'i hsq hY.martingale
    (fun ω ↦ (hY.cadlag ω).isRightContinuous) T
  have hi := hY.memLp_two T
  exact ((lintegral_ofReal_ne_top_iff_integrable
    ((hA'i.adapted T).mono (𝓕.le T)).aestronglyMeasurable (.of_forall (hA'i.nonneg T))).1
      (h.symm.trans_ne ((memLp_two_iff_lintegral hi.aestronglyMeasurable).1 hi))).congr
      ((hA.ae_eq hA').mono fun ω hw ↦ (hw T).symm)

/-- On a bounded stopping slice, the expected self-bracket increment is the mean square
martingale increment. -/
private theorem integral_stoppedValue_selfBracket_sub
    (hA : IsPredictableBracket 𝓕 P Y Y A) (hY : Martingale Y 𝓕 P)
    (hYc : ∀ ω, IsCadlag (Y · ω)) {T : ℝ≥0} (hYT : MemLp (Y T) 2 P) (hAT : Integrable (A T) P)
    {σ τ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime 𝓕 σ) (hτ : IsStoppingTime 𝓕 τ)
    (hστ : ∀ᵐ ω ∂P, σ ω ≤ τ ω) (hτT : ∀ᵐ ω ∂P, τ ω ≤ T) :
    (∫ ω, (stoppedValue A τ ω - stoppedValue A σ ω) ∂P) =
      ∫ ω, (stoppedValue Y τ ω - stoppedValue Y σ ω) ^ 2 ∂P := by
  let K : ℝ≥0 → Ω → ℝ := fun t ω ↦ Y t ω * Y t ω - Y 0 ω * Y 0 ω - A t ω
  have hKa : StronglyAdapted 𝓕 K := fun t ↦
    (((hY.stronglyAdapted t).mul (hY.stronglyAdapted t)).sub
      (((hY.stronglyAdapted 0).mul (hY.stronglyAdapted 0)).mono (𝓕.mono zero_le))).sub
      (hA.finiteVariation.adapted t)
  have hKc (ω : Ω) : IsCadlag (K · ω) :=
    (((hYc ω).mul (hYc ω)).sub .const).sub (hA.finiteVariation.cadlag ω)
  have hYl : IsLocalMartingale Y 𝓕 P := .of_prop ⟨hY, hYc⟩
  have hK : Martingale (fun t ↦ K (min t T)) 𝓕 P := by
    have hl : IsLocalMartingale (fun t ↦ K (min t T)) 𝓕 P := by
      rw [← stoppedProcess_coe_const]
      exact isLocalMartingale_stoppedProcess hA.isLocalMartingale (hKa 0)
        (isStoppingTime_const 𝓕 T)
    let G (ω : Ω) := (supUpTo T Y ω).toReal
    have hG : MemLp G 2 P := memLp_toReal_supUpTo_of_martingale hY hYc hYT
    have hG2 := (memLp_two_iff_integrable_sq hG.aestronglyMeasurable).1 hG
    refine Locally.martingale_of_dominated hl.left
      (fun t ↦ (hKa _).mono (𝓕.mono (min_le_left t T))) fun _ ↦
        ⟨_, (hG2.const_mul 2).add hAT, ?_⟩
    filter_upwards [hA.ae_monotone hYl hY.stronglyAdapted hYc] with ω ha t _
    have hA0 (s : ℝ≥0) : 0 ≤ A s ω := (hA.finiteVariation.zero ω).symm.trans_le (ha zero_le)
    have hsq (s : ℝ≥0) (hs : s ≤ T) : ‖Y s ω * Y s ω‖ ≤ G ω ^ 2 := by
      rw [← sq, norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_toReal_supUpTo (hYc ω) hs) 2
    change ‖K (min t T) ω‖ ≤ 2 * G ω ^ 2 + A T ω
    calc
      _ ≤ (‖Y (min t T) ω * Y (min t T) ω‖ + ‖Y 0 ω * Y 0 ω‖) + ‖A (min t T) ω‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ (G ω ^ 2 + G ω ^ 2) + A T ω := add_le_add
        (add_le_add (hsq _ (min_le_right t T)) (hsq 0 zero_le))
        (by rw [Real.norm_of_nonneg (hA0 _)]; exact ha (min_le_right t T))
      _ = _ := by ring
  let σ' : Ω → WithTop ℝ≥0 := fun ω ↦ min (σ ω) T
  let τ' : Ω → WithTop ℝ≥0 := fun ω ↦ min (τ ω) T
  have hσ' : IsStoppingTime 𝓕 σ' := hσ.min (isStoppingTime_const 𝓕 T)
  have hτ' : IsStoppingTime 𝓕 τ' := hτ.min (isStoppingTime_const 𝓕 T)
  have heσ : σ' =ᵐ[P] σ := by
    filter_upwards [hστ, hτT] with ω hs ht
    exact min_eq_left (hs.trans ht)
  have heτ : τ' =ᵐ[P] τ := hτT.mono fun _ ht ↦ min_eq_left ht
  have hmean (ρ : Ω → WithTop ℝ≥0) (hρ : IsStoppingTime 𝓕 ρ)
      (hρT : ∀ ω, ρ ω ≤ T) :
      Integrable (stoppedValue A ρ) P ∧
        (∫ ω, stoppedValue A ρ ω ∂P) =
          (∫ ω, (stoppedValue Y ρ ω) ^ 2 ∂P) - ∫ ω, Y 0 ω ^ 2 ∂P := by
    have hk := hK.stoppedValue_ae_eq_condExp_of_le_const'
      (fun ω ↦ ((hKc ω).comp_of_monotone_of_continuous
        (monotone_id.min monotone_const) (continuous_id.min continuous_const)).isRightContinuous)
      hρ hρT
    have eqk : stoppedValue (fun t ↦ K (min t T)) ρ = stoppedValue K ρ := by
      funext ω
      simp only [stoppedValue, min_eq_left (WithTop.untopA_le (hρT ω))]
    rw [eqk] at hk
    have hki := integrable_condExp.congr hk.symm
    have hm : ∫ ω, stoppedValue K ρ ω ∂P = 0 := by
      rw [integral_congr_ae hk, integral_condExp hρ.measurableSpace_le, min_self]
      have h := hK.setIntegral_eq (zero_le (a := T)) MeasurableSet.univ
      simpa [min_self, K, hA.finiteVariation.zero] using h.symm
    have hρY := (hYT.condExp (m := hρ.measurableSpace) one_le_two).ae_eq
      (hY.stoppedValue_ae_eq_condExp_of_le_const' (fun ω ↦ (hYc ω).isRightContinuous) hρ hρT).symm
    have hρ2 := (memLp_two_iff_integrable_sq hρY.aestronglyMeasurable).1 hρY
    have hY0 := (hYT.condExp (m := 𝓕 0) one_le_two).ae_eq (hY.condExp_ae_eq (zero_le (a := T)))
    have h02 := (memLp_two_iff_integrable_sq hY0.aestronglyMeasurable).1 hY0
    have e : stoppedValue A ρ = (fun ω ↦ (stoppedValue Y ρ ω) ^ 2) - (fun ω ↦ Y 0 ω ^ 2) -
        stoppedValue K ρ := by
      funext ω
      simp only [stoppedValue, K, Pi.sub_apply]
      ring
    refine ⟨e.symm ▸ (hρ2.sub h02).sub hki, ?_⟩
    rw [e]
    exact (integral_sub (hρ2.sub h02) hki).trans (by
      simp only [Pi.sub_apply, integral_sub hρ2 h02, hm, sub_zero])
  obtain ⟨hAiσ, hmeanσ⟩ := hmean σ' hσ' (fun _ ↦ min_le_right _ _)
  obtain ⟨hAiτ, hmeanτ⟩ := hmean τ' hτ' (fun _ ↦ min_le_right _ _)
  have hτY := (hYT.condExp (m := hτ'.measurableSpace) one_le_two).ae_eq
    (hY.stoppedValue_ae_eq_condExp_of_le_const' (fun ω ↦ (hYc ω).isRightContinuous)
      hτ' (fun _ ↦ min_le_right _ _)).symm
  have hcond : stoppedValue Y σ' =ᵐ[P] P[stoppedValue Y τ' | hσ'.measurableSpace] := by
    refine Filter.EventuallyEq.trans ?_ (hY.stoppedValue_min_ae_eq_condExp'
      (fun ω ↦ (hYc ω).isRightContinuous) hτ' hσ' (fun _ ↦ min_le_right _ _))
    filter_upwards [hστ] with ω hw
    simp only [stoppedValue, min_eq_right (show σ' ω ≤ τ' ω from min_le_min_right _ hw)]
  have hpy := integral_sq_sub_eq_add_condExp hσ'.measurableSpace_le hτY
    (f := fun _ ↦ 0) stronglyMeasurable_const (memLp_const 0)
  simp only [sub_zero] at hpy
  have horth : (∫ ω, (stoppedValue Y τ' ω) ^ 2 ∂P) =
      (∫ ω, (stoppedValue Y τ' ω - stoppedValue Y σ' ω) ^ 2 ∂P) +
        ∫ ω, (stoppedValue Y σ' ω) ^ 2 ∂P :=
    hpy.trans (congrArg₂ (· + ·)
      (integral_congr_ae (hcond.mono fun ω h ↦
        congrArg (fun x ↦ (stoppedValue Y τ' ω - x) ^ 2) h.symm))
      (integral_congr_ae (hcond.mono fun _ h ↦ congrArg (· ^ 2) h.symm)))
  calc
    _ = ∫ ω, (stoppedValue A τ' ω - stoppedValue A σ' ω) ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [heσ, heτ] with ω hs ht
      simp only [stoppedValue, hs, ht]
    _ = ∫ ω, (stoppedValue Y τ' ω - stoppedValue Y σ' ω) ^ 2 ∂P := by
      rw [integral_sub hAiτ hAiσ, hmeanτ, hmeanσ, horth]
      ring
    _ = _ := by
      refine integral_congr_ae ?_
      filter_upwards [heσ, heτ] with ω hs ht
      simp only [stoppedValue, hs, ht]

/-- On a bounded slice the drift operator has squared `L²` bound `c` relative to the
martingale-increment energy. For `c < 1` this is the small-slice estimate used in the
Föllmer–Schweizer contraction. No fixed point or pricing measure is constructed here. -/
theorem IsPredictableBracket.memLp_driftIncrement_and_integral_sq_le
    (hB : IsPredictableBracket 𝓕 P Y L B) (hA : IsPredictableBracket 𝓕 P Y Y A)
    (hD : IsPredictableBracket 𝓕 P L L D) (hY : IsSquareIntegrable Y 𝓕 P)
    (h0 : ∀ᵐ ω ∂P, Y 0 ω = 0)
    (hL : IsLocalMartingale L 𝓕 P) (hLa : StronglyAdapted 𝓕 L) (hLc : ∀ ω, IsCadlag (L · ω))
    {σ τ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime 𝓕 σ) (hτ : IsStoppingTime 𝓕 τ)
    {T : ℝ≥0} (hστ : ∀ᵐ ω ∂P, σ ω ≤ τ ω) (hτT : ∀ᵐ ω ∂P, τ ω ≤ T)
    {c : ℝ} (hcap : ∀ᵐ ω ∂P, stoppedValue D τ ω - stoppedValue D σ ω ≤ c) :
    MemLp (fun ω ↦ stoppedValue B τ ω - stoppedValue B σ ω) 2 P ∧
      (∫ ω, (stoppedValue B τ ω - stoppedValue B σ ω) ^ 2 ∂P) ≤
        c * ∫ ω, (stoppedValue Y τ ω - stoppedValue Y σ ω) ^ 2 ∂P := by
  have hAT := hA.integrable_self_of_isSquareIntegrable hY h0 T
  have hYl : IsLocalMartingale Y 𝓕 P := .of_prop ⟨hY.martingale, hY.cadlag⟩
  rw [← integral_stoppedValue_selfBracket_sub hA hY.martingale hY.cadlag (hY.memLp_two T)
    hAT hσ hτ hστ hτT]
  exact hB.memLp_stoppedValue_sub_and_integral_sq_le hA hD hYl hY.martingale.stronglyAdapted
    hY.cadlag hL hLa hLc hσ hτ hστ hτT hAT hcap

end MathFinLib
