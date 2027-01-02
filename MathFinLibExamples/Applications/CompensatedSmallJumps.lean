/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# Quadratic jump drift without a first moment

Use counting intensity on the positive harmonic jump sizes `1/(n+1)`. The squared sizes
are summable but the sizes are not. The small-jump drift for the square is time times the
finite sum of squared sizes. On a bounded horizon, the deterministic finite-mark bridge
constructs the compensated driver, identifies its jumps, and gives the formula.

## Main results

* `harmonicMark_square_integrable`: the mark intensity has a finite squared moment and no
  first moment.
* `harmonicMark_square_ito`: evaluation of the small-jump compensator for the square.
* `exists_harmonicMark_square_ito_on`: a càdlàg driver and square formula constructed from a
  Poisson measure, with almost surely nonsummable jump sizes on each fixed positive horizon.

## References

* [D. Applebaum, *Lévy Processes and Stochastic Calculus*][Applebaum2009], §4.4

## Tags

compensated small jumps, square, counting intensity, MSC 60G51, MSC 60H05
-/

@[expose] public section

namespace MathFinLib.Examples

open MeasureTheory ProbabilityTheory Filter Set
open MathFinLib.ItoIntegralL2
open scoped NNReal ENNReal

/-- The `n`th positive harmonic jump size. -/
noncomputable def harmonicMark (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹

/-- The squared sizes are summable against counting intensity, whereas the sizes are not. -/
theorem harmonicMark_square_integrable :
    Integrable (fun n ↦ harmonicMark n ^ 2) Measure.count ∧
      ¬ Integrable harmonicMark Measure.count := by
  constructor
  · rw [integrable_count_iff]
    refine ((Real.summable_one_div_nat_add_rpow 1 2).2 (by norm_num)).congr fun n ↦ ?_
    have h0 : |(n : ℝ) + 1| = (n : ℝ) + 1 := abs_of_nonneg (by positivity)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (harmonicMark n)), h0, Real.rpow_two,
      harmonicMark, inv_pow, one_div]
  · intro hi
    have h : Summable (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) := by
      refine ((integrable_count_iff.1 hi).congr fun n ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_pos (by unfold harmonicMark; positivity), harmonicMark]
    exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).1 (by simpa using h))

private theorem deriv_square : deriv (fun x : ℝ ↦ x ^ 2) = fun x ↦ 2 * x := by
  funext x
  have hp : (id : ℝ → ℝ) ^ 2 = fun y ↦ y ^ 2 := by
    funext y
    simp only [Pi.pow_apply, id_eq]
  simpa only [hp, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] using
    ((hasDerivAt_id x).pow 2).deriv

private theorem deriv_linear_two : deriv (fun x : ℝ ↦ 2 * x) = fun _ ↦ 2 := by
  funext x
  simpa only [id_eq, mul_one] using ((hasDerivAt_id x).const_mul (2 : ℝ)).deriv

private theorem norm_deriv_deriv_square_le (x : ℝ) :
    ‖deriv (deriv (fun x : ℝ ↦ x ^ 2)) x‖ ≤ 2 := by
  rw [deriv_square, deriv_linear_two]
  norm_num

private theorem smallJumpRemainder_square (x y : ℝ) :
    smallJumpRemainder (fun x : ℝ ↦ x ^ 2) x y = y ^ 2 := by
  simp only [smallJumpRemainder, deriv_square]
  ring

private theorem integral_harmonicMark_sq :
    (∫ n, harmonicMark n ^ 2 ∂(Measure.count : Measure ℕ)) = ∑' n : ℕ, harmonicMark n ^ 2 := by
  rw [integral_countable harmonicMark_square_integrable.1]
  simp [measureReal_def]

/-- For the square, the correction is exactly the squared mark size, independently of the state.
The conclusion evaluates the compensated jump drift for any semimartingale with the stated jump
identification; it does not assume or prove a first moment of the (uncompensated) mark sizes. -/
theorem harmonicMark_square_ito {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsComplete P]
    {m : Ω → Measure (ℝ × ℕ)} (hN : HasJumpIntensity 𝓕 P m Measure.count)
    (hjump : ∀ᵐ ω ∂P, IsJumpMeasure (m ω))
    {X : ℝ≥0 → Ω → ℝ} (ha : StronglyAdapted 𝓕 X) (hc : ∀ ω, IsCadlag (X · ω))
    (hj : ∀ᵐ ω ∂P, ∀ s, 0 < s → X s ω - leftProcess X (s, ω)
      = ∫ z in {(s : ℝ)} ×ˢ univ, harmonicMark z.2 ∂m ω)
    {I L : (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ}
    (hI : IsIntegralOperator 𝓕 P X I)
    (hL : IsIntegralOperator 𝓕 P (covariationContinuousPart I I X X) L) :
    ∃ M : ℝ≥0 → Ω → ℝ, IsLocalMartingale M 𝓕 P ∧ ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      X t ω ^ 2 = X 0 ω ^ 2 + I (fun p ↦ 2 * leftProcess X p) t ω
        + (1 / 2) * L (fun _ ↦ 2) t ω + M t ω
        + (t : ℝ) * ∑' n : ℕ, harmonicMark n ^ 2 := by
  let γ : (ℝ≥0 × Ω) × ℕ → ℝ := fun p ↦ harmonicMark p.2
  have hγ : Measurable[𝓕.predictable.prod inferInstance] γ :=
    (measurable_of_countable harmonicMark).comp measurable_snd
  have hγ₂ (ω : Ω) : IsMarkIntegrable (fun _ ↦ referenceIntensity (Measure.count : Measure ℕ))
      (fun p ↦ γ p ^ 2) ω := fun t ↦ by
    rw [IntegrableOn, referenceIntensity_restrict_Ioc_prod, Measure.restrict_univ]
    exact harmonicMark_square_integrable.1.comp_snd _
  have hf : ContDiff ℝ 2 (fun x : ℝ ↦ x ^ 2) := by fun_prop
  obtain ⟨M, hM, he⟩ := hN.ito_formula_compensated_small hjump hγ (ae_of_all _ hγ₂) ha hc hj
    hI hL hf norm_deriv_deriv_square_le
  refine ⟨M, hM, ?_⟩
  filter_upwards [he] with ω hω t
  simpa only [smallJumpRemainderField, smallJumpRemainder_square, γ, deriv_square, deriv_linear_two,
    integral_harmonicMark_sq, setIntegral_const, smul_eq_mul, measureReal_def, timeMeasure_Ioc,
    NNReal.coe_zero, sub_zero, ENNReal.toReal_ofReal t.coe_nonneg] using (hω t).2.2

/-- Starting from a Poisson measure with counting intensity, construct its harmonic-weighted
small-jump martingale on `(0,T]` and evaluate the drift correction of the square. The
`L²` domain and the agreement with pathwise compensation at each finite cutoff are proved.
At a positive horizon the jump sizes are almost surely not summable. -/
theorem exists_harmonicMark_square_ito_on {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsComplete P]
    (N : PoissonRandomMeasure P (Measure.count : Measure ℕ))
    (hN : HasJumpIntensity 𝓕 P N.N Measure.count) (T : ℝ≥0) :
    ∃ (X : ℝ≥0 → Ω → ℝ) (L : (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ)
      (M : ℝ≥0 → Ω → ℝ) (H : levyClosure N),
      (⇑H.1 =ᵐ[P.prod (referenceIntensity Measure.count)]
        fun p : Ω × (ℝ × ℕ) ↦ (Ioc (0 : ℝ) T).indicator (fun _ ↦ harmonicMark p.2.2) p.2.1) ∧
      (∀ t : ℝ≥0, X t =ᵐ[P] ⇑(levySlabIntegral N 0 t H)) ∧
      Martingale X 𝓕 P ∧ (∀ ω, IsCadlag (X · ω)) ∧
      IsIntegralOperator 𝓕 P (covariationContinuousPart (stochInt 𝓕 P X) (stochInt 𝓕 P X) X X) L ∧
      IsLocalMartingale M 𝓕 P ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t → t ≤ T → X t ω - leftProcess X (t, ω) =
        ∫ z in {(t : ℝ)} ×ˢ univ, harmonicMark z.2 ∂N.N ω) ∧
      (0 < T → ∀ᵐ ω ∂P, ¬ Summable (fun s : Ioc 0 T ↦ X s ω - leftProcess X (s, ω))) ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ T →
        X t ω ^ 2 = X 0 ω ^ 2 + stochInt 𝓕 P X (fun p ↦ 2 * leftProcess X p) t ω
          + (1 / 2) * L (fun _ ↦ 2) t ω + M t ω
          + (t : ℝ) * ∑' n : ℕ, harmonicMark n ^ 2) := by
  let U := Finset.range
  have hcover : ⋃ n, (U n : Set ℕ) = univ :=
    eq_univ_of_forall fun k ↦ mem_iUnion.2 ⟨k + 1, Finset.mem_range.2 (Nat.lt_succ_self k)⟩
  have hmono : Monotone fun n ↦ (U n : Set ℕ) :=
    fun _ _ hij _ hk ↦ Finset.mem_range.2 ((Finset.mem_range.1 hk).trans_le hij)
  have hA (n : ℕ) : MeasurableSet (U n : Set ℕ) := (U n).finite_toSet.measurableSet
  have hν (e : ℕ) : (Measure.count : Measure ℕ) {e} ≠ ∞ := by
    rw [Measure.count_singleton]; exact ENNReal.one_ne_top
  have hg : Measurable harmonicMark := measurable_of_countable _
  obtain ⟨H, hH⟩ := exists_levyClosure_deterministicMarkField N T hg
    harmonicMark_square_integrable.1 hν hmono hcover
  let γ : (ℝ≥0 × Ω) × ℕ → ℝ := deterministicMarkField T harmonicMark
  have htime : Measurable[𝓕.predictable.prod inferInstance] fun p : (ℝ≥0 × Ω) × ℕ ↦ p.1.1 :=
    (WienerIntegralIto.measurable_fst_predictable 𝓕).comp measurable_fst
  have hγ : Measurable[𝓕.predictable.prod inferInstance] γ := by
    have hs := (hg.comp (measurable_snd :
      Measurable[𝓕.predictable.prod inferInstance] Prod.snd)).indicator
        (htime (measurableSet_Ioc (a := 0) (b := T)))
    convert hs using 1
    funext p
    by_cases hp : p.1.1 ∈ Ioc 0 T <;> simp [γ, deterministicMarkField, hp]
  have hγ₂ (ω : Ω) : IsMarkIntegrable (fun _ ↦ referenceIntensity (Measure.count : Measure ℕ))
      (fun p ↦ γ p ^ 2) ω := fun t ↦ by
    have hb : IntegrableOn (fun z : ℝ × ℕ ↦ harmonicMark z.2 ^ 2)
        (Ioc (0 : ℝ) t ×ˢ univ) (referenceIntensity (Measure.count : Measure ℕ)) := by
      rw [IntegrableOn, referenceIntensity_restrict_Ioc_prod, Measure.restrict_univ]
      exact harmonicMark_square_integrable.1.comp_snd _
    exact hb.mono' ((measurable_comp_markPoint hγ ω).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun z ↦ by
        change ‖((Ioc 0 T).indicator (fun _ ↦ harmonicMark z.2) z.1.toNNReal) ^ 2‖ ≤ _
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        by_cases hz : z.1.toNNReal ∈ Ioc 0 T
        · rw [indicator_of_mem hz]
        · simpa only [indicator_of_notMem hz, zero_pow (by decide : (2 : ℕ) ≠ 0)]
            using sq_nonneg (harmonicMark z.2))
  have hf : ContDiff ℝ 2 (fun x : ℝ ↦ x ^ 2) := by fun_prop
  obtain ⟨X, L, M, hX, hXc, hXe, hj, hL, hM, hIto⟩ := N.exists_ito_formula_of_compensated_truncations
    hN H hγ (ae_of_all _ hγ₂) hA hmono hcover
    (fun n t ↦ lintegral_deterministicMarkField_markClip_ne_top T t harmonicMark (U n) hν)
    (fun n t ↦ (levySlabIntegral_markClip_ae_eq_compensatedMarkIntegral N T t harmonicMark
      (U n) hν H hH).symm) hf norm_deriv_deriv_square_le
  have he : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t → t ≤ T →
      X t ω - leftProcess X (t, ω) = ∫ z in {(t : ℝ)} ×ˢ univ, harmonicMark z.2 ∂N.N ω := by
    filter_upwards [hj] with ω hω t ht hT
    rw [hω t ht]
    refine setIntegral_congr_fun ((measurableSet_singleton _).prod .univ) fun z hz ↦ ?_
    have hz' : z.1.toNNReal = t := by rw [show z.1 = (t : ℝ) from hz.1, Real.toNNReal_coe]
    simp [γ, deterministicMarkField, markPoint, hz', ht, hT]
  refine ⟨X, L, M, H, hH, hXe, hX, hXc, hL, hM, he, ?_, ?_⟩
  · intro hT
    have hnonneg (n : ℕ) : 0 ≤ harmonicMark n := by unfold harmonicMark; positivity
    filter_upwards [he, N.isPoissonRandomMeasure.ae_isJumpMeasure,
      ae_lintegral_marks_eq_top_of_not_integrable N hT hg hnonneg
        harmonicMark_square_integrable.1 harmonicMark_square_integrable.2 hν hmono hcover]
      with ω hω hNω hmass hs
    have hsm : Summable fun s : Ioc 0 T ↦
        ∫ z in {((s : ℝ≥0) : ℝ)} ×ˢ univ, harmonicMark z.2 ∂N.N ω :=
      hs.congr fun s ↦ hω s s.2.1 s.2.2
    have hI := (hNω.integrableOn_iff_and_hasSum (hg.comp measurable_snd) T).1.2 hsm
    apply hI.2.ne
    calc
      _ = ∫⁻ z in Ioc (0 : ℝ) T ×ˢ univ, ENNReal.ofReal (harmonicMark z.2) ∂N.N ω :=
        lintegral_congr fun z ↦ by
          rw [Function.comp_apply, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hnonneg z.2)]
      _ = ∞ := hmass
  · filter_upwards [hIto] with ω hω t ht
    have hDrift : ∫ s in Ioc 0 t, ∫ y,
        smallJumpRemainderField (fun x : ℝ ↦ x ^ 2) X γ ((s, ω), y) ∂Measure.count ∂timeMeasure =
        (t : ℝ) * ∑' n : ℕ, harmonicMark n ^ 2 := by
      calc
        _ = ∫ _ in Ioc 0 t, ∑' n : ℕ, harmonicMark n ^ 2 ∂timeMeasure := by
          refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
          have hs' : s ∈ Ioc 0 T := ⟨hs.1, hs.2.trans ht⟩
          simp only [smallJumpRemainderField, smallJumpRemainder_square, γ, deterministicMarkField,
            indicator_of_mem hs', integral_harmonicMark_sq]
        _ = _ := by
          rw [setIntegral_const, smul_eq_mul, measureReal_def, timeMeasure_Ioc,
            NNReal.coe_zero, sub_zero, ENNReal.toReal_ofReal t.coe_nonneg]
    simpa only [deriv_square, deriv_linear_two, hDrift] using (hω t).2.2

end MathFinLib.Examples
