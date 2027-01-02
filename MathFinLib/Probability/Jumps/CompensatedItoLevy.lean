/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Jumps.CompensatedItoLevyLimit
public import MathFinLib.Probability.Jumps.CompensatedItoLevyAgreement
public import MathFinLib.Probability.Jumps.ItoLevyGenerator

/-!
# Compensating the jump correction in Itô's formula

For a càdlàg semimartingale whose jumps have been identified with a marked random measure,
the small-jump Taylor correction has an integrable compensator even when the jump size itself
has no first moment. Uncompensated large marks contribute the full increment of the test
function, not its Taylor correction.

## Main definitions

* `smallJumpRemainder`: the first-order spatial Taylor remainder.
* `smallJumpRemainderField`: this remainder evaluated at the predictable left limits and marks.

## Main results

* `norm_smallJumpRemainder_le`: the quadratic Taylor bound.
* `norm_integral_smallJumpRemainder_sub_setIntegral_le`: the drift tail is bounded by the
  discarded second moment.
* `HasJumpIntensity.ito_formula_compensated_small`: the small-jump correction and its compensator
  in the scalar semimartingale Itô formula, assuming the jumps have already been identified.
* `HasJumpIntensity.ito_formula_compensated_small_and_large`: the corresponding split formula,
  leaving the large marks uncompensated.
* `PoissonRandomMeasure.exists_ito_formula_of_compensated_truncations`: constructs the
  càdlàg driver, identifies its jumps, and applies the compensated formula starting from
  the agreement of the `L²` and pathwise integrals on the truncated marks.

* `PoissonRandomMeasure.exists_ito_formula_of_markField`: the same formula for a predictable
  field in the `L²` integrand domain. The finite-intensity cutoffs satisfy the agreement by
  the compensation formula and `L²` approximation, without a first moment on the full space.

The formula uses the semimartingale integral for the first-order term and does not combine
it with the correction martingale into one marked stochastic integral.

## References

* [D. Applebaum, *Lévy Processes and Stochastic Calculus*][Applebaum2009], §4.4

## Tags

Itô–Lévy formula, compensated small jumps, Taylor remainder, jump compensator, MSC 60H05, MSC 60G51
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set Function
open MathFinLib.ItoIntegralL2
open scoped NNReal ENNReal

/-- The jump increment after subtracting its first-order part. -/
noncomputable def smallJumpRemainder (f : ℝ → ℝ) (x y : ℝ) : ℝ :=
  f (x + y) - f x - deriv f x * y

@[simp] theorem smallJumpRemainder_zero (f : ℝ → ℝ) (x : ℝ) :
    smallJumpRemainder f x 0 = 0 := by simp [smallJumpRemainder]

/-- The absolute Taylor correction is bounded by a constant times the squared jump size. -/
theorem norm_smallJumpRemainder_le {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {C : ℝ}
    (hC : ∀ x, ‖deriv (deriv f) x‖ ≤ C) (x y : ℝ) :
    ‖smallJumpRemainder f x y‖ ≤ C * y ^ 2 := by
  have hd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hd' : Differentiable ℝ (deriv f) := by
    have h := hf
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv] at h
    exact h.2.2.differentiable one_ne_zero
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC x)
  have hD (z : ℝ) : ‖deriv f z - deriv f x‖ ≤ C * ‖z - x‖ :=
    Convex.norm_image_sub_le_of_norm_deriv_le (s := univ) (fun z _ ↦ hd' z)
      (fun z _ ↦ hC z) convex_univ trivial trivial
  let g (z : ℝ) := f z - f x - deriv f x * (z - x)
  have hg (z : ℝ) : HasDerivAt g (deriv f z - deriv f x) z := by
    have he : ((fun u : ℝ ↦ f u - f x) - fun u ↦ deriv f x * (id u - x)) = g := by
      funext u
      simp only [Pi.sub_apply, id_eq, g]
    have hz := ((hd z).hasDerivAt.sub_const (f x)).sub
      (((hasDerivAt_id z).sub_const x).const_mul (deriv f x))
    rwa [he, mul_one] at hz
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := Metric.closedBall x ‖y‖) (fun z _ ↦ (hg z).hasDerivWithinAt)
    (fun z hz ↦ (hD z).trans (mul_le_mul_of_nonneg_left
      (by simpa only [Metric.mem_closedBall, dist_eq_norm] using hz) hC₀))
    (convex_closedBall x ‖y‖) (Metric.mem_closedBall_self (norm_nonneg _))
    (show x + y ∈ Metric.closedBall x ‖y‖ by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left])
  simpa only [g, sub_self, mul_zero, sub_zero, add_sub_cancel_left, mul_assoc, ← pow_two,
    Real.norm_eq_abs, sq_abs, smallJumpRemainder] using h

/-- The error in truncating the compensated generator's mark integral is controlled by the
discarded second moment, uniformly in the state. -/
theorem norm_integral_smallJumpRemainder_sub_setIntegral_le {E : Type*} [MeasurableSpace E]
    {ν : Measure E} {g : E → ℝ} (hg : Measurable g)
    (hg₂ : Integrable (fun y ↦ g y ^ 2) ν)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {C : ℝ} (hC : ∀ x, ‖deriv (deriv f) x‖ ≤ C)
    (x : ℝ) {A : Set E} (hA : MeasurableSet A) :
    ‖(∫ y, smallJumpRemainder f x (g y) ∂ν) - ∫ y in A, smallJumpRemainder f x (g y) ∂ν‖
      ≤ C * ∫ y in Aᶜ, g y ^ 2 ∂ν := by
  let r := fun y ↦ smallJumpRemainder f x (g y)
  have hB (y : E) : ‖r y‖ ≤ C * g y ^ 2 := norm_smallJumpRemainder_le hf hC _ _
  have hrm : Measurable r :=
    ((hf.continuous.measurable.comp (measurable_const.add hg)).sub_const _).sub
      (measurable_const.mul hg)
  have hr : Integrable r ν := (hg₂.const_mul C).mono' hrm.aestronglyMeasurable (ae_of_all _ hB)
  change ‖(∫ y, r y ∂ν) - ∫ y in A, r y ∂ν‖ ≤ _
  rw [← integral_add_compl hA hr, add_sub_cancel_left, ← integral_const_mul]
  exact (norm_integral_le_integral_norm _).trans
    (integral_mono hr.integrableOn.norm (hg₂.const_mul C).integrableOn hB)

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {mE : MeasurableSpace E}
  {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {ν : Measure E} {m : Ω → Measure (ℝ × E)}
  {X : ℝ≥0 → Ω → ℝ} {γ δ : (ℝ≥0 × Ω) × E → ℝ} {f : ℝ → ℝ}

/-- The Taylor correction `f(X₋+γ)-f(X₋)-f'(X₋)γ` as a marked field. -/
noncomputable def smallJumpRemainderField (f : ℝ → ℝ) (X : ℝ≥0 → Ω → ℝ)
    (γ : (ℝ≥0 × Ω) × E → ℝ) (p : (ℝ≥0 × Ω) × E) : ℝ :=
  smallJumpRemainder f (leftProcess X p.1) (γ p)

private theorem measurable_linearJumpField (hX : StronglyAdapted 𝓕 X)
    (hXc : ∀ ω, IsCadlag (X · ω)) (hγ : Measurable[𝓕.predictable.prod mE] γ) :
    Measurable[𝓕.predictable.prod mE] (fun p ↦ deriv f (leftProcess X p.1) * γ p) := by
  let _ : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
  exact ((measurable_deriv f).comp
    ((stronglyMeasurable_leftProcess hX hXc).measurable.comp measurable_fst)).mul hγ

/-- Predictability is preserved by taking the small-jump correction. -/
theorem measurable_smallJumpRemainderField (hf : Measurable f) (hX : StronglyAdapted 𝓕 X)
    (hXc : ∀ ω, IsCadlag (X · ω)) (hγ : Measurable[𝓕.predictable.prod mE] γ) :
    Measurable[𝓕.predictable.prod mE] (smallJumpRemainderField f X γ) :=
  (measurable_jumpField (φ := fun _ ↦ f) (hf.comp measurable_snd) hX hXc hγ).sub
    (measurable_linearJumpField hX hXc hγ)

/-- A locally square-integrable mark field has an absolutely integrable Taylor correction.
This is a pathwise assertion and requires no first moment of the jump size. -/
theorem IsMarkIntegrable.smallJumpRemainderField {ω : Ω} (hf : ContDiff ℝ 2 f) {C : ℝ}
    (hC : ∀ x, ‖deriv (deriv f) x‖ ≤ C) (hX : StronglyAdapted 𝓕 X)
    (hXc : ∀ ω, IsCadlag (X · ω)) (hγ : Measurable[𝓕.predictable.prod mE] γ)
    (hi : IsMarkIntegrable m (fun p ↦ γ p ^ 2) ω) :
    IsMarkIntegrable m (smallJumpRemainderField f X γ) ω := fun t ↦
  ((hi t).const_mul C).mono'
    (measurable_comp_markPoint (measurable_smallJumpRemainderField hf.continuous.measurable hX hXc
      hγ) ω).aestronglyMeasurable
    (ae_of_all _ fun _ ↦ norm_smallJumpRemainder_le hf hC _ _)

private theorem IsJumpMeasure.hasSum_smallJumpRemainderField {ω : Ω}
    (hm : IsJumpMeasure (m ω)) (hf : Measurable f)
    (hγ : Measurable fun z ↦ γ (markPoint ω z))
    (hR : Measurable fun z ↦ smallJumpRemainderField f X γ (markPoint ω z))
    (hXj : ∀ s, 0 < s → X s ω - leftProcess X (s, ω)
      = ∫ z in {(s : ℝ)} ×ˢ univ, γ (markPoint ω z) ∂m ω)
    (hi : IsMarkIntegrable m (smallJumpRemainderField f X γ) ω) (t : ℝ≥0) :
    HasSum (fun s : Ioc 0 t ↦ smallJumpRemainder f (leftProcess X (s, ω))
        (X s ω - leftProcess X (s, ω))) (markIntegral m (smallJumpRemainderField f X γ) t ω) := by
  refine ((hm.integrableOn_iff_and_hasSum hR t).2 (hi t)).congr_fun fun s ↦ ?_
  rw [hXj s s.2.1, ← hm.setIntegral_singleton_comp s.2.1 hγ
    (φ := smallJumpRemainder f (leftProcess X (s, ω)))
    (((hf.comp (measurable_const_add _)).sub_const _).sub (measurable_const.mul measurable_id))
    (smallJumpRemainder_zero _ _)]
  refine setIntegral_congr_fun ((measurableSet_singleton _).prod .univ) fun z hz ↦ ?_
  have hz' : z.1.toNNReal = (s : ℝ≥0) := by rw [show z.1 = _ from hz.1, Real.toNNReal_coe]
  simp only [smallJumpRemainderField, markPoint, hz']

/-- The compensator of the quadratic Taylor correction in the scalar semimartingale Itô formula.
The small-jump field is square-integrable against the intensity on bounded intervals, path by
path. The stated jump identification, not integrability of the jump size, relates `X` to `m`. -/
theorem HasJumpIntensity.ito_formula_compensated_small [IsFiniteMeasure P] [SigmaFinite ν]
    [𝓕.IsComplete P] (hm : HasJumpIntensity 𝓕 P m ν) (hjump : ∀ᵐ ω ∂P, IsJumpMeasure (m ω))
    (hγ : Measurable[𝓕.predictable.prod mE] γ)
    (hγ₂ : ∀ᵐ ω ∂P, IsMarkIntegrable (fun _ ↦ referenceIntensity ν) (fun p ↦ γ p ^ 2) ω)
    (hX : StronglyAdapted 𝓕 X) (hXc : ∀ ω, IsCadlag (X · ω))
    (hXj : ∀ᵐ ω ∂P, ∀ s, 0 < s → X s ω - leftProcess X (s, ω)
      = ∫ z in {(s : ℝ)} ×ˢ univ, γ (markPoint ω z) ∂m ω)
    {I L : (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ} (hI : IsIntegralOperator 𝓕 P X I)
    (hL : IsIntegralOperator 𝓕 P (covariationContinuousPart I I X X) L)
    (hf : ContDiff ℝ 2 f) {C : ℝ} (hC : ∀ x, ‖deriv (deriv f) x‖ ≤ C) :
    ∃ M : ℝ≥0 → Ω → ℝ, IsLocalMartingale M 𝓕 P ∧
      (∀ᵐ ω ∂P, ∀ t,
        compensatedMarkIntegral m ν (smallJumpRemainderField f X γ) t ω = M t ω ∧
        IntegrableOn (fun s ↦ ∫ y, smallJumpRemainderField f X γ ((s, ω), y) ∂ν) (Ioc 0 t)
          timeMeasure ∧
        f (X t ω) = f (X 0 ω) + I (fun z ↦ deriv f (leftProcess X z)) t ω
          + (1 / 2) * L (fun z ↦ deriv (deriv f) (leftProcess X z)) t ω + M t ω
          + ∫ s in Ioc 0 t, ∫ y, smallJumpRemainderField f X γ ((s, ω), y) ∂ν ∂timeMeasure) := by
  have hR := measurable_smallJumpRemainderField hf.continuous.measurable hX hXc hγ
  have hi := hγ₂.mono fun _ hω ↦ hω.smallJumpRemainderField hf hC hX hXc hγ
  obtain ⟨hmi, M, hM, -, -, hMe⟩ := hm.exists_isLocalMartingale_compensatedMarkIntegral hR hi
  have hIto := ito_formula_cadlag_real hI hX hXc hL isOpen_univ hf.contDiffOn
    (ae_of_all _ fun ω t ↦ ⟨mem_univ _, mem_univ _⟩)
  refine ⟨M, hM, ?_⟩
  filter_upwards [hjump, hXj, hmi, hi, hIto, hMe] with ω hj hjX hiω hiν hito he t
  obtain ⟨h1, h2⟩ := hiν.integrableOn_and_markIntegral_eq t
  have hs := hj.hasSum_smallJumpRemainderField hf.continuous.measurable
    (measurable_comp_markPoint hγ ω) (measurable_comp_markPoint hR ω) hjX hiω t
  refine ⟨he t, h1, ?_⟩
  have hsum := hs.tsum_eq
  simp only [smallJumpRemainder, add_sub_cancel] at hsum
  rw [(hito t).2, hsum, ← h2, ← he t, compensatedMarkIntegral]
  ring

/-- With disjoint small and large mark fields, subtract the linear integral of the large
marks from `∫ f'(X₋) dX`. The remaining first-order integral and continuous covariation term
are joined by the compensated small-jump correction and its drift, while the large-jump term
is the uncompensated integral of `f(X₋+δ)-f(X₋)`. Only the large field needs a first moment
against the random measure, and no first moment of it against the intensity is required. -/
theorem HasJumpIntensity.ito_formula_compensated_small_and_large [IsFiniteMeasure P]
    [SigmaFinite ν] [𝓕.IsComplete P] (hm : HasJumpIntensity 𝓕 P m ν)
    (hjump : ∀ᵐ ω ∂P, IsJumpMeasure (m ω))
    (hγ : Measurable[𝓕.predictable.prod mE] γ) (hδ : Measurable[𝓕.predictable.prod mE] δ)
    (hdisj : ∀ p, γ p = 0 ∨ δ p = 0)
    (hγ₂ : ∀ᵐ ω ∂P, IsMarkIntegrable (fun _ ↦ referenceIntensity ν) (fun p ↦ γ p ^ 2) ω)
    (hδ₁ : ∀ᵐ ω ∂P, IsMarkIntegrable m δ ω)
    (hX : StronglyAdapted 𝓕 X) (hXc : ∀ ω, IsCadlag (X · ω))
    (hXj : ∀ᵐ ω ∂P, ∀ s, 0 < s → X s ω - leftProcess X (s, ω)
      = ∫ z in {(s : ℝ)} ×ˢ univ, (γ + δ) (markPoint ω z) ∂m ω)
    {I L : (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ} (hI : IsIntegralOperator 𝓕 P X I)
    (hL : IsIntegralOperator 𝓕 P (covariationContinuousPart I I X X) L)
    (hf : ContDiff ℝ 2 f) {B C : ℝ} (hB : ∀ x, ‖deriv f x‖ ≤ B)
    (hC : ∀ x, ‖deriv (deriv f) x‖ ≤ C) :
    ∃ M : ℝ≥0 → Ω → ℝ, IsLocalMartingale M 𝓕 P ∧
      (∀ᵐ ω ∂P, ∀ t,
        compensatedMarkIntegral m ν (smallJumpRemainderField f X γ) t ω = M t ω ∧
        IntegrableOn (fun s ↦ ∫ y, smallJumpRemainderField f X γ ((s, ω), y) ∂ν) (Ioc 0 t)
          timeMeasure ∧
        f (X t ω) = f (X 0 ω)
          + (I (fun z ↦ deriv f (leftProcess X z)) t ω
            - markIntegral m (fun p ↦ deriv f (leftProcess X p.1) * δ p) t ω)
          + (1 / 2) * L (fun z ↦ deriv (deriv f) (leftProcess X z)) t ω + M t ω
          + (∫ s in Ioc 0 t, ∫ y, smallJumpRemainderField f X γ ((s, ω), y) ∂ν ∂timeMeasure)
          + markIntegral m (jumpField (fun _ ↦ f) X δ) t ω) := by
  let R := smallJumpRemainderField f X γ
  let D := jumpField (fun _ ↦ f) X δ
  let A (p : (ℝ≥0 × Ω) × E) := deriv f (leftProcess X p.1) * δ p
  have hfₘ := hf.continuous.measurable
  have hR : Measurable[𝓕.predictable.prod mE] R :=
    measurable_smallJumpRemainderField hfₘ hX hXc hγ
  have hD : Measurable[𝓕.predictable.prod mE] D :=
    measurable_jumpField (hfₘ.comp measurable_snd) hX hXc hδ
  have hA : Measurable[𝓕.predictable.prod mE] A := measurable_linearJumpField hX hXc hδ
  have heq (p : (ℝ≥0 × Ω) × E) :
      smallJumpRemainderField f X (γ + δ) p = R p + D p - A p := by
    rcases hdisj p with h | h <;> simp [R, D, A, smallJumpRemainderField, smallJumpRemainder,
      jumpField, h]
  have hi := hγ₂.mono fun _ hω ↦ hω.smallJumpRemainderField hf hC hX hXc hγ
  obtain ⟨hmi, M, hM, -, -, hMe⟩ := hm.exists_isLocalMartingale_compensatedMarkIntegral hR hi
  have hIto := ito_formula_cadlag_real hI hX hXc hL isOpen_univ hf.contDiffOn
    (ae_of_all _ fun ω t ↦ ⟨mem_univ _, mem_univ _⟩)
  refine ⟨M, hM, ?_⟩
  filter_upwards [hjump, hXj, hmi, hi, hIto, hMe, hδ₁] with ω hj hjX hmiω hiν hito he hδω t
  have hDω : IsMarkIntegrable m D ω := fun u ↦
    ((hδω u).norm.const_mul B).mono' (measurable_comp_markPoint hD ω).aestronglyMeasurable
      (ae_of_all _ fun z ↦ by
        simpa only [D, jumpField, add_sub_cancel_left] using
          Convex.norm_image_sub_le_of_norm_deriv_le (s := univ)
            (fun x _ ↦ hf.differentiable (by norm_num) x) (fun x _ ↦ hB x)
            convex_univ (mem_univ (leftProcess X (markPoint ω z).1))
            (mem_univ (leftProcess X (markPoint ω z).1 + δ (markPoint ω z))))
  have hAω : IsMarkIntegrable m A ω := fun u ↦
    ((hδω u).norm.const_mul B).mono' (measurable_comp_markPoint hA ω).aestronglyMeasurable
      (ae_of_all _ fun z ↦ by
        change ‖deriv f (leftProcess X (markPoint ω z).1) * δ (markPoint ω z)‖ ≤ _
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _))
  have hTot : IsMarkIntegrable m (smallJumpRemainderField f X (γ + δ)) ω := fun u ↦
    (((hmiω u).add (hDω u)).sub (hAω u)).congr (ae_of_all _ fun z ↦ (heq (markPoint ω z)).symm)
  have hs := hj.hasSum_smallJumpRemainderField hfₘ (measurable_comp_markPoint (hγ.add hδ) ω)
    (measurable_comp_markPoint (measurable_smallJumpRemainderField hfₘ hX hXc (hγ.add hδ)) ω)
    hjX hTot t
  have hsplit : markIntegral m (smallJumpRemainderField f X (γ + δ)) t ω =
      markIntegral m R t ω + markIntegral m D t ω - markIntegral m A t ω := by
    simp only [markIntegral, heq]
    exact (integral_sub ((hmiω t).add (hDω t)) (hAω t)).trans
      (congrArg (fun b ↦ b - markIntegral m A t ω) (integral_add (hmiω t) (hDω t)))
  obtain ⟨h1, h2⟩ := hiν.integrableOn_and_markIntegral_eq t
  refine ⟨he t, h1, ?_⟩
  have hsum := hs.tsum_eq
  simp only [smallJumpRemainder, add_sub_cancel] at hsum
  rw [(hito t).2, hsum, hsplit, ← h2, ← he t, compensatedMarkIntegral]
  ring

/-- Construct the square-integrable compensated driver from its finite-mark integrals, and
derive the compensated Itô formula for it. The continuous covariation term and the linear
stochastic integral are expressed with the semimartingale operators of the limiting process.
Neither the full mark field nor its first-order term is assumed to be absolutely integrable. -/
theorem PoissonRandomMeasure.exists_ito_formula_of_compensated_truncations
    [IsProbabilityMeasure P] [SigmaFinite ν] [𝓕.IsComplete P] [StandardBorelSpace E] [Nonempty E]
    (N : PoissonRandomMeasure P ν) (hN : HasJumpIntensity 𝓕 P N.N ν) (H : levyClosure N)
    (hγ : Measurable[𝓕.predictable.prod mE] γ)
    (hγ₂ : ∀ᵐ ω ∂P, IsMarkIntegrable (fun _ ↦ referenceIntensity ν) (fun p ↦ γ p ^ 2) ω)
    {A : ℕ → Set E} (hA : ∀ n, MeasurableSet (A n)) (hmono : Monotone A)
    (hcover : ⋃ n, A n = univ)
    (hγi : ∀ n (t : ℝ≥0), ∫⁻ ω, ∫⁻ z in Ioc (0 : ℝ) t ×ˢ univ,
      ‖(univ ×ˢ A n).indicator γ (markPoint ω z)‖ₑ ∂referenceIntensity ν ∂P ≠ ∞)
    (he : ∀ n (t : ℝ≥0), compensatedMarkIntegral N.N ν ((univ ×ˢ A n).indicator γ) t
      =ᵐ[P] ⇑(levySlabIntegral N 0 t (levyMarkClip N (hA n) H)))
    (hf : ContDiff ℝ 2 f) {C : ℝ} (hC : ∀ x, ‖deriv (deriv f) x‖ ≤ C) :
    ∃ (X : ℝ≥0 → Ω → ℝ) (L : (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ) (M : ℝ≥0 → Ω → ℝ),
      Martingale X 𝓕 P ∧ (∀ ω, IsCadlag (X · ω)) ∧
      (∀ t : ℝ≥0, X t =ᵐ[P] ⇑(levySlabIntegral N 0 t H)) ∧
      (∀ᵐ ω ∂P, ∀ s, 0 < s → X s ω - leftProcess X (s, ω)
        = ∫ z in {(s : ℝ)} ×ˢ univ, γ (markPoint ω z) ∂N.N ω) ∧
      IsIntegralOperator 𝓕 P (covariationContinuousPart (stochInt 𝓕 P X) (stochInt 𝓕 P X) X X) L ∧
      IsLocalMartingale M 𝓕 P ∧
      (∀ᵐ ω ∂P, ∀ t,
        compensatedMarkIntegral N.N ν (smallJumpRemainderField f X γ) t ω = M t ω ∧
        IntegrableOn (fun s ↦ ∫ y, smallJumpRemainderField f X γ ((s, ω), y) ∂ν) (Ioc 0 t)
          timeMeasure ∧
        f (X t ω) = f (X 0 ω) + stochInt 𝓕 P X (fun z ↦ deriv f (leftProcess X z)) t ω
          + (1 / 2) * L (fun z ↦ deriv (deriv f) (leftProcess X z)) t ω + M t ω
          + ∫ s in Ioc 0 t, ∫ y, smallJumpRemainderField f X γ ((s, ω), y) ∂ν ∂timeMeasure) := by
  obtain ⟨X, hXm, hXc, hXe, hXj⟩ :=
    exists_cadlag_levySlabIntegral_with_jumps N hN H hγ hA hmono hcover hγi he
  have hXa := hXm.stronglyAdapted
  have hI := (isSemimartingale_of_isLocalMartingale (Locally.of_prop ⟨hXm, hXc⟩)
    hXa hXc).isIntegralOperator_stochInt
  obtain ⟨L, hL⟩ := exists_isIntegralOperator_covariationContinuousPart hI hI hXa hXc hXa hXc
  obtain ⟨M, hM, hIto⟩ := hN.ito_formula_compensated_small N.isPoissonRandomMeasure.ae_isJumpMeasure
    hγ hγ₂ hXa hXc hXj hI hL hf hC
  exact ⟨X, L, M, hXm, hXc, hXe, hXj, hL, hM, hIto⟩

/-- Construct the compensated Itô–Lévy process of a predictable marked field represented in the
`L²` integrand domain. The filtration contains the Poisson history and has the same intensity.
Both the driver and its jump correction are constructed without first-moment assumptions
on the marked field. -/
theorem PoissonRandomMeasure.exists_ito_formula_of_markField
    [IsProbabilityMeasure P] [SigmaFinite ν] [𝓕.IsComplete P] [StandardBorelSpace E] [Nonempty E]
    (N : PoissonRandomMeasure P ν) (hN : HasJumpIntensity 𝓕 P N.N ν)
    (h𝓕 : ∀ u, N.history u ≤ 𝓕 u) (H : levyClosure N)
    (hγ : Measurable[𝓕.predictable.prod mE] γ)
    (hH : ⇑H.1 =ᵐ[P.prod (referenceIntensity ν)] fun p ↦ γ (markPoint p.1 p.2))
    (hf : ContDiff ℝ 2 f) {C : ℝ} (hC : ∀ x, ‖deriv (deriv f) x‖ ≤ C) :
    ∃ (X : ℝ≥0 → Ω → ℝ) (L : (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ) (M : ℝ≥0 → Ω → ℝ),
      Martingale X 𝓕 P ∧ (∀ ω, IsCadlag (X · ω)) ∧
      (∀ t : ℝ≥0, X t =ᵐ[P] ⇑(levySlabIntegral N 0 t H)) ∧
      (∀ᵐ ω ∂P, ∀ s, 0 < s → X s ω - leftProcess X (s, ω)
        = ∫ z in {(s : ℝ)} ×ˢ univ, γ (markPoint ω z) ∂N.N ω) ∧
      IsIntegralOperator 𝓕 P (covariationContinuousPart (stochInt 𝓕 P X) (stochInt 𝓕 P X) X X) L ∧
      IsLocalMartingale M 𝓕 P ∧
      (∀ᵐ ω ∂P, ∀ t,
        compensatedMarkIntegral N.N ν (smallJumpRemainderField f X γ) t ω = M t ω ∧
        IntegrableOn (fun s ↦ ∫ y, smallJumpRemainderField f X γ ((s, ω), y) ∂ν) (Ioc 0 t)
          timeMeasure ∧
        f (X t ω) = f (X 0 ω) + stochInt 𝓕 P X (fun z ↦ deriv f (leftProcess X z)) t ω
          + (1 / 2) * L (fun z ↦ deriv (deriv f) (leftProcess X z)) t ω + M t ω
          + ∫ s in Ioc 0 t, ∫ y, smallJumpRemainderField f X γ ((s, ω), y) ∂ν ∂timeMeasure) := by
  have hγLp : MemLp (fun p : Ω × (ℝ × E) ↦ γ (markPoint p.1 p.2)) 2
      (P.prod (referenceIntensity ν)) := (Lp.memLp H.1).ae_eq hH
  have hi : Integrable (fun p : Ω × (ℝ × E) ↦ γ (markPoint p.1 p.2) ^ 2)
      (P.prod (referenceIntensity ν)) := by
    have he : (fun p : Ω × (ℝ × E) ↦ γ (markPoint p.1 p.2) ^ 2) =
        (fun p : Ω × (ℝ × E) ↦ γ (markPoint p.1 p.2)) *
        (fun p : Ω × (ℝ × E) ↦ γ (markPoint p.1 p.2)) :=
      funext fun p ↦ pow_two _
    rw [he]
    exact hγLp.integrable_mul hγLp
  have hγ₂ : ∀ᵐ ω ∂P, IsMarkIntegrable (fun _ ↦ referenceIntensity ν) (fun p ↦ γ p ^ 2) ω :=
    hi.prod_right_ae.mono fun _ h _ ↦ h.integrableOn
  have ha := fun n t ↦ N.integrableOn_ae_and_markClip_agreement hN h𝓕 hγ H hH
    (measurableSet_spanningSets ν n) (measure_spanningSets_lt_top ν n).ne t
  exact N.exists_ito_formula_of_compensated_truncations hN H hγ hγ₂
    (measurableSet_spanningSets ν) (monotone_spanningSets ν) (iUnion_spanningSets ν)
    (fun n t ↦ (ha n t).1) (fun n t ↦ (ha n t).2.2.2) hf hC

end MathFinLib
