/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# Does a shared jump make a first default more likely?

Two names have the same market survival curve `Q` and the same loading `a ≥ 0` on a factor that
jumps and decays. Each intensity is `a Y_t + Zⁱ_t` with a deterministic `Zⁱ`, and the `Zⁱ` are
chosen to fit the curve of each name. A trader who priced a first-to-default contract with
independent names would use `Q(T)²` for the probability that both survive `T`.

With the shared factor that probability is `Q(T)² G(2a, T) / G(a, T)²`, where `G(b, T)` is the
closed form `jumpFactorTransform` of `E[exp(-b ∫₀ᵀ Y)]`, and it is at least `Q(T)²`
(`joint_survival`). The inequality is Jensen's, `E[X²] ≥ (E X)²`. So the first default comes after
`T` at least as often as under independence, with the curves of the single names unchanged.
`exists_fit` shows that such `Zⁱ` exist when `Q` is admissible.

The result compares probabilities under one model of dependence. It gives no price of a contract,
which also needs the timing of the default and a recovery rate. The loadings are equal and not
negative, and the jumps are upward. Other models of dependence can move the probability the other
way.

## Main results

* `joint_survival`: the joint survival probability and its bound below by independence.
* `exists_fit`: deterministic parts that fit the curve of each name exist.

## References

* [D. Lando, *On Cox processes and credit risky bonds*][Lando1994]
* [S. Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], ch. 18

## Tags

first-to-default, default correlation, common jump, Cox process, calibration, JEL G12, JEL G13,
MSC 91G40, MSC 60G55
-/

@[expose] public section

namespace MathFinLib.Examples.SharedJumpFirstDefault

open MeasureTheory ProbabilityTheory Set
open MathFinLib MathFinLib.Cox MathFinLib.AdaptedDrift MathFinLib.ItoIntegralL2
open scoped NNReal ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {N : Ω → Measure (ℝ × ℝ)}
  {κ m y₀ a : ℝ} {ℓ : ℝ≥0} {Z : Fin 2 → ℝ≥0 → ℝ}

/-- **Joint survival with a shared jumping factor.** Let both names have survival probability `q` to
`T`. Then both survive `T` with probability `q² G(2a, T) / G(a, T)²`, which is at least `q²`. -/
theorem joint_survival (hκ : 0 < κ) (hm : 0 < m) (hy₀ : 0 ≤ y₀)
    (hN : IsPoissonRandomMeasure N (referenceIntensity (ℓ • expMeasure m⁻¹)) P) (ha : 0 ≤ a)
    (hZ : ∀ i, Continuous (Z i) ∧ ∀ t, 0 ≤ Z i t) (T : ℝ≥0) {q : ℝ} (hq : 0 ≤ q)
    (hfit : ∀ i, (P.prod (Measure.pi fun _ : Fin 2 ↦ expMeasure 1)) {p | (T : WithTop ℝ≥0)
      < jointDefaultTime (fun i ↦ driftPath (commonJumpIntensity κ y₀ N (fun _ ↦ a) Z i)) i p}
        = ENNReal.ofReal q) :
    (P.prod (Measure.pi fun _ : Fin 2 ↦ expMeasure 1)) {p | ∀ i, (T : WithTop ℝ≥0)
        < jointDefaultTime (fun i ↦ driftPath (commonJumpIntensity κ y₀ N (fun _ ↦ a) Z i)) i p}
      = ENNReal.ofReal (q ^ 2 * jumpFactorTransform κ ℓ m y₀ (2 * a) T
          / jumpFactorTransform κ ℓ m y₀ a T ^ 2) ∧
      q ^ 2 ≤ q ^ 2 * jumpFactorTransform κ ℓ m y₀ (2 * a) T
        / jumpFactorTransform κ ℓ m y₀ a T ^ 2 := by
  have := hN.isProbabilityMeasure
  have hG (b : ℝ) : 0 < jumpFactorTransform κ ℓ m y₀ b T := Real.exp_pos _
  have hs (I : Finset (Fin 2)) := measure_forall_lt_commonJump hκ hm hy₀ hN (a := fun _ ↦ a)
    (fun _ ↦ ha) (fun i ↦ (hZ i).2)
    (fun i t ↦ integrableOn_Ioc_of_continuousOn (hZ i).1.continuousOn) I T
  have he (i : Fin 2) : Real.exp (-∫ s in Ioc 0 T, Z i s ∂timeMeasure)
      = q / jumpFactorTransform κ ℓ m y₀ a T := by
    have h := hs {i}
    simp only [Finset.mem_singleton, forall_eq, Finset.sum_singleton, Finset.prod_singleton] at h
    rw [hfit i, ENNReal.ofReal_eq_ofReal_iff hq (mul_nonneg (hG a).le (Real.exp_pos _).le)] at h
    rw [eq_div_iff (hG a).ne', mul_comm, ← h]
  refine ⟨?_, ?_⟩
  · have h := hs Finset.univ
    simp only [Finset.mem_univ, forall_true_left, Fin.sum_univ_two, Fin.prod_univ_two, he] at h
    rw [h, ← two_mul]
    congr 1
    ring
  · have hi (b : ℝ) (hb : 0 ≤ b) : ∫ ω, Real.exp (-(b * driftPath (jumpFactor κ y₀ N) T ω)) ∂P
        = jumpFactorTransform κ ℓ m y₀ b T :=
      integral_exp_neg_mul_driftPath_jumpFactor hκ hm hb hN y₀ T
    set X : Ω → ℝ := fun ω ↦ Real.exp (-(a * driftPath (jumpFactor κ y₀ N) T ω)) with hX
    have hX1 : ∫ ω, X ω ∂P = jumpFactorTransform κ ℓ m y₀ a T := hi a ha
    have hX2 : ∫ ω, X ω ^ 2 ∂P = jumpFactorTransform κ ℓ m y₀ (2 * a) T := by
      rw [← hi (2 * a) (by positivity)]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      simp only [hX, sq, ← Real.exp_add]
      ring_nf
    have h1 : Integrable X P := .of_integral_ne_zero (hX1 ▸ (hG a).ne')
    have h2 : Integrable (fun ω ↦ X ω ^ 2) P := .of_integral_ne_zero (hX2 ▸ (hG (2 * a)).ne')
    have hmem : MemLp X 2 P := (memLp_two_iff_integrable_sq h1.aestronglyMeasurable).2 h2
    have h := variance_nonneg X P
    rw [variance_eq_sub hmem] at h
    simp only [Pi.pow_apply] at h
    rw [hX1, hX2] at h
    rw [le_div_iff₀ (pow_pos (hG a) 2)]
    exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg q)

/-- **The curve of each name can be fitted.** For a survival curve `Q` which is continuously
differentiable and positive with `Q 0 = 1`, and with `Q / G(a, ·)` nonincreasing, there are
continuous `Zⁱ ≥ 0` under which each name survives `T` with probability `Q T`. -/
theorem exists_fit (hκ : 0 < κ) (hm : 0 < m) (hy₀ : 0 ≤ y₀)
    (hN : IsPoissonRandomMeasure N (referenceIntensity (ℓ • expMeasure m⁻¹)) P) (ha : 0 ≤ a)
    {Q : ℝ → ℝ} (hQ : ContDiffOn ℝ 1 Q (Ici 0)) (hQ0 : Q 0 = 1) (hQpos : ∀ t, 0 ≤ t → 0 < Q t)
    (hanti : AntitoneOn (fun t ↦ Q t / jumpFactorTransform κ ℓ m y₀ a t) (Ici 0)) :
    ∃ Z : Fin 2 → ℝ≥0 → ℝ, (∀ i, Continuous (Z i) ∧ ∀ t, 0 ≤ Z i t) ∧ ∀ i (T : ℝ≥0),
      (P.prod (Measure.pi fun _ : Fin 2 ↦ expMeasure 1)) {p | (T : WithTop ℝ≥0)
        < jointDefaultTime (fun i ↦ driftPath (commonJumpIntensity κ y₀ N (fun _ ↦ a) Z i)) i p}
      = ENNReal.ofReal (Q T) :=
  (existsUnique_commonJump_survival_eq (a := fun _ : Fin 2 ↦ a) (Q := fun _ ↦ Q) hκ hm hy₀ hN
    (fun _ ↦ ha) (fun _ ↦ hQ) (fun _ ↦ hQ0) (fun _ ↦ hQpos) (fun _ ↦ hanti)).exists

end MathFinLib.Examples.SharedJumpFirstDefault
