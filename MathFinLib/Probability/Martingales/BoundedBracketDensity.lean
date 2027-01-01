/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Martingales.BMOMartingale
public import MathFinLib.Probability.Martingales.Semimartingale.DensityProcess

/-!
# Exponential densities of continuous martingales with capped brackets

If a continuous local martingale starts at zero and its quadratic variation is bounded by `K`
at the horizon, its stopped Doléans exponential is a true martingale. Scaling the martingale
before exponentiating gives finite positive integer moments, with bounds independent of any
Brownian representation or volatility coefficient. The terminal exponential defines an
equivalent probability law with that stopped density process.

## Main results

* `IsLocalBracket.const_mul`: the bracket scales by the square of the constant.
* `IsLocalBracket.martingale_exp_of_terminal_le`: bounded-bracket martingale exponentials.
* `IsLocalBracket.integral_pow_exp_le_of_terminal_le`: the bound `exp ((n² - n) K / 2)`.
* `IsLocalBracket.isDensityProcess_exp_of_terminal_le`: the equivalent law and normalized density.

## References

* [Kazamaki, *Continuous Exponential Martingales and BMO*][Kazamaki1994], Chapter 2.

## Tags

stochastic exponential, equivalent probability measure, quadratic variation, MSC 60G44, MSC 60H05
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace MathFinLib.IsLocalBracket

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}
  {M A : ℝ≥0 → Ω → ℝ}

/-- Multiplying the martingale by `a` multiplies its bracket by `a²`. -/
theorem const_mul [IsFiniteMeasure P] (hA : IsLocalBracket 𝓕 P M A) (a : ℝ) :
    IsLocalBracket 𝓕 P (fun t ω ↦ a * M t ω) (fun t ω ↦ a ^ 2 * A t ω) where
  adapted t := (hA.adapted t).const_mul _
  continuous ω := (hA.continuous ω).const_mul _
  mono ω _ _ h := mul_le_mul_of_nonneg_left (hA.mono ω h) (sq_nonneg a)
  zero ω := by rw [hA.zero, mul_zero]
  localMartingale := by
    have h := hA.localMartingale.mul_of_measurable_bot (g := fun _ ↦ a ^ 2) measurable_const
    convert h using 1
    funext t ω
    ring

variable [IsProbabilityMeasure P] [𝓕.IsComplete P] {T K : ℝ≥0}

/-- An almost sure bound on terminal quadratic variation suffices for the stopped stochastic
exponential to be a martingale; the bound need not be small. -/
theorem martingale_exp_of_terminal_le (hA : IsLocalBracket 𝓕 P M A)
    (hM : IsLocalMartingale M 𝓕 P) (hMa : StronglyAdapted 𝓕 M)
    (hMc : ∀ ω, Continuous (M · ω)) (h0 : ∀ ω, M 0 ω = 0) (hK : ∀ᵐ ω ∂P, A T ω ≤ K) :
    Martingale (fun t ω ↦ Real.exp (M (min t T) ω - A (min t T) ω / 2)) 𝓕 P := by
  refine (hA.martingale_exp_of_condMeanLE hM hMa hMc h0 (K := (K : ℝ≥0∞)) (by simp) ?_).1
  intro t _ F _
  calc
    _ ≤ ∫⁻ _ in F, (K : ℝ≥0∞) ∂P := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_of_ae hK] with ω hw
      rw [← ENNReal.ofReal_coe_nnreal]
      apply ENNReal.ofReal_le_ofReal
      exact (sub_le_self _ (hA.zero ω ▸ hA.mono ω (zero_le (a := t)))).trans hw
    _ = _ := by simp

/-- The `n`th power of the terminal density is integrable and has expectation at most
`exp ((n² - n) K / 2)` for each positive integer `n`. -/
theorem integral_pow_exp_le_of_terminal_le (hA : IsLocalBracket 𝓕 P M A)
    (hM : IsLocalMartingale M 𝓕 P) (hMa : StronglyAdapted 𝓕 M)
    (hMc : ∀ ω, Continuous (M · ω)) (h0 : ∀ ω, M 0 ω = 0) (hK : ∀ᵐ ω ∂P, A T ω ≤ K)
    {n : ℕ} (hn : 1 ≤ n) :
    Integrable (fun ω ↦ Real.exp (M T ω - A T ω / 2) ^ n) P ∧
      ∫ ω, Real.exp (M T ω - A T ω / 2) ^ n ∂P ≤
        Real.exp (((n : ℝ) ^ 2 - n) * K / 2) := by
  let q : ℝ := n
  let a := (q ^ 2 - q) / 2
  let Z (t : ℝ≥0) (ω : Ω) := Real.exp (q * M (min t T) ω - q ^ 2 * A (min t T) ω / 2)
  have hz : Martingale Z 𝓕 P := by
    exact (hA.const_mul q).martingale_exp_of_terminal_le
      (hM.mul_of_measurable_bot (g := fun _ ↦ q) measurable_const)
      (fun t ↦ (hMa t).const_mul q) (fun ω ↦ (hMc ω).const_mul q)
      (fun ω ↦ by simp [h0]) (K := (n : ℝ≥0) ^ 2 * K) (by
        filter_upwards [hK] with ω hw
        simpa [q] using mul_le_mul_of_nonneg_left hw (sq_nonneg q))
  have hmean : ∫ ω, Z T ω ∂P = 1 := by
    simpa [Z, h0, hA.zero] using (hz.setIntegral_eq (zero_le (a := T)) MeasurableSet.univ).symm
  have hq : 1 ≤ q := by
    dsimp [q]
    exact_mod_cast hn
  have ha : 0 ≤ a := by
    dsimp [a]
    nlinarith [mul_nonneg (show 0 ≤ q by linarith) (sub_nonneg.mpr hq)]
  have hdom : ∀ᵐ ω ∂P,
      Real.exp (M T ω - A T ω / 2) ^ n ≤ Real.exp (a * K) * Z T ω := by
    filter_upwards [hK] with ω hw
    simp only [Z, min_self]
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left hw ha
    calc
      q * (M T ω - A T ω / 2) = a * A T ω + (q * M T ω - q ^ 2 * A T ω / 2) := by
        dsimp [a]
        ring
      _ ≤ _ := add_le_add_left h _
  have hm : AEStronglyMeasurable (fun ω ↦ Real.exp (M T ω - A T ω / 2) ^ n) P := by
    have hs : StronglyMeasurable[𝓕 T] (fun ω ↦ M T ω - A T ω / 2) := by
      simp only [div_eq_mul_inv]
      change StronglyMeasurable[𝓕 T] (M T - fun ω ↦ A T ω * (2 : ℝ)⁻¹)
      exact (hMa T).sub ((hA.adapted T).mul_const ((2 : ℝ)⁻¹))
    exact (((Real.continuous_exp.comp_stronglyMeasurable hs).pow n).mono
      (𝓕.le T)).aestronglyMeasurable
  have hi := (hz.integrable T).const_mul (Real.exp (a * K))
  have hreal : Integrable (fun ω ↦ Real.exp (M T ω - A T ω / 2) ^ n) P := by
    refine hi.mono' hm (hdom.mono fun ω hw ↦ ?_)
    simpa only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (Real.exp_pos _).le n)] using hw
  refine ⟨hreal, (integral_mono_ae hreal hi hdom).trans_eq ?_⟩
  rw [integral_const_mul, hmean, mul_one]
  congr 1
  dsimp [a, q]
  ring

/-- The terminal stochastic exponential defines an equivalent probability measure, with the
stopped exponential as its density process. This does not assume a Brownian representation. -/
theorem isDensityProcess_exp_of_terminal_le (hA : IsLocalBracket 𝓕 P M A)
    (hM : IsLocalMartingale M 𝓕 P) (hMa : StronglyAdapted 𝓕 M)
    (hMc : ∀ ω, Continuous (M · ω)) (h0 : ∀ ω, M 0 ω = 0) (hK : ∀ᵐ ω ∂P, A T ω ≤ K) :
    let Z := fun t ω ↦ Real.exp (M (min t T) ω - A (min t T) ω / 2)
    let Q := P.withDensity (fun ω ↦ ENNReal.ofReal (Z T ω))
    IsEquivProbMeasure P Q ∧ IsDensityProcess 𝓕 P Q Z := by
  let Z (t : ℝ≥0) (ω : Ω) := Real.exp (M (min t T) ω - A (min t T) ω / 2)
  have hz : Martingale Z 𝓕 P := hA.martingale_exp_of_terminal_le hM hMa hMc h0 hK
  have hmean : ∫ ω, Z T ω ∂P = 1 := by
    simpa [Z, h0, hA.zero] using (hz.setIntegral_eq (zero_le (a := T)) MeasurableSet.univ).symm
  refine ⟨isEquivProbMeasure_withDensity P (fun _ ↦ Real.exp_pos _) (hz.integrable T) hmean, ?_⟩
  have hc (ω : Ω) : Continuous (Z · ω) :=
    Real.continuous_exp.comp (((hMc ω).sub ((hA.continuous ω).div_const 2)).comp
      (continuous_id.min continuous_const))
  have hf : (fun t ↦ Z (min t T)) = Z := funext₂ fun t ω ↦ by
    simp only [Z, min_assoc, min_self]
  simpa only [hf] using isDensityProcess_min hz (fun ω ↦ (hc ω).isCadlag)
    (fun _ _ ↦ (Real.exp_pos _).le) T

end MathFinLib.IsLocalBracket
