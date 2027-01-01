/-
Copyright (c) 2026 Andreas Löffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andreas Löffler
-/
module

public import MathFinLib

/-!
# A finite firm whose tax shield rate equals its payout yield

For a GBM unlevered value, use `gbmValue_wacc_from_gains` with a supplied common
equivalent discounted-gains martingale measure and the stated cash-flow and
regularity hypotheses. When `τ * r * l = d`, the terminal payment contributes
the current unlevered value and interim payments add `d` times that value per
year remaining. A yield of 4% over five years gives a total of 1.2 times the
current unlevered value (at time zero, `1.2 V₀ᵁ`).

The values at the liquidation horizon are measured before final settlement:
the common terminal value is paid once, separately from the interim payout
integral. No existence of the common pricing measure is asserted.
-/

@[expose] public section

namespace MathFinLib.Examples.ContinuousDCF

open MeasureTheory ProbabilityTheory MathFinLib.DCF.ContinuousTCF
open MathFinLib.DCF.ContinuousTCF renaming gbmValue → unleveredValue
open scoped NNReal

variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
  {F : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ} [IsFilteredPreBrownian X F P]
  (L A_U A_L : ℝ≥0 → Ω → ℝ) (V₀ μ σ d r τ l : ℝ) {t T : ℝ≥0}
  (ht : t ≤ T) (hrate : τ * r * l = d)
  (hQmarket :
    IsEMM F P
      (MathFinLib.DCF.Continuous.gains
        (fun s => uplift (-(fun _ : ℝ => r)) 0 (s : ℝ) • unleveredValue V₀ μ σ X s) A_U) T Q ∧
    IsEMM F P
      (MathFinLib.DCF.Continuous.gains
        (fun s => uplift (-(fun _ : ℝ => r)) 0 (s : ℝ) • L s) A_L) T Q)
  (hA_U : ∀ s ω, A_U s ω =
    ∫ z in (0 : ℝ)..(s : ℝ),
      uplift (-(fun _ : ℝ => r)) 0 (z.toNNReal : ℝ) *
        (d * unleveredValue V₀ μ σ X z.toNNReal ω))
  (hQvalueInt : ∀ s ≤ T, Integrable
    (fun ω => Real.exp (-r * (s : ℝ)) * unleveredValue V₀ μ σ X s ω) Q)
  (hQflowPath : ∀ s u, s ≤ u → u ≤ T → ∀ ω,
    IntervalIntegrable
      (fun z => Real.exp (-r * z) * (d * unleveredValue V₀ μ σ X z.toNNReal ω))
      volume (s : ℝ) (u : ℝ))
  (hVersions : HasConditionalFlowVersions F Q (unleveredValue V₀ μ σ X) r d T)
  (ha : StronglyMeasurable[F t] (A_L t)) (hi : Integrable (A_L t) Q)
  (hA : ∀ s ω, A_L s ω =
    ∫ z in (0 : ℝ)..(s : ℝ),
      uplift (-(fun _ : ℝ => r)) 0 (z.toNNReal : ℝ) *
          (d * unleveredValue V₀ μ σ X z.toNNReal ω) +
        τ * r * l * (uplift (-(fun _ : ℝ => r)) 0 (z.toNNReal : ℝ) * L z.toNNReal ω))
  (hpath : ∀ ω, IntervalIntegrable
    (fun z => uplift (-(fun _ : ℝ => r)) 0 (z.toNNReal : ℝ) *
        (d * unleveredValue V₀ μ σ X z.toNNReal ω) +
      τ * r * l * (uplift (-(fun _ : ℝ => r)) 0 (z.toNNReal : ℝ) * L z.toNNReal ω))
    volume 0 (T : ℝ))
  (hintegrable : ∀ s ∈ Set.Icc (t : ℝ) (T : ℝ),
    Integrable (fun ω =>
      uplift (-(fun _ : ℝ => r)) 0 (s.toNNReal : ℝ) * L s.toNNReal ω) Q)
  (y : ℝ → Ω → ℝ)
  (hy : ∀ s ∈ Set.Icc (t : ℝ) (T : ℝ),
    y s =ᵐ[Q] Q[uplift (-(fun _ : ℝ => r)) 0 s • L s.toNNReal | F t])
  (hcy : ∀ᵐ ω ∂Q, Continuous (fun s => y s ω))
  (hterminal : L T =ᵐ[Q] unleveredValue V₀ μ σ X T)
  (hf :
    let ν := volume.restrict (Set.Ioc (t : ℝ) (T : ℝ))
    Integrable (fun z : Ω × ℝ =>
      uplift (-(fun _ : ℝ => r)) 0 (z.2.toNNReal : ℝ) *
          (d * unleveredValue V₀ μ σ X z.2.toNNReal z.1) +
        τ * r * l * (uplift (-(fun _ : ℝ => r)) 0 (z.2.toNNReal : ℝ) * L z.2.toNNReal z.1))
      (Q.prod ν))

include ht hrate hQmarket hA_U hQvalueInt hQflowPath hVersions ha hi hA hpath
  hintegrable hy hcy hterminal hf

/-- If the payout yield equals the interest tax saving per unit of levered value,
the finite-horizon WACC formula gives a multiple linear in the remaining lifetime. -/
theorem value_of_equal_rates :
    ∀ᵐ ω ∂Q, L t ω = (1 + d * ((T : ℝ) - (t : ℝ))) * unleveredValue V₀ μ σ X t ω := by
  have : IsProbabilityMeasure P :=
    (IsFilteredPreBrownian.toIsPreBrownianReal (X := X) (𝓕 := F)
      (P := P)).isGaussianProcess.isProbabilityMeasure
  let p := fun (s : ℝ) (ω : Ω) =>
    Real.exp (μ * (s - (t : ℝ))) * unleveredValue V₀ μ σ X t ω
  have hp (s : ℝ) (hs : s ∈ Set.Icc (t : ℝ) (T : ℝ)) :
      p s =ᵐ[P] P[unleveredValue V₀ μ σ X s.toNNReal | F t] := by
    have hs0 := t.coe_nonneg.trans hs.1
    have hts : t ≤ s.toNNReal := by
      change (t : ℝ) ≤ (s.toNNReal : ℝ)
      rw [Real.coe_toNNReal _ hs0]
      exact hs.1
    have h := gbmValue_condExp (P := P) (𝓕 := F) (X := X) V₀ μ σ hts
    rw [Real.coe_toNNReal _ hs0] at h
    exact h.symm
  have hc : ∀ᵐ ω ∂Q, Continuous (fun s => p s ω) := by
    apply Filter.Eventually.of_forall
    intro ω
    unfold p
    fun_prop
  have hval := gbmValue_wacc_from_gains L A_U A_L V₀ μ σ d r τ l ht
    hQmarket hA_U hQvalueInt hQflowPath hVersions ha hi hA hpath hintegrable y hy hcy
    p hp hc hterminal hf
  filter_upwards [hval] with ω h
  have hdisc (s : ℝ) :
      Real.exp (-μ * (s - (t : ℝ))) * p s ω = unleveredValue V₀ μ σ X t ω := by
    unfold p
    rw [← mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul]
  rw [h, hrate, add_sub_cancel_right, hdisc]
  have hflow (s : ℝ) :
      Real.exp (-μ * (s - (t : ℝ))) * (d * p s ω) = d * unleveredValue V₀ μ σ X t ω := by
    rw [mul_left_comm, hdisc]
  simp_rw [hflow]
  rw [intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- With a four percent payout yield and five years to liquidation at inception,
the initial levered value is 120% of the initial unlevered value under the common gains measure. -/
theorem five_year_multiple (hd : d = 0.04) (ht₀ : t = 0)
    (hyears : (T : ℝ) - (t : ℝ) = 5) :
    ∀ᵐ ω ∂Q, L 0 ω = 1.2 * V₀ := by
  have hfactor : 1 + d * ((T : ℝ) - (t : ℝ)) = 1.2 := by
    rw [hd, hyears]
    norm_num
  have hval := value_of_equal_rates (L := L) (A_U := A_U) (A_L := A_L)
    (V₀ := V₀) (μ := μ) (σ := σ) (d := d) (r := r) (τ := τ) (l := l) (y := y)
    ht hrate hQmarket hA_U hQvalueInt hQflowPath hVersions ha hi hA hpath
    hintegrable hy hcy hterminal hf
  have hX₀ : ∀ᵐ ω ∂P, X 0 ω = 0 :=
    (IsFilteredPreBrownian.toIsPreBrownianReal (X := X) (𝓕 := F)
      (P := P)).eval_zero_ae_eq_zero
  filter_upwards [hval, hQmarket.1.ac.ae_le hX₀] with ω h hzero
  rw [hfactor, ht₀] at h
  simpa [MathFinLib.DCF.ContinuousTCF.gbmValue, MathFinLib.gbmValue, hzero] using h

end MathFinLib.Examples.ContinuousDCF
