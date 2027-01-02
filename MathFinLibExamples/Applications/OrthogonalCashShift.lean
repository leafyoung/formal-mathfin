/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# Adding a fixed maturity payment does not change the drifted hedge

In the small-energy Föllmer–Schweizer market, consider a fixed cash payment added to a claim.
Every stochastic-integral gain starts at zero and has zero physical mean, so the cash is
orthogonal to the terminal gain space. Even with drift, both claims select the same unique
terminal martingale gain. The drift is a function of this gain, so it is unchanged too.

## What the library supplies

* `terminalIntegralSpace`: the closed maturity-measurable gain space.
* `driftRepresentative`: a zero-initial square-integrable martingale realizing any gain.
* `existsUnique_follmerSchweizerTerminalGain`: uniqueness in the drifted fixed-point problem.

## Source

A cash-translation property of the Föllmer–Schweizer decomposition.
-/

@[expose] public section

open MathFinLib MeasureTheory ProbabilityTheory Set
open scoped NNReal InnerProductSpace

namespace MathFinLib.Examples.OrthogonalCashShift

variable {Ω ι : Type*} [Fintype ι] {m : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsComplete P] [𝓕.IsRightContinuous]
  {S : ι → ℝ≥0 → Ω → ℝ} {L D : ℝ≥0 → Ω → ℝ} {T c : ℝ≥0}

/-- A deterministic maturity payment changes the residual, but not the unique selected gain.
This applies to any finite vector of traded martingales covered by the small-energy theorem. -/
theorem same_gain_after_cash_payment (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (hL : IsLocallySquareIntegrable L 𝓕 P) (hLa : StronglyAdapted 𝓕 L)
    (hLc : ∀ w, IsCadlag (L · w)) (hD : IsPredictableBracket 𝓕 P L L D)
    (hcap : ∀ᵐ w ∂P, D T w ≤ c) (hc : c < 1) (ξ : Lp ℝ 2 P) (k : ℝ) :
    let G := terminalIntegralSpace P hS T
    let cash := (memLp_const (μ := P) (p := 2) k).toLp (fun _ : Ω ↦ k)
    let drift := follmerSchweizerTerminalDrift hS hL hLa hLc hD hcap
    ∃! y : G, (ξ - drift y - y.val ∈ Gᗮ) ∧ (ξ + cash - drift y - y.val ∈ Gᗮ) := by
  let G := terminalIntegralSpace P hS T
  let cash := (memLp_const (μ := P) (p := 2) k).toLp (fun _ : Ω ↦ k)
  let drift := follmerSchweizerTerminalDrift hS hL hLa hLc hD hcap
  have hcash : cash ∈ Gᗮ := by
    refine (Submodule.mem_orthogonal _ _).2 fun w hw ↦ ?_
    let r := driftRepresentative hS hL hLa hLc hD hcap (⟨w, hw⟩ : G)
    have he : (∫ z, r.gain T z ∂P) = 0 := by
      have h := (r.squareIntegrable.martingale.setIntegral_eq (zero_le (a := T))
        MeasurableSet.univ).symm
      rw [setIntegral_univ, setIntegral_univ, integral_congr_ae r.integral.zero_ae_eq,
        integral_zero] at h
      exact h
    rw [L2.inner_def]
    calc
      _ = ∫ z, r.gain T z * k ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [r.terminal, (memLp_const (μ := P) (p := 2) k).coeFn_toLp] with z h₁ h₂
        change ⟪w z, cash z⟫_ℝ = r.gain T z * k
        rw [← h₁, show cash z = k from h₂]
        simp [mul_comm]
      _ = 0 := by rw [integral_mul_const, he, zero_mul]
  obtain ⟨y, hy, hu⟩ := existsUnique_follmerSchweizerTerminalGain hS hL hLa hLc hD hcap hc ξ
  refine ⟨y, ⟨hy, ?_⟩, fun z hz ↦ hu z hz.1⟩
  change ξ + cash - drift y - y.val ∈ Gᗮ
  rw [show ξ + cash - drift y - y.val = (ξ - drift y - y.val) + cash by abel]
  exact Gᗮ.add_mem hy hcash

end MathFinLib.Examples.OrthogonalCashShift
