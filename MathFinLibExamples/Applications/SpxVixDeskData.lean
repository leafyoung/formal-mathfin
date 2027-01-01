/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# Shared synthetic SPX desk inputs

The first index level is one and the terminal levels are one half and two, with weights two
thirds and one third. These definitions and direct weighted-sum identities are fixture inputs
for the independent calibration, quote-verifier and settlement examples. This file does not
claim any pricing or impossibility result about a joint market.

## Tags

SPX, two-state law, synthetic quotes, MSC 91G20
-/

@[expose] public section

open MeasureTheory Set MathFinLib MathFinLib.SpxVix
open scoped ENNReal

namespace MathFinLib.Examples.SpxVixQuoteConflict

/-- A measure with the indicated masses at two states. -/
noncomputable def atoms {α : Type*} [MeasurableSpace α] (p q : ℝ) (x y : α) : Measure α :=
  ENNReal.ofReal p • Measure.dirac x + ENNReal.ofReal q • Measure.dirac y

/-- Two atoms with nonnegative weights adding to one are a probability law. -/
lemma prob_atoms {α : Type*} [MeasurableSpace α] {p q : ℝ} (x y : α)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hsum : p + q = 1) : IsProbabilityMeasure (atoms p q x y) := ⟨by
  simp only [atoms, _root_.add_apply, _root_.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add hp hq, hsum, ENNReal.ofReal_one]⟩

private lemma integrable_atom {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (p : ℝ) (x : α) (f : α → ℝ) : Integrable f (ENNReal.ofReal p • Measure.dirac x) :=
  (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

/-- Every real payoff on a finite two-atom law is integrable. -/
lemma integrable_atoms {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (p q : ℝ) (x y : α) (f : α → ℝ) : Integrable f (atoms p q x y) :=
  (integrable_atom p x f).add_measure (integrable_atom q y f)

/-- The integral against a two-atom law is the weighted sum of its two payoff values. -/
lemma integral_atoms {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {p q : ℝ} {x y : α} (f : α → ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∫ z, f z ∂atoms p q x y = p * f x + q * f y := by
  rw [atoms, integral_add_measure (integrable_atom p x f) (integrable_atom q y f),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal hp, ENNReal.toReal_ofReal hq, smul_eq_mul, smul_eq_mul]

lemma ae_atoms {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {p q : ℝ} {x y : α} {P : α → Prop} (hx : P x) (hy : P y) :
    ∀ᵐ z ∂atoms p q x y, P z := by
  rw [atoms, ae_add_measure_iff]
  exact ⟨Measure.ae_smul_measure (by simpa [ae_dirac_eq] using hx) _,
    Measure.ae_smul_measure (by simpa [ae_dirac_eq] using hy) _⟩

/-- The annualized variance-swap strike implied by the two SPX laws at `τ = 2`. -/
noncomputable def D : ℝ := Real.log 2 / 3

lemma log_half : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
  rw [one_div, Real.log_inv]

/-- First-date SPX is the normalized forward `1`. -/
noncomputable def firstSPXLaw : Measure ℝ := Measure.dirac 1

/-- Second-date SPX is `1/2` or `2`, with probabilities `2/3` and `1/3`. -/
noncomputable def terminalSPXLaw : Measure ℝ := atoms (2 / 3) (1 / 3) (1 / 2) 2

instance : IsProbabilityMeasure terminalSPXLaw :=
  prob_atoms (p := 2 / 3) (q := 1 / 3) (1 / 2) 2 (by norm_num) (by norm_num) (by norm_num)

lemma integrable_terminalSPXLaw (f : ℝ → ℝ) : Integrable f terminalSPXLaw :=
  integrable_atoms (2 / 3) (1 / 3) (1 / 2) 2 f

lemma integral_terminalSPXLaw (f : ℝ → ℝ) :
    ∫ y, f y ∂terminalSPXLaw = 2 / 3 * f (1 / 2) + 1 / 3 * f 2 :=
  integral_atoms (p := 2 / 3) (q := 1 / 3) f (by norm_num) (by norm_num)

/-- The terminal law respects the contractual floor and cap. -/
theorem terminal_support : ∀ᵐ y ∂terminalSPXLaw, y ∈ Icc (1 / 2 : ℝ) 2 :=
  ae_atoms (p := 2 / 3) (q := 1 / 3) (x := 1 / 2) (y := 2) (P := (· ∈ Icc (1 / 2 : ℝ) 2))
    (by norm_num [mem_Icc]) (by norm_num [mem_Icc])

lemma first_support : ∀ᵐ x ∂firstSPXLaw, x ∈ ({1} : Set ℝ) := by
  simp [firstSPXLaw]

/-- Calls struck at the contractual index floor and cap have prices `1/2` and `0`, at both
dates. The terminal call at the interior strike `1` has price `1/3`. -/
theorem spx_butterfly_legs :
    callTransform firstSPXLaw (1 / 2) = 1 / 2 ∧ callTransform firstSPXLaw 1 = 0 ∧
      callTransform firstSPXLaw 2 = 0 ∧ callTransform terminalSPXLaw (1 / 2) = 1 / 2 ∧
      callTransform terminalSPXLaw 1 = 1 / 3 ∧ callTransform terminalSPXLaw 2 = 0 := by
  change (∫ x, max (x - 1 / 2) 0 ∂Measure.dirac (1 : ℝ)) = 1 / 2 ∧
    (∫ x, max (x - 1) 0 ∂Measure.dirac (1 : ℝ)) = 0 ∧
    (∫ x, max (x - 2) 0 ∂Measure.dirac (1 : ℝ)) = 0 ∧
    (∫ y, max (y - 1 / 2) 0 ∂terminalSPXLaw) = 1 / 2 ∧
    (∫ y, max (y - 1) 0 ∂terminalSPXLaw) = 1 / 3 ∧
    (∫ y, max (y - 2) 0 ∂terminalSPXLaw) = 0
  simp only [integral_dirac, integral_terminalSPXLaw]
  norm_num [max_def]

/-- The scaled terminal negative-log leg has value `D`; the first-date log is zero. -/
theorem spx_scaledLog_eq_D : (∫ y, -(2 / (2 : ℝ)) * Real.log y ∂terminalSPXLaw) = D := by
  rw [integral_terminalSPXLaw, log_half]
  unfold D
  ring

/-- In addition to the martingale forward, the SPX law prices a nontrivial strike-`1` call
at `1/3`. -/
theorem spx_forward_and_call : (∫ y, y ∂terminalSPXLaw) = 1 ∧
    callTransform terminalSPXLaw 1 = 1 / 3 := by
  constructor
  · rw [integral_terminalSPXLaw]
    norm_num
  · change (∫ y, max (y - 1) 0 ∂terminalSPXLaw) = 1 / 3
    rw [integral_terminalSPXLaw]
    norm_num [max_def]

end MathFinLib.Examples.SpxVixQuoteConflict
