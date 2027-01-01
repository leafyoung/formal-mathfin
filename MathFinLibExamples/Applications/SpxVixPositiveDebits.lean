/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib
public import MathFinLibExamples.Applications.SpxVixDeskData

/-!
# A jointly feasible SPX/VIX quote that needs both debits

SPX starts at `1`. Later it takes the values `1/4`, `1/2` and `2` with probabilities `1/4`,
`3/8` and `3/8`. At `τ = 2` the model has constant VIX `√(log 2 / 2)`, with a call struck at
three quarters of that level. The settlement is the model level plus `δ > 0`. With chord
endpoints `1/2` and `2`, the first-date ceiling and the terminal tail both need protection.

## Main definitions

* `jointLaw`, `settlementCoupling`: the calibrated law and its lift to the observed settlement.

## Main results

* `settled_calibration`: exact calibration with mean absolute settlement error `δ` and observed
  call price `modelVix / 4 + δ`.
* `debit_prices`, `net_call_credit`: the two positive debit prices and the exact call credit net
  of the settlement reserve.
* `settled_credit_comparison`: the actual credit lies below the total charge, but above the bill
  with either of the two SPX debits omitted.

## References

* [J. Guyon, *Dispersion-constrained martingale Schrödinger problems and the exact joint S&P 500/VIX
  smile calibration puzzle*][Guyon2024], §§3–4 and §7.

## Tags

SPX, VIX, settlement error, log chord, semistatic hedge, MSC 91G20, MSC 60G42
-/

@[expose] public section

open MeasureTheory Set MathFinLib MathFinLib.SpxVix
open scoped ENNReal

namespace MathFinLib.Examples.SpxVixPositiveDebits

/-- The constant VIX implied by the terminal log-contract price at `τ = 2`. -/
noncomputable def modelVix : ℝ := Real.sqrt (Real.log 2 / 2)

/-- The VIX call is struck at three quarters of its model level. -/
noncomputable def strike : ℝ := 3 * modelVix / 4

private lemma log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

private lemma modelVix_pos : 0 < modelVix := Real.sqrt_pos.2 (by positivity)

private lemma modelVix_sq : modelVix ^ 2 = Real.log 2 / 2 := Real.sq_sqrt (by positivity)

private lemma log_half : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
  rw [one_div, Real.log_inv]

private lemma log_quarter : Real.log (1 / 4 : ℝ) = -2 * Real.log 2 := by
  rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.log_pow, log_half]
  ring

/-- First-date SPX is the normalized forward `1`. -/
noncomputable def firstSPXLaw : Measure ℝ := Measure.dirac 1

/-- The terminal SPX law charges the three stated outcomes in forward units. -/
noncomputable def terminalSPXLaw : Measure ℝ :=
  SpxVixQuoteConflict.atoms (1 / 4) (3 / 8) (1 / 4) (1 / 2) +
    ENNReal.ofReal (3 / 8) • Measure.dirac 2

instance : IsProbabilityMeasure terminalSPXLaw := ⟨by
  simp only [terminalSPXLaw, SpxVixQuoteConflict.atoms, _root_.add_apply, _root_.smul_apply,
    measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (0 : ℝ) ≤ 3 / 8),
    ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 4 + 3 / 8) (by norm_num)]
  norm_num⟩

private lemma integrable_atom (p x : ℝ) (f : ℝ → ℝ) :
    Integrable f (ENNReal.ofReal p • Measure.dirac x) :=
  (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

private lemma integrable_terminalSPXLaw (f : ℝ → ℝ) : Integrable f terminalSPXLaw :=
  ((integrable_atom (1 / 4) (1 / 4) f).add_measure (integrable_atom (3 / 8) (1 / 2) f)).add_measure
    (integrable_atom (3 / 8) 2 f)

private lemma integral_terminalSPXLaw (f : ℝ → ℝ) :
    ∫ y, f y ∂terminalSPXLaw = 1 / 4 * f (1 / 4) + 3 / 8 * f (1 / 2) + 3 / 8 * f 2 := by
  rw [terminalSPXLaw, SpxVixQuoteConflict.atoms,
    integral_add_measure ((integrable_atom _ _ f).add_measure (integrable_atom _ _ f))
      (integrable_atom _ _ f), integral_add_measure (integrable_atom _ _ f) (integrable_atom _ _ f)]
  simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (by norm_num : 0 ≤ (1 / 4 : ℝ)),
    ENNReal.toReal_ofReal (by norm_num : 0 ≤ (3 / 8 : ℝ)), smul_eq_mul]

/-- Both forwards are `1`; the terminal negative log has mean `log 2 / 2`. -/
theorem forward_and_log_price :
    (∫ x, x ∂firstSPXLaw) = 1 ∧ (∫ y, y ∂terminalSPXLaw) = 1 ∧
      (∫ y, -Real.log y ∂terminalSPXLaw) = Real.log 2 / 2 := by
  refine ⟨by simp [firstSPXLaw], ?_, ?_⟩
  · rw [integral_terminalSPXLaw]
    norm_num
  · rw [integral_terminalSPXLaw, log_quarter, log_half]
    ring

/-- The canonical state associated to each terminal index level. -/
noncomputable def state (y : ℝ) : (ℝ × ℝ) × ℝ := ((1, modelVix), y)

private lemma measurable_state : Measurable state := measurable_const.prodMk measurable_id

/-- The three terminal outcomes share the same first-date SPX and VIX. -/
noncomputable def jointLaw : Measure ((ℝ × ℝ) × ℝ) := terminalSPXLaw.map state

instance : IsProbabilityMeasure jointLaw :=
  (Measure.isProbabilityMeasure_map_iff measurable_state.aemeasurable).2 inferInstance

private lemma ae_first_state : ∀ᵐ z ∂jointLaw, z.1 = (1, modelVix) :=
  (ae_map_iff measurable_state.aemeasurable
    (measurableSet_eq_fun measurable_fst measurable_const)).2 (ae_of_all _ (fun _ ↦ rfl))

private lemma condExp_jointLaw {f : ((ℝ × ℝ) × ℝ) → ℝ} (hf : Measurable f) :
    jointLaw[f | info] =ᵐ[jointLaw] fun _ ↦ ∫ y, f (state y) ∂terminalSPXLaw := by
  have hle : info ≤ (inferInstance : MeasurableSpace ((ℝ × ℝ) × ℝ)) := measurable_fst.comap_le
  have hfi : Integrable f jointLaw :=
    (integrable_map_measure hf.aestronglyMeasurable measurable_state.aemeasurable).2
      (integrable_terminalSPXLaw _)
  rw [← integral_map measurable_state.aemeasurable hf.aestronglyMeasurable]
  refine (ae_eq_condExp_of_forall_setIntegral_eq hle hfi
    (fun _ _ _ ↦ (integrable_const _).integrableOn) ?_
    stronglyMeasurable_const.aestronglyMeasurable).symm
  rintro _ ⟨A, _, rfl⟩ -
  by_cases hA : (1, modelVix) ∈ A
  · rw [Measure.restrict_eq_self_of_ae_mem (s := Prod.fst ⁻¹' A)
      (ae_first_state.mono fun z hz ↦ show z.1 ∈ A from hz ▸ hA)]
    simp [jointLaw]
  · rw [Measure.restrict_eq_zero.2 (measure_eq_zero_iff_ae_notMem.2
      (ae_first_state.mono fun z hz ↦ show z.1 ∉ A from hz ▸ hA))]
    simp

/-- On the first-date information, the conditional forward is `1` and the conditional
annualized log-contract mean is `log 2 / 2`. -/
theorem conditional_moments :
    jointLaw[Y | info] =ᵐ[jointLaw] (fun _ ↦ (1 : ℝ)) ∧
      jointLaw[fun z ↦ -(2 / (2 : ℝ)) * Real.log (Y z / X z) | info] =ᵐ[jointLaw]
        (fun _ ↦ Real.log 2 / 2) := by
  refine ⟨?_, ?_⟩
  · have h := condExp_jointLaw (f := Y) measurable_snd
    change jointLaw[Y | info] =ᵐ[jointLaw] (fun _ ↦ ∫ y, y ∂terminalSPXLaw) at h
    simpa only [forward_and_log_price.2.1] using h
  · have hmX : Measurable X := measurable_fst.comp measurable_fst
    have hmY : Measurable Y := measurable_snd
    have hf : Measurable (fun z ↦ -(2 / (2 : ℝ)) * Real.log (Y z / X z)) := by fun_prop
    simpa only [Y, X, state, div_one, div_self (by norm_num : (2 : ℝ) ≠ 0), neg_one_mul,
      forward_and_log_price.2.2] using condExp_jointLaw hf

/-- The law matches the SPX and model VIX marginals and obeys both conditional calibrations. -/
theorem joint_calibrated :
    jointLaw ∈ calibratedLaws 2 firstSPXLaw (Measure.dirac modelVix) terminalSPXLaw := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · change jointLaw.map X = firstSPXLaw
    rw [jointLaw, Measure.map_map (g := X) (measurable_fst.comp measurable_fst) measurable_state]
    change terminalSPXLaw.map (fun _ ↦ (1 : ℝ)) = firstSPXLaw
    simp [Measure.map_const, firstSPXLaw]
  · change jointLaw.map V = Measure.dirac modelVix
    rw [jointLaw, Measure.map_map (g := V) (measurable_snd.comp measurable_fst) measurable_state]
    change terminalSPXLaw.map (fun _ ↦ modelVix) = Measure.dirac modelVix
    simp [Measure.map_const]
  · change jointLaw.map Y = terminalSPXLaw
    rw [jointLaw, Measure.map_map (g := Y) measurable_snd measurable_state]
    exact Measure.map_id
  · exact conditional_moments.1.trans (ae_first_state.mono fun z hz ↦ congrArg Prod.fst hz.symm)
  · exact conditional_moments.2.trans (ae_first_state.mono fun z hz ↦ by
      change Real.log 2 / 2 = z.1.2 ^ 2
      rw [hz, modelVix_sq])

/-- Append the observed level `modelVix + δ` to each state of the calibrated law. -/
noncomputable def settlementCoupling (δ : ℝ) : Measure (((ℝ × ℝ) × ℝ) × ℝ) :=
  jointLaw.map (fun z ↦ (z, modelVix + δ))

/-- The lifted law has precisely the required canonical and observed marginals. -/
theorem settlement_marginals (δ : ℝ) :
    MeasurePreserving Prod.fst (settlementCoupling δ) jointLaw ∧
      MeasurePreserving Prod.snd (settlementCoupling δ) (Measure.dirac (modelVix + δ)) := by
  have hm : Measurable (fun z : (ℝ × ℝ) × ℝ ↦ (z, modelVix + δ)) :=
    measurable_id.prodMk measurable_const
  refine ⟨⟨measurable_fst, ?_⟩, ⟨measurable_snd, ?_⟩⟩
  · rw [settlementCoupling, Measure.map_map measurable_fst hm]
    exact Measure.map_id
  · rw [settlementCoupling, Measure.map_map measurable_snd hm]
    change jointLaw.map (fun _ ↦ modelVix + δ) = Measure.dirac (modelVix + δ)
    simp [Measure.map_const]

/-- Exact settlement calibration: a genuine lift, its mean error, and its observed price. -/
theorem settled_calibration {δ : ℝ} (hδ : 0 < δ) :
    jointLaw ∈ calibratedLaws 2 firstSPXLaw (Measure.dirac modelVix) terminalSPXLaw ∧
      MeasurePreserving Prod.fst (settlementCoupling δ) jointLaw ∧
      MeasurePreserving Prod.snd (settlementCoupling δ) (Measure.dirac (modelVix + δ)) ∧
      (∫ z, |z.2 - V z.1| ∂settlementCoupling δ) = δ ∧
      callTransform (Measure.dirac (modelVix + δ)) strike = modelVix / 4 + δ := by
  obtain ⟨hfst, hsnd⟩ := settlement_marginals δ
  refine ⟨joint_calibrated, hfst, hsnd, ?_, ?_⟩
  · have hm : Measurable (fun z : (ℝ × ℝ) × ℝ ↦ (z, modelVix + δ)) :=
      measurable_id.prodMk measurable_const
    have hv : Measurable V := measurable_snd.comp measurable_fst
    have hf : Measurable (fun z : (((ℝ × ℝ) × ℝ) × ℝ) ↦ |z.2 - V z.1|) := by fun_prop
    rw [settlementCoupling, integral_map hm.aemeasurable hf.aestronglyMeasurable]
    calc
      (∫ z, |modelVix + δ - V z| ∂jointLaw) = ∫ _, δ ∂jointLaw := by
        refine integral_congr_ae (ae_first_state.mono fun z hz ↦ ?_)
        change |modelVix + δ - z.1.2| = δ
        rw [hz, add_sub_cancel_left, abs_of_pos hδ]
      _ = δ := by simp
  · change (∫ v, max (v - strike) 0 ∂Measure.dirac (modelVix + δ)) = _
    rw [integral_dirac, max_eq_left (by unfold strike; linarith [modelVix_pos])]
    unfold strike
    ring

private lemma chord_quarter : logChord 2 (1 / 2) 2 (1 / 4) = Real.log 2 * (4 / 3) := by
  unfold logChord logChordSlope
  rw [log_half]
  ring

private lemma chord_bound_one : logChordVarianceBound 2 (1 / 2) 2 1 = Real.log 2 / 3 := by
  unfold logChordVarianceBound logChord logChordSlope
  rw [Real.log_one, log_half]
  ring

private lemma strike_sq : strike ^ 2 = 9 / 32 * Real.log 2 := by
  unfold strike
  calc
    (3 * modelVix / 4) ^ 2 = (9 / 16) * modelVix ^ 2 := by ring
    _ = _ := by rw [modelVix_sq]; ring

/-- Exact strictly positive prices of the terminal-tail and first-date ceiling debits. -/
theorem debit_prices :
    (∫ y, logChordTail 2 (1 / 2) 2 y ∂terminalSPXLaw) = Real.log 2 * (1 / 6) ∧
      (∫ x, logChordCeilingExcess 2 (1 / 2) 2 strike x ∂firstSPXLaw) = Real.log 2 * (5 / 96) ∧
      0 < Real.log 2 * (1 / 6) ∧ 0 < Real.log 2 * (5 / 96) := by
  refine ⟨?_, ?_, by positivity, by positivity⟩
  · rw [integral_terminalSPXLaw]
    simp only [logChordTail, logChord_left, logChord_right _ (by norm_num : (1 / 2 : ℝ) ≠ 2),
      sub_self, max_self, mul_zero, add_zero, chord_quarter, log_quarter]
    rw [max_eq_left (by linarith [log_two_pos])]
    ring
  · rw [firstSPXLaw, integral_dirac, logChordCeilingExcess, chord_bound_one, strike_sq,
      max_eq_left (by linarith [log_two_pos])]
    ring

/-- The short-call proceeds less the full settlement reserve. -/
theorem net_call_credit {δ : ℝ} (hδ : 0 < δ) :
    (2 * strike) * callTransform (Measure.dirac (modelVix + δ)) strike - (2 * strike) * δ =
      3 * Real.log 2 / 16 := by
  rw [(settled_calibration hδ).2.2.2.2]
  unfold strike
  calc
    _ = (3 / 8) * modelVix ^ 2 := by ring
    _ = _ := by rw [modelVix_sq]; ring

/-- With exact quotes and the exact error bound, the full test does not reject the explicit
calibration. Omitting either debit gives a strict rejection margin on that very same quote. -/
theorem settled_credit_comparison {δ : ℝ} (hδ : 0 < δ) :
    let credit := (2 * strike) * callTransform (Measure.dirac (modelVix + δ)) strike
    let reserve := (2 * strike) * δ
    let terminal := ∫ y, logChordTail 2 (1 / 2) 2 y ∂terminalSPXLaw
    let first := ∫ x, logChordCeilingExcess 2 (1 / 2) 2 strike x ∂firstSPXLaw
    credit < terminal + first + reserve ∧
      first + reserve < credit ∧ terminal + reserve < credit := by
  dsimp only
  obtain ⟨ht, hf, _, _⟩ := debit_prices
  rw [ht, hf]
  have hc := net_call_credit hδ
  exact ⟨by linarith [log_two_pos], by linarith [log_two_pos], by linarith [log_two_pos]⟩

end MathFinLib.Examples.SpxVixPositiveDebits
