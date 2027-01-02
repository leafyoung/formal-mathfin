/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib
public import MathFinLibExamples.Applications.SpxVixDeskData

/-!
# Synthetic SPX and VIX quotes that cannot be priced together

SPX starts at `1` and its later law has masses `2/3` and `1/3` at `1/2` and `2`. The later
strike-`1` call costs `1/3`, and the variance-swap strike at `τ = 2` is `D = log 2 / 3`. The
VIX desk puts half its mass at each of `0` and `√(2D)`, matching the variance-swap strike but
pricing the strike-`√D` call strictly above zero. A finite bid–ask spread contains that price.
The contractual SPX floor and cap yield a strictly profitable quote certificate across the two
books. The quotes are synthetic; the floor and cap are assumptions, not empirical claims.

## Main results

* `spx_calibrated`: a two-state martingale/log-contract model for the SPX desk.
* `varianceSwap_matched`, `vix_call_strictly_inside_spread`: the VIX desk's moments and quote.
* `joint_quote_conflict`: no calibrated law respecting the contractual SPX region and the relevant
  moment conditions prices the VIX quote inside its spread. The model can choose the terminal SPX
  and VIX marginals freely within these conditions, and can be constrained by additional quotes.
* `synthetic_marginals_incompatible`: in particular the two specified desk models cannot be joined.
* `exercise_margin`, `certificate_upfront_credit`: the positive exercise residual and upfront
  credit, respectively.
* `settlement_quote_conflict`, `settlement_bid_boundary_feasible`: rejection with positive
  tail and error reserves, and an exact feasible control at zero residual margin.

## References

* [J. Guyon, *Dispersion-constrained martingale Schrödinger problems and the exact joint S&P 500/VIX
  smile calibration puzzle*][Guyon2024], §§3–4, §7 and Appendix B.

## Tags

SPX, VIX, quote conflict, variance swap, semistatic hedging, MSC 91G20, MSC 60G42
-/

@[expose] public section

open MeasureTheory Set MathFinLib MathFinLib.SpxVix
open scoped ENNReal

namespace MathFinLib.Examples.SpxVixQuoteConflict

private lemma map_atoms {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β} (hf : Measurable f) (p q : ℝ) (x y : α) :
    (atoms p q x y).map f = atoms p q (f x) (f y) := by
  rw [atoms, Measure.map_add _ _ hf, Measure.map_smul, Measure.map_smul,
    Measure.map_dirac' hf, Measure.map_dirac' hf, atoms]
  all_goals exact hf.aemeasurable

private lemma atoms_same {α : Type*} [MeasurableSpace α] {p q : ℝ} (x : α)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hsum : p + q = 1) : atoms p q x x = Measure.dirac x := by
  rw [atoms, ← add_smul, ← ENNReal.ofReal_add hp hq, hsum, ENNReal.ofReal_one, one_smul]

/-- The VIX call strike used in the certificate. -/
noncomputable def strike : ℝ := Real.sqrt D

/-- The nonzero VIX level quoted by the VIX desk's two-state model. -/
noncomputable def highVix : ℝ := Real.sqrt (2 * D)

private lemma D_pos : 0 < D := div_pos (Real.log_pos (by norm_num)) (by norm_num)

private lemma strike_pos : 0 < strike := Real.sqrt_pos.2 D_pos

private lemma strike_sq : strike ^ 2 = D := Real.sq_sqrt D_pos.le

private lemma strike_lt_highVix : strike < highVix :=
  Real.sqrt_lt_sqrt D_pos.le (by linarith [D_pos])

/-- The VIX desk uses two equally likely values, `0` and `√(2D)`. -/
noncomputable def vixLaw : Measure ℝ := atoms (1 / 2) (1 / 2) 0 highVix

/-- The SPX desk's feasible model has constant first-date state `(1, √D)` and the two terminal
index outcomes. The constant volatility follows from that desk's log-contract price. -/
noncomputable def spxLaw : Measure ((ℝ × ℝ) × ℝ) :=
  atoms (2 / 3) (1 / 3) ((1, strike), 1 / 2) ((1, strike), 2)

instance : IsProbabilityMeasure vixLaw :=
  prob_atoms (p := 1 / 2) (q := 1 / 2) 0 highVix (by norm_num) (by norm_num) (by norm_num)

instance : IsProbabilityMeasure spxLaw :=
  prob_atoms (p := 2 / 3) (q := 1 / 3) ((1, strike), 1 / 2) ((1, strike), 2)
    (by norm_num) (by norm_num) (by norm_num)

private lemma integral_vixLaw (f : ℝ → ℝ) :
    ∫ v, f v ∂vixLaw = 1 / 2 * f 0 + 1 / 2 * f highVix :=
  integral_atoms (p := 1 / 2) (q := 1 / 2) f (by norm_num) (by norm_num)

private lemma integral_spxLaw (f : ((ℝ × ℝ) × ℝ) → ℝ) :
    ∫ ω, f ω ∂spxLaw = 2 / 3 * f ((1, strike), 1 / 2) + 1 / 3 * f ((1, strike), 2) :=
  integral_atoms (p := 2 / 3) (q := 1 / 3) f (by norm_num) (by norm_num)

private lemma condExp_spxLaw (f : ((ℝ × ℝ) × ℝ) → ℝ) :
    spxLaw[f | info] =ᵐ[spxLaw] fun _ ↦ ∫ ω, f ω ∂spxLaw := by
  classical
  have hle : info ≤ (inferInstance : MeasurableSpace ((ℝ × ℝ) × ℝ)) := measurable_fst.comap_le
  have hf : Integrable f spxLaw := integrable_atoms (2 / 3) (1 / 3)
    ((1, strike), 1 / 2) ((1, strike), 2) f
  refine (ae_eq_condExp_of_forall_setIntegral_eq hle hf
    (fun _ _ _ ↦ (integrable_const _).integrableOn) ?_
    stronglyMeasurable_const.aestronglyMeasurable).symm
  rintro _ ⟨A, _, rfl⟩ -
  have hr : spxLaw.restrict (Prod.fst ⁻¹' A) = if (1, strike) ∈ A then spxLaw else 0 := by
    by_cases h : (1, strike) ∈ A <;> simp [spxLaw, atoms, restrict_dirac, h]
  rw [hr]
  split_ifs <;> simp

/-- The SPX desk admits a two-state law even with the forward-starting log contract priced via
constant VIX. This law does not attempt to price the other desk's quote. -/
theorem spx_calibrated : spxLaw ∈ calibratedLaws 2 firstSPXLaw (Measure.dirac strike) terminalSPXLaw := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · change spxLaw.map X = firstSPXLaw
    rw [spxLaw, map_atoms (f := X) (measurable_fst.comp measurable_fst)]
    exact atoms_same (p := 2 / 3) (q := 1 / 3) 1 (by norm_num) (by norm_num) (by norm_num)
  · change spxLaw.map V = Measure.dirac strike
    rw [spxLaw, map_atoms (f := V) (measurable_snd.comp measurable_fst)]
    exact atoms_same (p := 2 / 3) (q := 1 / 3) strike (by norm_num) (by norm_num) (by norm_num)
  · change spxLaw.map Y = terminalSPXLaw
    exact map_atoms (measurable_snd : Measurable Y) (2 / 3) (1 / 3) ((1, strike), 1 / 2)
      ((1, strike), 2)
  · have h := condExp_spxLaw Y
    rw [show (∫ ω, Y ω ∂spxLaw) = 1 by
      rw [integral_spxLaw]
      norm_num [Y]] at h
    exact h.trans (ae_atoms (p := 2 / 3) (q := 1 / 3) (x := ((1, strike), 1 / 2))
      (y := ((1, strike), 2)) (P := fun ω ↦ 1 = X ω) rfl rfl)
  · let f : ((ℝ × ℝ) × ℝ) → ℝ := fun ω ↦ -(2 / (2 : ℝ)) * Real.log (Y ω / X ω)
    have h := condExp_spxLaw f
    rw [show (∫ ω, f ω ∂spxLaw) = D by
      rw [integral_spxLaw]
      simp only [f, X, Y, div_one, log_half]
      norm_num [D] <;> ring] at h
    exact h.trans (ae_atoms (p := 2 / 3) (q := 1 / 3) (x := ((1, strike), 1 / 2))
      (y := ((1, strike), 2)) (P := fun ω ↦ D = V ω ^ 2) strike_sq.symm strike_sq.symm)

/-- The SPX log-return and the VIX squared have the same mean `D`. -/
theorem varianceSwap_matched :
    (∫ v, v ^ 2 ∂vixLaw) = D ∧
    -(2 / (2 : ℝ)) * ((∫ y, Real.log y ∂terminalSPXLaw) - ∫ x, Real.log x ∂firstSPXLaw) = D := by
  constructor
  · have hv : highVix ^ 2 = 2 * D :=
      Real.sq_sqrt (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) D_pos.le)
    rw [integral_vixLaw, hv]
    ring
  · rw [integral_terminalSPXLaw, firstSPXLaw, integral_dirac, Real.log_one, log_half]
    norm_num [D] <;> ring

/-- The VIX desk's exact call expectation. -/
noncomputable def mid : ℝ := (highVix - strike) / 2

/-- The quoted bid. -/
noncomputable def bid : ℝ := mid / 2

/-- The quoted ask. -/
noncomputable def ask : ℝ := 3 * mid / 2

/-- The VIX quote is independently feasible: its exact call expectation is the stated midpoint. -/
theorem vix_call_eq_mid : callTransform vixLaw strike = mid := by
  change (∫ v, max (v - strike) 0 ∂vixLaw) = mid
  rw [integral_vixLaw, max_eq_right (sub_nonpos.mpr strike_pos.le),
    max_eq_left (sub_nonneg.mpr strike_lt_highVix.le)]
  unfold mid
  ring

private lemma mid_pos : 0 < mid := div_pos (sub_pos.mpr strike_lt_highVix) (by norm_num)

private lemma bid_pos : 0 < bid := div_pos mid_pos (by norm_num)

/-- The VIX call quote has a strictly positive, finite spread containing its desk's expectation. -/
theorem vix_call_strictly_inside_spread : 0 < bid ∧ bid < callTransform vixLaw strike ∧
    callTransform vixLaw strike < ask := by
  rw [vix_call_eq_mid]
  exact ⟨bid_pos, by unfold bid; linarith [mid_pos], by unfold ask; linarith [mid_pos]⟩

private lemma chord_bound_at_one : logChordVarianceBound 2 (1 / 2) 2 1 = D := by
  unfold logChordVarianceBound logChord logChordSlope D
  rw [Real.log_one, log_half]
  norm_num; ring

/-- The certificate payoff at the high VIX outcome has uniform strictly positive margin across
all terminal SPX levels in the contractual interval, not just the two atoms. -/
theorem exercise_margin {y : ℝ} (hy : y ∈ Icc (1 / 2 : ℝ) 2) :
    0 < (highVix - strike) ^ 2 ∧
    (highVix - strike) ^ 2 ≤ quoteCertificatePayoff 2 (1 / 2) 2 strike ((1, highVix), y) := by
  refine ⟨pow_pos (sub_pos.mpr strike_lt_highVix) _, ?_⟩
  rw [quoteCertificatePayoff_eq_of_lt (ω := ((1, highVix), y)) (show 0 < (1 : ℝ) by norm_num)
    (show 0 < y from (by norm_num : 0 < (1 / 2 : ℝ)).trans_le hy.1) strike_lt_highVix]
  change (highVix - strike) ^ 2 ≤ (highVix - strike) ^ 2 +
    (strike ^ 2 - logChordVarianceBound 2 (1 / 2) 2 1) +
    (logChord 2 (1 / 2) 2 y - (-(2 / (2 : ℝ)) * Real.log y))
  rw [chord_bound_at_one, strike_sq, sub_self, add_zero]
  exact le_add_of_nonneg_right (sub_nonneg.mpr (neg_mul_log_le_logChord (by norm_num)
    (by norm_num) (by norm_num) hy))

/-- The short calls fund the strategy with a strictly positive upfront credit. -/
theorem certificate_upfront_credit : 0 < (2 * strike) * bid := by
  simpa [neg_mul, neg_lt_zero] using quoteCertificate_cost_neg strike_pos bid_pos

/-- Tail protection preserves the strict exercise margin at the high VIX level for every
positive terminal SPX, including prices outside `[1/2, 2]`. -/
theorem exercise_margin_with_tail {y : ℝ} (hy : 0 < y) :
    (highVix - strike) ^ 2 ≤
      quoteCertificatePayoff 2 (1 / 2) 2 strike ((1, highVix), y) + logChordTail 2 (1 / 2) 2 y := by
  rw [quoteCertificatePayoff_eq_of_lt (ω := ((1, highVix), y)) (show 0 < (1 : ℝ) by norm_num)
    hy strike_lt_highVix]
  change (highVix - strike) ^ 2 ≤ (highVix - strike) ^ 2 +
    (strike ^ 2 - logChordVarianceBound 2 (1 / 2) 2 1) +
    (logChord 2 (1 / 2) 2 y - (-(2 / (2 : ℝ)) * Real.log y)) + logChordTail 2 (1 / 2) 2 y
  rw [chord_bound_at_one, strike_sq, sub_self, add_zero, add_assoc]
  exact le_add_of_nonneg_right (show 0 ≤
    (logChord 2 (1 / 2) 2 y - (-(2 / (2 : ℝ)) * Real.log y)) + logChordTail 2 (1 / 2) 2 y from by
      unfold logChordTail
      linarith only [le_max_left (-(2 / (2 : ℝ)) * Real.log y - logChord 2 (1 / 2) 2 y) 0])

/-- The desks cannot be priced together. The conclusion uses the contractual SPX region and the
positive bid, not the atom probabilities of either desk's terminal law. -/
theorem joint_quote_conflict (θ ν : Measure ℝ) [IsProbabilityMeasure θ] [IsProbabilityMeasure ν]
    (hθ : Integrable (fun v ↦ v ^ 2) θ) (hν : ∀ᵐ y ∂ν, y ∈ Icc (1 / 2 : ℝ) 2)
    (hiν : Integrable id ν) (hlogν : Integrable Real.log ν) :
    ¬ ∃ Q ∈ calibratedLaws 2 firstSPXLaw θ ν, callTransform θ strike ∈ Icc bid ask := by
  refine not_exists_calibratedLaw_of_positive_call_bid (a := 1 / 2) (b := 2)
    (by norm_num) (by norm_num) (by norm_num) strike_pos bid_pos first_support ?_
    hν (integrable_dirac (by simp)) hiν (integrable_dirac (by simp)) hlogν hθ
  intro x hx
  rw [mem_singleton_iff] at hx
  subst x
  rw [chord_bound_at_one, strike_sq]
  exact ⟨by norm_num, le_rfl⟩

/-- Alternatively, an ask at half the short-call credit for the tail hedge leaves a strict
conflict, even for terminal SPX laws not supported inside the chord interval. -/
theorem joint_quote_conflict_with_tail (θ ν : Measure ℝ) [IsProbabilityMeasure θ]
    [IsProbabilityMeasure ν] (hθ : Integrable (fun v ↦ v ^ 2) θ) (hν : ∀ᵐ y ∂ν, 0 < y)
    (hiν : Integrable id ν) (hlogν : Integrable Real.log ν) :
    ¬ ∃ Q ∈ calibratedLaws 2 firstSPXLaw θ ν, callTransform θ strike ∈ Icc bid ask ∧
      (∫ y, logChordTail 2 (1 / 2) 2 y ∂ν) ≤ (2 * strike) * bid / 2 := by
  refine not_exists_calibratedLaw_of_logChordTailAsk_lt_callBid strike_pos
    (by linarith only [certificate_upfront_credit]) first_support ?_ hν
    (integrable_dirac (by simp)) hiν (integrable_dirac (by simp)) hlogν hθ
  intro x hx
  rw [mem_singleton_iff] at hx
  subst x
  rw [chord_bound_at_one, strike_sq]
  exact ⟨by norm_num, le_rfl⟩

/-- The synthetic quote still cannot be matched with a quarter of the call proceeds reserved
for the terminal tail and an error allowance of half the bid. The first-date debit has zero price
because the first-date index is fixed at the forward. -/
theorem settlement_quote_conflict (θ ν η : Measure ℝ) [IsProbabilityMeasure θ]
    [IsProbabilityMeasure ν] [IsProbabilityMeasure η] (hθ : Integrable (fun v ↦ v ^ 2) θ)
    (hν : ∀ᵐ y ∂ν, 0 < y) (hiν : Integrable id ν) (hlogν : Integrable Real.log ν)
    (hiη : Integrable id η) :
    ¬ ∃ Q ∈ calibratedLaws 2 firstSPXLaw θ ν, ∃ ρ : Measure (((ℝ × ℝ) × ℝ) × ℝ),
      MeasurePreserving Prod.fst ρ Q ∧ MeasurePreserving Prod.snd ρ η ∧
      (∫ z, |z.2 - V z.1| ∂ρ) ≤ bid / 2 ∧ callTransform η strike ∈ Icc bid ask ∧
      (∫ y, logChordTail 2 (1 / 2) 2 y ∂ν) ≤ (2 * strike) * bid / 4 := by
  have hm : (2 * strike) * bid / 4 + 0 + (2 * strike) * (bid / 2) < (2 * strike) * bid := by
    linarith only [certificate_upfront_credit]
  have h := not_exists_calibratedLaw_of_settlementBid (τ := 2) (a := 1 / 2) (b := 2) (ask := ask)
    strike_pos hm
    (show ∀ᵐ x ∂firstSPXLaw, 0 < x by simp [firstSPXLaw]) hν
    (integrable_dirac (by simp)) hiν (integrable_dirac (by simp)) hlogν hθ hiη
  rintro ⟨Q, hQ, ρ, hfst, hsnd, he, hquote, ht⟩
  exact h ⟨Q, hQ, ρ, hfst, hsnd, he, hquote, ht, by
    change (∫ x, logChordCeilingExcess 2 (1 / 2) 2 strike x ∂Measure.dirac 1) ≤ 0
    rw [integral_dirac]
    simp only [logChordCeilingExcess, chord_bound_at_one, strike_sq, sub_self, max_self, le_refl]⟩

/-- At equality, the bound cannot reject every joint model: keep the exact SPX calibration and
settle at `strike + bid`. The mean error equals the bid, both index debits cost zero, and the
observed call is at the lower endpoint of the spread. -/
theorem settlement_bid_boundary_feasible :
    spxLaw ∈ calibratedLaws 2 firstSPXLaw (Measure.dirac strike) terminalSPXLaw ∧
      ∃ ρ : Measure (((ℝ × ℝ) × ℝ) × ℝ),
        MeasurePreserving Prod.fst ρ spxLaw ∧
        MeasurePreserving Prod.snd ρ (Measure.dirac (strike + bid)) ∧
        (∫ z, |z.2 - V z.1| ∂ρ) = bid ∧
        callTransform (Measure.dirac (strike + bid)) strike = bid ∧ bid ≤ ask ∧
        (∫ y, logChordTail 2 (1 / 2) 2 y ∂terminalSPXLaw) = 0 ∧
        (∫ x, logChordCeilingExcess 2 (1 / 2) 2 strike x ∂firstSPXLaw) = 0 := by
  let z₁ : ((ℝ × ℝ) × ℝ) × ℝ := (((1, strike), 1 / 2), strike + bid)
  let z₂ : ((ℝ × ℝ) × ℝ) × ℝ := (((1, strike), 2), strike + bid)
  refine ⟨spx_calibrated, atoms (2 / 3) (1 / 3) z₁ z₂, ⟨measurable_fst, ?_⟩,
    ⟨measurable_snd, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [map_atoms measurable_fst]
    rfl
  · rw [map_atoms measurable_snd]
    exact atoms_same (p := 2 / 3) (q := 1 / 3) (strike + bid)
      (by norm_num) (by norm_num) (by norm_num)
  · rw [integral_atoms _ (by norm_num : 0 ≤ (2 / 3 : ℝ)) (by norm_num : 0 ≤ (1 / 3 : ℝ))]
    simp only [z₁, z₂, V, add_sub_cancel_left, abs_of_pos bid_pos]
    ring
  · change (∫ v, max (v - strike) 0 ∂Measure.dirac (strike + bid)) = bid
    simp [bid_pos.le]
  · unfold bid ask
    linarith only [mid_pos]
  · rw [integral_terminalSPXLaw]
    simp only [logChordTail, logChord_left, logChord_right _ (by norm_num : (1 / 2 : ℝ) ≠ 2),
      sub_self, max_self, mul_zero, add_zero]
  · change (∫ x, logChordCeilingExcess 2 (1 / 2) 2 strike x ∂Measure.dirac 1) = 0
    rw [integral_dirac]
    simp only [logChordCeilingExcess, chord_bound_at_one, strike_sq, sub_self, max_self]

/-- The explicit desks' laws cannot be marginals of the same calibrated model, despite sharing
a variance-swap strike and pricing their own calls. -/
theorem synthetic_marginals_incompatible :
    calibratedLaws 2 firstSPXLaw vixLaw terminalSPXLaw = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun Q hQ ↦ ?_
  exact joint_quote_conflict vixLaw terminalSPXLaw
    (integrable_atoms (1 / 2) (1 / 2) 0 highVix (fun v ↦ v ^ 2))
    terminal_support (integrable_terminalSPXLaw id) (integrable_terminalSPXLaw Real.log)
    ⟨Q, hQ, vix_call_strictly_inside_spread.2.1.le, vix_call_strictly_inside_spread.2.2.le⟩

end MathFinLib.Examples.SpxVixQuoteConflict
