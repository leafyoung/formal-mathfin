/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.ModelFree.SpxVix.QuoteFromVanillas
public import MathFinLib.Probability.Analysis.RationalLogBounds

/-!
# An exact rational joint SPX/VIX quote checker

The inputs are bids and asks at the same three traded strikes at both dates in forward units,
an exact terminal forward, an upper price for the scaled negative-log position, and an upper
bound on settlement discrepancy.
Evaluating the checker uses only rational arithmetic. The log enclosure determines a height that
covers both chord gaps at the quoted interior strike; it also gives a conservative value for the
chord subtraction at the terminal forward. A comparison with zero certifies a strict margin.

## Main definitions

* `SpxVix.ChordCallQuotes`, `SpxVix.RationalQuoteBook`: executable quote inputs.
* `SpxVix.RationalQuoteBook.butterflyCost`: bought-leg costs less the written-leg proceeds.
* `SpxVix.RationalQuoteBook.reserveBound`: tent height and upper total cost, in that order.
* `SpxVix.RationalQuoteBook.rejects`: exact strict rejection, with the geometry and spread checked.

## Main results

* `SpxVix.RationalQuoteBook.rejects_sound`: any joint law and settlement coupling that satisfy
  those inputs are impossible when the checker accepts a rejection. A false result is not a
  feasibility certificate. Neither the log quote nor the settlement bound is inferred by the
  checker.

## References

* [J. Guyon, *Dispersion-constrained martingale Schrödinger problems and the exact joint S&P
  500/VIX smile calibration puzzle*][Guyon2024], §§3–4 and §7. The checker certifies one
  sufficient quote inconsistency; it does not implement the full calibration dual.

## Tags

SPX, VIX, rational interval, bid–ask calibration, MSC 91G20
-/

@[expose] public section

open MeasureTheory Set

namespace MathFinLib.SpxVix

/-- Outside calls are bought at the ask; the quoted middle call is sold at the bid. -/
structure ChordCallQuotes where
  /-- Ask for the long call at the left endpoint. -/
  leftAsk : ℚ
  /-- Bid received for the short call at the traded interior strike. -/
  middleBid : ℚ
  /-- Ask for the long call at the right endpoint. -/
  rightAsk : ℚ

/-- Normalized quote and reserve inputs. `logAsk` prices the payoff `-(2 / tenor) * log y`. -/
structure RationalQuoteBook where
  /-- Positive time interval between the VIX fixing and the terminal index date. -/
  tenor : ℚ
  /-- Positive left SPX strike, shared by the two maturities. -/
  leftStrike : ℚ
  /-- Traded interior SPX strike, shared by the two maturities. -/
  middleStrike : ℚ
  /-- Right SPX strike, shared by the two maturities. -/
  rightStrike : ℚ
  /-- Positive strike of the call on the observed VIX settlement level. -/
  vixStrike : ℚ
  /-- Lower quote on that VIX call, in the certificate's common forward units. -/
  vixBid : ℚ
  /-- Upper quote on the same VIX call. -/
  vixAsk : ℚ
  /-- Calls at the first index date used to price the first-date debit. -/
  firstCalls : ChordCallQuotes
  /-- Calls at the terminal index date used to price the terminal debit. -/
  terminalCalls : ChordCallQuotes
  /-- Exact mean of the terminal index in the same normalized units as the strikes. -/
  forward : ℚ
  /-- Independently provided upper cost of the scaled negative-log leg in forward units. -/
  logAsk : ℚ
  /-- Upper bound on the coupling's mean absolute difference between modeled and observed VIX. -/
  settlementError : ℚ

namespace RationalQuoteBook

/-- Rational cost of the traded butterfly, including the short call's bid proceeds. -/
def butterflyCost (q : RationalQuoteBook) (height : ℚ) (c : ChordCallQuotes) : ℚ :=
  let α := height / (q.middleStrike - q.leftStrike)
  let β := height / (q.rightStrike - q.middleStrike)
  α * c.leftAsk - (α + β) * c.middleBid + β * c.rightAsk

/-- Exact height of the traded tent and upper bound on the full cost. `n` is the number of
terms in each log enclosure. These numbers are used only when `rejects` validates the input. -/
def reserveBound (q : RationalQuoteBook) (n : ℕ) : ℚ × ℚ :=
  let p := 2 / q.tenor
  let d := p / (q.rightStrike - q.leftStrike)
  let logs := rationalLogBounds n (q.rightStrike / q.leftStrike)
  let height := max 0 (max ((p / q.leftStrike - d * logs.1) * (q.middleStrike - q.leftStrike))
    ((d * logs.2 - p / q.rightStrike) * (q.rightStrike - q.middleStrike)))
  let logA := (rationalLogBounds n q.leftStrike).2
  let f := q.forward - q.leftStrike
  let negChord := p * logA + d * ((if 0 ≤ f then logs.2 else logs.1) * f)
  let scale := max (height - q.vixStrike ^ 2) 0 / height
  (height, q.logAsk + negChord + q.butterflyCost height q.terminalCalls +
    scale * q.butterflyCost height q.firstCalls + 2 * q.vixStrike * q.settlementError)

/-- Reject only for a strict positive rational margin. Invalid geometry, a crossed VIX spread,
or a negative settlement bound never produce a rejection. -/
def rejects (q : RationalQuoteBook) (n : ℕ) : Bool :=
  decide (0 < q.tenor ∧ 0 < q.leftStrike ∧ q.leftStrike < q.middleStrike ∧
    q.middleStrike < q.rightStrike ∧ 0 < q.vixStrike ∧ q.vixBid ≤ q.vixAsk ∧
    0 ≤ q.settlementError ∧ (q.reserveBound n).2 < 2 * q.vixStrike * q.vixBid)

private theorem butterflyCost_cast (q : RationalQuoteBook) (H : ℚ) (c : ChordCallQuotes) :
    (q.butterflyCost H c : ℝ) = chordButterflyAsk
      (q.leftStrike : ℝ) (q.middleStrike : ℝ) (q.rightStrike : ℝ) (H : ℝ)
      (c.leftAsk : ℝ) (c.middleBid : ℝ) (c.rightAsk : ℝ) := by
  unfold butterflyCost chordButterflyAsk
  push_cast
  rfl

/-- Rational rejection excludes every positive-index calibrated law and admissible settlement
coupling under the quoted markets, the exact forward and the external log and settlement bounds.
The result is a compatibility certificate, not a market-data accuracy assumption. -/
theorem rejects_sound (q : RationalQuoteBook) (n : ℕ) (hcheck : q.rejects n = true)
    {μ θ ν η : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure θ]
    [IsProbabilityMeasure ν] [IsFiniteMeasure η]
    (hx : ∀ᵐ x ∂μ, 0 < x) (hy : ∀ᵐ y ∂ν, 0 < y)
    (hiX : Integrable id μ) (hiY : Integrable id ν)
    (hlogX : Integrable Real.log μ) (hlogY : Integrable Real.log ν)
    (hV2 : Integrable (fun v ↦ v ^ 2) θ) (hη : Integrable id η)
    (hxA : callTransform μ (q.leftStrike : ℝ) ≤ (q.firstCalls.leftAsk : ℝ))
    (hxR : (q.firstCalls.middleBid : ℝ) ≤ callTransform μ (q.middleStrike : ℝ))
    (hxB : callTransform μ (q.rightStrike : ℝ) ≤ (q.firstCalls.rightAsk : ℝ))
    (hyA : callTransform ν (q.leftStrike : ℝ) ≤ (q.terminalCalls.leftAsk : ℝ))
    (hyR : (q.terminalCalls.middleBid : ℝ) ≤ callTransform ν (q.middleStrike : ℝ))
    (hyB : callTransform ν (q.rightStrike : ℝ) ≤ (q.terminalCalls.rightAsk : ℝ))
    (hfwd : (∫ y, y ∂ν) = (q.forward : ℝ))
    (hlog : (∫ y, -(2 / (q.tenor : ℝ)) * Real.log y ∂ν) ≤ (q.logAsk : ℝ)) :
    ¬ ∃ Q ∈ calibratedLaws (q.tenor : ℝ) μ θ ν, ∃ ρ : Measure (((ℝ × ℝ) × ℝ) × ℝ),
      MeasurePreserving Prod.fst ρ Q ∧ MeasurePreserving Prod.snd ρ η ∧
      (∫ z, |z.2 - V z.1| ∂ρ) ≤ (q.settlementError : ℝ) ∧
      callTransform η (q.vixStrike : ℝ) ∈ Icc (q.vixBid : ℝ) (q.vixAsk : ℝ) := by
  obtain ⟨htq, haq, harq, hrbq, hKq, _, _, hmarginq⟩ := of_decide_eq_true hcheck
  let a : ℝ := q.leftStrike
  let r : ℝ := q.middleStrike
  let b : ℝ := q.rightStrike
  let τ : ℝ := q.tenor
  let p : ℝ := 2 / τ
  let d : ℝ := p / (b - a)
  let f : ℝ := (q.forward : ℝ) - a
  let logs := rationalLogBounds n (q.rightStrike / q.leftStrike)
  let lo : ℝ := logs.1
  let hi : ℝ := logs.2
  let w : ℝ := Real.log (b / a)
  let Hq := (q.reserveBound n).1
  let H : ℝ := Hq
  have hτ : 0 < τ := by
    dsimp [τ]
    exact_mod_cast htq
  have ha : 0 < a := by
    dsimp [a]
    exact_mod_cast haq
  have har : a < r := by
    dsimp [a, r]
    exact_mod_cast harq
  have hrb : r < b := by
    dsimp [r, b]
    exact_mod_cast hrbq
  have hb := (ha.trans har).trans hrb
  have hK : (0 : ℝ) < q.vixStrike := by exact_mod_cast hKq
  have hp : 0 ≤ p := div_nonneg (by norm_num) hτ.le
  have hd : 0 ≤ d := div_nonneg hp (sub_nonneg.mpr (har.trans hrb).le)
  have hw : lo ≤ w ∧ w ≤ hi := by
    have h := rationalLogBounds_spec n (div_pos (haq.trans (harq.trans hrbq)) haq)
    push_cast at h
    exact h
  have hlogA := (rationalLogBounds_spec n haq).2
  have hslope : logChordSlope τ a b = -d * w := by
    unfold logChordSlope d p w
    rw [Real.log_div hb.ne' ha.ne']
    ring
  have hHdef : H = max 0 (max ((p / a - d * lo) * (r - a)) ((d * hi - p / b) * (b - r))) := by
    change (↑((q.reserveBound n).1) : ℝ) = _
    unfold reserveBound
    push_cast
    rfl
  have hH : 0 ≤ H := hHdef.symm ▸ le_max_left _ _
  have hL : logChordTentLeft τ a b * (r - a) ≤ H := by
    rw [logChordTentLeft, hslope, hHdef]
    refine (mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr har.le)).trans
      ((le_max_left _ _).trans (le_max_right _ _))
    change -d * w + p / a ≤ p / a - d * lo
    linarith only [mul_le_mul_of_nonneg_left hw.1 hd]
  have hR : logChordTentRight τ a b * (b - r) ≤ H := by
    rw [logChordTentRight, hslope, hHdef]
    refine (mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr hrb.le)).trans
      ((le_max_right _ _).trans (le_max_right _ _))
    change -(p / b) - -d * w ≤ d * hi - p / b
    linarith only [mul_le_mul_of_nonneg_left hw.2 hd]
  have hprod : w * f ≤ (if 0 ≤ q.forward - q.leftStrike then hi else lo) * f := by
    by_cases hf : 0 ≤ q.forward - q.leftStrike
    · rw [ite_eq_left hf]
      exact mul_le_mul_of_nonneg_right hw.2 (by
        dsimp [f, a]
        exact_mod_cast hf)
    · rw [ite_eq_right hf]
      have hf' : q.forward - q.leftStrike ≤ 0 := le_of_not_ge hf
      exact mul_le_mul_of_nonpos_right hw.1 (by
        dsimp [f, a]
        exact_mod_cast hf')
  have hchord : -logChord τ a b (q.forward : ℝ) ≤
      p * ((rationalLogBounds n q.leftStrike).2 : ℝ) +
        d * ((if 0 ≤ q.forward - q.leftStrike then hi else lo) * f) := by
    unfold logChord
    rw [hslope]
    change -(-p * Real.log a + -d * w * f) ≤ _
    calc
      _ = p * Real.log a + d * (w * f) := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hlogA hp)
        (mul_le_mul_of_nonneg_left hprod hd)
  have hcost : ((q.reserveBound n).2 : ℝ) = (q.logAsk : ℝ) +
      (p * ((rationalLogBounds n q.leftStrike).2 : ℝ) +
        d * ((if 0 ≤ q.forward - q.leftStrike then hi else lo) * f)) +
      chordButterflyAsk a r b H q.terminalCalls.leftAsk q.terminalCalls.middleBid
        q.terminalCalls.rightAsk +
      chordCeilingScale H q.vixStrike *
        chordButterflyAsk a r b H q.firstCalls.leftAsk q.firstCalls.middleBid
          q.firstCalls.rightAsk + (2 * (q.vixStrike : ℝ)) * q.settlementError := by
    conv_lhs => unfold reserveBound
    simp only [hHdef, chordCeilingScale, Rat.cast_add, Rat.cast_mul, butterflyCost_cast,
      Rat.cast_div, Rat.cast_sub, Rat.cast_max, Rat.cast_pow, Rat.cast_zero, Rat.cast_ofNat,
      apply_ite]
    rfl
  have hcostlt : ((q.reserveBound n).2 : ℝ) < 2 * (q.vixStrike : ℝ) * q.vixBid := by
    exact_mod_cast hmarginq
  rw [hcost] at hcostlt
  have hmargin : (q.logAsk : ℝ) - logChord τ a b (q.forward : ℝ) +
      chordButterflyAsk a r b H q.terminalCalls.leftAsk q.terminalCalls.middleBid
        q.terminalCalls.rightAsk +
      chordCeilingScale H q.vixStrike *
        chordButterflyAsk a r b H q.firstCalls.leftAsk q.firstCalls.middleBid
          q.firstCalls.rightAsk + (2 * (q.vixStrike : ℝ)) * q.settlementError <
        (2 * (q.vixStrike : ℝ)) * q.vixBid := by
    linarith only [hchord, hcostlt]
  exact not_exists_calibratedLaw_of_vanillaLogAsks hτ ha har hrb hH hK hL hR hmargin
    hx hy hiX hiY hlogX hlogY hV2 hη hxA hxR hxB hyA hyR hyB hfwd hlog

end RationalQuoteBook

end MathFinLib.SpxVix
