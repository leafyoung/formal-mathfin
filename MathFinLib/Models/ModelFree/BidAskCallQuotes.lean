/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Contracts.Instruments.Options
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Executing finite sheets of call quotes

Buying stock costs the ask and selling earns the bid. Calls settle against a reference spot inside
that spread. The first example uses strikes 2 and 3, a spread bound of 1 and a strictly positive
stock bid. It exhibits a boundary at zero in tests for a single maturity. The second checks the
self-financing stock trade in Lee's example with one call at each of two dates.

## Main definitions

* `BidAskCalls.leeTerminalCash`: the cash left after executing the two-date hedge.

## Main results

* `singleDate_tests`: the executable butterfly, slope, call-spread and flat-spread inequalities
  for the three quoted nodes (including the synthetic underlying node).
* `singleDate_modelDependentArbitrage`: for every physical model, a zero-cost portfolio with
  a nonnegative payoff and positive probability of gain.
* `singleDate_no_positive_model`: the quoted moments force a contradiction for positive shadows.
* `exists_positive_shadow_iff`: attainable shadow means, including the strict lower boundary.
* `lee_negative_setup`, `leeTerminalCash_nonneg`: the quoted entry credit and the terminal
  lower bound on every admissible path.

## References

* [Gerhold and Gülüm, *Consistency of option prices under bid–ask spreads*][GerholdGulum2020],
  Definition 2.4 and Theorem 3.1
* [Lee, *Multi-maturity consistency of option prices under bounded bid–ask spreads*][LeeBidAsk2026],
  Theorem 3.2

## Tags

call prices, weak arbitrage, bid–ask spread, semistatic hedging, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.BidAskCalls

open MeasureTheory Set Contracts
open scoped NNReal ENNReal

/-- For stock quotes [5/2,3] and spread bound 1, the auxiliary strike 1 has bid 1/2 and ask 3.
The strikes 2 and 3 quote calls at [5/2,13/5] and [19/10,2]. -/
theorem singleDate_tests :
    let k : Fin 3 → ℝ := ![1, 2, 3]
    let bid : Fin 3 → ℝ := ![1/2, 5/2, 19/10]
    let ask : Fin 3 → ℝ := ![3, 13/5, 2]
    (∀ i j l, i < j → j < l →
      (bid j - ask i) / (k j - k i) ≤ (ask l - bid j) / (k l - k j)) ∧
    (∀ i j, i < j → -1 ≤ (ask j - bid i) / (k j - k i)) ∧
    (∀ i j, i < j → bid j ≤ ask i) ∧
    (∀ i j, i < j → bid j = ask i → bid j = 0) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j l
    fin_cases i <;> fin_cases j <;> fin_cases l <;> norm_num [Matrix.cons_val]
  all_goals intro i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.cons_val]

/-- Stock plus a call butterfly financed at the quoted prices. Terminal stock is sold at the bid. -/
noncomputable def butterflyCash (x b : ℝ) : ℝ :=
  b - 2 * max (x - 2) 0 + max (x - 3) 0

private theorem butterflyCash_bounds {x b : ℝ} (hb : 0 < b) (hspread : x - 1 ≤ b) :
    0 ≤ butterflyCash x b ∧ (x < 3 → 0 < butterflyCash x b) := by
  unfold butterflyCash
  rcases le_total x 2 with h | h
  · rw [max_eq_right (by linarith : x - 2 ≤ 0), max_eq_right (by linarith : x - 3 ≤ 0)]
    constructor <;> intros <;> linarith
  rcases le_total x 3 with h' | h'
  · rw [max_eq_left (by linarith : 0 ≤ x - 2), max_eq_right (by linarith : x - 3 ≤ 0)]
    constructor <;> intros <;> linarith
  · rw [max_eq_left (by linarith : 0 ≤ x - 2), max_eq_left (by linarith : 0 ≤ x - 3)]
    constructor <;> intros <;> linarith

/-- Both entry costs are zero at the executable quotes. If the reference falls below 3 with
positive probability, the butterfly pays strictly on that event. Otherwise stock less one written
call repays a borrowing of 1/2 with at least 1/2 to spare. -/
theorem singleDate_modelDependentArbitrage {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (x b : Ω → ℝ) (hb : ∀ ω, 0 < b ω)
    (hs : ∀ ω, x ω - 1 ≤ b ω) :
    (3 - 2 * (5/2) + 2 = (0 : ℝ)) ∧ (3 - 5/2 - 1/2 = (0 : ℝ)) ∧
    ((∀ ω, 0 ≤ butterflyCash (x ω) (b ω)) ∧ 0 < P {ω | 0 < butterflyCash (x ω) (b ω)} ∨
      (∀ᵐ ω ∂P, 1/2 ≤ b ω - max (x ω - 2) 0 - 1/2)) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  by_cases h : P {ω | x ω < 3} = 0
  · right
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp h] with ω hω
    have h3 : 3 ≤ x ω := le_of_not_gt hω
    rw [max_eq_left (by linarith : 0 ≤ x ω - 2)]
    linarith [hs ω]
  · left
    exact ⟨fun ω ↦ (butterflyCash_bounds (hb ω) (hs ω)).1,
      (pos_iff_ne_zero.mpr h).trans_le (measure_mono fun ω hω ↦
        (butterflyCash_bounds (hb ω) (hs ω)).2 hω)⟩

/-- Terminal cash after the dynamically chosen stock sale. At the first fixing the trader sells
the opening 2/3 share if the near call is out of the money, or one share otherwise. -/
noncomputable def leeTerminalCash (ε x bid y ask : ℝ) : ℝ :=
  (if x < 3*ε then (2/3)*bid else bid - max (x - 3*ε) 0 - ask/3) + max (y - 5*ε) 0 / 3

theorem lee_negative_setup (ε : ℝ) (hε : 0 < ε) :
    (2/3 : ℝ) * (601*ε/100) - 499*ε/100 + (201*ε/100)/3 = -(47*ε/150) ∧
      -(47*ε/150) < 0 := ⟨by ring, by linarith⟩

theorem leeTerminalCash_nonneg {ε x bid y ask : ℝ} (hb : 0 ≤ bid)
    (hxb : x - ε ≤ bid) (hya : ask ≤ y + ε) : 0 ≤ leeTerminalCash ε x bid y ask := by
  unfold leeTerminalCash
  split_ifs with h
  · positivity
  · rw [max_eq_left (by linarith : 0 ≤ x - 3*ε)]
    linarith [le_max_left (y - 5*ε) 0]

/-- A genuine two-point model for the near quote and a deterministic model for the far quote,
each with mean shadow price 6ε. The settlement and shadow values are within ε on each atom. -/
theorem lee_separate_maturities (ε : ℝ) (hε : 0 < ε) :
    (3/4 : ℝ)*(ε/2) + (1/4)*(45*ε/2) = 6*ε ∧
    (3/4 : ℝ)*max (ε - 3*ε) 0 + (1/4)*max (23*ε - 3*ε) 0 = 5*ε ∧
    max (7*ε - 5*ε) 0 = 2*ε ∧
    |ε - ε/2| ≤ ε ∧ |23*ε - 45*ε/2| ≤ ε ∧ |7*ε - 6*ε| ≤ ε := by
  rw [max_eq_right (by linarith : ε - 3*ε ≤ 0), max_eq_left (by linarith : 0 ≤ 23*ε - 3*ε),
    max_eq_left (by linarith : 0 ≤ 7*ε - 5*ε)]
  refine ⟨by ring, by ring, by ring, abs_le.mpr ⟨by linarith, by linarith⟩,
    abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- For a given integrable reference fixing above the spread floor, characterize all possible
means of a strictly positive shadow fixing within the spread bound. The lower endpoint is
attainable exactly when the reference exceeds the floor almost surely. -/
theorem exists_positive_shadow_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hi : Integrable X P) {ε m : ℝ}
    (hx : ∀ᵐ ω ∂P, ε ≤ X ω) :
    (∃ Y : Ω → ℝ, Integrable Y P ∧ (∫ ω, Y ω ∂P) = m ∧
      ∀ᵐ ω ∂P, 0 < Y ω ∧ |X ω - Y ω| ≤ ε) ↔
    (∫ ω, X ω ∂P) - ε ≤ m ∧ m ≤ (∫ ω, X ω ∂P) + ε ∧
      (m = (∫ ω, X ω ∂P) - ε → ∀ᵐ ω ∂P, ε < X ω) := by
  have hL : Integrable (fun ω ↦ X ω - ε) P := hi.sub (integrable_const ε)
  have hU := hi.add (integrable_const ε)
  constructor
  · rintro ⟨Y, hY, hy, hb⟩
    have lo : (fun ω ↦ X ω - ε) ≤ᵐ[P] Y := hb.mono fun ω h ↦ by linarith [(abs_le.mp h.2).2]
    have up : Y ≤ᵐ[P] fun ω ↦ X ω + ε := hb.mono fun ω h ↦ by linarith [(abs_le.mp h.2).1]
    have hl := integral_mono_ae hL hY lo
    have hu := integral_mono_ae hY hU up
    simp only [Pi.add_apply, integral_sub hi (integrable_const ε),
      integral_add hi (integrable_const ε), integral_const, probReal_univ, one_smul, hy] at hl hu
    refine ⟨hl, hu, fun he ↦ ?_⟩
    have hzero : (fun ω ↦ Y ω - (X ω - ε)) =ᵐ[P] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (lo.mono fun _ h ↦ sub_nonneg.mpr h) (hY.sub hL)).1
        (by rw [integral_sub hY hL, integral_sub hi (integrable_const ε), integral_const,
                 probReal_univ, one_smul, hy, he, sub_self])
    filter_upwards [hzero, hb] with ω hz h
    change Y ω - (X ω - ε) = 0 at hz
    linarith [h.1]
  · rintro ⟨hl, hu, he⟩
    let d := m - ∫ ω, X ω ∂P
    refine ⟨fun ω ↦ X ω + d, hi.add (integrable_const d), ?_, ?_⟩
    · simp [d, integral_add hi (integrable_const _)]
    · by_cases hb : m = (∫ ω, X ω ∂P) - ε
      · filter_upwards [he hb] with ω hw
        dsimp [d]
        exact ⟨by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩
      · filter_upwards [hx] with ω hw
        dsimp [d]
        exact ⟨by linarith [lt_of_le_of_ne hl (Ne.symm hb)], abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- No probability model prices the single-date sheet with a positive shadow stock and unit
spread bound. Just the upper stock quote, lower strike-2 quote and upper strike-3 quote suffice. -/
theorem singleDate_no_positive_model {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : Integrable X P) (hY : Integrable Y P)
    (hpos : ∀ᵐ ω ∂P, 0 < Y ω ∧ X ω - 1 ≤ Y ω) (hstock : (∫ ω, Y ω ∂P) ≤ 3)
    (hcall₂ : 5 / 2 ≤ ∫ ω, (europeanCall 2 1).pathPV (fun _ ↦ 1) (fun _ _ ↦ X ω) ∂P)
    (hcall₃ : (∫ ω, (europeanCall 3 1).pathPV (fun _ ↦ 1) (fun _ _ ↦ X ω) ∂P) ≤ 2) :
    False := by
  simp only [europeanCall, Contract.pathPV_pay, europeanCallPayoff, Payoff.eval, one_mul]
    at hcall₂ hcall₃
  have hi (K : ℝ) : Integrable (fun ω ↦ max (X ω - K) 0) P := (hX.sub (integrable_const K)).pos_part
  have hcash : Integrable (fun ω ↦ butterflyCash (X ω) (Y ω)) P :=
    (hY.sub ((hi 2).const_mul 2)).add (hi 3)
  have hn := hpos.mono fun ω h ↦ (butterflyCash_bounds h.1 h.2).1
  have hm : (∫ ω, butterflyCash (X ω) (Y ω) ∂P) ≤ 0 := by
    unfold butterflyCash
    have hleft : Integrable (fun ω ↦ Y ω - 2 * max (X ω - 2) 0) P := hY.sub ((hi 2).const_mul 2)
    rw [integral_add hleft (hi 3), integral_sub hY ((hi 2).const_mul 2),
      integral_const_mul]
    linarith
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn hcash).1
    (le_antisymm hm (integral_nonneg_of_ae hn))
  have hc : (fun ω ↦ max (X ω - 2) 0) ≤ᵐ[P] fun ω ↦ Y ω - 1 := by
    filter_upwards [hz, hpos] with ω hw h
    have hx : 3 ≤ X ω := le_of_not_gt fun lt ↦
      ((butterflyCash_bounds h.1 h.2).2 lt).ne' hw
    rw [max_eq_left (by linarith : 0 ≤ X ω - 2)]
    linarith [h.2]
  have hh := integral_mono_ae (hi 2) (hY.sub (integrable_const 1)) hc
  simp only [Pi.sub_apply, integral_sub hY (integrable_const 1), integral_const,
    probReal_univ, one_smul] at hh
  linarith

/-- Both option positions in the terminal stock hedge use the European call cash flow. -/
theorem butterflyCash_contract (s : Scenario Unit) (T : ℝ≥0) (b : ℝ) :
    butterflyCash (s () T) b = b - 2 * (europeanCallPayoff 2 T).eval s +
      (europeanCallPayoff 3 T).eval s := by
  simp [butterflyCash, europeanCallPayoff, Payoff.eval]

end MathFinLib.BidAskCalls
