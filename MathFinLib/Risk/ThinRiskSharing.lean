/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Risk.EntropicRisk
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity

/-!
# The Nash equilibrium of a thin risk-sharing market

Finitely many traders, at least two, share a Gaussian market risk. Trader `i` has a risk tolerance
`δ i > 0` and a pre-transaction beta `β i`, with `∑ i, β i = 1`, and reports a tolerance
`θ i ∈ [0, ∞]` that need not be the true one. Anthropelos, Kardaras and Vichos proved that there is
exactly one Nash equilibrium when at most one beta exceeds `1`, and conjectured the same for all
betas. Here it is proved for all betas (`existsUnique_isEquilibrium`).

For `θ₋ = ∑ j ≠ i, θ j` in `(0, ∞)` the best response is the maximiser of the trader's payoff in
the reported tolerance (`forall_payoff_le_iff`, their Proposition 2.2). At `θ₋ = ∞` it is their
(2.6), and at `θ₋ = 0` it is `∞`, which the source sets when `β i > 1`; an equilibrium has
`θ₋ = 0` only for such a trader (`IsEquilibrium.one_lt_of_others_eq_zero`).

## The proof

With `z = 1 / ∑ θ` and `s i = θ i / ∑ θ`, a finite equilibrium is a solution of
`s i * (1 - s i) = δ i * z * (1 + β i - 2 * s i)` (or `s i = 0` when `β i ≤ -1`) with
`∑ i, s i = 1`. A trader with `β i > 1` may sit on either of the two roots, at most one on the
upper one. Along the curve of such a trader `k`, where `s k ≥ 1/2`, the shares of the others
divided by `1 - s k` decrease as `s k` falls, once their sum is at most `1`. This rests on an
inequality between polynomials (`crossing`), and no derivative at the fold is studied.

The payoff is the certainty equivalent of the trader's position after the trade in a Gaussian market
with exponential utilities, here with one security (`neg_entropicRisk_postTradePosition`).

Not covered: the case `a_I = 0` of no aggregate exposure, where every profile is an equilibrium;
the payoff with several securities; prices, allocations and the comparison with the competitive
equilibrium.

## Main definitions

* `ThinMarket.bestResponse`: the best response to the total report of the others.
* `ThinMarket.IsEquilibrium`: Definition 3.1 of the source.
* `ThinMarket.payoff`: the part of the trader's utility that the report moves.
* `ThinMarket.postTradePosition`: the position of a trader after the trade.

## Main results

* `ThinMarket.forall_payoff_le_iff`: the best response is the unique maximiser of the payoff.
* `ThinMarket.forall_neg_entropicRisk_postTradePosition_le_iff`: it is the unique maximiser of the
  certainty equivalent of the trader's position after the trade.
* `ThinMarket.IsEquilibrium.neg_entropicRisk_postTradePosition_le`: in an equilibrium no trader
  whose others report a finite positive total gains by another report.
* `ThinMarket.existsUnique_isEquilibrium`: there is exactly one Nash equilibrium.

## References

* [M. Anthropelos, C. Kardaras, G. Vichos, *Effective risk aversion in thin risk-sharing
  markets*][AnthropelosKardarasVichos2020], Definition 3.1, Theorem 3.4

## Tags

risk sharing, thin market, Nash equilibrium, price impact, JEL C72, JEL D82, JEL G14, MSC 91B26
-/

@[expose] public section

open Finset Filter Topology
open scoped ENNReal

namespace MathFinLib.ThinMarket

/-! ### Best responses -/

/-- The best response of a trader with tolerance `δ` and beta `β` when the others report `T` in
total. -/
noncomputable def bestResponse (δ β : ℝ) (T : ℝ≥0∞) : ℝ≥0∞ :=
  if T = ∞ then ENNReal.ofReal (δ * (1 + β))
  else if T = 0 then ∞
  else if β ≤ -1 then 0
  else if β < 1 + T.toReal / δ then
    ENNReal.ofReal (δ * T.toReal * (1 + β) / (T.toReal + δ * (1 - β)))
  else ∞

/-- A Nash equilibrium: some trader reports a positive tolerance, and every report is a best
response to the total of the others. -/
structure IsEquilibrium {ι : Type*} [Fintype ι] [DecidableEq ι] (δ β : ι → ℝ) (θ : ι → ℝ≥0∞) :
    Prop where
  /-- The total reported tolerance is positive. -/
  total_pos : 0 < ∑ i, θ i
  /-- Each report is a best response. -/
  eq_bestResponse : ∀ i, θ i = bestResponse (δ i) (β i) (∑ j ∈ univ.erase i, θ j)

/-! ### The best response maximises the payoff -/

/-- The share `θ / (θ + T)` of the report `θ` in the total, equal to `1` at `θ = ∞`. -/
noncomputable def reportShare (T : ℝ) (θ : ℝ≥0∞) : ℝ :=
  if θ = ∞ then 1 else θ.toReal / (θ.toReal + T)

/-- The part of the trader's utility that the report moves, as a function of the share `k`: the
source's (2.4) without the constant and the factor `⟨a_I, C a_I⟩`. -/
noncomputable def payoff (δ β T k : ℝ) : ℝ := (1 - k) * k / T - k ^ 2 / (2 * δ) - β * (1 - k) / T

section Payoff

variable {δ β T : ℝ}

lemma reportShare_mem (hT : 0 < T) (θ : ℝ≥0∞) : reportShare T θ ∈ Set.Icc (0 : ℝ) 1 := by
  unfold reportShare
  split_ifs
  · exact ⟨zero_le_one, le_rfl⟩
  · have h := θ.toReal_nonneg
    exact ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩

lemma reportShare_injective (hT : 0 < T) : Function.Injective (reportShare T) := by
  have key : ∀ θ : ℝ≥0∞, θ ≠ ∞ → reportShare T θ < 1 := fun θ hθ ↦ by
    have h := θ.toReal_nonneg
    rw [reportShare, ite_eq_right hθ, div_lt_one (by positivity)]
    linarith
  have top : reportShare T ∞ = 1 := ite_eq_left rfl
  intro a b hab
  by_cases ha : a = ∞ <;> by_cases hb : b = ∞
  · rw [ha, hb]
  · rw [ha, top] at hab
    exact absurd hab (key b hb).ne'
  · rw [hb, top] at hab
    exact absurd hab (key a ha).ne
  · have h1 := a.toReal_nonneg
    have h2 := b.toReal_nonneg
    rw [reportShare, reportShare, ite_eq_right ha, ite_eq_right hb,
      div_eq_div_iff (by positivity) (by positivity)] at hab
    have : a.toReal = b.toReal := mul_right_cancel₀ hT.ne' (by linear_combination hab)
    exact (ENNReal.toReal_eq_toReal_iff' ha hb).1 this

lemma reportShare_bestResponse (hδ : 0 < δ) (hT : 0 < T) :
    reportShare T (bestResponse δ β (ENNReal.ofReal T))
      = max 0 (min 1 (δ * (1 + β) / (2 * δ + T))) := by
  have hden : 0 < 2 * δ + T := by positivity
  rw [bestResponse, ite_eq_right ENNReal.ofReal_ne_top, ite_eq_right (ENNReal.ofReal_pos.2 hT).ne',
    ENNReal.toReal_ofReal hT.le]
  split_ifs with h1 h2
  · have : δ * (1 + β) / (2 * δ + T) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hδ.le (by linarith)) hden.le
    rw [min_eq_right (this.trans zero_le_one), max_eq_left this]
    simp [reportShare]
  · have hβ : δ * (β - 1) < T := by
      have := (lt_div_iff₀ hδ).1 (show β - 1 < T / δ by linarith)
      linarith
    have hd : 0 < T + δ * (1 - β) := by linarith
    have hn : 0 < δ * T * (1 + β) := mul_pos (mul_pos hδ hT) (by linarith)
    have h0 : 0 ≤ δ * (1 + β) / (2 * δ + T) :=
      div_nonneg (mul_nonneg hδ.le (by linarith)) hden.le
    have h1' : δ * (1 + β) / (2 * δ + T) ≤ 1 := (div_le_one hden).2 (by linarith)
    rw [min_eq_right h1', max_eq_right h0, reportShare, ite_eq_right ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (div_pos hn hd).le]
    have : δ * T * (1 + β) / (T + δ * (1 - β)) + T = T * (2 * δ + T) / (T + δ * (1 - β)) := by
      field_simp
      ring
    rw [this]
    field_simp
  · have : 1 ≤ δ * (1 + β) / (2 * δ + T) := by
      rw [one_le_div hden]
      have := (div_le_iff₀ hδ).1 (show T / δ ≤ β - 1 by linarith [not_lt.1 h2])
      linarith
    rw [min_eq_left this, max_eq_right zero_le_one]
    simp [reportShare]

/-- The source's Proposition 2.2: against a finite positive total, the best response is the only
report that maximises the payoff. -/
theorem forall_payoff_le_iff (hδ : 0 < δ) (hT : 0 < T) (θ : ℝ≥0∞) :
    (∀ θ', payoff δ β T (reportShare T θ') ≤ payoff δ β T (reportShare T θ))
      ↔ θ = bestResponse δ β (ENNReal.ofReal T) := by
  set c := reportShare T (bestResponse δ β (ENNReal.ofReal T)) with hc
  set a := 1 / T + 1 / (2 * δ) with ha
  have hapos : 0 < a := by positivity
  have key : ∀ k ∈ Set.Icc (0 : ℝ) 1, a * (k - c) ^ 2 ≤ payoff δ β T c - payoff δ β T k := by
    intro k hk
    set k₀ := δ * (1 + β) / (2 * δ + T) with hk₀
    have hid : payoff δ β T c - payoff δ β T k
        = a * (k - c) ^ 2 + 2 * a * ((c - k₀) * (k - c)) := by
      have : 2 * a * k₀ = (1 + β) / T := by
        rw [ha, hk₀]
        field_simp
      have hp : ∀ x, payoff δ β T x = -a * x ^ 2 + 2 * a * k₀ * x - β / T := fun x ↦ by
        rw [this, payoff, ha]
        ring
      rw [hp, hp]
      ring
    have hsign : 0 ≤ (c - k₀) * (k - c) := by
      rw [hc, reportShare_bestResponse hδ hT, ← hk₀]
      rcases le_total k₀ 0 with h | h
      · rw [min_eq_right (h.trans zero_le_one), max_eq_left h]
        exact mul_nonneg (by linarith) (by linarith [hk.1])
      rcases le_total k₀ 1 with h' | h'
      · rw [min_eq_right h', max_eq_right h]
        simp
      · rw [min_eq_left h', max_eq_right zero_le_one]
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith [hk.2])
    rw [hid]
    have := mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * a) hsign
    linarith
  constructor
  · intro h
    apply reportShare_injective hT
    have h1 := key _ (reportShare_mem hT θ)
    have h2 := h (bestResponse δ β (ENNReal.ofReal T))
    rw [← hc] at h2 ⊢
    have h3 : (reportShare T θ - c) ^ 2 ≤ 0 :=
      nonpos_of_mul_nonpos_right (h1.trans (by linarith)) hapos
    have h4 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h3 (sq_nonneg _))
    linarith
  · rintro rfl θ'
    have := key _ (reportShare_mem hT θ')
    rw [← hc]
    nlinarith [mul_nonneg hapos.le (sq_nonneg (reportShare T θ' - c))]

end Payoff

section Gaussian

open MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {R S : Ω → ℝ} {m δ T : ℝ} {w v : ℝ≥0}

/-- **The position of a trader after the trade.** The traders together are exposed to `a` units of a
security that pays `S` and has the variance `v`, and the endowment of this trader is `R + β a S`.
When the trader's report has the share `k` of the total and the others report `T`, the trader buys
`k a - β a` units at the price `-v a (1 - k) / T` (the source's (1.3) and (1.4)). -/
noncomputable def postTradePosition (R S : Ω → ℝ) (v a β T k : ℝ) (ω : Ω) : ℝ :=
  R ω + β * a * S ω + (k * a - β * a) * (S ω - -(v * a * (1 - k) / T))

/-- **The payoff is the certainty equivalent of the position after the trade**, up to a constant and
the factor `v a²`: the security pays `S ~ N(0, v)`, the rest of the endowment is `R ~ N(m, w)`
independent of `S`, and the trader has an exponential utility with the risk tolerance `δ`. -/
theorem neg_entropicRisk_postTradePosition (hR : HasLaw R (gaussianReal m w) P)
    (hS : HasLaw S (gaussianReal 0 v) P) (hRS : R ⟂ᵢ[P] S) (hδ : 0 < δ) (a β T k : ℝ) :
    -entropicRisk (-postTradePosition R S v a β T k) P δ⁻¹ =
      m - w / (2 * δ) + v * a ^ 2 * payoff δ β T k := by
  have hS' := gaussianReal_const_mul hS (k * a)
  have h := gaussianReal_add_const (X := R + fun ω ↦ k * a * S ω)
    ⟨hR.aemeasurable.add hS'.aemeasurable, gaussianReal_add_gaussianReal_of_indepFun
      (hRS.comp measurable_id (measurable_const_mul (k * a))) hR hS'⟩
    ((k * a - β * a) * (v * a * (1 - k) / T))
  have hW : postTradePosition R S v a β T k =
      fun ω ↦ (R + fun ω ↦ k * a * S ω) ω + (k * a - β * a) * (v * a * (1 - k) / T) := by
    ext ω
    simp only [postTradePosition, Pi.add_apply]
    ring
  rw [hW, entropicRisk_neg_gaussianReal h (inv_pos.2 hδ).ne', payoff]
  simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mk]
  field_simp
  ring

/-- **The best response maximises the trader's certainty equivalent** (the source's
Proposition 2.2, with one security): against a finite positive total `T` it is the only report that
does, as soon as the traders together are exposed to a security with a positive variance. -/
theorem forall_neg_entropicRisk_postTradePosition_le_iff (hR : HasLaw R (gaussianReal m w) P)
    (hS : HasLaw S (gaussianReal 0 v) P) (hRS : R ⟂ᵢ[P] S) (hδ : 0 < δ) (hT : 0 < T) (hv : v ≠ 0)
    {a : ℝ} (ha : a ≠ 0) (β : ℝ) (θ : ℝ≥0∞) :
    (∀ θ', -entropicRisk (-postTradePosition R S v a β T (reportShare T θ')) P δ⁻¹ ≤
        -entropicRisk (-postTradePosition R S v a β T (reportShare T θ)) P δ⁻¹) ↔
      θ = bestResponse δ β (ENNReal.ofReal T) := by
  have h : 0 < (v : ℝ) * a ^ 2 := by positivity
  simp only [neg_entropicRisk_postTradePosition hR hS hRS hδ, add_le_add_iff_left,
    mul_le_mul_iff_right₀ h, forall_payoff_le_iff hδ hT]

/-- **In an equilibrium no trader gains by another report.** When the others report a finite
positive total, the certainty equivalent of the trader's position after the trade is largest at the
equilibrium report. The rest `R` of the endowment may be a different one for each trader. -/
theorem IsEquilibrium.neg_entropicRisk_postTradePosition_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {δ β : ι → ℝ} {θ : ι → ℝ≥0∞} (h : IsEquilibrium δ β θ) {i : ι}
    (hR : HasLaw R (gaussianReal m w) P) (hS : HasLaw S (gaussianReal 0 v) P) (hRS : R ⟂ᵢ[P] S)
    (hδ : 0 < δ i) (hv : v ≠ 0) {a : ℝ} (ha : a ≠ 0) (h0 : ∑ j ∈ univ.erase i, θ j ≠ 0)
    (htop : ∑ j ∈ univ.erase i, θ j ≠ ∞) (θ' : ℝ≥0∞) :
    letI T := (∑ j ∈ univ.erase i, θ j).toReal
    (-entropicRisk (-postTradePosition R S v a (β i) T (reportShare T θ')) P (δ i)⁻¹) ≤
      -entropicRisk (-postTradePosition R S v a (β i) T (reportShare T (θ i))) P (δ i)⁻¹ :=
  (forall_neg_entropicRisk_postTradePosition_le_iff hR hS hRS hδ (ENNReal.toReal_pos h0 htop) hv ha
    (β i) (θ i)).2 (by rw [ENNReal.ofReal_toReal htop]; exact h.eq_bestResponse i) θ'

end Gaussian

/-! ### The shares of a finite equilibrium -/

/-- The share equation of one trader at `x = δ / ∑ θ`. -/
private def IsShare (β x s : ℝ) : Prop :=
  0 ≤ s ∧ s < 1 ∧ (β ≤ -1 → s = 0) ∧ (-1 < β → s * (1 - s) = x * (1 + β - 2 * s))

/-- The lower root of the share equation, `0` when `β ≤ -1`. -/
private noncomputable def lowShare (β x : ℝ) : ℝ :=
  max 0 ((1 + 2 * x - √((1 + 2 * x) ^ 2 - 4 * x * (1 + β))) / 2)

/-- `x` is not past the point where the two roots of a trader with `β > 1` merge. -/
private def BelowFold (β x : ℝ) : Prop := 1 < β → x ≤ (β - √(β ^ 2 - 1)) / 2

section Roots

variable {β x y s : ℝ}

private lemma lt_half_of_belowFold (hβ : 1 < β) (h : BelowFold β x) : x < 1 / 2 := by
  have : β - 1 < √(β ^ 2 - 1) := (Real.lt_sqrt (by linarith)).2 (by nlinarith)
  linarith [h hβ]

private lemma disc_nonneg (hx : 0 ≤ x) (h : BelowFold β x) :
    0 ≤ (1 + 2 * x) ^ 2 - 4 * x * (1 + β) := by
  rcases lt_or_ge 1 β with hβ | hβ
  · have hr := Real.sq_sqrt (show 0 ≤ β ^ 2 - 1 by nlinarith)
    have h1 := Real.sqrt_nonneg (β ^ 2 - 1)
    have h2 : √(β ^ 2 - 1) ≤ β - 2 * x := by linarith [h hβ]
    nlinarith [mul_self_le_mul_self h1 h2]
  rcases le_or_gt (-1) β with hβ' | hβ'
  · nlinarith [sq_nonneg (2 * x - β), mul_nonneg (sub_nonneg.2 hβ) (neg_le_iff_add_nonneg.1 hβ')]
  · nlinarith [mul_nonneg hx (show 0 ≤ -β by linarith)]

private lemma belowFold_of_root_lt (hx : 0 ≤ x) (hy : 0 < y) (hy' : y ≤ 1 / 2)
    (hq : x * (1 + β - 2 * y) < y * (1 - y)) : BelowFold β x := by
  intro hβ
  have h1 : 2 * x < y := by
    have : x * (2 * (1 - y)) < y * (1 - y) :=
      (mul_le_mul_of_nonneg_left (by linarith) hx).trans_lt hq
    nlinarith
  have h2 : √(β ^ 2 - 1) ≤ β - 2 * x := by
    refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
    nlinarith [sq_nonneg (1 + 2 * x - 2 * y)]
  linarith

private lemma lowShare_nonneg : 0 ≤ lowShare β x := le_max_left _ _

private lemma lowShare_le_half_add (hx : 0 ≤ x) : lowShare β x ≤ (1 + 2 * x) / 2 :=
  max_le (by linarith) (by linarith [Real.sqrt_nonneg ((1 + 2 * x) ^ 2 - 4 * x * (1 + β))])

private lemma lowShare_lt_of_root_lt (hy : 0 < y) (hq : x * (1 + β - 2 * y) < y * (1 - y)) :
    lowShare β x < y := by
  refine max_lt hy ?_
  have : 1 + 2 * x - 2 * y < √((1 + 2 * x) ^ 2 - 4 * x * (1 + β)) := by
    rcases lt_or_ge (1 + 2 * x - 2 * y) 0 with h | h
    · exact h.trans_le (Real.sqrt_nonneg _)
    · exact (Real.lt_sqrt h).2 (by nlinarith)
  linarith

private lemma le_lowShare (hy : y ≤ (1 + 2 * x) / 2) (hq : y * (1 - y) ≤ x * (1 + β - 2 * y)) :
    y ≤ lowShare β x := by
  refine le_max_of_le_right ?_
  have : √((1 + 2 * x) ^ 2 - 4 * x * (1 + β)) ≤ 1 + 2 * x - 2 * y :=
    Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  linarith

private lemma lowShare_of_le_neg_one (hβ : β ≤ -1) (hx : 0 ≤ x) : lowShare β x = 0 := by
  refine max_eq_left ?_
  have : 1 + 2 * x ≤ √((1 + 2 * x) ^ 2 - 4 * x * (1 + β)) :=
    (Real.le_sqrt' (by linarith)).2
      (by nlinarith [mul_nonneg hx (show 0 ≤ -(1 + β) by linarith)])
  linarith

private lemma lowShare_zero : lowShare β 0 = 0 := by simp [lowShare]

private lemma lowShare_root (hβ : -1 < β) (hx : 0 ≤ x) (h : BelowFold β x) :
    lowShare β x * (1 - lowShare β x) = x * (1 + β - 2 * lowShare β x) := by
  have hsq := Real.sq_sqrt (disc_nonneg hx h)
  have hle : √((1 + 2 * x) ^ 2 - 4 * x * (1 + β)) ≤ 1 + 2 * x :=
    Real.sqrt_le_iff.2 ⟨by linarith, by
      nlinarith [mul_nonneg hx (show 0 ≤ 1 + β by linarith)]⟩
  rw [lowShare, max_eq_right (by linarith)]
  linear_combination (-1 / 4 : ℝ) * hsq

private lemma lowShare_pos (hβ : -1 < β) (hx : 0 < x) (h : BelowFold β x) : 0 < lowShare β x := by
  refine lowShare_nonneg.lt_of_ne fun h0 ↦ ?_
  have := lowShare_root hβ hx.le h
  rw [← h0] at this
  nlinarith [mul_pos hx (show 0 < 1 + β by linarith)]

private lemma lowShare_lt_lowShare {x' : ℝ} (hβ : -1 < β) (hx : 0 ≤ x) (hxx : x < x')
    (h : BelowFold β x') (h1 : lowShare β x < 1) : lowShare β x < lowShare β x' := by
  have hF : BelowFold β x := fun hb ↦ hxx.le.trans (h hb)
  have hr := lowShare_root hβ hx hF
  have hb : 0 < 1 + β - 2 * lowShare β x := by
    rcases le_or_gt 1 β with hb | hb
    · linarith
    · have := lowShare_lt_of_root_lt (β := β) (x := x) (y := (1 + β) / 2) (by linarith)
        (by ring_nf; nlinarith [mul_pos (show 0 < 1 + β by linarith) (sub_pos.2 hb)])
      linarith
  have hlt : lowShare β x * (1 - lowShare β x) < x' * (1 + β - 2 * lowShare β x) :=
    hr.trans_lt (mul_lt_mul_of_pos_right hxx hb)
  refine (le_lowShare ?_ hlt.le).lt_of_ne fun he ↦ ?_
  · linarith [lowShare_le_half_add (β := β) hx]
  · rw [he] at hlt
    exact hlt.ne (lowShare_root hβ (hx.trans hxx.le) h)

private lemma lowShare_mono {x' : ℝ} (hx : 0 ≤ x) (hxx : x ≤ x') (h : BelowFold β x')
    (h1 : lowShare β x < 1) : lowShare β x ≤ lowShare β x' := by
  rcases le_or_gt β (-1) with hβ | hβ
  · rw [lowShare_of_le_neg_one hβ hx, lowShare_of_le_neg_one hβ (hx.trans hxx)]
  rcases hxx.eq_or_lt with rfl | hlt
  · exact le_rfl
  exact (lowShare_lt_lowShare hβ hx hlt h h1).le

private lemma isShare_lowShare (hx : 0 ≤ x) (h : BelowFold β x) (h1 : lowShare β x < 1) :
    IsShare β x (lowShare β x) :=
  ⟨lowShare_nonneg, h1, fun hβ ↦ lowShare_of_le_neg_one hβ hx, fun hβ ↦ lowShare_root hβ hx h⟩

/-- A share is the lower root, or `β > 1` and it is the upper root, above one half. -/
private lemma IsShare.belowFold_and (hs : IsShare β x s) (hx : 0 < x) :
    BelowFold β x ∧
      (s = lowShare β x ∨ 1 < β ∧ s + lowShare β x = 1 + 2 * x ∧ 1 / 2 < s) := by
  obtain ⟨hs0, hs1, hz, hq⟩ := hs
  rcases le_or_gt β (-1) with hβ | hβ
  · exact ⟨fun h ↦ by linarith, Or.inl (by rw [hz hβ, lowShare_of_le_neg_one hβ hx.le])⟩
  have hq := hq hβ
  have hF : BelowFold β x := by
    intro h1
    have h2 : x < 1 / 2 := by
      by_contra h2
      nlinarith [mul_pos hx (sub_pos.2 h1),
        mul_nonneg (sub_pos.2 hs1).le (show 0 ≤ 2 * x - s by linarith)]
    have : √(β ^ 2 - 1) ≤ β - 2 * x :=
      Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith [sq_nonneg (1 + 2 * x - 2 * s)]⟩
    linarith
  refine ⟨hF, ?_⟩
  have hr := lowShare_root hβ hx.le hF
  have hmid := lowShare_le_half_add (β := β) hx.le
  have : (s - lowShare β x) * (s + lowShare β x - (1 + 2 * x)) = 0 := by
    linear_combination (-1 : ℝ) * hq + hr
  rcases mul_eq_zero.1 this with h | h
  · exact Or.inl (sub_eq_zero.1 h)
  rcases eq_or_ne s (lowShare β x) with he | he
  · exact Or.inl he
  have hsum : s + lowShare β x = 1 + 2 * x := by linarith
  have hge : (1 + 2 * x) / 2 ≤ s := by linarith
  have hprod : (1 - s) * (1 - lowShare β x) = x * (β - 1) := by
    have hs' : s = 1 + 2 * x - lowShare β x := by linarith
    rw [hs']
    linear_combination hr
  refine Or.inr ⟨?_, hsum, by linarith⟩
  have : 0 < x * (β - 1) := hprod ▸ mul_pos (by linarith) (by linarith)
  linarith [pos_of_mul_pos_right this hx.le]

private lemma isShare_upper (hβ : 1 < β) (hx : 0 < x) (h : BelowFold β x) :
    IsShare β x (1 + 2 * x - lowShare β x) ∧ 1 / 2 < 1 + 2 * x - lowShare β x := by
  have hr := lowShare_root (by linarith : -1 < β) hx.le h
  have hmid := lowShare_le_half_add (β := β) hx.le
  have hh := lt_half_of_belowFold hβ h
  have h1 : lowShare β x < 1 := by linarith
  have hprod : (1 - (1 + 2 * x - lowShare β x)) * (1 - lowShare β x) = x * (β - 1) := by
    linear_combination hr
  have hpos : 0 < 1 - (1 + 2 * x - lowShare β x) :=
    pos_of_mul_pos_left (hprod ▸ mul_pos hx (sub_pos.2 hβ)) (by linarith)
  refine ⟨⟨by linarith, by linarith, fun _ ↦ by linarith, fun _ ↦ ?_⟩, by linarith⟩
  linear_combination hr

end Roots

/-! ### The curve of a trader with `β > 1` -/

/-- The inequality behind uniqueness. A root of the quadratic-in-`v` below, at `v₁ ∈ [0, 1/2)`,
is crossed upwards. -/
lemma crossing {t c b B v₁ v₂ : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hc : 0 < c) (hB : 0 < B)
    (h0 : 0 ≤ v₁) (h12 : v₁ < v₂) (h2 : v₂ ≤ 1 / 2)
    (heq : t * (1 - t * v₁) * (B + 2 * v₁) - c * (1 - v₁) * (b - 2 * t * v₁) = 0) :
    0 < t * (1 - t * v₂) * (B + 2 * v₂) - c * (1 - v₂) * (b - 2 * t * v₂) := by
  set A := 2 * t - t ^ 2 * B + 2 * c * t + c * b with hA
  have key : (1 - v₁) * (A - 2 * t * (t + c) * (v₁ + 1 / 2))
      = t * (2 * (1 + c) + B * (1 - t) - (t + c) * (1 + v₁)) := by
    rw [hA]
    linear_combination (-1 : ℝ) * heq
  have hpos : 0 < 2 * (1 + c) + B * (1 - t) - (t + c) * (1 + v₁) := by
    have h3 : (t + c) * (1 + v₁) ≤ (1 + c) * (1 + v₁) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h4 : (1 + c) * (1 + v₁) < (1 + c) * 2 :=
      mul_lt_mul_of_pos_left (by linarith) (by linarith)
    linarith [mul_nonneg hB.le (sub_nonneg.2 ht1)]
  have h5 : 0 < A - 2 * t * (t + c) * (v₁ + 1 / 2) :=
    pos_of_mul_pos_right (key ▸ mul_pos ht hpos) (by linarith)
  have h6 : 0 < A - 2 * t * (t + c) * (v₁ + v₂) := by
    have := mul_le_mul_of_nonneg_left (show v₁ + v₂ ≤ v₁ + 1 / 2 by linarith)
      (show 0 ≤ 2 * t * (t + c) by positivity)
    linarith
  have := mul_pos (sub_pos.2 h12) h6
  rw [hA] at this
  linear_combination this - heq

/-- The value of `z = 1 / ∑ θ` at which a trader with tolerance `δ` and beta `β` has share `u`. -/
private noncomputable def curve (δ β u : ℝ) : ℝ := u * (1 - u) / (δ * (1 + β - 2 * u))

private lemma curve_pos {δ β u : ℝ} (hδ : 0 < δ) (hβ : 1 < β) (h0 : 0 < u) (h1 : u < 1) :
    0 < curve δ β u :=
  div_pos (mul_pos h0 (by linarith)) (mul_pos hδ (by linarith))

private lemma eq_curve {δ β z u : ℝ} (hδ : 0 < δ) (hβ : 1 < β) (hu : IsShare β (δ * z) u) :
    z = curve δ β u := by
  have h := hu.2.2.2 (by linarith)
  have : 0 < 1 + β - 2 * u := by linarith [hu.2.1]
  rw [curve, eq_div_iff (by positivity)]
  linear_combination (-1 : ℝ) * h

private lemma isShare_curve {δ β u : ℝ} (hδ : 0 < δ) (hβ : 1 < β) (h0 : 0 ≤ u) (h1 : u < 1) :
    IsShare β (δ * curve δ β u) u := by
  refine ⟨h0, h1, fun h ↦ by linarith, fun _ ↦ ?_⟩
  have h : 1 + β - 2 * u ≠ 0 := by linarith
  rw [curve, ← mul_div_assoc, mul_div_mul_left _ _ hδ.ne', div_mul_cancel₀ _ h]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {δ β : ι → ℝ} {k : ι}

/-- If the others' shares at `v₁`, scaled by `1 - u`, are bounded by `t` with `∑ t ≤ 1`, then on
the curve of `k` the others take less than `1 - u`. -/
private lemma sum_lowShare_lt_of_scaled (hδ : ∀ i, 0 < δ i) (hk : 1 < β k) {u v₁ : ℝ}
    (hu : 1 / 2 ≤ u) (hv : 0 ≤ v₁) (huv : v₁ < 1 - u) (t : ι → ℝ) (ht : ∀ j, 0 ≤ t j)
    (hsum : ∑ j ∈ univ.erase k, t j ≤ 1)
    (heq : ∀ j ≠ k, -1 < β j → 0 < t j ∧
      t j * (1 - t j * v₁) * (β k - 1 + 2 * v₁)
        - δ j / δ k * (1 - v₁) * (1 + β j - 2 * t j * v₁) = 0) :
    (∀ j ≠ k, BelowFold (β j) (δ j * curve (δ k) (β k) u)) ∧
      ∑ j ∈ univ.erase k, lowShare (β j) (δ j * curve (δ k) (β k) u) < 1 - u := by
  have hu1 : u < 1 := by linarith
  set z := curve (δ k) (β k) u with hz
  have hz0 : 0 < z := curve_pos (hδ k) hk (by linarith) hu1
  have each : ∀ j ≠ k, -1 < β j →
      BelowFold (β j) (δ j * z) ∧ lowShare (β j) (δ j * z) < t j * (1 - u) := by
    intro j hj hβ
    obtain ⟨ht0, he⟩ := heq j hj hβ
    have ht1 : t j ≤ 1 := (single_le_sum (fun i _ ↦ ht i)
      (mem_erase.2 ⟨hj, mem_univ j⟩)).trans hsum
    have hF := crossing ht0 ht1 (div_pos (hδ j) (hδ k)) (sub_pos.2 hk) hv huv
      (by linarith) he
    set v := 1 - u with hvdef
    have hv0 : 0 < v := by linarith
    have hD : 0 < β k - 1 + 2 * v := by linarith
    have hx : δ j * z = δ j / δ k * (v * (1 - v)) / (β k - 1 + 2 * v) := by
      have h1 : 1 + β k - 2 * u = β k - 1 + 2 * v := by rw [hvdef]; ring
      have h2 : u * (1 - u) = v * (1 - v) := by rw [hvdef]; ring
      rw [hz, curve, h1, h2]
      have := (hδ k).ne'
      field_simp
    have hq : δ j * z * (1 + β j - 2 * (t j * v)) < t j * v * (1 - t j * v) := by
      rw [hx, div_mul_eq_mul_div, div_lt_iff₀ hD]
      have := mul_pos hv0 hF
      linear_combination this
    have hy : 0 < t j * v := mul_pos ht0 hv0
    have hy' : t j * v ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_right ht1 hv0.le
      linarith
    exact ⟨belowFold_of_root_lt (mul_pos (hδ j) hz0).le hy hy' hq,
      lowShare_lt_of_root_lt hy hq⟩
  refine ⟨fun j hj ↦ ?_, ?_⟩
  · rcases le_or_gt (β j) (-1) with h | h
    · exact fun h1 ↦ by linarith
    · exact (each j hj h).1
  have le : ∀ j ∈ univ.erase k, lowShare (β j) (δ j * z) ≤ t j * (1 - u) := by
    intro j hj
    rcases le_or_gt (β j) (-1) with h | h
    · rw [lowShare_of_le_neg_one h (mul_pos (hδ j) hz0).le]
      exact mul_nonneg (ht j) (by linarith)
    · exact (each j (ne_of_mem_erase hj) h).2.le
  by_cases h : ∃ j ∈ univ.erase k, -1 < β j
  · obtain ⟨j, hj, hβ⟩ := h
    calc ∑ j ∈ univ.erase k, lowShare (β j) (δ j * z)
        < ∑ j ∈ univ.erase k, t j * (1 - u) :=
          sum_lt_sum le ⟨j, hj, (each j (ne_of_mem_erase hj) hβ).2⟩
      _ = (∑ j ∈ univ.erase k, t j) * (1 - u) := (sum_mul ..).symm
      _ ≤ 1 - u := mul_le_of_le_one_left (by linarith) hsum
  · push Not at h
    rw [sum_eq_zero fun j hj ↦ lowShare_of_le_neg_one (h j hj) (mul_pos (hδ j) hz0).le]
    linarith

/-- Along the curve of `k`: once the others take at most `1 - u'`, they take less than `1 - u`
for every smaller `u ≥ 1/2`. -/
private lemma sum_lowShare_lt (hδ : ∀ i, 0 < δ i) (hk : 1 < β k) {u u' : ℝ} (hu : 1 / 2 ≤ u)
    (huu : u < u') (hu' : u' < 1)
    (hF : ∀ j ≠ k, BelowFold (β j) (δ j * curve (δ k) (β k) u'))
    (hsum : ∑ j ∈ univ.erase k, lowShare (β j) (δ j * curve (δ k) (β k) u') ≤ 1 - u') :
    (∀ j ≠ k, BelowFold (β j) (δ j * curve (δ k) (β k) u)) ∧
      ∑ j ∈ univ.erase k, lowShare (β j) (δ j * curve (δ k) (β k) u) < 1 - u := by
  set z := curve (δ k) (β k) u' with hz
  have hz0 : 0 < z := curve_pos (hδ k) hk (by linarith) hu'
  obtain ⟨v, hv⟩ : ∃ v, v = 1 - u' := ⟨_, rfl⟩
  rw [← hv] at hsum
  have hv0 : 0 < v := by linarith
  refine sum_lowShare_lt_of_scaled hδ hk hu (v₁ := v) hv0.le (by linarith)
    (fun j ↦ lowShare (β j) (δ j * z) / v) (fun j ↦ div_nonneg lowShare_nonneg hv0.le) ?_
    fun j hj hβ ↦ ?_
  · rw [← sum_div, div_le_one hv0]
    exact hsum
  have hx : 0 < δ j * z := mul_pos (hδ j) hz0
  refine ⟨div_pos (lowShare_pos hβ hx (hF j hj)) hv0, ?_⟩
  have hr := lowShare_root hβ hx.le (hF j hj)
  set s := lowShare (β j) (δ j * z)
  have hD : 0 < β k - 1 + 2 * v := by linarith
  have hzv : z * (δ k * (β k - 1 + 2 * v)) = v * (1 - v) := by
    have h1 : 1 + β k - 2 * u' = β k - 1 + 2 * v := by rw [hv]; ring
    have h2 : u' * (1 - u') = v * (1 - v) := by rw [hv]; ring
    rw [hz, curve, h1, h2, div_mul_cancel₀ _ (mul_pos (hδ k) hD).ne']
  have e1 : s / v * v = s := div_mul_cancel₀ _ hv0.ne'
  rw [mul_assoc 2, e1]
  have h3 : s * (1 - s) * (β k - 1 + 2 * v) - δ j / δ k * (v * (1 - v)) * (1 + β j - 2 * s)
      = 0 := by
    have : δ j / δ k * (v * (1 - v)) = δ j * z * (β k - 1 + 2 * v) := by
      rw [← hzv]
      have := (hδ k).ne'
      field_simp
    rw [this]
    linear_combination (β k - 1 + 2 * v) * hr
  have e2 : v * (s / v) = s := mul_div_cancel₀ _ hv0.ne'
  refine (mul_eq_zero.1 (?_ : v * _ = 0)).resolve_left hv0.ne'
  linear_combination h3 + (1 - s) * (β k - 1 + 2 * v) * e2

/-- The same when `k` can report `∞`: then the others take less than `1 - u` everywhere. -/
private lemma sum_lowShare_lt_of_extreme (hδ : ∀ i, 0 < δ i) (hk : 1 < β k)
    (hC : ∑ j ∈ univ.erase k, δ j * max (1 + β j) 0 ≤ δ k * (β k - 1))
    {u : ℝ} (hu : 1 / 2 ≤ u) (hu1 : u < 1) :
    (∀ j ≠ k, BelowFold (β j) (δ j * curve (δ k) (β k) u)) ∧
      ∑ j ∈ univ.erase k, lowShare (β j) (δ j * curve (δ k) (β k) u) < 1 - u := by
  have hB : 0 < δ k * (β k - 1) := mul_pos (hδ k) (sub_pos.2 hk)
  refine sum_lowShare_lt_of_scaled hδ hk hu (v₁ := 0) le_rfl (by linarith)
    (fun j ↦ δ j * max (1 + β j) 0 / (δ k * (β k - 1)))
    (fun j ↦ div_nonneg (mul_nonneg (hδ j).le (le_max_right _ _)) hB.le) ?_ fun j _ hβ ↦ ?_
  · rw [← sum_div, div_le_one hB]
    exact hC
  have h1 : max (1 + β j) 0 = 1 + β j := max_eq_left (by linarith)
  refine ⟨div_pos (mul_pos (hδ j) (by rw [h1]; linarith)) hB, ?_⟩
  have := (hδ k).ne'
  have := (sub_pos.2 hk).ne'
  simp only [mul_zero, sub_zero, add_zero, mul_one, h1]
  field_simp
  ring

/-! ### Finite equilibria in shares -/

/-- A finite equilibrium: `z = 1 / ∑ θ` and the shares `s`. -/
private structure IsShareProfile (δ β : ι → ℝ) (z : ℝ) (s : ι → ℝ) : Prop where
  /-- The total is finite. -/
  pos : 0 < z
  /-- The shares add up to one. -/
  sum_eq : ∑ i, s i = 1
  /-- Each share solves its equation. -/
  isShare : ∀ i, IsShare (β i) (δ i * z) (s i)

namespace IsShareProfile

variable {z z' : ℝ} {s s' : ι → ℝ}

omit [DecidableEq ι] in
private lemma belowFold (h : IsShareProfile δ β z s) (hδ : ∀ i, 0 < δ i) (i : ι) :
    BelowFold (β i) (δ i * z) :=
  ((h.isShare i).belowFold_and (mul_pos (hδ i) h.pos)).1

omit [DecidableEq ι] in
private lemma upper (h : IsShareProfile δ β z s) (hδ : ∀ i, 0 < δ i) {i : ι}
    (hi : s i ≠ lowShare (β i) (δ i * z)) :
    1 < β i ∧ s i + lowShare (β i) (δ i * z) = 1 + 2 * (δ i * z) ∧ 1 / 2 < s i :=
  ((h.isShare i).belowFold_and (mul_pos (hδ i) h.pos)).2.resolve_left hi

omit [DecidableEq ι] in
private lemma add_le_one (h : IsShareProfile δ β z s) {i j : ι} (hij : i ≠ j) : s i + s j ≤ 1 := by
  classical
  rw [← h.sum_eq, ← sum_pair (f := s) hij]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun l _ _ ↦ (h.isShare l).1

omit [DecidableEq ι] in
private lemma eq_lowShare_of_ne (h : IsShareProfile δ β z s) (hδ : ∀ i, 0 < δ i)
    (hk : s k ≠ lowShare (β k) (δ k * z)) {j : ι} (hj : j ≠ k) :
    s j = lowShare (β j) (δ j * z) := by
  classical
  by_contra hne
  linarith [(h.upper hδ hk).2.2, (h.upper hδ hne).2.2, h.add_le_one hj]

private lemma sum_erase (h : IsShareProfile δ β z s) (k : ι) :
    ∑ j ∈ univ.erase k, s j = 1 - s k := by
  rw [sum_erase_eq_sub (mem_univ k), h.sum_eq]

private lemma sum_erase_lowShare (h : IsShareProfile δ β z s)
    (hs : ∀ j ≠ k, s j = lowShare (β j) (δ j * z)) :
    ∑ j ∈ univ.erase k, lowShare (β j) (δ j * z) = 1 - s k := by
  rw [← h.sum_erase]
  exact sum_congr rfl fun j hj ↦ (hs j (ne_of_mem_erase hj)).symm

end IsShareProfile

variable {z z' : ℝ} {s s' : ι → ℝ}

omit [DecidableEq ι] in
/-- Two profiles with every share on the lower root are equal. -/
private lemma eq_of_forall_lowShare (hδ : ∀ i, 0 < δ i) (hβ : ∑ i, β i = 1)
    (h : IsShareProfile δ β z s) (h' : IsShareProfile δ β z' s')
    (hs : ∀ j, s j = lowShare (β j) (δ j * z)) (hs' : ∀ j, s' j = lowShare (β j) (δ j * z')) :
    z = z' := by
  classical
  have key : ∀ {z z' : ℝ} {s s' : ι → ℝ}, IsShareProfile δ β z s → IsShareProfile δ β z' s' →
      (∀ j, s j = lowShare (β j) (δ j * z)) → (∀ j, s' j = lowShare (β j) (δ j * z')) →
      ¬z < z' := by
    intro z z' s s' h h' hs hs' hlt
    obtain ⟨i, -, hi⟩ : ∃ i ∈ univ, (-1 : ℝ) < β i := by
      by_contra hc
      push Not at hc
      have := sum_nonpos fun i hi ↦ (hc i hi).trans (by norm_num : (-1 : ℝ) ≤ 0)
      linarith
    have h1 : ∀ j, lowShare (β j) (δ j * z) < 1 := fun j ↦ hs j ▸ (h.isShare j).2.1
    have hx : ∀ j, 0 ≤ δ j * z := fun j ↦ (mul_pos (hδ j) h.pos).le
    have : ∑ j, s j < ∑ j, s' j := by
      refine sum_lt_sum (fun j _ ↦ ?_) ⟨i, mem_univ i, ?_⟩
      · rw [hs, hs']
        exact lowShare_mono (hx j) (mul_le_mul_of_nonneg_left hlt.le (hδ j).le)
          (h'.belowFold hδ j) (h1 j)
      · rw [hs, hs']
        exact lowShare_lt_lowShare hi (hx i) (mul_lt_mul_of_pos_left hlt (hδ i))
          (h'.belowFold hδ i) (h1 i)
    rw [h.sum_eq, h'.sum_eq] at this
    exact this.false
  exact le_antisymm (not_lt.1 (key h' h hs' hs)) (not_lt.1 (key h h' hs hs'))

omit [DecidableEq ι] in
/-- Two different traders cannot be on their upper roots in two profiles. -/
private lemma false_of_two_upper (hδ : ∀ i, 0 < δ i) (h : IsShareProfile δ β z s)
    (h' : IsShareProfile δ β z' s') {k m : ι} (hkm : k ≠ m) (hzz : z ≤ z')
    (hk : s k ≠ lowShare (β k) (δ k * z)) (hm : s' m ≠ lowShare (β m) (δ m * z')) : False := by
  classical
  obtain ⟨hβk, -, hsk⟩ := h.upper hδ hk
  obtain ⟨-, hsum_m, hsm⟩ := h'.upper hδ hm
  have hk' : s' k = lowShare (β k) (δ k * z') := h'.eq_lowShare_of_ne hδ hm hkm
  have hx' : 0 < δ k * z' := mul_pos (hδ k) h'.pos
  obtain ⟨hU, hU2⟩ := isShare_upper hβk hx' (h'.belowFold hδ k)
  rw [← hk'] at hU hU2
  set u := 1 + 2 * (δ k * z') - s' k with hu
  have hz' : z' = curve (δ k) (β k) u := eq_curve (hδ k) hβk hU
  have hlow : s' k < 1 / 2 := by linarith [h'.add_le_one hkm]
  have hus : u ≤ s k := by
    have hr := lowShare_root (by linarith : -1 < β k) hx'.le (h'.belowFold hδ k)
    rw [← hk'] at hr
    have hq := (h.isShare k).2.2.2 (by linarith)
    have hmono : 0 ≤ (δ k * z' - δ k * z) * (1 + β k - 2 * s k) :=
      mul_nonneg (sub_nonneg.2 (mul_le_mul_of_nonneg_left hzz (hδ k).le))
        (by linarith [(h.isShare k).2.1])
    have : 0 ≤ (s k - s' k) * (s k - u) := by
      have e : (s k - s' k) * (s k - u) = (δ k * z' - δ k * z) * (1 + β k - 2 * s k) := by
        rw [hu]
        linear_combination (-1 : ℝ) * hq + hr
      rwa [e]
    linarith [nonneg_of_mul_nonneg_right this (by linarith)]
  have hsum : ∑ j ∈ univ.erase k, lowShare (β j) (δ j * z') ≤ 1 - u := by
    have hsum := h.sum_erase_lowShare fun j hj ↦ h.eq_lowShare_of_ne hδ hk hj
    rcases hus.eq_or_lt with he | hlt
    · have : z = z' := by rw [hz', he]; exact eq_curve (hδ k) hβk (h.isShare k)
      rw [← this, he, hsum]
    · rw [eq_curve (hδ k) hβk (h.isShare k)] at hsum
      have := (sum_lowShare_lt hδ hβk hU2.le hlt (h.isShare k).2.1
        (fun j _ ↦ eq_curve (hδ k) hβk (h.isShare k) ▸ h.belowFold hδ j) hsum.le).2
      rw [← hz'] at this
      exact this.le
  have hmem : m ∈ univ.erase k := mem_erase.2 ⟨hkm.symm, mem_univ m⟩
  set R := ∑ j ∈ (univ.erase k).erase m, s' j with hR
  have hrest : ∑ j ∈ (univ.erase k).erase m, lowShare (β j) (δ j * z') = R :=
    sum_congr rfl fun j hj ↦ (h'.eq_lowShare_of_ne hδ hm (ne_of_mem_erase hj)).symm
  have hR0 : 0 ≤ R := sum_nonneg fun j _ ↦ (h'.isShare j).1
  have htot : s' m + R = 1 - s' k := by
    rw [hR, add_sum_erase _ _ hmem, h'.sum_erase]
  rw [← add_sum_erase _ _ hmem, hrest] at hsum
  linarith [mul_pos (hδ m) h'.pos]

omit [DecidableEq ι] in
/-- Two profiles in which only `k` may be on its upper root are equal if it is there in one. -/
private lemma eq_of_upper (hδ : ∀ i, 0 < δ i) (h : IsShareProfile δ β z s)
    (h' : IsShareProfile δ β z' s') (hk : s k ≠ lowShare (β k) (δ k * z))
    (hs' : ∀ j ≠ k, s' j = lowShare (β j) (δ j * z')) : z = z' ∧ s k = s' k := by
  classical
  obtain ⟨hβk, -, hsk⟩ := h.upper hδ hk
  have hs : ∀ j ≠ k, s j = lowShare (β j) (δ j * z) := fun j hj ↦ h.eq_lowShare_of_ne hδ hk hj
  have hz : z = curve (δ k) (β k) (s k) := eq_curve (hδ k) hβk (h.isShare k)
  have hz' : z' = curve (δ k) (β k) (s' k) := eq_curve (hδ k) hβk (h'.isShare k)
  have hsum := h.sum_erase_lowShare hs
  have hsum' := h'.sum_erase_lowShare hs'
  have hF : ∀ j, BelowFold (β j) (δ j * curve (δ k) (β k) (s k)) := hz ▸ h.belowFold hδ
  have hF' : ∀ j, BelowFold (β j) (δ j * curve (δ k) (β k) (s' k)) := hz' ▸ h'.belowFold hδ
  have hsum_c := hz ▸ hsum
  have hsum_c' := hz' ▸ hsum'
  suffices he : s k = s' k from ⟨by rw [hz, hz', he], he⟩
  have hu1 := (h.isShare k).2.1
  have hu1' := (h'.isShare k).2.1
  rcases lt_trichotomy (s' k) (s k) with hlt | he | hlt
  · exfalso
    rcases le_or_gt (1 / 2) (s' k) with h2 | h2
    · exact (sum_lowShare_lt hδ hβk h2 hlt hu1 (fun j _ ↦ hF j) hsum_c.le).2.ne hsum_c'
    obtain ⟨hFh, hlth⟩ := sum_lowShare_lt hδ hβk le_rfl hsk hu1 (fun j _ ↦ hF j) hsum_c.le
    have hcur : z' ≤ curve (δ k) (β k) (1 / 2) := by
      have hδk := hδ k
      have h0 := (h'.isShare k).1
      have h3 : 0 < 1 + β k - 2 * s' k := by linarith
      have h4 : 0 < 1 + β k - 2 * (1 / 2) := by linarith
      rw [hz', curve, curve, div_le_div_iff₀ (mul_pos hδk h3) (mul_pos hδk h4)]
      have := mul_nonneg hδk.le (add_nonneg
        (mul_nonneg (show 0 ≤ β k by linarith) (sq_nonneg (1 - 2 * s' k)))
        (show 0 ≤ 1 - 2 * s' k by linarith))
      linear_combination this / 4
    have : ∑ j ∈ univ.erase k, lowShare (β j) (δ j * z')
        ≤ ∑ j ∈ univ.erase k, lowShare (β j) (δ j * curve (δ k) (β k) (1 / 2)) := by
      refine sum_le_sum fun j hj ↦ ?_
      exact lowShare_mono (mul_pos (hδ j) h'.pos).le
        (mul_le_mul_of_nonneg_left hcur (hδ j).le) (hFh j (ne_of_mem_erase hj))
        (hs' j (ne_of_mem_erase hj) ▸ (h'.isShare j).2.1)
    rw [hsum'] at this
    linarith
  · exact he.symm
  · exact absurd hsum_c
      (sum_lowShare_lt hδ hβk hsk.le hlt hu1' (fun j _ ↦ hF' j) hsum_c'.le).2.ne

omit [DecidableEq ι] in
/-- There is at most one finite equilibrium. -/
private theorem IsShareProfile.unique (hδ : ∀ i, 0 < δ i) (hβ : ∑ i, β i = 1)
    (h : IsShareProfile δ β z s) (h' : IsShareProfile δ β z' s') : z = z' ∧ s = s' := by
  classical
  have main : ∀ {z z' : ℝ} {s s' : ι → ℝ} {k : ι}, IsShareProfile δ β z s →
      IsShareProfile δ β z' s' → s k ≠ lowShare (β k) (δ k * z) → z = z' ∧ s = s' := by
    intro z z' s s' k h h' hk
    have hs' : ∀ m ≠ k, s' m = lowShare (β m) (δ m * z') := by
      intro m hm
      by_contra hne
      rcases le_total z z' with hzz | hzz
      · exact false_of_two_upper hδ h h' hm.symm hzz hk hne
      · exact false_of_two_upper hδ h' h hm hzz hne hk
    obtain ⟨hzz, hkk⟩ := eq_of_upper hδ h h' hk hs'
    refine ⟨hzz, funext fun j ↦ ?_⟩
    rcases eq_or_ne j k with rfl | hj
    · exact hkk
    · rw [h.eq_lowShare_of_ne hδ hk hj, hs' j hj, hzz]
  by_cases hu : ∃ k, s k ≠ lowShare (β k) (δ k * z)
  · exact main h h' hu.choose_spec
  by_cases hu' : ∃ k, s' k ≠ lowShare (β k) (δ k * z')
  · obtain ⟨h1, h2⟩ := main h' h hu'.choose_spec
    exact ⟨h1.symm, h2.symm⟩
  push Not at hu hu'
  have hzz := eq_of_forall_lowShare hδ hβ h h' hu hu'
  exact ⟨hzz, funext fun j ↦ by rw [hu, hu', hzz]⟩

/-- A trader who can report `∞` excludes every finite equilibrium. -/
private lemma false_of_extreme (hδ : ∀ i, 0 < δ i) (h : IsShareProfile δ β z s) (hk : 1 < β k)
    (hC : ∑ j ∈ univ.erase k, δ j * max (1 + β j) 0 ≤ δ k * (β k - 1)) : False := by
  by_cases hsk : s k = lowShare (β k) (δ k * z)
  swap
  · have h2 := (h.upper hδ hsk).2.2
    have hz := eq_curve (hδ k) hk (h.isShare k)
    have := (sum_lowShare_lt_of_extreme hδ hk hC h2.le (h.isShare k).2.1).2
    rw [← hz, h.sum_erase_lowShare fun j hj ↦ h.eq_lowShare_of_ne hδ hsk hj] at this
    exact this.false
  have hx : 0 < δ k * z := mul_pos (hδ k) h.pos
  obtain ⟨hU, hU2⟩ := isShare_upper hk hx (h.belowFold hδ k)
  rw [← hsk] at hU hU2
  set u := 1 + 2 * (δ k * z) - s k with hu
  have hz : z = curve (δ k) (β k) u := eq_curve (hδ k) hk hU
  have hlt := (sum_lowShare_lt_of_extreme hδ hk hC hU2.le hU.2.1).2
  rw [← hz] at hlt
  have hmid : s k ≤ (1 + 2 * (δ k * z)) / 2 := hsk ▸ lowShare_le_half_add hx.le
  by_cases hm : ∃ m ≠ k, s m ≠ lowShare (β m) (δ m * z)
  · obtain ⟨m, hmk, hm⟩ := hm
    have h1 := (h.upper hδ hm).2.1
    have h2 : lowShare (β m) (δ m * z) ≤ ∑ j ∈ univ.erase k, lowShare (β j) (δ j * z) :=
      single_le_sum (f := fun j ↦ lowShare (β j) (δ j * z)) (fun _ _ ↦ lowShare_nonneg)
        (mem_erase.2 ⟨hmk, mem_univ m⟩)
    linarith [h.add_le_one hmk, mul_pos (hδ m) h.pos]
  · push Not at hm
    rw [h.sum_erase_lowShare hm] at hlt
    linarith

/-! ### Existence of a finite equilibrium -/

omit [DecidableEq ι] in
/-- When the beta of one of at least two traders is below two, another trader has a beta above `-1`,
and so reports a positive tolerance. -/
lemma exists_ne_neg_one_lt (hcard : 2 ≤ Fintype.card ι) (hβ : ∑ i, β i = 1) {i : ι}
    (hi : β i < 2) : ∃ j ≠ i, -1 < β j := by
  classical
  by_contra hc
  push Not at hc
  have h1 : ∑ j ∈ univ.erase i, β j ≤ ∑ _j ∈ univ.erase i, (-1 : ℝ) :=
    sum_le_sum fun j hj ↦ hc j (ne_of_mem_erase hj)
  rw [sum_erase_eq_sub (mem_univ i), hβ, sum_const, card_erase_of_mem (mem_univ i), card_univ,
    nsmul_eq_mul, Nat.cast_sub (by lia)] at h1
  have : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hcard
  push_cast at h1
  linarith

omit [Fintype ι] [DecidableEq ι] in
private lemma continuous_sum_lowShare (t : Finset ι) :
    Continuous fun z ↦ ∑ j ∈ t, lowShare (β j) (δ j * z) := by
  unfold lowShare
  fun_prop

omit [DecidableEq ι] in
/-- A total of one on the lower roots is an equilibrium. -/
private lemma isShareProfile_lowShare (hcard : 2 ≤ Fintype.card ι) (hδ : ∀ i, 0 < δ i)
    (hβ : ∑ i, β i = 1) (hz : 0 < z) (hF : ∀ i, BelowFold (β i) (δ i * z))
    (hsum : ∑ i, lowShare (β i) (δ i * z) = 1) :
    IsShareProfile δ β z fun i ↦ lowShare (β i) (δ i * z) := by
  classical
  have hx : ∀ i, 0 < δ i * z := fun i ↦ mul_pos (hδ i) hz
  refine ⟨hz, hsum, fun i ↦ isShare_lowShare (hx i).le (hF i) ?_⟩
  rcases le_or_gt (β i) 1 with hi | hi
  swap
  · linarith [lowShare_le_half_add (β := β i) (hx i).le, lt_half_of_belowFold hi (hF i)]
  obtain ⟨j, hj, hjβ⟩ := exists_ne_neg_one_lt hcard hβ (i := i) (by linarith)
  have h1 := sum_le_sum_of_subset_of_nonneg (f := fun l ↦ lowShare (β l) (δ l * z))
    (subset_univ {i, j}) fun _ _ _ ↦ lowShare_nonneg
  rw [sum_pair hj.symm, hsum] at h1
  linarith [lowShare_pos hjβ (hx j) (hF j)]

omit [DecidableEq ι] in
/-- The lower roots reach a total of one below `z₁`, or `z₁` itself. -/
private lemma exists_of_one_le_sum (hcard : 2 ≤ Fintype.card ι) (hδ : ∀ i, 0 < δ i)
    (hβ : ∑ i, β i = 1) {z₁ : ℝ} (hz₁ : 0 ≤ z₁) (hF : ∀ i, BelowFold (β i) (δ i * z₁))
    (h1 : 1 ≤ ∑ i, lowShare (β i) (δ i * z₁)) : ∃ z s, IsShareProfile δ β z s := by
  classical
  have h0 : ∑ i, lowShare (β i) (δ i * 0) = 0 := by simp [lowShare_zero]
  obtain ⟨z, hz, hsum⟩ := intermediate_value_Icc hz₁
    (continuous_sum_lowShare (δ := δ) (β := β) univ).continuousOn
    (show (1 : ℝ) ∈ Set.Icc _ _ from ⟨h0.le.trans zero_le_one, h1⟩)
  have hz0 : 0 < z := hz.1.lt_of_ne fun h ↦ by
    change ∑ j, lowShare (β j) (δ j * z) = 1 at hsum
    rw [← h, h0] at hsum
    exact zero_ne_one hsum
  exact ⟨z, _, isShareProfile_lowShare hcard hδ hβ hz0
    (fun i hi ↦ (mul_le_mul_of_nonneg_left hz.2 (hδ i).le).trans (hF i hi)) hsum⟩

/-- If no trader can report `∞`, there is a finite equilibrium. -/
private lemma exists_isShareProfile (hcard : 2 ≤ Fintype.card ι) (hδ : ∀ i, 0 < δ i)
    (hβ : ∑ i, β i = 1)
    (hC : ∀ k, 1 < β k → δ k * (β k - 1) < ∑ j ∈ univ.erase k, δ j * max (1 + β j) 0) :
    ∃ z s, IsShareProfile δ β z s := by
  by_cases hP : ∃ k, 1 < β k
  swap
  · push Not at hP
    set Z := ∑ i, 1 / δ i with hZ
    have hZ0 : 0 ≤ Z := sum_nonneg fun i _ ↦ (one_div_pos.2 (hδ i)).le
    refine exists_of_one_le_sum hcard hδ hβ hZ0 (fun i h ↦ absurd h (hP i).not_gt) ?_
    have hle : ∀ i, (1 + β i) / 3 ≤ lowShare (β i) (δ i * Z) := by
      intro i
      have hx : 1 ≤ δ i * Z := by
        have : 1 / δ i ≤ Z :=
          single_le_sum (f := fun j ↦ 1 / δ j) (fun j _ ↦ (one_div_pos.2 (hδ j)).le) (mem_univ i)
        have := mul_le_mul_of_nonneg_left this (hδ i).le
        rwa [mul_one_div_cancel (hδ i).ne'] at this
      rcases le_or_gt (β i) (-1) with h | h
      · exact le_trans (by linarith) lowShare_nonneg
      refine le_lowShare (by linarith [hP i]) ?_
      have := mul_le_mul_of_nonneg_right
        (show 1 - (1 + β i) / 3 ≤ δ i * Z by linarith)
        (show 0 ≤ (1 + β i) / 3 by linarith)
      linear_combination this
    have := sum_le_sum fun i (_ : i ∈ univ) ↦ hle i
    rw [← sum_div, sum_add_distrib, hβ, sum_const, card_univ, nsmul_eq_mul, mul_one] at this
    have : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hcard
    linarith
  -- the first fold
  set fold : ι → ℝ := fun i ↦ (β i - √(β i ^ 2 - 1)) / 2 with hfold
  obtain ⟨m, hm, hmin⟩ := exists_min_image (univ.filter fun i ↦ 1 < β i)
    (fun i ↦ fold i / δ i) (by simpa [Finset.Nonempty] using hP)
  have hβm : 1 < β m := (mem_filter.1 hm).2
  have hfm : 0 < fold m := by
    have : √(β m ^ 2 - 1) < β m :=
      (Real.sqrt_lt' (by linarith)).2 (by linarith)
    simp only [hfold]
    linarith
  set z₁ := fold m / δ m with hz₁
  have hz₁0 : 0 < z₁ := div_pos hfm (hδ m)
  have hx₁ : δ m * z₁ = fold m := mul_div_cancel₀ _ (hδ m).ne'
  have hF₁ : ∀ i, BelowFold (β i) (δ i * z₁) := by
    intro i hi
    have := (le_div_iff₀ (hδ i)).1 (hmin i (mem_filter.2 ⟨mem_univ i, hi⟩))
    rwa [mul_comm] at this
  rcases le_or_gt 1 (∑ i, lowShare (β i) (δ i * z₁)) with h1 | h1
  · exact exists_of_one_le_sum hcard hδ hβ hz₁0.le hF₁ h1
  -- past the fold, trader `m` moves to the upper root
  set uf := lowShare (β m) (δ m * z₁) with huf
  have huf2 : uf = (1 + 2 * (δ m * z₁)) / 2 := by
    have hr := Real.sq_sqrt (show 0 ≤ β m ^ 2 - 1 by nlinarith)
    have hd : (1 + 2 * (δ m * z₁)) ^ 2 - 4 * (δ m * z₁) * (1 + β m) = 0 := by
      rw [hx₁]
      simp only [hfold]
      linear_combination hr
    rw [huf, lowShare, hd, Real.sqrt_zero, sub_zero, max_eq_right]
    have := mul_pos (hδ m) hz₁0
    linarith
  have huf_half : 1 / 2 < uf := by linarith [mul_pos (hδ m) hz₁0]
  have huf1 : uf < 1 := by linarith [lt_half_of_belowFold hβm (hF₁ m)]
  have hcur_uf : curve (δ m) (β m) uf = z₁ := by
    refine (eq_curve (hδ m) hβm (isShare_lowShare (mul_pos (hδ m) hz₁0).le (hF₁ m) huf1)).symm
  have hcur_le : ∀ u ∈ Set.Ico uf 1, 0 < curve (δ m) (β m) u ∧ curve (δ m) (β m) u ≤ z₁ := by
    intro u hu
    have h0 : 0 < u := by linarith [hu.1]
    have hpos := curve_pos (hδ m) hβm h0 hu.2
    refine ⟨hpos, ?_⟩
    have hsh := isShare_curve (hδ m) hβm h0.le hu.2
    have := (hsh.belowFold_and (mul_pos (hδ m) hpos)).1 hβm
    rw [hz₁, le_div_iff₀ (hδ m), mul_comm]
    exact this
  -- near `u = 1` the total exceeds one
  set D := ∑ j ∈ univ.erase m, δ j * max (1 + β j) 0 with hD
  have hD0 : 0 ≤ D := sum_nonneg fun j _ ↦ mul_nonneg (hδ j).le (le_max_right _ _)
  set M := ∑ j, δ j with hM
  have hM0 : 0 ≤ M := sum_nonneg fun j _ ↦ (hδ j).le
  obtain ⟨u₁, hu₁, hgap⟩ : ∃ u₁ ∈ Set.Ioo uf 1,
      0 < u₁ * D - δ m * (1 + β m - 2 * u₁) * (1 + 2 * M * curve (δ m) (β m) u₁) := by
    have hc : ContinuousAt
        (fun u ↦ u * D - δ m * (1 + β m - 2 * u) * (1 + 2 * M * curve (δ m) (β m) u)) 1 := by
      unfold curve
      have : δ m * (1 + β m - 2 * 1) ≠ 0 := mul_ne_zero (hδ m).ne' (by linarith)
      fun_prop (disch := assumption)
    have h1pos : (0 : ℝ)
        < 1 * D - δ m * (1 + β m - 2 * 1) * (1 + 2 * M * curve (δ m) (β m) 1) := by
      have := hC m hβm
      simp only [curve, sub_self, mul_zero, zero_div, add_zero, mul_one, one_mul]
      linear_combination this
    exact ((eventually_mem_set.2 (Ioo_mem_nhdsLT huf1)).and
      ((hc.eventually_const_lt h1pos).filter_mono nhdsWithin_le_nhds)).exists
  set U : ℝ → ℝ := fun u ↦
    u + ∑ j ∈ univ.erase m, lowShare (β j) (δ j * curve (δ m) (β m) u) with hU
  have hUc : ContinuousOn U (Set.Icc uf u₁) := by
    have hcur : ContinuousOn (curve (δ m) (β m)) (Set.Icc uf u₁) := by
      unfold curve
      refine ContinuousOn.div (by fun_prop) (by fun_prop) fun u hu ↦ ?_
      exact mul_ne_zero (hδ m).ne' (by linarith [hu.2, hu₁.2])
    exact continuousOn_id.add
      ((continuous_sum_lowShare (δ := δ) (β := β) _).comp_continuousOn hcur)
  have hUf : U uf < 1 := by
    simp only [hU, hcur_uf]
    rw [huf, add_sum_erase _ (fun j ↦ lowShare (β j) (δ j * z₁)) (mem_univ m)]
    exact h1
  have hU1 : 1 ≤ U u₁ := by
    obtain ⟨hpos, hle⟩ := hcur_le u₁ ⟨hu₁.1.le, hu₁.2⟩
    set y := curve (δ m) (β m) u₁ with hy
    have hlow : y * D / (1 + 2 * M * y)
        ≤ ∑ j ∈ univ.erase m, lowShare (β j) (δ j * y) := by
      rw [hD, mul_sum, sum_div]
      refine sum_le_sum fun j _ ↦ ?_
      have hx : 0 < δ j * y := mul_pos (hδ j) hpos
      have hF : BelowFold (β j) (δ j * y) := fun h ↦
        (mul_le_mul_of_nonneg_left hle (hδ j).le).trans (hF₁ j h)
      rcases le_or_gt (β j) (-1) with h | h
      · rw [max_eq_right (by linarith), mul_zero, mul_zero, zero_div]
        exact lowShare_nonneg
      rw [max_eq_left (by linarith)]
      have hjM : δ j ≤ M := single_le_sum (fun i _ ↦ (hδ i).le) (mem_univ j)
      have h2x : 0 < 1 + 2 * (δ j * y) := by linarith
      calc y * (δ j * (1 + β j)) / (1 + 2 * M * y)
          ≤ δ j * y * (1 + β j) / (1 + 2 * (δ j * y)) := by
            rw [show y * (δ j * (1 + β j)) = δ j * y * (1 + β j) by ring]
            refine div_le_div_of_nonneg_left (mul_nonneg hx.le (by linarith)) h2x ?_
            have := mul_le_mul_of_nonneg_right hjM hpos.le
            linarith
        _ ≤ lowShare (β j) (δ j * y) := by
            set w := δ j * y * (1 + β j) / (1 + 2 * (δ j * y)) with hw
            have hw' : w * (1 + 2 * (δ j * y)) = δ j * y * (1 + β j) :=
              div_mul_cancel₀ _ h2x.ne'
            refine le_lowShare ?_ ?_
            · rw [hw, div_le_iff₀ h2x]
              nlinarith [disc_nonneg hx.le hF]
            · nlinarith [sq_nonneg w]
    have hbig : 1 - u₁ ≤ y * D / (1 + 2 * M * y) := by
      have h3 : 0 < 1 + β m - 2 * u₁ := by linarith [hu₁.2]
      have h4 : y * (δ m * (1 + β m - 2 * u₁)) = u₁ * (1 - u₁) :=
        div_mul_cancel₀ _ (mul_pos (hδ m) h3).ne'
      rw [le_div_iff₀ (by positivity)]
      have h5 := mul_nonneg (sub_nonneg.2 hu₁.2.le) hgap.le
      have h6 : 0 < δ m * (1 + β m - 2 * u₁) := mul_pos (hδ m) h3
      refine le_of_mul_le_mul_right ?_ h6
      have e : y * D * (δ m * (1 + β m - 2 * u₁)) = u₁ * (1 - u₁) * D := by
        rw [← h4]
        ring
      rw [e]
      linear_combination h5
    simp only [hU, ← hy]
    linarith
  obtain ⟨u, hu, hUu⟩ := intermediate_value_Icc hu₁.1.le hUc
    (show (1 : ℝ) ∈ Set.Icc _ _ from ⟨hUf.le, hU1⟩)
  have hu1 : u < 1 := hu.2.trans_lt hu₁.2
  obtain ⟨hpos, hle⟩ := hcur_le u ⟨hu.1, hu1⟩
  set y := curve (δ m) (β m) u with hy
  set s : ι → ℝ := Function.update (fun j ↦ lowShare (β j) (δ j * y)) m u with hs
  have hsj : ∀ j ≠ m, s j = lowShare (β j) (δ j * y) := fun j hj ↦
    Function.update_of_ne hj _ _
  have hsm : s m = u := Function.update_self ..
  have hrest : ∑ j ∈ univ.erase m, s j = 1 - u := by
    rw [sum_congr rfl fun j hj ↦ hsj j (ne_of_mem_erase hj)]
    simp only [hU, ← hy] at hUu
    linarith
  refine ⟨y, s, hpos, ?_, fun j ↦ ?_⟩
  · rw [← add_sum_erase _ _ (mem_univ m), hsm, hrest]
    ring
  rcases eq_or_ne j m with rfl | hj
  · rw [hsm]
    exact isShare_curve (hδ j) hβm (by linarith [hu.1]) hu1
  have hx : 0 < δ j * y := mul_pos (hδ j) hpos
  rw [hsj j hj]
  refine isShare_lowShare hx.le
    (fun h ↦ (mul_le_mul_of_nonneg_left hle (hδ j).le).trans (hF₁ j h)) ?_
  have h1 : s j ≤ ∑ i ∈ univ.erase m, s i := by
    refine single_le_sum (fun i hi ↦ ?_) (mem_erase.2 ⟨hj, mem_univ j⟩)
    rw [hsj i (ne_of_mem_erase hi)]
    exact lowShare_nonneg
  rw [hsj j hj, hrest] at h1
  linarith [hu.1]

/-! ### From shares to reports -/

private lemma eq_bestResponse_iff_isShare {δ β T s : ℝ} (hδ : 0 < δ) (hT : 0 < T) (hs : 0 ≤ s)
    (hs1 : s < 1) :
    ENNReal.ofReal (s * T) = bestResponse δ β (ENNReal.ofReal (T * (1 - s)))
      ↔ IsShare β (δ / T) s := by
  have hR : 0 < T * (1 - s) := mul_pos hT (sub_pos.2 hs1)
  have hsT : 0 ≤ s * T := mul_nonneg hs hT.le
  rw [bestResponse, ite_eq_right ENNReal.ofReal_ne_top, ite_eq_right (ENNReal.ofReal_pos.2 hR).ne',
    ENNReal.toReal_ofReal hR.le]
  unfold IsShare
  split_ifs with h1 h2
  · rw [ENNReal.ofReal_eq_zero]
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h.2.2.1 h1, zero_mul]⟩
    have h0 : s = 0 := le_antisymm (nonpos_of_mul_nonpos_left h hT) hs
    exact ⟨hs, hs1, fun _ ↦ h0, fun h ↦ absurd h1 h.not_ge⟩
  · have h1' : -1 < β := not_le.1 h1
    have hβ : δ * (β - 1) < T * (1 - s) := by
      have := (lt_div_iff₀ hδ).1 (show β - 1 < T * (1 - s) / δ by linarith)
      linarith
    have hd : 0 < T * (1 - s) + δ * (1 - β) := by linarith
    have hn : 0 ≤ δ * (T * (1 - s)) * (1 + β) :=
      mul_nonneg (mul_nonneg hδ.le hR.le) (by linarith)
    rw [ENNReal.ofReal_eq_ofReal_iff hsT (div_nonneg hn hd.le), eq_div_iff hd.ne']
    have key : s * T * (T * (1 - s) + δ * (1 - β)) - δ * (T * (1 - s)) * (1 + β)
        = T ^ 2 * (s * (1 - s) - δ / T * (1 + β - 2 * s)) := by
      field_simp
      ring
    refine ⟨fun h ↦ ⟨hs, hs1, fun h ↦ absurd h h1'.not_ge, fun _ ↦ ?_⟩, fun h ↦ ?_⟩
    · rw [sub_eq_zero.2 h] at key
      exact sub_eq_zero.1 ((mul_eq_zero.1 key.symm).resolve_left (pow_pos hT 2).ne')
    · rw [sub_eq_zero.2 (h.2.2.2 h1'), mul_zero] at key
      exact sub_eq_zero.1 key
  · refine ⟨fun h ↦ absurd h ENNReal.ofReal_ne_top, fun h ↦ ?_⟩
    have hq := h.2.2.2 (not_le.1 h1)
    have hβ : 1 - s ≤ δ / T * (β - 1) := by
      have := (div_le_iff₀ hδ).1 (show T * (1 - s) / δ ≤ β - 1 by linarith [not_lt.1 h2])
      rw [div_mul_eq_mul_div, le_div_iff₀ hT]
      linarith
    nlinarith [mul_pos (div_pos hδ hT) (sub_pos.2 hs1),
      mul_nonneg (sub_pos.2 hs1).le (sub_pos.2 hs1).le]

private lemma IsShareProfile.isEquilibrium (h : IsShareProfile δ β z s) (hδ : ∀ i, 0 < δ i) :
    IsEquilibrium δ β fun i ↦ ENNReal.ofReal (s i / z) := by
  have hz := h.pos
  have hf : ∀ i, 0 ≤ s i / z := fun i ↦ div_nonneg (h.isShare i).1 hz.le
  refine ⟨?_, fun i ↦ ?_⟩
  · rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hf i, ← sum_div, h.sum_eq]
    exact ENNReal.ofReal_pos.2 (one_div_pos.2 hz)
  have e1 : s i / z = s i * (1 / z) := by ring
  have e2 : ∑ j ∈ univ.erase i, s j / z = 1 / z * (1 - s i) := by
    rw [← sum_div, h.sum_erase]
    ring
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hf j, e1, e2,
    eq_bestResponse_iff_isShare (hδ i) (one_div_pos.2 hz) (h.isShare i).1 (h.isShare i).2.1,
    div_div_eq_mul_div, div_one]
  exact h.isShare i

private lemma IsEquilibrium.exists_isShareProfile {θ : ι → ℝ≥0∞} (h : IsEquilibrium δ β θ)
    (hδ : ∀ i, 0 < δ i) (hfin : ∀ i, θ i ≠ ∞) :
    ∃ z s, IsShareProfile δ β z s ∧ θ = fun i ↦ ENNReal.ofReal (s i / z) := by
  set f : ι → ℝ := fun i ↦ (θ i).toReal with hf
  have hθ : ∀ i, θ i = ENNReal.ofReal (f i) := fun i ↦ (ENNReal.ofReal_toReal (hfin i)).symm
  have hf0 : ∀ i, 0 ≤ f i := fun i ↦ ENNReal.toReal_nonneg
  set T := ∑ i, f i with hT
  have hT0 : 0 < T := by
    have := h.total_pos
    simp_rw [hθ] at this
    rwa [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hf0 i, ENNReal.ofReal_pos] at this
  have hrest : ∀ i, ∑ j ∈ univ.erase i, θ j = ENNReal.ofReal (T - f i) := fun i ↦ by
    simp_rw [hθ]
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hf0 j, sum_erase_eq_sub (mem_univ i)]
  have hlt : ∀ i, f i < T := by
    intro i
    by_contra hc
    have := h.eq_bestResponse i
    rw [hrest, ENNReal.ofReal_of_nonpos (by linarith [not_lt.1 hc]), bestResponse,
      ite_eq_right ENNReal.zero_ne_top, ite_eq_left rfl] at this
    exact hfin i this
  have hfs : ∀ i, f i = f i / T * T := fun i ↦ (div_mul_cancel₀ _ hT0.ne').symm
  refine ⟨1 / T, fun i ↦ f i / T, ⟨one_div_pos.2 hT0, ?_, fun i ↦ ?_⟩, funext fun i ↦ ?_⟩
  · rw [← sum_div, div_self hT0.ne']
  · have h1 : f i / T < 1 := (div_lt_one hT0).2 (hlt i)
    rw [mul_one_div, ← eq_bestResponse_iff_isShare (hδ i) hT0 (div_nonneg (hf0 i) hT0.le) h1,
      ← hfs, show T * (1 - f i / T) = T - f i by field_simp, ← hθ, ← hrest]
    exact h.eq_bestResponse i
  · rw [hθ]
    congr 1
    field_simp

/-! ### Extreme equilibria -/

/-- The profile in which `k` reports `∞` and the others respond to it. -/
private noncomputable def extremeReport (δ β : ι → ℝ) (k : ι) : ι → ℝ≥0∞ :=
  Function.update (fun j ↦ ENNReal.ofReal (δ j * max (1 + β j) 0)) k ∞

private lemma bestResponse_top {δ β : ℝ} (hδ : 0 ≤ δ) :
    bestResponse δ β ∞ = ENNReal.ofReal (δ * max (1 + β) 0) := by
  rw [bestResponse, ite_eq_left rfl, mul_max_of_nonneg _ _ hδ, mul_zero, ENNReal.ofReal_max,
    ENNReal.ofReal_zero, max_eq_left zero_le]

private lemma sum_erase_extremeReport (hδ : ∀ i, 0 < δ i) (k : ι) :
    ∑ j ∈ univ.erase k, extremeReport δ β k j
      = ENNReal.ofReal (∑ j ∈ univ.erase k, δ j * max (1 + β j) 0) := by
  rw [ENNReal.ofReal_sum_of_nonneg fun j _ ↦ mul_nonneg (hδ j).le (le_max_right _ _)]
  exact sum_congr rfl fun j hj ↦ Function.update_of_ne (ne_of_mem_erase hj) _ _

private lemma sum_erase_extremeReport_of_ne {j : ι} (hj : j ≠ k) :
    ∑ i ∈ univ.erase j, extremeReport δ β k i = ∞ :=
  ENNReal.sum_eq_top.2 ⟨k, mem_erase.2 ⟨hj.symm, mem_univ k⟩, Function.update_self ..⟩

/-- A trader reports `∞` in equilibrium only if the others report it and `k` can afford it. -/
private lemma IsEquilibrium.eq_extremeReport {θ : ι → ℝ≥0∞} (h : IsEquilibrium δ β θ)
    (hδ : ∀ i, 0 < δ i) (hcard : 2 ≤ Fintype.card ι) (hβ : ∑ i, β i = 1) (hk : θ k = ∞) :
    θ = extremeReport δ β k ∧ 1 < β k ∧
      ∑ j ∈ univ.erase k, δ j * max (1 + β j) 0 ≤ δ k * (β k - 1) := by
  have hθ : θ = extremeReport δ β k := by
    funext j
    rcases eq_or_ne j k with rfl | hj
    · rw [hk, extremeReport, Function.update_self]
    have htop : ∑ i ∈ univ.erase j, θ i = ∞ :=
      ENNReal.sum_eq_top.2 ⟨k, mem_erase.2 ⟨hj.symm, mem_univ k⟩, hk⟩
    rw [h.eq_bestResponse j, htop, bestResponse_top (hδ j).le, extremeReport,
      Function.update_of_ne hj]
  set D := ∑ j ∈ univ.erase k, δ j * max (1 + β j) 0 with hD
  have hD0 : 0 ≤ D := sum_nonneg fun j _ ↦ mul_nonneg (hδ j).le (le_max_right _ _)
  have he : ∞ = bestResponse (δ k) (β k) (ENNReal.ofReal D) := by
    rw [hD, ← sum_erase_extremeReport hδ, ← hθ, ← h.eq_bestResponse, hk]
  have hC : D ≤ δ k * (β k - 1) ∧ 1 < β k := by
    rcases hD0.eq_or_lt with h0 | h0
    · have h2 : 2 ≤ β k := by
        by_contra hc
        obtain ⟨j, hj, hjβ⟩ := exists_ne_neg_one_lt hcard hβ (not_le.1 hc)
        have : 0 < D := sum_pos' (fun i _ ↦ mul_nonneg (hδ i).le (le_max_right _ _))
          ⟨j, mem_erase.2 ⟨hj, mem_univ j⟩, mul_pos (hδ j) (lt_max_of_lt_left (by linarith))⟩
        exact this.ne h0
      exact ⟨h0 ▸ mul_nonneg (hδ k).le (by linarith), by linarith⟩
    rw [bestResponse, ite_eq_right ENNReal.ofReal_ne_top,
      ite_eq_right (ENNReal.ofReal_pos.2 h0).ne',
      ENNReal.toReal_ofReal h0.le] at he
    split_ifs at he with h1 h2
    · exact absurd he ENNReal.top_ne_zero
    · exact absurd he.symm ENNReal.ofReal_ne_top
    have h3 := (div_le_iff₀ (hδ k)).1 (show D / δ k ≤ β k - 1 by linarith [not_lt.1 h2])
    refine ⟨by linarith, ?_⟩
    linarith [div_pos h0 (hδ k), not_lt.1 h2]
  exact ⟨hθ, hC.2, hC.1⟩

private lemma isEquilibrium_extremeReport (hδ : ∀ i, 0 < δ i) (hk : 1 < β k)
    (hC : ∑ j ∈ univ.erase k, δ j * max (1 + β j) 0 ≤ δ k * (β k - 1)) :
    IsEquilibrium δ β (extremeReport δ β k) := by
  have htop : extremeReport δ β k k = ∞ := Function.update_self ..
  refine ⟨?_, fun i ↦ ?_⟩
  · rw [ENNReal.sum_eq_top.2 ⟨k, mem_univ k, htop⟩]
    exact ENNReal.zero_lt_top
  rcases eq_or_ne i k with rfl | hi
  swap
  · rw [sum_erase_extremeReport_of_ne hi, bestResponse_top (hδ i).le, extremeReport,
      Function.update_of_ne hi]
  rw [htop, sum_erase_extremeReport hδ]
  set D := ∑ j ∈ univ.erase i, δ j * max (1 + β j) 0 with hD
  have hD0 : 0 ≤ D := sum_nonneg fun j _ ↦ mul_nonneg (hδ j).le (le_max_right _ _)
  rcases hD0.eq_or_lt with h0 | h0
  · rw [← h0, ENNReal.ofReal_zero, bestResponse, ite_eq_right ENNReal.zero_ne_top, ite_eq_left rfl]
  have h1 : D / δ i ≤ β i - 1 := (div_le_iff₀ (hδ i)).2 (by linarith)
  rw [bestResponse, ite_eq_right ENNReal.ofReal_ne_top, ite_eq_right (ENNReal.ofReal_pos.2 h0).ne',
    ENNReal.toReal_ofReal hD0, ite_eq_right (by linarith), ite_eq_right (by linarith)]

/-! ### Existence and uniqueness -/

/-- The convention at `θ₋ = 0` is used only for a trader with `β > 1`. -/
theorem IsEquilibrium.one_lt_of_others_eq_zero {θ : ι → ℝ≥0∞} (h : IsEquilibrium δ β θ)
    (hδ : ∀ i, 0 < δ i) (hcard : 2 ≤ Fintype.card ι) (hβ : ∑ i, β i = 1) {i : ι}
    (hi : ∑ j ∈ univ.erase i, θ j = 0) : 1 < β i := by
  have hzero := sum_eq_zero_iff.1 hi
  have hθi : 0 < θ i := by
    have := h.total_pos
    rwa [← add_sum_erase _ _ (mem_univ i), hi, add_zero] at this
  by_contra hc
  obtain ⟨j, hj, hjβ⟩ := exists_ne_neg_one_lt hcard hβ (i := i) (by linarith [not_lt.1 hc])
  have hj0 := hzero j (mem_erase.2 ⟨hj, mem_univ j⟩)
  have hrest : ∑ l ∈ univ.erase j, θ l = θ i := by
    refine sum_eq_single i (fun l hl hli ↦ hzero l (mem_erase.2 ⟨hli, mem_univ l⟩)) fun h ↦ ?_
    exact absurd (mem_erase.2 ⟨hj.symm, mem_univ i⟩) h
  have he := h.eq_bestResponse j
  rw [hj0, hrest, bestResponse] at he
  split_ifs at he with h1 h2 h3 h4
  · exact (ENNReal.ofReal_pos.2 (mul_pos (hδ j) (by linarith))).ne he
  · exact hθi.ne' h2
  · linarith
  · have ht : 0 < (θ i).toReal := ENNReal.toReal_pos hθi.ne' h1
    have hd : 0 < (θ i).toReal + δ j * (1 - β j) := by
      have := (lt_div_iff₀ (hδ j)).1 (show β j - 1 < (θ i).toReal / δ j by linarith)
      linarith
    exact (ENNReal.ofReal_pos.2 (div_pos (mul_pos (mul_pos (hδ j) ht) (by linarith)) hd)).ne he
  · exact ENNReal.zero_ne_top he

/-- **The thin risk-sharing market has exactly one Nash equilibrium**, for all pre-transaction
betas. -/
theorem existsUnique_isEquilibrium (hcard : 2 ≤ Fintype.card ι) (hδ : ∀ i, 0 < δ i)
    (hβ : ∑ i, β i = 1) : ∃! θ : ι → ℝ≥0∞, IsEquilibrium δ β θ := by
  by_cases hE : ∃ k, 1 < β k ∧ ∑ j ∈ univ.erase k, δ j * max (1 + β j) 0 ≤ δ k * (β k - 1)
  · obtain ⟨k, hk, hC⟩ := hE
    refine ⟨_, isEquilibrium_extremeReport hδ hk hC, fun θ h ↦ ?_⟩
    by_cases hfin : ∀ i, θ i ≠ ∞
    · obtain ⟨z, s, hs, -⟩ := h.exists_isShareProfile hδ hfin
      exact (false_of_extreme hδ hs hk hC).elim
    push Not at hfin
    obtain ⟨m, hm⟩ := hfin
    obtain ⟨hθ, hβm, hCm⟩ := h.eq_extremeReport hδ hcard hβ hm
    suffices m = k by rw [hθ, this]
    by_contra hmk
    have h1 := single_le_sum (f := fun j ↦ δ j * max (1 + β j) 0)
      (fun j _ ↦ mul_nonneg (hδ j).le (le_max_right _ _))
      (mem_erase.2 ⟨hmk, mem_univ m⟩ : m ∈ univ.erase k)
    have h2 := single_le_sum (f := fun j ↦ δ j * max (1 + β j) 0)
      (fun j _ ↦ mul_nonneg (hδ j).le (le_max_right _ _))
      (mem_erase.2 ⟨Ne.symm hmk, mem_univ k⟩ : k ∈ univ.erase m)
    rw [max_eq_left (by linarith : 0 ≤ 1 + β m)] at h1
    rw [max_eq_left (by linarith : 0 ≤ 1 + β k)] at h2
    linarith [hδ k, hδ m]
  · push Not at hE
    obtain ⟨z, s, hs⟩ := exists_isShareProfile hcard hδ hβ hE
    refine ⟨_, hs.isEquilibrium hδ, fun θ h ↦ ?_⟩
    have hfin : ∀ i, θ i ≠ ∞ := fun i hi ↦ by
      obtain ⟨-, hk, hC⟩ := h.eq_extremeReport hδ hcard hβ hi
      exact (hE i hk).not_ge hC
    obtain ⟨z', s', hs', hθ⟩ := h.exists_isShareProfile hδ hfin
    obtain ⟨rfl, rfl⟩ := IsShareProfile.unique hδ hβ hs' hs
    exact hθ

end MathFinLib.ThinMarket
