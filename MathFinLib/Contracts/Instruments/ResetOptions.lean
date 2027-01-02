/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Contracts.Instruments.FixedIncome

/-!
# Cliquets and resetting coupon strips

Each reset reads an already computed simple period return and clamps it between a local floor
and cap. In an annual cliquet the fixings are at annual period ends; the same contract syntax
also admits other frequencies. There is no compounding of the clamped returns. The cliquet
pays the larger of their sum and a global floor at maturity. A coupon strip pays each clamped
return on its own settlement date, with no floor on the aggregate. Amounts are per unit notional.

## Main definitions

* `ReturnResets`: index and observation date for each reset; the contract takes a finite prefix.
* `ReturnResets.coupon`, `ReturnResets.aggregate`: the locally clamped return and their sum.
* `cliquet`, `cliquetUnfloored`, `resetCouponStrip`: the terminal floored and unfloored
  contracts and the separately settled alternative.

## Main results

* `ReturnResets.eval_coupon_eq_callSpread`: a local clamp is a floor plus a call spread.
* `cliquet_equiv_unfloored_both_put`: the global floor adds a put on the aggregate, not a
  strip of single-period puts.

## References

* [J. Hull, *Options, Futures, and Other Derivatives*][Hull], exotic options.

## Tags

cliquet, reset options, coupon strip, global floor, MSC 91G20, JEL G13
-/

@[expose] public section

open scoped NNReal BigOperators

namespace MathFinLib.Contracts

variable {ι : Type*}

/-- The observation of period `j` is the return itself, not the index level, log return, or
annualized rate: for simple returns it must give `S(fixing j) / S(start j) - 1`. A prefix
of this calendar is selected by the contract's number of periods. -/
structure ReturnResets (ι : Type*) where
  /-- Channel carrying the period's already computed return. -/
  index : ℕ → ι
  /-- Date the return becomes available. -/
  fixing : ℕ → ℝ≥0

/-- Clamp a reset's observed return to `[lo, hi]` when `lo ≤ hi`. -/
def ReturnResets.coupon (p : ReturnResets ι) (lo hi : ℝ) (j : ℕ) : Payoff ι :=
  .min (.max (.obs (p.index j) (p.fixing j)) (.const lo)) (.const hi)

@[simp] theorem ReturnResets.eval_coupon (p : ReturnResets ι) (lo hi : ℝ) (j : ℕ)
    (s : Scenario ι) : (p.coupon lo hi j).eval s = min (max (s (p.index j) (p.fixing j)) lo) hi :=
  rfl

/-- Each clamped coupon is between its contractual local floor and cap. -/
theorem ReturnResets.coupon_bounds (p : ReturnResets ι) {lo hi : ℝ} (h : lo ≤ hi) (j : ℕ)
    (s : Scenario ι) : lo ≤ (p.coupon lo hi j).eval s ∧ (p.coupon lo hi j).eval s ≤ hi := by
  rw [p.eval_coupon]
  exact ⟨le_min (le_max_right _ _) h, min_le_right _ _⟩

/-- The local coupon is cash at the local floor plus a long low-strike call and a short
high-strike call on this period's observed return, all settled at the same date. -/
theorem ReturnResets.eval_coupon_eq_callSpread (p : ReturnResets ι) {lo hi : ℝ} (h : lo ≤ hi)
    (j : ℕ) (s : Scenario ι) : (p.coupon lo hi j).eval s = lo +
      ((Payoff.obs (p.index j) (p.fixing j)).call lo).eval s -
      ((Payoff.obs (p.index j) (p.fixing j)).call hi).eval s := by
  let x := s (p.index j) (p.fixing j)
  change min (max x lo) hi = lo + max (x - lo) 0 - max (x - hi) 0
  rcases le_total x lo with h₁ | h₁
  · rw [max_eq_right h₁, min_eq_left h, max_eq_right (sub_nonpos.mpr h₁),
      max_eq_right (sub_nonpos.mpr (h₁.trans h)), add_zero, sub_zero]
  rcases le_total x hi with h₂ | h₂
  · rw [max_eq_left h₁, min_eq_left h₂, max_eq_left (sub_nonneg.mpr h₁),
      max_eq_right (sub_nonpos.mpr h₂)]
    ring
  · rw [max_eq_left h₁, min_eq_right h₂, max_eq_left (sub_nonneg.mpr h₁),
      max_eq_left (sub_nonneg.mpr h₂)]
    ring

/-- The arithmetic sum of the first `n` clamped coupons, encoded as a single payoff. -/
def ReturnResets.aggregate (p : ReturnResets ι) (lo hi : ℝ) : ℕ → Payoff ι
  | 0 => .const 0
  | n + 1 => .add (p.aggregate lo hi n) (p.coupon lo hi n)

theorem ReturnResets.eval_aggregate (p : ReturnResets ι) (lo hi : ℝ) (n : ℕ) (s : Scenario ι) :
    (p.aggregate lo hi n).eval s = ∑ j ∈ Finset.range n, (p.coupon lo hi j).eval s := by
  induction n with
  | zero => simp [ReturnResets.aggregate, Payoff.eval]
  | succ n ih => rw [ReturnResets.aggregate, Payoff.eval, ih, Finset.sum_range_succ]

/-- Aggregate coupon bounds do not depend on the joint law or raw return magnitudes. -/
theorem ReturnResets.aggregate_bounds (p : ReturnResets ι) {lo hi : ℝ} (h : lo ≤ hi) (n : ℕ)
    (s : Scenario ι) : (n : ℝ) * lo ≤ (p.aggregate lo hi n).eval s ∧
      (p.aggregate lo hi n).eval s ≤ (n : ℝ) * hi := by
  rw [p.eval_aggregate]
  constructor
  · calc
      _ = ∑ _j ∈ Finset.range n, lo := by simp [nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun j _ ↦ (p.coupon_bounds h j s).1
  · calc
      _ ≤ ∑ _j ∈ Finset.range n, hi := Finset.sum_le_sum fun j _ ↦ (p.coupon_bounds h j s).2
      _ = _ := by simp [nsmul_eq_mul]

theorem ReturnResets.obsList_coupon (p : ReturnResets ι) (lo hi : ℝ) (j : ℕ) :
    (p.coupon lo hi j).obsList = [(p.index j, p.fixing j)] := rfl

theorem ReturnResets.obsList_aggregate (p : ReturnResets ι) (lo hi : ℝ) (n : ℕ) :
    (p.aggregate lo hi n).obsList = (List.range n).map fun j ↦ (p.index j, p.fixing j) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [ReturnResets.aggregate, Payoff.obsList, ih, p.obsList_coupon, List.range_succ,
      List.map_append, List.map_cons, List.map_nil]

/-- Pay the total of the locally clamped returns at `T`, with no floor on the total. -/
def cliquetUnfloored (p : ReturnResets ι) (lo hi : ℝ) (n : ℕ) (T : ℝ≥0) : Contract ι :=
  .pay T (p.aggregate lo hi n)

/-- Pay the total of the locally clamped returns at `T`, subject to the global floor `floor`.
The observations must all occur no later than `T` for the payment to be known at settlement. -/
def cliquet (p : ReturnResets ι) (lo hi floor : ℝ) (n : ℕ) (T : ℝ≥0) : Contract ι :=
  .pay T (.max (.const floor) (p.aggregate lo hi n))

/-- Settle each locally clamped return at its own payment date rather than at maturity.
For a cashflow known at settlement, schedule each payment at or after its observation. -/
noncomputable def resetCouponStrip (p : ReturnResets ι) (payment : ℕ → ℝ≥0)
    (lo hi : ℝ) (n : ℕ) : Contract ι :=
  payFlows payment (p.coupon lo hi) n

/-- The global floor is a put on the *sum* of clamped returns, settled together with it. -/
theorem cliquet_equiv_unfloored_both_put (p : ReturnResets ι) (lo hi floor : ℝ) (n : ℕ)
    (T : ℝ≥0) : cliquet p lo hi floor n T ≈ (cliquetUnfloored p lo hi n T).both
      (.pay T ((p.aggregate lo hi n).put floor)) := by
  intro D s
  simp only [cliquet, cliquetUnfloored, Contract.pathPV_both, Contract.pathPV_pay, ← mul_add]
  congr 1
  let x := (p.aggregate lo hi n).eval s
  change max floor x = x + max (floor - x) 0
  rcases le_total x floor with h | h
  · rw [max_eq_left h, max_eq_left (sub_nonneg.mpr h)]
    ring
  · rw [max_eq_right h, max_eq_right (sub_nonpos.mpr h), add_zero]

/-- With all the coupons paid at maturity, the strip becomes the unfloored terminal contract. -/
theorem cliquetUnfloored_equiv_strip (p : ReturnResets ι) (lo hi : ℝ) (n : ℕ) (T : ℝ≥0) :
    cliquetUnfloored p lo hi n T ≈ resetCouponStrip p (fun _ ↦ T) lo hi n := by
  intro D s
  simp only [cliquetUnfloored, resetCouponStrip, Contract.pathPV_pay, pathPV_payFlows,
    p.eval_aggregate, Finset.mul_sum]

end MathFinLib.Contracts
