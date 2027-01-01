/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Contracts.Instruments.StructuredNotes

/-!
# Down barriers and fixed-strike lookbacks on finite grids

## Main definitions

* `downAndIn`, `downAndOut`: complementary gates on a nonempty monitoring grid `t :: ts`.
* `barrierReverseConvertible`: face and coupon less a written down-and-in put.
* `discreteLookbackCall`: a call on the maximum, always including maturity.

## Main results

* `eval_downAndInPayoff`: a touch at or below the barrier activates the payoff.
* `downAndIn_add_downAndOut_equiv`: the two gates partition the unconditioned leg.
* `pathPV_barrierReverseConvertible`: the terminal spot determines the loss after activation.

## References

* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], exotic options.
* [P. Bilokon, *The Contract Is Not the Model*][Bilokon2026], contract/model separation.

## Tags

discrete barrier, reverse convertible, fixed-strike lookback, MSC 91G20, JEL G13
-/

@[expose] public section

open scoped NNReal

namespace MathFinLib.Contracts

variable {ι : Type*}

/-- The minimum over the nonempty observation grid `t :: ts`. -/
def Payoff.obsMin (i : ι) (t : ℝ≥0) : List ℝ≥0 → Payoff ι
  | [] => .obs i t
  | u :: us => .min (.obs i u) (obsMin i t us)

/-- A down touch is the up touch on sign-reversed observations. -/
theorem Payoff.eval_obsMin_le_iff (s : Scenario ι) (i : ι) (t : ℝ≥0) (ts : List ℝ≥0) (B : ℝ) :
    (Payoff.obsMin i t ts).eval s ≤ B ↔ ∃ u ∈ t :: ts, s i u ≤ B := by
  have h : (Payoff.obsMax i t ts).eval (fun j u ↦ -s j u) = -(Payoff.obsMin i t ts).eval s := by
    induction ts with
    | nil => rfl
    | cons u us ih => simp only [Payoff.obsMin, Payoff.obsMax, Payoff.eval, ih, max_neg_neg]
  simpa only [h, neg_le_neg_iff] using Payoff.le_eval_obsMax_iff (fun j u ↦ -s j u) i t ts (-B)

/-- Activate `f` if any monitored observation is at or below `B`. -/
noncomputable def downAndInPayoff (B : ℝ) (f : Payoff ι) (i : ι) (t : ℝ≥0)
    (ts : List ℝ≥0) : Payoff ι :=
  .mul (.sub (.const 1) (.indicatorLt (.const B) (.obsMin i t ts))) f

/-- Settle the down-and-in leg at `T`, which need not be on the monitoring grid. -/
noncomputable def downAndIn (B : ℝ) (f : Payoff ι) (i : ι) (t T : ℝ≥0)
    (ts : List ℝ≥0) : Contract ι :=
  .pay T (downAndInPayoff B f i t ts)

/-- Settle `f` at `T` only if all monitored observations were strictly above `B`. -/
noncomputable def downAndOut (B : ℝ) (f : Payoff ι) (i : ι) (t T : ℝ≥0)
    (ts : List ℝ≥0) : Contract ι :=
  .pay T (.mul (.indicatorLt (.const B) (.obsMin i t ts)) f)

/-- Equality with the barrier counts as a touch. -/
theorem eval_downAndInPayoff (s : Scenario ι) (B : ℝ) (f : Payoff ι) (i : ι) (t : ℝ≥0)
    (ts : List ℝ≥0) :
    (downAndInPayoff B f i t ts).eval s = if ∃ u ∈ t :: ts, s i u ≤ B then f.eval s else 0 := by
  simp only [downAndInPayoff, Payoff.eval, ← Payoff.eval_obsMin_le_iff s i t ts B]
  by_cases h : B < (Payoff.obsMin i t ts).eval s
  · simp [h, not_le_of_gt h]
  · simp [h, le_of_not_gt h]

/-- The complementary legs reassemble the ungated claim in every scenario. -/
theorem downAndIn_add_downAndOut_equiv (B : ℝ) (f : Payoff ι) (i : ι) (t T : ℝ≥0) (ts : List ℝ≥0) :
    (downAndIn B f i t T ts).both (downAndOut B f i t T ts) ≈ .pay T f := by
  intro D s
  simp only [downAndIn, downAndInPayoff, downAndOut, Contract.pathPV_both, Contract.pathPV_pay,
    Payoff.eval]
  ring

/-- Face and coupon at maturity, less `q` times the activated terminal put. -/
noncomputable def barrierReverseConvertible (face coupon q K B : ℝ) (t T : ℝ≥0)
    (ts : List ℝ≥0) : Contract Unit :=
  (.pay T (.const (face + coupon)) : Contract Unit).both
    ((downAndIn B (europeanPutPayoff K T) () t T ts).scale (-q))

/-- The loss uses the terminal spot, not the spot at the first touch. -/
theorem pathPV_barrierReverseConvertible (s : Scenario Unit) (D : ℝ≥0 → ℝ)
    (face coupon q K B : ℝ) (t T : ℝ≥0) (ts : List ℝ≥0) :
    (barrierReverseConvertible face coupon q K B t T ts).pathPV D s = D T *
      (face + coupon - q * (if ∃ u ∈ t :: ts, s () u ≤ B then max (K - s () T) 0 else 0)) := by
  simp only [barrierReverseConvertible, downAndIn, Contract.pathPV_both, Contract.pathPV_scale,
    Contract.pathPV_pay, eval_downAndInPayoff, europeanPutPayoff, Payoff.eval]
  ring

/-- At maturity, pay the positive excess over `K` of the highest quote on `T :: ts`. -/
noncomputable def discreteLookbackCall (K : ℝ) (T : ℝ≥0) (ts : List ℝ≥0) : Contract Unit :=
  .pay T ((Payoff.obsMax () T ts).call K)

/-- Every observed quote on the smaller grid is available on the larger one. -/
theorem Payoff.eval_obsMax_mono (s : Scenario ι) (i : ι) (T : ℝ≥0) {ts us : List ℝ≥0}
    (h : T :: ts ⊆ T :: us) : (Payoff.obsMax i T ts).eval s ≤ (Payoff.obsMax i T us).eval s := by
  obtain ⟨u, hu, hb⟩ := (Payoff.le_eval_obsMax_iff s i T ts _).mp le_rfl
  exact (Payoff.le_eval_obsMax_iff s i T us _).mpr ⟨u, h hu, hb⟩

end MathFinLib.Contracts
