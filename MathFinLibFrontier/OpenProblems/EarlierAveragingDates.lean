/-
Copyright (c) 2027 Hamada Samalous. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hamada Samalous
-/
module

public import MathFinLib

/-!
# Open problem MF-OP-055: the two-date Asian optimiser and earlier averaging dates

Catalogue record `MF-OP-055` (`docs/research-problems/README.md`); frontier node
`thm:asian-two-date-optimiser-dominates`.

Let `0 < t₁ < T` and let `X` be a martingale on `[0, T]`. A seller of an Asian option who knows the
laws of `X_{t₁}` and `X_T` takes the martingale coupling `π` of these two laws that maximises the
expectation of `φ (t₁ x + (T - t₁) y)`, for a convex `φ`. Stebegg conjectured that the price under
`π` also covers the payoff whose first price is read at an earlier date `t ≤ t₁`. The statement
asserts the positive answer. A counterexample settles the problem by proving the negation.

The law of a one-step martingale with the two given laws is an `IsMartingaleCoupling`. The laws have
first moments here, because `X` is a martingale, and then the definition says that the second price
has the first one as its conditional expectation (`isMartingaleCoupling_iff_condExp`). The question
allows expectations equal to `+∞`, so they are taken with `erealIntegral`, in `EReal`. They are
never `-∞`, since a convex function lies above an affine one.

## References

* F. Stebegg, *Model-independent pricing of Asian options via optimal martingale transport*,
  arXiv:1412.1429 (2014), Conjecture 5.4.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set MathFinLib

/-- **MF-OP-055: the two-date Asian optimiser dominates earlier averaging dates** (Stebegg 2014,
Conjecture 5.4). Let `X` be a martingale on `[0, T]` and `0 < t₁ < T`, let `φ` be convex, and let
`π` maximise the expectation of `φ (t₁ x + (T - t₁) y)` over the martingale couplings of the laws of
`X t₁` and `X T`. Then the expectation of `φ (t₁ X_t + (T - t₁) X_T)` is at most the one under `π`,
for every `t ∈ [0, t₁]`. -/
theorem MathFinLibFrontier.asian_twoDate_optimiser_dominates {Ω : Type*} {m0 : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {t₁ T : ℝ} (h0 : 0 < t₁) (h1 : t₁ < T)
    {ℱ : Filtration (Icc (0 : ℝ) T) m0} {X : Icc (0 : ℝ) T → Ω → ℝ} (hX : Martingale X ℱ P)
    {φ : ℝ → ℝ} (hφ : ConvexOn ℝ univ φ) {π : Measure (ℝ × ℝ)}
    (hπ : IsMartingaleCoupling (P.map (X ⟨t₁, h0.le, h1.le⟩))
        (P.map (X ⟨T, (h0.trans h1).le, le_rfl⟩)) π ∧
      ∀ π', IsMartingaleCoupling (P.map (X ⟨t₁, h0.le, h1.le⟩))
          (P.map (X ⟨T, (h0.trans h1).le, le_rfl⟩)) π' →
        erealIntegral π' (fun p ↦ ((φ (t₁ * p.1 + (T - t₁) * p.2) : ℝ) : EReal)) ≤
          erealIntegral π (fun p ↦ ((φ (t₁ * p.1 + (T - t₁) * p.2) : ℝ) : EReal)))
    {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ t₁) :
    erealIntegral P (fun ω ↦ ((φ (t₁ * X ⟨t, ht0, ht.trans h1.le⟩ ω +
        (T - t₁) * X ⟨T, (h0.trans h1).le, le_rfl⟩ ω) : ℝ) : EReal)) ≤
      erealIntegral π (fun p ↦ ((φ (t₁ * p.1 + (T - t₁) * p.2) : ℝ) : EReal)) := by
  sorry
