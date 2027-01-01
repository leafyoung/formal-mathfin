/-
Copyright (c) 2026 Andreas Löffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andreas Löffler
-/
module

public import MathFinLib.Pricing.ContinuousMarket
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Continuous DCF from discounted gains

## Main definitions

No new definitions; uses the existing discounted gains process.

## Main results

* The conditional value of future discounted payments plus the discounted
  ex-payment value at a cutoff equals the current discounted ex-payment value.
* At the end of life only the payment increment remains.
* The same discounted gains admit no arbitrage among simple strategies.

The equivalent martingale measure for gains is an input. In particular we
do not assume that the discounted ex-payment price itself is a martingale.

## References

* [L. Kruschwitz and A. Löffler, *Stochastic Discounted Cash Flow*][KruschwitzLoeffler2027],
  Chapter 1 (discrete-time motivation).

## Tags

continuous time, discounted cash flow, JEL G32
-/

@[expose] public section


open MeasureTheory
open scoped NNReal
noncomputable section

namespace MathFinLib.DCF.Continuous

section Cutoff

variable {Ω : Type*} {m : MeasurableSpace Ω} {ι : Type*} [LinearOrder ι]
  {F : Filtration ι m} {P Q : Measure Ω}
  {v A : ι → Ω → ℝ} {t u T : ι}

/-- Add the ex-payment value and cumulative payments, both already discounted to date zero.
Cumulative payments can have atoms. The time index is that of the underlying market. -/
def gains (v A : ι → Ω → ℝ) (s : ι) : Ω → ℝ := v s + A s

/-- Subtract only payments already received at the valuation date.
The assertion is for each fixed pair of dates, Q-almost surely. -/
theorem value_at_cutoff (htu : t ≤ u) (hu : u ≤ T)
    (hQ : IsEMM F P (gains v A) T Q)
    (ha : StronglyMeasurable[F t] (A t)) (hi : Integrable (A t) Q) :
    Q[v u + (A u - A t) | F t] =ᵐ[Q] v t := by
  have := hQ.isProb
  have h : Q[gains v A u - A t | F t] =ᵐ[Q] gains v A t - A t := by
    refine (condExp_sub (hQ.integrable hu) hi _).trans ?_
    rw [condExp_of_stronglyMeasurable (F.le t) ha hi]
    exact (hQ.condExp_eq htu hu).sub .rfl
  have he : v u + (A u - A t) = gains v A u - A t := by
    simp only [gains, sub_eq_add_neg, add_assoc]
  rw [he]
  simpa only [gains, add_sub_cancel_right] using h

/-- Zero ex-payment price at the end of life. -/
theorem value_at_end_of_life (ht : t ≤ T) (hQ : IsEMM F P (gains v A) T Q)
    (ha : StronglyMeasurable[F t] (A t)) (hi : Integrable (A t) Q)
    (hend : v T = 0) :
    Q[A T - A t | F t] =ᵐ[Q] v t := by
  simpa only [hend, zero_add] using value_at_cutoff ht le_rfl hQ ha hi

end Cutoff

variable {Ω : Type*} {m : MeasurableSpace Ω} {F : Filtration ℝ≥0 m} {P Q : Measure Ω}
  {v A : ℝ≥0 → Ω → ℝ} {t u T : ℝ≥0}

/-- For pathwise integrable discounted payment rates, the increment is
the time integral over the remaining interval. No conditional Fubini here. -/
theorem value_of_flow (c : ℝ → Ω → ℝ) (htu : t ≤ u) (hu : u ≤ T)
    (hQ : IsEMM F P (gains v A) T Q)
    (ha : StronglyMeasurable[F t] (A t)) (hi : Integrable (A t) Q)
    (hc : ∀ s : ℝ≥0, ∀ ω, A s ω = ∫ z in (0 : ℝ)..(s : ℝ), c z ω)
    (h0 : ∀ ω, IntervalIntegrable (fun z => c z ω) volume 0 (t : ℝ))
    (h1 : ∀ ω, IntervalIntegrable (fun z => c z ω) volume (t : ℝ) (u : ℝ)) :
    Q[v u + (fun ω => ∫ z in (t : ℝ)..(u : ℝ), c z ω) | F t] =ᵐ[Q] v t := by
  have he : A u - A t = (fun ω => ∫ z in (t : ℝ)..(u : ℝ), c z ω) := by
    funext ω
    rw [Pi.sub_apply, hc, hc, ← intervalIntegral.integral_add_adjacent_intervals
      (h0 ω) (h1 ω), add_sub_cancel_left]
  rw [← he]
  exact value_at_cutoff htu hu hQ ha hi

/-- Forward implication for trading the discounted gains process. -/
theorem gains_no_arbitrage (hQ : IsEMM F P (gains v A) T Q) :
    ContinuousMarket.NoArbitrageSimple F P (gains v A) T :=
  ContinuousMarket.isEMM_noArbitrageSimple hQ

end MathFinLib.DCF.Continuous

#print axioms MathFinLib.DCF.Continuous.value_at_cutoff
#print axioms MathFinLib.DCF.Continuous.value_at_end_of_life
#print axioms MathFinLib.DCF.Continuous.value_of_flow
#print axioms MathFinLib.DCF.Continuous.gains_no_arbitrage
