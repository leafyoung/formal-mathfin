/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# What the right to choose the shouting date is worth

The holder of a shout floor may once, at a time of their choosing up to `T`, set the strike of a put
to the current price. A shout at `t` delivers the put struck at `S_t` and paid at `T`. In the
Black–Scholes market with dividend yield `q` and rate `r ≤ q`, should anybody pay for the right to
choose the date?

No. The shout floor is worth the price today of the put struck at today's price
(`americanPrice_eq_price_put`), which is what a holder who must shout at once receives. Waiting
loses value: the rule that shouts at a fixed date `0 < t < T` is worth strictly less
(`value_shout_lt`).

The value of a shout at `t` is `S e^{-qt} P(T - t)`, with `P` the at-the-money put per unit of spot
(`value_shout_at_date`). The reward `S_t P(T - t)` is the market price of the delivered put at each
fixed date; at a date chosen by the holder it is a modelling choice of `shoutFloorExercise`. The
case `r > q` is not treated. The spot `S_t` is `e^{-qt}` times the traded asset, which reinvests its
dividends.

## Main results

* `value_shout_at_date`: the value of the rule that shouts at a fixed date.
* `value_shout_lt`: waiting to a later fixed date loses value.
* `americanPrice_eq_price_put`: the right is worth the put bought today.

## References

* [Dai, Kwok and Wu, *Optimal Shouting Policies of Options with Strike Reset
  Right*][DaiKwokWu2004]

## Tags

shout option, shout floor, strike reset, optimal stopping, at-the-money put, JEL G13, MSC 91G20,
MSC 60G40
-/

@[expose] public section

namespace MathFinLib.Examples.ShoutOrWait

open MeasureTheory ProbabilityTheory
open MathFinLib MathFinLib.Contracts MathFinLib.Contracts.BlackScholes MathFinLib.Market
open scoped NNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ Q : Measure Ω} [IsProbabilityMeasure μ]
  {W : ℝ≥0 → Ω → ℝ} {S m r q σ : ℝ} {t T : ℝ≥0}

/-- **The value of shouting at a fixed date** `t ≤ T` is `S e^{-qt} P(T - t)`. -/
theorem value_shout_at_date (hW : IsMeasurablePathPreBrownian W μ)
    (hQ : (market μ hW.measurable S m r σ).IsPricingMeasure T Q) (ht : t ≤ T) :
    ∫ ω, (market μ hW.measurable S m r σ).exerciseValue (shoutFloorExercise r q σ T) t ω ∂Q
      = S * (Real.exp (-q * t) * shoutFloorAtmPut r q σ (T - t)) := by
  set M := market μ hW.measurable S m r σ with hM
  have h (u : ℝ≥0) (ω : Ω) : M.exerciseValue (shoutFloorExercise r q σ T) u ω
      = Real.exp (-q * u) * shoutFloorAtmPut r q σ (T - u) * M.deflated () u ω := by
    rw [Market.exerciseValue, hM, deflator_market,
      Market.deflated_of_numeraire_exp (isMoneyMarket μ hW.measurable S m r σ)]
    simp only [shoutFloorExercise, Payoff.eval, scenarioAt]
    ring
  -- the mean of the deflated asset is constant, and `S` is its value at the shout made at once
  have hmean (u : ℝ≥0) (hu : u ≤ T) : ∫ ω, M.deflated () u ω ∂Q = ∫ ω, M.deflated () 0 ω ∂Q := by
    have := hQ.isProb
    have e := (hQ.martingale ()).setIntegral_eq (zero_le (a := u)) MeasurableSet.univ
    simp only [setIntegral_univ, min_eq_left hu, min_eq_left (zero_le (a := T))] at e
    exact e.symm
  have h0 : ∫ ω, M.deflated () 0 ω ∂Q = S := by
    have := hQ.isProb
    have e : M.asset () 0 =ᵐ[Q] fun _ ↦ S := ae_eq_of_ae_eq_trim (hm := M.𝓕.le T)
      (hQ.ac.ae_le (ae_eq_trim_of_measurable (M.𝓕.le T)
        ((M.asset_adapted () 0).mono (M.𝓕.mono zero_le)).measurable measurable_const
        (ae_asset_zero_eq hW .rfl)))
    have e' : M.deflated () 0 =ᵐ[Q] fun _ ↦ S := by
      filter_upwards [e] with ω hω
      rw [hM, Market.deflated_of_numeraire_exp (isMoneyMarket μ hW.measurable S m r σ), ← hM, hω]
      simp
    rw [integral_congr_ae e']
    simp
  simp only [h]
  rw [integral_const_mul, hmean t ht, h0, mul_comm]

/-- **Waiting loses value**: for `r ≤ q`, shouting at a fixed date `0 < t < T` is worth strictly
less than the shout floor. -/
theorem value_shout_lt (hW : IsMeasurablePathPreBrownian W μ)
    (hWcont : ∀ ω, Continuous fun t ↦ W t ω) (hS : 0 < S) (hσ : 0 < σ) (hrq : r ≤ q)
    (hQ : (market μ hW.measurable S m r σ).IsPricingMeasure T Q) (ht0 : 0 < t) (htT : t < T) :
    ∫ ω, (market μ hW.measurable S m r σ).exerciseValue (shoutFloorExercise r q σ T) t ω ∂Q
      < (market μ hW.measurable S m r σ).americanPrice Q (shoutFloorExercise r q σ T) T := by
  rw [value_shout_at_date hW hQ htT.le,
    americanPrice_shoutFloorExercise hW hWcont hS.le hσ hrq hQ]
  refine mul_lt_mul_of_pos_left ?_ hS
  have h0 : (0 : ℝ) < t := NNReal.coe_pos.2 ht0
  have h1 : (t : ℝ) < T := NNReal.coe_lt_coe.2 htT
  have hg := shoutFloor_g_strictMonoOn hrq hσ (Set.mem_Ioi.2 (sub_pos.2 h1))
    (Set.mem_Ioi.2 (h0.trans h1)) (sub_lt_self (T : ℝ) h0)
  have e : Real.exp (-q * t) = Real.exp (-(q * T)) * Real.exp (q * (T - t)) := by
    rw [← Real.exp_add]
    ring_nf
  calc _ = Real.exp (-(q * T)) * (Real.exp (q * (T - t)) * shoutFloorAtmPut r q σ (T - t)) := by
        rw [e, mul_assoc]
    _ < Real.exp (-(q * T)) * (Real.exp (q * T) * shoutFloorAtmPut r q σ T) :=
        mul_lt_mul_of_pos_left hg (Real.exp_pos _)
    _ = _ := by rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

/-- **The right to shout adds nothing**: for `r ≤ q`, the shout floor is worth the price today of
the put struck at today's price. -/
theorem americanPrice_eq_price_put (hW : IsMeasurablePathPreBrownian W μ)
    (hWcont : ∀ ω, Continuous fun t ↦ W t ω) (hS : 0 < S) (hσ : 0 < σ) (hrq : r ≤ q)
    (hQ : (market μ hW.measurable S m r σ).IsPricingMeasure T Q) :
    (market μ hW.measurable S m r σ).americanPrice Q (shoutFloorExercise r q σ T) T
      = (market μ hW.measurable S m r σ).price Q (spotStruckPut q 0 T) := by
  set M := market μ hW.measurable S m r σ with hM
  have := hQ.isProb
  have h : ∫ ω, M.deflator 0 ω * M.priceAt Q 0 (spotStruckPut q 0 T) ω ∂Q
      = ∫ ω, M.exerciseValue (shoutFloorExercise r q σ T)
          ((StoppingRule.zero M.𝓕 T).time ω) ω ∂Q := by
    refine integral_congr_ae ?_
    filter_upwards [priceAt_spotStruckPut (q := q) hW hWcont hS hσ zero_le hQ] with ω hω
    rw [hω]
    rfl
  rw [← M.integral_deflator_mul_priceAt Q 0, h,
    integral_exerciseValue_shoutFloor_zero hW hQ]
  exact americanPrice_shoutFloorExercise hW hWcont hS.le hσ hrq hQ

end MathFinLib.Examples.ShoutOrWait
