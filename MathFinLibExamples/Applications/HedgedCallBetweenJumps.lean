/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# A delta-hedged call in the Merton model never loses at a jump and never gains between jumps

A desk buys a call at the Merton price and holds the delta short in the stock, financed at the rate
`r`. The delta removes the diffusion. What is left when the price jumps, and what when it does not?

At a jump of the stock from `S` to `S e^y` the position gains
`V(S e^y) - V(S) - ∂_S V (S e^y - S)`, which is never negative because the price is convex in the
spot. Between jumps its value moves at the rate `∂_t V + ½ σ² S² ∂_SS V + r S ∂_S V - r V`. Merton's
equation says that this rate is minus the jump intensity times the mean gain at a jump, so it is
never positive. What the holder of the hedged call may gain at the jumps is paid for by the drift
between them, and the seller of the call has the opposite position.

**Inputs.** The Merton model with lognormal jumps, constant volatility `σ > 0` and rate `r`, a call
with strike `K > 0` before maturity, and hedging in continuous time at the model's own delta.

**Limits.** The rates are computed from the price function. The gain of the self-financing portfolio
along a path is not built here. The mean gain at a jump is under the pricing law of the jumps.

## Main results

* `hedgedCall_between_jumps`: the gain at every jump is nonnegative, and the drift between jumps is
  minus `Λ` times its mean, hence at most zero.

## References

* [R. C. Merton, *Option pricing when underlying stock returns are discontinuous*][Merton1976]

## Tags

jump diffusion, delta hedging, jump risk, time decay, convexity, worked example, MSC 91G20,
MSC 60J76, JEL G13
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace MathFinLib.Examples.HedgedCallBetweenJumps

variable {S K r σ T k δ t : ℝ} {Λ : ℝ≥0}

/-- Let `V(u, s)` be the Merton call price at time `u < T` and spot `s`, with the derivatives `Vt`,
`VS` and `VSS` at `(t, S)`. The delta-hedged call gains `V(t, S e^y) - V(t, S) - VS (S e^y - S) ≥ 0`
at a jump `y`. Between jumps it drifts at minus `Λ` times the mean of that gain, at most zero. -/
theorem hedgedCall_between_jumps (hS : 0 < S) (hK : 0 < K) (hσ : 0 < σ) (hk : -1 < k)
    (ht : t < T) :
    let V : ℝ → ℝ → ℝ := fun u s ↦ mertonCallPrice s K r σ (T - u) k δ (Λ * (T - u).toNNReal)
    ∃ Vt VS VSS : ℝ, HasDerivAt (fun u ↦ V u S) Vt t ∧ HasDerivAt (V t) VS S ∧
      HasDerivAt (deriv (V t)) VSS S ∧
      (∀ y, 0 ≤ V t (S * Real.exp y) - V t S - VS * (S * Real.exp y - S)) ∧
      Vt + 1 / 2 * σ ^ 2 * S ^ 2 * VSS + r * S * VS - r * V t S
        = -(Λ * ∫ y, (V t (S * Real.exp y) - V t S - VS * (S * Real.exp y - S))
            ∂mertonLogJumpLaw k δ) ∧
      Vt + 1 / 2 * σ ^ 2 * S ^ 2 * VSS + r * S * VS - r * V t S ≤ 0 := by
  intro V
  obtain ⟨hmean, Vt, VS, VSS, hVt, hVS, hVSS, hint, hpide⟩ :=
    mertonCallPrice_satisfies_pide (r := r) (δ := δ) (Λ := Λ) hS hK hσ hk ht
  have hconv : ConvexOn ℝ (Ioi 0) (V t) :=
    (mertonCallPrice_strictConvexOn_spot hK hσ (sub_pos.2 ht) hk).convexOn
  have hgain (y : ℝ) : 0 ≤ V t (S * Real.exp y) - V t S - VS * (S * Real.exp y - S) := by
    linarith [hconv.add_deriv_mul_sub_le hS (mul_pos hS (Real.exp_pos y)) hVS]
  have hexp : Integrable (fun y ↦ Real.exp y - 1) (mertonLogJumpLaw k δ) := by
    simpa [Pi.sub_def, mertonLogJumpLaw] using (integrable_exp_mul_gaussianReal
      (μ := Real.log (1 + k) - δ ^ 2 / 2) (v := (δ ^ 2).toNNReal) 1).sub (integrable_const 1)
  have hsplit : ∫ y, (V t (S * Real.exp y) - V t S - VS * (S * Real.exp y - S))
      ∂mertonLogJumpLaw k δ
      = ∫ y, (V t (S * Real.exp y) - V t S) ∂mertonLogJumpLaw k δ - VS * S * k := by
    have h (y : ℝ) : VS * (S * Real.exp y - S) = VS * S * (Real.exp y - 1) := by ring
    simp only [h]
    rw [integral_sub hint (hexp.const_mul _), integral_const_mul, hmean]
  have hdrift : Vt + 1 / 2 * σ ^ 2 * S ^ 2 * VSS + r * S * VS - r * V t S
      = -(Λ * ∫ y, (V t (S * Real.exp y) - V t S - VS * (S * Real.exp y - S))
          ∂mertonLogJumpLaw k δ) := by
    rw [hsplit]
    linear_combination hpide
  exact ⟨Vt, VS, VSS, hVt, hVS, hVSS, hgain, hdrift,
    hdrift.trans_le (neg_nonpos.2 (mul_nonneg Λ.2 (integral_nonneg hgain)))⟩

end MathFinLib.Examples.HedgedCallBetweenJumps
