/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# Which power laws can describe permanent price impact

Measured impact is concave: a trade twice as fast moves the price by less than twice as much, and
the exponent is often near `1/2`. An analyst fits `f(v) = sgn(v) |v|^p` and wants to use it as the
permanent part of the impact in an execution model. For which exponents does the model leave no free
lunch in the impact itself?

Only for `p = 1`. For every other exponent some round trip of piecewise constant trading has a
negative cost: the trader ends with no shares and a gain that comes from the impact alone. So a
concave fit must be read as impact that decays, or as a cost of the single trade, and not as a
permanent move of the price.

**Inputs.** Impact that adds up and never decays, a trading rate that is constant on finitely many
blocks, a horizon `T > 0`, and no other cost.

**Limits.** The gain is before the spread and temporary impact, which may exceed it. The result
does not say which round trip gains.

## Main results

* `noManipulation_power_iff`: the power law admits no price manipulation exactly for `p = 1`.

## References

* [G. Huberman and W. Stanzl, *Price manipulation and quasi-arbitrage*][HubermanStanzl2004]
* [O. Guéant, *Permanent market impact can be nonlinear*][Gueant2014]

## Tags

permanent impact, square-root law, price manipulation, round trip, worked example, MSC 91G80,
JEL G14
-/

@[expose] public section

namespace MathFinLib.Examples.PowerLawPermanentImpact

/-- On a horizon `T > 0`, the permanent impact `sgn(v) |v|^p` admits no price manipulation if and
only if `p = 1`. -/
theorem noManipulation_power_iff {p T : ℝ} (hT : 0 < T) :
    NoPermanentImpactManipulation (fun v ↦ SignType.sign v * |v| ^ p) T ↔ p = 1 := by
  rw [noPermanentImpactManipulation_iff hT]
  refine ⟨fun ⟨κ, h⟩ ↦ ?_, fun h ↦ ⟨1, fun u ↦ by simp [h]⟩⟩
  have h1 : 1 = κ := by simpa using h 1
  have h2 : (2 : ℝ) ^ p = 2 ^ (1 : ℝ) := by simpa [← h1] using h 2
  exact (Real.rpow_right_inj two_pos (by norm_num)).1 h2

end MathFinLib.Examples.PowerLawPermanentImpact
