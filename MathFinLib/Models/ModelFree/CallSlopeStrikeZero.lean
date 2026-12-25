/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Init
public import MathFinLib.Probability.Laws.CallTransform
public import MathFinLib.Models.ModelFree.CallSpreadDigital
public import MathFinLib.Models.ModelFree.MarketCallPrice
public import MathFinLib.Models.ModelFree.StrikeStripTail

/-!
# The slope of the call price at strike zero

The right slope of the call transform of a law at strike zero is minus the mass the law holds off
the atom: for an integrable law supported on the nonnegative reals, the right derivative of
`callTransform ρ` at `0` is `−(1 − ρ {0})`, the negative of the probability that the price is
positive (`hasDerivWithinAt_callTransform_zero`). Where `hasDerivAt_integral_call`
(`Models/ModelFree/CallSpreadDigital.lean`) gives the two-sided strike derivative off the atoms,
at an atom the left and right slopes differ by the atom's mass, and the right slope stays the
digital at the strike: the bull-call spread out of strike zero, which pays `min(x/h, 1)` above
zero and nothing below it, tends to the digital `1_{0 < x}`. The proof reads
`tendsto_call_spread` at the variable `id`, whose law is the law itself, and turns the mass off
the atom into `1 − ρ {0}` from the support hypothesis.

With a mean-one law the limit reads on the put–call parity companion `k ↦ C k + k − 1` of
`IsNormalizedCallPrice.putRatio_tendsto`: the ratio `(C k + k − 1)/k` tends to the mass the law
holds at strike zero (`callTransform_putCompanion_mass`), proving the reading of that theorem's
limit at a law that `Models/ModelFree/StrikeStripTail.lean` had left unproved.

## Main results

* `hasDerivWithinAt_callTransform_zero`: the right derivative of the call transform at strike
  zero is `−(1 − ρ {0})`.
* `callTransform_putCompanion_mass`: for an integrable, almost surely nonnegative law of mean
  one, `(callTransform ρ k + k − 1)/k → ρ {0}` as `k → 0⁺`.

## References

* [Breeden and Litzenberger, *Prices of state-contingent claims implicit in option
  prices*][BreedenLitzenberger1978]
* [R. White, *Equity Variance Swap with Dividends*][White2012EquityVarianceSwaps], §1,
  eqs. (15)–(17)

## Tags

call price in strike, strike derivative, atom, digital option, small-strike limit,
MSC 60E05, MSC 91G20
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory Filter Set Topology

/-- **The right slope of the call transform at strike zero is minus the mass off the atom.** For
an integrable law `ρ` supported on the nonnegative reals, the call transform `callTransform ρ`
has right derivative `−(1 − ρ {0})` at strike zero: the negative of the probability that the
price is positive. The bull-call spread out of strike zero tends to the digital `1_{0 < x}`
(`tendsto_call_spread` at the variable `id`), and the mass off the atom is `1 − ρ {0}` because
the law holds nothing below zero (`h0`). -/
theorem hasDerivWithinAt_callTransform_zero {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hρ : Integrable id ρ) (h0 : ∀ᵐ x ∂ρ, 0 ≤ x) :
    HasDerivWithinAt (callTransform ρ) (-(1 - ρ.real {0})) (Set.Ioi 0) 0 := by
  have hIio : ρ (Set.Iio 0) = 0 := by
    have h : ρ {x : ℝ | ¬ 0 ≤ x} = 0 :=
      (ae_iff (p := fun x : ℝ => 0 ≤ x)).2 h0
    have heq : {x : ℝ | ¬ 0 ≤ x} = Set.Iio 0 := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_Iio, not_le]
    rwa [heq] at h
  have hkeyIoi : ρ.real (Set.Ioi 0) = 1 - ρ.real {0} := by
    have hzero : ρ (Set.Iic 0) = ρ {0} := by
      have heq : (Set.Iic (0 : ℝ)) = {0} ∪ Set.Iio 0 := by
        ext x
        simp only [Set.mem_Iic, Set.mem_union, Set.mem_singleton_iff, Set.mem_Iio]
        constructor
        · intro hx
          rcases lt_or_eq_of_le hx with h | h
          · exact Or.inr h
          · exact Or.inl h
        · rintro (h | h)
          · exact h.le
          · exact le_of_lt h
      rw [heq, measure_union (Set.disjoint_singleton_left.2 (by simp)) (by simp), hIio, add_zero]
    have hcompl : ρ.real ((Set.Ioi (0 : ℝ))ᶜ) = 1 - ρ.real (Set.Ioi 0) :=
      probReal_compl_eq_one_sub (μ := ρ) measurableSet_Ioi
    have hc : ρ.real ((Set.Ioi (0 : ℝ))ᶜ) = ρ.real {0} := by
      rw [Set.compl_Ioi]
      simp only [measureReal_def]
      rw [hzero]
    rw [hc] at hcompl
    linarith
  have hkey : ρ.real {x : ℝ | 0 < x} = 1 - ρ.real {0} := hkeyIoi
  have ht := tendsto_call_spread (μ := ρ) (X := id) measurable_id hρ 0
  rw [Measure.map_id] at ht
  simp only [id_eq] at ht
  rw [hkey] at ht
  have hslope : Tendsto (slope (callTransform ρ) 0) (𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ))
      (𝓝 (-(1 - ρ.real {0}))) := by
    refine ht.neg.congr' (Eventually.of_forall fun h ↦ ?_)
    rw [slope_def_field, sub_zero]
    simp only [neg_div', neg_sub, zero_add]
  exact (hasDerivWithinAt_iff_tendsto_slope' (s := Set.Ioi (0 : ℝ)) (x := (0 : ℝ))
    (by simp)).mpr hslope

/-- **The put companion's small-strike limit is the atom mass.** For an integrable law `ρ` of
mean one, supported on the nonnegative reals, the put–call parity companion ratio
`(callTransform ρ k + k − 1)/k` tends to `ρ.real {0}` as `k → 0⁺`: the ratio's limit is the mass
the law holds at strike zero. This is `IsNormalizedCallPrice.putRatio_tendsto` at the call
transform of such a law: the right derivative at zero is `−(1 − ρ {0})`
(`hasDerivWithinAt_callTransform_zero`), so `1 + d₀` is `ρ {0}`. -/
theorem callTransform_putCompanion_mass {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hρ : Integrable id ρ) (hmean : ∫ x, x ∂ρ = 1) (h0 : ∀ᵐ x ∂ρ, 0 ≤ x) :
    Tendsto (fun k ↦ (callTransform ρ k + k - 1) / k) (𝓝[>] 0) (𝓝 (ρ.real {0})) := by
  have hnorm : IsNormalizedCallPrice (callTransform ρ) :=
    isNormalizedCallPrice_integral_call (μ := ρ) (X := id) hρ h0 hmean
  have h := IsNormalizedCallPrice.putRatio_tendsto hnorm
    (hasDerivWithinAt_callTransform_zero hρ h0)
  rwa [show (1 : ℝ) + -(1 - ρ.real {0}) = ρ.real {0} from by ring] at h

end MathFinLib
