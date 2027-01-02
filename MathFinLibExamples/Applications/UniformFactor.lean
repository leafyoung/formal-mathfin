/-
Copyright (c) 2026 Graham Bertele, Aditya Viswanathan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Graham Bertele, Aditya Viswanathan
-/
module

public import MathFinLib

/-!
# No finite market completes a uniform factor

A risk factor is uniform on `[0, 1]` under the reference law, as in a one-factor credit model
whose factor is quoted in percentiles. By the horizon `T` the trader can tell, for every `n`,
whether the factor lies in `[0, 1 / (n + 1)]`; this holds in particular when the factor itself
is observed at `T`. Any finite number `d` of discounted assets trade at the dates `0, …, T`,
with arbitrary adapted prices.

**The answer** (`uniformFactor_arbitrage_or_incomplete`): such a market either admits an
arbitrage or leaves some claim unreplicable. Uniqueness of the pricing law on the terminal
information would leave that information with at most `(d + 1) ^ T` atoms of
positive probability, so no terminal event of positive probability could be less likely than
the least likely atom (`exists_pos_forall_le_measure_of_existsUnique_isEMM`). The events
`[0, 1 / (n + 1)]` have positive probabilities tending to zero. The second fundamental theorem
turns the failure of uniqueness into the dichotomy.

The support bound for observable laws gives the same conclusion when the factor itself is
observed. The argument here needs less: only that the events `[0, 1 / (n + 1)]` are observed and
have positive probabilities tending to zero.

The market is illustrative: frictionless trading in finitely many assets at finitely many
dates. Nothing is said about which of the two failures occurs. The example imports the public
library umbrella.

## Main results

* `uniformFactor_not_existsUnique_pricingLaw`: the pricing law on the terminal information
  is not unique.
* `uniformFactor_arbitrage_or_incomplete`: no arbitrage and completeness cannot both hold.

## Tags

second fundamental theorem, incomplete market, atomless factor, MSC 91G20, MSC 60G42, JEL G13
-/

@[expose] public section

namespace MathFinLib.Examples.UniformFactor

open MeasureTheory Set

/-- The reference law of the factor: uniform on `[0, 1]`. -/
noncomputable def factorLaw : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)

instance : IsProbabilityMeasure factorLaw := by
  constructor
  rw [factorLaw, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]

private theorem factorLaw_Icc {a : ℝ} (h1 : a ≤ 1) : factorLaw (Icc 0 a) = ENNReal.ofReal a := by
  rw [factorLaw, Measure.restrict_apply measurableSet_Icc,
    inter_eq_left.mpr (Icc_subset_Icc le_rfl h1), Real.volume_Icc, sub_zero]

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {𝓕 : Filtration ℕ (inferInstance : MeasurableSpace ℝ)} {S : ℕ → ℝ → F} {T : ℕ}

/-- **No unique pricing law.** If the terminal information reveals whether the uniform factor
lies in `[0, 1 / (n + 1)]` for every `n`, equivalent martingale measures do not induce a unique
law on it. -/
theorem uniformFactor_not_existsUnique_pricingLaw
    (hobs : ∀ n : ℕ, MeasurableSet[𝓕 T] (Icc (0 : ℝ) (1 / (n + 1)))) :
    ¬ ∃! ν, ∃ Q, IsEMM 𝓕 factorLaw S T Q ∧ Q.trim (𝓕.le T) = ν := by
  intro hu
  obtain ⟨ε, hε, h⟩ := exists_pos_forall_le_measure_of_existsUnique_isEMM (𝓕.le T) le_rfl hu
  have hle (n : ℕ) : ε ≤ ENNReal.ofReal (1 / (n + 1)) := by
    have h1 := factorLaw_Icc
      ((div_le_one n.cast_add_one_pos).2 (le_add_of_nonneg_left n.cast_nonneg))
    rw [← h1]
    refine h _ (hobs n) ?_
    rw [h1]
    exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
  exact hε.not_ge <| (ge_of_tendsto' (ENNReal.tendsto_ofReal
    tendsto_one_div_add_atTop_nhds_zero_nat) hle).trans_eq ENNReal.ofReal_zero

/-- **Arbitrage or incompleteness.** With adapted prices, a market whose terminal information
reveals the uniform factor near zero cannot be both free of arbitrage and complete. -/
theorem uniformFactor_arbitrage_or_incomplete [MeasurableSpace F] [BorelSpace F]
    (hS : ∀ t ≤ T, StronglyMeasurable[𝓕 t] (S t))
    (hobs : ∀ n : ℕ, MeasurableSet[𝓕 T] (Icc (0 : ℝ) (1 / (n + 1)))) :
    ¬ (NoArbitrage 𝓕 factorLaw S T ∧ IsCompleteMarket 𝓕 factorLaw S T) := fun h ↦
  uniformFactor_not_existsUnique_pricingLaw hobs
    ((noArbitrage_and_isCompleteMarket_iff_existsUnique_trim_isEMM hS).1 h)

end MathFinLib.Examples.UniformFactor
