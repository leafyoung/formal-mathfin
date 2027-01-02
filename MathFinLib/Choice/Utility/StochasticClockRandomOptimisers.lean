/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Choice.Utility.RandomUtilityConjugacy
public import MathFinLib.Choice.Utility.OptionalUtilityOptimisers
public import MathFinLib.Choice.Utility.StochasticClockOptimisers
public import MathFinLib.Choice.Utility.StochasticClockLocalDeflators
public import MathFinLib.Choice.Utility.StochasticClockDeflatorInfimum

/-!
# Attained random utility for financed clock consumption

The clock's optional measure need not be a probability. The same utility proof works whenever
an exact financing criterion identifies the normalized feasible rates with a polar. The proofs
use that criterion to lift the optional version of the abstract optimiser to a financed rate.
On a finite horizon with clock mass at most one, trivial `𝓕 0`, primal values above
`-∞` and finite dual values, a positive càdlàg reference deflator suffices without a separating
law for the original market. The dual infimum is then also over bare local martingale deflators.
There is no asymptotic elasticity assumption.

## Main definitions

* `IsCadlagIncreasing.HasRandomClockUtilityOptimum`: attained and unique optional rates with
  the matching marginal utility and saturated capital budget.

## Main results

* `IsCadlagIncreasing.exists_optimalRandomRate`: attained random utility under separating laws.
* `IsCadlagIncreasing.randomUtilityDuality_of_localDeflators`: finite-horizon financed utility
  duality, the bare-deflator infimum, and primal and dual regularity without a separating law.

## References

* [O. Mostovyi, *Necessary and sufficient conditions in the problem of optimal investment with
  intermediate consumption*][Mostovyi2015IntermediateConsumption], Theorem 3.2.
* [H. N. Chau, A. Cosso, C. Fontana and O. Mostovyi, *Optimal investment with intermediate
  consumption under no unbounded profit with bounded risk*][ChauCossoFontanaMostovyi2017],
  Theorem 2.4. We assume a reference deflator and trivial initial information on a finite horizon.

## Tags

random utility, stochastic clock, optional consumption, utility duality, MSC 91G10, MSC 91B16
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped NNReal Topology

namespace MathFinLib.IsCadlagIncreasing

variable {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}

variable {ι : Type*} [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P] [𝓕.IsComplete P]
  {S : ι → ℝ≥0 → Ω → ℝ} {κ : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {x : ℝ} {U : (ℝ≥0 × Ω) → ℝ → ℝ}
  (hκ : IsCadlagIncreasing 𝓕 κ)

omit [IsProbabilityMeasure P] [𝓕.IsComplete P] in
/-- Actual optimal financing on the finite clock, with unique optional rates in its measure. -/
def HasRandomClockUtilityOptimum (P : Measure Ω) (S : ι → ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (x : ℝ)
    (U : (ℝ≥0 × Ω) → ℝ → ℝ) (C : Set (ℝ≥0 × Ω → ℝ)) : Prop :=
  HasOptionalUtilityOptimum (hκ.optionalClockMeasure T P) (hκ.FinancesRate P S T x) x U C

omit [𝓕.IsComplete P] in
private theorem hasRandomClockUtilityOptimum_of_finances_iff_polar
    {C : Set (ℝ≥0 × Ω → ℝ)} (hi : Integrable (κ T) P) (hμ : hκ.optionalClockMeasure T P ≠ 0)
    (hU : @IsRandomInadaUtility _ (optionalSigmaAlgebra 𝓕) U) (hx : 0 < x)
    (hCD : letI : MeasurableSpace (ℝ≥0 × Ω) := optionalSigmaAlgebra 𝓕
      let μ := hκ.optionalClockMeasure T P
      IsUtilityDualPair μ C (polarL0 μ C))
    (hu : letI : MeasurableSpace (ℝ≥0 × Ω) := optionalSigmaAlgebra 𝓕
      ∀ a > 0, ⊥ < randomPrimalUtilityValue (hκ.optionalClockMeasure T P) U C a)
    (hv : letI : MeasurableSpace (ℝ≥0 × Ω) := optionalSigmaAlgebra 𝓕
      let μ := hκ.optionalClockMeasure T P
      ∀ b > 0, randomDualUtilityValue μ U (polarL0 μ C) b < ⊤)
    (hfinance : ∀ c : ℝ≥0 × Ω → ℝ, IsOptionalProcess 𝓕 (curry c) → (∀ z, 0 ≤ c z) →
      (hκ.FinancesRate P S T x (fun z ↦ x * c z) ↔ c ∈ C)) :
    hκ.HasRandomClockUtilityOptimum P S T x U C :=
  hasOptionalUtilityOptimum_of_budget (hκ.isFiniteMeasure_optionalClockMeasure hi)
    hμ hU hx hCD hu hv hfinance

/-- Under the separating-law criterion, random utility has an optimal financed optional rate and
matching optional dual rate in the separating-law density bipolar. -/
theorem exists_optimalRandomRate (hb : ∀ᵐ ω ∂P, κ T ω ≤ 1)
    (hμ : hκ.optionalClockMeasure T P ≠ 0) (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (hne : (Payoff.separatingLaws P (admissibleGains 𝓕 P S T)).Nonempty)
    (hU : @IsRandomInadaUtility _ (optionalSigmaAlgebra 𝓕) U) (hx : 0 < x)
    (hu : letI : MeasurableSpace (ℝ≥0 × Ω) := optionalSigmaAlgebra 𝓕
      let μ := hκ.optionalClockMeasure T P
      let C := polarL0 μ (lawDensities μ (hκ.clockPricingMeasures P S T))
      ∀ a > 0, ⊥ < randomPrimalUtilityValue μ U C a)
    (hv : letI : MeasurableSpace (ℝ≥0 × Ω) := optionalSigmaAlgebra 𝓕
      let μ := hκ.optionalClockMeasure T P
      let C := polarL0 μ (lawDensities μ (hκ.clockPricingMeasures P S T))
      ∀ b > 0, randomDualUtilityValue μ U (polarL0 μ C) b < ⊤) :
    letI : MeasurableSpace (ℝ≥0 × Ω) := optionalSigmaAlgebra 𝓕
    let μ := hκ.optionalClockMeasure T P
    let C := polarL0 μ (lawDensities μ (hκ.clockPricingMeasures P S T))
    hκ.HasRandomClockUtilityOptimum P S T x U C :=
  hκ.hasRandomClockUtilityOptimum_of_finances_iff_polar (hκ.integrable_of_le hb) hμ hU hx
    (hκ.isUtilityDualPair_clockPricingMeasures hb hne) hu hv fun _ hc hc₀ ↦
    (hκ.financesRate_mul_iff hc hx hS hne).trans
      (hκ.financesRate_one_iff_mem_polar hc hc₀ hb hS hne)

/-- Random Inada utility on a finite stochastic clock of mass at most one, with trivial initial
information and a positive càdlàg local martingale deflator. The primal value over the polar of the
deflator rates is assumed above `-∞`, and the dual value below `∞`, at every positive argument. The
primal optimizer is actually financed; the optional dual optimizer is unique in the bipolar, and the
dual value is the infimum over bare local martingale deflators. Gains need not be locally bounded
and the market need not admit a separating law. -/
theorem randomUtilityDuality_of_localDeflators [𝓕.IsRightContinuous]
    {Z : ℝ≥0 → Ω → ℝ} (hZ : IsClockDeflator 𝓕 P S T Z)
    (hT : 0 < T) (hκT : ∀ᵐ ω ∂P, κ T ω ≤ 1) (hμ : hκ.optionalClockMeasure T P ≠ 0)
    (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (h₀ : ∀ f : Ω → ℝ, StronglyMeasurable[𝓕 0] f → ∃ a : ℝ, f =ᵐ[P] fun _ ↦ a)
    (hU : @IsRandomInadaUtility _ (optionalSigmaAlgebra 𝓕) U)
    (hu : letI : MeasurableSpace (ℝ≥0 × Ω) := optionalSigmaAlgebra 𝓕
      let μ := hκ.optionalClockMeasure T P
      ∀ x > 0, ⊥ < randomPrimalUtilityValue μ U (polarL0 μ (clockDeflatorRates 𝓕 P S T)) x)
    (hv : letI : MeasurableSpace (ℝ≥0 × Ω) := optionalSigmaAlgebra 𝓕
      let μ := hκ.optionalClockMeasure T P
      let C := polarL0 μ (clockDeflatorRates 𝓕 P S T)
      ∀ y > 0, randomDualUtilityValue μ U (polarL0 μ C) y < ⊤) :
    letI : MeasurableSpace (ℝ≥0 × Ω) := optionalSigmaAlgebra 𝓕
    let μ := hκ.optionalClockMeasure T P
    let G := clockDeflatorRates 𝓕 P S T
    let C := polarL0 μ G
    let u := randomPrimalUtilityValue μ U C
    let v := randomDualUtilityValue μ U (polarL0 μ C)
    (∀ x > 0, u x ∈ Ioo ⊥ ⊤ ∧ hκ.HasRandomClockUtilityOptimum P S T x U C) ∧
      (∀ y > 0, v y ∈ Ioo ⊥ ⊤ ∧ v y = (⨆ x ∈ Ioi (0 : ℝ), u x - ((x * y : ℝ) : EReal)) ∧
        v y = randomDualUtilityValue μ U G y) ∧
      IsInadaUtility (fun x ↦ (u x).toReal) ∧ ContDiffOn ℝ 1 (fun y ↦ (v y).toReal) (Ioi 0) ∧
      Tendsto (deriv fun y ↦ (v y).toReal) (𝓝[>] 0) atBot ∧
      Tendsto (deriv fun y ↦ (v y).toReal) atTop (𝓝 0) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := optionalSigmaAlgebra 𝓕
  let μ := hκ.optionalClockMeasure T P
  let G := clockDeflatorRates 𝓕 P S T
  let C := polarL0 μ G
  let D := polarL0 μ C
  have hi := hκ.integrable_of_le hκT
  let : NeZero μ := ⟨hμ⟩
  have : IsFiniteMeasure μ := hκ.isFiniteMeasure_optionalClockMeasure hi
  have hCD : IsUtilityDualPair μ C D := hκ.isUtilityDualPair_of_bounded_clock hZ hS hκT
  have hne : G.Nonempty := ⟨uncurry Z, Z, hZ, rfl⟩
  refine ⟨fun x hx ↦ ⟨⟨hu x hx, ?_⟩, ?_⟩, fun y hy ↦ ⟨?_, ?_, ?_⟩,
    hCD.isInadaUtility_randomPrimalUtilityValue hU hu hv,
    hCD.contDiffOn_randomDualUtilityValue hU hu hv,
    hCD.tendsto_deriv_randomDualUtilityValue_zero hU hu hv,
    hCD.tendsto_deriv_randomDualUtilityValue_atTop hU hu hv⟩
  · change randomPrimalUtilityValue μ U C x < ⊤
    rw [← hCD.coe_toReal_randomPrimalUtilityValue hU hx (hu x hx) (hv 1 one_pos)]
    exact EReal.coe_lt_top _
  · exact hκ.hasRandomClockUtilityOptimum_of_finances_iff_polar hi hμ hU hx hCD hu hv
      fun _ hc hc₀ ↦
        hκ.financesRate_mul_iff_mem_polar_clockDeflatorRates hc hc₀ hZ hT hS h₀ hx
  · exact ⟨hCD.bot_lt_randomDualUtilityValue hU one_pos hy (hu 1 one_pos), hv y hy⟩
  · exact hCD.randomDualUtilityValue_eq_iSup hU hu hv hy
  · exact hκ.randomDualUtilityValue_clockDeflatorRates hi hne hU hy hCD.one_mem hu hv

end MathFinLib.IsCadlagIncreasing
