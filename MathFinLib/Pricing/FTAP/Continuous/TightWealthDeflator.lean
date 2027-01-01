/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.FTAP.Continuous.ClockDeflator
public import MathFinLib.Probability.Analysis.BipolarL0
public import MathFinLib.Pricing.FTAP.Continuous.WealthClosed

/-!
# Tight terminal wealth and a maximal capital-one strategy

A normalized positive local martingale deflator puts the final wealths of all admissible
unit-capital strategies in a single polar. This is enough for no unbounded profit with bounded
risk. In the other direction, tight terminal wealth is enough to attain a maximal terminal
wealth above cash: the abstract maximal-limit argument chooses a terminal payoff, and the
existing semimartingale closedness theorem turns it into a trading strategy. This wealth
stays away from zero on the trading horizon, almost surely. This does not construct a
deflator from tightness alone.

## Main results

* `IsClockDeflator.boundedInMeasure_admissibleWealth`: the deflator bounds terminal wealth.
* `exists_maximal_admissibleWealth_of_boundedInMeasure`: a maximal capital-one wealth is attained.

## References

* [F. Delbaen and W. Schachermayer, *A general version of the fundamental theorem of asset
  pricing*][DelbaenSchachermayer1994], Section 4.
* [C. Kardaras, *On the closure in the Emery topology of semimartingale wealth-process
  sets*][Kardaras2013Emery].

## Tags

wealth process, local martingale deflator, bounded profit, maximal wealth, JEL G11, MSC 91G10
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace MathFinLib

variable {Ω ι : Type*} [Fintype ι] {m : MeasurableSpace Ω} {P : Measure Ω}
  [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsComplete P]
  {S : ι → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}

/-- A positive local martingale deflator puts all unit-capital terminal wealths in one polar,
so they are bounded in probability (no unbounded profit with bounded risk). -/
theorem IsClockDeflator.boundedInMeasure_admissibleWealth {Z : ℝ≥0 → Ω → ℝ}
    (hZ : IsClockDeflator 𝓕 P S T Z) (hS : ∀ i, IsIntegrator 𝓕 P (S i)) :
    BoundedInMeasure P ((· T) '' admissibleWealth 𝓕 P S T) := by
  let hW := isWealthProcessSet_admissibleWealth hS T
  have hnn : (· T) '' admissibleWealth 𝓕 P S T ⊆ nonnegL0 P := by
    rintro _ ⟨X, hX, rfl⟩
    exact ⟨((hW.adapted X hX T).mono (𝓕.le T)).aemeasurable,
      (hW.nonneg X hX).mono fun ω hω ↦ hω T le_rfl⟩
  refine boundedInMeasure_of_pos_mem_polarL0 hnn (h := Z T) ⟨⟨
    ((hZ.adapted T).mono (𝓕.le T)).aemeasurable, hZ.pos.mono fun ω hω ↦ (hω T).le⟩, ?_⟩
    (hZ.pos.mono fun ω hω ↦ hω T)
  rintro _ ⟨X, hX, rfl⟩
  let L (t : ℝ≥0) (ω : Ω) := X (min t T) ω * Z (min t T) ω
  have hL : IsLocalMartingale L 𝓕 P := by
    have e : (fun t ω ↦ (1 + (X - 1) (min t T) ω) * Z (min t T) ω) = L := by
      funext t ω
      simp [L, add_comm (1 : ℝ)]
    exact e ▸ hZ.wealth 1 (X - 1) hX
  have ha : StronglyAdapted 𝓕 L := fun t ↦
    ((hW.adapted X hX _).mul (hZ.adapted _)).mono (𝓕.mono (min_le_left t T))
  have h0 : L 0 =ᵐ[P] fun _ ↦ 1 := by
    filter_upwards [hW.zero X hX, hZ.one] with ω hXω hZω
    simp [L, hXω, hZω]
  have hsup : Supermartingale L 𝓕 P :=
    supermartingale_of_isLocalMartingale_of_integrable_le hL ha
      ((integrable_const 1).congr h0.symm) fun _ ↦ ⟨0, integrable_zero _ _ _, by
        filter_upwards [hW.nonneg X hX, hZ.pos] with ω hw hz t _
        exact mul_nonneg (hw _ (min_le_right t T)) (hz _).le⟩
  have hmean := hsup.setIntegral_le (zero_le : 0 ≤ T) MeasurableSet.univ
  rw [setIntegral_univ, setIntegral_univ, integral_congr_ae h0, integral_const,
    probReal_univ, one_smul] at hmean
  have hi : Integrable (fun ω ↦ X T ω * Z T ω) P := by
    simpa only [L, min_self] using hsup.integrable T
  rw [← ofReal_integral_eq_lintegral_ofReal hi (by
    filter_upwards [hW.nonneg X hX, hZ.pos] with ω hw hz
    exact mul_nonneg (hw T le_rfl) (hz T).le), ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (by simpa only [L, min_self] using hmean)

/-- If terminal unit wealth is bounded in probability, some actual trader starting with one
unit attains a maximal terminal wealth at least one almost surely. Its path is bounded away
from zero almost surely up to the horizon. No trading strategy with the same initial capital
improves its terminal payoff without worsening it on a positive-measure set. -/
theorem exists_maximal_admissibleWealth_of_boundedInMeasure
    (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (hb : BoundedInMeasure P ((· T) '' admissibleWealth 𝓕 P S T)) :
    ∃ X ∈ admissibleWealth 𝓕 P S T, (∀ᵐ ω ∂P, 1 ≤ X T ω) ∧
      (∀ᵐ ω ∂P, ∃ b > (0 : ℝ), ∀ t ≤ T, b ≤ X t ω) ∧
      IsAsymptoticallyMaximal P ((· T) '' admissibleWealth 𝓕 P S T) (X T) := by
  let hW := isWealthProcessSet_admissibleWealth hS T
  have hb' (ε : ℝ≥0∞) (hε : 0 < ε) : ∃ R : ℝ, ∀ X ∈ admissibleWealth 𝓕 P S T,
      P {ω | R ≤ X T ω} ≤ ε := by
    obtain ⟨R, hR⟩ := hb ε hε
    exact ⟨R, fun X hX ↦ (measure_mono fun ω hw ↦ (show (R : ℝ) ≤ X T ω from hw).trans
      (le_abs_self _)).trans (hR _ ⟨X, hX, rfl⟩)⟩
  obtain ⟨g, ξ, hg, hlim, hge, hmax⟩ := exists_isAsymptoticallyMaximal (P := P)
    (𝒞 := (· T) '' admissibleWealth 𝓕 P S T) (c := 0) (f := fun _ ↦ 1)
    (u := fun _ _ ↦ 1) (g := fun _ _ ↦ 1)
    (hW.convex.is_linear_image ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩)
    (by
      rintro _ ⟨X, hX, rfl⟩
      exact ((hW.adapted X hX T).mono (𝓕.le T)).aestronglyMeasurable)
    (by
      rintro _ ⟨X, hX, rfl⟩
      exact (hW.nonneg X hX).mono fun ω hw ↦ hw T le_rfl)
    (fun ε hε ↦ (hb' ε hε).imp fun R hR ↦ by
      rintro _ ⟨X, hX, rfl⟩
      exact hR X hX)
    (fun _ ↦ aestronglyMeasurable_const) (fun _ ↦ ⟨1, hW.one_mem, rfl⟩)
    (fun _ ↦ .of_forall fun _ ↦ le_rfl)
    (tendstoInMeasure_of_tendsto_ae (fun _ ↦ aestronglyMeasurable_const)
      (.of_forall fun _ ↦ tendsto_const_nhds))
  choose Y hY hYeq using hg
  obtain ⟨X, hX, hXeq⟩ := exists_mem_admissibleWealth_of_tendsto hb' hmax hY
    (by simpa only [hYeq] using hlim)
  have hXT : ∀ᵐ ω ∂P, 1 ≤ X T ω := by
    filter_upwards [hge, hXeq] with ω hgeω he using he.symm ▸ hgeω
  refine ⟨X, hX, hXT, hW.ae_exists_pos_le_of_one_le_terminal hb' hX hXT, ?_⟩
  intro g q hg hq hlim
  exact (hmax g q hg hq (hlim.congr_right hXeq)).congr_right hXeq.symm

end MathFinLib
