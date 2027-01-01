/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.FTAP.Continuous.ClockDeflator
public import MathFinLib.Pricing.FTAP.Continuous.ClockDeflatorHorizon
public import MathFinLib.Probability.Martingales.PositiveLocalMartingaleSum

/-!
# Countable mixtures of clock deflators

Mixing positive deflators with nonnegative deterministic weights that sum to one preserves
normalization, strict positivity, and the local martingale property for deflated wealth.
The sum is represented by one càdlàg version for all times almost surely.

## Main results

* `IsClockDeflator.exists_hasSum`: normalized countable mixtures of clock deflators are clock
  deflators.
* `IsClockDeflator.exists_hasSum_forall_horizon`: one mixture version works for every horizon.

## References

* [H. N. Chau, A. Cosso, C. Fontana and O. Mostovyi, *Optimal investment with intermediate
  consumption under no unbounded profit with bounded risk*][ChauCossoFontanaMostovyi2017],
  Lemma 3.2 (countable mixture step).

## Tags

martingale deflator, stochastic clock, countable mixture, MSC 91G10, MSC 91G20
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal

variable {Ω ι : Type*} [Fintype ι] {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsFiniteMeasure P] [𝓕.IsComplete P] {S : ι → ℝ≥0 → Ω → ℝ}
  {T : ℝ≥0} {Z : ℕ → ℝ≥0 → Ω → ℝ}

/-- A normalized, nonnegative countable mixture of clock deflators has a clock deflator version.
The series converges to that version at every time on one set of full measure. -/
theorem IsClockDeflator.exists_hasSum (hZ : ∀ n, IsClockDeflator 𝓕 P S T (Z n))
    {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (h₁ : HasSum a 1) :
    ∃ V : ℝ≥0 → Ω → ℝ, IsClockDeflator 𝓕 P S T V ∧
      ∀ᵐ ω ∂P, ∀ t, HasSum (fun n ↦ a n * Z n t ω) (V t ω) := by
  let D (n : ℕ) (t : ℝ≥0) (ω : Ω) := a n * Z n t ω
  have hDa (n : ℕ) : StronglyAdapted 𝓕 (D n) := fun t ↦
    stronglyMeasurable_const.mul ((hZ n).adapted t)
  have hDc (n : ℕ) (ω : Ω) : IsCadlag (D n · ω) := IsCadlag.const.mul ((hZ n).cadlag ω)
  have hpos : ∀ᵐ ω ∂P, ∀ n t, 0 < Z n t ω := ae_all_iff.2 fun n ↦ (hZ n).pos
  have hn : ∀ᵐ ω ∂P, ∀ t n, 0 ≤ D n t ω :=
    hpos.mono fun ω hω t n ↦ mul_nonneg (ha n) (hω n t).le
  have hD₀ : ∀ᵐ ω ∂P, ∀ n, D n 0 ω = a n := by
    filter_upwards [ae_all_iff.2 fun n ↦ (hZ n).one] with ω hω n
    simp only [D, hω n, mul_one]
  have hpartial (n : ℕ) : ∑ k ∈ Finset.range n, a k ≤ 1 := by
    rw [← h₁.tsum_eq]
    exact h₁.summable.sum_le_tsum _ fun k _ ↦ ha k
  obtain ⟨V, hVa, hVc, hVM, -, hVs⟩ := exists_isLocalMartingale_hasSum (X := D)
    (fun n ↦ (hZ n).localMartingale.mul_of_measurable_bot (g := fun _ ↦ a n) measurable_const)
    hDa hDc hn (integrable_const (1 : ℝ)) fun n ↦ hD₀.mono fun ω hω ↦ by
      simpa only [hω] using hpartial n
  have hVpos : ∀ᵐ ω ∂P, ∀ t, 0 < V t ω := by
    obtain ⟨k, hk⟩ : ∃ k, 0 < a k := by
      by_contra! h
      have ha₀ : a = fun _ ↦ 0 := funext fun n ↦ le_antisymm (h n) (ha n)
      simpa [ha₀] using h₁.tsum_eq
    filter_upwards [hVs, hpos] with ω hωs hωz t
    refine (mul_pos hk (hωz k t)).trans_le ?_
    rw [← (hωs t).tsum_eq]
    exact (hωs t).summable.le_tsum k fun j _ ↦ mul_nonneg (ha j) (hωz j t).le
  have hV₀ : ∀ᵐ ω ∂P, V 0 ω = 1 := by
    filter_upwards [hVs, hD₀] with ω hωs hω₀
    exact (hωs 0).unique ((funext hω₀).symm ▸ h₁)
  refine ⟨V, ⟨hVa, hVc, hVpos, hV₀, hVM, ?_⟩, hVs⟩
  intro x Y hY
  obtain ⟨_, hJ⟩ := hY.exists_integrand
  let W (t : ℝ≥0) (ω : Ω) := x + Y (min t T) ω
  let U (n : ℕ) (t : ℝ≥0) (ω : Ω) := W t ω * D n (min t T) ω
  have hWa : StronglyAdapted 𝓕 W := fun t ↦
    stronglyMeasurable_const.add ((hJ.adapted _).mono (𝓕.mono (min_le_left t T)))
  have hm : Monotone (min · T) := fun _ _ h ↦ min_le_min_right T h
  have hmc : Continuous (min · T) := continuous_id.min continuous_const
  have hWc (ω : Ω) : IsCadlag (W · ω) :=
    IsCadlag.const.add ((hJ.cadlag ω).comp_of_monotone_of_continuous hm hmc)
  have hWn : ∀ᵐ ω ∂P, ∀ t, 0 ≤ W t ω :=
    hY.le.mono fun ω hω t ↦ neg_le_iff_add_nonneg'.1 (hω _ (min_le_right t T))
  have hW₀ : W 0 =ᵐ[P] fun _ ↦ x := by
    filter_upwards [hJ.zero_ae_eq] with ω hω
    simp only [W, zero_min, hω, add_zero]
  have hUM (n : ℕ) : IsLocalMartingale (U n) 𝓕 P := by
    convert ((hZ n).wealth x Y hY).mul_of_measurable_bot (g := fun _ ↦ a n) measurable_const using 1
    funext t ω
    exact mul_left_comm _ _ _
  have hUa (n : ℕ) : StronglyAdapted 𝓕 (U n) := fun t ↦
    (hWa t).mul ((hDa n _).mono (𝓕.mono (min_le_left t T)))
  have hUc (n : ℕ) (ω : Ω) : IsCadlag (U n · ω) :=
    (hWc ω).mul ((hDc n ω).comp_of_monotone_of_continuous hm hmc)
  obtain ⟨R, _, _, hRM, -, hRs⟩ := exists_isLocalMartingale_hasSum hUM hUa hUc
    ((hWn.and hn).mono fun ω ⟨hωW, hωD⟩ t n ↦ mul_nonneg (hωW t) (hωD _ n))
    ((integrable_congr hW₀).2 (integrable_const x)) fun n ↦ by
      filter_upwards [hD₀, hWn] with ω hωD hωW
      simpa only [U, zero_min, hωD, ← Finset.mul_sum] using
        (mul_le_of_le_one_right (hωW 0) (hpartial n))
  exact isLocalMartingale_congr_ae hRM
    (fun t ↦ (hWa t).mul ((hVa _).mono (𝓕.mono (min_le_left t T))))
    (fun ω ↦ (hWc ω).mul ((hVc ω).comp_of_monotone_of_continuous hm hmc))
    ((hRs.and hVs).mono fun ω ⟨hωR, hωV⟩ t ↦
      (hωR t).unique ((hωV (min t T)).mul_left (W t ω)))

/-- The same mixture process is a clock deflator on every horizon. The finite-horizon versions
agree almost surely at all dates because they are sums of the same series. -/
theorem IsClockDeflator.exists_hasSum_forall_horizon
    (hZ : ∀ n T, IsClockDeflator 𝓕 P S T (Z n))
    {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (h₁ : HasSum a 1) :
    ∃ V : ℝ≥0 → Ω → ℝ, (∀ T, IsClockDeflator 𝓕 P S T V) ∧
      ∀ᵐ ω ∂P, ∀ t, HasSum (fun n ↦ a n * Z n t ω) (V t ω) := by
  obtain ⟨V, hV, hVs⟩ := IsClockDeflator.exists_hasSum (fun n ↦ hZ n 0) ha h₁
  refine ⟨V, fun U ↦ ⟨hV.adapted, hV.cadlag, hV.pos, hV.one, hV.localMartingale, ?_⟩, hVs⟩
  obtain ⟨R, hR, hRs⟩ := IsClockDeflator.exists_hasSum (fun n ↦ hZ n U) ha h₁
  intro x G hG
  obtain ⟨_, hJ⟩ := hG.exists_integrand
  have hWa : StronglyAdapted 𝓕 (fun t ω ↦ x + G (min t U) ω) := fun t ↦
    stronglyMeasurable_const.add ((hJ.adapted _).mono (𝓕.mono (min_le_left t U)))
  have hcad (W : ℝ≥0 → Ω → ℝ) (hW : ∀ ω, IsCadlag (W · ω)) (ω : Ω) :
      IsCadlag (fun t ↦ W (min t U) ω) :=
    (hW ω).comp_of_monotone_of_continuous (fun _ _ h ↦ min_le_min_right U h)
      (continuous_id.min continuous_const)
  refine isLocalMartingale_congr_ae (hR.wealth x G hG)
    (hWa.mul fun t ↦ (hV.adapted _).mono (𝓕.mono (min_le_left t U)))
    (fun ω ↦ (IsCadlag.const.add (hcad G hJ.cadlag ω)).mul (hcad V hV.cadlag ω)) ?_
  filter_upwards [hRs, hVs] with ω hr hv t
  exact congrArg ((x + G (min t U) ω) * ·) ((hr (min t U)).unique (hv (min t U)))

end MathFinLib
