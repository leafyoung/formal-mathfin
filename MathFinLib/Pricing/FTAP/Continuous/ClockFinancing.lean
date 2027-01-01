/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.FTAP.Continuous.OptionalDecompositionJumps

/-!
# Financing cumulative withdrawals in continuous time

Cumulative withdrawals form an adapted increasing càdlàg process. It can jump at random
stopping times. The terminal total is a contingent claim, but a terminal hedge also finances
withdrawals when they fall due: at each time the payments already made lie below the conditional
value of the total, which in turn lies below the hedging wealth.

## Main definitions

* `FinancesConsumption`: one vector stochastic integral finances the whole withdrawal process.

## Main results

* `financesConsumption_iff_separatingLaws`: exact finite-horizon financing by the terminal
  expectations under separating laws. It requires a separating law and allows unbounded jumps.

## References

* [D. O. Kramkov, *Optional decomposition of supermartingales and hedging contingent claims in
  incomplete security markets*][Kramkov1996], §5.
* [O. Mostovyi, *Necessary and sufficient conditions in the problem of optimal investment with
  intermediate consumption*][Mostovyi2015IntermediateConsumption], Proposition 4.4.

## Tags

consumption, superhedging, random withdrawals, MSC 91G10, MSC 91G20
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal

namespace MathFinLib

variable {Ω ι : Type*} [Fintype ι] {m : MeasurableSpace Ω}
  {𝓕 : Filtration ℝ≥0 m} {P : Measure Ω} {S : ι → ℝ≥0 → Ω → ℝ}
  {T : ℝ≥0} {x : ℝ} {A : ℝ≥0 → Ω → ℝ}

/-- A single predictable trading strategy finances the cumulative withdrawals `A` up to `T`. -/
def FinancesConsumption (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω)
    (S : ι → ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (x : ℝ) (A : ℝ≥0 → Ω → ℝ) : Prop :=
  ∃ H Y, IsVectorIntegral 𝓕 P S H Y ∧ ∀ᵐ ω ∂P, ∀ t ≤ T, A t ω ≤ x + Y t ω

variable [IsProbabilityMeasure P] [𝓕.IsComplete P]

/-- An increasing cumulative withdrawal process can be financed at all dates if and only if its
terminal total is integrable and costs at most `x` under every separating law. -/
theorem financesConsumption_iff_separatingLaws (hA : IsCadlagIncreasing 𝓕 A)
    (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (hne : (Payoff.separatingLaws P (admissibleGains 𝓕 P S T)).Nonempty) :
    FinancesConsumption 𝓕 P S T x A ↔
      ∀ Q ∈ Payoff.separatingLaws P (admissibleGains 𝓕 P S T),
        Integrable (A T) Q ∧ ∫ ω, A T ω ∂Q ≤ x := by
  have hterm := exists_le_add_admissibleGain_iff_separatingLaws hS hne
    (hA.measurable T).aestronglyMeasurable (.of_forall (hA.nonneg T)) x
  constructor
  · rintro ⟨H, Y, hY, hle⟩
    have hYa : IsAdmissibleIntegral 𝓕 P S T x Y :=
      ⟨⟨H, hY⟩, hle.mono fun ω hω t ht ↦ by linarith [hω t ht, hA.nonneg t ω]⟩
    exact hterm.mp ⟨Y T, hYa.mem_admissibleGains, hle.mono fun _ hω ↦ hω T le_rfl⟩
  · intro h
    obtain ⟨_, ⟨a, Y, hYa, rfl⟩, hY⟩ := hterm.mpr h
    obtain ⟨H, hH⟩ := hYa.exists_integrand
    obtain ⟨Q, hQ⟩ := hne
    have := hQ.1.isProb
    have hAT := (h Q hQ).1
    have hV := hYa.supermartingale hQ
    have hfix (t : ℝ≥0) (ht : t ≤ T) : ∀ᵐ ω ∂P, A t ω ≤ x + Y t ω := by
      have hAt : Integrable (A t) Q := hAT.mono_nonneg (hA.measurable t).aestronglyMeasurable
        (.of_forall (hA.nonneg t)) (.of_forall fun ω ↦ hA.mono ω ht)
      have h₁ := condExp_mono (m := 𝓕 t) hAt hAT (.of_forall fun ω ↦ hA.mono ω ht)
      rw [condExp_of_stronglyMeasurable (𝓕.le t) (hA.adapted t) hAt] at h₁
      have hYT : Integrable (Y T) Q := by simpa only [min_self] using hV.integrable T
      have h₂ := condExp_mono (m := 𝓕 t) hAT ((integrable_const x).add hYT)
        (hQ.1.ac.ae_le hY)
      have h₃ := hV.condExp_ae_le ht
      simp only [min_self, min_eq_left ht] at h₃
      refine hQ.1.ac'.ae_le ?_
      filter_upwards [h₁, h₂, h₃, condExp_add (integrable_const x) hYT (𝓕 t)]
        with ω h₁ h₂ h₃ h₄
      have he : Q[(fun _ : Ω ↦ x) | 𝓕 t] = fun _ ↦ x :=
        condExp_of_stronglyMeasurable (𝓕.le t) stronglyMeasurable_const (integrable_const x)
      rw [he] at h₄
      exact h₁.trans (h₂.trans (h₄.trans_le (add_le_add (le_refl x) h₃)))
    obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
    refine ⟨H, Y, hH, ?_⟩
    filter_upwards [(ae_ball_iff hDc).2 fun s _ ↦ hfix (min s T) (min_le_right _ _)] with ω hω t ht
    have hm : Monotone (min · T) := fun _ _ h ↦ min_le_min_right T h
    have hmc : Continuous (min · T) := continuous_id.min continuous_const
    have hr : IsRightContinuous (fun s ↦ x + Y (min s T) ω - A (min s T) ω) :=
      ((IsCadlag.const.add
        ((hH.cadlag ω).comp_of_monotone_of_continuous hm hmc)).isRightContinuous).sub
        ((hA.rightContinuous ω).comp_of_monotone_of_continuous hm hmc)
    have h := nonneg_of_isRightContinuous_of_dense hr hDd
      (fun s hs ↦ sub_nonneg.mpr (hω s hs)) t
    rwa [min_eq_left ht, sub_nonneg] at h

end MathFinLib
