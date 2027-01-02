/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, Yang Ye
-/
module

public import MathFinLib.Init
public import BrownianMotion.Auxiliary.Martingale
public import Mathlib.Probability.Martingale.Basic

/-!
# A martingale along a monotone time change

A filtration `𝓕` indexed by `ι` and a monotone map `φ : κ → ι` give a filtration indexed by `κ`,
`t ↦ 𝓕 (φ t)` (BrownianMotion's `Filtration.indexComap`). A martingale `f` for `𝓕` read along
`φ`, `f ∘ φ`, is a martingale for it (`Martingale.indexComap`). When `φ` has a monotone right
inverse `ψ` (`φ (ψ i) = i`), the converse holds: a process whose reading along `φ` is a martingale
is one itself (`Martingale.of_indexComap`). When `φ` is only known to reach every time up to
`φ T`, the converse holds for the process frozen at `φ T` (`Martingale.of_indexComap_min`).

The first converse serves the step count of a discrete market seen in continuous time:
`t ↦ ⌊t⌋₊` for unit steps, `t ↦ ⌊t / h⌋₊` for steps of length `h`. The discrete market and the
binomial tree become markets indexed by `ℝ≥0` this way (`Pricing/DiscreteMarket.lean`,
`Models/Binomial/Market.lean`). The second serves a deterministic volatility clock, which need not
reach every time (`Models/LocalVol/TimeDependentVol.lean`).

## Main definitions

* `MeasureTheory.Filtration.twoStep`: trivial at date `0`, everything from date `1` on; a
  one-period market's information.

## Main results

* `MeasureTheory.Martingale.of_indexComap`: the converse, along a time change with a monotone right
  inverse.
* `MeasureTheory.Martingale.of_indexComap_min`: the converse up to a horizon, along a time change
  that reaches every earlier time.
* `monotone_floor_div`: the step count is a monotone time change.

## References

* [Rogers and Williams][RogersWilliams]

## Tags

martingale, filtration, time change, reindexing, discrete time in continuous time, MSC 60G42,
MSC 60G44
-/

@[expose] public section

namespace MeasureTheory

variable {Ω ι κ E : Type*} {m : MeasurableSpace Ω} [Preorder ι] [Preorder κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure Ω}

/-- **Conversely, a process whose reading along a time change is a martingale is a martingale**,
when the time change `φ` has a monotone right inverse `ψ`: read the martingale at the times
`ψ i`. -/
theorem Martingale.of_indexComap {𝓕 : Filtration ι m} {f : ι → Ω → E} {φ : κ → ι}
    (hφ : Monotone φ) {ψ : ι → κ} (hψ : Monotone ψ) (hφψ : ∀ i, φ (ψ i) = i)
    (hf : Martingale (f ∘ φ) (𝓕.indexComap hφ) μ) : Martingale f 𝓕 μ := by
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · suffices ∀ k, φ (ψ i) = k → StronglyMeasurable[𝓕 k] (f k) from this i (hφψ i)
    rintro k rfl
    exact hf.1 (ψ i)
  · suffices ∀ k l, φ (ψ i) = k → φ (ψ j) = l → μ[f l | 𝓕 k] =ᵐ[μ] f k from
      this i j (hφψ i) (hφψ j)
    rintro k l rfl rfl
    exact hf.2 (ψ i) (ψ j) (hψ hij)

/-- **The converse up to a horizon**: let the time change `φ` reach every time up to `φ T` at a time
up to `T`. If the process `f` frozen at `φ T` is a martingale when read along `φ`, it is a
martingale. After `T` only monotonicity is asked of `φ`, and `φ` may be constant on intervals. -/
theorem Martingale.of_indexComap_min {ι κ : Type*} [LinearOrder ι] [LinearOrder κ]
    [CompleteSpace E] {𝓕 : Filtration ι m} [SigmaFiniteFiltration μ 𝓕] {f : ι → Ω → E} {φ : κ → ι}
    (hφ : Monotone φ) {T : κ} (hsurj : Set.SurjOn φ (Set.Iic T) (Set.Iic (φ T)))
    (hf : Martingale (fun k ↦ f (φ (min k T))) (𝓕.indexComap hφ) μ) :
    Martingale (fun i ↦ f (min i (φ T))) 𝓕 μ := by
  have hfT {k : κ} (hk : k ≤ T) : StronglyMeasurable[𝓕 (φ k)] (f (φ k)) := by
    have h : StronglyMeasurable[𝓕 (φ k)] (f (φ (min k T))) := hf.1 k
    rwa [min_eq_left hk] at h
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · obtain ⟨k, hk, hki⟩ := hsurj (min_le_right i (φ T))
    have h := (hfT hk).mono (𝓕.mono (hki.trans_le (min_le_left i (φ T))))
    rwa [hki] at h
  · rcases le_total (φ T) i with hi | hi
    · have hint : Integrable (f (φ (min T T))) μ := hf.integrable T
      rw [min_self] at hint
      simp only [min_eq_right hi, min_eq_right (hi.trans hij)]
      rw [condExp_of_stronglyMeasurable (𝓕.le i) ((hfT le_rfl).mono (𝓕.mono hi)) hint]
    · obtain ⟨a, ha, rfl⟩ := hsurj hi
      obtain ⟨b, hb, hbj⟩ := hsurj (min_le_right j (φ T))
      have hab : φ (max a b) = min j (φ T) := by
        rw [hφ.map_max, hbj, max_eq_right (le_min hij hi)]
      have h : μ[f (φ (min (max a b) T)) | 𝓕 (φ a)] =ᵐ[μ] f (φ (min a T)) :=
        hf.2 a (max a b) (le_max_left a b)
      rw [min_eq_left (max_le ha hb), min_eq_left (Set.mem_Iic.1 ha), hab] at h
      simpa only [min_eq_left hi] using h

/-- **The two-step filtration** of `ℕ`: nothing is known at date `0`, everything from date `1`
on. It is the information of a one-period market with trivial initial information. -/
def Filtration.twoStep (Ω : Type*) [mΩ : MeasurableSpace Ω] : Filtration ℕ mΩ where
  seq n := if n = 0 then ⊥ else mΩ
  mono' a b hab := by
    dsimp only
    split_ifs with ha hb hb
    · exact le_rfl
    · exact bot_le
    · exact absurd (Nat.le_zero.mp (hb ▸ hab)) ha
    · exact le_rfl
  le' n := by
    split_ifs
    · exact bot_le
    · exact le_rfl

section TwoStep

variable (Ω : Type*) [mΩ : MeasurableSpace Ω]

/-- Nothing is known at date `0`. -/
theorem Filtration.twoStep_zero : Filtration.twoStep Ω 0 = ⊥ := rfl

/-- Everything is known at date `1`. -/
theorem Filtration.twoStep_one : Filtration.twoStep Ω 1 = mΩ := rfl

variable {Ω} in
/-- Everything is known from date `1` on. -/
theorem Filtration.twoStep_of_ne_zero {n : ℕ} (hn : n ≠ 0) : Filtration.twoStep Ω n = mΩ :=
  if_neg hn

end TwoStep

end MeasureTheory

namespace MathFinLib

open scoped NNReal

/-- The step count `t ↦ ⌊t / h⌋₊` is monotone for a step `h ≥ 0`. -/
theorem monotone_floor_div {h : ℝ} (hh : 0 ≤ h) : Monotone fun t : ℝ≥0 ↦ ⌊(t : ℝ) / h⌋₊ :=
  fun _ _ hst ↦ Nat.floor_mono (div_le_div_of_nonneg_right (NNReal.coe_le_coe.2 hst) hh)

end MathFinLib
