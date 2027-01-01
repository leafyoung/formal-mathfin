/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import BrownianMotion.StochasticIntegral.LocalMartingale
public import MathFinLib.Probability.Martingales.CompletedFiltration
public import MathFinLib.Probability.Martingales.MartingaleFrozen
public import MathFinLib.Probability.Martingales.StoppedProcessPaths

/-!
# Positive localization with deterministic bounds

With trivial initial information, a localizing sequence is eventually strictly positive
almost surely. Capping the remaining stops by positive increasing bounds and making one null
modification gives a positive, increasing sequence on every path. A constant bound gives
localization on that horizon; increasing the bounds without limit exhausts the half-line.

## Main results

* `ProbabilityTheory.IsLocalMartingale.exists_positive_stops_with_bounds`: the stopped processes
  are true martingales with positive increasing stops below the supplied bounds.
* `ProbabilityTheory.IsLocalMartingale.exists_positive_stops_reaching_horizon`: specialization
  to one deterministic horizon.

## Tags

local martingale, localization, càdlàg, MSC 60G44
-/

@[expose] public section

open MeasureTheory ProbabilityTheory MathFinLib Set Filter
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsComplete P]
  {X : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}

/-- Localize a càdlàg local martingale with positive stops capped by given increasing,
deterministic bounds. For each date `t`, the stops eventually reach at least the smaller of
`t` and the current cap, on every path after a single null modification. -/
theorem IsLocalMartingale.exists_positive_stops_with_bounds
    (h : IsLocalMartingale X 𝓕 P) (ha : StronglyAdapted 𝓕 X)
    (hc : ∀ ω, IsCadlag (X · ω)) {b : ℕ → ℝ≥0} (hb : ∀ n, 0 < b n) (hbm : Monotone b)
    (h₀ : ∀ f : Ω → ℝ, StronglyMeasurable[𝓕 0] f → ∃ a : ℝ, f =ᵐ[P] fun _ ↦ a) :
    ∃ τ : ℕ → Ω → WithTop ℝ≥0, (∀ n, IsStoppingTime 𝓕 (τ n)) ∧
      (∀ n ω, 0 < τ n ω ∧ τ n ω ≤ b n) ∧ (∀ ω, Monotone (τ · ω)) ∧
      (∀ (ω : Ω) (t : ℝ≥0), ∀ᶠ n in atTop, (min t (b n) : ℝ≥0) ≤ τ n ω) ∧
      ∀ n, Martingale (stoppedProcess X (τ n)) 𝓕 P := by
  classical
  obtain ⟨σ, hσ, hM⟩ := h
  have hpos : ∃ N, ∀ᵐ ω ∂P, (0 : WithTop ℝ≥0) < σ N ω := by
    have hcase (n : ℕ) : (∀ᵐ ω ∂P, (0 : WithTop ℝ≥0) < σ n ω) ∨
        ∀ᵐ ω ∂P, σ n ω = 0 := by
      let A : Set Ω := {ω | σ n ω ≤ (0 : ℝ≥0)}
      have hA : MeasurableSet[𝓕 0] A := hσ.isStoppingTime n 0
      obtain ⟨a, he⟩ := h₀ (A.indicator fun _ ↦ 1) (stronglyMeasurable_const.indicator hA)
      by_cases hh : a = 0
      · left
        filter_upwards [he] with ω hω
        have hm : ω ∉ A := fun hm ↦ by simp [Set.indicator_of_mem hm, hh] at hω
        exact not_le.mp hm
      · right
        filter_upwards [he] with ω hω
        have hm : ω ∈ A := by
          by_contra hnot
          exact hh (by simpa [Set.indicator_of_notMem hnot, eq_comm] using hω)
        exact le_antisymm hm zero_le
    by_contra hnone
    have hz := ae_all_iff.2 fun n ↦ (hcase n).resolve_left (fun hn ↦ hnone ⟨n, hn⟩)
    have hfalse : ∀ᵐ ω ∂P, False := by
      filter_upwards [hz, hσ.tendsto_top] with ω hω hlim
      have hev := hlim.eventually (Ioi_mem_nhds (WithTop.coe_lt_top (0 : ℝ≥0)))
      obtain ⟨n, hn⟩ := hev.exists
      simp [hω n] at hn
    have hzero : P = 0 := by simpa using hfalse
    exact one_ne_zero ((measure_univ (μ := P)).symm.trans (by simp [hzero]))
  obtain ⟨N, hN⟩ := hpos
  let E : Set Ω := {ω | (0 : WithTop ℝ≥0) < σ N ω ∧
    Monotone (σ · ω) ∧ Tendsto (σ · ω) atTop (𝓝 ⊤)}
  have hE : ∀ᵐ ω ∂P, ω ∈ E := by
    filter_upwards [hN, hσ.mono, hσ.tendsto_top] with ω h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have hEc : P Eᶜ = 0 := ae_iff.1 hE
  have hEm (t : ℝ≥0) : MeasurableSet[𝓕 t] E :=
    (Filtration.IsComplete.measurableSet_of_null (𝓕 := 𝓕) hEc t).of_compl
  let τ (n : ℕ) (ω : Ω) : WithTop ℝ≥0 :=
    if ω ∈ E then min (σ (N + n) ω) (b n : WithTop ℝ≥0) else b n
  have hτ (n : ℕ) : IsStoppingTime 𝓕 (τ n) := by
    intro t
    have hset : {ω | τ n ω ≤ t} =
        (E ∩ {ω | min (σ (N + n) ω) (b n : WithTop ℝ≥0) ≤ t}) ∪
          (Eᶜ ∩ {ω : Ω | (b n : WithTop ℝ≥0) ≤ t}) := by
      ext ω
      by_cases hω : ω ∈ E <;> simp [τ, hω]
    rw [hset]
    exact ((hEm t).inter (((hσ.isStoppingTime (N + n)).min_const (b n)) t)).union
      ((hEm t).compl.inter (MeasurableSet.const _))
  have hposτ (n : ℕ) (ω : Ω) : 0 < τ n ω ∧ τ n ω ≤ b n := by
    by_cases hω : ω ∈ E
    · have hp := hω.1.trans_le (hω.2.1 (Nat.le_add_right N n))
      simp only [τ, ite_eq_left hω]
      exact ⟨lt_min hp (WithTop.coe_lt_coe.mpr (hb n)), min_le_right _ _⟩
    · simp only [τ, ite_eq_right hω]
      exact ⟨WithTop.coe_lt_coe.mpr (hb n), le_rfl⟩
  have hmono (ω : Ω) : Monotone (τ · ω) := by
    intro i j hij
    by_cases hω : ω ∈ E
    · simp only [τ, ite_eq_left hω]
      exact min_le_min (hω.2.1 (Nat.add_le_add_left hij N)) (WithTop.coe_le_coe.2 (hbm hij))
    · simp only [τ, ite_eq_right hω]
      exact WithTop.coe_le_coe.2 (hbm hij)
  have hreach (ω : Ω) (t : ℝ≥0) : ∀ᶠ n in atTop, (min t (b n) : ℝ≥0) ≤ τ n ω := by
    by_cases hω : ω ∈ E
    · have hev := hω.2.2.eventually (Ioi_mem_nhds (WithTop.coe_lt_top t))
      filter_upwards [(tendsto_add_atTop_nat N).eventually hev] with n hn
      have hn' : (t : WithTop ℝ≥0) ≤ σ (N + n) ω := by
        simpa only [Nat.add_comm N n] using le_of_lt hn
      simp only [τ, ite_eq_left hω, WithTop.coe_min]
      exact min_le_min_right _ hn'
    · exact .of_forall fun n ↦ by
        rw [show τ n ω = b n from ite_eq_right hω]
        exact WithTop.coe_le_coe.2 (min_le_right _ _)
  refine ⟨τ, hτ, hposτ, hmono, hreach, fun n ↦ ?_⟩
  refine Martingale.congr (martingale_min_of_martingale (hM (N + n)).1 (b n))
    (stronglyAdapted_stoppedProcess ha (fun ω ↦ (hc ω).isRightContinuous) (hτ n)) fun t ↦ ?_
  filter_upwards [hE] with ω hω
  have hp := hω.1.trans_le (hω.2.1 (Nat.le_add_right N n))
  change stoppedProcess (fun i ↦ {ω | ⊥ < σ (N + n) ω}.indicator (X i))
    (σ (N + n)) (min t (b n)) ω = _
  simp only [stoppedProcess, WithTop.coe_min, Set.indicator_of_mem (s := {ω | ⊥ < σ (N + n) ω}) hp,
    τ, ite_eq_left hω, min_assoc]
  ac_rfl

/-- Under trivial initial information, localizing a càdlàg local martingale on a positive
horizon can use positive bounded stops. The sequence is increasing and reaches the horizon
eventually on every path, after a null modification. Jumps need not be bounded. -/
theorem IsLocalMartingale.exists_positive_stops_reaching_horizon
    (h : IsLocalMartingale X 𝓕 P) (ha : StronglyAdapted 𝓕 X)
    (hc : ∀ ω, IsCadlag (X · ω)) (hT : 0 < T)
    (h₀ : ∀ f : Ω → ℝ, StronglyMeasurable[𝓕 0] f → ∃ a : ℝ, f =ᵐ[P] fun _ ↦ a) :
    ∃ τ : ℕ → Ω → WithTop ℝ≥0, (∀ n, IsStoppingTime 𝓕 (τ n)) ∧
      (∀ n ω, 0 < τ n ω ∧ τ n ω ≤ T) ∧ (∀ ω, Monotone (τ · ω)) ∧
      (∀ ω, ∀ᶠ n in atTop, τ n ω = T) ∧
      ∀ n, Martingale (stoppedProcess X (τ n)) 𝓕 P := by
  obtain ⟨τ, hτ, hb, hm, hr, hM⟩ :=
    h.exists_positive_stops_with_bounds ha hc (b := fun _ ↦ T)
      (fun _ ↦ hT) monotone_const h₀
  exact ⟨τ, hτ, hb, hm, fun ω ↦ (hr ω T).mono fun n hn ↦
    le_antisymm (hb n ω).2 (by simpa only [min_self] using hn), hM⟩

end ProbabilityTheory
