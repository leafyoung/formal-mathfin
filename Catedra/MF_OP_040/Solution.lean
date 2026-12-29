/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.Jumps.RealizedVarianceOrder

/-!
# MF-OP-040: the solution

The pinned statement of `Catedra/MF_OP_040/Challenge.lean`, repeated and proved by
`MathFinLib.exists_call_realizedVariance_lt_call_quadraticVariation`: the log price is a compensated
Poisson process of rate `1/2` with small jumps of one size, and `f` is a call.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

/-- **MF-OP-040: in a Lévy model with asymmetric jumps the realized variance need not dominate the
quadratic variation in increasing convex order**, whatever the number of periods. -/
theorem MathFinLibFrontier.exists_levy_realized_variance_order_fails (n : ℕ) (hn : n ≠ 0) :
    ∃ (P : Measure (ℝ≥0 → ℝ)) (_ : IsProbabilityMeasure P)
      (𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ℝ≥0 → ℝ)))
      (X : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ) (Q : (ℝ≥0 → ℝ) → ℝ) (f : ℝ → ℝ),
      -- a Lévy process
      (∀ ω, X 0 ω = 0) ∧ (∀ ω t, ContinuousWithinAt (fun s ↦ X s ω) (Ici t) t) ∧
      (∀ ω t, ∃ l, Tendsto (fun s ↦ X s ω) (𝓝[<] t) (𝓝 l)) ∧ (∀ t, Measurable[𝓕 t] (X t)) ∧
      (∀ s t, s ≤ t →
        Indep (MeasurableSpace.comap (fun ω ↦ X t ω - X s ω) inferInstance) (𝓕 s) P) ∧
      (∀ s h, P.map (fun ω ↦ X (s + h) ω - X s ω) = P.map (X h)) ∧
      -- square-integrable, with a martingale price
      (∀ t, MemLp (X t) 2 P) ∧ Martingale (fun t ω ↦ Real.exp (X t ω)) 𝓕 P ∧
      -- `Q` is the quadratic variation over `[0, n]`
      TendstoInMeasure P (fun (m : ℕ) ω ↦ ∑ k ∈ Finset.range (m + 1),
        (X ((k + 1) * n / (m + 1)) ω - X (k * n / (m + 1)) ω) ^ 2) atTop Q ∧
      -- the order fails
      ConvexOn ℝ univ f ∧ Monotone f ∧
      Integrable (fun ω ↦ f (∑ k ∈ Finset.range n, (X (k + 1) ω - X k ω) ^ 2)) P ∧
      Integrable (fun ω ↦ f (Q ω)) P ∧
      ∫ ω, f (∑ k ∈ Finset.range n, (X (k + 1) ω - X k ω) ^ 2) ∂P < ∫ ω, f (Q ω) ∂P := by
  obtain ⟨P, N, a, hN, f, -, hmart, hL2, hQ, hconv, hmono, hi, hi', hlt⟩ :=
    MathFinLib.exists_call_realizedVariance_lt_call_quadraticVariation hn
  exact ⟨P, MathFinLib.IsPoissonProcess.isProbabilityMeasure hN,
    MathFinLib.IsPoissonProcess.filtration hN, MathFinLib.poissonLogPrice a (1 / 2) N,
    fun ω ↦ a ^ 2 * N n ω, f, MathFinLib.poissonLogPrice_zero hN a,
    fun ω t ↦ continuousWithinAt_Ioi_iff_Ici.1
      ((MathFinLib.isCadlag_poissonLogPrice hN a ω).isRightContinuous t),
    fun ω ↦ (MathFinLib.isCadlag_poissonLogPrice hN a ω).tendsto_nhdsLT,
    MathFinLib.measurable_filtration_poissonLogPrice hN a,
    fun _ _ hst ↦ MathFinLib.indep_increment_poissonLogPrice hN a hst,
    MathFinLib.map_increment_poissonLogPrice hN a, hL2, hmart, hQ, hconv, hmono, hi, hi', hlt⟩
