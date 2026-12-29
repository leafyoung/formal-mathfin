/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Martingale.Basic

/-!
# MF-OP-040: the pinned statement

M. Keller-Ressel and C. Griessler, *Convex order of discrete, continuous and predictable quadratic
variation & applications to options on variance* (arXiv:1103.2310), show that the realized variance
of a process with conditionally independent increments and symmetric jumps dominates its quadratic
variation in increasing convex order. In Section 6 they say that the same seems to be valid for Lévy
models with asymmetric jumps.

The statement says that it is not, for any number `n` of periods. There is a square-integrable Lévy
process `X`, with `e^X` a martingale, and an increasing convex `f` such that the mean of `f` at the
realized variance over the periods `[k, k + 1]`, `k < n`, is smaller than its mean at the quadratic
variation `Q` over `[0, n]`. Here `Q` is the limit in probability of the realized variances along
the partitions of `[0, n]` into `m + 1` equal parts. The process may depend on `n`: a fixed process
and fine partitions are not treated.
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
  sorry
