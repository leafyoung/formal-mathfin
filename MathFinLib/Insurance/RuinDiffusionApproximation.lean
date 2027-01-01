/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Insurance.PollaczekKhinchine

/-!
# The diffusion approximation of the ruin probability, with its rate

Claims `Y k ≥ 0` of mean `μ > 0` and second moment `s₂` arrive at the times of a Poisson process
of rate `λ` against a premium rate `c = (1 + θ) λ μ`, `θ > 0`. The scaled model of order `n`
charges the claims `Y k / √n` at the times of `t ↦ N (n • t)` (a Poisson process of rate `n λ`)
against the premium rate `(√n + θ) λ μ`, and `scaledRuinProb θ n x` is its ruin probability from
initial capital `x`. Its decay rate is `γ = 2 θ μ / s₂`: as `n` grows, `ψₙ(x)` tends to
`exp(−γ x)` uniformly in `x ≥ 0`, at the rate `1 / √n`: there is `C > 0` with
`|ψₙ(x) − exp(−γ x)| ≤ C / √n` for all large `n` and every `x ≥ 0`, whenever for some `m` the
conditional moments `𝔼[(Y − d)² exp(γ(Y − d)/√m) | Y > d]` are bounded in `d ≥ 0`.

The proof compares `ψₙ` with explicit sub- and supersolutions of its renewal equation
(`IsPoissonProcess.ruin_renewal`). The lower bound `ψₙ(x) ≥ (1 − δ/√n) exp(−γ x)` reads the
equation at a subsolution whose deficit `D(d)` is decreasing with non-negative limits at `0` and
`∞`; the limit at infinity rests on the exact cancellation `γ s₂ / 2 = θ μ`. The upper bound takes
a scaled adjustment coefficient `Rₙ` within `O(1/√n)` of `γ` — the scaled Cramér equation has a
root there because `fₙ(γ)` is of order `1/√n` and positive while `fₙ' ≥ θ λ μ / 2` near `γ` —
applies Lundberg's bound at it, and bounds `supₓ (e^{−Rₙx} − e^{−γx})` by the integral comparison
`(e^{ux} − 1)/u ≤ (e^{γx} − 1)/γ` for `u ≤ γ`.

## Main definitions

* `MathFinLib.IsPoissonProcess.scaledRuinProb θ n x`: the ruin probability of the `n`-th scaled
  model.

## Main results

* `MathFinLib.IsPoissonProcess.ruinDiffusionApproximation`: the rate theorem.

## References

* [A. Cohen and V. R. Young, *Rate of Convergence of the Probability of Ruin in the Cramér–Lundberg
  Model to its Diffusion Approximation*][CohenYoung2020], Lemma 2.1, Propositions 4.1 and 4.2,
  Theorem 4.1
* [S. Asmussen and H. Albrecher, *Ruin Probabilities*][AsmussenAlbrecher2010], Ch. IV

## Tags

diffusion approximation, ruin probability, Cramér–Lundberg model, renewal equation, Lundberg
bound, rate of convergence, MSC 91G05, MSC 60G50, JEL G22
-/

@[expose] public section

namespace MathFinLib.IsPoissonProcess

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal Real

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
variable {N : ℝ≥0 → Ω → ℕ} {rate : ℝ≥0} {Y : ℕ → Ω → ℝ}

/-- **The ruin probability of the scaled model.** Claims `Y k / √n` arrive at the times of
`t ↦ N (n • t)` (a Poisson process of rate `n λ` when `N` is one of rate `λ`), against the
premium rate `(√n + θ) λ 𝔼 Y₀`. `scaledRuinProb θ n x` is the probability that this surplus ever
falls below `0` from initial capital `x`. -/
noncomputable def scaledRuinProb (θ : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  P.real {ω | ∃ t : ℝ≥0,
    cramerLundbergSurplus x ((Real.sqrt (n : ℝ) + θ) * (rate : ℝ) * ∫ ω, Y 0 ω ∂P)
      (fun t ω ↦ N ((n : ℝ≥0) * t) ω) (fun k ω ↦ Y k ω / Real.sqrt (n : ℝ)) t ω < 0}

/-- A Poisson process of rate `λ`, read at `n`-fold time scale, is a Poisson process of rate
`n λ`. -/
private lemma isPoissonProcess_speedUp (hN : IsPoissonProcess N rate P) (n : ℕ) :
    IsPoissonProcess (fun t ω ↦ N ((n : ℝ≥0) * t) ω) ((n : ℝ≥0) * rate) P := by
  have hmul : ∀ t' t : ℝ≥0, t' ≤ t → (n : ℝ≥0) * t' ≤ (n : ℝ≥0) * t := fun _ _ h ↦ by gcongr
  constructor
  · exact fun t ↦ (hN.measurable _).comp (by fun_prop)
  · exact fun ω ↦ by simpa using hN.zero ω
  · exact fun ω ↦ (hN.mono ω).comp fun _ _ h ↦ hmul _ _ h
  · intro ω t
    have hcont : ContinuousWithinAt (fun s : ℝ≥0 ↦ (n : ℝ≥0) * s) (Ici t) t := by
      fun_prop
    exact (hN.rightCont ω ((n : ℝ≥0) * t)).comp hcont fun s hs ↦
      mem_Ici.2 (hmul t s (mem_Ici.mp hs))
  · intro k t ht
    exact hN.indepIncrements k (fun i ↦ (n : ℝ≥0) * t i) (fun i j h ↦ hmul _ _ (ht h))
  · intro s t hst
    have hns : (n : ℝ≥0) * s ≤ (n : ℝ≥0) * t := hmul s t hst
    rw [hN.map_increment hns]
    congr 1
    refine NNReal.coe_injective ?_
    push_cast [NNReal.coe_mul, NNReal.coe_sub hns, NNReal.coe_sub hst]
    ring

end MathFinLib.IsPoissonProcess
