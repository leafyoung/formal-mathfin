/-
Copyright (c) 2027 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib

/-!
# A funding rate for a power perpetual

A power perpetual is a contract without a maturity that follows a power `S^p` of the stock. Here it
is marked at `S^p`. The holder buys it at the mark, can sell it at the mark at any date, and pays
funding until then: an amount proportional to the mark, per unit of time. At which rate
does the discounted gain have no drift?

In the Black–Scholes model with the interest rate `r`, under the law that prices (the stock has the
drift `r`), one such rate is

`c = (p - 1) (r + p σ² / 2)`.

With this rate the discounted mark is its start, plus the discounted funding paid so far, plus one
continuous local martingale on `[0, ∞)` (`exists_isLocalMartingale_mark`). So the discounted gain of
the holder after funding has no drift at any date. For `p = 1` the contract is the stock, and
nothing is paid. For `p = 2` the rate is `r + σ²` (`exists_isLocalMartingale_mark_sq`): the holder
is long the variance, and pays for it.

The contract has no last date, so the statement should not have one. It comes from Itô's formula on
the half-line, which gives one local martingale for all dates, and not one for each horizon.

## What the library supplies

* `HasItoDifferential.exists_isLocalMartingale_comp_time`: Itô's formula on `[0, ∞)`.
* `Contracts.BlackScholes.hasItoDifferential_pathAssets`: the differential of the stock.

## Limits

The stock has the drift `r`; with another drift `m` the discounted gain has the drift `p (m - r)`
times the discounted mark. The mark is given: it is not derived from the trades in the contract. The
holder pays the whole mark at the start. A position on margin, which only receives the changes of
the mark, has no money tied up and would owe `r` more. The volatility and the interest rate are
constant, and funding is paid continuously. The gain is a local martingale; it is not shown here to
be a martingale, and the rate is not shown to be the only one. The null sets at time zero are asked
for by the theorem used.

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  Theorem 3.3.6
* D. Robinson, D. White, Z. Koticha, A. Leone, A. Gauba and A. Krishnan,
  [*Power Perpetuals*](https://www.paradigm.xyz/2021/08/power-perpetuals), Paradigm, 2021, for the
  contract. There the funding is the gap between the mark and `S^p`, paid once per period.

## Tags

perpetual contract, funding rate, power payoff, Itô formula, local martingale, MSC 91G20, JEL G13
-/

@[expose] public section

noncomputable section

namespace MathFinLib.Examples.PowerPerpetualFunding

open MeasureTheory ProbabilityTheory Set
open MathFinLib.Contracts.BlackScholes
open MathFinLib.AdaptedDrift (driftPath)
open MathFinLib.FilteredIto (itoDriftND)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open scoped NNReal

/-- The funding of a contract marked at `S^p`, per unit of time and of the mark, at which the
discounted gain has no drift. -/
def fundingRate (r σ p : ℝ) : ℝ := (p - 1) * (r + p * σ ^ 2 / 2)

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {S₀ : ℝ}

private lemma hasC12OnReal_discounted_rpow (r p : ℝ) :
    HasC12OnReal (fun t x ↦ Real.exp (-r * t) * x ^ p)
      (fun t x ↦ -r * (Real.exp (-r * t) * x ^ p))
      (fun t x ↦ Real.exp (-r * t) * (p * x ^ (p - 1)))
      (fun t x ↦ Real.exp (-r * t) * (p * ((p - 1) * x ^ (p - 1 - 1)))) {q | 0 < q.2} := by
  have hpow (a : ℝ) : ContinuousOn (fun q : ℝ × ℝ ↦ q.2 ^ a) {q | 0 < q.2} :=
    continuousOn_snd.rpow_const fun _ hq ↦ .inl (ne_of_gt hq)
  have hexp : ContinuousOn (fun q : ℝ × ℝ ↦ Real.exp (-r * q.1)) {q | 0 < q.2} := by fun_prop
  refine HasC12On.of_scalar (fun q _ ↦ ?_)
    (fun q hq ↦ (Real.hasDerivAt_rpow_const (.inl (ne_of_gt hq))).const_mul _)
    (fun q hq ↦ ((Real.hasDerivAt_rpow_const (.inl (ne_of_gt hq))).const_mul p).const_mul _)
    (hexp.mul (hpow p)) (continuousOn_const.mul (hexp.mul (hpow p)))
    (hexp.mul (continuousOn_const.mul (hpow _)))
    (hexp.mul (continuousOn_const.mul (continuousOn_const.mul (hpow _))))
  refine ((((hasDerivAt_id q.1).const_mul (-r)).exp.mul_const (q.2 ^ p))).congr_deriv ?_
  simp only [id, mul_one]
  ring

/-- **The funding of a power perpetual.** Let `S` be the Black–Scholes stock with the drift `r`
and the start `S₀ > 0`, driven by a Brownian motion with continuous paths for a filtration that
contains the null sets at time zero. There is one continuous local martingale `M` from `0` on
`[0, ∞)` such that, almost surely, `e^{-rt} S_t^p = S₀^p + ∫₀ᵗ c e^{-rs} S_s^p ds + M_t` for all
`t ≥ 0`, with `c = (p - 1) (r + p σ² / 2)`. -/
theorem exists_isLocalMartingale_mark (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hS₀ : 0 < S₀) (r σ p : ℝ) :
    ∃ M : ℝ≥0 → Ω → ℝ, IsLocalMartingale M ℱ μ ∧ (∀ ω, Continuous fun t ↦ M t ω) ∧
      (∀ ω, M 0 ω = 0) ∧ ∀ᵐ ω ∂μ, ∀ t : ℝ≥0,
        Real.exp (-r * t) * pathAssets S₀ r σ B () t ω ^ p = S₀ ^ p
          + driftPath (fun s ω ↦ fundingRate r σ p
              * (Real.exp (-r * s) * pathAssets S₀ r σ B () s ω ^ p)) t ω
          + M t ω := by
  have hpos (t : ℝ≥0) (ω : Ω) : 0 < pathAssets S₀ r σ B () t ω := mul_pos hS₀ (Real.exp_pos _)
  obtain ⟨M, hM, -, hMc, hM0, -, hMe⟩ :=
    HasItoDifferential.exists_isLocalMartingale_comp_time (ι := Unit) (X := pathAssets S₀ r σ B) h0
      (fun _ ↦ hBc) (fun _ T ↦ hasItoDifferential_pathAssets hB hBc T S₀ r σ)
      ((isOpen_lt continuous_const continuous_snd).preimage (by fun_prop))
      (hasC12OnReal_discounted_rpow r p) (ae_of_all _ fun ω t ↦ hpos t ω)
  refine ⟨M, hM, hMc, hM0, ?_⟩
  filter_upwards [hMe, hB.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω h hω t
  have hstart : pathAssets S₀ r σ B () 0 ω = S₀ := by simp [pathAssets, hω]
  rw [h t, hstart, mul_zero, Real.exp_zero, one_mul]
  congr 2
  refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
  have hs := hpos s ω
  have h1 : pathAssets S₀ r σ B () s ω ^ (p - 1) * pathAssets S₀ r σ B () s ω
      = pathAssets S₀ r σ B () s ω ^ p := by
    rw [← Real.rpow_add_one hs.ne', sub_add_cancel]
  have h2 : pathAssets S₀ r σ B () s ω ^ (p - 1 - 1) * pathAssets S₀ r σ B () s ω ^ 2
      = pathAssets S₀ r σ B () s ω ^ p := by
    rw [sq, ← mul_assoc, ← Real.rpow_add_one hs.ne', sub_add_cancel, h1]
  simp only [itoDriftND, Fintype.sum_unique, fundingRate]
  linear_combination Real.exp (-r * s) * p * r * h1
    + Real.exp (-r * s) * p * (p - 1) * σ ^ 2 / 2 * h2

/-- **The square of the stock pays `r + σ²`**: the case `p = 2` of `exists_isLocalMartingale_mark`,
under the same hypotheses. -/
theorem exists_isLocalMartingale_mark_sq (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hS₀ : 0 < S₀) (r σ : ℝ) :
    ∃ M : ℝ≥0 → Ω → ℝ, IsLocalMartingale M ℱ μ ∧ (∀ ω, Continuous fun t ↦ M t ω) ∧
      (∀ ω, M 0 ω = 0) ∧ ∀ᵐ ω ∂μ, ∀ t : ℝ≥0,
        Real.exp (-r * t) * pathAssets S₀ r σ B () t ω ^ 2 = S₀ ^ 2
          + driftPath (fun s ω ↦ (r + σ ^ 2)
              * (Real.exp (-r * s) * pathAssets S₀ r σ B () s ω ^ 2)) t ω
          + M t ω := by
  have h : fundingRate r σ 2 = r + σ ^ 2 := by rw [fundingRate]; ring
  simpa only [h, Real.rpow_two] using exists_isLocalMartingale_mark hB hBc h0 hS₀ r σ 2

end MathFinLib.Examples.PowerPerpetualFunding
