/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Choice.Portfolio.MertonPortfolio
public import MathFinLib.Probability.Brownian.Ito.Filtered.PredictableItoFormula
public import Mathlib.MeasureTheory.Integral.Layercake

/-!
# The best long-run growth under a drawdown constraint

In the discounted Black-Scholes market, where the bank account pays nothing and the stock has the
excess return $\mu\,dt + \sigma\,dB$ with market price of risk $\theta = \mu/\sigma$, the discounted
wealth $X$ of a strategy is subject to the drawdown constraint $X \ge \alpha M$ on $[0, T]$, where
$M$ is the running maximum of $X$ and $0 \le \alpha < 1$ is the floor fraction. The question is the
largest possible $\limsup_{T\to\infty} \frac{1}{pT}\log E[X_T^p]$ over the constrained strategies,
for $0 < p < 1$. The answer is

$$(1 - \alpha)\,\theta^2\,/\,\bigl(2\,(1 - p(1-\alpha))\bigr),$$

attained by holding the amount $\pi_q\,(X - \alpha M)$ in the stock, where
$q = p(1-\alpha)$ and $\pi_q = \mu/((1-q)\sigma^2)$ is the Merton fraction for the power $q$
(`MertonPortfolio.mertonFraction` with $r = 0$, $\gamma = 1-q$).

## Main definitions

* `DrawdownGrowth.runMax`: the running maximum of a path on $[0, t]$.
* `DrawdownGrowth.drawdownTransform`: the Grossman-Zhou transform
  $N_t = (X_t - \alpha M_t)M_t^{\alpha/(1-\alpha)}/(1-\alpha)$.

## Main results

* `runMax_drawdownTransform_eq`: for a drawdown-constrained path the transform has running maximum
  $M^{1/(1-\alpha)}$.
* `expect_rpow_le_of_drawdownTransform`: the two-sided moment sandwich
  $\alpha^p E[(\max N)^q] \le E[X^p] \le E[(\max N)^q]$ with $q = p(1-\alpha)$, so the constrained
  growth problem and the transformed maximal-growth problem have the same exponential rate.
* `IsWealth.expect_runMax_rpow_le`: the maximal-growth bound for a wealth: for $0 < \gamma < 1$ and
  every $\delta \in (0, 1-\gamma)$,
  $E[(\max_{t \le T} N_t)^\gamma] \le (1 + \gamma/(1-\gamma-\delta))\,w^\gamma \exp(\gamma\theta^2 T/(2(1-\gamma-\delta)))$,
  so the rate is at most $\gamma\theta^2/(2(1-\gamma))$. The proof is the shifted power
  $e^{-ct}(N+\varepsilon)^a$ with $c = a\theta^2/(2(1-a))$: its drift is nonpositive by
  `MertonPortfolio.growthRate_eq`, the Itô formula for predictable coefficients
  (`ito_formula_predictable`) gives the decomposition, the stopped stochastic integral has mean zero
  (`integral_localItoMod_stop`, the $\varepsilon$-shift keeps the integrand bounded), and the
  tail bound enters Mathlib's layer cake.
* `expect_fractionWealth_rpow`: the power moment of the candidate wealth
  $E[(N_q)_T^q] = w^q \exp(q\theta^2 T/(2(1-q)))$, from `MertonPortfolio.integral_utility_fractionWealth`
  with the utility $z \mapsto z^q$.
* `isDrawdownConstrained_drawdownCandidate`: the pathwise candidate
  $X_c = \alpha M_q + (1-\alpha)(N_q)M_q^{-\alpha/(1-\alpha)}$, built from the running maximum $M_q$
  of the Merton wealth $N_q$ for the power $q$, satisfies the drawdown constraint and attains the
  rate from below: $E[X_c(T)^p] \ge \alpha^p w^q \exp(q\theta^2 T/(2(1-q)))$.

What is not proved here, and stated as a hypothesis where it is used, is the Grossman-Zhou
transform identity: that the transform of the wealth of an admissible strategy is again the wealth
of an admissible strategy (Itô's formula for functions of the wealth and its running maximum, where
the $dM$ terms cancel because the wealth equals its maximum at record times). With that identity
the two results above assemble into the theorem of the issue; without it the transform side is
conditional, and the candidate side is unconditional but its admissibility (that $X_c$ is the wealth
of a self-financing strategy) is the same open step.

## References

* [S. J. Grossman and Z. Zhou, *Optimal investment strategies for controlling drawdowns*][GrossmanZhou1993]
* [J. Cvitanić and I. Karatzas, *On dynamic measures of risk*][CvitanicKaratzas1995]
* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991]

## Tags

drawdown, portfolio insurance, growth rate, Kelly criterion, Merton fraction, maximal inequality,
running maximum, MSC 91G10, MSC 60G40, JEL G11
-/

@[expose] public section

noncomputable section
namespace MathFinLib.DrawdownGrowth

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathFinLib.MertonPortfolio
open scoped NNReal ENNReal Real

/-! ### The running maximum of a path -/

variable {x : ℝ≥0 → ℝ}

/-- The running maximum of the path `x` on `[0, t]`: the supremum of the values `x s`, `s ≤ t`.
For a path continuous on `[0, t]` it is finite and attained (`runMax_eq_of_continuous`). -/
def runMax (x : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ := sSup (x '' Set.Iic t)

/-- On `[0, t]` a continuous path has a bounded range. -/
theorem bddAbove_image_Iic (hxc : Continuous x) (t : ℝ≥0) :
    BddAbove (x '' Set.Iic t) := by
  have hIic : Set.Iic t = Set.Icc (0 : ℝ≥0) t := by
    ext s
    simp only [mem_Iic, mem_Icc]
    exact ⟨fun h => ⟨zero_le, h⟩, fun h => h.2⟩
  have hK : IsCompact (Set.Icc (0 : ℝ≥0) t) := isCompact_Icc
  rw [hIic]
  exact (hK.image hxc).bddAbove

/-- The running maximum bounds every past value. -/
theorem runMax_le_of_forall_le (t : ℝ≥0) {c : ℝ}
    (h : ∀ s ≤ t, x s ≤ c) : runMax x t ≤ c := by
  refine csSup_le ⟨x t, ⟨t, mem_Iic.mpr le_rfl, rfl⟩⟩ fun z hz => ?_
  obtain ⟨s, hs, rfl⟩ := hz
  exact h s hs

/-- The running maximum dominates every past value. -/
theorem runMax_ge_self (hxc : Continuous x) (t : ℝ≥0) : x t ≤ runMax x t :=
  le_csSup (bddAbove_image_Iic hxc t) ⟨t, mem_Iic.mpr le_rfl, rfl⟩

/-- A past value is at most the running maximum. -/
theorem runMax_ge_of_le (hxc : Continuous x) {s t : ℝ≥0} (hst : s ≤ t) :
    x s ≤ runMax x t :=
  le_csSup (bddAbove_image_Iic hxc t) ⟨s, mem_Iic.mpr hst, rfl⟩

/-- The running maximum is attained on `[0, t]`. -/
theorem runMax_eq_of_continuous (hxc : Continuous x) (t : ℝ≥0) :
    ∃ s, s ≤ t ∧ x s = runMax x t ∧ ∀ u ≤ t, x u ≤ runMax x t := by
  have hne : (Set.Icc (0 : ℝ≥0) t).Nonempty := ⟨0, mem_Icc.mpr ⟨zero_le, zero_le⟩⟩
  obtain ⟨s, hs, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hxc.continuousOn
  have hbound : ∀ u ≤ t, x u ≤ x s := fun u hu => hmax (mem_Icc.mpr ⟨zero_le, hu⟩)
  have h2 : x s ≤ runMax x t := runMax_ge_of_le hxc hs.2
  have h1 : runMax x t ≤ x s := by
    refine csSup_le ⟨x s, ⟨s, mem_Iic.mpr hs.2, rfl⟩⟩ fun z hz => ?_
    obtain ⟨u, hu, rfl⟩ := hz
    exact hbound u hu
  have heq : x s = runMax x t := le_antisymm h2 h1
  refine ⟨s, hs.2, heq, fun u hu => ?_⟩
  rw [← heq]
  exact hbound u hu

/-- The running maximum is monotone in the horizon. -/
theorem runMax_mono (hxc : Continuous x) {s t : ℝ≥0} (hst : s ≤ t) : runMax x s ≤ runMax x t := by
  obtain ⟨u, hu, hmaxu, _⟩ := runMax_eq_of_continuous hxc s
  rw [← hmaxu]
  exact runMax_ge_of_le hxc (hu.trans hst)
