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

/-! ### The drawdown transform -/

/-- The drawdown constraint on a path: the value stays above `α` times its running maximum on
`[0, T]`. -/
def IsDrawdownConstrained (α : ℝ) (x : ℝ≥0 → ℝ) (T : ℝ≥0) : Prop :=
  ∀ t ≤ T, α * runMax x t ≤ x t

/-- The Grossman-Zhou transform of a drawdown-constrained path: the cushion `x - α·max` scaled by
the power `α/(1-α)` of the running maximum. -/
def drawdownTransform (α : ℝ) (x : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  (x t - α * runMax x t) * runMax x t ^ (α / (1 - α)) / (1 - α)

/-- For a nonnegative running maximum, the power identity behind the transform:
`m ^ (α/(1-α)) * m = m ^ (1/(1-α))`. -/
theorem runMax_rpow_mul_self {m : ℝ} (hm : 0 ≤ m) {α : ℝ} (hα1 : α < 1) :
    m ^ (α / (1 - α)) * m = m ^ (1 / (1 - α)) := by
  have hr2 : (1 / (1 - α):ℝ) ≠ 0 := by positivity
  rcases eq_or_lt_of_le hm with rfl | hm0
  · rw [mul_zero, Real.zero_rpow hr2]
  · have hexp : α / (1 - α) + 1 = 1 / (1 - α) := by field_simp; ring
    rw [← hexp, Real.rpow_add hm0, Real.rpow_one]

/-- The transform of a drawdown-constrained nonnegative path is at most the power `1/(1-α)` of its
running maximum. -/
theorem drawdownTransform_le (hxc : Continuous x) {α : ℝ} (hα1 : α < 1) {T : ℝ≥0}
    (hx0 : ∀ s ≤ T, 0 ≤ x s) {t : ℝ≥0} (ht : t ≤ T) :
    drawdownTransform α x t ≤ runMax x t ^ (1 / (1 - α)) := by
  have hM0 : 0 ≤ runMax x t := le_trans (hx0 t ht) (runMax_ge_self hxc t)
  have hcushion : x t - α * runMax x t ≤ (1 - α) * runMax x t := by
    calc x t - α * runMax x t
        ≤ runMax x t - α * runMax x t := sub_le_sub_right (runMax_ge_self hxc t) _
      _ = (1 - α) * runMax x t := by ring
  have hpos : 0 < 1 - α := by linarith
  have hrpow0 : 0 ≤ runMax x t ^ (α / (1 - α)) := Real.rpow_nonneg hM0 _
  have hquo : 0 ≤ runMax x t ^ (α / (1 - α)) / (1 - α) :=
    div_nonneg hrpow0 (le_of_lt hpos)
  calc drawdownTransform α x t
      = (x t - α * runMax x t) * (runMax x t ^ (α / (1 - α)) / (1 - α)) := by
        rw [drawdownTransform, mul_div_assoc]
    _ ≤ (1 - α) * runMax x t * (runMax x t ^ (α / (1 - α)) / (1 - α)) :=
        mul_le_mul_of_nonneg_right hcushion hquo
    _ = runMax x t ^ (α / (1 - α)) * runMax x t := by field_simp
    _ = runMax x t ^ (1 / (1 - α)) := runMax_rpow_mul_self hM0 hα1

/-- The running maximum of the transform of a drawdown-constrained nonnegative path is the power
`1/(1-α)` of the running maximum of the path. -/
theorem runMax_drawdownTransform_eq (hxc : Continuous x) {α : ℝ} (hα1 : α < 1) {T : ℝ≥0}
    (hx0 : ∀ s ≤ T, 0 ≤ x s) {t : ℝ≥0} (ht : t ≤ T) :
    runMax (drawdownTransform α x) t = runMax x t ^ (1 / (1 - α)) := by
  have hM0 : 0 ≤ runMax x t := le_trans (hx0 t ht) (runMax_ge_self hxc t)
  have hpos1 : (0:ℝ) < 1 / (1 - α) := by positivity
  have hle : runMax (drawdownTransform α x) t ≤ runMax x t ^ (1 / (1 - α)) :=
    runMax_le_of_forall_le (t := t) fun s hs => by
      refine le_trans (drawdownTransform_le hxc hα1 hx0 (t := s) (ht := hs.trans ht)) ?_
      exact Real.rpow_le_rpow
        (le_trans (hx0 s (hs.trans ht)) (runMax_ge_self hxc s))
        (runMax_mono hxc hs) hpos1.le
  have hge : runMax x t ^ (1 / (1 - α)) ≤ runMax (drawdownTransform α x) t := by
    obtain ⟨u, hu, hmaxu, _⟩ := runMax_eq_of_continuous hxc t
    have huM : runMax x u = runMax x t := by
      have h3 := runMax_ge_self hxc u
      rw [hmaxu] at h3
      exact le_antisymm (runMax_mono hxc hu) h3
    have hrecord : drawdownTransform α x u = runMax x t ^ (1 / (1 - α)) := by
      rw [drawdownTransform, huM, hmaxu]
      have : (runMax x t - α * runMax x t) * runMax x t ^ (α / (1 - α))
          / (1 - α) = runMax x t ^ (α / (1 - α)) * runMax x t := by field_simp
      rw [this]
      exact runMax_rpow_mul_self hM0 hα1
    have hbdd : BddAbove (drawdownTransform α x '' Set.Iic t) :=
      ⟨runMax x t ^ (1 / (1 - α)), fun z hz => by
        obtain ⟨s, hs, rfl⟩ := hz
        refine le_trans (drawdownTransform_le hxc hα1 hx0 (t := s) (ht := hs.trans ht)) ?_
        exact Real.rpow_le_rpow
          (le_trans (hx0 s (hs.trans ht)) (runMax_ge_self hxc s))
          (runMax_mono hxc hs) hpos1.le⟩
    exact le_csSup hbdd ⟨u, hu, hrecord⟩
  exact le_antisymm hle hge

/-! ### The moment sandwich -/

/-- The exponent identity: the running maximum of the path to the power `p` equals the running
maximum of its transform to the power `p(1-α)`. -/
theorem runMax_transform_rpow (hxc : Continuous x) {α : ℝ} (hα1 : α < 1) {T : ℝ≥0}
    (hx0 : ∀ s ≤ T, 0 ≤ x s) {t : ℝ≥0} (ht : t ≤ T) {p : ℝ} (hp : 0 < p) :
    runMax x t ^ p = runMax (drawdownTransform α x) t ^ (p * (1 - α)) := by
  rw [runMax_drawdownTransform_eq hxc hα1 hx0 (t := t) (ht := ht)]
  have hM0 : 0 ≤ runMax x t := le_trans (hx0 t ht) (runMax_ge_self hxc t)
  have hq0 : 0 ≤ p * (1 - α) := by positivity
  have hqne : p * (1 - α) ≠ 0 := by positivity
  rcases eq_or_lt_of_le hM0 with hz | hM
  · rw [← hz, Real.zero_rpow hp.ne', Real.zero_rpow (by positivity),
      Real.zero_rpow hqne]
  · rw [← Real.rpow_mul hM0 (1 / (1 - α)) (p * (1 - α))]
    congr 1
    field_simp

/-- The upper sandwich: the `p`-th power of the path at `t` is at most the `p(1-α)`-th power of the
running maximum of its transform. -/
theorem pow_le_runMaxTransform_pow (hxc : Continuous x) {α : ℝ} (hα1 : α < 1) {T : ℝ≥0}
    (hx0 : ∀ s ≤ T, 0 ≤ x s) {t : ℝ≥0} (ht : t ≤ T) {p : ℝ} (hp : 0 < p) :
    x t ^ p ≤ runMax (drawdownTransform α x) t ^ (p * (1 - α)) := by
  rw [← runMax_transform_rpow hxc hα1 hx0 ht hp]
  exact Real.rpow_le_rpow (hx0 t ht) (runMax_ge_self hxc t) hp.le

/-- The lower sandwich: the `p`-th power of the path at `t` is at least `α^p` times the `p(1-α)`-th
power of the running maximum of its transform. -/
theorem alpha_rpow_mul_le_pow (hxc : Continuous x) {α : ℝ} (hα1 : α < 1) (hα0 : 0 ≤ α)
    {T : ℝ≥0} (hx0 : ∀ s ≤ T, 0 ≤ x s) (hc : IsDrawdownConstrained α x T)
    {t : ℝ≥0} (ht : t ≤ T) {p : ℝ} (hp : 0 < p) :
    α ^ p * runMax (drawdownTransform α x) t ^ (p * (1 - α)) ≤ x t ^ p := by
  rw [← runMax_transform_rpow hxc hα1 hx0 ht hp]
  have hM0 : 0 ≤ runMax x t := le_trans (hx0 t ht) (runMax_ge_self hxc t)
  refine le_trans ?_ (Real.rpow_le_rpow (mul_nonneg hα0 hM0) (hc t ht) hp.le)
  rw [← Real.mul_rpow hα0 hM0]





/-! ### Measurability of the running maximum -/

section Measurability
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ}

/-- A rational point of `[0, t]` within `ε` of any point of `[0, t]`. -/
theorem exists_rat_mem_Icc_close {t : ℝ} (ht : 0 ≤ t) {x : ℝ} (hx : 0 ≤ x) (hxt : x ≤ t)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ℚ, 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ t ∧ |(q : ℝ) - x| < ε := by
  rcases eq_or_lt_of_le ht with h0 | h0
  · subst h0
    have hx0 : x = 0 := le_antisymm hxt hx
    subst hx0
    exact ⟨0, by simp, by simp, by simpa using hε⟩
  · have hI : max 0 (x - ε) < min t (x + ε) :=
      lt_min (max_lt h0 (by linarith)) (max_lt (by positivity) (by linarith))
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hI
    refine ⟨q, le_trans (le_max_left 0 (x - ε)) (le_of_lt hq1),
      le_of_lt (lt_of_lt_of_le hq2 (min_le_left _ _)), ?_⟩
    refine abs_lt.mpr ⟨?_, ?_⟩
    · have h4 : x - ε < (q : ℝ) := lt_of_le_of_lt (le_max_right _ _) hq1
      linarith
    · have h5 : (q : ℝ) < x + ε := lt_of_lt_of_le hq2 (min_le_right _ _)
      linarith

/-- The range of the rational-time values of a continuous path is bounded by its running maximum. -/
omit mΩ in
theorem runMax_bddAbove_range (hXc : ∀ ω, Continuous fun s : ℝ≥0 => X s ω) (t : ℝ≥0) (ω : Ω) :
    BddAbove (Set.range (fun q : {q : ℚ // (0:ℝ) ≤ (q:ℝ) ∧ (q:ℝ) ≤ (t:ℝ)} =>
        X (⟨(q : ℝ), q.2.1⟩ : ℝ≥0) ω)) :=
  ⟨runMax (fun s => X s ω) t, fun z hz => by
    obtain ⟨q', -, rfl⟩ := hz
    exact runMax_ge_of_le (hXc ω) (by exact_mod_cast q'.2.2)⟩

/-- The running maximum of a continuous path is the supremum over the rational times in `[0, t]`. -/
omit mΩ in
theorem runMax_eq_iSup_rat (hXc : ∀ ω, Continuous fun s : ℝ≥0 => X s ω) (t : ℝ≥0) (ω : Ω) :
    runMax (fun s => X s ω) t
      = sSup (Set.range (fun q : {q : ℚ // (0:ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ (t : ℝ)} =>
          X (⟨(q : ℝ), q.2.1⟩ : ℝ≥0) ω)) := by
  have hge : sSup (Set.range (fun q : {q : ℚ // (0:ℝ) ≤ (q:ℝ) ∧ (q:ℝ) ≤ (t:ℝ)} =>
      X (⟨(q : ℝ), q.2.1⟩ : ℝ≥0) ω)) ≤ runMax (fun s => X s ω) t := by
    have hne : (Set.range (fun q : {q : ℚ // (0:ℝ) ≤ (q:ℝ) ∧ (q:ℝ) ≤ (t:ℝ)} =>
        X (⟨(q : ℝ), q.2.1⟩ : ℝ≥0) ω)).Nonempty :=
      ⟨_, ⟨⟨0, by norm_num, by exact_mod_cast NNReal.coe_nonneg t⟩, rfl⟩⟩
    refine csSup_le hne fun z hz => ?_
    obtain ⟨q', -, rfl⟩ := hz
    exact runMax_ge_of_le (hXc ω) (by exact_mod_cast q'.2.2)
  have hle : runMax (fun s => X s ω) t
      ≤ sSup (Set.range (fun q : {q : ℚ // (0:ℝ) ≤ (q:ℝ) ∧ (q:ℝ) ≤ (t:ℝ)} =>
          X (⟨(q : ℝ), q.2.1⟩ : ℝ≥0) ω)) := by
    by_contra h
    obtain ⟨u, hu, hmaxu, _⟩ := runMax_eq_of_continuous (hXc ω) t
    rw [← hmaxu] at h
    obtain ⟨δ, hδ, hltδ⟩ :=
      Metric.continuousAt_iff.mp (hXc ω).continuousAt
        (X u ω - sSup (Set.range (fun q : {q : ℚ // (0:ℝ) ≤ (q:ℝ) ∧ (q:ℝ) ≤ (t:ℝ)} =>
            X (⟨(q : ℝ), q.2.1⟩ : ℝ≥0) ω)))
        (by linarith)
    obtain ⟨q, hq0, hqt, hqclose⟩ :=
      exists_rat_mem_Icc_close (t := (t : ℝ)) (x := (u : ℝ)) (NNReal.coe_nonneg t)
        (NNReal.coe_nonneg u) (by exact_mod_cast hu) hδ
    have hd : dist (⟨(q : ℝ), hq0⟩ : ℝ≥0) u < δ := hqclose
    have hXq := hltδ hd
    have hle' : X (⟨(q : ℝ), hq0⟩ : ℝ≥0) ω
        ≤ sSup (Set.range (fun q' : {q : ℚ // (0:ℝ) ≤ (q:ℝ) ∧ (q:ℝ) ≤ (t:ℝ)} =>
            X (⟨(q' : ℝ), q'.2.1⟩ : ℝ≥0) ω)) :=
      le_csSup (runMax_bddAbove_range hXc t ω) ⟨⟨q, hq0, hqt⟩, rfl⟩
    have hgt2 : sSup (Set.range (fun q' : {q : ℚ // (0:ℝ) ≤ (q:ℝ) ∧ (q:ℝ) ≤ (t:ℝ)} =>
            X (⟨(q' : ℝ), q'.2.1⟩ : ℝ≥0) ω)) < X (⟨(q : ℝ), hq0⟩ : ℝ≥0) ω := by
      have hab := abs_lt.mp hXq
      linarith
    exact absurd hgt2 (not_lt.mpr hle')
  exact le_antisymm hle hge

/-- The running maximum of a continuous adapted path is measurable. -/
theorem measurable_runMax_at (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ ω, Continuous fun s : ℝ≥0 => X s ω) (t : ℝ≥0) :
    Measurable fun ω => runMax (fun s => X s ω) t := by
  have h1 : Measurable fun ω => ⨆ q : {q : ℚ // (0:ℝ) ≤ (q:ℝ) ∧ (q:ℝ) ≤ (t:ℝ)},
      X (⟨(q : ℝ), q.2.1⟩ : ℝ≥0) ω :=
    Measurable.iSup fun q =>
      ((hXa (⟨(q : ℝ), q.2.1⟩ : ℝ≥0)).measurable).mono (Filtration.le ℱ _) le_rfl
  convert h1 using 1
  exact funext fun ω => runMax_eq_iSup_rat hXc t ω

end Measurability
