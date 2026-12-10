/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFin.Init
public import BrownianMotion.StochasticIntegral.LocalMartingale
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# A non-negative local martingale is a supermartingale

The conditional-Fatou engine: a non-negative local martingale is a supermartingale, and so is a
local martingale bounded below by a constant. A stochastic integral against a price that is a
local martingale is itself a local martingale, so this is the fact that makes the discounted
wealth of a strategy whose losses are bounded lose expectation: no admissible trading scheme can
produce a strictly positive expected gain out of a martingale price. The proof is localization
plus conditional Fatou and nothing more: the stopped processes are true martingales, the tail
infima of their values form an increasing sequence of integrable functions converging to the
process value, conditional monotone convergence lifts the martingale identity to the limit, and
the equality survives as an inequality.

Conditional monotone convergence is proved here in the real-valued form the engine needs;
conditional expectation is Mathlib's `μ[f | m]`, which is junk (`0`) away from integrability, so
every lemma states the integrability it consumes.

## Main results

* `condExp_tendsto_of_monotone`: conditional monotone convergence for real conditional
  expectations (the convergence step of the engine).
* `isLocalMartingale_const_add`: a local martingale shifted by a constant stays a local
  martingale (the shift step of the admissibility argument).
* `nonneg_localMartingale_supermartingale`: a non-negative local martingale that is adapted and
  integrable at each time is a supermartingale.
* `boundedBelow_localMartingale_supermartingale`: a local martingale that is adapted, integrable
  at each time, and bounded below by a constant `-a` (no sign constraint on `a`), is a
  supermartingale. This is the
  process-level content of the admissibility argument: shifting the wealth up by `a` makes it
  non-negative without changing the local martingale property, and shifting back down turns the
  resulting supermartingale back into one.

## References

* [F. Bagaria, *Fixed Income Derivative Pricing*][BagariaFIDP], Lemma 1.16, Definition 4.7,
  Lemma 4.8
* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  1.5

## Tags

local martingale, supermartingale, conditional Fatou, conditional monotone convergence,
admissibility, localization, MSC 60G44, MSC 60G48
-/

@[expose] public section

namespace MathFin

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ} {m : MeasurableSpace Ω}

/-- **Conditional monotone convergence** (real-valued form): if `Z n` is an almost-surely
monotone sequence of integrable functions increasing almost surely to the integrable `Zf`, then
`P[Z n | m]` converges almost surely to `P[Zf | m]`. Proof: the residual `w n = P[Zf | m] −
P[Z n | m]` is a non-negative, almost-surely decreasing sequence of `m`-measurable integrable
functions; its pointwise infimum `L` is `m`-measurable, non-negative, satisfies `∫ L ≤ ∫ w n`
for every `n`, and `∫ w n = ∫ Zf − ∫ Z n → 0`; so `L =ᵐ 0`, and an almost-surely decreasing
sequence with zero infimum tends to zero. -/

theorem condExp_tendsto_of_monotone (hm : m ≤ mΩ) {Z : ℕ → Ω → ℝ} {Zf : Ω → ℝ}
    (hZ : ∀ n, Integrable (Z n) P) (hZf : Integrable Zf P)
    (hmono : ∀ᵐ ω ∂P, Monotone fun n ↦ Z n ω)
    (htend : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Z n ω) atTop (𝓝 (Zf ω))) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ P[Z n | m] ω) atTop (𝓝 (P[Zf | m] ω)) := by
  borelize ℝ
  -- each `Z n` is almost surely at most `Zf`
  have hZle : ∀ n, Z n ≤ᵐ[P] Zf := by
    intro n
    filter_upwards [hmono, htend] with ω hmono htend
    have hb : ∀ᶠ k in atTop, Z n ω ≤ Z k ω := by
      filter_upwards [Filter.eventually_ge_atTop n] with k hk
      exact hmono hk
    exact ge_of_tendsto htend hb
  -- the residual between the conditional expectations
  set w : ℕ → Ω → ℝ := fun n ↦ P[Zf | m] - P[Z n | m] with hw
  have hwint : ∀ n, Integrable (w n) P := fun n ↦ integrable_condExp.sub integrable_condExp
  have hwnn : ∀ n, 0 ≤ᵐ[P] w n := by
    intro n
    filter_upwards [condExp_mono (hZ n) hZf (hZle n)] with ω hle
    exact sub_nonneg.mpr hle
  have hwantiPt : ∀ n k, n ≤ k → ∀ᵐ ω ∂P, w k ω ≤ w n ω := by
    intro n k hnk
    filter_upwards [hmono, condExp_mono (hZ n) (hZ k) (hmono.mono fun ω hω => hω hnk)]
      with ω hmonoω hstepω
    simp only [hw]
    exact sub_le_sub_left hstepω _
  -- the integrals of `w n` decrease to `0`
  have hsf : SigmaFinite (P.trim hm) := (isFiniteMeasure_trim hm).toSigmaFinite
  have hwint_eq : ∀ n, ∫ ω, w n ω ∂P = ∫ ω, Zf ω ∂P - ∫ ω, Z n ω ∂P := by
    intro n
    simp only [hw, Pi.sub_apply]
    rw [integral_sub integrable_condExp integrable_condExp,
      integral_condExp hm, integral_condExp hm]
  have hZint : Tendsto (fun n ↦ ∫ ω, Z n ω ∂P) atTop (𝓝 (∫ ω, Zf ω ∂P)) :=
    integral_tendsto_of_tendsto_of_monotone hZ hZf hmono htend
  have hwzero : Tendsto (fun n ↦ ∫ ω, w n ω ∂P) atTop (𝓝 0) := by
    refine Tendsto.congr' (Filter.Eventually.of_forall fun n => (hwint_eq n).symm) ?_
    simpa using hZint.const_sub (∫ ω, Zf ω ∂P)
  -- the pointwise infimum of `w n` has integral `0`, hence vanishes almost surely
  set L : Ω → ℝ := fun ω ↦ ⨅ n, w n ω with hLdef
  have hwsm : ∀ n, StronglyMeasurable[m] (w n) := fun n ↦
    stronglyMeasurable_condExp.sub stronglyMeasurable_condExp
  have hLsm : StronglyMeasurable[m] L :=
    (Measurable.iInf fun n => (hwsm n).measurable).stronglyMeasurable
  have hLnn : 0 ≤ᵐ[P] L := by
    filter_upwards [ae_all_iff.2 fun n => hwnn n] with ω hω
    exact Real.iInf_nonneg fun n => hω n
  have hLle : ∀ n, L ≤ᵐ[P] w n := by
    intro n
    filter_upwards [ae_all_iff.2 fun k => hwnn k] with ω hω
    exact ciInf_le ⟨0, fun b ⟨k, hb⟩ => by rw [← hb]; exact hω k⟩ n
  have hLint : Integrable L P :=
    Integrable.mono' (hwint 0) ((hLsm.mono hm).aestronglyMeasurable) <| by
      filter_upwards [hLnn, hLle 0] with ω h1 h2
      simp only [Real.norm_eq_abs, abs_of_nonneg h1]
      exact h2
  have hLae : L =ᵐ[P] 0 := by
    rw [← integral_eq_zero_iff_of_nonneg_ae hLnn hLint]
    refine le_antisymm ?_ (integral_nonneg_of_ae hLnn)
    refine ge_of_tendsto hwzero (Filter.Eventually.of_forall fun n => ?_)
    have hmono := setIntegral_mono_ae (μ := P) (s := (Set.univ : Set Ω))
      hLint.integrableOn (hwint n).integrableOn (hLle n)
    rw [setIntegral_univ, setIntegral_univ] at hmono
    exact hmono
  -- an almost surely decreasing sequence with zero infimum tends to zero
  have hwantiPtω : ∀ᵐ ω ∂P, ∀ n k, n ≤ k → w k ω ≤ w n ω := by
    refine ae_all_iff.2 fun n => ae_all_iff.2 fun k => ?_
    by_cases hnk : n ≤ k
    · filter_upwards [hmono, condExp_mono (hZ n) (hZ k) (hmono.mono fun ω hω => hω hnk)]
        with ω hmonoω hstepω
      simp only [hw]
      exact fun _ => sub_le_sub_left hstepω _
    · exact Filter.Eventually.of_forall fun ω h => absurd h hnk
  have hwnTend : ∀ᵐ ω ∂P, Tendsto (fun n ↦ w n ω) atTop (𝓝 0) := by
    filter_upwards [hLae, hwantiPtω, ae_all_iff.2 fun n => hwnn n] with ω hL hanti hnn
    have hwt : Tendsto (fun n ↦ w n ω) atTop (𝓝 (L ω)) :=
      have hbdd : ∀ f : ℕ → ℝ, (∀ k, 0 ≤ f k) → BddBelow (range f) :=
        fun f h => ⟨0, fun b ⟨k, hb⟩ => by rw [← hb]; exact h k⟩
      tendsto_atTop_ciInf (fun n k hnk => hanti n k hnk)
        (hbdd _ fun k => hnn k)
    rwa [hL] at hwt
  filter_upwards [hwnTend] with ω hwn
  have hsub : Tendsto (fun n ↦ P[Zf | m] ω - w n ω) atTop (𝓝 (P[Zf | m] ω)) := by
    simpa using hwn.const_sub (P[Zf | m] ω)
  exact Tendsto.congr' (Filter.Eventually.of_forall fun n => by simp [hw, sub_sub_cancel]) hsub

/-- A local martingale shifted by a constant stays a local martingale: along the same
localizing sequence, the shifted stopped process is the stopped process plus the stopped
constant, and both summands are martingales; the stopped constant is a martingale because its
indicator set is measurable at every time, and the shifted stopped path is càdlàg as the sum of
a càdlàg path and a time-constant one. -/
theorem isLocalMartingale_const_add (hX : IsLocalMartingale X 𝓕 P) (a : ℝ) :
    IsLocalMartingale (fun t ω ↦ X t ω + a) 𝓕 P := by
  obtain ⟨τ, hτseq, hloc⟩ := hX
  refine ⟨τ, hτseq, fun n ↦ ⟨?_, fun ω ↦ ?_⟩⟩
  · -- the martingale property along the same sequence
    have hc : Martingale (stoppedProcess (fun i ↦ {ω | ⊥ < τ n ω}.indicator (fun x => a)) (τ n))
        𝓕 P :=
      (martingale_const 𝓕 P a).stoppedProcess_indicator
        (fun ω ↦ continuous_const.isRightContinuous) (hτseq.isStoppingTime n)
    have hfun : stoppedProcess (fun i ↦ {ω | ⊥ < τ n ω}.indicator ((fun s ω' ↦ X s ω' + a) i)) (τ n)
        = stoppedProcess (fun i ↦ {ω | ⊥ < τ n ω}.indicator (X i)) (τ n)
          + stoppedProcess (fun i ↦ {ω | ⊥ < τ n ω}.indicator (fun x => a)) (τ n) := by
      funext t ω'
      simp only [stoppedProcess, Pi.add_apply]
      by_cases hω' : ω' ∈ {ω | ⊥ < τ n ω}
      · rw [Set.indicator_of_mem hω', Set.indicator_of_mem hω', Set.indicator_of_mem hω']
      · rw [Set.indicator_of_notMem hω', Set.indicator_of_notMem hω',
          Set.indicator_of_notMem hω']; simp
    rw [hfun]
    exact (hloc n).1.add hc
  · -- càdlàg: the shifted stopped path is the stopped path plus a time-constant
    have hconst : (fun t ↦ stoppedProcess (fun i ↦ {ω | ⊥ < τ n ω}.indicator (fun x => a))
          (τ n) t ω) = fun _ ↦ {ω | ⊥ < τ n ω}.indicator (fun _ => a) ω := by
      funext t
      simp only [stoppedProcess, Set.indicator_apply]
    have hpath : ∀ t,
        stoppedProcess (fun i ↦ {ω | ⊥ < τ n ω}.indicator ((fun s ω' ↦ X s ω' + a) i)) (τ n) t ω
          = stoppedProcess (fun i ↦ {ω | ⊥ < τ n ω}.indicator (X i)) (τ n) t ω
            + stoppedProcess (fun i ↦ {ω | ⊥ < τ n ω}.indicator (fun x => a)) (τ n) t ω := by
      intro t
      simp only [stoppedProcess]
      by_cases hω' : ω ∈ {ω | ⊥ < τ n ω}
      · rw [Set.indicator_of_mem hω', Set.indicator_of_mem hω', Set.indicator_of_mem hω']
      · rw [Set.indicator_of_notMem hω', Set.indicator_of_notMem hω',
          Set.indicator_of_notMem hω']; simp
    rw [funext hpath]
    exact ((hloc n).2 ω).add (by rw [hconst]; exact IsCadlag.const (c := _))

/-- **A non-negative local martingale is a supermartingale.** Along the localizing sequence the
stopped processes are martingales; the tail infima `Z n = ⨅_{k ≥ n} Y k j` of their values at
`j` are integrable (dominated by `Y n j`), increasing, and converge to `X j`; conditional
monotone convergence lifts the martingale identity to `P[X j | 𝓕 i]`, and the pointwise
inequality `Z n ≤ Y n j` survives as `P[X j | 𝓕 i] ≤ᵐ X i`. This is the lemma behind the
admissibility argument: a wealth bounded below by a constant, shifted up by that constant, is
such a process. -/
theorem nonneg_localMartingale_supermartingale (hX : IsLocalMartingale X 𝓕 P)
    (hadapt : StronglyAdapted 𝓕 X) (hint : ∀ t, Integrable (X t) P)
    (hnn : ∀ t ω, 0 ≤ X t ω) : Supermartingale X 𝓕 P := by
  borelize ℝ
  refine ⟨hadapt, fun i j hij => ?_, hint⟩
  obtain ⟨τ, hτseq, hloc⟩ := hX
  set Y : ℕ → ℝ≥0 → Ω → ℝ :=
    fun n => stoppedProcess (fun t => {ω | ⊥ < τ n ω}.indicator (X t)) (τ n) with hYdef
  have hYm : ∀ n, Martingale (Y n) 𝓕 P := fun n => (hloc n).1
  -- the stopped values converge to the process value at every fixed time
  have hlim : ∀ t, ∀ᵐ ω ∂P, Tendsto (fun n => Y n t ω) atTop (𝓝 (X t ω)) := by
    intro t
    filter_upwards [hτseq.tendsto_top] with ω hω
    have hlarge : ∀ᶠ n in atTop, ((t+1 : ℝ≥0) : WithTop ℝ≥0) < τ n ω :=
      hω.eventually (Ioi_mem_nhds (WithTop.coe_lt_top (t+1)))
    have heq : (fun n => Y n t ω) =ᶠ[atTop] (fun _ => X t ω) := by
      filter_upwards [hlarge] with n hn
      have hle : (t : WithTop ℝ≥0) ≤ τ n ω :=
        (show (t : WithTop ℝ≥0) ≤ (t+1 : ℝ≥0) by
          exact_mod_cast le_add_of_nonneg_right zero_le).trans hn.le
      have hpos : (⊥ : WithTop ℝ≥0) < τ n ω :=
        (show (⊥ : WithTop ℝ≥0) < (t+1 : ℝ≥0) by
          change (0 : WithTop ℝ≥0) < _
          exact_mod_cast (show (0 : ℝ≥0) < t+1 by positivity)).trans hn
      exact (stoppedProcess_eq_of_le hle).trans
        (indicator_of_mem (show ω ∈ {ω | ⊥ < τ n ω} from hpos) _)
    exact tendsto_const_nhds.congr' heq.symm
  -- the stopped values are non-negative
  have hYnn : ∀ (n t) ω, 0 ≤ Y n t ω := by
    intro n t ω
    simp only [hYdef, stoppedProcess, Set.indicator_apply]
    split_ifs with h
    · exact hnn _ _
    · exact le_refl 0
  -- tail infima of the stopped values at time `j`
  set Z : ℕ → Ω → ℝ := fun n ω => ⨅ k : ℕ, Y (k + n) j ω with hZdef
  have hZmeas : ∀ n, Measurable (Z n) := by
    intro n
    simp only [hZdef]
    exact Measurable.iInf
      fun k => (((hYm (k + n)).stronglyAdapted j).mono (𝓕.le j)).measurable
  have hZnn : ∀ n, 0 ≤ᵐ[P] Z n := by
    intro n
    filter_upwards with ω
    exact le_ciInf fun k => hYnn (k + n) j ω
  have hZle : ∀ n ω, Z n ω ≤ Y n j ω := by
    intro n ω
    simp only [hZdef]
    have hbdd : ∀ f : ℕ → ℝ, (∀ k, 0 ≤ f k) → BddBelow (range f) :=
      fun f h => ⟨0, fun b ⟨k, hb⟩ => by rw [← hb]; exact h k⟩
    simpa using ciInf_le (hbdd _ fun k => hYnn (k + n) j ω) 0
  have hZint : ∀ n, Integrable (Z n) P := by
    intro n
    refine Integrable.mono' ((hYm n).integrable j) (hZmeas n).aestronglyMeasurable ?_
    filter_upwards [hZnn n] with ω h1
    have h2 := hZle n ω
    simp only [Real.norm_eq_abs, abs_of_nonneg h1]
    exact h2
  have hZmono : ∀ᵐ ω ∂P, Monotone fun n ↦ Z n ω := by
    refine Filter.Eventually.of_forall fun ω => ?_
    intro n k hnk
    simp only [hZdef]
    exact le_ciInf fun l =>
      (by
        have hbdd : ∀ f : ℕ → ℝ, (∀ k, 0 ≤ f k) → BddBelow (range f) :=
          fun f h => ⟨0, fun b ⟨k, hb⟩ => by rw [← hb]; exact h k⟩
        rw [show l + k = l + (k - n) + n from by omega]
        exact ciInf_le (hbdd _ fun i => hYnn (i + n) j ω) (l + (k - n)))
  have hZtend : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Z n ω) atTop (𝓝 (X j ω)) := by
    filter_upwards [hlim j] with ω hlimω
    refine Metric.tendsto_atTop.mpr fun ε ε0 => ?_
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlimω (ε / 2) (by linarith)
    refine ⟨N, fun n hn => ?_⟩
    have hyn := hN n hn
    rw [Real.dist_eq, abs_lt] at hyn
    have hub : Z n ω ≤ X j ω + ε / 2 := le_trans (hZle n ω) (by linarith)
    have hlo : X j ω - ε / 2 ≤ Z n ω := by
      refine le_ciInf fun l => ?_
      have hyl := hN (l + n) (by omega)
      rw [Real.dist_eq, abs_lt] at hyl
      linarith
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hpt := condExp_tendsto_of_monotone (𝓕.le i) hZint (hint j) hZmono hZtend
  have hident : ∀ᵐ ω ∂P, ∀ n, P[Y n j | 𝓕 i] ω = Y n i ω :=
    ae_all_iff.2 fun n => (hYm n).2 i j hij
  have hcle : ∀ᵐ ω ∂P, ∀ n, P[Z n | 𝓕 i] ω ≤ P[Y n j | 𝓕 i] ω := by
    refine ae_all_iff.2 fun n => ?_
    refine condExp_mono (hZint n) ((hYm n).integrable j) ?_
    filter_upwards with ω
    exact hZle n ω
  filter_upwards [hpt, hlim i, hcle, hident] with ω hc hlimω hcleω hidentω
  refine le_of_tendsto_of_tendsto hc
    ((tendsto_congr fun n => (hidentω n).symm).mp hlimω)
    (Filter.Eventually.of_forall fun n => hcleω n)

/-- **A local martingale bounded below by a constant is a supermartingale.** Shifting the process
up by the bound makes it non-negative without leaving the class of local martingales
(`isLocalMartingale_const_add`), the engine applies to the shift, and the constant is a
martingale whose subtraction leaves a supermartingale. -/
theorem boundedBelow_localMartingale_supermartingale (hX : IsLocalMartingale X 𝓕 P)
    (hadapt : StronglyAdapted 𝓕 X) (hint : ∀ t, Integrable (X t) P)
    {a : ℝ} (hbound : ∀ t ω, -a ≤ X t ω) : Supermartingale X 𝓕 P := by
  have hXa : IsLocalMartingale (fun t ω ↦ X t ω + a) 𝓕 P := isLocalMartingale_const_add hX a
  have hada : StronglyAdapted 𝓕 (fun t ω ↦ X t ω + a) := fun t =>
    (hadapt t).add stronglyMeasurable_const
  have hina : ∀ t, Integrable ((fun t ω ↦ X t ω + a) t) P := fun t =>
    (hint t).add (integrable_const a)
  have hs : Supermartingale (fun t ω ↦ X t ω + a) 𝓕 P :=
    nonneg_localMartingale_supermartingale hXa hada hina fun t ω => by
      have := hbound t ω; linarith
  refine Supermartingale.congr
    (Supermartingale.add_martingale hs (martingale_const 𝓕 P (-a))) hadapt (fun t => ?_)
  refine Filter.Eventually.of_forall fun ω => ?_
  simp only [Pi.add_apply]
  ring

end MathFin
