/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Probability.Brownian.ExitInterval
public import MathFinLib.Probability.Martingales.OptionalStopping
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# A strategy that surely wins one, and why no credit line covers it

Let `W` be a Brownian motion and `τ₁` the first time it reaches `1`. The stopped process
`W_{t ∧ τ₁}` keeps the zero mean at every finite time and ends at `1` almost surely, so it is not
uniformly integrable: optional stopping would force its mean to be both `0` and `1`.

The lowest value before the win has the tail `P(−m ≥ a) = 1/(1+a)`, so `E[min(−m, a)] = ln(1+a)`
for every `a ≥ 0` and `E[−m] = ∞`. This is the loss a position held until the win must be able
to cover, and no finite credit line covers it.

## Main definitions

* `MathFinLib.DoublingStrategy.hitOne`: the first time a process reaches the level `1`.
* `MathFinLib.DoublingStrategy.drawdown`: the lowest value before that time.

## Main results

* `MathFinLib.DoublingStrategy.stoppedValue_hitOne_eq_one`: the value at the win is `1`
  almost surely.
* `MathFinLib.DoublingStrategy.not_uniformIntegrable_stoppedProcess_hitOne`: the stopped process
  is not uniformly integrable.
* `MathFinLib.DoublingStrategy.measureReal_drawdown_ge`: the barrier law `1/(1 + a)`.
* `MathFinLib.DoublingStrategy.integral_min_drawdown`: `E[min(−m, a)] = ln(1 + a)`.
* `MathFinLib.DoublingStrategy.lintegral_drawdown_eq_top`: `E[−m] = ∞`.

## References

* [S. Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], ch. 4, Example 4.2 and
  Calculation 4.15, equations (4.4) and (4.5)

## Tags

doubling strategy, optional stopping, uniform integrability, barrier law, drawdown, MSC 60G40,
MSC 91G20
-/

@[expose] public section

namespace MathFinLib.DoublingStrategy

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : ℝ≥0 → Ω → ℝ}

/-! ### The first hit of the level 1 -/

/-- **The first time a process reaches the level `1`**: `hittingAfter W (Set.Ici 1) 0`. -/
noncomputable def hitOne (W : ℝ≥0 → Ω → ℝ) : Ω → WithTop ℝ≥0 :=
  hittingAfter W (Set.Ici 1) 0

omit [IsProbabilityMeasure μ] in
/-- A Brownian motion reaches `1` almost surely. -/
theorem ae_hitOne_ne_top (hW : IsBrownianReal W μ) (hWm : ∀ t, Measurable (W t)) :
    ∀ᵐ ω ∂μ, hitOne W ω ≠ ⊤ :=
  hW.ae_hittingAfter_Ici_ne_top hWm one_pos

/-- A continuous path that starts below `1` and reaches `1` for the first time is exactly at `1`
at that time: the value there is at least `1` by the hitting condition, and at most `1` because
every earlier time is below `1` and the path is continuous. -/
private lemma stoppedValue_hitOne_eq_one_of_continuous {ω : Ω}
    (hc : Continuous fun t ↦ W t ω) (h0 : W 0 ω < 1)
    (hfin : hittingAfter W (Set.Ici 1) 0 ω ≠ ⊤) :
    stoppedValue W (hittingAfter W (Set.Ici 1) 0) ω = 1 := by
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 hfin
  rw [stoppedValue, ← hs]
  show W s ω = 1
  have hmem : W s ω ∈ Set.Ici 1 :=
    hittingAfter_mem_of_isClosed isClosed_Ici hc hs.symm
  refine le_antisymm ?_ hmem
  by_contra hcon
  have hgt : (1 : ℝ) < W s ω := not_le.mp hcon
  have hpos : (0 : ℝ≥0) < s := by
    rcases lt_or_ge 0 s with h | h
    · exact h
    · have hs0 : s = 0 := le_antisymm h (by simp)
      rw [hs0] at hmem
      exact absurd hmem (not_le.2 h0)
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hpos
  have hca : ContinuousAt (fun t ↦ W t ω) s := hc.continuousAt
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 hca ((W s ω - 1) / 2) (by linarith)
  have hmpos : 0 < min (δ / 2) ((s : ℝ) / 2) := lt_min (by linarith) (by linarith)
  have hnonneg : 0 ≤ (s : ℝ) - min (δ / 2) ((s : ℝ) / 2) := by
    linarith [min_le_right (δ / 2) ((s : ℝ) / 2)]
  set k : ℝ≥0 := Real.toNNReal ((s : ℝ) - min (δ / 2) ((s : ℝ) / 2)) with hk_def
  have hk_coe : (k : ℝ) = (s : ℝ) - min (δ / 2) ((s : ℝ) / 2) := by
    rw [Real.coe_toNNReal', max_eq_left hnonneg]
  have hk_lt : k < s :=
    NNReal.coe_lt_coe.mp (by rw [hk_coe]; linarith [min_le_right (δ / 2) ((s : ℝ) / 2)])
  have hdist : dist k s < δ := by
    have h2 : ((s : ℝ) - min (δ / 2) ((s : ℝ) / 2)) - (s : ℝ)
        = -min (δ / 2) ((s : ℝ) / 2) := by ring
    have heq : dist k s = |(k : ℝ) - (s : ℝ)| := NNReal.dist_eq _ _
    rw [heq, hk_coe, h2, abs_neg, abs_of_nonneg hmpos.le]
    linarith [min_le_left (δ / 2) ((s : ℝ) / 2)]
  have hbd := hball hdist
  rw [Real.dist_eq, abs_lt] at hbd
  have hlt1 : (1 : ℝ) < W k ω := by linarith
  refine absurd (Set.mem_Ici.2 hlt1.le)
    (notMem_of_lt_hittingAfter (n := 0) (hs ▸ WithTop.coe_lt_coe.2 hk_lt)
      (by rw [hk_def]; positivity))

omit [IsProbabilityMeasure μ] in
/-- **The value at the win is `1`**: a Brownian motion stopped at its first hit of the level
`1` is exactly at `1` there, almost surely. -/
theorem stoppedValue_hitOne_eq_one (hW : IsBrownianReal W μ) (hWm : ∀ t, Measurable (W t))
    (hWc : ∀ ω, Continuous fun t ↦ W t ω) :
    ∀ᵐ ω ∂μ, stoppedValue W (hitOne W) ω = 1 := by
  filter_upwards [hW.eval_zero_ae_eq_zero, ae_hitOne_ne_top hW hWm] with ω h0 hfin
  exact stoppedValue_hitOne_eq_one_of_continuous (hWc ω) (by rw [h0]; norm_num) hfin

/-- **The stopped process keeps the zero mean**: for every finite horizon `t`, the mean of
`W_{t ∧ τ₁}` is the mean of `W_0`, which is `0`. -/
theorem integral_stoppedProcess_hitOne (hW : IsBrownianReal W μ) (hWm : ∀ t, Measurable (W t))
    (hWc : ∀ ω, Continuous fun t ↦ W t ω) (t : ℝ≥0) :
    ∫ ω, MeasureTheory.stoppedProcess W (hitOne W) t ω ∂μ = ∫ ω, W 0 ω ∂μ := by
  have hF : IsFilteredPreBrownian W (Filtration.natural W (fun u ↦ (hWm u).stronglyMeasurable)) μ :=
    hW.toIsPreBrownianReal.isFilteredPreBrownian hWm
  have hrc (ω : Ω) : IsRightContinuous (W · ω) := (hWc ω).isCadlag.isRightContinuous
  have hτ : IsStoppingTime (Filtration.natural W (fun u ↦ (hWm u).stronglyMeasurable)) (hitOne W) :=
    isStoppingTime_hittingAfter_of_isClosed (fun u ↦ (hF.stronglyAdapted u).measurable) hWc isClosed_Ici
  exact (IsPreBrownianReal.isMartingale W _ μ).integral_stoppedProcess hrc hτ t

/-- **No uniform integrability**: the stopped process ends at `1` almost surely, so its final
mean is `1`, while its mean at every finite horizon is `0`; uniform integrability would let
optional stopping force both. -/
theorem not_uniformIntegrable_stoppedProcess_hitOne (hW : IsBrownianReal W μ)
    (hWm : ∀ t, Measurable (W t)) (hWc : ∀ ω, Continuous fun t ↦ W t ω) :
    ¬ UniformIntegrable (MeasureTheory.stoppedProcess W (hitOne W)) 1 μ := by
  have hF : IsFilteredPreBrownian W (Filtration.natural W (fun u ↦ (hWm u).stronglyMeasurable)) μ :=
    hW.toIsPreBrownianReal.isFilteredPreBrownian hWm
  have hrc (ω : Ω) : IsRightContinuous (W · ω) := (hWc ω).isCadlag.isRightContinuous
  have hτ : IsStoppingTime (Filtration.natural W (fun u ↦ (hWm u).stronglyMeasurable)) (hitOne W) :=
    isStoppingTime_hittingAfter_of_isClosed (fun u ↦ (hF.stronglyAdapted u).measurable) hWc isClosed_Ici
  intro hui
  obtain ⟨_, hmean⟩ :=
    (IsPreBrownianReal.isMartingale W _ μ).integral_stoppedValue_of_uniformIntegrable hrc hτ
      (ae_hitOne_ne_top hW hWm) hui
  rw [integral_congr_ae (stoppedValue_hitOne_eq_one hW hWm hWc), integral_const,
    integral_congr_ae hW.eval_zero_ae_eq_zero, integral_const] at hmean
  simp at hmean


/-! ### The drawdown before the win -/

/-- **The event of falling `q` below the start before the win**: the path is at most `-q` at
some time before its first hit of the level `1`. -/
noncomputable def fallEvent (W : ℝ≥0 → Ω → ℝ) (q : ℝ) : Set Ω :=
  {ω | ∃ t : ℝ≥0, (t : WithTop ℝ≥0) < hittingAfter W (Set.Ici 1) 0 ω ∧ W t ω ≤ -q}

/-- **The exit event of a fall of depth `q`**: the stopped wealth exits `(-q, 1)` at its lower
end. Almost surely this is the same event as `fallEvent W q`, and it is measurable. -/
noncomputable def exitEvent (W : ℝ≥0 → Ω → ℝ) (q : ℝ) : Set Ω :=
  {ω | stoppedValue W (hittingAfter W (Set.Ioo (-q) 1)ᶜ 0) ω = -q}

/-- **The drawdown before the win**: the largest positive rational depth the path reaches before
its first hit of `1`, as a countable supremum of measurable indicators. On continuous paths this
is `-m`, where `m` is the lowest value before the win. -/
noncomputable def drawdown (W : ℝ≥0 → Ω → ℝ) (ω : Ω) : ℝ :=
  ⨆ q : {q : ℚ // 0 < q}, Set.indicator (exitEvent W (q : ℝ)) (fun _ ↦ (q : ℝ)) ω

/-- Deeper falls are contained in shallower ones, pathwise. -/
theorem fallEvent_antitone {q q' : ℝ} (hqq : q ≤ q') :
    fallEvent W q' ⊆ fallEvent W q := by
  intro ω ⟨t, htlt, hWt⟩
  exact ⟨t, htlt, le_trans hWt (by linarith)⟩

omit [IsProbabilityMeasure μ] in
/-- The exit event is almost surely the fall event. -/
theorem exitEvent_congr_fallEvent (hW : IsBrownianReal W μ) (hWm : ∀ t, Measurable (W t))
    {q : ℝ} (hq : 0 < q) :
    exitEvent W q =ᵐ[μ] fallEvent W q := by
  have hfin : ∀ᵐ ω ∂μ, hittingAfter W (Set.Ioo (-q) 1)ᶜ 0 ω ≠ ⊤ :=
    hW.ae_hittingAfter_compl_Ioo_ne_top hWm (-q) one_pos
  have hzero : ∀ᵐ ω ∂μ, W 0 ω ∈ Set.Ioo (-q) 1 := hW.ae_zero_mem_Ioo (by linarith) one_pos
  filter_upwards [hW.cont, hzero, hfin] with ω hc h0 hfin'
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 hfin'
  have hinside : ∀ u : ℝ≥0, u < s → W u ω < 1 := by
    intro u hu
    have hmem := mem_Icc_of_le_hittingAfter_compl_Ioo (X := W) hc h0
      (ht := hs ▸ WithTop.coe_le_coe.2 hu.le)
    by_contra hcon
    have hWge : 1 ≤ W u ω := not_lt.1 hcon
    have hu_comp : W u ω ∈ (Set.Ioo (-q) 1)ᶜ := by simp [Set.mem_compl_iff, Set.mem_Ioo, hWge]
    have hhit : hittingAfter W (Set.Ioo (-q) 1)ᶜ 0 ω ≤ (u : WithTop ℝ≥0) :=
      hittingAfter_le_of_mem zero_le hu_comp
    have hcontra : hittingAfter W (Set.Ioo (-q) 1)ᶜ 0 ω <
        hittingAfter W (Set.Ioo (-q) 1)ᶜ 0 ω :=
      calc hittingAfter W (Set.Ioo (-q) 1)ᶜ 0 ω ≤ (u : WithTop ℝ≥0) := hhit
        _ < (s : WithTop ℝ≥0) := WithTop.coe_lt_coe.2 hu
        _ = hittingAfter W (Set.Ioo (-q) 1)ᶜ 0 ω := hs
    exact absurd hcontra (lt_irrefl _)
  constructor
  · intro hω
    have hw1 : W s ω = -q := by
      rw [exitEvent, mem_ofPred_eq, stoppedValue, ← hs] at hω
      exact hω
    have hs_lt : s < hittingAfter W (Set.Ici 1) 0 ω := by
      by_contra hcon
      obtain ⟨u, ⟨hu0, hus⟩, hWu⟩ :=
        (hittingAfter_le_iff_of_isClosed isClosed_Ici hc 0 _).1 (not_lt.1 hcon)
      have hWu' : (1 : ℝ) ≤ W u ω := by simpa using Set.mem_Ici.mp hWu
      rcases lt_or_eq_of_le hus with hult | hueq
      · linarith [hinside u hult, hWu']
      · rw [hueq] at hWu'
        linarith [hw1, hWu']
    exact ⟨s, hs_lt, hw1.le⟩
  · intro ⟨t, htlt, hWt⟩
    have ht'fin : hittingAfter W (Set.Ioo (-q) 1)ᶜ 0 ω ≤ (t : WithTop ℝ≥0) :=
      hittingAfter_le_of_mem zero_le (by simp [Set.mem_compl_iff, Set.mem_Ioo, hWt])
    have hle : hittingAfter W (Set.Ioo (-q) 1)ᶜ 0 ω ≠ ⊤ :=
      ne_top_of_le_ne_top (WithTop.coe_ne_top (a := t)) ht'fin
    obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 hle
    rcases eq_or_eq_of_hittingAfter_compl_Ioo_eq hc h0 hs.symm with hcase | hcase
    · rw [exitEvent, mem_ofPred_eq, stoppedValue, ← hs]
      show W s ω = -q
      exact hcase
    · have h1 : hittingAfter W (Set.Ici 1) 0 ω ≤ (s : WithTop ℝ≥0) :=
        hittingAfter_le_of_mem zero_le (by simpa using hcase.ge)
      rw [← hs] at ht'fin
      exact absurd (lt_of_le_of_lt (le_trans h1 ht'fin) htlt) (lt_irrefl _)

/-- The exit event is measurable. -/
theorem measurableSet_exitEvent (hWm : ∀ t, Measurable (W t))
    (hWc : ∀ ω, Continuous fun t ↦ W t ω) (q : ℝ) :
    MeasurableSet (exitEvent W q) := by
  have hSA : StronglyAdapted (Filtration.natural W (fun u ↦ (hWm u).stronglyMeasurable)) W :=
    Filtration.stronglyAdapted_natural (fun u ↦ (hWm u).stronglyMeasurable)
  have hprog : IsStronglyProgressive
      (Filtration.natural W (fun u ↦ (hWm u).stronglyMeasurable)) W :=
    hSA.isStronglyProgressive_of_rightContinuous fun ω ↦ (hWc ω).isCadlag.isRightContinuous
  have hτ : IsStoppingTime (Filtration.natural W (fun u ↦ (hWm u).stronglyMeasurable))
      (hittingAfter W (Set.Ioo (-q) 1)ᶜ 0) :=
    isStoppingTime_hittingAfter_of_isClosed (fun u ↦ (hSA u).measurable) hWc
      (isOpen_Ioo (a := (-q : ℝ)) (b := (1 : ℝ))).isClosed_compl
  have hms : Measurable[hτ.measurableSpace]
      (stoppedValue W (hittingAfter W (Set.Ioo (-q) 1)ᶜ 0)) :=
    measurable_stoppedValue hprog hτ
  have hamb : Measurable (stoppedValue W (hittingAfter W (Set.Ioo (-q) 1)ᶜ 0)) :=
    hms.mono hτ.measurableSpace_le le_rfl
  exact hamb (measurableSet_singleton (-q))

/-- The drawdown is a measurable random variable. -/
theorem measurable_drawdown (hWm : ∀ t, Measurable (W t))
    (hWc : ∀ ω, Continuous fun t ↦ W t ω) :
    Measurable (drawdown W) := by
  have hterm : ∀ q : {q : ℚ // 0 < q}, Measurable
      (fun ω ↦ Set.indicator (exitEvent W (q : ℝ)) (fun _ ↦ (q : ℝ)) ω) := by
    intro q
    exact (measurable_const : Measurable fun _ : Ω ↦ ((q : ℝ))).indicator
      (measurableSet_exitEvent hWm hWc (q : ℝ))
  exact Measurable.iSup hterm

omit [IsProbabilityMeasure μ] in
/-- The exit-event law: the chance of falling `q` below the start before the win is `1/(1+q)`.
This is the equation (4.5) probability at `lo = -q`, `hi = 1`. -/
theorem measureReal_exitEvent (hW : IsBrownianReal W μ) (hWm : ∀ t, Measurable (W t))
    (hWc : ∀ ω, Continuous fun t ↦ W t ω) {q : ℝ} (hq : 0 < q) :
    μ.real (exitEvent W q) = 1 / (1 + q) := by
  have h := hW.measureReal_exists_le_before_hittingAfter_Ici hWm hWc
    (show (-q) < 0 by linarith) one_pos
  rw [show (1 : ℝ) - -q = 1 + q by ring] at h
  rw [measureReal_congr (exitEvent_congr_fallEvent hW hWm hq)]
  show μ.real {ω | ∃ t : ℝ≥0, (t : WithTop ℝ≥0) < hittingAfter W (Set.Ici 1) 0 ω ∧
    W t ω ≤ -q} = 1 / (1 + q)
  exact h

/-- A path that wins in finite time has a bounded exit-depth family: the depths of all falls
before the win are controlled by the minimum of the path over the compact time interval up to
the win. -/
private theorem drawdown_bddAbove {ω : Ω} (hWc : ∀ ω, Continuous fun t ↦ W t ω)
    (hωfin : hitOne W ω < ⊤) :
    BddAbove (Set.range fun q : {q : ℚ // 0 < q} ↦
      Set.indicator (exitEvent W (q : ℝ)) (fun _ ↦ (q : ℝ)) ω) := by
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp (WithTop.lt_top_iff_ne_top.mp hωfin)
  have hmem : W s ω ∈ Set.Ici 1 := hittingAfter_mem_of_isClosed isClosed_Ici (hWc ω) hs.symm
  obtain ⟨x₀, hx₀, hxmin⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := s)).exists_isMinOn
    ⟨0, le_refl 0, zero_le⟩ ((hWc ω).continuousOn)
  have hmin : ∀ x ∈ Set.Icc 0 s, W x₀ ω ≤ W x ω := isMinOn_iff.mp hxmin
  refine ⟨max 0 (-W x₀ ω), fun y hy => ?_⟩
  obtain ⟨q', rfl⟩ := hy
  by_cases hmem' : ω ∈ exitEvent W (q' : ℝ)
  · show Set.indicator (exitEvent W (q' : ℝ)) (fun _ ↦ (q' : ℝ)) ω ≤ max 0 (-W x₀ ω)
    rw [Set.indicator_of_mem hmem']
    set τq := hittingAfter W (Set.Ioo (-(q' : ℝ)) 1)ᶜ 0 ω with hτqdef
    have hcomp : W s ω ∈ (Set.Ioo (-(q' : ℝ)) 1)ᶜ := by
      simp only [Set.mem_compl_iff, Set.mem_Ioo, Set.mem_Ici] at hmem ⊢
      intro hc
      linarith
    have hτqle : τq ≤ s := hittingAfter_le_of_mem (n := 0) zero_le hcomp
    have hτqne : τq ≠ ⊤ := ne_top_of_lt (lt_of_le_of_lt hτqle (WithTop.coe_lt_top s))
    obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.mp hτqne
    have hωq : stoppedValue W (hittingAfter W (Set.Ioo (-(q' : ℝ)) 1)ᶜ 0) ω = -(q' : ℝ) :=
      hmem'
    rw [stoppedValue, ← hτqdef, ← hu] at hωq
    have hωq' : W u ω = -(q' : ℝ) := hωq
    have hu_le : u ≤ s := by
      have h2 := hτqle
      rw [← hu] at h2
      exact WithTop.coe_le_coe.mp h2
    have hminu : W x₀ ω ≤ W u ω := hmin u ⟨zero_le, hu_le⟩
    have hbound : (q' : ℝ) ≤ -W x₀ ω := by linarith [hωq', hminu]
    exact le_trans hbound (le_max_right 0 (-W x₀ ω))
  · show Set.indicator (exitEvent W (q' : ℝ)) (fun _ ↦ (q' : ℝ)) ω ≤ max 0 (-W x₀ ω)
    rw [Set.indicator_of_notMem hmem']
    exact le_max_left _ _

omit [IsProbabilityMeasure μ] in
/-- An exit at depth `q` puts `q` below the drawdown. -/
private theorem le_drawdown {ω : Ω} (hWc : ∀ ω, Continuous fun t ↦ W t ω)
    (hωfin : hitOne W ω < ⊤) {q : ℚ} (hq : 0 < q) (hωq : ω ∈ exitEvent W (q : ℝ)) :
    (q : ℝ) ≤ drawdown W ω :=
  le_csSup (drawdown_bddAbove hWc hωfin) ⟨⟨q, hq⟩,
    by show Set.indicator (exitEvent W (q : ℝ)) (fun _ ↦ (q : ℝ)) ω = (q : ℝ)
       rw [Set.indicator_of_mem hωq]⟩

omit [IsProbabilityMeasure μ] in
private theorem drawdown_nonneg (ω : Ω) : 0 ≤ drawdown W ω := by
  by_cases hbdd : BddAbove (Set.range fun q : {q : ℚ // 0 < q} ↦
    Set.indicator (exitEvent W (q : ℝ)) (fun _ ↦ (q : ℝ)) ω)
  · have h1 : 0 ≤ (fun q : {q : ℚ // 0 < q} ↦
        Set.indicator (exitEvent W (q : ℝ)) (fun _ ↦ (q : ℝ)) ω) ⟨1, by norm_num⟩ := by
      show 0 ≤ Set.indicator (exitEvent W ((⟨1, by norm_num⟩ : {q : ℚ // 0 < q}) : ℝ))
          (fun _ ↦ ((⟨1, by norm_num⟩ : {q : ℚ // 0 < q}) : ℝ)) ω
      by_cases hmem : ω ∈ exitEvent W ((⟨1, by norm_num⟩ : {q : ℚ // 0 < q}) : ℝ)
      · rw [Set.indicator_of_mem hmem]
        have hc : ((⟨1, by norm_num⟩ : {q : ℚ // 0 < q}) : ℝ) = 1 := by norm_num
        rw [hc]
        norm_num
      · rw [Set.indicator_of_notMem hmem]
    have hmem1 : (fun q : {q : ℚ // 0 < q} ↦
        Set.indicator (exitEvent W (q : ℝ)) (fun _ ↦ (q : ℝ)) ω) ⟨1, by norm_num⟩
        ∈ (Set.range fun q : {q : ℚ // 0 < q} ↦
        Set.indicator (exitEvent W (q : ℝ)) (fun _ ↦ (q : ℝ)) ω) :=
      ⟨⟨1, by norm_num⟩, rfl⟩
    exact le_trans h1 (le_csSup hbdd hmem1)
  · have hd0 : drawdown W ω = (0 : ℝ) := by
      rw [show drawdown W ω = sSup (Set.range fun q : {q : ℚ // 0 < q} ↦
        Set.indicator (exitEvent W (q : ℝ)) (fun _ ↦ (q : ℝ)) ω) from rfl,
        Real.sSup_of_not_bddAbove hbdd]
    rw [hd0]

/-- The tail of the drawdown: falling at least `t` below the start before the first win has
probability `1/(1+t)` (Bagaria, Calculation 4.15). -/
theorem measureReal_drawdown_ge (hW : IsBrownianReal W μ) (hWm : ∀ t, Measurable (W t))
    (hWc : ∀ ω, Continuous fun t ↦ W t ω) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t ≤ drawdown W ω} = 1 / (1 + t) := by
  have hne : ∀ s : Set Ω, μ s ≠ ⊤ := measure_ne_top μ
  have hre : ∀ s : Set Ω, μ s = ENNReal.ofReal (μ.real s) := fun s =>
    (ofReal_measureReal (hne s)).symm
  have hμcoe : ∀ q : ℝ, 0 < q → μ (exitEvent W q) = ENNReal.ofReal (1 / (1 + q)) := fun q hq => by
    rw [← ofReal_measureReal (hne _), measureReal_exitEvent hW hWm hWc hq]
  have hnull : μ {ω | hitOne W ω = ⊤} = 0 := by
    have h := (ae_iff (p := fun ω ↦ hitOne W ω ≠ ⊤)).mp (ae_hitOne_ne_top hW hWm)
    simpa using h
  have hge : ∀ δ : ℝ, 0 < δ → 1 / (1 + t) - δ ≤ μ.real {ω | t ≤ drawdown W ω} := by
    intro δ hδ
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (h := (show t < t + δ by linarith))
    have hqpos : 0 < (q : ℝ) := by linarith
    have h1 := hμcoe _ hqpos
    have hsub : μ (exitEvent W (q : ℝ)) ≤ μ {ω | t ≤ drawdown W ω} := by
      have hincl : exitEvent W (q : ℝ) ⊆ {ω | t ≤ drawdown W ω} ∪ {ω | hitOne W ω = ⊤} := by
        intro ω hω
        by_cases hfin : hitOne W ω < ⊤
        · exact Set.mem_union_left _
            (hq1.le.trans (le_drawdown hWc hfin (by exact_mod_cast hqpos) hω))
        · exact Set.mem_union_right _ (le_antisymm le_top (not_lt.mp hfin))
      calc μ (exitEvent W (q : ℝ)) ≤ μ ({ω | t ≤ drawdown W ω} ∪ {ω | hitOne W ω = ⊤}) :=
          measure_mono hincl
        _ ≤ μ {ω | t ≤ drawdown W ω} + μ {ω | hitOne W ω = ⊤} :=
          measure_union_le (μ := μ) (s := {ω | t ≤ drawdown W ω})
            (t := {ω | hitOne W ω = ⊤})
        _ ≤ μ {ω | t ≤ drawdown W ω} := by
              have h3 : μ {ω | hitOne W ω = ⊤} = (0 : ℝ≥0∞) := hnull
              have h4 : μ {ω | t ≤ drawdown W ω} + (0 : ℝ≥0∞)
                  = μ {ω | t ≤ drawdown W ω} :=
                add_zero (a := μ {ω | t ≤ drawdown W ω})
              rw [h3, h4]
    rw [h1] at hsub
    rw [hre, ENNReal.ofReal_le_ofReal_iff measureReal_nonneg] at hsub
    have hlip : 1 / (1 + t) - 1 / (1 + (q : ℝ)) ≤ δ := by
      have hkey : 1 / (1 + t) - 1 / (1 + (q : ℝ)) = ((q : ℝ) - t) / ((1 + t) * (1 + (q : ℝ))) := by
        field_simp
        ring
      rw [hkey]
      calc ((q : ℝ) - t) / ((1 + t) * (1 + (q : ℝ)))
          ≤ ((q : ℝ) - t) := by
            rw [div_le_iff₀ (by positivity)]
            nlinarith [hqpos, ht.le,
              show (1 : ℝ) ≤ (1 + t) * (1 + (q : ℝ)) by nlinarith]
        _ ≤ δ := by linarith
    linarith
  have hle : ∀ ε : ℝ, 0 < ε → ε < t →
      μ.real {ω | t ≤ drawdown W ω} ≤ 1 / (1 + (t - ε)) := by
    intro ε hε hεt
    have hfallsub : ∀ q : {q : ℚ // 0 < q ∧ t - ε ≤ (q : ℝ)},
        fallEvent W (q : ℝ) ⊆ fallEvent W (t - ε) := fun q => fallEvent_antitone q.2.2
    have hdiff : ∀ q : {q : ℚ // 0 < q ∧ t - ε ≤ (q : ℝ)},
        μ {ω | ω ∈ exitEvent W (q : ℝ) ∧ ¬(ω ∈ fallEvent W (q : ℝ))} = 0 := by
      intro q
      have h := exitEvent_congr_fallEvent hW hWm
        (show (0 : ℝ) < (q : ℝ) by exact_mod_cast q.2.1)
      refine measure_mono_null ?_ (ae_iff.mp h)
      intro ω hmem hEq
      exact hmem.2 (hEq.mp hmem.1)
    have hD' : μ {ω | ∃ q : {q : ℚ // 0 < q ∧ t - ε ≤ (q : ℝ)},
        ω ∈ exitEvent W (q : ℝ) ∧ ¬(ω ∈ fallEvent W (q : ℝ))} = 0 := by
      rw [show ({ω | ∃ q : {q : ℚ // 0 < q ∧ t - ε ≤ (q : ℝ)},
          ω ∈ exitEvent W (q : ℝ) ∧ ¬(ω ∈ fallEvent W (q : ℝ))} : Set Ω)
          = ⋃ q : {q : ℚ // 0 < q ∧ t - ε ≤ (q : ℝ)},
            {ω | ω ∈ exitEvent W (q : ℝ) ∧ ¬(ω ∈ fallEvent W (q : ℝ))} by
        ext ω
        simp [Set.mem_iUnion]]
      exact measure_iUnion_null hdiff
    have hbig : μ ((⋃ q : {q : ℚ // 0 < q ∧ t - ε ≤ (q : ℝ)}, fallEvent W (q : ℝ))
        ∪ {ω | ∃ q : {q : ℚ // 0 < q ∧ t - ε ≤ (q : ℝ)},
          ω ∈ exitEvent W (q : ℝ) ∧ ¬(ω ∈ fallEvent W (q : ℝ))})
        ≤ ENNReal.ofReal (1 / (1 + (t - ε))) := by
      set B : Set Ω := ⋃ q : {q : ℚ // 0 < q ∧ t - ε ≤ (q : ℝ)}, fallEvent W (q : ℝ) with hBdef
      set C : Set Ω := {ω | ∃ q : {q : ℚ // 0 < q ∧ t - ε ≤ (q : ℝ)},
        ω ∈ exitEvent W (q : ℝ) ∧ ¬(ω ∈ fallEvent W (q : ℝ))} with hCdef
      have h1' : μ (B ∪ C) ≤ μ B + μ C :=
        measure_union_le (μ := μ) (s := B) (t := C)
      rw [hD'] at h1'
      rw [add_zero] at h1'
      have h2' : μ (⋃ q : {q : ℚ // 0 < q ∧ t - ε ≤ (q : ℝ)}, fallEvent W (q : ℝ))
          ≤ μ (fallEvent W (t - ε)) :=
        measure_mono (by
          intro ω hω
          simp only [Set.mem_iUnion] at hω
          obtain ⟨q, hq⟩ := hω
          exact hfallsub q hq)
      have h3' : μ (fallEvent W (t - ε)) = ENNReal.ofReal (1 / (1 + (t - ε))) :=
        (measure_congr (exitEvent_congr_fallEvent hW hWm (by linarith : 0 < t - ε))).symm.trans
          (hμcoe _ (by linarith))
      exact le_trans h1' (le_trans h2' h3'.le)
    have hsub : μ {ω | t ≤ drawdown W ω}
        ≤ μ ((⋃ q : {q : ℚ // 0 < q ∧ t - ε ≤ (q : ℝ)}, fallEvent W (q : ℝ))
          ∪ {ω | ∃ q : {q : ℚ // 0 < q ∧ t - ε ≤ (q : ℝ)},
            ω ∈ exitEvent W (q : ℝ) ∧ ¬(ω ∈ fallEvent W (q : ℝ))}) := by
      refine measure_mono ?_
      intro ω hω
      by_cases hmem : ∃ q : {q : ℚ // 0 < q ∧ t - ε ≤ (q : ℝ)}, ω ∈ fallEvent W (q : ℝ)
      · exact Set.mem_union_left _ (Set.mem_iUnion.2 ⟨hmem.choose, hmem.choose_spec⟩)
      · have hω' : t ≤ drawdown W ω := hω
        have hsup : t - ε < drawdown W ω := by linarith
        by_cases hbdd : BddAbove (Set.range fun q : {q : ℚ // 0 < q} ↦
          Set.indicator (exitEvent W (q : ℝ)) (fun _ ↦ (q : ℝ)) ω)
        · obtain ⟨b, hb, hlt⟩ := exists_lt_of_lt_csSup
            (s := Set.range fun q : {q : ℚ // 0 < q} ↦
              Set.indicator (exitEvent W (q : ℝ)) (fun _ ↦ (q : ℝ)) ω)
            ⟨(fun q : {q : ℚ // 0 < q} ↦
              Set.indicator (exitEvent W (q : ℝ)) (fun _ ↦ (q : ℝ)) ω) ⟨1, by norm_num⟩,
              ⟨⟨1, by norm_num⟩, rfl⟩⟩
            (show t - ε < sSup (Set.range fun q : {q : ℚ // 0 < q} ↦
              Set.indicator (exitEvent W (q : ℝ)) (fun _ ↦ (q : ℝ)) ω) from hsup)
          obtain ⟨q₀, hq₀eq⟩ := hb
          have hq₀val : Set.indicator (exitEvent W (q₀ : ℝ)) (fun _ ↦ (q₀ : ℝ)) ω = b :=
            hq₀eq
          have hexit : ω ∈ exitEvent W (q₀ : ℝ) := by
            by_contra hno
            rw [Set.indicator_of_notMem hno] at hq₀val
            linarith [hq₀val, hlt, hεt]
          have hbval : b = (q₀ : ℝ) := by
            rw [← hq₀val, Set.indicator_of_mem hexit]
          have hfall0 : ¬(ω ∈ fallEvent W (q₀ : ℝ)) := by
            intro hc
            exact hmem ⟨⟨q₀.1, q₀.2, le_of_lt (by rw [hbval] at hlt; exact hlt)⟩, hc⟩
          refine Set.mem_union_right _ ⟨⟨q₀.1, q₀.2, le_of_lt (by rw [hbval] at hlt; exact hlt)⟩,
            hexit, hfall0⟩
        · have hω'' : drawdown W ω = (0 : ℝ) := by
            rw [show drawdown W ω = sSup (Set.range fun q : {q : ℚ // 0 < q} ↦
              Set.indicator (exitEvent W (q : ℝ)) (fun _ ↦ (q : ℝ)) ω) from rfl,
              Real.sSup_of_not_bddAbove hbdd]
          linarith [hω', hω'', ht]
    have hchain : μ {ω | t ≤ drawdown W ω}
        ≤ ENNReal.ofReal (1 / (1 + (t - ε))) := le_trans hsub hbig
    rw [hre, ENNReal.ofReal_le_ofReal_iff
      (le_of_lt (div_pos (by norm_num : (0 : ℝ) < 1)
        (by linarith : (0 : ℝ) < 1 + (t - ε))))] at hchain
    exact hchain
  refine le_antisymm ?_ (le_of_forall_sub_le hge)
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hposmin : (0 : ℝ) < min (t / 2) δ :=
    lt_min (show (0 : ℝ) < t / 2 by linarith) hδ
  have hε := hle (min (t / 2) δ) hposmin
    (lt_of_le_of_lt (min_le_left (t / 2) δ)
      (div_lt_iff₀ (by norm_num : (0 : ℝ) < 2) |>.mpr (by linarith : (t : ℝ) < t * 2)))
  have hcmp : 1 / (1 + (t - min (t / 2) δ)) ≤ 1 / (1 + t) + δ := by
    have hminpos : (0 : ℝ) ≤ t - min (t / 2) δ := by
      linarith [min_le_left (t / 2) δ, ht.le]
    have hkey : 1 / (1 + (t - min (t / 2) δ)) - 1 / (1 + t)
        = (min (t / 2) δ) / ((1 + t) * (1 + (t - min (t / 2) δ))) := by
      field_simp
      linarith
    have hdiv : (min (t / 2) δ) / ((1 + t) * (1 + (t - min (t / 2) δ))) ≤ δ := by
      rw [div_le_iff₀ (by positivity)]
      have hd1 : (1 : ℝ) ≤ (1 + t) * (1 + (t - min (t / 2) δ)) := by
        nlinarith [ht.le, hminpos]
      calc min (t / 2) δ ≤ δ := min_le_right (t / 2) δ
        _ = δ * 1 := (mul_one δ).symm
        _ ≤ δ * ((1 + t) * (1 + (t - min (t / 2) δ))) :=
              mul_le_mul_of_nonneg_left hd1 (le_of_lt hδ)
    linarith
  exact le_trans hε hcmp

/-- Falling strictly more than `t` below the start has the same probability as falling at
least `t`: the drawdown has no atoms. -/
theorem measureReal_drawdown_lt (hW : IsBrownianReal W μ) (hWm : ∀ t, Measurable (W t))
    (hWc : ∀ ω, Continuous fun t ↦ W t ω) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t < drawdown W ω} = 1 / (1 + t) := by
  have hup : μ.real {ω | t < drawdown W ω} ≤ 1 / (1 + t) := by
    have hmono : μ {ω | t < drawdown W ω} ≤ μ {ω | t ≤ drawdown W ω} := by
      refine measure_mono ?_
      intro ω hω
      simp only [mem_ofPred_eq] at hω
      exact le_of_lt hω
    rw [← ofReal_measureReal (measure_ne_top μ {ω | t < drawdown W ω}),
      ← ofReal_measureReal (measure_ne_top μ {ω | t ≤ drawdown W ω})] at hmono
    rwa [measureReal_drawdown_ge hW hWm hWc ht,
      ENNReal.ofReal_le_ofReal_iff (le_of_lt (div_pos (by norm_num : (0 : ℝ) < 1)
        (by linarith : (0 : ℝ) < 1 + t)))] at hmono
  have hdown : 1 / (1 + t) ≤ μ.real {ω | t < drawdown W ω} := by
    refine le_of_forall_sub_le fun ε hε => ?_
    have hδpos : 0 < min t (ε * (1 + t) / 2) := by
      rcases lt_or_ge (ε * (1 + t) / 2) t with h | h
      · rw [min_eq_right (le_of_lt h)]
        exact div_pos (mul_pos hε (by linarith)) (by norm_num : (0 : ℝ) < 2)
      · rw [min_eq_left h]
        exact ht
    have hsub : 1 / (1 + (t + min t (ε * (1 + t) / 2)))
        ≤ μ.real {ω | t < drawdown W ω} := by
      have h1 := measureReal_drawdown_ge hW hWm hWc
        (t := t + min t (ε * (1 + t) / 2)) (by linarith)
      have hmono : μ {ω | t + min t (ε * (1 + t) / 2) ≤ drawdown W ω}
          ≤ μ {ω | t < drawdown W ω} :=
        measure_mono fun ω hω =>
          lt_of_lt_of_le (show (t : ℝ) < t + min t (ε * (1 + t) / 2) by linarith) hω
      rw [← ofReal_measureReal
          (measure_ne_top μ {ω | t + min t (ε * (1 + t) / 2) ≤ drawdown W ω}),
        ← ofReal_measureReal (measure_ne_top μ {ω | t < drawdown W ω})] at hmono
      rwa [h1, ENNReal.ofReal_le_ofReal_iff measureReal_nonneg] at hmono
    have hkey : 1 / (1 + t) - ε ≤ 1 / (1 + (t + min t (ε * (1 + t) / 2))) := by
      have hδ1 : min t (ε * (1 + t) / 2) ≤ ε * (1 + t) := by
        have hmin := min_le_right t (ε * (1 + t) / 2)
        linarith
      have hgen : ∀ u v : ℝ, 0 < 1 + u → 0 < 1 + v →
          1 / (1 + u) - 1 / (1 + v) = (v - u) / ((1 + v) * (1 + u)) := by
        intro u v hu hv
        field_simp
        ring
      have hkey2 : 1 / (1 + t) - 1 / (1 + (t + min t (ε * (1 + t) / 2)))
          = min t (ε * (1 + t) / 2) / ((1 + t) * (1 + (t + min t (ε * (1 + t) / 2)))) := by
        have hvq : (0 : ℝ) < 1 + t := by linarith
        have hup2 : (0 : ℝ) < 1 + (t + min t (ε * (1 + t) / 2)) := by linarith
        rw [hgen t (t + min t (ε * (1 + t) / 2)) hvq hup2,
          show (t : ℝ) + min t (ε * (1 + t) / 2) - t = min t (ε * (1 + t) / 2) by ring,
          mul_comm (1 + (t + min t (ε * (1 + t) / 2))) (1 + t)]
      have hcalc : min t (ε * (1 + t) / 2) / ((1 + t) * (1 + (t + min t (ε * (1 + t) / 2))))
          ≤ ε := by
        calc min t (ε * (1 + t) / 2) / ((1 + t) * (1 + (t + min t (ε * (1 + t) / 2))))
            ≤ ε * (1 + t) / ((1 + t) * (1 + (t + min t (ε * (1 + t) / 2)))) := by
              rw [div_le_div_iff_of_pos_right (by positivity)]
              exact hδ1
          _ ≤ ε := by
              rw [div_le_iff₀ (by positivity)]
              have hd2 : (1 : ℝ) + t ≤ (1 + t) * (1 + (t + min t (ε * (1 + t) / 2))) :=
                le_trans (by rw [mul_one]) (mul_le_mul_of_nonneg_left
                  (show (1 : ℝ) ≤ 1 + (t + min t (ε * (1 + t) / 2)) by linarith)
                  (by linarith))
              exact mul_le_mul_of_nonneg_left hd2 (by linarith)
      linarith [hkey2, hcalc]
    linarith [hkey, hsub]
  exact le_antisymm hup hdown


private theorem min_drawdown_integrable (hWm : ∀ t, Measurable (W t))
    (hWc : ∀ ω, Continuous fun t ↦ W t ω) {a : ℝ} (ha : 0 < a) :
    Integrable (fun ω ↦ min (drawdown W ω) a) μ :=
  Integrable.of_bound
    (Measurable.aestronglyMeasurable
      (Measurable.min (measurable_drawdown hWm hWc) measurable_const))
    |a|
    (Eventually.of_forall fun ω =>
      abs_le.mpr ⟨by
        have h0 : 0 ≤ min (drawdown W ω) a := le_min (drawdown_nonneg ω) ha.le
        linarith [h0, abs_nonneg a], le_trans (min_le_right _ _) (le_abs_self a)⟩)

set_option linter.unusedSectionVars false in
/-- The truncated drawdown expectation is the log of one plus the truncation level
(Bagaria, Calculation 4.15). -/
theorem integral_min_drawdown (hW : IsBrownianReal W μ) (hWm : ∀ t, Measurable (W t))
    (hWc : ∀ ω, Continuous fun t ↦ W t ω) {a : ℝ} (ha : 0 < a) :
    ∫ ω, min (drawdown W ω) a ∂μ = Real.log (1 + a) := by
  have hnn : ∀ᵐ ω ∂μ, 0 ≤ min (drawdown W ω) a :=
    Eventually.of_forall fun ω => le_min (drawdown_nonneg ω) ha.le
  rw [Integrable.integral_eq_integral_meas_lt (min_drawdown_integrable hWm hWc ha) hnn]
  have hEqOnAE : ∀ᵐ t ∂volume, t ∈ Set.Ioi 0 →
      μ.real {ω | t < min (drawdown W ω) a} = Set.indicator (Set.Ioc 0 a) (fun t ↦ 1 / (1 + t)) t := by
    have hnull : ∀ᵐ t ∂volume, t ≠ a := by
      rw [ae_iff (p := fun t : ℝ ↦ t ≠ a)]
      rw [show {t : ℝ | ¬(t ≠ a)} = {a} from by ext t; simp]
      exact Real.volume_singleton
    filter_upwards [hnull] with t htne
    intro ht0
    have ht0' : (0 : ℝ) < t := ht0
    by_cases hta : t < a
    · have hseteq : {ω | t < min (drawdown W ω) a} = {ω | t < drawdown W ω} := by
        ext ω
        simp only [mem_ofPred_eq]
        constructor
        · exact fun h => lt_of_lt_of_le h (min_le_left _ _)
        · exact fun h => lt_min h hta
      rw [Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨ht0', hta.le⟩), hseteq,
        measureReal_drawdown_lt hW hWm hWc ht0']
    · have hta' : a ≤ t := le_of_not_gt hta
      have hat : a < t := lt_of_le_of_ne hta' (Ne.symm htne)
      have hempty : {ω | t < min (drawdown W ω) a} = (∅ : Set Ω) := by
        ext ω
        simp only [mem_ofPred_eq, Set.notMem_empty]
        constructor
        · exact fun h => absurd h (by linarith [min_le_right (drawdown W ω) a, hta'])
        · exact fun h => h.elim
      rw [Set.indicator_of_notMem
        (fun hm => absurd (Set.mem_Ioc.mp hm).2 (not_le.mpr hat)), hempty, measureReal_empty]
  rw [setIntegral_congr_ae measurableSet_Ioi hEqOnAE]
  rw [setIntegral_indicator measurableSet_Ioc]
  rw [show (Set.Ioi 0 ∩ Set.Ioc 0 a : Set ℝ) = Set.Ioc 0 a from by
    ext x
    rw [Set.mem_inter_iff, Set.mem_Ioc]
    exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩]
  have hbridge : ∫ x in (0:ℝ)..a, 1 / (1 + x) ∂volume
      = ∫ x in Set.Ioc 0 a, 1 / (1 + x) ∂volume :=
    intervalIntegral.integral_of_le ha.le
  rw [← hbridge]
  have hderiv : ∀ x ∈ Set.uIcc 0 a, HasDerivAt (fun t ↦ Real.log (1 + t)) (1 / (1 + x)) x := by
    intro x hxucc
    have hx0 : (0 : ℝ) ≤ x := by
      rcases Set.mem_uIcc.mp hxucc with h | h
      · exact h.1
      · linarith
    have hxpos : (0 : ℝ) < 1 + x := by linarith
    have hf : HasDerivAt (fun y : ℝ ↦ 1 + y) (1:ℝ) x := by
      simpa using (hasDerivAt_const_add_iff (1:ℝ)).mpr (hasDerivAt_id x)
    exact HasDerivAt.log hf (ne_of_gt hxpos)
  have hint' : IntervalIntegrable (fun t : ℝ ↦ 1 / (1 + t)) volume 0 a := by
    apply ContinuousOn.intervalIntegrable
    refine ContinuousOn.div (continuous_const.continuousOn)
      ((by fun_prop : Continuous fun x : ℝ ↦ 1 + x).continuousOn) ?_
    intro x hx
    have hx0 : (0 : ℝ) ≤ x := by
      rcases Set.mem_uIcc.mp hx with h | h
      · exact h.1
      · linarith
    exact ne_of_gt (by linarith)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint']
  simp

/-- The expected drawdown before the win is infinite. -/
theorem lintegral_drawdown_eq_top (hW : IsBrownianReal W μ) (hWm : ∀ t, Measurable (W t))
    (hWc : ∀ ω, Continuous fun t ↦ W t ω) :
    ∫⁻ ω, ENNReal.ofReal (drawdown W ω) ∂μ = ⊤ := by
  have hnpos : ∀ n : ℕ, (0 : ℝ) < 1 + (n : ℝ) := by
    intro n
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hge : ∀ n : ℕ, ENNReal.ofReal (Real.log (2 + (n : ℝ)))
      ≤ ∫⁻ ω, ENNReal.ofReal (drawdown W ω) ∂μ := by
    intro n
    have h1 : ∫⁻ ω, ENNReal.ofReal (min (drawdown W ω) (1 + (n : ℝ))) ∂μ
        ≤ ∫⁻ ω, ENNReal.ofReal (drawdown W ω) ∂μ :=
      lintegral_mono fun ω =>
        ENNReal.ofReal_le_ofReal (min_le_left (drawdown W ω) (1 + (n : ℝ)))
    have h2 : ENNReal.ofReal (Real.log (2 + (n : ℝ)))
        ≤ ∫⁻ ω, ENNReal.ofReal (min (drawdown W ω) (1 + (n : ℝ))) ∂μ := by
      rw [← ofReal_integral_eq_lintegral_ofReal
        (hfi := min_drawdown_integrable hWm hWc (hnpos n))
        (f_nn := Eventually.of_forall fun ω => le_min (drawdown_nonneg ω) (hnpos n).le)]
      rw [integral_min_drawdown hW hWm hWc (a := 1 + (n : ℝ)) (hnpos n)]
      rw [show Real.log (1 + (1 + (n : ℝ))) = Real.log (2 + (n : ℝ)) by ring]
    exact le_trans h2 h1
  have hsup : (⨆ n : ℕ, ENNReal.ofReal (Real.log (2 + (n : ℝ)))) = ⊤ := by
    by_contra hcon
    have hlt : (⨆ n : ℕ, ENNReal.ofReal (Real.log (2 + (n : ℝ)))) < ⊤ :=
      lt_of_le_of_ne le_top hcon
    obtain ⟨p, hp, _⟩ := ENNReal.lt_iff_exists_coe.mp hlt
    have hk0 : ∀ k : ℕ, 0 ≤ (k : ℝ) := fun k => Nat.cast_nonneg k
    have hbound : ∀ k : ℕ, Real.log (2 + (k : ℝ)) ≤ (p : ℝ) := by
      intro k
      have hle : ENNReal.ofReal (Real.log (2 + (k : ℝ)))
          ≤ ⨆ n : ℕ, ENNReal.ofReal (Real.log (2 + (n : ℝ))) :=
        le_iSup (fun n : ℕ => ENNReal.ofReal (Real.log (2 + (n : ℝ)))) k
      rw [hp] at hle
      rw [← ENNReal.ofReal_coe_nnreal] at hle
      rw [ENNReal.ofReal_le_ofReal_iff (NNReal.coe_nonneg p)] at hle
      exact hle
    obtain ⟨k, hk⟩ := exists_nat_gt (Real.exp (p : ℝ))
    have hlogk : (p : ℝ) < Real.log (2 + (k : ℝ)) := by
      have hp' : (p : ℝ) = Real.log (Real.exp (p : ℝ)) := (Real.log_exp (p : ℝ)).symm
      rw [hp']
      exact Real.log_lt_log (Real.exp_pos _) (by have := hk; linarith [hk0 k])
    exact absurd (hbound k) (by linarith [hlogk])
  exact le_antisymm le_top
    (calc ⊤ = ⨆ n : ℕ, ENNReal.ofReal (Real.log (2 + (n : ℝ))) := hsup.symm
      _ ≤ ∫⁻ ω, ENNReal.ofReal (drawdown W ω) ∂μ := iSup_le hge)

end MathFinLib.DoublingStrategy
