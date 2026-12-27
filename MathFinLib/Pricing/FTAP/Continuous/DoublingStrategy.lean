/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Probability.Brownian.ExitInterval
public import MathFinLib.Probability.Martingales.OptionalStopping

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
* `MathFinLib.DoublingStrategy.minBefore`: the lowest value before that time.

## Main results

* `MathFinLib.DoublingStrategy.stoppedValue_hitOne_eq_one`: the value at the win is `1`
  almost surely.
* `MathFinLib.DoublingStrategy.not_uniformIntegrable_stoppedProcess_hitOne`: the stopped process
  is not uniformly integrable.
* `MathFinLib.DoublingStrategy.measureReal_minBefore_ge`: the barrier law `1/(1 + a)`.
* `MathFinLib.DoublingStrategy.integral_min_depth`: `E[min(−m, a)] = ln(1 + a)`.
* `MathFinLib.DoublingStrategy.lintegral_depth_eq_top`: `E[−m] = ∞`.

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

end MathFinLib.DoublingStrategy
