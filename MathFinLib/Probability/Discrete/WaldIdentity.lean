/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Init
public import MathFinLib.Probability.Dependence.IncrementFiltration
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Process.HittingTime
import Mathlib.Probability.ConditionalExpectation
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Wald's identity and the first passage of a random walk

Let `X₀, X₁, …` be random variables of one law with `E|X₀| < ∞`, and let `X k` be independent of
the information `𝓕 k` for each `k`. If the stopping time `τ` of `𝓕` is finite almost surely and has
a finite mean, then

  `E[∑_{k<τ} X k] = E[τ] · E[X₀]`.

The event `{k < τ}` is in `𝓕 k`, so its indicator is independent of `X k` and the term of index `k`
has mean `P(k < τ) E[X₀]`. The terms sum to the claim since `∑ P(k < τ) = E[τ]`.

**First passage.** For independent integrable increments of one law with `m = E[X₀] > 0`, let `τ_a`
be the first time the walk `∑_{k<n} X k` is at or above `a > 0`. Three facts hold.

* `τ_a` is finite almost surely and has a finite mean.
* `E[τ_a] ≥ a/m`, by Wald's identity, since the walk is at or above `a` at `τ_a`.
* `E[τ_a] · m/a → 1` as `a → ∞`.

The walk can pass the level by any amount, so the upper bound needs a truncation. Cut the
increments at a constant `b ≥ 0`. Up to time `τ_a` the cut walk is at most `a + b`, which gives
`E[τ_a] ≤ (a + b)/E[min(X₀, b)]` whenever `E[min(X₀, b)] > 0`. As `b → ∞` the denominator tends
to `m`.

A walk that drifts down may never arrive: `measure_firstPassageTime_ne_top_le`
(`Probability/Jumps/ExpMartingaleIndepIncrements.lean`) bounds the probability that it does, when
`E[e^{X₀}] ≤ 1`.

## Main definitions

* `MathFinLib.firstPassageTime X a`: the first `n` with `a ≤ ∑_{k<n} X k`, and `⊤` if there is
  none.

## Main results

* `MathFinLib.integral_sum_range_stoppingTime`: Wald's identity.
* `MathFinLib.integral_firstPassageTime_le`: for `a > 0`, `b ≥ 0` and `E[min(X₀, b)] > 0`, the
  passage time is finite almost surely, integrable, and has mean at most `(a + b)/E[min(X₀, b)]`.
* `MathFinLib.integrable_firstPassageTime`: for `E[X₀] > 0` and `a > 0` the passage time is finite
  almost surely and integrable.
* `MathFinLib.le_integral_firstPassageTime_mul`: `a ≤ E[τ_a] E[X₀]`.
* `MathFinLib.tendsto_integral_firstPassageTime_mul_div`: `E[τ_a] E[X₀]/a → 1` as `a → ∞`.

## Scope

Wald's identity is stated for a finite mean `E[τ]`; the version for a centred walk with
`E[√τ] < ∞` is not proved. The mean overshoot `E[∑_{k<τ_a} X k] − a` is not computed.

## References

* [A. Wald, *Sequential Analysis*][Wald1947]
* [R. Durrett, *Probability: Theory and Examples*][Durrett2019], Theorem 2.6.2 for Wald's identity,
  and Theorem 2.6.3 for the limit and the truncation, there for a renewal process with positive
  increments

## Tags

Wald's identity, random walk, stopping time, first passage, renewal theorem, MSC 60G40, MSC 60G50
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Topology Set

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ℕ → Ω → ℝ}

/-! ### Wald's identity -/

section Wald

variable {𝓕 : Filtration ℕ mΩ} {τ : Ω → WithTop ℕ}

/-- For a stopping time `τ` of `𝓕`, the event `{k < τ}` is in `𝓕 k`. If the measurable integrable
variable `Y` is independent of `𝓕 k`, its integral over that event is `P(k < τ) E[Y]`. -/
lemma integral_indicator_lt_stoppingTime [IsProbabilityMeasure P] {k : ℕ} {Y : Ω → ℝ}
    (hY : Measurable Y) (hind : Indep (MeasurableSpace.comap Y inferInstance) (𝓕 k) P)
    (hint : Integrable Y P) (hτ : IsStoppingTime 𝓕 τ) :
    ∫ ω, {ω | (k : WithTop ℕ) < τ ω}.indicator Y ω ∂P
      = P.real {ω | (k : WithTop ℕ) < τ ω} * ∫ ω, Y ω ∂P := by
  have hA : MeasurableSet[𝓕 k] {ω | (k : WithTop ℕ) < τ ω} := hτ.measurableSet_gt k
  rw [integral_indicator (𝓕.le k _ hA), ← setIntegral_condExp (𝓕.le k) hint hA,
    setIntegral_congr_ae (g := fun _ ↦ ∫ ω, Y ω ∂P) (𝓕.le k _ hA)
      ((condExp_indep_eq hY.comap_le (𝓕.le k) (comap_measurable Y).stronglyMeasurable
        hind).mono fun ω h _ ↦ h), setIntegral_const, smul_eq_mul]

/-- At a finite time `τ ω`, the series of the terms with `k < τ ω` is the sum up to `τ ω`. -/
lemma tsum_indicator_lt_eq_sum_range {ω : Ω} (h : τ ω ≠ ⊤) (Y : ℕ → Ω → ℝ) :
    ∑' k : ℕ, {ω | (k : WithTop ℕ) < τ ω}.indicator (Y k) ω
      = ∑ k ∈ Finset.range (τ ω).untopA, Y k ω := by
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 h
  rw [← hn]
  change _ = ∑ k ∈ Finset.range n, Y k ω
  rw [tsum_eq_sum (s := Finset.range n) fun k hk ↦ ?_]
  · refine Finset.sum_congr rfl fun k hk ↦ indicator_of_mem ?_ _
    simpa [← hn] using hk
  · refine indicator_of_notMem ?_ _
    simpa [← hn] using hk

/-- Wald's identity as a series. Let the stopping time `τ` of `𝓕` be finite almost surely with
`∑ P(k < τ) < ∞`. Let the `Y k` be measurable and integrable, each independent of `𝓕 k`, with one
mean `m` and one absolute mean `c`. Then `∑_{k<τ} Y k` is integrable, and its mean is the sum of
`P(k < τ) m`. -/
lemma hasSum_integral_sum_range_stoppingTime [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} {c m : ℝ}
    (hτ : IsStoppingTime 𝓕 τ) (hfin : ∀ᵐ ω ∂P, τ ω ≠ ⊤)
    (hsum : Summable fun k : ℕ ↦ P.real {ω | (k : WithTop ℕ) < τ ω})
    (hY : ∀ k, Measurable (Y k))
    (hind : ∀ k, Indep (MeasurableSpace.comap (Y k) inferInstance) (𝓕 k) P)
    (hYi : ∀ k, Integrable (Y k) P) (hc : ∀ k, ∫ ω, |Y k ω| ∂P = c)
    (hm : ∀ k, ∫ ω, Y k ω ∂P = m) :
    Integrable (fun ω ↦ ∑ k ∈ Finset.range (τ ω).untopA, Y k ω) P ∧
      HasSum (fun k : ℕ ↦ P.real {ω | (k : WithTop ℕ) < τ ω} * m)
        (∫ ω, ∑ k ∈ Finset.range (τ ω).untopA, Y k ω ∂P) := by
  set A : ℕ → Set Ω := fun k ↦ {ω | (k : WithTop ℕ) < τ ω}
  have hYa (k : ℕ) : Integrable ((A k).indicator (Y k)) P :=
    (hYi k).indicator (𝓕.le k _ (hτ.measurableSet_gt k))
  have habs (k : ℕ) : ∫ ω, ‖(A k).indicator (Y k) ω‖ ∂P = P.real (A k) * c := by
    simp_rw [norm_indicator_eq_indicator_norm, Real.norm_eq_abs, ← hc k]
    exact integral_indicator_lt_stoppingTime (continuous_abs.measurable.comp (hY k))
      (indep_of_indep_of_le_left (hind k) (measurable_iff_comap_le.1
        (continuous_abs.measurable.comp (comap_measurable (Y k))))) (hYi k).abs hτ
  have hs : Summable fun k ↦ ∫ ω, ‖(A k).indicator (Y k) ω‖ ∂P :=
    (hsum.mul_right c).congr fun k ↦ (habs k).symm
  have hae : (fun ω ↦ ∑' k, (A k).indicator (Y k) ω)
      =ᵐ[P] fun ω ↦ ∑ k ∈ Finset.range (τ ω).untopA, Y k ω :=
    hfin.mono fun ω hω ↦ tsum_indicator_lt_eq_sum_range hω Y
  constructor
  · refine Integrable.congr ⟨?_, ?_⟩ hae
    · exact (AEMeasurable.tsum fun k ↦ (hYa k).aemeasurable).aestronglyMeasurable
    · refine lt_of_le_of_lt (lintegral_mono fun ω ↦ eNorm_tsum_le_tsum_eNorm) ?_
      rw [lintegral_tsum fun k ↦ (hYa k).aestronglyMeasurable.eNorm]
      simp_rw [← ofReal_integral_norm_eq_lintegral_eNorm (hYa _)]
      exact hs.tsum_ofReal_lt_top
  · have h := hasSum_integral_of_summable_integral_norm hYa hs
    rw [integral_congr_ae hae] at h
    refine h.congr_fun fun k ↦ ?_
    rw [← hm k]
    exact (integral_indicator_lt_stoppingTime (hY k) (hind k) (hYi k) hτ).symm

/-- An almost surely finite stopping time with `∑ P(k < τ) < ∞` is integrable with mean
`∑ P(k < τ)`. -/
lemma hasSum_measureReal_lt_stoppingTime [IsProbabilityMeasure P]
    (hτ : IsStoppingTime 𝓕 τ) (hfin : ∀ᵐ ω ∂P, τ ω ≠ ⊤)
    (hsum : Summable fun k : ℕ ↦ P.real {ω | (k : WithTop ℕ) < τ ω}) :
    Integrable (fun ω ↦ ((τ ω).untopA : ℝ)) P ∧
      HasSum (fun k : ℕ ↦ P.real {ω | (k : WithTop ℕ) < τ ω}) (∫ ω, ((τ ω).untopA : ℝ) ∂P) := by
  simpa using hasSum_integral_sum_range_stoppingTime (Y := fun _ _ ↦ (1 : ℝ)) (c := 1) (m := 1) hτ
    hfin hsum (fun _ ↦ measurable_const) (fun k ↦ by
      rw [MeasurableSpace.comap_const]; exact indep_bot_left _)
    (fun _ ↦ integrable_const _) (by simp) (by simp)

/-- **Wald's identity.** Let the measurable variables `X k` have the law of `X 0`, which is
integrable, and let `X k` be independent of `𝓕 k` for each `k`. If the stopping time `τ` of `𝓕` is
finite almost surely and integrable, then the stopped sum `∑_{k<τ} X k` is integrable with mean
`E[τ] E[X 0]`. The `X k` need not be adapted to `𝓕`. -/
theorem integral_sum_range_stoppingTime [IsProbabilityMeasure P] (hX : ∀ k, Measurable (X k))
    (hind : ∀ k, Indep (MeasurableSpace.comap (X k) inferInstance) (𝓕 k) P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P) (hint : Integrable (X 0) P)
    (hτ : IsStoppingTime 𝓕 τ) (hfin : ∀ᵐ ω ∂P, τ ω ≠ ⊤)
    (hτi : Integrable (fun ω ↦ ((τ ω).untopA : ℝ)) P) :
    Integrable (fun ω ↦ ∑ k ∈ Finset.range (τ ω).untopA, X k ω) P ∧
      ∫ ω, ∑ k ∈ Finset.range (τ ω).untopA, X k ω ∂P
        = (∫ ω, ((τ ω).untopA : ℝ) ∂P) * ∫ ω, X 0 ω ∂P := by
  have hA (k : ℕ) : MeasurableSet {ω | (k : WithTop ℕ) < τ ω} := 𝓕.le k _ (hτ.measurableSet_gt k)
  have h1 (k : ℕ) : Integrable ({ω | (k : WithTop ℕ) < τ ω}.indicator (1 : Ω → ℝ)) P :=
    (integrable_const (1 : ℝ)).indicator (hA k)
  have hsum : Summable fun k : ℕ ↦ P.real {ω | (k : WithTop ℕ) < τ ω} := by
    refine summable_of_sum_range_le (c := ∫ ω, ((τ ω).untopA : ℝ) ∂P)
      (fun _ ↦ measureReal_nonneg) fun n ↦ ?_
    simp_rw [← integral_indicator_one (hA _)]
    rw [← integral_finsetSum _ fun k _ ↦ h1 k]
    refine integral_mono_ae (integrable_finsetSum _ fun k _ ↦ h1 k) hτi ?_
    filter_upwards [hfin] with ω hω
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.1 hω
    have hu : (τ ω).untopA = m := by rw [← hm]; rfl
    simp only [indicator_apply, mem_ofPred_eq, Pi.one_apply, Finset.sum_boole]
    rw [hu, Nat.cast_le]
    exact (Finset.card_le_card fun k hk ↦ Finset.mem_range.2 <| WithTop.coe_lt_coe.1 <|
      (Finset.mem_filter.1 hk).2.trans_eq hm.symm).trans_eq (Finset.card_range m)
  obtain ⟨hi, hs⟩ := hasSum_integral_sum_range_stoppingTime hτ hfin hsum hX hind
    (fun k ↦ (hident k).integrable_iff.2 hint)
    (fun k ↦ ((hident k).comp continuous_abs.measurable).integral_eq)
    fun k ↦ (hident k).integral_eq
  exact ⟨hi, hs.unique ((hasSum_measureReal_lt_stoppingTime hτ hfin hsum).2.mul_right _)⟩

end Wald

/-! ### The random walk and its first passage -/

/-- The first time the walk `∑_{k<n} X k` is at or above `a`, and `⊤` if it never is. -/
noncomputable def firstPassageTime (X : ℕ → Ω → ℝ) (a : ℝ) : Ω → WithTop ℕ :=
  hittingAfter (fun n ω ↦ ∑ k ∈ Finset.range n, X k ω) (Ici a) 0

/-- The passage time is finite exactly when the walk reaches the level. -/
lemma firstPassageTime_ne_top_iff {a : ℝ} {ω : Ω} :
    firstPassageTime X a ω ≠ ⊤ ↔ ∃ n, a ≤ ∑ k ∈ Finset.range n, X k ω := by
  simp [firstPassageTime, hittingAfter_eq_top_iff]

/-- Before the passage time the walk is below the level. -/
lemma sum_range_lt_of_lt_firstPassageTime {a : ℝ} {ω : Ω} {n : ℕ}
    (h : (n : WithTop ℕ) < firstPassageTime X a ω) : ∑ k ∈ Finset.range n, X k ω < a :=
  not_le.1 (notMem_of_lt_hittingAfter h (Nat.zero_le n))

/-- At the passage time the walk is at or above the level. -/
lemma le_sum_range_firstPassageTime {a : ℝ} {ω : Ω} (h : firstPassageTime X a ω ≠ ⊤) :
    a ≤ ∑ k ∈ Finset.range (firstPassageTime X a ω).untopA, X k ω :=
  hittingAfter_mem_set_of_ne_top h

/-- The first passage time is a stopping time of the filtration of the increments. -/
lemma isStoppingTime_firstPassageTime (hX : ∀ k, Measurable (X k)) (a : ℝ) :
    IsStoppingTime (incrementFiltration X hX) (firstPassageTime X a) :=
  Adapted.isStoppingTime_hittingAfter (adapted_sum_incrementFiltration hX) measurableSet_Ici

section FirstPassage

variable [IsProbabilityMeasure P] {a b : ℝ}

/-- **The mean first passage time, from above.** Let the increments be independent, integrable and
of one law, `a > 0`, `b ≥ 0` and `E[min(X 0, b)] > 0`. Then the walk reaches `a` almost surely, and
the first time it does is integrable with mean at most `(a + b)/E[min(X 0, b)]`. The walk of the
increments cut at `b` is below `a` before the passage and rises by at most `b` in one step. -/
theorem integral_firstPassageTime_le (hX : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P) (hint : Integrable (X 0) P) (ha : 0 < a)
    (hb : 0 ≤ b) (hm : 0 < ∫ ω, min (X 0 ω) b ∂P) :
    (∀ᵐ ω ∂P, firstPassageTime X a ω ≠ ⊤) ∧
      Integrable (fun ω ↦ ((firstPassageTime X a ω).untopA : ℝ)) P ∧
      ∫ ω, ((firstPassageTime X a ω).untopA : ℝ) ∂P ≤ (a + b) / ∫ ω, min (X 0 ω) b ∂P := by
  set τ := firstPassageTime X a
  have hτ := isStoppingTime_firstPassageTime hX a
  set 𝓕 := incrementFiltration X hX
  have hA (k : ℕ) : MeasurableSet {ω | (k : WithTop ℕ) < τ ω} := 𝓕.le k _ (hτ.measurableSet_gt k)
  have hmin : Measurable fun x : ℝ ↦ min x b := measurable_id.min measurable_const
  have hYi (k : ℕ) : Integrable (fun ω ↦ min (X k ω) b) P :=
    ((hident k).integrable_iff.2 hint).inf (integrable_const b)
  have hYind (k : ℕ) :
      Indep (MeasurableSpace.comap (fun ω ↦ min (X k ω) b) inferInstance) (𝓕 k) P :=
    indep_of_indep_of_le_left (indep_incrementFiltration hX hindep k)
      (measurable_iff_comap_le.1 (hmin.comp (comap_measurable (X k))))
  have hYm (k : ℕ) : ∫ ω, min (X k ω) b ∂P = ∫ ω, min (X 0 ω) b ∂P :=
    ((hident k).comp hmin).integral_eq
  have hpath (n : ℕ) (ω : Ω) :
      ∑ k ∈ Finset.range n, {ω | (k : WithTop ℕ) < τ ω}.indicator (fun ω ↦ min (X k ω) b) ω
        ≤ a + b := by
    induction n with
    | zero => simpa using add_nonneg ha.le hb
    | succ n ih =>
      by_cases hn : (n : WithTop ℕ) < τ ω
      · have hle : ∀ k ∈ Finset.range (n + 1), {ω | (k : WithTop ℕ) < τ ω}.indicator
            (fun ω ↦ min (X k ω) b) ω = min (X k ω) b := fun k hk ↦
          indicator_of_mem (lt_of_le_of_lt
            (WithTop.coe_le_coe.2 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))) hn) _
        rw [Finset.sum_congr rfl hle, Finset.sum_range_succ]
        exact add_le_add ((Finset.sum_le_sum fun k _ ↦ min_le_left _ _).trans
          (sum_range_lt_of_lt_firstPassageTime hn).le) (min_le_right _ _)
      · rw [Finset.sum_range_succ, indicator_of_notMem (by simpa using hn), add_zero]
        exact ih
  have hpart (n : ℕ) : ∑ k ∈ Finset.range n, P.real {ω | (k : WithTop ℕ) < τ ω}
      ≤ (a + b) / ∫ ω, min (X 0 ω) b ∂P := by
    rw [le_div_iff₀ hm, Finset.sum_mul]
    calc ∑ k ∈ Finset.range n, P.real {ω | (k : WithTop ℕ) < τ ω} * ∫ ω, min (X 0 ω) b ∂P
        = ∫ ω, ∑ k ∈ Finset.range n,
            {ω | (k : WithTop ℕ) < τ ω}.indicator (fun ω ↦ min (X k ω) b) ω ∂P := by
          rw [integral_finsetSum _ fun k _ ↦ (hYi k).indicator (hA k)]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← hYm k]
          exact (integral_indicator_lt_stoppingTime (hmin.comp (hX k)) (hYind k) (hYi k) hτ).symm
      _ ≤ ∫ _, (a + b) ∂P := integral_mono
          (integrable_finsetSum _ fun k _ ↦ (hYi k).indicator (hA k)) (integrable_const _) (hpath n)
      _ = a + b := by simp
  have hsum : Summable fun k : ℕ ↦ P.real {ω | (k : WithTop ℕ) < τ ω} :=
    summable_of_sum_range_le (fun _ ↦ measureReal_nonneg) hpart
  have hfin : ∀ᵐ ω ∂P, τ ω ≠ ⊤ := by
    have h0 : P.real {ω | τ ω = ⊤} ≤ 0 := ge_of_tendsto' hsum.tendsto_atTop_zero fun k ↦
      measureReal_mono fun ω (hω : τ ω = ⊤) ↦ by simp [hω]
    rw [ae_iff]
    simpa [measureReal_eq_zero_iff] using le_antisymm h0 measureReal_nonneg
  obtain ⟨hi, hs⟩ := hasSum_measureReal_lt_stoppingTime hτ hfin hsum
  exact ⟨hfin, hi, hs.tsum_eq ▸ hsum.tsum_le_of_sum_range_le hpart⟩

/-- For an integrable variable, the means of the variable cut at `b` tend to its mean as `b → ∞`. -/
lemma tendsto_integral_min_atTop (hint : Integrable (X 0) P) :
    Tendsto (fun b : ℝ ↦ ∫ ω, min (X 0 ω) b ∂P) atTop (𝓝 (∫ ω, X 0 ω ∂P)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun ω ↦ |X 0 ω|)
    (.of_forall fun b ↦ (hint.inf (integrable_const b)).aestronglyMeasurable) ?_ hint.abs
    (ae_of_all _ fun ω ↦ tendsto_const_nhds.congr' ?_)
  · filter_upwards [eventually_ge_atTop 0] with b hb
    refine ae_of_all _ fun ω ↦ ?_
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_min (neg_abs_le _) ((neg_nonpos.2 (abs_nonneg _)).trans hb),
      (min_le_left _ _).trans (le_abs_self _)⟩
  · filter_upwards [eventually_ge_atTop (X 0 ω)] with b hb using (min_eq_left hb).symm

/-- A walk with independent integrable increments of one law and positive mean reaches each level
`a > 0` almost surely, and the first time it does has a finite mean. -/
theorem integrable_firstPassageTime (hX : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P) (hint : Integrable (X 0) P)
    (hm : 0 < ∫ ω, X 0 ω ∂P) (ha : 0 < a) :
    (∀ᵐ ω ∂P, firstPassageTime X a ω ≠ ⊤) ∧
      Integrable (fun ω ↦ ((firstPassageTime X a ω).untopA : ℝ)) P := by
  obtain ⟨b, hb, hmb⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    ((tendsto_integral_min_atTop hint).eventually_const_lt hm)).exists
  have h := integral_firstPassageTime_le hX hindep hident hint ha hb hmb
  exact ⟨h.1, h.2.1⟩

/-- **The mean first passage time, from below.** For independent integrable increments of one law
with `E[X 0] > 0`, and `a > 0`, the first passage time `τ_a` has `a ≤ E[τ_a] E[X 0]`: by Wald's
identity the right side is the mean of the walk at `τ_a`, where it is at or above `a`. -/
theorem le_integral_firstPassageTime_mul (hX : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P) (hint : Integrable (X 0) P)
    (hm : 0 < ∫ ω, X 0 ω ∂P) (ha : 0 < a) :
    a ≤ (∫ ω, ((firstPassageTime X a ω).untopA : ℝ) ∂P) * ∫ ω, X 0 ω ∂P := by
  obtain ⟨hfin, hi⟩ := integrable_firstPassageTime hX hindep hident hint hm ha
  obtain ⟨hSi, hS⟩ := integral_sum_range_stoppingTime hX
    (indep_incrementFiltration hX hindep) hident hint
    (isStoppingTime_firstPassageTime hX a) hfin hi
  rw [← hS]
  calc a = ∫ _, a ∂P := by simp
    _ ≤ _ := integral_mono_ae (integrable_const a) hSi
      (hfin.mono fun ω hω ↦ le_sum_range_firstPassageTime hω)

/-- **The mean first passage time of a high level.** For independent integrable increments of one
law with `E[X 0] > 0`, the first passage time `τ_a` has `E[τ_a] E[X 0] / a → 1` as `a → ∞`. -/
theorem tendsto_integral_firstPassageTime_mul_div (hX : ∀ k, Measurable (X k))
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hint : Integrable (X 0) P) (hm : 0 < ∫ ω, X 0 ω ∂P) :
    Tendsto (fun a ↦ (∫ ω, ((firstPassageTime X a ω).untopA : ℝ) ∂P) * (∫ ω, X 0 ω ∂P) / a)
      atTop (𝓝 1) := by
  set m := ∫ ω, X 0 ω ∂P
  refine tendsto_order.2 ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · filter_upwards [eventually_gt_atTop 0] with a ha
    exact hc.trans_le ((one_le_div ha).2
      (le_integral_firstPassageTime_mul hX hindep hident hint hm ha))
  · have hlim : Tendsto (fun b : ℝ ↦ m / ∫ ω, min (X 0 ω) b ∂P) atTop (𝓝 1) := by
      have h := (tendsto_const_nhds (x := m)).div (tendsto_integral_min_atTop hint) hm.ne'
      rwa [div_self hm.ne'] at h
    obtain ⟨b, hb, hmb, hcb⟩ := ((eventually_ge_atTop (0 : ℝ)).and
      (((tendsto_integral_min_atTop hint).eventually_const_lt hm).and
        (hlim.eventually_lt_const hc))).exists
    have h2 : Tendsto (fun a : ℝ ↦ (1 + b / a) * (m / ∫ ω, min (X 0 ω) b ∂P)) atTop
        (𝓝 ((1 + 0) * (m / ∫ ω, min (X 0 ω) b ∂P))) :=
      ((tendsto_const_nhds.div_atTop tendsto_id).const_add 1).mul_const _
    rw [add_zero, one_mul] at h2
    filter_upwards [eventually_gt_atTop 0, h2.eventually_lt_const hcb] with a ha hlt
    refine lt_of_le_of_lt ?_ hlt
    have h := (integral_firstPassageTime_le hX hindep hident hint ha hb hmb).2.2
    calc _ ≤ (a + b) / (∫ ω, min (X 0 ω) b ∂P) * m / a := by gcongr
      _ = _ := by field_simp

end FirstPassage

end MathFinLib
