/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Discrete.SnellEnvelope

/-!
# Multiple exercise on a finite grid with refraction

An exercise consumes one right and makes the next `δ - 1` dates unavailable. Each layer is
an ordinary Snell envelope of the immediate reward plus the conditional value of the remaining
rights at the next available date. The additional date `N + 1` has payoff zero and means that
no further right is exercised. Rewards may be signed.

## Main definitions

* `refractionValue`: the Snell recursion indexed by remaining rights and the first available date.
* `RefractionFeasible`: adapted binary decisions with a pathwise rights limit and separation.
* `refractionOptimalDates`: the dates exercised by the first admissible comparison rule.

## Main results

* `refractionValue_succ`: the two-branch recursion at an eligible date with a right remaining.
* `refractionValue_isGreatest`: the optimal dates attain the greatest expected cumulative reward.

## References

* [R. Carmona and N. Touzi, *Optimal multiple stopping and valuation of swing
  options*][CarmonaTouzi2008].

## Tags

multiple stopping, Snell envelope, swing option, refraction, MSC 60G40, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators

variable {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} {𝓕 : Filtration ℕ ‹MeasurableSpace Ω›} {Z : ℕ → Ω → ℝ}
  {N δ r k : ℕ}

/-- The exercise reward adjusted for the value still available after the refraction period,
with the no-exercise payoff zero beyond the horizon. -/
noncomputable def refractionReward (P : Measure Ω)
    (𝓕 : Filtration ℕ ‹MeasurableSpace Ω›) (Z : ℕ → Ω → ℝ) (N δ : ℕ)
    (V : ℕ → Ω → ℝ) (k : ℕ) : Ω → ℝ :=
  if k ≤ N then Z k + P[V (k + δ) | 𝓕 k] else 0

/-- Value by remaining rights and first available date, using the ordinary Snell envelope with
terminal value zero at the no-exercise date `N + 1`. -/
noncomputable def refractionValue (P : Measure Ω) (𝓕 : Filtration ℕ ‹MeasurableSpace Ω›)
    (Z : ℕ → Ω → ℝ) (N δ : ℕ) : ℕ → ℕ → Ω → ℝ
  | 0 => 0
  | r + 1 => snellEnvelope P 𝓕 {j | j ≤ N}
      (refractionReward P 𝓕 Z N δ (refractionValue P 𝓕 Z N δ r)) (N + 1)

/-- Without rights the value is zero. -/
@[simp] theorem refractionValue_zero (k : ℕ) : refractionValue P 𝓕 Z N δ 0 k = 0 := rfl

/-- There is no reward beyond the last exercise date. -/
theorem refractionValue_after (r : ℕ) {k : ℕ} (hk : N < k) :
    refractionValue P 𝓕 Z N δ r k = 0 := by
  cases r with
  | zero => rfl
  | succ r =>
    rw [refractionValue, snellEnvelope_after_horizon (show N + 1 ≤ k by omega)]
    simp [refractionReward]

/-- Exercise now and resume after refraction, or wait one date with all rights intact. -/
theorem refractionValue_succ (r : ℕ) {k : ℕ} (hk : k ≤ N) :
    refractionValue P 𝓕 Z N δ (r + 1) k = fun ω ↦
      max (Z k ω + P[refractionValue P 𝓕 Z N δ r (k + δ) | 𝓕 k] ω)
        (P[refractionValue P 𝓕 Z N δ (r + 1) (k + 1) | 𝓕 k] ω) := by
  rw [refractionValue, snellEnvelope_succ_of_mem (by omega) (show k ∈ {j | j ≤ N} from hk)]
  simp only [refractionReward, ite_eq_left hk, Pi.add_apply]

/-- With an integrable reward, every layer of the refraction value is integrable. -/
theorem refractionValue_integrable (hZ : ∀ k, Integrable (Z k) P) (r k : ℕ) :
    Integrable (refractionValue P 𝓕 Z N δ r k) P := by
  cases r with
  | zero => exact integrable_zero _ _ P
  | succ r =>
    apply snellEnvelope_integrable
    intro j
    by_cases hj : j ≤ N
    · simpa only [refractionReward, ite_eq_left hj] using (hZ j).add integrable_condExp
    · simp [refractionReward, hj]

/-- An exercise calendar is feasible from `k` with `r` rights if each date's decision is known
at that date, all exercises lie in `[k, N]`, and on each path their number is at most `r` and
successive exercises are at least `δ` dates apart. Taking no dates is allowed. -/
structure RefractionFeasible (𝓕 : Filtration ℕ ‹MeasurableSpace Ω›) (N δ r k : ℕ)
    (D : Ω → Finset ℕ) : Prop where
  /-- Whether a given date is exercised is known at that date. -/
  adapted : ∀ j, MeasurableSet[𝓕 j] {ω | j ∈ D ω}
  /-- Every exercise is on the available grid. -/
  within : ∀ ω ⦃j⦄, j ∈ D ω → k ≤ j ∧ j ≤ N
  /-- The number of exercises never exceeds the number of available rights. -/
  rights : ∀ ω, (D ω).card ≤ r
  /-- The next exercise is not permitted before the refraction period expires. -/
  separated : ∀ ω ⦃i j⦄, i ∈ D ω → j ∈ D ω → i < j → i + δ ≤ j

/-- All rights may be left unused, on every date and path. -/
theorem RefractionFeasible.empty : RefractionFeasible 𝓕 N δ r k (fun _ ↦ ∅) :=
  ⟨fun j ↦ by simpa only [Finset.notMem_empty, ofPred_false] using
    (@MeasurableSet.empty Ω (𝓕 j)), by simp, by simp, by simp⟩

/-- The cumulative reward of all exercised dates; no exercise contributes zero. -/
noncomputable def refractionPayoff (Z : ℕ → Ω → ℝ) (D : Ω → Finset ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ D ω, Z j ω

open scoped Classical in
/-- Execute adapted requests only on eligible dates, consuming a right and jumping past
refraction whenever a request is accepted. Requests are indexed by remaining rights and date. -/
noncomputable def refractionDates (N δ : ℕ) (S : ℕ → ℕ → Set Ω) :
    ℕ → ℕ → Ω → Finset ℕ
  | 0, _ => fun _ ↦ ∅
  | r + 1, k =>
    if k ≤ N then
      fun ω ↦ if ω ∈ S (r + 1) k then insert k (refractionDates N δ S r (k + δ) ω)
             else refractionDates N δ S (r + 1) (k + 1) ω
    else fun _ ↦ ∅
termination_by r k => (r, N + 1 - k)
decreasing_by all_goals simp_wf; omega

omit [MeasurableSpace Ω] in
private theorem refractionDates_within {S : ℕ → ℕ → Set Ω} (r k : ℕ) (ω : Ω)
    {j : ℕ} (hj : j ∈ refractionDates N δ S r k ω) : k ≤ j ∧ j ≤ N := by
  cases r with
  | zero => simp [refractionDates] at hj
  | succ r =>
    classical
    by_cases hk : k ≤ N
    · by_cases hω : ω ∈ S (r + 1) k
      · rw [refractionDates, ite_eq_left hk, ite_eq_left hω, Finset.mem_insert] at hj
        rcases hj with rfl | hj
        · exact ⟨le_rfl, hk⟩
        · obtain ⟨hj', hjN⟩ := refractionDates_within r (k + δ) ω hj
          exact ⟨by omega, hjN⟩
      · rw [refractionDates, ite_eq_left hk, ite_eq_right hω] at hj
        obtain ⟨hj', hjN⟩ := refractionDates_within (r + 1) (k + 1) ω hj
        exact ⟨by omega, hjN⟩
    · rw [refractionDates, ite_eq_right hk] at hj
      exact False.elim (Finset.notMem_empty j hj)
termination_by (r, N + 1 - k)
decreasing_by all_goals simp_wf; omega

private theorem refractionDates_feasible (hδ : 0 < δ) {S : ℕ → ℕ → Set Ω}
    (hS : ∀ r k, MeasurableSet[𝓕 k] (S r k)) (r k : ℕ) :
    RefractionFeasible 𝓕 N δ r k (refractionDates N δ S r k) := by
  classical
  cases r with
  | zero =>
    rw [refractionDates]
    exact RefractionFeasible.empty
  | succ r =>
    by_cases hk : k ≤ N
    · have he := refractionDates_feasible hδ hS r (k + δ)
      have hw := refractionDates_feasible hδ hS (r + 1) (k + 1)
      refine ⟨?_, refractionDates_within (r + 1) k, ?_, ?_⟩
      · intro j
        by_cases hkj : k ≤ j
        · have hhead : MeasurableSet[𝓕 j] ({ω : Ω | j = k} : Set Ω) := by
            by_cases hj : j = k <;> simp [hj]
          have hSk : MeasurableSet[𝓕 j] (S (r + 1) k) := 𝓕.mono hkj _ (hS _ _)
          have hs := (hSk.inter (hhead.union (he.adapted j))).union
            (hSk.compl.inter (hw.adapted j))
          convert hs using 1
          ext ω
          rw [refractionDates, ite_eq_left hk]
          by_cases hω : ω ∈ S (r + 1) k <;> simp [hω]
        · have hem : {ω | j ∈ refractionDates N δ S (r + 1) k ω} = ∅ :=
            eq_empty_iff_forall_notMem.mpr fun ω hω ↦
              hkj (refractionDates_within (r + 1) k ω hω).1
          rw [hem]
          exact @MeasurableSet.empty Ω (𝓕 j)
      · intro ω
        by_cases hω : ω ∈ S (r + 1) k
        · rw [refractionDates, ite_eq_left hk, ite_eq_left hω, Finset.card_insert_of_notMem
            (fun h ↦ by have := (he.within ω h).1; omega)]
          exact Nat.succ_le_succ (he.rights ω)
        · rw [refractionDates, ite_eq_left hk, ite_eq_right hω]
          exact hw.rights ω
      · intro ω i j hi hj hij
        by_cases hω : ω ∈ S (r + 1) k
        · have hki := (refractionDates_within (r + 1) k ω hi).1
          rw [refractionDates, ite_eq_left hk, ite_eq_left hω, Finset.mem_insert] at hi hj
          have hj' := hj.resolve_left (fun h ↦ by omega)
          rcases hi with rfl | hi
          · exact (he.within ω hj').1
          · exact he.separated ω hi hj' hij
        · rw [refractionDates, ite_eq_left hk, ite_eq_right hω] at hi hj
          exact hw.separated ω hi hj hij
    · rw [refractionDates, ite_eq_right hk]
      exact RefractionFeasible.empty
termination_by (r, N + 1 - k)
decreasing_by all_goals simp_wf; omega

omit [MeasurableSpace Ω] in
private theorem refractionDates_replay {D : Ω → Finset ℕ} (hδ : 0 < δ) (ω : Ω)
    (hN : ∀ j ∈ D ω, j ≤ N)
    (hsep : ∀ i j, i ∈ D ω → j ∈ D ω → i < j → i + δ ≤ j) (r k : ℕ)
    (hr : ((D ω).filter (k ≤ ·)).card ≤ r) :
    refractionDates N δ (fun _ j ↦ {ω | j ∈ D ω}) r k ω = (D ω).filter (k ≤ ·) := by
  classical
  cases r with
  | zero => simpa only [refractionDates] using (Finset.card_eq_zero.mp (Nat.le_zero.mp hr)).symm
  | succ r =>
    by_cases hk : k ≤ N
    · by_cases hm : k ∈ D ω
      · have hsplit : (D ω).filter (k ≤ ·) = insert k ((D ω).filter (k + δ ≤ ·)) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨hj, hkj⟩
            rcases hkj.eq_or_lt with rfl | hkj
            · exact Or.inl rfl
            · exact Or.inr ⟨hj, hsep k j hm hj hkj⟩
          · rintro (rfl | ⟨hj, hkj⟩)
            · exact ⟨hm, le_rfl⟩
            · exact ⟨hj, by omega⟩
        have hcard : ((D ω).filter (k + δ ≤ ·)).card ≤ r := by
          rw [hsplit, Finset.card_insert_of_notMem (by simp; omega)] at hr
          omega
        rw [refractionDates, ite_eq_left hk, ite_eq_left (show ω ∈ {ω | k ∈ D ω} from hm),
          refractionDates_replay hδ ω hN hsep r (k + δ) hcard, hsplit]
      · have hsplit : (D ω).filter (k ≤ ·) = (D ω).filter (k + 1 ≤ ·) := by
          ext j
          simp only [Finset.mem_filter]
          exact and_congr_right fun hj ↦ by have : j ≠ k := fun h ↦ hm (h ▸ hj); omega
        rw [hsplit] at hr
        rw [refractionDates, ite_eq_left hk, ite_eq_right (show ω ∉ {ω | k ∈ D ω} from hm),
          refractionDates_replay hδ ω hN hsep (r + 1) (k + 1) hr, hsplit]
    · rw [refractionDates, ite_eq_right hk]
      exact (Finset.filter_eq_empty_iff.mpr fun j hj hjk ↦ hk (hjk.trans (hN j hj))).symm
termination_by (r, N + 1 - k)
decreasing_by all_goals simp_wf; omega

/-- Every feasible schedule is recovered by requesting exactly its own exercise dates.
This replay identity gives the controller the full feasible class, not just Markov policies. -/
theorem refractionDates_eq_of_feasible {D : Ω → Finset ℕ} (hδ : 0 < δ)
    (hD : RefractionFeasible 𝓕 N δ r k D) :
    refractionDates N δ (fun _ j ↦ {ω | j ∈ D ω}) r k = D := by
  classical
  funext ω
  have he : (D ω).filter (k ≤ ·) = D ω := Finset.filter_eq_self.mpr fun _ hj ↦ (hD.within ω hj).1
  simpa only [he] using refractionDates_replay hδ ω (fun _ hj ↦ (hD.within ω hj).2)
    (fun _ _ hi hj hij ↦ hD.separated ω hi hj hij) r k (by rw [he]; exact hD.rights ω)

/-- The event on which exercising now, including any value after refraction, is at least
as valuable as waiting. In particular, ties favor exercise. -/
noncomputable def refractionCompare (P : Measure Ω)
    (𝓕 : Filtration ℕ ‹MeasurableSpace Ω›) (Z : ℕ → Ω → ℝ) (N δ : ℕ) (r k : ℕ) : Set Ω :=
  {ω | P[refractionValue P 𝓕 Z N δ r (k + 1) | 𝓕 k] ω ≤
    Z k ω + P[refractionValue P 𝓕 Z N δ (r - 1) (k + δ) | 𝓕 k] ω}

private theorem refractionCompare_measurable (hZ : Adapted 𝓕 Z) (r k : ℕ) :
    MeasurableSet[𝓕 k] (refractionCompare P 𝓕 Z N δ r k) :=
  measurableSet_le stronglyMeasurable_condExp.measurable
    ((hZ k).add stronglyMeasurable_condExp.measurable)

/-- Starting at `k` with `r` rights, exercise on the first admissible date at which the exercise
branch is at least the waiting branch, then continue with one fewer right after refraction.
Dates with no remaining right, and dates after `N`, are never exercised. -/
noncomputable def refractionOptimalDates (P : Measure Ω) (𝓕 : Filtration ℕ ‹MeasurableSpace Ω›)
    (Z : ℕ → Ω → ℝ) (N δ r k : ℕ) : Ω → Finset ℕ :=
  refractionDates N δ (refractionCompare P 𝓕 Z N δ) r k

/-- First admissible comparison gives adapted decisions satisfying the rights and refraction
constraints on every path. -/
theorem refractionOptimalDates_feasible (hδ : 0 < δ) (hZ : Adapted 𝓕 Z) (r k : ℕ) :
    RefractionFeasible 𝓕 N δ r k (refractionOptimalDates P 𝓕 Z N δ r k) :=
  refractionDates_feasible hδ (refractionCompare_measurable (P := P) (N := N) (δ := δ) hZ) r k

open scoped Classical in
omit [MeasurableSpace Ω] in
private theorem refractionDates_payoff_step (hδ : 0 < δ) {S : ℕ → ℕ → Set Ω}
    (r : ℕ) (hk : k ≤ N) :
    refractionPayoff Z (refractionDates N δ S (r + 1) k) =
      (S (r + 1) k).piecewise
        (Z k + refractionPayoff Z (refractionDates N δ S r (k + δ)))
        (refractionPayoff Z (refractionDates N δ S (r + 1) (k + 1))) := by
  classical
  funext ω
  rw [refractionPayoff, refractionDates, ite_eq_left hk]
  by_cases hω : ω ∈ S (r + 1) k
  · rw [ite_eq_left hω, piecewise_eq_of_mem _ _ _ hω,
      Finset.sum_insert (fun hm ↦ by
        have := (refractionDates_within r (k + δ) ω hm).1
        omega)]
    rfl
  · rw [ite_eq_right hω, piecewise_eq_of_notMem _ _ _ hω]
    rfl

variable [IsProbabilityMeasure P]

private theorem refractionDates_evaluation (hδ : 0 < δ) (hZ : Adapted 𝓕 Z)
    (hi : ∀ k, Integrable (Z k) P) {S : ℕ → ℕ → Set Ω}
    (hS : ∀ r k, MeasurableSet[𝓕 k] (S r k)) (r k : ℕ) :
    Integrable (refractionPayoff Z (refractionDates N δ S r k)) P ∧
    (P[refractionPayoff Z (refractionDates N δ S r k) | 𝓕 k] ≤ᵐ[P]
      refractionValue P 𝓕 Z N δ r k) ∧
    (S = refractionCompare P 𝓕 Z N δ →
      P[refractionPayoff Z (refractionDates N δ S r k) | 𝓕 k] =ᵐ[P]
        refractionValue P 𝓕 Z N δ r k) := by
  classical
  cases r with
  | zero =>
    have h : refractionPayoff Z (refractionDates N δ S 0 k) = 0 := by
      funext ω
      simp [refractionPayoff, refractionDates]
    simp [h]
    exact Eventually.of_forall fun _ ↦ le_refl _
  | succ r =>
    by_cases hk : k ≤ N
    · obtain ⟨heI, heLe, heEq⟩ := refractionDates_evaluation hδ hZ hi hS r (k + δ)
      obtain ⟨hwI, hwLe, hwEq⟩ := refractionDates_evaluation hδ hZ hi hS (r + 1) (k + 1)
      rw [refractionDates_payoff_step hδ r hk, refractionValue_succ r hk]
      let s := S (r + 1) k
      let e := refractionPayoff Z (refractionDates N δ S r (k + δ))
      let w := refractionPayoff Z (refractionDates N δ S (r + 1) (k + 1))
      have hs := hS (r + 1) k
      have hc : P[s.piecewise (Z k + e) w | 𝓕 k] =ᵐ[P] s.piecewise
          (Z k + P[P[e | 𝓕 (k + δ)] | 𝓕 k]) (P[P[w | 𝓕 (k + 1)] | 𝓕 k]) := by
        rw [← indicator_add_compl_eq_piecewise]
        filter_upwards [
          condExp_add (((hi k).add heI).indicator (𝓕.le k _ hs))
            (hwI.indicator (𝓕.le k _ hs.compl)) (𝓕 k),
          condExp_indicator ((hi k).add heI) hs, condExp_indicator hwI hs.compl,
          condExp_add (hi k) heI (𝓕 k),
          condExp_condExp_of_le (μ := P) (f := e) (𝓕.mono (Nat.le_add_right k δ)) (𝓕.le (k + δ)),
          condExp_condExp_of_le (μ := P) (f := w) (𝓕.mono (Nat.le_succ k)) (𝓕.le (k + 1))]
          with ω hpart hleft hright hadd he hw
        rw [hpart, Pi.add_apply, hleft, hright]
        by_cases hω : ω ∈ s
        · rw [indicator_of_mem hω, indicator_of_notMem (notMem_compl_iff.mpr hω), add_zero,
            hadd, Pi.add_apply, condExp_of_stronglyMeasurable (𝓕.le k) (hZ k).stronglyMeasurable
              (hi k), piecewise_eq_of_mem _ _ _ hω, Pi.add_apply, he]
        · rw [indicator_of_notMem hω, indicator_of_mem (mem_compl hω), zero_add,
            piecewise_eq_of_notMem _ _ _ hω, hw]
      refine ⟨Integrable.piecewise (𝓕.le k _ (hS _ _)).nullMeasurableSet
        ((hi k).add heI).integrableOn hwI.integrableOn, ?_, ?_⟩
      · filter_upwards [hc, condExp_mono (m := 𝓕 k) integrable_condExp
          (refractionValue_integrable hi r (k + δ)) heLe,
          condExp_mono (m := 𝓕 k) integrable_condExp
            (refractionValue_integrable hi (r + 1) (k + 1)) hwLe]
          with ω hω he hw
        rw [hω]
        by_cases h : ω ∈ S (r + 1) k
        · rw [piecewise_eq_of_mem _ _ _ h, Pi.add_apply]
          exact (add_le_add_right he _).trans (le_max_left _ _)
        · rw [piecewise_eq_of_notMem _ _ _ h]
          exact hw.trans (le_max_right _ _)
      · intro hS'
        filter_upwards [hc, condExp_congr_ae (m := 𝓕 k) (heEq hS'),
          condExp_congr_ae (m := 𝓕 k) (hwEq hS')] with ω hω he hw
        rw [hω]
        by_cases h : ω ∈ S (r + 1) k
        · rw [piecewise_eq_of_mem _ _ _ h, Pi.add_apply, he]
          rw [hS'] at h
          exact (max_eq_left (show _ ≤ _ from h)).symm
        · rw [piecewise_eq_of_notMem _ _ _ h, hw]
          rw [hS'] at h
          exact (max_eq_right (le_of_not_ge (show ¬_ ≤ _ from h))).symm
    · have h : refractionPayoff Z (refractionDates N δ S (r + 1) k) = 0 := by
        rw [refractionDates, ite_eq_right hk]
        funext ω
        simp [refractionPayoff]
      simp [h, refractionValue_after (r + 1) (lt_of_not_ge hk)]
      exact Eventually.of_forall fun _ ↦ le_refl _
termination_by (r, N + 1 - k)
decreasing_by all_goals simp_wf; omega

/-- At any initial available date the Bellman value bounds the conditional expected payoff
of every feasible adapted exercise calendar. -/
theorem condExp_refractionPayoff_le (hδ : 0 < δ) (hZ : Adapted 𝓕 Z)
    (hi : ∀ k, Integrable (Z k) P) {D : Ω → Finset ℕ}
    (hD : RefractionFeasible 𝓕 N δ r k D) :
    P[refractionPayoff Z D | 𝓕 k] ≤ᵐ[P] refractionValue P 𝓕 Z N δ r k := by
  rw [← refractionDates_eq_of_feasible hδ hD]
  exact (refractionDates_evaluation hδ hZ hi (fun _ ↦ hD.adapted) r k).2.1

/-- The first admissible comparison calendar realizes the Bellman value conditionally on the
initial information. -/
theorem condExp_refractionOptimalDates (hδ : 0 < δ) (hZ : Adapted 𝓕 Z)
    (hi : ∀ k, Integrable (Z k) P) (r k : ℕ) :
    P[refractionPayoff Z (refractionOptimalDates P 𝓕 Z N δ r k) | 𝓕 k] =ᵐ[P]
      refractionValue P 𝓕 Z N δ r k :=
  (refractionDates_evaluation hδ hZ hi
    (refractionCompare_measurable (P := P) (N := N) (δ := δ) hZ) r k).2.2 rfl

/-- The first admissible comparison calendar has expected cumulative reward equal to the
expected Bellman value. -/
theorem integral_refractionOptimalDates (hδ : 0 < δ) (hZ : Adapted 𝓕 Z)
    (hi : ∀ k, Integrable (Z k) P) (r k : ℕ) :
    ∫ ω, refractionPayoff Z (refractionOptimalDates P 𝓕 Z N δ r k) ω ∂P =
      ∫ ω, refractionValue P 𝓕 Z N δ r k ω ∂P := by
  rw [← integral_condExp (𝓕.le k)]
  exact integral_congr_ae (condExp_refractionOptimalDates hδ hZ hi r k)

/-- The expectation of the iterated Snell envelope is the greatest expected cumulative reward
over all adapted binary exercise calendars, with at most `r` exercises and at least `δ` dates
between exercises. The greatest reward is attained by `refractionOptimalDates`. -/
theorem refractionValue_isGreatest (hδ : 0 < δ) (hZ : Adapted 𝓕 Z)
    (hi : ∀ k, Integrable (Z k) P) (r k : ℕ) :
    IsGreatest {x : ℝ | ∃ D, RefractionFeasible 𝓕 N δ r k D ∧
      (∫ ω, refractionPayoff Z D ω ∂P) = x}
      (∫ ω, refractionValue P 𝓕 Z N δ r k ω ∂P) := by
  refine ⟨⟨_, refractionOptimalDates_feasible hδ hZ r k,
    integral_refractionOptimalDates hδ hZ hi r k⟩, ?_⟩
  rintro x ⟨D, hD, rfl⟩
  rw [← integral_condExp (𝓕.le k)]
  exact integral_mono_ae integrable_condExp (refractionValue_integrable hi r k)
    (condExp_refractionPayoff_le hδ hZ hi hD)

end MathFinLib
