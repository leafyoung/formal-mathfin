/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Insurance.Lundberg
public import MathFinLib.Probability.Discrete.SnellDuality
public import Mathlib.Probability.Martingale.BorelCantelli
public import Mathlib.Probability.StrongLaw

/-!
# The exact ruin probability, and when ruin is certain

**The martingale method gives the exact value.** Let the surplus `Uₙ = u + ∑_{k<n} Yₖ` have
i.i.d. increments and let `R > 0` be an adjustment coefficient, `𝔼[e^{−R Y₀}] = 1`, so that
`n ↦ e^{−R Uₙ}` is a martingale (`lundbergExp_martingale`). If the surplus tends to infinity,
then the exponential stopped at the time of ruin integrates to its initial value over the ruin
event: `∫ in ruin, e^{−R U_τ} ∂P = e^{−R u}` (`integral_exp_atRuin_eq_exp`), where
`τ = ruinTime u Y` is the first period with a negative surplus. On paths without ruin the
stopped exponential is at most `1` and tends to `0`; on the ruin event it is constant from the
time of ruin on. Because `U_τ < 0` on the ruin event, the identity is Lundberg's inequality
with the exact constant: `P(ruin) = e^{−R u} / 𝔼[e^{−R U_τ} | ruin]` when ruin has positive
probability (`ruinProb_eq_exp_div_expAtRuin`), and in every case `P(ruin) ≤ e^{−R u}`
(`ruinProb_le_exp`).

**Ruin is certain when the mean gain is not positive.** If the increments are integrable and
`𝔼[Y₀] < 0`, the strong law gives `Uₙ / n → 𝔼[Y₀] < 0`, so the surplus eventually stays
negative: ruin from every `u` with probability one (`ruinProb_eq_one_of_mean_neg`). If
`𝔼[Y₀] = 0` and the increments are bounded, the walk is a martingale with bounded differences,
and Doob's one-sided convergence criterion (`Submartingale.bddAbove_iff_exists_tendsto`) says
that a path either converges or is unbounded above. A path that never ruins keeps the negated
walk below `u`, hence bounded above, hence convergent; then the increments vanish, which for
i.i.d. increments means `Y₀ = 0` almost surely. So for a non-degenerate walk with mean zero and
bounded increments, ruin from every `u` has probability one
(`ruinProb_eq_one_of_mean_eq_zero_of_bounded`). Without boundedness, the zero-mean case needs
the recurrence theory of random walks, which Mathlib does not have at this pin.

## Main definitions

* `MathFinLib.ruinTime u Y`: the first period `n` with `surplus u Y n ω < 0`, `0` when there is
  none (junk there: the statements about it are made on the ruin event).

## Main results

* `MathFinLib.integral_exp_atRuin_eq_exp`: the stopped exponential integrates to `e^{−R u}`
  over the ruin event.
* `MathFinLib.ruinProb_eq_exp_div_expAtRuin`: `P(ruin) = e^{−R u} / 𝔼[e^{−R U_τ} | ruin]` when
  ruin has positive probability.
* `MathFinLib.ruinProb_le_exp`: `P(ruin) ≤ e^{−R u}`, Lundberg's inequality.
* `MathFinLib.ruinProb_eq_one_of_mean_neg`: ruin is certain when `𝔼[Y₀] < 0`.
* `MathFinLib.ruinProb_eq_one_of_mean_eq_zero_of_bounded`: ruin is certain when `𝔼[Y₀] = 0`,
  the increments are bounded and not almost surely zero.

## References

* [S. Asmussen and H. Albrecher, *Ruin Probabilities*][AsmussenAlbrecher2010], the martingale
  method (II.3)
* [J. Spielmann, *Classification of the Bounds on the Probability of Ruin for Lévy Processes
  with Light-tailed Jumps*][Spielmann2017], Proposition 4 and Theorem 1 (A)
* [H. Guérin, M. Mandjes, J.-F. Renaud and A. B. Zotsa Ngoufack, *Insurance Risk Models in a
  Heterogeneous Time-dependent Population: Scaling Limits and Ruin Probabilities*]
  [GuerinMandjesRenaudZotsaNgoufack2026], Theorem 4.6

## Tags

ruin probability, exact ruin probability, certain ruin, Lundberg inequality, exponential
martingale, optional stopping, strong law of large numbers, collective risk theory,
MSC 91G05, MSC 60G50, JEL G22
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {Y : ℕ → Ω → ℝ} {R u : ℝ}

/-! ### The time of ruin -/

open Classical in
/-- The **time of ruin**: the first `n` with `surplus u Y n ω < 0`. The definition is total: on
the complement of the ruin event the value is the junk `0`, and the statements about the time
of ruin are made on the ruin event. -/
noncomputable def ruinTime (u : ℝ) (Y : ℕ → Ω → ℝ) (ω : Ω) : ℕ :=
  if h : ∃ n, surplus u Y n ω < 0 then Nat.find h else 0

/-- The surplus at the time of ruin is negative. -/
theorem ruinTime_lt {ω : Ω} (h : ∃ n, surplus u Y n ω < 0) :
    surplus u Y (ruinTime u Y ω) ω < 0 := by
  rw [ruinTime]
  split
  · exact Nat.find_spec h
  · exact absurd h ‹¬∃ n, surplus u Y n ω < 0›

/-- The time of ruin is no later than any period of ruin. -/
theorem ruinTime_min {n : ℕ} {ω : Ω} (hn : surplus u Y n ω < 0) :
    ruinTime u Y ω ≤ n := by
  rw [ruinTime]
  split
  · exact Nat.find_le hn
  · exact Nat.zero_le n

/-- Without ruin the time of ruin is the junk value `0`. -/
theorem ruinTime_eq_zero_of_no_ruin {ω : Ω} (h : ∀ n, 0 ≤ surplus u Y n ω) :
    ruinTime u Y ω = 0 := by
  rw [ruinTime]
  split
  · next hr =>
    exact absurd (Nat.find_spec hr) fun hx ↦ not_lt.2 (h _) hx
  · rfl

/-- On the ruin event, the time of ruin is at most `n` exactly when some period up to `n` ruins. -/
theorem ruinTime_le_iff {n : ℕ} {ω : Ω} (hruin : ∃ k, surplus u Y k ω < 0) :
    ruinTime u Y ω ≤ n ↔ ∃ k ≤ n, surplus u Y k ω < 0 := by
  refine ⟨fun hle ↦ ⟨ruinTime u Y ω, hle, ruinTime_lt hruin⟩,
    fun ⟨k, hk, hx⟩ ↦ (ruinTime_min hx).trans hk⟩

/-- The surplus walk is measurable in `ω`. -/
theorem measurable_surplus (hY : ∀ k, Measurable (Y k)) (n : ℕ) :
    Measurable fun ω ↦ surplus u Y n ω := by
  unfold surplus
  exact measurable_const.add (Finset.measurable_fun_sum _ fun k _ ↦ hY k)

/-- The ruin event `{ω | ∃ n, surplus u Y n ω < 0}` is measurable. -/
theorem measurableSet_ruin (hY : ∀ k, Measurable (Y k)) :
    MeasurableSet {ω | ∃ n, surplus u Y n ω < 0} := by
  rw [Set.ofPred_exists]
  exact MeasurableSet.iUnion fun n ↦
    measurableSet_lt (measurable_surplus hY n) measurable_const

/-- The sets where the time of ruin takes a given value are measurable. -/
theorem measurableSet_ruinTime_eq (hY : ∀ k, Measurable (Y k)) (k : ℕ) :
    MeasurableSet {ω | ruinTime u Y ω = k} := by
  have hmeas : ∀ n : ℕ, Measurable fun ω ↦ (surplus u Y n ω < 0) :=
    fun n ↦ Measurable.lt (measurable_surplus hY n) measurable_const
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hsets : {ω | ruinTime u Y ω = 0}
        = {ω | surplus u Y 0 ω < 0} ∪ {ω | ∀ n, 0 ≤ surplus u Y n ω} := by
      ext ω
      simp only [mem_union, Set.mem_ofPred_eq]
      rw [ruinTime]
      split
      · next hr =>
        constructor
        · intro h
          refine Or.inl ?_
          rw [← h]
          exact Nat.find_spec hr
        · rintro (h | hno)
          · rw [Nat.find_eq_iff]
            exact ⟨h, fun m hm _ ↦ absurd hm (Nat.not_lt_zero m)⟩
          · exact absurd hr (by rintro ⟨m, hm⟩; exact not_lt.2 (hno m) hm)
      · next hno =>
        constructor
        · exact fun _ ↦ Or.inr fun n ↦ not_lt.1 fun hlt ↦ hno ⟨n, hlt⟩
        · exact fun _ ↦ rfl
    rw [hsets]
    have hseteq : {ω | ∀ n, 0 ≤ surplus u Y n ω} = (⋃ n, {ω | surplus u Y n ω < 0})ᶜ := by
      refine Set.ext fun ω ↦ ?_
      rw [Set.mem_compl_iff, Set.mem_iUnion, not_exists]
      exact forall_congr' fun n ↦ not_lt.symm
    rw [hseteq]
    exact (measurableSet_setOfPred.mpr (hmeas 0)).union
      (MeasurableSet.compl (MeasurableSet.iUnion fun n ↦
        measurableSet_lt (measurable_surplus hY n) measurable_const))
  · have hsets : {ω | ruinTime u Y ω = k}
        = {ω | surplus u Y k ω < 0 ∧ ∀ j < k, 0 ≤ surplus u Y j ω} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      rw [ruinTime]
      split
      · next hr =>
        constructor
        · intro h
          refine ⟨?_, fun j hj ↦ ?_⟩
          · rw [← h]
            exact Nat.find_spec hr
          · exact le_of_not_gt fun hgt ↦ absurd hgt (Nat.find_min hr (by rw [h]; exact hj))
        · rintro ⟨hx, hmin⟩
          rw [Nat.find_eq_iff]
          exact ⟨hx, fun m hm hlt ↦ absurd hlt (not_lt.2 (hmin m hm))⟩
      · next hno =>
        constructor
        · exact fun h ↦ absurd h (by omega)
        · exact fun hx ↦ absurd hx.1 fun hlt ↦ hno ⟨k, hlt⟩
    rw [hsets]
    have hsplit : {ω | surplus u Y k ω < 0 ∧ ∀ j < k, 0 ≤ surplus u Y j ω}
        = {ω | surplus u Y k ω < 0}
          ∩ ⋂ j : ℕ, ({ω | surplus u Y j ω < 0}ᶜ ∪ {ω | k ≤ j}) := by
      refine Set.ext fun ω ↦ ?_
      rw [Set.mem_inter_iff, Set.mem_iInter]
      constructor
      · rintro ⟨hx, hmin⟩
        refine ⟨hx, fun j ↦ ?_⟩
        rcases Nat.lt_or_ge j k with hj | hj
        · exact Or.inl (not_lt.2 (hmin j hj))
        · exact Or.inr hj
      · rintro ⟨hx, hmin⟩
        refine ⟨hx, fun j hj ↦ ?_⟩
        rcases hmin j with h1 | h1
        · exact not_lt.1 h1
        · exact absurd hj (not_lt.2 h1)
    rw [hsplit]
    refine MeasurableSet.inter (measurableSet_setOfPred.mpr (hmeas k)) (MeasurableSet.iInter
      fun j ↦ ?_)
    have hj2 : {x : Ω | k ≤ j} = {x : Ω | (j : ℝ) < (k : ℝ)}ᶜ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Nat.cast_lt]
      exact not_lt.symm
    rw [hj2]
    have hjm : Measurable fun _ : Ω ↦ (j : ℝ) := measurable_const
    have hkm : Measurable fun _ : Ω ↦ (k : ℝ) := measurable_const
    exact ((measurableSet_setOfPred.mpr (hmeas j)).compl).union (measurableSet_lt hjm hkm).compl

/-! ### The stopped surplus -/

/-- The **stopped time**: the first period of ruin up to `n`, and `n` when there is none. -/
private noncomputable def ruinStoppedTime (u : ℝ) (Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℕ :=
  if h : ((Finset.range (n + 1)).filter fun k ↦ surplus u Y k ω < 0).Nonempty then
    ((Finset.range (n + 1)).filter fun k ↦ surplus u Y k ω < 0).min' h
  else n

private theorem ruinStoppedTime_le (n : ℕ) (ω : Ω) : ruinStoppedTime u Y n ω ≤ n := by
  rw [ruinStoppedTime]
  split
  · next h =>
    have hmem := Finset.min'_mem ((Finset.range (n + 1)).filter
      (fun j ↦ surplus u Y j ω < 0)) h
    exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hmem).1)
  · exact le_refl n

/-- At the stopped time the surplus is negative when some period up to `n` ruins. -/
private theorem ruinStoppedTime_lt {n : ℕ} {ω : Ω} (hx : ∃ k ≤ n, surplus u Y k ω < 0) :
    surplus u Y (ruinStoppedTime u Y n ω) ω < 0 := by
  rw [ruinStoppedTime]
  split
  · next h =>
    have hmem := Finset.min'_mem ((Finset.range (n + 1)).filter
      (fun j ↦ surplus u Y j ω < 0)) h
    exact (Finset.mem_filter.mp hmem).2
  · next h =>
    exact absurd hx fun ⟨k, hk, hlt⟩ ↦ h ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (by omega), hlt⟩⟩

/-- With no period of ruin up to `n` the stopped time is `n`. -/
private theorem ruinStoppedTime_self {n : ℕ} {ω : Ω} (h : ∀ k ≤ n, 0 ≤ surplus u Y k ω) :
    ruinStoppedTime u Y n ω = n := by
  rw [ruinStoppedTime]
  split
  · next hne =>
    have hmem := Finset.min'_mem ((Finset.range (n + 1)).filter
      (fun j ↦ surplus u Y j ω < 0)) hne
    exact absurd (Finset.mem_filter.mp hmem).2
      (not_lt.2 (h _ (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hmem).1))))
  · rfl

/-- Once ruin has happened by period `n`, the stopped time is the time of ruin. -/
private theorem ruinStoppedTime_eq_ruinTime {n : ℕ} {ω : Ω} (hruin : ∃ k, surplus u Y k ω < 0)
    (hle : ruinTime u Y ω ≤ n) :
    ruinStoppedTime u Y n ω = ruinTime u Y ω := by
  rw [ruinStoppedTime]
  split
  · next h =>
    rw [Finset.min'_eq_iff]
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ruinTime_lt hruin⟩, ?_⟩
    intro b hb
    exact ruinTime_min (Finset.mem_filter.mp hb).2
  · next h =>
    refine absurd (Exists.intro (ruinTime u Y ω) (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), ruinTime_lt hruin⟩)) h

/-- The surplus is measurable against the increment filtration up to `i` once its last increment
is in the past. -/
private theorem measurable_surplus_filtration (hY : ∀ k, Measurable (Y k)) {j i : ℕ} (hji : j ≤ i) :
    Measurable[incrementFiltration Y hY i] fun ω ↦ surplus u Y j ω := by
  unfold surplus
  refine measurable_const.add (Finset.measurable_fun_sum _ fun k hk ↦ ?_)
  exact (comap_measurable (Y k)).mono
    (le_iSup₂ (f := fun k (_ : k ∈ Set.Iio i) ↦ MeasurableSpace.comap (Y k) inferInstance) k
      (Set.mem_Iio.mpr (lt_of_lt_of_le (Finset.mem_range.mp hk) hji))) le_rfl

private theorem isStoppingTime_ruinStoppedTime (hY : ∀ k, Measurable (Y k)) (n : ℕ) :
    IsStoppingTime (incrementFiltration Y hY) fun ω ↦ ((ruinStoppedTime u Y n ω : ℕ) : ℕ∞) := by
  intro i
  show MeasurableSet[incrementFiltration Y hY i]
    {ω | ((ruinStoppedTime u Y n ω : ℕ) : ℕ∞) ≤ ((i : ℕ) : ℕ∞)}
  by_cases hni : n ≤ i
  · have hseteq : {ω | ((ruinStoppedTime u Y n ω : ℕ) : ℕ∞) ≤ i} = Set.univ := by
      ext ω
      exact ⟨fun _ ↦ Set.mem_univ ω, fun _ ↦ WithTop.coe_le_coe.2
        (le_trans (ruinStoppedTime_le n ω) hni)⟩
    rw [hseteq]
    exact MeasurableSet.univ
  · have hval (ω : Ω) : ((ruinStoppedTime u Y n ω : ℕ) : ℕ∞) ≤ ((i : ℕ) : ℕ∞)
        ↔ ∃ m ≤ i, surplus u Y m ω < 0 := by
      by_cases hx : ∃ k ≤ n, surplus u Y k ω < 0
      · rw [ruinStoppedTime]
        split
        · next h =>
          constructor
          · intro hle
            exact ⟨_, WithTop.coe_le_coe.mp hle,
              (Finset.mem_filter.mp (Finset.min'_mem _ h)).2⟩
          · rintro ⟨m, hm, hmlt⟩
            have hmem : ((Finset.range (n + 1)).filter
                (fun j ↦ surplus u Y j ω < 0)).Nonempty :=
              ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hmlt⟩⟩
            rw [Subsingleton.elim h hmem]
            exact WithTop.coe_le_coe.2 (le_trans (Finset.min'_le
              ((Finset.range (n + 1)).filter (fun j ↦ surplus u Y j ω < 0)) m
              (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hmlt⟩)) hm)
        · next h =>
          exact absurd hx fun ⟨k, hk, hlt⟩ ↦ h ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
            (by omega), hlt⟩⟩
      · rw [ruinStoppedTime]
        split
        · next h =>
          obtain ⟨k, hk⟩ := h
          exact absurd (Exists.intro k (And.intro (Nat.lt_succ_iff.mp
            (Finset.mem_range.mp (Finset.mem_filter.mp hk).1))
            (Finset.mem_filter.mp hk).2)) hx
        · next =>
          constructor
          · intro hle
            exact absurd (WithTop.coe_le_coe.mp hle) hni
          · rintro ⟨m, hm, hmlt⟩
            exact absurd (Exists.intro m (And.intro (le_trans hm
              (le_of_lt (not_le.mp hni))) hmlt)) hx
    have hseteq : {ω | ((ruinStoppedTime u Y n ω : ℕ) : ℕ∞) ≤ i}
        = {ω | ∃ m ≤ i, surplus u Y m ω < 0} := by
      ext ω
      exact hval ω
    rw [hseteq]
    have hseteq2 : {ω | ∃ m ≤ i, surplus u Y m ω < 0}
        = ⋃ m ∈ ((Finset.range (i + 1) : Finset ℕ) : Set ℕ), {ω | surplus u Y m ω < 0} := by
      ext ω
      rw [Set.mem_iUnion₂]
      constructor
      · rintro ⟨m, hm, hlt⟩
        exact ⟨m, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), hlt⟩
      · rintro ⟨m, hm, hlt⟩
        exact ⟨m, Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_coe.mp hm)), hlt⟩
    rw [hseteq2]
    exact MeasurableSet.biUnion (Finset.countable_toSet (Finset.range (i + 1))) fun m hm ↦
      measurableSet_lt (measurable_surplus_filtration hY
        (Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_coe.mp hm)))) measurable_const

/-- **Optional stopping for the stopped surplus**: the exponential at the stopped time has the
initial value as its mean. -/
private theorem integral_exp_stopped (u : ℝ) (hY : ∀ k, Measurable (Y k))
    (hindep : iIndepFun Y P) (hident : ∀ k, IdentDistrib (Y k) (Y 0) P P)
    (hadj : mgf (Y 0) P (-R) = 1) (n : ℕ) :
    ∫ ω, Real.exp (-R * surplus u Y (ruinStoppedTime u Y n ω) ω) ∂P = Real.exp (-R * u) := by
  have hM := lundbergExp_martingale u hY hindep hident hadj
  show ∫ ω, lundbergExp R u Y (ruinStoppedTime u Y n ω) ω ∂P = Real.exp (-R * u)
  rw [Martingale.integral_stoppedValue_eq hM (isStoppingTime_ruinStoppedTime hY n)
    (fun ω ↦ ruinStoppedTime_le n ω)]
  have h0 : lundbergExp R u Y 0 = fun ω ↦ Real.exp (-R * u) := by
    funext ω
    unfold lundbergExp surplus
    simp
  rw [h0, integral_const, probReal_univ, one_smul]

end MathFinLib
