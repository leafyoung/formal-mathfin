/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.FTAP.Continuous.ClockDeflator
import MathFinLib.Pricing.FTAP.Continuous.ClockFinancingDeflators
import MathFinLib.Probability.Martingales.LocalBracket
import MathFinLib.Probability.Martingales.Semimartingale.Compensator

/-!
# Local martingale deflators on all horizons

Finite-horizon deflators can be joined at a deterministic date. The first deflator supplies
its value at the join (including any jump there), and the second supplies the increments
thereafter, scaled by the ratio of their values at the join. Repeating this construction gives
one deflator that works on every finite horizon. No pricing law is required for this step.

## Main results

* `IsClockDeflator.mono`: a deflator works on any shorter horizon.
* `IsClockDeflator.exists_splice_horizon`: join two deflators with exact agreement through the join.
* `IsClockDeflator.exists_global_extension`: when deflators exist on every finite horizon, an
  arbitrary deflator on one horizon can keep its entire prefix.
* `exists_isClockDeflator_forall_horizon`: deflators at the positive integer horizons give a single
  deflator on every horizon.
* `IsClockDeflator.isLocalMartingale_mul_wealth_of_forall_horizon`: such a deflator also deflates
  unstopped wealth admissible on every horizon.

## References

* [H. N. Chau, A. Cosso, C. Fontana and O. Mostovyi, *Optimal investment with intermediate
  consumption under no unbounded profit with bounded risk*][ChauCossoFontanaMostovyi2017],
  Proposition 2.1 (the passage from finite-horizon deflators to one deflator on the half-line).

## Tags

local martingale deflator, deterministic horizons, localization, MSC 60G44, MSC 91G10
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

namespace MathFinLib

variable {Ω ι : Type*} [Fintype ι] {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}
  {P : Measure Ω} {S : ι → ℝ≥0 → Ω → ℝ} {M Z : ℝ≥0 → Ω → ℝ} {u v : ℝ≥0}

variable [IsFiniteMeasure P] [𝓕.IsComplete P]

/-- The same deflator works on a shorter deterministic horizon. Stop the gain at the shorter
horizon so that its admissibility extends to the longer one, then stop the deflated wealth. -/
theorem IsClockDeflator.mono (hZ : IsClockDeflator 𝓕 P S v Z) (huv : u ≤ v) :
    IsClockDeflator 𝓕 P S u Z := by
  refine ⟨hZ.adapted, hZ.cadlag, hZ.pos, hZ.one, hZ.localMartingale, ?_⟩
  intro x Y hY
  obtain ⟨H, hH⟩ := hY.exists_integrand
  have hYu : IsAdmissibleIntegral 𝓕 P S v x (fun t ↦ Y (min t u)) :=
    ⟨⟨_, by simpa only [stoppedProcess_coe_const] using
      hH.stoppedProcess (isStoppingTime_const 𝓕 u)⟩,
      hY.le.mono fun _ h t _ ↦ h _ (min_le_right t u)⟩
  let X : ℝ≥0 → Ω → ℝ := fun t ω ↦ (x + Y (min (min t v) u) ω) * Z (min t v) ω
  have hX : IsLocalMartingale X 𝓕 P := hZ.wealth x _ hYu
  have hX₀ : StronglyMeasurable[𝓕 0] (X 0) := by
    convert ((stronglyMeasurable_const (b := x)).add (hH.adapted 0)).mul (hZ.adapted 0) using 1
    funext ω
    simp only [X, zero_min, Pi.mul_apply, Pi.add_apply]
  have he : (fun t ↦ X (min t u)) = fun t ω ↦ (x + Y (min t u) ω) * Z (min t u) ω := by
    funext t ω
    have ht : min t u ≤ v := (min_le_right t u).trans huv
    simp only [X, min_eq_left ht, min_eq_left (min_le_right t u)]
  rw [← he]
  simpa only [stoppedProcess_coe_const] using
    isLocalMartingale_stoppedProcess hX hX₀ (isStoppingTime_const 𝓕 u)

private theorem localMartingale_horizon_splice
    (hM : IsLocalMartingale M 𝓕 P) (hM₀ : StronglyMeasurable[𝓕 0] (M 0))
    (hZ : IsLocalMartingale Z 𝓕 P) (hZa : StronglyAdapted 𝓕 Z) (hZc : ∀ ω, IsCadlag (Z · ω))
    {η : Ω → ℝ} (hη : StronglyMeasurable[𝓕 u] η) (hη₀ : ∀ ω, 0 ≤ η ω) :
    IsLocalMartingale (fun t ω ↦ M (min t u) ω +
      clockAtom (fun _ ↦ (u : WithTop ℝ≥0)) η t ω * (Z t ω - Z (min t u) ω)) 𝓕 P := by
  have hMu : IsLocalMartingale (fun t ↦ M (min t u)) 𝓕 P := by
    simpa only [stoppedProcess_coe_const] using
      isLocalMartingale_stoppedProcess hM hM₀ (isStoppingTime_const 𝓕 u)
  refine isLocalMartingale_add hMu ?_
  by_cases hu : u = 0
  · subst u
    have hZ₀ : IsLocalMartingale (fun t ↦ Z (min t 0)) 𝓕 P := by
      simpa only [stoppedProcess_coe_const] using
        isLocalMartingale_stoppedProcess hZ (hZa 0) (isStoppingTime_const 𝓕 (0 : ℝ≥0))
    have hD := isLocalMartingale_sub hZ hZ₀
    simpa only [clockAtom, WithTop.coe_le_coe, zero_le, ite_true, Pi.sub_apply] using
      hD.mul_of_measurable_bot hη.measurable
  · have hσ := isStoppingTime_const 𝓕 u
    have hm : hσ.measurableSpace = 𝓕 u := IsStoppingTime.measurableSpace_const 𝓕 u
    have hησ : StronglyMeasurable[hσ.measurableSpace] η := hη.mono hm.ge
    convert isLocalMartingale_clockAtom_mul_sub_stoppedProcess hZ hZa hZc hσ
      (fun _ ↦ WithTop.coe_lt_coe.2 (pos_iff_ne_zero.2 hu)) (T := u) (fun _ ↦ le_rfl)
      hησ hη₀ using 1
    funext t ω
    simp only [stoppedProcess_coe_const, Pi.mul_apply, Pi.sub_apply]

/-- Splice a deflator for `[0, u]` to one for `[0, v]`. The new deflator agrees pathwise with
`M` through `u`, including its value at a jump. From `u` onwards it almost surely agrees with `Z`
rescaled by the ratio `M u / Z u`. -/
theorem IsClockDeflator.exists_splice_horizon (hM : IsClockDeflator 𝓕 P S u M)
    (hZ : IsClockDeflator 𝓕 P S v Z) (huv : u ≤ v) :
    ∃ V, IsClockDeflator 𝓕 P S v V ∧
      (∀ t ≤ u, ∀ ω, V t ω = M t ω) ∧
      ∀ᵐ ω ∂P, ∀ t ≥ u, V t ω = (M u ω / Z u ω) * Z t ω := by
  let η (ω : Ω) : ℝ := max 0 (M u ω / Z u ω)
  have hη : StronglyMeasurable[𝓕 u] η :=
    (measurable_const.max
      ((hM.adapted u).measurable.div (hZ.adapted u).measurable)).stronglyMeasurable
  have hη₀ (ω : Ω) : 0 ≤ η ω := le_max_left _ _
  let C := clockAtom (fun _ ↦ (u : WithTop ℝ≥0)) η
  let V : ℝ≥0 → Ω → ℝ := fun t ω ↦ M (min t u) ω + C t ω * (Z t ω - Z (min t u) ω)
  have hσ := isStoppingTime_const 𝓕 u
  have hm : hσ.measurableSpace = 𝓕 u := IsStoppingTime.measurableSpace_const 𝓕 u
  have hησ : StronglyMeasurable[hσ.measurableSpace] η := hη.mono hm.ge
  have ⟨hCa, hCc⟩ : StronglyAdapted 𝓕 C ∧ ∀ ω, IsCadlag (C · ω) := by
    by_cases hu : u = 0
    · have e : C = fun _ ↦ η := by
        funext t ω
        simp only [C, clockAtom, hu, WithTop.coe_le_coe, zero_le, ite_true]
      rw [e]
      exact ⟨fun t ↦ hη.mono (𝓕.mono (hu ▸ zero_le)), fun _ ↦ .const⟩
    · have hC := isCadlagIncreasing_clockAtom hσ
        (fun _ ↦ WithTop.coe_lt_coe.2 (pos_iff_ne_zero.2 hu)) hησ hη₀
      exact ⟨hC.adapted, hC.cadlag⟩
  have hVa : StronglyAdapted 𝓕 V := fun t ↦
    let hle := 𝓕.mono (min_le_left t u)
    ((hM.adapted (min t u)).mono hle).add
      ((hCa t).mul ((hZ.adapted t).sub ((hZ.adapted (min t u)).mono hle)))
  have hVc (ω : Ω) : IsCadlag (V · ω) := by
    have hm : Monotone (fun t : ℝ≥0 ↦ min t u) := fun _ _ h ↦ min_le_min_right u h
    have hc : Continuous (fun t : ℝ≥0 ↦ min t u) := continuous_id.min continuous_const
    exact ((hM.cadlag ω).comp_of_monotone_of_continuous hm hc).add
      ((hCc ω).mul ((hZ.cadlag ω).sub ((hZ.cadlag ω).comp_of_monotone_of_continuous hm hc)))
  have hbefore (t : ℝ≥0) (ht : t ≤ u) (ω : Ω) : V t ω = M t ω := by
    simp only [V, min_eq_left ht, sub_self, mul_zero, add_zero]
  have hηeq : ∀ᵐ ω ∂P, η ω = M u ω / Z u ω := by
    filter_upwards [hM.pos, hZ.pos] with ω hm hz
    exact max_eq_right (div_pos (hm u) (hz u)).le
  have hafter : ∀ᵐ ω ∂P, ∀ t ≥ u, V t ω = η ω * Z t ω := by
    filter_upwards [hηeq, hZ.pos] with ω he hz t ht
    have hr : η ω * Z u ω = M u ω := by rw [he, div_mul_cancel₀ _ (hz u).ne']
    simp only [V, C, clockAtom, WithTop.coe_le_coe, ite_eq_left ht, min_eq_right ht, mul_sub, hr]
    ring
  have hVp : ∀ᵐ ω ∂P, ∀ t, 0 < V t ω := by
    filter_upwards [hM.pos, hZ.pos, hηeq, hafter] with ω hm hz he ha t
    rcases le_total t u with ht | ht
    · rw [hbefore t ht ω]
      exact hm t
    · rw [ha t ht, he]
      exact mul_pos (div_pos (hm u) (hz u)) (hz t)
  have hV₀ : V 0 =ᵐ[P] fun _ ↦ 1 := hM.one.mono fun ω h ↦ (hbefore 0 zero_le ω).trans h
  refine ⟨V, ⟨hVa, hVc, hVp, hV₀, localMartingale_horizon_splice hM.localMartingale
    (hM.adapted 0) hZ.localMartingale hZ.adapted hZ.cadlag hη hη₀, ?_⟩, hbefore, ?_⟩
  · intro x Y hY
    obtain ⟨_, hH⟩ := hY.exists_integrand
    have hYu : IsAdmissibleIntegral 𝓕 P S u x Y :=
      ⟨hY.exists_integrand, hY.le.mono fun _ h t ht ↦ h t (ht.trans huv)⟩
    let A : ℝ≥0 → Ω → ℝ := fun t ω ↦ (x + Y (min t u) ω) * M (min t u) ω
    let W : ℝ≥0 → Ω → ℝ := fun t ω ↦ x + Y (min t v) ω
    let B : ℝ≥0 → Ω → ℝ := fun t ω ↦ W t ω * Z (min t v) ω
    have hA₀ : StronglyMeasurable[𝓕 0] (A 0) := by
      convert ((stronglyMeasurable_const (b := x)).add (hH.adapted 0)).mul (hM.adapted 0) using 1
      funext ω
      simp only [A, zero_min, Pi.mul_apply, Pi.add_apply]
    have hm : Monotone (fun t : ℝ≥0 ↦ min t v) := fun _ _ h ↦ min_le_min_right v h
    have hc : Continuous (fun t : ℝ≥0 ↦ min t v) := continuous_id.min continuous_const
    have hWa : StronglyAdapted 𝓕 W := fun t ↦
      stronglyMeasurable_const.add ((hH.adapted (min t v)).mono (𝓕.mono (min_le_left t v)))
    have hWc (ω : Ω) : IsCadlag (W · ω) :=
      IsCadlag.const.add ((hH.cadlag ω).comp_of_monotone_of_continuous hm hc)
    have hB : IsLocalMartingale B 𝓕 P := hZ.wealth x Y hY
    have hBa : StronglyAdapted 𝓕 B := hWa.mul fun t ↦
      (hZ.adapted (min t v)).mono (𝓕.mono (min_le_left t v))
    have hBc (ω : Ω) : IsCadlag (B · ω) :=
      (hWc ω).mul ((hZ.cadlag ω).comp_of_monotone_of_continuous hm hc)
    refine isLocalMartingale_congr_ae
      (localMartingale_horizon_splice (hM.wealth x Y hYu) hA₀ hB hBa hBc hη hη₀)
      (hWa.mul fun t ↦ (hVa (min t v)).mono (𝓕.mono (min_le_left t v)))
      (fun ω ↦ (hWc ω).mul ((hVc ω).comp_of_monotone_of_continuous hm hc)) ?_
    filter_upwards [hafter] with ω ha t
    change A (min t u) ω + C t ω * (B t ω - B (min t u) ω) = W t ω * V (min t v) ω
    rcases le_total t u with ht | ht
    · simp only [A, W, min_eq_left ht, min_eq_left (ht.trans huv), sub_self, mul_zero,
        add_zero, hbefore t ht ω]
    · have he := (hbefore u le_rfl ω).symm.trans (ha u le_rfl)
      simp only [A, B, W, C, clockAtom, WithTop.coe_le_coe, ite_eq_left ht, min_eq_right ht,
        min_eq_left huv, min_self, ha _ (le_min ht huv), he]
      ring
  · filter_upwards [hηeq, hafter] with ω he hv t ht
    rw [hv t ht, he]

variable [𝓕.IsRightContinuous]

/-- Extend a finite deflator through all later dates without changing its path on the given
horizon. The other finite deflators need not be consistent. -/
theorem IsClockDeflator.exists_global_extension (hM : IsClockDeflator 𝓕 P S u M)
    (h : ∀ T : ℝ≥0, ∃ Z, IsClockDeflator 𝓕 P S T Z) :
    ∃ Z, (∀ T : ℝ≥0, IsClockDeflator 𝓕 P S T Z) ∧
      ∀ t ≤ u, ∀ ω, Z t ω = M t ω := by
  classical
  let D (n : ℕ) := { X : ℝ≥0 → Ω → ℝ // IsClockDeflator 𝓕 P S (u + n) X }
  have step (n : ℕ) (X : D n) : ∃ Y : D (n + 1),
      ∀ t ≤ u + n, ∀ ω, Y.1 t ω = X.1 t ω := by
    obtain ⟨B, hB⟩ := h (u + ((n + 1 : ℕ) : ℝ≥0))
    obtain ⟨Y, hY, he, _⟩ := X.2.exists_splice_horizon hB
      (add_le_add_right (Nat.cast_le.2 (Nat.le_succ n)) u)
    exact ⟨⟨Y, hY⟩, he⟩
  let A : ∀ n, D n := Nat.rec ⟨M, by simpa only [Nat.cast_zero, add_zero] using hM⟩
    fun n X ↦ (step n X).choose
  have hagree {i j : ℕ} (hij : i ≤ j) (t : ℝ≥0) (ht : t ≤ u + i) (ω : Ω) :
      (A j).1 t ω = (A i).1 t ω := by
    induction j, hij using Nat.le_induction with
    | base => rfl
    | succ j hij ih =>
      exact ((step j (A j)).choose_spec t
        (ht.trans (add_le_add_right (Nat.cast_le.2 hij) u)) ω).trans ih
  let Z : ℝ≥0 → Ω → ℝ := fun t ↦ (A ⌈t⌉₊).1 t
  have hZeq (n : ℕ) (t : ℝ≥0) (ht : t ≤ n) (ω : Ω) : Z t ω = (A n).1 t ω :=
    (hagree (Nat.ceil_le.2 ht) t ((Nat.le_ceil t).trans (le_add_of_nonneg_left zero_le)) ω).symm
  have hprefix (t : ℝ≥0) (ht : t ≤ u) (ω : Ω) : Z t ω = M t ω :=
    hagree (Nat.zero_le ⌈t⌉₊) t (by simpa only [Nat.cast_zero, add_zero] using ht) ω
  have hZa : StronglyAdapted 𝓕 Z := fun t ↦ (A ⌈t⌉₊).2.adapted t
  have hZc (ω : Ω) : IsCadlag (Z · ω) := by
    have hn (t : ℝ≥0) : ∃ n : ℕ, (Z · ω) =ᶠ[𝓝 t] ((A n).1 · ω) ∧ Z t ω = (A n).1 t ω := by
      let n := ⌈t⌉₊ + 1
      have ht : t < (n : ℝ≥0) := by
        simpa only [n, Nat.cast_add, Nat.cast_one] using (Nat.le_ceil t).trans_lt (lt_add_one _)
      refine ⟨n, ?_, hZeq n t ht.le ω⟩
      filter_upwards [Iio_mem_nhds ht] with s hs using hZeq n s hs.le ω
    constructor
    · intro t
      obtain ⟨n, he, het⟩ := hn t
      exact (((A n).2.cadlag ω).isRightContinuous t).congr_of_eventuallyEq
        (he.filter_mono nhdsWithin_le_nhds) het
    · intro t
      obtain ⟨n, he, _⟩ := hn t
      obtain ⟨l, hl⟩ := ((A n).2.cadlag ω).tendsto_nhdsLT t
      exact ⟨l, hl.congr' (he.symm.filter_mono nhdsWithin_le_nhds)⟩
  have hZp : ∀ᵐ ω ∂P, ∀ t, 0 < Z t ω :=
    (ae_all_iff.2 fun n ↦ (A n).2.pos).mono fun ω hω t ↦ hω ⌈t⌉₊ t
  have hZ₀ : Z 0 =ᵐ[P] fun _ ↦ 1 :=
    (A 0).2.one.mono fun ω hω ↦ (hZeq 0 0 (by simp) ω).trans hω
  have hZM : IsLocalMartingale Z 𝓕 P :=
    isLocalMartingale_of_forall_ae_eq (isLocalizingSequence_natCast 𝓕 P)
      (fun n ↦ (A n).2.localMartingale) hZa hZc fun n ↦ .of_forall fun ω t ht ↦
        hZeq n t (WithTop.coe_le_coe.1 ht) ω
  refine ⟨Z, fun T ↦ ⟨hZa, hZc, hZp, hZ₀, hZM, ?_⟩, hprefix⟩
  intro x Y hY
  obtain ⟨n, hn⟩ := exists_nat_ge T
  obtain ⟨_, hH⟩ := hY.exists_integrand
  have hn' : T ≤ u + n := hn.trans (le_add_of_nonneg_left zero_le)
  refine isLocalMartingale_congr_ae (((A n).2.mono hn').wealth x Y hY) ?_ ?_
    (.of_forall fun ω t ↦ ?_)
  · intro t
    have hle := 𝓕.mono (min_le_left t T)
    exact (stronglyMeasurable_const.add ((hH.adapted (min t T)).mono hle)).mul
      ((hZa (min t T)).mono hle)
  · intro ω
    have hm : Monotone (fun t : ℝ≥0 ↦ min t T) := fun _ _ h ↦ min_le_min_right T h
    have hc : Continuous (fun t : ℝ≥0 ↦ min t T) := continuous_id.min continuous_const
    exact (IsCadlag.const.add ((hH.cadlag ω).comp_of_monotone_of_continuous hm hc)).mul
      ((hZc ω).comp_of_monotone_of_continuous hm hc)
  · change (x + Y (min t T) ω) * (A n).1 (min t T) ω = (x + Y (min t T) ω) * Z (min t T) ω
    rw [hZeq n _ ((min_le_right t T).trans hn) ω]

/-- Finite deflators need not initially be consistent. Deflators on the positive integer
horizons give one normalized positive càdlàg deflator on the entire half-line. -/
theorem exists_isClockDeflator_forall_horizon
    (h : ∀ n : ℕ, ∃ Z, IsClockDeflator 𝓕 P S ((n + 1 : ℕ) : ℝ≥0) Z) :
    ∃ Z, ∀ T : ℝ≥0, IsClockDeflator 𝓕 P S T Z := by
  have hf (T : ℝ≥0) : ∃ Z, IsClockDeflator 𝓕 P S T Z := by
    obtain ⟨n, hn⟩ := exists_nat_ge T
    obtain ⟨Z, hZ⟩ := h n
    exact ⟨Z, hZ.mono (hn.trans (Nat.cast_le.2 (Nat.le_succ _)))⟩
  obtain ⟨M, hM⟩ := hf 0
  obtain ⟨Z, hZ, _⟩ := hM.exists_global_extension hf
  exact ⟨Z, hZ⟩

omit [𝓕.IsComplete P] in
/-- A single deflator on every finite horizon makes the unstopped product with wealth a local
martingale, provided that the gain is admissible on every horizon. -/
theorem IsClockDeflator.isLocalMartingale_mul_wealth_of_forall_horizon
    (hZ : ∀ T : ℝ≥0, IsClockDeflator 𝓕 P S T Z) {x : ℝ} {Y : ℝ≥0 → Ω → ℝ}
    (hY : ∀ T : ℝ≥0, IsAdmissibleIntegral 𝓕 P S T x Y) :
    IsLocalMartingale (fun t ω ↦ (x + Y t ω) * Z t ω) 𝓕 P := by
  obtain ⟨_, hH⟩ := (hY 0).exists_integrand
  refine isLocalMartingale_of_forall_ae_eq (isLocalizingSequence_natCast 𝓕 P)
    (fun n ↦ (hZ n).wealth x Y (hY n))
    (fun t ↦ (stronglyMeasurable_const.add (hH.adapted t)).mul ((hZ 0).adapted t))
    (fun ω ↦ (IsCadlag.const.add (hH.cadlag ω)).mul ((hZ 0).cadlag ω))
    (fun n ↦ .of_forall fun ω t ht ↦ ?_)
  simp only [min_eq_left (WithTop.coe_le_coe.1 ht)]

end MathFinLib
