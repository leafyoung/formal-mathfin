/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.FTAP.NondominatedProductMarket
import MathFinLib.Probability.Analysis.MeasurableCluster

/-!
# Local no arbitrage from global no arbitrage

At a history `a`, the one-date holdings with no loss under any allowed law form a closed set. It has
a dense sequence of universally measurable selections: for each ball of a countable base, the
histories whose set meets the ball are cut out by countably many null tests, and a measurable
cluster point of approximate choices gives a member. So the histories with a one-date arbitrage
form a universally measurable set, and no arbitrage of the market with finitely many dates forces
this set to be null under every prior.

## Main definitions

* `Nondominated.noLossCone`: the one-date holdings with nonnegative gain under every allowed law.
* `Nondominated.NoDynamicArbitrage`: a predictable strategy with no loss under any prior has no
  gain under any prior.

## Main results

* `Nondominated.exists_dense_noLossCone`: universally measurable selections dense in the cone.
* `MeasureTheory.exists_measure_inner_pos_of_mem_closure`: a gain with positive mass stays so for
  some holding of a countable family dense near it.
* `Nondominated.localNoArbitrage_of_predictable`: the histories with local no arbitrage form a
  universally measurable set of full measure.
* `Nondominated.NoDynamicArbitrage.localNoArbitrage`: the same from no arbitrage of the market
  over `N` dates.

## References

* [B. Bouchard and M. Nutz, *Arbitrage and duality in nondominated
  discrete-time models*][BouchardNutz2015], Theorem 4.5 and Lemma 4.6.

## Tags

nondominated priors, quasi-sure no arbitrage, measurable selection, MSC 91G20, JEL G13
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace MathFinLib.Nondominated

variable {X Ω F : Type*} [MeasurableSpace X] [MeasurableSpace Ω] [StandardBorelSpace Ω]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
  {𝒟 : Set (X × ProbabilityMeasure Ω)} {Y : X × Ω → F}

/-- The holdings whose one-date gain is nonnegative under every law allowed at the history. -/
def noLossCone (𝒟 : Set (X × ProbabilityMeasure Ω)) (Y : X × Ω → F) (a : X) : Set F :=
  {y | ∀ R : ProbabilityMeasure Ω, (a, R) ∈ 𝒟 → ∀ᵐ w ∂(R : Measure Ω), 0 ≤ inner ℝ y (Y (a, w))}

private theorem measurableSet_forall_ae_nonneg (hD : IsMeasurableAnalytic 𝒟) {g : X × Ω → ℝ}
    (hg : Measurable g) :
    MeasurableSet[universalCompletion X]
      {a | ∀ R : ProbabilityMeasure Ω, (a, R) ∈ 𝒟 → ∀ᵐ w ∂(R : Measure Ω), 0 ≤ g (a, w)} := by
  have hB : IsMeasurableAnalytic {p : X × Ω | g p < 0} :=
    (measurableSet_lt hg measurable_const).isMeasurableAnalytic
  have hbad : IsMeasurableAnalytic {a | ∃ R : ProbabilityMeasure Ω, (a, R) ∈ 𝒟 ∧
      0 < (R : Measure Ω) {w | g (a, w) < 0}} :=
    (hD.inter (hB.isUpperSemianalytic_measure_section 0)).setOf_exists
  have he : {a | ∀ R : ProbabilityMeasure Ω, (a, R) ∈ 𝒟 → ∀ᵐ w ∂(R : Measure Ω), 0 ≤ g (a, w)} =
      {a | ∃ R : ProbabilityMeasure Ω, (a, R) ∈ 𝒟 ∧
        0 < (R : Measure Ω) {w | g (a, w) < 0}}ᶜ := by
    ext a
    simp only [mem_ofPred_eq, mem_compl_iff, not_exists, not_and, ae_iff, not_le,
      pos_iff_ne_zero, not_not]
  rw [he]
  exact hbad.measurableSet_universalCompletion.compl

/-- Universally measurable selections of the no-loss cone, dense in it at every history. -/
theorem exists_dense_noLossCone (hD : IsMeasurableAnalytic 𝒟) (hY : Measurable Y) :
    ∃ y : ℕ → X → F, (∀ k, Measurable[universalCompletion X] (y k)) ∧
      (∀ k a, y k a ∈ noLossCone 𝒟 Y a) ∧
      ∀ a, noLossCone 𝒟 Y a ⊆ closure (range fun k ↦ y k a) := by
  classical
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq F
  let η (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hη (n : ℕ) : 0 < η n := by dsimp [η]; positivity
  have hη₁ (n : ℕ) : η n ≤ 1 := by
    change (1 : ℝ) / ((n : ℝ) + 1) ≤ 1
    exact (div_le_one (by positivity)).2 (le_add_of_nonneg_left (Nat.cast_nonneg n))
  have hηt : Tendsto η atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let g (n i : ℕ) (p : X × Ω) : ℝ := η n * (1 + ‖Y p‖) + inner ℝ (u i) (Y p)
  have hg (n i : ℕ) : Measurable (g n i) :=
    (measurable_const.mul (measurable_const.add hY.norm)).add (hY.const_inner (𝕜 := ℝ))
  let test (n i : ℕ) (a : X) : Prop :=
    ∀ R : ProbabilityMeasure Ω, (a, R) ∈ 𝒟 → ∀ᵐ w ∂(R : Measure Ω), 0 ≤ g n i (a, w)
  have htest (n i : ℕ) : MeasurableSet[universalCompletion X] {a | test n i a} :=
    measurableSet_forall_ae_nonneg hD (hg n i)
  have hball (j m : ℕ) : ∃ y : X → F, Measurable[universalCompletion X] y ∧
      (∀ a, y a ∈ noLossCone 𝒟 Y a) ∧
      ∀ a, (∃ z ∈ noLossCone 𝒟 Y a, ‖z - u j‖ < η m) → ‖y a - u j‖ ≤ η m := by
    let good (a : X) (n i : ℕ) : Prop := ‖u i - u j‖ ≤ η m + η n ∧ test n i a
    have hgood (n i : ℕ) : MeasurableSet[universalCompletion X] {a | good a n i} := by
      by_cases h : ‖u i - u j‖ ≤ η m + η n
      · simpa only [good, h, true_and] using htest n i
      · simp [good, h]
    let A : Set X := {a | ∀ n, ∃ i, good a n i}
    have hA : MeasurableSet[universalCompletion X] A := by
      have he : A = ⋂ n, ⋃ i, {a | good a n i} := by
        ext a
        simp only [A, mem_ofPred_eq, mem_iInter, mem_iUnion]
      rw [he]
      exact .iInter fun n ↦ .iUnion fun i ↦ hgood n i
    have hex (a : X) (n : ℕ) : ∃ i, a ∈ A → good a n i := by
      by_cases ha : a ∈ A
      · obtain ⟨i, hi⟩ := ha n
        exact ⟨i, fun _ ↦ hi⟩
      · exact ⟨0, fun h ↦ (ha h).elim⟩
    have hidx (n : ℕ) : Measurable[universalCompletion X] fun a ↦ Nat.find (hex a n) := by
      refine @measurable_find X (universalCompletion X) (fun a i ↦ a ∈ A → good a n i) _
        (fun a ↦ hex a n) fun i ↦ ?_
      have he : {a | a ∈ A → good a n i} = Aᶜ ∪ {a | good a n i} := by
        ext a
        simp only [mem_ofPred_eq, mem_union, mem_compl_iff, imp_iff_not_or]
      rw [he]
      exact hA.compl.union (hgood n i)
    let w (n : ℕ) (a : X) : F := if a ∈ A then u (Nat.find (hex a n)) else 0
    have hw (n : ℕ) : Measurable[universalCompletion X] (w n) :=
      Measurable.ite hA ((measurable_of_countable u).comp (hidx n)) measurable_const
    have hwA (n : ℕ) (a : X) (ha : a ∈ A) : good a n (Nat.find (hex a n)) ∧
        w n a = u (Nat.find (hex a n)) := ⟨Nat.find_spec (hex a n) ha, ite_eq_left ha⟩
    have hbdd (a : X) : Bornology.IsBounded (range fun n ↦ w n a) := by
      refine (Metric.isBounded_closedBall (x := (0 : F)) (r := ‖u j‖ + η m + 1)).subset ?_
      rintro _ ⟨n, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      change ‖w n a‖ ≤ ‖u j‖ + η m + 1
      by_cases ha : a ∈ A
      · obtain ⟨⟨hd, -⟩, he⟩ := hwA n a ha
        rw [he]
        have := norm_le_norm_add_norm_sub' (u (Nat.find (hex a n))) (u j)
        linarith only [this, hd, hη₁ n]
      · simp only [w, ite_eq_right ha, norm_zero]
        positivity
    obtain ⟨y, hym, hy⟩ := exists_measurable_mapClusterPt (m := universalCompletion X) w hw hbdd
    have hyA (a : X) (ha : a ∈ A) : ‖y a - u j‖ ≤ η m ∧ y a ∈ noLossCone 𝒟 Y a := by
      obtain ⟨ψ, hlim, hψ⟩ := (hy a).exists_seq_tendsto
      have hsmall : Tendsto (fun k ↦ η (ψ k)) atTop (𝓝 0) := hηt.comp hψ
      refine ⟨?_, fun R hR ↦ ?_⟩
      · have h₁ : Tendsto (fun k ↦ ‖w (ψ k) a - u j‖) atTop (𝓝 ‖y a - u j‖) :=
          (hlim.sub_const (u j)).norm
        have h₂ : Tendsto (fun k ↦ η m + η (ψ k)) atTop (𝓝 (η m)) := by
          simpa only [add_zero] using tendsto_const_nhds.add hsmall
        refine le_of_tendsto_of_tendsto' h₁ h₂ fun k ↦ ?_
        obtain ⟨⟨hd, -⟩, he⟩ := hwA (ψ k) a ha
        rw [he]
        exact hd
      · have hall : ∀ᵐ ω ∂(R : Measure Ω), ∀ n, 0 ≤ g n (Nat.find (hex a n)) (a, ω) :=
          ae_all_iff.2 fun n ↦ (hwA n a ha).1.2 R hR
        filter_upwards [hall] with ω hω
        have hgain : Continuous (fun θ : F ↦ inner ℝ θ (Y (a, ω))) :=
          continuous_id.inner continuous_const
        have hval : Tendsto (fun k ↦ η (ψ k) * (1 + ‖Y (a, ω)‖) +
            inner ℝ (w (ψ k) a) (Y (a, ω))) atTop (𝓝 (inner ℝ (y a) (Y (a, ω)))) := by
          simpa only [zero_mul, zero_add, Function.comp_def] using
            (hsmall.mul_const (1 + ‖Y (a, ω)‖)).add (hgain.continuousAt.tendsto.comp hlim)
        refine ge_of_tendsto' hval fun k ↦ ?_
        rw [(hwA (ψ k) a ha).2]
        exact hω (ψ k)
    have hyn (a : X) (ha : a ∉ A) : y a = 0 := by
      obtain ⟨ψ, hlim, -⟩ := (hy a).exists_seq_tendsto
      refine tendsto_nhds_unique hlim ?_
      have he : (fun n ↦ w n a) ∘ ψ = fun _ ↦ (0 : F) := funext fun k ↦ ite_eq_right ha
      rw [he]
      exact tendsto_const_nhds
    refine ⟨y, hym, fun a ↦ ?_, fun a ⟨z, hz, hzj⟩ ↦ ?_⟩
    · by_cases ha : a ∈ A
      · exact (hyA a ha).2
      · rw [hyn a ha]
        exact fun R _ ↦ ae_of_all _ fun ω ↦ by simp
    · refine (hyA a fun n ↦ ?_).1
      obtain ⟨i, hi⟩ := Metric.denseRange_iff.1 hu z (η n) (hη n)
      have hd : ‖z - u i‖ < η n := by simpa only [dist_eq_norm] using hi
      refine ⟨i, ?_, fun R hR ↦ ?_⟩
      · calc
          ‖u i - u j‖ ≤ ‖u i - z‖ + ‖z - u j‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ η n + η m := add_le_add (by rw [norm_sub_rev]; exact hd.le) hzj.le
          _ = η m + η n := add_comm _ _
      · filter_upwards [hz R hR] with ω hω
        have hi' : inner ℝ (z - u i) (Y (a, ω)) ≤ η n * (1 + ‖Y (a, ω)‖) :=
          (real_inner_le_norm _ _).trans
            ((mul_le_mul_of_nonneg_right hd.le (norm_nonneg _)).trans
              (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (hη n).le))
        rw [inner_sub_left] at hi'
        change 0 ≤ η n * (1 + ‖Y (a, ω)‖) + inner ℝ (u i) (Y (a, ω))
        linarith only [hω, hi']
  choose y hym hyc hyd using hball
  refine ⟨fun k ↦ y k.unpair.1 k.unpair.2, fun k ↦ hym _ _, fun k a ↦ hyc _ _ a,
    fun a z hz ↦ Metric.mem_closure_iff.2 fun ε hε ↦ ?_⟩
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hε)
  change η m < ε / 2 at hm
  obtain ⟨j, hj⟩ := Metric.denseRange_iff.1 hu z (η m) (hη m)
  have hzj : ‖z - u j‖ < η m := by simpa only [dist_eq_norm] using hj
  have hyj := hyd j m a ⟨z, hz, hzj⟩
  refine ⟨_, ⟨Nat.pair j m, rfl⟩, ?_⟩
  simp only [Nat.unpair_pair, dist_eq_norm]
  calc
    ‖z - y j m a‖ ≤ ‖z - u j‖ + ‖u j - y j m a‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < η m + η m := add_lt_add_of_lt_of_le hzj (by rw [norm_sub_rev]; exact hyj)
    _ < ε := by linarith only [hm]

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
/-- A gain that is positive with positive mass stays so for some holding of any countable family
whose closure contains the holding. -/
theorem _root_.MeasureTheory.exists_measure_inner_pos_of_mem_closure {E ι : Type*}
    [MeasurableSpace E] [Countable ι] {μ : Measure E} {Z : E → F} {z : F} {y : ι → F}
    (hz : z ∈ closure (range y)) (hpos : 0 < μ {w | 0 < inner ℝ z (Z w)}) :
    ∃ k, 0 < μ {w | 0 < inner ℝ (y k) (Z w)} := by
  refine exists_measure_pos_of_not_measure_iUnion_null fun h ↦
    hpos.ne' (measure_mono_null (fun w hw ↦ ?_) h)
  obtain ⟨_, hk, k, rfl⟩ := mem_closure_iff.1 hz {x | 0 < inner ℝ x (Z w)}
    (isOpen_lt continuous_const (continuous_id.inner continuous_const)) hw
  exact mem_iUnion.2 ⟨k, hk⟩

/-- Suppose every universally measurable holding in the no-loss cone has no gain under the priors
extended by one date. Then the histories with local no arbitrage form a universally measurable set
which is full under every prior on histories. -/
theorem localNoArbitrage_of_predictable [Nonempty Ω] (hD : IsMeasurableAnalytic 𝒟)
    (hne : ∀ a, ({R | (a, R) ∈ 𝒟} : Set (ProbabilityMeasure Ω)).Nonempty)
    (hY : Measurable Y) {priors : Set (ProbabilityMeasure X)}
    (hNA : ∀ H : X → F, Measurable[universalCompletion X] H → (∀ a, H a ∈ noLossCone 𝒟 Y a) →
      ∀ P ∈ priors, ∀ (κ : Kernel X Ω) [IsMarkovKernel κ],
        (∀ᵐ a ∂(P : Measure X), (a, (⟨κ a, inferInstance⟩ : ProbabilityMeasure Ω)) ∈ 𝒟) →
        ∀ᵐ p ∂((P : Measure X) ⊗ₘ κ), inner ℝ (H p.1) (Y p) = 0) :
    MeasurableSet[universalCompletion X]
        {a | NoArbitrage {R | (a, R) ∈ 𝒟} (fun w ↦ Y (a, w))} ∧
      ∀ P ∈ priors, ∀ᵐ a ∂(P : Measure X),
        NoArbitrage {R | (a, R) ∈ 𝒟} (fun w ↦ Y (a, w)) := by
  classical
  obtain ⟨y, hym, hyc, hyd⟩ := exists_dense_noLossCone hD hY
  let B (k : ℕ) : Set X := {a | ∃ R : ProbabilityMeasure Ω, (a, R) ∈ 𝒟 ∧
    0 < (R : Measure Ω) {w | 0 < inner ℝ (y k a) (Y (a, w))}}
  have heq : {a | NoArbitrage {R | (a, R) ∈ 𝒟} (fun w ↦ Y (a, w))} = (⋃ k, B k)ᶜ := by
    ext a
    simp only [mem_ofPred_eq, mem_compl_iff, mem_iUnion, not_exists]
    constructor
    · rintro h k ⟨R, hR, hpos⟩
      have h0 := h (y k a) (fun R hR ↦ hyc k a R hR) R hR
      refine hpos.ne' (measure_mono_null (fun w hw ↦ ?_) (ae_iff.1 h0))
      exact (ne_of_gt hw : inner ℝ (y k a) (Y (a, w)) ≠ 0)
    · intro h θ hθ R hR
      have hθc : θ ∈ noLossCone 𝒟 Y a := fun R hR ↦ hθ R hR
      have hz : (R : Measure Ω) {w | 0 < inner ℝ θ (Y (a, w))} = 0 := by
        by_contra hpos
        obtain ⟨k, hk⟩ :=
          exists_measure_inner_pos_of_mem_closure (hyd a hθc) (pos_iff_ne_zero.2 hpos)
        exact h k ⟨R, hR, hk⟩
      filter_upwards [hθ R hR, measure_eq_zero_iff_ae_notMem.1 hz] with w h₁ h₂
      exact le_antisymm (le_of_not_gt h₂) h₁
  -- Under a given law on histories, `B k` agrees with an analytic set.
  have hBorel (k : ℕ) (μ : Measure X) [IsProbabilityMeasure μ] :
      ∃ W : Set (X × ProbabilityMeasure Ω), IsMeasurableAnalytic W ∧ W ⊆ 𝒟 ∧
        (∀ᵐ a ∂μ, a ∈ B k ↔ a ∈ Prod.fst '' W) ∧
        ∀ᵐ a ∂μ, ∀ R, (a, R) ∈ W → 0 < (R : Measure Ω) {w | 0 < inner ℝ (y k a) (Y (a, w))} := by
    have hk := measurable_universalCompletion_iff.1 (hym k) μ inferInstance
    let y' := hk.mk (y k)
    have hC : IsMeasurableAnalytic {p : X × Ω | 0 < inner ℝ (y' p.1) (Y p)} :=
      (measurableSet_lt measurable_const
        ((hk.measurable_mk.comp measurable_fst).inner hY)).isMeasurableAnalytic
    refine ⟨𝒟 ∩ {p | 0 < (p.2 : Measure Ω) {w | 0 < inner ℝ (y' p.1) (Y (p.1, w))}},
      hD.inter (hC.isUpperSemianalytic_measure_section 0), inter_subset_left, ?_, ?_⟩
    · filter_upwards [hk.ae_eq_mk] with a ha
      change y k a = y' a at ha
      constructor
      · rintro ⟨R, hR, hpos⟩
        rw [ha] at hpos
        exact ⟨(a, R), ⟨hR, hpos⟩, rfl⟩
      · rintro ⟨⟨b, R⟩, ⟨hR, hpos⟩, rfl⟩
        refine ⟨R, hR, ?_⟩
        rw [ha]
        exact hpos
    · filter_upwards [hk.ae_eq_mk] with a ha R hR
      change y k a = y' a at ha
      rw [ha]
      exact hR.2
  have hBm (k : ℕ) : MeasurableSet[universalCompletion X] (B k) := by
    refine measurableSet_familyCompletion.2 fun μ (_ : IsProbabilityMeasure μ) ↦ ?_
    obtain ⟨W, hW, -, hBW, -⟩ := hBorel k μ
    have himg : IsMeasurableAnalytic (Prod.fst '' W) := by
      have he : Prod.fst '' W = {a | ∃ R, (a, R) ∈ W} := by
        ext a
        simp
      rw [he]
      exact hW.setOf_exists
    exact (nullMeasurableSet_of_universalCompletion himg.measurableSet_universalCompletion).congr
      (show Prod.fst '' W =ᵐ[μ] B k from hBW.mono fun _ h ↦ h.symm)
  refine ⟨heq ▸ (MeasurableSet.iUnion hBm).compl, fun P hP ↦ ?_⟩
  have hnull : ∀ᵐ a ∂(P : Measure X), ∀ k, a ∉ B k := by
    refine ae_all_iff.2 fun k ↦ ?_
    obtain ⟨W, hW, hWD, hBW, hWpos⟩ := hBorel k (P : Measure X)
    let : Nonempty (ProbabilityMeasure Ω) :=
      ⟨⟨Measure.dirac (Classical.arbitrary Ω), inferInstance⟩⟩
    obtain ⟨R₁, hR₁m, hR₁⟩ := hW.exists_selection
    obtain ⟨R₀, hR₀m, hR₀⟩ := hD.exists_selection
    have himg : MeasurableSet[universalCompletion X] (Prod.fst '' W) := by
      have he : Prod.fst '' W = {a | ∃ R, (a, R) ∈ W} := by
        ext a
        simp
      rw [he]
      exact hW.setOf_exists.measurableSet_universalCompletion
    let R (a : X) : ProbabilityMeasure Ω := if a ∈ Prod.fst '' W then R₁ a else R₀ a
    have hRm : Measurable[universalCompletion X] R := Measurable.ite himg hR₁m hR₀m
    have hRa := measurable_universalCompletion_iff.1 hRm (P : Measure X) P.2
    let R' := hRa.mk R
    let κ : Kernel X Ω := ⟨fun a ↦ (R' a : Measure Ω),
      measurable_subtype_coe.comp hRa.measurable_mk⟩
    let : IsMarkovKernel κ := ⟨fun a ↦ (R' a).2⟩
    have hκR : ∀ᵐ a ∂(P : Measure X),
        (⟨κ a, inferInstance⟩ : ProbabilityMeasure Ω) = R a := hRa.ae_eq_mk.mono fun a ha ↦
      ProbabilityMeasure.toMeasure_injective
        (congrArg (fun s : ProbabilityMeasure Ω ↦ (s : Measure Ω)) ha.symm)
    have hvalid : ∀ᵐ a ∂(P : Measure X),
        (a, (⟨κ a, inferInstance⟩ : ProbabilityMeasure Ω)) ∈ 𝒟 := by
      filter_upwards [hκR] with a ha
      rw [ha]
      by_cases h : a ∈ Prod.fst '' W
      · simp only [R, ite_eq_left h]
        exact hWD (hR₁ a h)
      · simp only [R, ite_eq_right h]
        obtain ⟨T, hT⟩ := hne a
        exact hR₀ a ⟨(a, T), hT, rfl⟩
    have hzero := Measure.ae_ae_of_ae_compProd
      (hNA (y k) (hym k) (hyc k) P hP κ hvalid)
    filter_upwards [hzero, hκR, hBW, hWpos] with a h0 hκa hab hpos hak
    have hi := hab.1 hak
    have hRa' : R a = R₁ a := ite_eq_left hi
    have hp := hpos (R₁ a) (hR₁ a hi)
    have hκa' : κ a = (R₁ a : Measure Ω) :=
      congrArg (fun s : ProbabilityMeasure Ω ↦ (s : Measure Ω)) (hκa.trans hRa')
    rw [hκa'] at h0
    refine hp.ne' (measure_mono_null (fun w hw ↦ ?_) (ae_iff.1 h0))
    exact (ne_of_gt hw : inner ℝ (y k a) (Y (a, w)) ≠ 0)
  filter_upwards [hnull] with a ha
  have : a ∈ (⋃ k, B k)ᶜ := by simpa only [mem_compl_iff, mem_iUnion, not_exists] using ha
  rw [← heq] at this
  exact this

/-! ### Markets with several dates -/

variable {𝒟 : ∀ t, Set ((Fin t → Ω) × ProbabilityMeasure Ω)} {Y : ∀ t, (Fin t → Ω) × Ω → F}

/-- No arbitrage over `n` dates: a predictable strategy whose gain is nonnegative under every prior
has no gain under any prior. -/
def NoDynamicArbitrage (𝒟 : ∀ t, Set ((Fin t → Ω) × ProbabilityMeasure Ω))
    (Y : ∀ t, (Fin t → Ω) × Ω → F) (n : ℕ) : Prop :=
  ∀ H : ∀ t, (Fin t → Ω) → F, (∀ t, Measurable[universalCompletion (Fin t → Ω)] (H t)) →
    (∀ P ∈ productPriors 𝒟 n, ∀ᵐ ω ∂(P : Measure (Fin n → Ω)), 0 ≤ gain Y H n ω) →
    ∀ P ∈ productPriors 𝒟 n, ∀ᵐ ω ∂(P : Measure (Fin n → Ω)), gain Y H n ω = 0

variable [Nonempty Ω]

omit [FiniteDimensional ℝ F] [BorelSpace F] in
/-- No arbitrage over `n + 1` dates implies no arbitrage over the first `n`. -/
theorem NoDynamicArbitrage.of_succ (hD : ∀ t, IsMeasurableAnalytic (𝒟 t))
    (hne : ∀ t a, ({R | (a, R) ∈ 𝒟 t} : Set (ProbabilityMeasure Ω)).Nonempty) {n : ℕ}
    (hNA : NoDynamicArbitrage 𝒟 Y (n + 1)) : NoDynamicArbitrage 𝒟 Y n := by
  classical
  intro H hH hpos P hP
  let H' := Function.update H n 0
  have hH' (t : ℕ) : Measurable[universalCompletion (Fin t → Ω)] (H' t) := by
    by_cases h : t = n
    · subst h
      simp only [H', Function.update_self]
      exact @measurable_const F (Fin t → Ω) _ (universalCompletion _) 0
    · simp only [H', Function.update_of_ne h]
      exact hH t
  have hg (a : Fin n → Ω) (w : Ω) : gain Y H' (n + 1) (Fin.snoc a w) = gain Y H n a := by
    rw [gain_snoc, gain_congr (H' := H) (fun t ht ↦ Function.update_of_ne ht.ne _ _)]
    simp only [H', Function.update_self, Pi.zero_apply, inner_zero_left, add_zero]
  have hpos' : ∀ R ∈ productPriors 𝒟 (n + 1), ∀ᵐ ω ∂(R : Measure (Fin (n + 1) → Ω)),
      0 ≤ gain Y H' (n + 1) ω := by
    intro R hR
    obtain ⟨Q, hQ, he⟩ := exists_productPriors_init hR
    have h := hpos Q hQ
    rw [← he] at h
    filter_upwards [ae_of_ae_map (measurable_finInit n).aemeasurable h] with ω hω
    rw [← Fin.snoc_init_self ω, hg]
    exact hω
  obtain ⟨R, hR, he⟩ := exists_productPriors_succ hD hne hP
  have h0 := hNA H' hH' hpos' R hR
  obtain ⟨S, ⟨Q, hQ, κ, _, hκ, hS⟩, hSR⟩ := hR
  have hQP : (Q : Measure (Fin n → Ω)) = P := by
    rw [← he, ← hSR]
    change _ = ((S : Measure _).map (snocEquiv Ω n)).map Fin.init
    rw [map_finInit_map_snocEquiv, hS]
    exact (Measure.fst_compProd _ _).symm
  rw [← hSR] at h0
  have h2 := (snocEquiv Ω n).measurableEmbedding.ae_map_iff.1 h0
  rw [hS] at h2
  rw [← hQP]
  filter_upwards [Measure.ae_ae_of_ae_compProd h2] with a ha
  obtain ⟨w, hw⟩ := ha.exists
  rw [snocEquiv_apply, hg] at hw
  exact hw

/-- No arbitrage of the market over `N` dates gives local no arbitrage at almost every history of
every date before `N`, and the set of those histories is universally measurable. -/
theorem NoDynamicArbitrage.localNoArbitrage (hD : ∀ t, IsMeasurableAnalytic (𝒟 t))
    (hne : ∀ t a, ({R | (a, R) ∈ 𝒟 t} : Set (ProbabilityMeasure Ω)).Nonempty)
    (hY : ∀ t, Measurable (Y t)) {t N : ℕ} (ht : t < N) (hNA : NoDynamicArbitrage 𝒟 Y N) :
    MeasurableSet[universalCompletion (Fin t → Ω)]
        {a | NoArbitrage {R | (a, R) ∈ 𝒟 t} (fun w ↦ Y t (a, w))} ∧
      ∀ P ∈ productPriors 𝒟 t, ∀ᵐ a ∂(P : Measure (Fin t → Ω)),
        NoArbitrage {R | (a, R) ∈ 𝒟 t} (fun w ↦ Y t (a, w)) := by
  classical
  have hsucc : NoDynamicArbitrage 𝒟 Y (t + 1) := by
    have h (d : ℕ) : NoDynamicArbitrage 𝒟 Y (t + 1 + d) → NoDynamicArbitrage 𝒟 Y (t + 1) := by
      induction d with
      | zero => exact id
      | succ d ih => exact fun h ↦ ih (h.of_succ hD hne)
    exact h (N - (t + 1)) (by rwa [Nat.add_sub_cancel' (Nat.succ_le_of_lt ht)])
  refine localNoArbitrage_of_predictable (hD t) (hne t) (hY t) fun H hH hcone P hP κ _ hκ ↦ ?_
  let H' := Function.update (0 : ∀ s, (Fin s → Ω) → F) t H
  have hH' (s : ℕ) : Measurable[universalCompletion (Fin s → Ω)] (H' s) := by
    by_cases h : s = t
    · subst h
      simp only [H', Function.update_self]
      exact hH
    · simp only [H', Function.update_of_ne h]
      exact @measurable_const F (Fin s → Ω) _ (universalCompletion _) 0
  have hzero (a : Fin t → Ω) : gain Y H' t a = 0 := by
    rw [gain_congr (H' := 0) (fun s hs ↦ Function.update_of_ne hs.ne _ _), gain_eq_sum]
    simp only [Pi.zero_apply, inner_zero_left, Finset.sum_const_zero]
  have hg (a : Fin t → Ω) (w : Ω) :
      gain Y H' (t + 1) (Fin.snoc a w) = inner ℝ (H a) (Y t (a, w)) := by
    rw [gain_snoc, hzero, zero_add]
    simp only [H', Function.update_self]
  have hpos : ∀ R ∈ productPriors 𝒟 (t + 1), ∀ᵐ ω ∂(R : Measure (Fin (t + 1) → Ω)),
      0 ≤ gain Y H' (t + 1) ω := by
    rintro _ ⟨S, ⟨Q, hQ, η, _, hη, hS⟩, rfl⟩
    refine (snocEquiv Ω t).measurableEmbedding.ae_map_iff.2 ?_
    rw [hS]
    have hm : Measurable[universalCompletion ((Fin t → Ω) × Ω)]
        (fun p : (Fin t → Ω) × Ω ↦ inner ℝ (H p.1) (Y t p)) :=
      (hH.comp (measurable_universalCompletion measurable_fst)).inner
        ((hY t).mono le_universalCompletion le_rfl)
    have h := (Measure.ae_compProd_iff_of_nullMeasurableSet (P := (Q : Measure (Fin t → Ω)))
      (κ := η) (nullMeasurableSet_of_universalCompletion
        (measurableSet_le (@measurable_const ℝ _ _ (universalCompletion _) 0) hm))).2 (by
        filter_upwards [hη] with a ha
        exact hcone a ⟨η a, inferInstance⟩ ha)
    filter_upwards [h] with p hp
    rw [snocEquiv_apply, hg]
    exact hp
  let S : ProbabilityMeasure ((Fin t → Ω) × Ω) :=
    ⟨(P : Measure (Fin t → Ω)) ⊗ₘ κ, inferInstance⟩
  have hR : S.map (snocEquiv Ω t) ∈ productPriors 𝒟 (t + 1) :=
    ⟨S, ⟨P, hP, κ, inferInstance, hκ, rfl⟩, rfl⟩
  have h0 := hsucc H' hH' hpos _ hR
  filter_upwards [(snocEquiv Ω t).measurableEmbedding.ae_map_iff.1 h0] with p hp
  rwa [snocEquiv_apply, hg] at hp

end MathFinLib.Nondominated
