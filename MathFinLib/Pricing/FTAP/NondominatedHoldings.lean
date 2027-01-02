/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.FTAP.NondominatedSemistatic
import MathFinLib.Probability.Analysis.MeasurableCluster

/-!
# Universally measurable one-step holdings

For upper semianalytic continuation values and Borel gains, project each candidate's violation
at rational cash levels before comparing them with universally measurable cash. For bounded
gains, positive cash slack gives a feasible candidate from a dense sequence. For general gains,
a norm-weighted slack gives bounded approximating holdings at each history. A measurable
cluster point removes that slack.

## Main results

* `Nondominated.exists_universallyMeasurable_exact_holding`: selects an exact hedge at every
  history without a uniform gain bound, whenever there is an exact hedge in every fibre.
* `Nondominated.exists_universallyMeasurable_holding`: the bounded-gain Borel selector with cash
  slack.
* `Nondominated.exists_universallyMeasurable_holding_of_upperExpectation_le`: obtains the same
  selection from the local dual threshold for a Borel continuation.

## References

* [B. Bouchard and M. Nutz, *Arbitrage and duality in nondominated
  discrete-time models*][BouchardNutz2015], §§3–4.
* [D. P. Bertsekas and S. E. Shreve, *Stochastic Optimal Control: The Discrete-Time
  Case*][BertsekasShreve1978], §7.5.

## Tags

nondominated priors, superhedging, quasi-sure, measurable selection, MSC 91G20, JEL G13
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace MathFinLib.Nondominated

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
  {𝒟 : Set (X × ProbabilityMeasure Ω)} {Y : X × Ω → F} {f : X × Ω → ℝ} {c : X → ℝ}

private theorem measurableSet_holding_feasible
    (h𝒟 : IsMeasurableAnalytic 𝒟) (hf : IsUpperSemianalytic f)
    (hc : Measurable[universalCompletion X] c) {g : X × Ω → ℝ} (hg : Measurable g) :
    MeasurableSet[universalCompletion X] {a | ∀ P : ProbabilityMeasure Ω, (a, P) ∈ 𝒟 →
      ∀ᵐ ω ∂(P : Measure Ω), f (a, ω) ≤ c a + g (a, ω)} := by
  let B (q : ℚ) : Set (X × Ω) := {p | (q : ℝ) + g p < f p}
  have hB (q : ℚ) : IsMeasurableAnalytic (B q) := by
    have hq : Measurable (fun p : X × Ω ↦ (q : ℝ) + g p) := measurable_const.add hg
    have hsub := hf.map (Φ := fun p r ↦ r - ((q : ℝ) + g p))
      (show Measurable (fun p : (X × Ω) × ℝ ↦ p.2 - ((q : ℝ) + g p.1)) from
        measurable_snd.sub (hq.comp measurable_fst))
      (fun _ _ _ h ↦ sub_le_sub_right h _)
    simpa only [B, sub_pos] using hsub 0
  let bad (q : ℚ) : Set X := {a | ∃ P : ProbabilityMeasure Ω, (a, P) ∈ 𝒟 ∧
    0 < (P : Measure Ω) {ω | (a, ω) ∈ B q}}
  have hbad (q : ℚ) : IsMeasurableAnalytic (bad q) :=
    (h𝒟.inter ((hB q).isUpperSemianalytic_measure_section 0)).setOf_exists
  have htest (q : ℚ) : MeasurableSet[universalCompletion X] {a | c a < (q : ℝ)} :=
    measurableSet_lt hc measurable_const
  have heq : {a | ∀ P : ProbabilityMeasure Ω, (a, P) ∈ 𝒟 →
        ∀ᵐ ω ∂(P : Measure Ω), f (a, ω) ≤ c a + g (a, ω)} =
      (⋃ q : ℚ, {a | c a < (q : ℝ)} ∩ bad q)ᶜ := by
    ext a
    simp only [mem_ofPred_eq, mem_compl_iff, mem_iUnion, mem_inter_iff]
    constructor
    · rintro ha ⟨q, hq, P, hP, hpos⟩
      have hnull : (P : Measure Ω) {ω | (a, ω) ∈ B q} = 0 := by
        apply measure_eq_zero_iff_ae_notMem.mpr
        filter_upwards [ha P hP] with ω hω
        exact not_lt_of_ge (hω.trans (add_le_add hq.le le_rfl))
      exact hpos.ne' hnull
    · intro ha P hP
      have hq (q : ℚ) : ∀ᵐ ω ∂(P : Measure Ω), c a < (q : ℝ) → (a, ω) ∉ B q := by
        by_cases hcashq : c a < (q : ℝ)
        · have hnull : (P : Measure Ω) {ω | (a, ω) ∈ B q} = 0 :=
            le_antisymm (le_of_not_gt (fun hpos ↦ ha ⟨q, hcashq, P, hP, hpos⟩)) bot_le
          filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with ω hω
          exact fun _ ↦ hω
        · exact ae_of_all _ fun _ h ↦ (hcashq h).elim
      filter_upwards [ae_all_iff.mpr hq] with ω hω
      change f (a, ω) ≤ c a + g (a, ω)
      by_contra! hlt
      obtain ⟨q, hqc, hqf⟩ := exists_rat_btwn (lt_sub_iff_add_lt.mpr hlt)
      exact hω q hqc (lt_sub_iff_add_lt.mp hqf)
  rw [heq]
  exact (MeasurableSet.iUnion fun q ↦ (htest q).inter
    (hbad q).measurableSet_universalCompletion).compl

/-- A real upper semianalytic continuation with an exact hedge at every history has a
universally measurable exact holding. The cash is universally measurable and the Borel
gains need not be bounded. Each inequality is almost sure under every allowed prior. -/
theorem exists_universallyMeasurable_exact_holding
    (h𝒟 : IsMeasurableAnalytic 𝒟) (hY : Measurable Y) (hf : IsUpperSemianalytic f)
    (hc : Measurable[universalCompletion X] c)
    (hexact : ∀ a, Superhedges {P | (a, P) ∈ 𝒟} (fun ω ↦ Y (a, ω)) (fun ω ↦ f (a, ω)) (c a)) :
    ∃ H : X → F, Measurable[universalCompletion X] H ∧
      ∀ a P, (a, P) ∈ 𝒟 →
        ∀ᵐ ω ∂(P : Measure Ω), f (a, ω) ≤ c a + inner ℝ (H a) (Y (a, ω)) := by
  classical
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq F
  let η (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hη (n : ℕ) : 0 < η n := by dsimp [η]; positivity
  have hη₁ (n : ℕ) : η n ≤ 1 := by
    change (1 : ℝ) / ((n : ℝ) + 1) ≤ 1
    exact (div_le_one (by positivity)).2 (le_add_of_nonneg_left (Nat.cast_nonneg n))
  let g (n j : ℕ) (p : X × Ω) :=
    η n * (1 + ‖Y p‖) + inner ℝ (u j) (Y p)
  let good (a : X) (r n j : ℕ) : Prop :=
    ‖u j‖ ≤ (r : ℝ) ∧ ∀ P : ProbabilityMeasure Ω, (a, P) ∈ 𝒟 →
      ∀ᵐ ω ∂(P : Measure Ω), f (a, ω) ≤ c a + g n j (a, ω)
  have hg (n j : ℕ) : Measurable (g n j) :=
    (measurable_const.mul (measurable_const.add hY.norm)).add (hY.const_inner (𝕜 := ℝ))
  have hgood (r n j : ℕ) : MeasurableSet[universalCompletion X] {a | good a r n j} := by
    by_cases hj : ‖u j‖ ≤ (r : ℝ)
    · simpa only [good, hj, true_and] using measurableSet_holding_feasible h𝒟 hf hc (hg n j)
    · simp [good, hj]
  have hr (a : X) : ∃ r, ∀ n, ∃ j, good a r n j := by
    obtain ⟨θ, hθ⟩ := hexact a
    obtain ⟨r, hr⟩ := exists_nat_ge (‖θ‖ + 1)
    refine ⟨r, fun n ↦ ?_⟩
    obtain ⟨j, hj⟩ := Metric.denseRange_iff.1 hu θ (η n) (hη n)
    have hd : ‖θ - u j‖ < η n := by simpa only [dist_eq_norm] using hj
    refine ⟨j, ?_, fun P hP ↦ ?_⟩
    · calc
        ‖u j‖ = ‖θ - (θ - u j)‖ := by rw [sub_sub_cancel]
        _ ≤ ‖θ‖ + ‖θ - u j‖ := norm_sub_le _ _
        _ ≤ ‖θ‖ + 1 := add_le_add le_rfl (hd.le.trans (hη₁ n))
        _ ≤ (r : ℝ) := hr
    · filter_upwards [hθ P hP] with ω hω
      have hi : inner ℝ (θ - u j) (Y (a, ω)) ≤ η n * (1 + ‖Y (a, ω)‖) :=
        (real_inner_le_norm _ _).trans
          ((mul_le_mul_of_nonneg_right hd.le (norm_nonneg _)).trans
            (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (hη n).le))
      rw [inner_sub_left] at hi
      change f (a, ω) ≤ c a + (η n * (1 + ‖Y (a, ω)‖) + inner ℝ (u j) (Y (a, ω)))
      linarith only [hω, hi]
  let r (a : X) := Nat.find (hr a)
  have hrm : Measurable[universalCompletion X] r := by
    refine @measurable_find X (universalCompletion X)
      (fun a r ↦ ∀ n, ∃ j, good a r n j) _ hr fun k ↦ ?_
    have he : {a | ∀ n, ∃ j, good a k n j} = ⋂ n, ⋃ j, {a | good a k n j} := by
      ext a
      simp only [mem_ofPred_eq, mem_iInter, mem_iUnion]
    rw [he]
    exact .iInter fun n ↦ .iUnion fun j ↦ hgood k n j
  have hex (a : X) (n : ℕ) : ∃ j, good a (r a) n j := Nat.find_spec (hr a) n
  have htest (n j : ℕ) : MeasurableSet[universalCompletion X] {a | good a (r a) n j} := by
    have he : {a | good a (r a) n j} = ⋃ k, {a | r a = k} ∩ {a | good a k n j} := by
      ext a
      simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
      exact ⟨fun h ↦ ⟨r a, rfl, h⟩, by rintro ⟨k, rfl, hk⟩; exact hk⟩
    rw [he]
    exact .iUnion fun k ↦ (measurableSet_eq_fun hrm measurable_const).inter (hgood k n j)
  let j (n : ℕ) (a : X) := Nat.find (hex a n)
  have hjm (n : ℕ) : Measurable[universalCompletion X] (j n) :=
    @measurable_find X (universalCompletion X) (fun a l ↦ good a (r a) n l) _
      (fun a ↦ hex a n) (htest n)
  have hj (a : X) (n : ℕ) : good a (r a) n (j n a) := Nat.find_spec (hex a n)
  obtain ⟨H, hHm, hH⟩ := exists_measurable_mapClusterPt (m := universalCompletion X)
    (fun n a ↦ u (j n a)) (fun n ↦ measurable_from_nat.comp (hjm n)) fun a ↦ by
      refine (Metric.isBounded_closedBall (x := (0 : F)) (r := (r a : ℝ))).subset ?_
      rintro _ ⟨n, rfl⟩
      simpa only [Metric.mem_closedBall, dist_zero_right] using (hj a n).1
  refine ⟨H, hHm, fun a P hP ↦ ?_⟩
  obtain ⟨ψ, hlim, hψ⟩ := (hH a).exists_seq_tendsto
  filter_upwards [ae_all_iff.mpr fun n ↦ (hj a n).2 P hP] with ω hω
  have hsmall : Tendsto (fun k ↦ η (ψ k)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ
  have hgain : Continuous (fun θ : F ↦ inner ℝ θ (Y (a, ω))) :=
    continuous_id.inner continuous_const
  have hval : Tendsto (fun k ↦ c a + g (ψ k) (j (ψ k) a) (a, ω)) atTop
      (𝓝 (c a + inner ℝ (H a) (Y (a, ω)))) := by
    simpa only [g, zero_mul, zero_add, Function.comp_apply] using tendsto_const_nhds.add
      ((hsmall.mul_const (1 + ‖Y (a, ω)‖)).add (hgain.continuousAt.tendsto.comp hlim))
  exact ge_of_tendsto' hval fun k ↦ hω (ψ k)

/-- If each history admits a holding that superhedges at its Borel cash level, then adding any
positive cash slack permits one universally measurable choice of holding. The holding depends only
on the history, and at each history the inequality holds almost surely under every allowed prior. -/
theorem exists_universallyMeasurable_holding
    (h𝒟 : IsMeasurableAnalytic 𝒟) (hY : Measurable Y) (hf : Measurable f) (hc : Measurable c)
    {M : ℝ} (hM : ∀ p, ‖Y p‖ ≤ M)
    (hexact : ∀ a, Superhedges {P | (a, P) ∈ 𝒟} (fun ω ↦ Y (a, ω)) (fun ω ↦ f (a, ω)) (c a))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ H : X → F, Measurable[universalCompletion X] H ∧
      ∀ a P, (a, P) ∈ 𝒟 →
        ∀ᵐ ω ∂(P : Measure Ω), f (a, ω) ≤ c a + ε + inner ℝ (H a) (Y (a, ω)) := by
  classical
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq F
  let good (a : X) (n : ℕ) : Prop :=
    ∀ P : ProbabilityMeasure Ω, (a, P) ∈ 𝒟 →
      ∀ᵐ ω ∂(P : Measure Ω), f (a, ω) ≤ c a + ε + inner ℝ (u n) (Y (a, ω))
  have hcash : Measurable[universalCompletion X] (fun a ↦ c a + ε) :=
    (hc.mono le_universalCompletion le_rfl).add measurable_const
  have hgood (n : ℕ) : MeasurableSet[universalCompletion X] {a | good a n} :=
    measurableSet_holding_feasible h𝒟 hf.isUpperSemianalytic hcash (hY.const_inner (𝕜 := ℝ))
  have hsome (a : X) : ∃ n, good a n := by
    obtain ⟨θ, hθ⟩ := hexact a
    let K := max M 1
    have hK : 0 < K := zero_lt_one.trans_le (le_max_right _ _)
    have hYK (p : X × Ω) : ‖Y p‖ ≤ K := (hM p).trans (le_max_left _ _)
    obtain ⟨n, hn⟩ := Metric.denseRange_iff.1 hu θ (ε / K) (div_pos hε hK)
    have hd : ‖θ - u n‖ * K < ε :=
      (lt_div_iff₀ hK).mp (by simpa only [dist_eq_norm] using hn)
    refine ⟨n, fun P hP ↦ ?_⟩
    filter_upwards [hθ P hP] with ω hω
    have hi : inner ℝ (θ - u n) (Y (a, ω)) < ε := calc
      inner ℝ (θ - u n) (Y (a, ω)) ≤ ‖θ - u n‖ * ‖Y (a, ω)‖ := real_inner_le_norm _ _
      _ ≤ ‖θ - u n‖ * K := mul_le_mul_of_nonneg_left (hYK _) (norm_nonneg _)
      _ < ε := hd
    rw [inner_sub_left] at hi
    linarith only [hω, hi]
  have hindex : Measurable[universalCompletion X] fun a ↦ Nat.find (hsome a) :=
    @measurable_find X (universalCompletion X) good _ hsome hgood
  exact ⟨fun a ↦ u (Nat.find (hsome a)), (measurable_of_countable u).comp hindex,
    fun a ↦ Nat.find_spec (hsome a)⟩

/-- In nonempty, directed, arbitrage-free fibres, the extended upper expectation bound at a Borel
cash level supplies an exact fibrewise hedge for a Borel continuation. Adding positive slack then
gives a universally measurable holding for all histories at once. -/
theorem exists_universallyMeasurable_holding_of_upperExpectation_le
    (h𝒟 : IsMeasurableAnalytic 𝒟) (hY : Measurable Y) (hf : Measurable f) (hc : Measurable c)
    {M : ℝ} (hM : ∀ p, ‖Y p‖ ≤ M)
    (hne : ∀ a, ({P | (a, P) ∈ 𝒟} : Set (ProbabilityMeasure Ω)).Nonempty)
    (hdir : ∀ a, DirectedOn (fun P R : ProbabilityMeasure Ω ↦ (P : Measure Ω) ≪ (R : Measure Ω))
      {P | (a, P) ∈ 𝒟})
    (hNA : ∀ a, NoArbitrage {P | (a, P) ∈ 𝒟} (fun ω ↦ Y (a, ω)))
    (hvalue : ∀ a,
      upperExpectation (localPricingGraph 𝒟 Y) (fun p ↦ (f p : EReal)) a ≤ (c a : EReal))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ H : X → F, Measurable[universalCompletion X] H ∧
      ∀ a P, (a, P) ∈ 𝒟 →
        ∀ᵐ ω ∂(P : Measure Ω), f (a, ω) ≤ c a + ε + inner ℝ (H a) (Y (a, ω)) :=
  exists_universallyMeasurable_holding h𝒟 hY hf hc hM (fun a ↦
    (superhedges_section_iff_upperExpectation_le hY hf a (hne a) (hdir a) (hNA a)).2
      (hvalue a)) hε

end MathFinLib.Nondominated
