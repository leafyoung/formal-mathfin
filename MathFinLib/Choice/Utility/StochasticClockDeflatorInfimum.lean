/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Choice.Utility.RandomUtilityValueGeometry
public import MathFinLib.Choice.Utility.StochasticClockRandomBounds
public import MathFinLib.Choice.Utility.StochasticClockRateAllDates
public import MathFinLib.Pricing.FTAP.Continuous.ClockDeflatorMixture

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Random dual utility over local martingale deflators

Countable combinations allow one deflator to have finite conjugate integral: each summand
controls the conjugate on a set where it approximates a finite-cost bipolar rate. Mixing in a
finite-cost deflator at a small extra price then controls the upper tails in the approximation
of the infimum over the bipolar.

## Main definitions

* `HasCountableUtilityMixtures`: closure of a family of rates under countable normalized mixtures.

## Main results

* `IsUtilityDualPair.randomDualUtilityValue_eq_of_countableMixtures`: a bipolar and its
  generator set give the same random dual value if the generators are a.e. positive and admit
  countable mixtures, the primal values are above `-∞` and the bipolar dual values are finite.
* `IsCadlagIncreasing.randomDualUtilityValue_clockDeflatorRates`: the finite-horizon equality.
* `IsCadlagIncreasing.hasCountableUtilityMixtures_clockDeflatorRatesAllDates`: whole-clock mixtures.

## References

* [O. Mostovyi, *Necessary and sufficient conditions in the problem of optimal investment with
  intermediate consumption*][Mostovyi2015IntermediateConsumption], Theorem 3.3.
* [H. N. Chau, A. Cosso, C. Fontana and O. Mostovyi, *Optimal investment with intermediate
  consumption under no unbounded profit with bounded risk*][ChauCossoFontanaMostovyi2017],
  Lemma 3.2 and Theorem 2.4.

## Tags

random dual utility, stochastic clock, local martingale deflator, bipolar, MSC 91G10, MSC 91B16
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory Filter Set Function
open scoped ENNReal NNReal Pointwise Topology

section Abstract

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {U : Ω → ℝ → ℝ} {C G : Set (Ω → ℝ)}

/-- Closure under normalized countable nonnegative mixtures, up to equality almost everywhere. -/
def HasCountableUtilityMixtures (μ : Measure Ω) (G : Set (Ω → ℝ)) : Prop :=
  ∀ (g : ℕ → Ω → ℝ) (a : ℕ → ℝ), (∀ n, g n ∈ G) → (∀ n, 0 ≤ a n) → HasSum a 1 →
    ∃ z ∈ G, ∀ᵐ ω ∂μ, HasSum (fun n ↦ a n * g n ω) (z ω)

omit [IsFiniteMeasure μ] in
/-- A constant multiple of rates commutes with every normalized countable mixture. -/
theorem HasCountableUtilityMixtures.smul (hG : HasCountableUtilityMixtures μ G) (r : ℝ) :
    HasCountableUtilityMixtures μ (r • G) := by
  intro g w hg hw hw₁
  have he (n : ℕ) : ∃ f ∈ G, r • f = g n := hg n
  choose f hf he using he
  obtain ⟨z, hz, hs⟩ := hG f w hf hw hw₁
  refine ⟨r • z, ⟨z, hz, rfl⟩, hs.mono fun p hp ↦ ?_⟩
  have e (n : ℕ) : w n * g n p = r * (w n * f n p) := by
    rw [← he n]
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm]
  simpa only [e, Pi.smul_apply, smul_eq_mul] using hp.mul_left r

omit [IsFiniteMeasure μ] in
private theorem HasCountableUtilityMixtures.mix (hG : HasCountableUtilityMixtures μ G) {f g : Ω → ℝ}
    (hf : f ∈ G) (hg : g ∈ G)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ∃ z ∈ G, z =ᵐ[μ] fun ω ↦ a * f ω + b * g ω := by
  let w (n : ℕ) := (if n = 0 then a else 0) + (if n = 1 then b else 0)
  let F (n : ℕ) := if n = 0 then f else g
  have hw : HasSum w 1 := hab ▸ (hasSum_ite_eq 0 a).add (hasSum_ite_eq 1 b)
  obtain ⟨z, hz, hzs⟩ := hG F w (fun n ↦ by dsimp [F]; split_ifs <;> assumption)
    (fun n ↦ add_nonneg (ite_nonneg ha le_rfl) (ite_nonneg hb le_rfl)) hw
  refine ⟨z, hz, hzs.mono fun ω hω ↦ hω.unique ?_⟩
  have he : (fun n ↦ w n * F n ω) =
      (fun n ↦ (if n = 0 then a * f ω else 0) + (if n = 1 then b * g ω else 0)) := by
    funext n
    by_cases h0 : n = 0 <;> by_cases h1 : n = 1 <;> simp_all [w, F]
  rw [he]
  exact (hasSum_ite_eq 0 (a * f ω)).add (hasSum_ite_eq 1 (b * g ω))

/-- In the bipolar of a nonempty mixture-closed generator set, clipping individual generators
at the candidate rate gives a sequence converging almost everywhere to that rate. -/
theorem HasCountableUtilityMixtures.exists_clipped_tendsto_ae (hG : HasCountableUtilityMixtures μ G)
    (hGn : G ⊆ nonnegL0 μ)
    (hne : G.Nonempty) {f : Ω → ℝ} (hf : f ∈ polarL0 μ (polarL0 μ G)) :
    ∃ g : ℕ → Ω → ℝ, (∀ n, g n ∈ G) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n ↦ min (f ω) (g n ω)) atTop (𝓝 (f ω)) := by
  have hconv : Convex ℝ {f : Ω → ℝ | ∃ g ∈ G, f =ᵐ[μ] g} := by
    rintro f ⟨f', hf', he⟩ g ⟨g', hg', he'⟩ a b ha hb hab
    obtain ⟨z, hz, hz'⟩ := hG.mix hf' hg' ha hb hab
    refine ⟨z, hz, ?_⟩
    filter_upwards [he, he', hz'] with ω hω hω' hωz
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, hω, hω', hωz]
  have hsub : convexHull ℝ G ⊆ {f | ∃ g ∈ G, f =ᵐ[μ] g} :=
    convexHull_min (fun f hf ↦ ⟨f, hf, .rfl⟩) hconv
  obtain ⟨_, g, hg, hlim⟩ := (mem_polarL0_polarL0_iff_exists_tendsto hGn hne).1 hf
  choose k hk he using fun n ↦ hsub (hg n)
  refine ⟨k, hk, ?_⟩
  filter_upwards [ae_all_iff.2 he, hlim] with ω hω hω'
  exact hω'.congr fun n ↦ congrArg (min (f ω)) (hω n)

private theorem exists_generator_conjugate_good (hU : IsRandomInadaUtility U)
    (hG : HasCountableUtilityMixtures μ G) (hGn : G ⊆ nonnegL0 μ) (hne : G.Nonempty)
    {h : Ω → ℝ} (hh : h ∈ polarL0 μ (polarL0 μ G)) {s : ℝ} (hs : 0 < s)
    (hfin : ∀ᵐ ω ∂μ, (utilityConjugate (U ω) (s * h ω)).toENNReal < ∞)
    {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ g ∈ G, ∃ A : Set Ω, MeasurableSet A ∧ μ A < δ ∧
      ∀ᵐ ω ∂μ, ω ∉ A → (utilityConjugate (U ω) (s * g ω)).toENNReal ≤
        (utilityConjugate (U ω) (s * h ω)).toENNReal + 1 := by
  obtain ⟨g, hg, hlim⟩ := hG.exists_clipped_tendsto_ae hGn hne hh
  let F (f : Ω → ℝ) (ω : Ω) := (utilityConjugate (U ω) (s * f ω)).toENNReal
  have hFm (f : Ω → ℝ) (hf : f ∈ nonnegL0 μ) : AEMeasurable (F f) μ :=
    (hU.aemeasurable_utilityConjugate (hf.1.const_mul s)).ereal_toENNReal
  let A (n : ℕ) := {ω | (hFm h hh.1).mk (F h) ω + 1 < (hFm (g n) (hGn (hg n))).mk (F (g n)) ω}
  have hAm (n : ℕ) : MeasurableSet (A n) :=
    measurableSet_lt ((hFm h hh.1).measurable_mk.add_const _) (hFm _ (hGn (hg n))).measurable_mk
  have hAe : ∀ᵐ ω ∂μ, ∀ n, ω ∈ A n ↔ F h ω + 1 < F (g n) ω := by
    filter_upwards [(hFm h hh.1).ae_eq_mk,
      ae_all_iff.2 fun n ↦ (hFm (g n) (hGn (hg n))).ae_eq_mk] with ω he hf n
    change (hFm h hh.1).mk (F h) ω + 1 < (hFm (g n) (hGn (hg n))).mk (F (g n)) ω ↔ _
    rw [← he, ← hf n]
  have hm : Tendsto (fun n ↦ μ (A n)) atTop (𝓝 0) := by
    have h := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := μ) atTop
      MeasurableSet.empty hAm ?_
    · simpa only [measure_empty] using h
    filter_upwards [hAe, hlim, hh.1.2, ae_all_iff.2 fun n ↦ (hGn (hg n)).2, hfin]
      with ω hae hω hhω hgω hfinω
    have hclip : Tendsto (fun n ↦ (utilityConjugate (U ω) (s * min (h ω) (g n ω))).toENNReal)
        atTop (𝓝 (F h ω)) := by
      rcases hhω.eq_or_lt with h0 | hp
      · have he : ∀ n, min (h ω) (g n ω) = h ω := fun n ↦ min_eq_left (h0.symm.trans_le (hgω n))
        simpa only [F, he] using tendsto_const_nhds
      · have hp' := mul_pos hs hp
        have ht := hω.const_mul s
        have hc := ((hU.inada ω).hasDerivAt_utilityConjugate hp').continuousAt.tendsto.comp ht
        have hc' := (ENNReal.continuous_ofReal.tendsto _).comp hc
        change Tendsto _ atTop (𝓝 (utilityConjugate (U ω) (s * h ω)).toENNReal)
        rw [← (hU.inada ω).coe_toReal_utilityConjugate hp', EReal.real_coe_toENNReal]
        refine hc'.congr' ?_
        filter_upwards [ht.eventually (lt_mem_nhds hp')] with n hn
        exact (EReal.real_coe_toENNReal _).symm.trans (congrArg EReal.toENNReal
          ((hU.inada ω).coe_toReal_utilityConjugate hn))
    have ht : F h ω < F h ω + 1 := by
      simpa only [add_zero] using ENNReal.add_lt_add_left hfinω.ne (by norm_num : (0 : ℝ≥0∞) < 1)
    filter_upwards [hclip.eventually_lt_const ht] with n hn
    have hle : F (g n) ω ≤ F (min h (g n)) ω := EReal.toENNReal_le_toENNReal
      (antitone_utilityConjugate _ (mul_le_mul_of_nonneg_left (min_le_right _ _) hs.le))
    simp only [mem_empty_iff_false, iff_false, hae]
    exact (hle.trans_lt hn).not_gt
  obtain ⟨n, hn⟩ := (hm.eventually_lt_const hδ).exists
  exact ⟨g n, hg n, A n, hAm n, hn, hAe.mono fun ω hω hA ↦ not_lt.1 (fun h ↦ hA ((hω n).2 h))⟩

private theorem exists_generator_finite_conjugate (hU : IsRandomInadaUtility U)
    (hG : HasCountableUtilityMixtures μ G) (hGn : G ⊆ nonnegL0 μ) (hne : G.Nonempty)
    (hCD : IsUtilityDualPair μ C (polarL0 μ (polarL0 μ G)))
    (hu : ⊥ < randomPrimalUtilityValue μ U C 1)
    (hv : ∀ y > 0, randomDualUtilityValue μ U (polarL0 μ (polarL0 μ G)) y < ⊤)
    {s : ℝ} (hs : 0 < s) :
    ∃ z ∈ G, erealIntegral μ (fun ω ↦ utilityConjugate (U ω) (s * z ω)) < ⊤ := by
  let a (n : ℕ) : ℝ := (1 / 2) ^ (n + 1)
  have ha (n : ℕ) : 0 < a n := pow_pos (by norm_num) _
  have ha₁ : HasSum a 1 := by
    have he : (1 / 2 : ℝ) * (1 - 1 / 2)⁻¹ = 1 := by norm_num
    rw [← he]
    simpa only [a, pow_succ'] using
      (hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left (1 / 2)
  let D := polarL0 μ (polarL0 μ G)
  have hw (n : ℕ) : ∃ h ∈ D,
      ∫⁻ ω, (utilityConjugate (U ω) (s * a n * h ω)).toENNReal ∂μ < ∞ := by
    obtain ⟨h, hh⟩ := iInf_lt_iff.1 (hv (s * a n) (mul_pos hs (ha n)))
    obtain ⟨hhD, hht⟩ := iInf_lt_iff.1 hh
    have hbot := (hCD.bot_lt_randomDualUtilityValue hU one_pos (mul_pos hs (ha n)) hu).trans_le
      (iInf₂_le h hhD)
    obtain ⟨φ, hφ, he⟩ := exists_integrable_of_erealIntegral
      (hU.aemeasurable_utilityConjugate (hhD.1.1.const_mul _)) hbot.ne' hht.ne
    refine ⟨h, hhD, ?_⟩
    rw [lintegral_congr_ae (he.mono fun ω hω ↦ congrArg EReal.toENNReal hω)]
    simpa only [EReal.real_coe_toENNReal] using hφ.lintegral_lt_top
  choose h hh hp using hw
  let F (n : ℕ) (ω : Ω) := (utilityConjugate (U ω) (s * a n * h n ω)).toENNReal
  let b (n : ℕ) : ℝ≥0∞ := (2⁻¹) ^ n
  have hb (n : ℕ) : b n ≠ 0 := (ENNReal.pow_pos (by norm_num) _).ne'
  choose δ hδ hsmall using fun n : ℕ ↦ exists_pos_setLIntegral_lt_of_measure_lt
    (hp (n + 1)).ne (hb n)
  choose g hg A hAm hA hgood using fun n : ℕ ↦ exists_generator_conjugate_good hU hG hGn hne
    (hh n) (mul_pos hs (ha n))
    (ae_lt_top' (hU.aemeasurable_utilityConjugate ((hh n).1.1.const_mul _)).ereal_toENNReal
      (hp n).ne) (lt_min (hδ n) (pos_iff_ne_zero.2 (hb n)))
  obtain ⟨z, hz, hzs⟩ := hG g a hg (fun n ↦ (ha n).le) ha₁
  have hcover : ∀ᵐ ω ∂μ, ∃ n, ω ∉ A n := by
    have hzero : μ (⋂ n, A n) = 0 := by
      refine le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds
        (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (2⁻¹ : ℝ≥0∞) < 1))
        (.of_forall fun n ↦ (measure_mono (iInter_subset A n)).trans
          ((hA n).trans_le (min_le_right _ _)).le)) bot_le
    exact (measure_eq_zero_iff_ae_notMem.1 hzero).mono fun ω hω ↦ by
      simpa only [mem_iInter, not_forall] using hω
  let H (n : ℕ) : Ω → ℝ≥0∞ := (A n).indicator (F (n + 1))
  have hHm (n : ℕ) : AEMeasurable (H n) μ :=
    (hU.aemeasurable_utilityConjugate ((hh (n + 1)).1.1.const_mul _)).ereal_toENNReal.indicator
      (hAm n)
  have hHs : ∫⁻ ω, (∑' n, H n ω) ∂μ < ∞ := by
    rw [lintegral_tsum hHm]
    refine (tsum_le_tsum (g := b) fun n ↦ ?_).trans_lt ?_
    · rw [show H n = (A n).indicator (F (n + 1)) from rfl, lintegral_indicator (hAm n)]
      exact (hsmall n (A n) ((hA n).trans_le (min_le_left _ _))).le
    · simp [b, ENNReal.tsum_geometric]
  have hdom : ∀ᵐ ω ∂μ, (utilityConjugate (U ω) (s * z ω)).toENNReal ≤
      (1 + F 0 ω) + ∑' n, H n ω := by
    filter_upwards [hcover, hzs, ae_all_iff.2 hgood, ae_all_iff.2 fun n ↦ (hGn (hg n)).2]
      with ω hw hsum hω hωg
    classical
    let i := Nat.find hw
    have hi : ω ∉ A i := Nat.find_spec hw
    have hterm : a i * g i ω ≤ z ω := by
      rw [← hsum.tsum_eq]
      exact hsum.summable.le_tsum i fun j _ ↦ mul_nonneg (ha j).le (hωg j)
    have hle := (EReal.toENNReal_le_toENNReal
      (antitone_utilityConjugate (U ω) (mul_le_mul_of_nonneg_left hterm hs.le))).trans
       (by simpa only [← mul_assoc] using hω i hi)
    refine hle.trans ?_
    cases hEq : i with
    | zero =>
      change F 0 ω + 1 ≤ _
      rw [add_comm (F 0 ω) 1]
      exact le_self_add
    | succ n =>
      have hn : ω ∈ A n := by
        by_contra hn
        exact Nat.find_min hw (show n < i by rw [hEq]; exact Nat.lt_succ_self _) hn
      have hHn : H n ω = F (n + 1) ω := indicator_of_mem hn _
      change F (n + 1) ω + 1 ≤ _
      rw [← hHn, add_comm (H n ω) 1, add_assoc]
      exact add_le_add le_rfl ((le_tsum (fun k ↦ H k ω) n).trans le_add_self)
  refine ⟨z, hz, ?_⟩
  have hpos : ∫⁻ ω, (utilityConjugate (U ω) (s * z ω)).toENNReal ∂μ < ∞ :=
    (lintegral_mono_ae hdom).trans_lt (by
      have hF₀ : AEMeasurable (F 0) μ :=
        (hU.aemeasurable_utilityConjugate ((hh 0).1.1.const_mul _)).ereal_toENNReal
      rw [lintegral_add_left' (f := fun ω ↦ 1 + F 0 ω) (aemeasurable_const.add hF₀),
        lintegral_add_left' (f := fun _ ↦ 1) aemeasurable_const]
      simp only [lintegral_const, one_mul, ENNReal.add_lt_top]
      exact ⟨⟨measure_lt_top _ _, hp 0⟩, hHs⟩)
  unfold erealIntegral
  refine (EReal.sub_le_sub le_rfl (EReal.coe_ennreal_nonneg _)).trans_lt ?_
  rw [sub_zero, ← EReal.coe_ennreal_top, EReal.coe_ennreal_lt_coe_ennreal_iff]
  exact hpos

private theorem generator_value_le_bipolar_value_of_lt (hU : IsRandomInadaUtility U)
    (hG : HasCountableUtilityMixtures μ G)
    (hGp : ∀ g ∈ G, AEMeasurable g μ ∧ ∀ᵐ ω ∂μ, 0 < g ω) (hne : G.Nonempty)
    (hCD : IsUtilityDualPair μ C (polarL0 μ (polarL0 μ G)))
    (hu : ∀ x > 0, ⊥ < randomPrimalUtilityValue μ U C x)
    (hv : ∀ y > 0, randomDualUtilityValue μ U (polarL0 μ (polarL0 μ G)) y < ⊤)
    {p q : ℝ} (hp : 0 < p) (hpq : p < q) :
    randomDualUtilityValue μ U G q ≤ randomDualUtilityValue μ U (polarL0 μ (polarL0 μ G)) p := by
  let D := polarL0 μ (polarL0 μ G)
  have hq := hp.trans hpq
  have hε : 0 < q - p := sub_pos.2 hpq
  have hGn : G ⊆ nonnegL0 μ := fun g hg ↦ ⟨(hGp g hg).1, (hGp g hg).2.mono fun _ h ↦ h.le⟩
  obtain ⟨h, hh, hval⟩ := hCD.exists_randomDualUtilityValue_eq hU hp hu (hv p hp)
  obtain ⟨z, hz, hzt⟩ := exists_generator_finite_conjugate hU hG hGn hne hCD (hu 1 one_pos) hv hε
  have hzD : z ∈ D := subset_polarL0_polarL0 hGn hz
  obtain ⟨φ, hφ, heφ⟩ := exists_integrable_of_erealIntegral
    (hU.aemeasurable_utilityConjugate (hh.1.1.const_mul p))
    (hval.symm ▸ (hCD.bot_lt_randomDualUtilityValue hU one_pos hp (hu 1 one_pos)).ne')
    (hval.trans_lt (hv p hp)).ne
  obtain ⟨ψ, hψ, heψ⟩ := exists_integrable_of_erealIntegral
    (hU.aemeasurable_utilityConjugate ((hGp z hz).1.const_mul (q - p)))
    ((hCD.bot_lt_randomDualUtilityValue hU one_pos hε (hu 1 one_pos)).trans_le
      (iInf₂_le z hzD)).ne' hzt.ne
  obtain ⟨g, hg, hlim⟩ := hG.exists_clipped_tendsto_ae hGn hne hh
  let R (n : ℕ) (ω : Ω) := p * min (h ω) (g n ω) + (q - p) * z ω
  let J (n : ℕ) (ω : Ω) := max (utilityConjugate (U ω) (R n ω)).toReal (φ ω)
  have hJm (n : ℕ) : AEStronglyMeasurable (J n) μ :=
    ((hU.aemeasurable_utilityConjugate
      (((hh.1.1.min (hGp (g n) (hg n)).1).const_mul p).add
        ((hGp z hz).1.const_mul (q - p)))).ereal_toReal
      |>.max hφ.aemeasurable).aestronglyMeasurable
  have hRpos (n : ℕ) : ∀ᵐ ω ∂μ, 0 < R n ω := by
    filter_upwards [hh.1.2, (hGn (hg n)).2, (hGp z hz).2] with ω hhω hgω hzω
    exact add_pos_of_nonneg_of_pos (mul_nonneg hp.le (le_min hhω hgω)) (mul_pos hε hzω)
  have hJb (n : ℕ) : ∀ᵐ ω ∂μ, ‖J n ω‖ ≤ |φ ω| + |ψ ω| := by
    filter_upwards [hh.1.2, (hGn (hg n)).2, hRpos n, heψ] with ω hhω hgω hRω hψω
    have hle := antitone_utilityConjugate (U ω)
      (le_add_of_nonneg_left (mul_nonneg hp.le (le_min hhω hgω)) :
        (q - p) * z ω ≤ R n ω)
    rw [hψω, ← (hU.inada ω).coe_toReal_utilityConjugate hRω, EReal.coe_le_coe_iff] at hle
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨(neg_le_neg (le_add_of_nonneg_right (abs_nonneg (ψ ω)))).trans
      ((neg_abs_le (φ ω)).trans (le_max_right _ _)), ?_⟩
    exact max_le (hle.trans ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))))
      ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _)))
  have hJi (n : ℕ) : Integrable (J n) μ := (hφ.abs.add hψ.abs).mono' (hJm n) (hJb n)
  have hJlim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ J n ω) atTop (𝓝 (φ ω)) := by
    filter_upwards [hlim, hh.1.2, (hGp z hz).2, heφ] with ω hω hhω hzω heω
    have hp' : 0 < p * h ω + (q - p) * z ω :=
      add_pos_of_nonneg_of_pos (mul_nonneg hp.le hhω) (mul_pos hε hzω)
    have ht := ((hU.inada ω).hasDerivAt_utilityConjugate hp').continuousAt.tendsto.comp
      ((hω.const_mul p).add_const ((q - p) * z ω))
    have hle := antitone_utilityConjugate (U ω) (le_add_of_nonneg_right (mul_pos hε hzω).le :
      p * h ω ≤ p * h ω + (q - p) * z ω)
    rw [heω, ← (hU.inada ω).coe_toReal_utilityConjugate hp', EReal.coe_le_coe_iff] at hle
    simpa only [J, R, Function.comp_apply, max_eq_right hle] using
      ht.max (tendsto_const_nhds (x := φ ω))
  have hconv := tendsto_integral_of_dominated_convergence (fun ω ↦ |φ ω| + |ψ ω|)
    hJm (hφ.abs.add hψ.abs) hJb hJlim
  rw [← hval, erealIntegral_congr heφ, erealIntegral_coe hφ]
  refine ge_of_tendsto' ((continuous_coe_real_ereal.tendsto _).comp hconv) fun n ↦ ?_
  have hab : p / q + (q - p) / q = 1 := by rw [← add_div, add_sub_cancel, div_self hq.ne']
  obtain ⟨w, hw, he⟩ := hG.mix (hg n) hz (div_nonneg hp.le hq.le) (div_nonneg hε.le hq.le) hab
  refine (iInf₂_le w hw).trans ?_
  change _ ≤ ((∫ ω, J n ω ∂μ : ℝ) : EReal)
  rw [← erealIntegral_coe (hJi n)]
  refine erealIntegral_mono ?_
  filter_upwards [he, hRpos n] with ω hω hRω
  have harg : q * w ω = p * g n ω + (q - p) * z ω := by
    simp only [hω, mul_add, ← mul_assoc, mul_div_cancel₀ _ hq.ne']
  have hle : R n ω ≤ q * w ω := by
    rw [harg]
    exact add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) hp.le) le_rfl
  exact (antitone_utilityConjugate (U ω) hle).trans
    (((hU.inada ω).coe_toReal_utilityConjugate hRω).symm.trans_le
      (EReal.coe_le_coe_iff.2 (le_max_left _ _)))

/-- The random dual value over a generated bipolar is unchanged when restricted to strictly
positive generators admitting normalized countable mixtures. The finite-cost generator needed
for approximation follows from finiteness on the bipolar at every positive price. -/
theorem IsUtilityDualPair.randomDualUtilityValue_eq_of_countableMixtures
    (hCD : IsUtilityDualPair μ C (polarL0 μ (polarL0 μ G))) (hU : IsRandomInadaUtility U)
    (hG : HasCountableUtilityMixtures μ G)
    (hGp : ∀ g ∈ G, AEMeasurable g μ ∧ ∀ᵐ ω ∂μ, 0 < g ω) (hne : G.Nonempty)
    (hu : ∀ x > 0, ⊥ < randomPrimalUtilityValue μ U C x)
    (hv : ∀ y > 0, randomDualUtilityValue μ U (polarL0 μ (polarL0 μ G)) y < ⊤)
    {y : ℝ} (hy : 0 < y) :
    randomDualUtilityValue μ U (polarL0 μ (polarL0 μ G)) y = randomDualUtilityValue μ U G y := by
  refine (le_iInf₂ fun g hg ↦ iInf₂_le g (subset_polarL0_polarL0
    (fun k hk ↦ ⟨(hGp k hk).1, (hGp k hk).2.mono fun _ h ↦ h.le⟩) hg)).antisymm ?_
  let D := polarL0 μ (polarL0 μ G)
  have he (p : ℝ) (hp : 0 < p) : ((randomDualUtilityValue μ U D p).toReal : EReal) =
      randomDualUtilityValue μ U D p :=
    hCD.coe_toReal_randomDualUtilityValue hU one_pos hp (hu 1 one_pos) (hv p hp)
  have hc := (hCD.convexOn_randomDualUtilityValue hU hu hv).continuousOn isOpen_Ioi
  change randomDualUtilityValue μ U G y ≤ randomDualUtilityValue μ U D y
  rw [← he y hy]
  have ht : Tendsto (fun p ↦ ((randomDualUtilityValue μ U D p).toReal : EReal)) (𝓝[<] y)
      (𝓝 ((randomDualUtilityValue μ U D y).toReal : EReal)) :=
    (continuous_coe_real_ereal.tendsto _).comp
      ((hc.continuousAt (Ioi_mem_nhds hy)).tendsto.mono_left nhdsWithin_le_nhds)
  refine ge_of_tendsto ht ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hy), @self_mem_nhdsWithin ℝ _ y (Iio y)]
    with p hp hpq
  rw [he p hp]
  exact generator_value_le_bipolar_value_of_lt hU hG hGp hne hCD hu hv hp hpq

end Abstract

section Clock

variable {Ω ι : Type*} [Fintype ι] {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m} {P : Measure Ω}
  [IsFiniteMeasure P] [𝓕.IsComplete P] {S : ι → ℝ≥0 → Ω → ℝ}
  {κ : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {U : (ℝ≥0 × Ω) → ℝ → ℝ}

omit [IsFiniteMeasure P] [𝓕.IsComplete P] in
private theorem measurable_clockDeflator {Z : ℝ≥0 → Ω → ℝ} (hZ : IsClockDeflator 𝓕 P S T Z) :
    Measurable[optionalSigmaAlgebra 𝓕] (uncurry Z) :=
  isOptionalProcess_of_isCadlag (fun t ↦ (hZ.adapted t).measurable) hZ.cadlag

omit [IsFiniteMeasure P] [𝓕.IsComplete P] in
private theorem ae_hasSum_optional_of_forall
    {μ : @Measure (ℝ≥0 × Ω) (optionalSigmaAlgebra 𝓕)}
    (hlift : ∀ E : Set (ℝ≥0 × Ω), MeasurableSet[optionalSigmaAlgebra 𝓕] E →
      (∀ᵐ ω ∂P, ∀ t, (t, ω) ∈ E) → ∀ᵐ z ∂μ, z ∈ E)
    {F : ℕ → ℝ≥0 × Ω → ℝ} {V : ℝ≥0 × Ω → ℝ}
    (hFm : ∀ n, Measurable[optionalSigmaAlgebra 𝓕] (F n))
    (hVm : Measurable[optionalSigmaAlgebra 𝓕] V)
    (hF₀ : ∀ᵐ ω ∂P, ∀ t n, 0 ≤ F n (t, ω))
    (hVs : ∀ᵐ ω ∂P, ∀ t, HasSum (fun n ↦ F n (t, ω)) (V (t, ω))) :
    ∀ᵐ z ∂μ, HasSum (fun n ↦ F n z) (V z) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := optionalSigmaAlgebra 𝓕
  have hA : MeasurableSet {z | ∀ n, 0 ≤ F n z} := by
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun n ↦ measurableSet_le measurable_const (hFm n)
  have hB : MeasurableSet {z | Tendsto (fun n ↦ ∑ k ∈ Finset.range n, F k z) atTop
      (𝓝 (V z))} :=
    measurableSet_tendsto_fun (fun n ↦ Finset.measurable_sum _ fun k _ ↦ hFm k) hVm
  have hfull := hlift _ (hA.inter hB) (by
    filter_upwards [hVs, hF₀] with ω hω hpos t
    exact ⟨hpos t, (hω t).tendsto_sum_nat⟩)
  exact hfull.mono fun z hz ↦ (hasSum_iff_tendsto_nat_of_nonneg hz.1 _).2 hz.2

/-- The deflator rates admit countable normalized mixtures modulo the optional clock measure. -/
theorem IsCadlagIncreasing.hasCountableUtilityMixtures_clockDeflatorRates
    (hκ : IsCadlagIncreasing 𝓕 κ) :
    letI : MeasurableSpace (ℝ≥0 × Ω) := optionalSigmaAlgebra 𝓕
    HasCountableUtilityMixtures (hκ.optionalClockMeasure T P) (clockDeflatorRates 𝓕 P S T) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := optionalSigmaAlgebra 𝓕
  intro g a hg ha ha₁
  choose Z hZ he using hg
  obtain ⟨V, hV, hVs⟩ := IsClockDeflator.exists_hasSum hZ ha ha₁
  refine ⟨uncurry V, ⟨V, hV, rfl⟩, ?_⟩
  let F (n : ℕ) (z : ℝ≥0 × Ω) := a n * uncurry (Z n) z
  have hFm (n : ℕ) : Measurable (F n) := (measurable_clockDeflator (hZ n)).const_mul _
  have hn : ∀ᵐ ω ∂P, ∀ t n, 0 ≤ F n (t, ω) :=
    (ae_all_iff.2 fun n ↦ (hZ n).pos).mono fun ω hω t n ↦ mul_nonneg (ha n) (hω n t).le
  have hfull := ae_hasSum_optional_of_forall (P := P) (F := F) (V := uncurry V)
    (fun _ ↦ hκ.ae_optionalClockMeasure_of_forall (T := T)) hFm (measurable_clockDeflator hV) hn hVs
  exact hfull.mono fun _ h ↦ by simpa only [F, he] using h

/-- A countable mixture uses one version on the whole optional clock measure and is again
a global deflator rate. No choice of prices or mixture for a fixed horizon enters the result. -/
theorem IsCadlagIncreasing.hasCountableUtilityMixtures_clockDeflatorRatesAllDates
    (hκ : IsCadlagIncreasing 𝓕 κ) :
    letI : MeasurableSpace (ℝ≥0 × Ω) := optionalSigmaAlgebra 𝓕
    HasCountableUtilityMixtures (hκ.optionalClockMeasureHalfLine P)
      (clockDeflatorRatesAllDates 𝓕 P S) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := optionalSigmaAlgebra 𝓕
  intro g a hg ha ha₁
  choose Z hZ he using hg
  obtain ⟨V, hV, hVs⟩ := IsClockDeflator.exists_hasSum_forall_horizon hZ ha ha₁
  refine ⟨uncurry V, ⟨V, hV, rfl⟩, ?_⟩
  let F (n : ℕ) (z : ℝ≥0 × Ω) := a n * uncurry (Z n) z
  have hFm (n : ℕ) : Measurable (F n) := (measurable_clockDeflator (hZ n 0)).const_mul _
  have hn : ∀ᵐ ω ∂P, ∀ t n, 0 ≤ F n (t, ω) :=
    (ae_all_iff.2 fun n ↦ (hZ n 0).pos).mono fun ω hω t n ↦ mul_nonneg (ha n) (hω n t).le
  have hfull := ae_hasSum_optional_of_forall (P := P) (F := F) (V := uncurry V)
    (fun _ ↦ hκ.ae_optionalClockMeasureHalfLine_of_forall)
    hFm (measurable_clockDeflator (hV 0)) hn hVs
  exact hfull.mono fun _ h ↦ by simpa only [F, he] using h

/-- On the optional clock measure, the bipolar and the local martingale deflator rates yield the
same random dual infimum. The unit rate is assumed to lie in the polar, the primal value there to be
above `-∞` and the bipolar dual value finite. These concern the abstract polar, not actual
financeability, and no assumption of an equivalent martingale law is used. -/
theorem IsCadlagIncreasing.randomDualUtilityValue_clockDeflatorRates
    (hκ : IsCadlagIncreasing 𝓕 κ) (hi : Integrable (κ T) P)
    (hne : (clockDeflatorRates 𝓕 P S T).Nonempty)
    (hU : @IsRandomInadaUtility _ (optionalSigmaAlgebra 𝓕) U) {y : ℝ} (hy : 0 < y) :
    letI : MeasurableSpace (ℝ≥0 × Ω) := optionalSigmaAlgebra 𝓕
    let μ := hκ.optionalClockMeasure T P
    let G := clockDeflatorRates 𝓕 P S T
    let C := polarL0 μ G
    let D := polarL0 μ C
    (fun _ ↦ 1) ∈ C →
    (∀ x > 0, ⊥ < randomPrimalUtilityValue μ U C x) →
    (∀ p > 0, randomDualUtilityValue μ U D p < ⊤) →
    randomDualUtilityValue μ U D y = randomDualUtilityValue μ U G y := by
  let : MeasurableSpace (ℝ≥0 × Ω) := optionalSigmaAlgebra 𝓕
  let μ := hκ.optionalClockMeasure T P
  let G := clockDeflatorRates 𝓕 P S T
  let : IsFiniteMeasure μ := hκ.isFiniteMeasure_optionalClockMeasure hi
  change (fun _ ↦ 1) ∈ polarL0 μ G →
    (∀ x > 0, ⊥ < randomPrimalUtilityValue μ U (polarL0 μ G) x) →
    (∀ p > 0, randomDualUtilityValue μ U (polarL0 μ (polarL0 μ G)) p < ⊤) → _
  intro hC hu hv
  have hGp (g : ℝ≥0 × Ω → ℝ) (hg : g ∈ G) : AEMeasurable g μ ∧ ∀ᵐ z ∂μ, 0 < g z := by
    obtain ⟨Z, hZ, rfl⟩ := hg
    have hm := measurable_clockDeflator hZ
    exact ⟨hm.aemeasurable, hκ.ae_optionalClockMeasure_of_forall
      (measurableSet_lt measurable_const hm) hZ.pos⟩
  have hGn : G ⊆ nonnegL0 μ := fun g hg ↦ ⟨(hGp g hg).1, (hGp g hg).2.mono fun _ h ↦ h.le⟩
  obtain ⟨g, hg⟩ := hne
  have hCD : IsUtilityDualPair μ (polarL0 μ G) (polarL0 μ (polarL0 μ G)) :=
    ⟨(polarL0_polarL0_polarL0 hGn).symm, rfl, hC,
      g, subset_polarL0_polarL0 hGn hg, (hGp g hg).2⟩
  exact hCD.randomDualUtilityValue_eq_of_countableMixtures hU
    hκ.hasCountableUtilityMixtures_clockDeflatorRates hGp ⟨g, hg⟩ hu hv hy

end Clock

end MathFinLib
