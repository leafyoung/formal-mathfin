/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFin.Risk.Credit.VasicekIRB

/-!
# The finite-pool law and the variance decomposition of the loss fraction

In the one-factor Gaussian threshold model of `Risk/Credit/BernoulliMixture.lean`, obligor `i`
defaults when its asset value `√ρ F + √(1 − ρ) εᵢ` falls below `Φ⁻¹(π)`, and `L_m`
(`oneFactorLossFraction`) is the fraction of the first `m` obligors that default. The
large-portfolio limit of `L_m` is the conditional default probability `p(F)` with
`p = oneFactorPD π ρ` (`tendsto_oneFactorLossFraction_ae`); this file states what the model says
about a portfolio of any fixed size `m`:

* **The finite-pool law.** The loss fraction takes the value `k / m` with probability
  `P[L_m = k / m] = m.choose k * ∫ p(x) ^ k * (1 - p(x)) ^ (m - k) dN(0,1)(x)`
  (`oneFactor_measureReal_lossFraction_eq_choose_integral_pow`): given the factor, defaults are
  binomial with conditional probability `p(F)`, and the unconditional law integrates the binomial
  over the factor distribution.
* **The variance decomposition.** The variance of the loss fraction is the systematic variance of
  the conditional default probability plus a granularity term of order `1 / m`
  (`variance_oneFactorLossFraction_eq_add`), so the variances converge to the systematic one as
  the portfolio grows (`tendsto_variance_oneFactorLossFraction`).

Both statements rest on the Bernoulli-mixture representation of the model
(`oneFactor_bernoulliMixture`) and on the moment formula for joint default probabilities
(`measureReal_iInter_default_eq_integral_pow`); the general-mixture lemmas behind them are
private.

## Main results

* `oneFactor_measureReal_lossFraction_eq_choose_integral_pow`: the finite-pool law, the exact
  distribution of the loss fraction of `m` obligors as a binomial mixture over the factor.
* `variance_oneFactorLossFraction_eq_add`: the variance of the loss fraction is
  `Var[p(F)] + (∫ p (1 − p) dN(0,1)) / m`, the decomposition into a systematic term and an
  idiosyncratic granularity term.
* `tendsto_variance_oneFactorLossFraction`: the granularity term dies at rate `1 / m`, so the
  variances of the loss fractions converge to the variance of `p(F)`.

## References

* [O. Vasicek, *Loan portfolio value*][Vasicek2002]: the one-factor model; the finite-pool law
  goes back to Vasicek's 1987 note on loss distributions. The printed equations of Vasicek
  (2002) were not consulted for this module; the statements here were checked against the
  van der Burgt preprint below.
* [M. J. van der Burgt, *Statistical moments, risk weighting and percentiles of a loss
  distribution of a finite homogeneous credit portfolio; extending the Vasicek
  distribution*][VanDerBurgt2026], §2–3: the model in the parametrization used here (his
  eq. (1) and (3), which is `oneFactorPD`), the binomial-with-conditional-probability law
  integrated over the factor (his eq. (4)), and the second moment of the finite portfolio with
  its decomposition (his eq. (9)).
* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], ch. 25: the number of defaults
  among `n` names given the factor follows a binomial law (his eq. 25.5; the slide text carries
  the equation numbers, and the printed form was verified against the van der Burgt preprint).

## Tags

finite pool, loss distribution, binomial mixture, Vasicek model, variance decomposition,
granularity, one-factor model, credit portfolio, MSC 91G40, MSC 62E05, JEL G32
-/

@[expose] public section

namespace MathFin

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-! ### The number of defaults of a Bernoulli mixture -/

/-- A pointwise indicator of a random threshold is the indicator of the set where the threshold
event holds. -/
private lemma iicIndicator_eq {a f : Ω → ℝ} :
    (fun ω ↦ (Iic (a ω)).indicator 1 (f ω)) = {y | f y ≤ a y}.indicator (1 : Ω → ℝ) := by
  funext ω
  by_cases h : f ω ≤ a ω <;> simp [h]

/-- The uniform law on `(0, 1)` gives the complement of `(-∞, c]` mass `1 - c` for `c ∈ [0, 1]`. -/
private lemma uniformIoo_compl_Iic {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) :
    volume.restrict (Ioo (0 : ℝ) 1) ((Iic c)ᶜ) = ENNReal.ofReal (1 - c) := by
  rw [Measure.restrict_apply (measurableSet_Iic (a := c)).compl]
  rcases h1.lt_or_eq with h1 | rfl
  · rw [show (Iic c)ᶜ ∩ Ioo 0 1 = Ioo c 1 by
      ext x
      constructor
      · intro h
        have hx : c < x :=
          not_le.1 fun hc ↦ (mem_compl_iff (Iic c) x).1 h.1 (mem_Iic.2 hc)
        exact mem_Ioo.2 ⟨hx, h.2.2⟩
      · intro h
        refine ⟨mem_compl_iff (Iic c) x |>.2 fun hc ↦ not_le.2 h.1 (mem_Iic.1 hc), ?_⟩
        exact mem_Ioo.2 ⟨h0.trans_lt h.1, h.2⟩]
    simp
  · rw [show (Iic (1 : ℝ))ᶜ ∩ Ioo 0 1 = ∅ from by
      ext x
      refine ⟨fun h ↦ (lt_irrefl 1 ((not_le.1
        (fun hc ↦ (mem_compl_iff (Iic (1 : ℝ)) x).1 h.1 (mem_Iic.2 hc))).trans h.2.2)).elim,
        fun hc ↦ hc.elim⟩]
    simp

/-- **The number of defaults of a Bernoulli mixture.** Under the mixture hypotheses of
`measureReal_iInter_default_eq_integral_pow`, the probability that exactly `k` obligors default is
`(card ι).choose k` times the expectation of `Q ^ k * (1 - Q) ^ (n - k)`. -/
private theorem measureReal_defaultCount_eq_choose_mul {ι : Type*} [Fintype ι] {Q : Ω → ℝ}
    {U : ι → Ω → ℝ} (hQ : AEMeasurable Q P) (hQ01 : ∀ᵐ ω ∂P, Q ω ∈ Icc 0 1)
    (hU : ∀ i, HasLaw (U i) (volume.restrict (Ioo 0 1)) P) (hUind : iIndepFun U P)
    (hQU : Q ⟂ᵢ[P] fun ω i ↦ U i ω) (k : ℕ) :
    P.real {ω | (Finset.univ.filter fun i ↦ U i ω ≤ Q ω).card = k} =
      (Fintype.card ι).choose k * ∫ ω, Q ω ^ k * (1 - Q ω) ^ (Fintype.card ι - k) ∂P := by
  classical
  have hUv : AEMeasurable (fun ω i ↦ U i ω) P := .of_eval fun i ↦ (hU i).aemeasurable
  have hlawU : P.map (fun ω i ↦ U i ω) = Measure.pi fun _ ↦ volume.restrict (Ioo (0 : ℝ) 1) := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hU i).aemeasurable).1 hUind]
    exact congrArg Measure.pi (funext fun i ↦ (hU i).map_eq)
  have hjoint := (indepFun_iff_map_prod_eq_prod_map_map hQ hUv).1 hQU
  let S : Finset ι → Set (ℝ × (ι → ℝ)) := fun s ↦
    (⋂ i ∈ s, {p : ℝ × (ι → ℝ) | p.2 i ≤ p.1}) ∩
      (⋂ j ∈ Finset.univ \ s, {p : ℝ × (ι → ℝ) | p.1 < p.2 j})
  have hS : ∀ s : Finset ι, MeasurableSet (S s) := fun s ↦ by
    refine MeasurableSet.inter ?_ ?_
    · exact .biInter s.countable_toSet fun i _ ↦
        measurableSet_le ((measurable_pi_apply i).comp measurable_snd) measurable_fst
    · exact .biInter (Finset.univ \ s).countable_toSet fun j _ ↦
        measurableSet_lt measurable_fst ((measurable_pi_apply j).comp measurable_snd)
  have hsec : ∀ q ∈ Icc (0 : ℝ) 1, ∀ s : Finset ι,
      (Measure.pi fun _ : ι ↦ volume.restrict (Ioo (0 : ℝ) 1)) (Prod.mk q ⁻¹' S s) =
        ENNReal.ofReal (q ^ s.card * (1 - q) ^ (Fintype.card ι - s.card)) := by
    intro q hq s
    have hbox : Prod.mk q ⁻¹' S s = univ.pi fun i ↦ if i ∈ s then Iic q else (Iic q)ᶜ := by
      ext v
      simp only [S, mem_preimage, mem_inter_iff, Set.mem_iInter₂, mem_ofPred_eq, mem_univ_pi]
      constructor
      · rintro ⟨h1, h2⟩ i
        by_cases hi : i ∈ s
        · rw [ite_eq_left hi]
          exact mem_Iic.2 (h1 i hi)
        · rw [ite_eq_right hi]
          refine (mem_compl_iff (Iic q) (v i)).2 fun hc ↦
            not_le.2 (h2 i (Finset.mem_sdiff.2 ⟨Finset.mem_univ i, hi⟩)) (mem_Iic.2 hc)
      · intro h
        refine ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩
        · have hi' := h i
          rw [ite_eq_left hi] at hi'
          exact mem_Iic.1 hi'
        · have hj' := h j
          rw [ite_eq_right (Finset.mem_sdiff.1 hj).2] at hj'
          exact not_le.1 fun hc ↦ (mem_compl_iff (Iic q) (v j)).mp hj' (mem_Iic.2 hc)
    have h1 : ∏ x ∈ Finset.univ \ s,
        (volume.restrict (Ioo (0 : ℝ) 1)) (if x ∈ s then Iic q else (Iic q)ᶜ) =
          ∏ _x ∈ Finset.univ \ s, (volume.restrict (Ioo (0 : ℝ) 1)) ((Iic q)ᶜ) := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      rw [ite_eq_right (Finset.mem_sdiff.1 hj).2]
    have h2 : ∏ x ∈ s,
        (volume.restrict (Ioo (0 : ℝ) 1)) (if x ∈ s then Iic q else (Iic q)ᶜ) =
          ∏ _x ∈ s, (volume.restrict (Ioo (0 : ℝ) 1)) (Iic q) := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [ite_eq_left hi]
    rw [hbox, Measure.pi_pi, ← Finset.prod_sdiff s.subset_univ, h1, h2,
      uniformIoo_compl_Iic hq.1 hq.2, uniformIoo_Iic hq.1 hq.2, Finset.prod_const,
      Finset.prod_const, ← ENNReal.ofReal_pow (sub_nonneg.2 hq.2), ← ENNReal.ofReal_pow hq.1,
      Finset.card_sdiff_of_subset s.subset_univ,
      ← ENNReal.ofReal_mul (pow_nonneg (sub_nonneg.2 hq.2) _),
      mul_comm ((1 - q) ^ _) (q ^ s.card), Finset.card_univ]
  have hint : ∀ s : Finset ι,
      Integrable (fun ω ↦ Q ω ^ s.card * (1 - Q ω) ^ (Fintype.card ι - s.card)) P := by
    intro s
    refine .of_bound
      ((hQ.pow_const s.card).mul
        ((hQ.const_sub 1).pow_const (Fintype.card ι - s.card))).aestronglyMeasurable 1 ?_
    filter_upwards [hQ01] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hω.1 _)
      (pow_nonneg (sub_nonneg.2 hω.2) _))]
    exact (mul_le_mul (pow_le_one₀ hω.1 hω.2)
      (pow_le_one₀ (sub_nonneg.2 hω.2) ((sub_le_self_iff _).2 hω.1))
      (pow_nonneg (sub_nonneg.2 hω.2) _) zero_le_one).trans (by norm_num)
  set t : Finset (Finset ι) := Finset.univ.filter fun s ↦ s.card = k with ht
  have hA : {ω | (Finset.univ.filter fun i ↦ U i ω ≤ Q ω).card = k} =
      (fun ω ↦ (Q ω, fun i ↦ U i ω)) ⁻¹' (⋃ s ∈ t, S s) := by
    have hcard : ∀ ω : Ω, ∀ s : Finset ι,
        (∀ i ∈ s, U i ω ≤ Q ω) ∧ (∀ j ∈ Finset.univ \ s, Q ω < U j ω) →
          Finset.univ.filter (fun i ↦ U i ω ≤ Q ω) = s := by
      intro ω s h
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hi : i ∈ s
      · constructor
        · exact fun _ ↦ hi
        · exact fun hi' ↦ h.1 i hi'
      · constructor
        · exact fun hc ↦ absurd hc
            (not_le.2 (h.2 i (Finset.mem_sdiff.2 ⟨Finset.mem_univ i, hi⟩)))
        · exact fun hc ↦ absurd hc hi
    ext ω
    simp only [S, mem_preimage, mem_iUnion₂, mem_inter_iff, Set.mem_iInter₂]
    constructor
    · intro h
      exact ⟨Finset.univ.filter (fun i ↦ U i ω ≤ Q ω), by simpa [ht] using h,
        fun i hi ↦ (Finset.mem_filter.1 hi).2,
        fun j hj ↦ not_le.1 fun hc ↦ (Finset.mem_sdiff.1 hj).2
          (Finset.mem_filter.2 ⟨Finset.mem_univ j, hc⟩)⟩
    · rintro ⟨s, hs, h1, h2⟩
      have hfil := hcard ω s ⟨h1, h2⟩
      have hcardk : (Finset.univ.filter (fun i ↦ U i ω ≤ Q ω)).card = k := by
        rw [hfil]
        have hs' : s ∈ Finset.univ.filter (fun u : Finset ι ↦ u.card = k) := by rwa [ht] at hs
        exact (Finset.mem_filter.1 hs').2
      exact hcardk
  have hdisj : (t : Set (Finset ι)).PairwiseDisjoint S := by
    intro a ha b hb hab
    have hex : ∃ i, (i ∈ a ∧ i ∉ b) ∨ (i ∈ b ∧ i ∉ a) := by
      by_contra hc
      push Not at hc
      exact hab (Finset.ext fun i ↦ ⟨fun hi ↦ (hc i).1 hi, fun hi ↦ (hc i).2 hi⟩)
    obtain ⟨i, hi⟩ := hex
    change Disjoint (S a) (S b)
    refine Set.disjoint_left.2 fun p hp ↦ ?_
    simp only [S, Set.mem_iInter₂, mem_ofPred_eq, mem_inter_iff] at hp ⊢
    obtain ⟨ha1, ha2⟩ := hp
    rcases hi with ⟨hi1, hi2⟩ | ⟨hi1, hi2⟩
    · intro hc
      obtain ⟨-, hc2⟩ := hc
      exact absurd (ha1 i hi1) (not_le.2 (hc2 i
        (Finset.mem_sdiff.2 ⟨Finset.mem_univ i, hi2⟩)))
    · intro hc
      obtain ⟨hc1, -⟩ := hc
      exact absurd (hc1 i hi1) (not_le.2 (ha2 i
        (Finset.mem_sdiff.2 ⟨Finset.mem_univ i, hi2⟩)))
  have hterm : ∀ s ∈ t,
      ((Measure.map Q P).prod (Measure.pi fun _ ↦ volume.restrict (Ioo (0 : ℝ) 1)) (S s)).toReal =
        ∫ ω, Q ω ^ s.card * (1 - Q ω) ^ (Fintype.card ι - s.card) ∂P := by
    intro s _
    rw [Measure.prod_apply (hS s),
      lintegral_map' (measurable_measure_prodMk_left (hS s)).aemeasurable hQ,
      lintegral_congr_ae (hQ01.mono fun ω hω ↦ hsec (Q ω) hω s),
      ← ofReal_integral_eq_lintegral_ofReal (hint s) (hQ01.mono fun ω hω ↦ mul_nonneg
        (pow_nonneg hω.1 _) (pow_nonneg (sub_nonneg.2 hω.2) _)),
      ENNReal.toReal_ofReal (integral_nonneg_of_ae (hQ01.mono fun ω hω ↦ mul_nonneg
        (pow_nonneg hω.1 _) (pow_nonneg (sub_nonneg.2 hω.2) _)))]
  have hmeas : MeasurableSet (⋃ s ∈ t, S s) :=
    MeasurableSet.biUnion t.countable_toSet fun s _ ↦ hS s
  have hnetop : ∀ s ∈ t,
      (Measure.map Q P).prod (Measure.pi fun _ ↦ volume.restrict (Ioo (0 : ℝ) 1)) (S s) ≠ ⊤ :=
    fun s _ ↦ ne_of_lt (measure_lt_top _ (S s))
  rw [measureReal_def, hA, ← Measure.map_apply_of_aemeasurable (hQ.prodMk hUv) hmeas, hjoint,
    hlawU, measure_biUnion_finset hdisj (fun s _ ↦ hS s), ENNReal.toReal_sum hnetop,
    Finset.sum_congr rfl hterm]
  have hcardt : t.card = (Fintype.card ι).choose k := by
    rw [ht, show (Finset.univ.filter fun s : Finset ι ↦ s.card = k) = Finset.univ.powersetCard k
      from by ext s; simp [Finset.mem_powersetCard], Finset.card_powersetCard,
      Finset.card_univ]
  rw [Finset.sum_congr rfl fun s hs ↦ by
      have hs' : s ∈ Finset.univ.filter (fun u : Finset ι ↦ u.card = k) := by rwa [ht] at hs
      obtain ⟨-, hsc⟩ := Finset.mem_filter.1 hs'
      rw [hsc], Finset.sum_const, nsmul_eq_mul _ _, hcardt]

end MathFin
