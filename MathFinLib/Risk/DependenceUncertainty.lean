/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, Yang Ye
-/
module

public import MathFinLib.Probability.Dependence.Copula
public import MathFinLib.Probability.Gaussian.NormalQuantile
public import MathFinLib.Risk.ExpectedShortfall

/-!
# Risk of a sum under dependence uncertainty

The marginal laws `μ i` of losses `X i` are known, but their dependence is not. How large can
`VaR_α(X₁ + ⋯ + X_d)` be? Weak duality bounds it using the marginals alone. Let `f i ≥ 0` be
functions with `∑ f i (x i) ≥ 1` whenever `∑ x i > s`. Then `P(∑ X i > s) ≤ ∑ ∫ f i ∂μ i`. So
once that sum is at most `1 − α`, `VaR_α(∑ X i) ≤ s` under **every** joint law with these
marginals (`valueAtRisk_sum_le_of_dual`). That is the easy half of Rüschendorf's duality for
the worst-case value-at-risk.

The capped calls `x ↦ min ((x − t)⁺, c) / c` are one such family. With thresholds `t i`, they
cover the level `∑ t i + c` (`one_le_sum_capCall`). This is the dual bound of Embrechts and
Puccetti for homogeneous portfolios. Read with heterogeneous thresholds, it is the form of
Puccetti and Rüschendorf (`valueAtRisk_sum_le_of_capCall`). Each `∫ capCall` is a tail
integral of the marginal, so a rational choice of `t` and `c` gives a certificate. It is
checked by exact arithmetic for laws whose tail integrals are rational, for example the
Pareto laws with integer index.

For expected shortfall the worst case is known exactly. Subadditivity bounds `ES_α(∑ i, X i)` by `∑
i, ES_α(X i)` under every dependence, and the **comonotone coupling**, the quantile transforms of
one uniform variable (the comonotonicity copula with the given margins), attains the bound
(`expectedShortfall_sum_map_comonotoneCopula`, `isGreatest_expectedShortfall_sum`). The same
coupling has additive value-at-risk (`valueAtRisk_quantile_sum`), but that is not the largest
value-at-risk over the couplings in general, and no such claim is made here. When the tail above `α`
of `n` equal integrable marginals is completely mixable, `n · ES_α` is the largest `x` for which
some coupling gives the sum a value-at-risk of at least `x` at every level in `(α, 1)`
(`Risk/CompleteMixability/WorstValueAtRisk.lean`).

## Main definitions

* `capCall`: the capped call `x ↦ min ((x − t)⁺, c) / c`, valued in `[0, 1]`.

## Main results

* `valueAtRisk_sum_le_of_dual`: weak duality. A family of nonnegative functions covering the
  level `s`, with total mass at most `1 − α` under the marginals, bounds the value-at-risk of
  the sum by `s`, for every dependence.
* `one_le_sum_capCall`: the capped calls with thresholds `t` cover the level `∑ t i + c`.
* `valueAtRisk_sum_le_of_capCall`: the dual bound with capped calls.
* `valueAtRisk_quantile_sum`: under a uniform variable `U`, the value-at-risk of the sum of the
  `q_{μ i}(U)` is the sum of the `q_{μ i}(α)`; `valueAtRisk_quantile_add_quantile` is the case of
  two losses.
* `map_comonotoneCopula_quantile_pi`: the comonotonicity copula pushed through the quantile
  functions is the law of `(q_{μ i}(U))ᵢ`; `map_comonotoneCopula_quantile` states it for a pair.
* `expectedShortfall_sum_map_comonotoneCopula`: under the comonotone coupling of integrable margins,
  the expected shortfall of the sum is `∑ i, ES_α(μ i)`.
* `isGreatest_expectedShortfall_sum`: that is the largest value over all couplings of the margins;
  `isGreatest_expectedShortfall_add` is the case of two losses.

## References

* [P. Embrechts and G. Puccetti, *Bounds for functions of dependent risks*][EmbrechtsPuccetti2006]
* [G. Puccetti and L. Rüschendorf, *Bounds for joint portfolios of dependent
  risks*][PuccettiRuschendorf2012]
* [A. J. McNeil, R. Frey and P. Embrechts, *Quantitative Risk Management: Concepts, Techniques and
  Tools*][McNeilFreyEmbrechts]

## Tags

worst-case value-at-risk, dependence uncertainty, model uncertainty, risk aggregation, dual bound,
comonotonicity, copula, expected shortfall, rearrangement, Fréchet class, MSC 91G70, MSC 60E15,
JEL G32
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Set

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [Fintype ι] {X : ι → Ω → ℝ} {μ : ι → Measure ℝ} {α s : ℝ}

/-- **Weak duality for the value-at-risk of a sum.**

Let the losses `X i` have marginal laws `μ i`. Suppose nonnegative `f i` satisfy
`∑ f i (x i) ≥ 1` whenever `∑ x i > s`, and `∑ ∫ f i ∂μ i ≤ 1 − α`. Then
`VaR_α(∑ X i) ≤ s`. Only the marginals enter the hypotheses, so the bound holds for every
dependence between the losses. -/
theorem valueAtRisk_sum_le_of_dual (hXm : ∀ i, Measurable (X i))
    (hX : ∀ i, HasLaw (X i) (μ i) P) (hα : α ∈ Ioo 0 1) {f : ι → ℝ → ℝ}
    (hf0 : ∀ i x, 0 ≤ f i x) (hfi : ∀ i, Integrable (f i) (μ i))
    (hcover : ∀ x : ι → ℝ, s < ∑ i, x i → 1 ≤ ∑ i, f i (x i))
    (hmass : ∑ i, ∫ x, f i x ∂μ i ≤ 1 - α) :
    valueAtRisk (fun ω ↦ ∑ i, X i ω) P α ≤ s := by
  have hS : Measurable fun ω ↦ ∑ i, X i ω := Finset.measurable_sum _ fun i _ ↦ hXm i
  have hA : MeasurableSet {ω | s < ∑ i, X i ω} := measurableSet_lt measurable_const hS
  have hint (i : ι) : Integrable (fun ω ↦ f i (X i ω)) P := (hX i).integrable_comp (hfi i)
  have htail : P.real {ω | s < ∑ i, X i ω} ≤ 1 - α :=
    calc P.real {ω | s < ∑ i, X i ω}
        = ∫ ω, {ω | s < ∑ i, X i ω}.indicator 1 ω ∂P := (integral_indicator_one hA).symm
      _ ≤ ∫ ω, ∑ i, f i (X i ω) ∂P := by
          refine integral_mono_of_nonneg
            (ae_of_all _ fun ω ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
            (integrable_finsetSum _ fun i _ ↦ hint i) (ae_of_all _ fun ω ↦ ?_)
          by_cases h : s < ∑ i, X i ω
          · simpa [indicator_of_mem (show ω ∈ {ω | s < ∑ i, X i ω} from h)] using
              hcover (fun i ↦ X i ω) h
          · simpa [indicator_of_notMem (show ω ∉ {ω | s < ∑ i, X i ω} from h)] using
              Finset.sum_nonneg fun i _ ↦ hf0 i (X i ω)
      _ = ∑ i, ∫ x, f i x ∂μ i := by
          rw [integral_finsetSum _ fun i _ ↦ hint i]
          exact Finset.sum_congr rfl fun i _ ↦ (hX i).integral_comp (hfi i).aestronglyMeasurable
      _ ≤ 1 - α := hmass
  rw [valueAtRisk_le_iff hS.aemeasurable hα]
  have hc : {ω | ∑ i, X i ω ≤ s} = {ω | s < ∑ i, X i ω}ᶜ := by ext; simp
  rw [hc, probReal_compl_eq_one_sub hA]
  linarith

/-! ### Capped calls -/

/-- The **capped call** `x ↦ min ((x − t)⁺, c) / c`. Its value is `0` below `t`, it rises
linearly to `1` at `t + c`, and stays `1` above. -/
noncomputable def capCall (t c x : ℝ) : ℝ := min (max (x - t) 0) c / c

variable {t c x : ℝ}

lemma capCall_nonneg (hc : 0 < c) : 0 ≤ capCall t c x :=
  div_nonneg (le_min (le_max_right _ _) hc.le) hc.le

lemma capCall_le_one (hc : 0 < c) : capCall t c x ≤ 1 :=
  (div_le_one hc).2 (min_le_right _ _)

lemma continuous_capCall : Continuous (capCall t c) :=
  (((continuous_id.sub continuous_const).max continuous_const).min continuous_const).div_const c

/-- The capped calls with thresholds `t i` and common cap `c` cover the level `∑ t i + c`:
a sum above it makes `∑ capCall (t i) c (x i) ≥ 1`. -/
lemma one_le_sum_capCall {t : ι → ℝ} (hc : 0 < c) {x : ι → ℝ}
    (hx : ∑ i, t i + c < ∑ i, x i) : 1 ≤ ∑ i, capCall (t i) c (x i) := by
  by_cases h : ∃ j, t j + c ≤ x j
  · obtain ⟨j, hj⟩ := h
    have hj1 : capCall (t j) c (x j) = 1 := by
      rw [capCall, min_eq_right (le_max_of_le_left (by linarith)), div_self hc.ne']
    exact hj1.symm.le.trans
      (Finset.single_le_sum (fun i _ ↦ capCall_nonneg hc) (Finset.mem_univ j))
  · push Not at h
    have key (i : ι) : x i - t i ≤ c * capCall (t i) c (x i) := by
      rw [capCall, mul_div_cancel₀ _ hc.ne',
        min_eq_left (max_le_iff.2 ⟨by linarith [h i], hc.le⟩)]
      exact le_max_left _ _
    refine ((lt_mul_iff_one_lt_right hc).1 ?_).le
    calc c < ∑ i, x i - ∑ i, t i := by linarith
      _ = ∑ i, (x i - t i) := (Finset.sum_sub_distrib ..).symm
      _ ≤ ∑ i, c * capCall (t i) c (x i) := Finset.sum_le_sum fun i _ ↦ key i
      _ = c * ∑ i, capCall (t i) c (x i) := (Finset.mul_sum ..).symm

/-- **The dual bound with capped calls** (Embrechts–Puccetti; Puccetti–Rüschendorf). Take
thresholds `t i` and a cap `c > 0`. If the mean capped calls under the marginals sum to at most
`1 − α`, then `VaR_α(∑ X i) ≤ ∑ t i + c`, for every dependence between the losses. -/
theorem valueAtRisk_sum_le_of_capCall [∀ i, IsProbabilityMeasure (μ i)]
    (hXm : ∀ i, Measurable (X i)) (hX : ∀ i, HasLaw (X i) (μ i) P) (hα : α ∈ Ioo 0 1)
    {t : ι → ℝ} (hc : 0 < c) (hmass : ∑ i, ∫ x, capCall (t i) c x ∂μ i ≤ 1 - α) :
    valueAtRisk (fun ω ↦ ∑ i, X i ω) P α ≤ ∑ i, t i + c :=
  valueAtRisk_sum_le_of_dual (f := fun i ↦ capCall (t i) c) hXm hX hα
    (fun _ _ ↦ capCall_nonneg hc)
    (fun _ ↦ (integrable_const (1 : ℝ)).mono' continuous_capCall.aestronglyMeasurable
      (ae_of_all _ fun _ ↦ (Real.norm_of_nonneg (capCall_nonneg hc)).trans_le (capCall_le_one hc)))
    (fun _ ↦ one_le_sum_capCall hc) hmass

/-! ### The comonotone coupling is the worst case for expected shortfall -/

/-- **Quantiles of one uniform variable have additive value-at-risk**: with `U` uniform on
`(0, 1)`, `VaR_α(∑ i ∈ s, q_{μ i}(U)) = ∑ i ∈ s, q_{μ i}(α)`. It is comonotone additivity
(`valueAtRisk_add_of_comonotone`) with a standard normal as the common factor, through
`U = Φ(Z)`, applied one loss at a time. -/
theorem valueAtRisk_quantile_sum {ι : Type*} (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    {α : ℝ} (hα : α ∈ Ioo 0 1) (s : Finset ι) :
    valueAtRisk (fun u ↦ ∑ i ∈ s, quantile (μ i) u) (volume.restrict (Ioo 0 1)) α =
      ∑ i ∈ s, quantile (μ i) α := by
  have hΦ : HasLaw Phi (volume.restrict (Ioo 0 1)) (gaussianReal 0 1) := by
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    simpa only [cdf_gaussianReal_zero_one, id_eq] using
      hasLaw_cdf (μ := gaussianReal 0 1) HasLaw.id continuous_cdf
  have hmono (κ : Measure ℝ) : Monotone fun z ↦ quantile κ (Phi z) := fun _ _ h ↦
    monotoneOn_quantile (Phi_mem_Ioo _) (Phi_mem_Ioo _) (Phi_le_Phi h)
  have hlsc (κ : Measure ℝ) : LowerSemicontinuous fun z ↦ quantile κ (Phi z) := by
    refine lowerSemicontinuous_iff_isClosed_preimage.2 fun x ↦ ?_
    rw [show (fun z ↦ quantile κ (Phi z)) ⁻¹' Iic x = Phi ⁻¹' Iic (cdf κ x) from
      Set.ext fun z ↦ quantile_le_iff (Phi_mem_Ioo z)]
    exact isClosed_Iic.preimage continuous_Phi
  have hq (κ : Measure ℝ) [IsProbabilityMeasure κ] :
      valueAtRisk (fun z ↦ quantile κ (Phi z)) (gaussianReal 0 1) α = quantile κ α :=
    valueAtRisk_eq_quantile ((hasLaw_quantile κ).comp hΦ)
  have h : valueAtRisk (fun z ↦ ∑ i ∈ s, quantile (μ i) (Phi z)) (gaussianReal 0 1) α =
      ∑ i ∈ s, quantile (μ i) α := by
    induction s using Finset.cons_induction with
    | empty => simp only [Finset.sum_empty, valueAtRisk_const 0 hα]
    | cons j s hj ih =>
      have hadd := valueAtRisk_add_of_comonotone (P := gaussianReal 0 1) (Z := id)
        aemeasurable_id (hmono (μ j)) (hlsc (μ j))
        (fun _ _ hz ↦ Finset.sum_le_sum fun i _ ↦ hmono (μ i) hz)
        (lowerSemicontinuous_sum fun i _ ↦ hlsc (μ i) : LowerSemicontinuous fun z ↦
          ∑ i ∈ s, quantile (μ i) (Phi z)) hα
      simp only [id_eq, hq, ih] at hadd
      simpa only [Finset.sum_cons] using hadd
  rw [← h, valueAtRisk, valueAtRisk, ← hΦ.map_eq,
    AEMeasurable.map_map_of_aemeasurable
      (by rw [hΦ.map_eq]; exact Finset.aemeasurable_fun_sum s fun i _ ↦ aemeasurable_quantile)
      hΦ.aemeasurable]
  rfl

/-- **The comonotone coupling through the copula**: the comonotonicity copula `M`, pushed through
the quantile functions of the margins, is the law of `(q_{μ i}(U))ᵢ`. -/
lemma map_comonotoneCopula_quantile_pi {ι : Type*} [Countable ι] (μ : ι → Measure ℝ) :
    (comonotoneCopula ι).map (fun v i ↦ quantile (μ i) (v i)) =
      (volume.restrict (Ioo 0 1)).map fun u i ↦ quantile (μ i) u := by
  have hq : AEMeasurable (fun v i ↦ quantile (μ i) (v i)) (comonotoneCopula ι) :=
    AEMeasurable.of_eval fun i ↦ AEMeasurable.comp_measurable
      (g := quantile (μ i)) (f := fun v : ι → ℝ ↦ v i)
      (by rw [isCopula_comonotoneCopula.map_eval i]; exact aemeasurable_quantile)
      (measurable_pi_apply i)
  exact AEMeasurable.map_map_of_aemeasurable hq (by fun_prop)

/-- **Expected shortfall adds up under the comonotone coupling**: when the comonotonicity copula is
pushed through the quantile functions of integrable margins `μ i`, the expected shortfall of the sum
is `∑ i, ES_α(μ i)`. -/
theorem expectedShortfall_sum_map_comonotoneCopula {ι : Type*} [Fintype ι] (μ : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (hμ : ∀ i, Integrable id (μ i)) {α : ℝ}
    (hα : α ∈ Ioo 0 1) :
    expectedShortfall (fun x ↦ ∑ i, x i)
        ((comonotoneCopula ι).map fun v i ↦ quantile (μ i) (v i)) α =
      ∑ i, expectedShortfall id (μ i) α := by
  have hlaw : ((comonotoneCopula ι).map fun v i ↦ quantile (μ i) (v i)).map (fun x ↦ ∑ i, x i) =
      (volume.restrict (Ioo 0 1)).map fun u ↦ ∑ i, quantile (μ i) u := by
    rw [map_comonotoneCopula_quantile_pi]
    exact AEMeasurable.map_map_of_aemeasurable (by fun_prop)
      (AEMeasurable.of_eval fun i ↦ aemeasurable_quantile)
  have hsum : EqOn
      (valueAtRisk (fun x ↦ ∑ i, x i) ((comonotoneCopula ι).map fun v i ↦ quantile (μ i) (v i)))
      (fun u ↦ ∑ i, valueAtRisk id (μ i) u) (Ioo α 1) := by
    intro u hu
    have h := valueAtRisk_quantile_sum μ ⟨hα.1.trans hu.1, hu.2⟩ Finset.univ
    rw [valueAtRisk] at h
    simp only [valueAtRisk, hlaw, h, Measure.map_id]
  rw [expectedShortfall, setIntegral_congr_fun measurableSet_Ioo hsum,
    integral_finsetSum _ fun i _ ↦ integrableOn_valueAtRisk_Ioo (hμ i) hα, Finset.mul_sum]
  simp only [expectedShortfall]

/-- **The comonotone coupling is the worst case for expected shortfall**: among all couplings `π`
of finitely many integrable margins `μ i`, the largest expected shortfall of the sum is
`∑ i, ES_α(μ i)`. The comonotone coupling attains it
(`expectedShortfall_sum_map_comonotoneCopula`). -/
theorem isGreatest_expectedShortfall_sum {ι : Type*} [Fintype ι] (μ : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (hμ : ∀ i, Integrable id (μ i)) {α : ℝ}
    (hα : α ∈ Ioo 0 1) :
    IsGreatest {r | ∃ π : Measure (ι → ℝ), IsProbabilityMeasure π ∧
        (∀ i, π.map (fun x ↦ x i) = μ i) ∧ expectedShortfall (fun x ↦ ∑ i, x i) π α = r}
      (∑ i, expectedShortfall id (μ i) α) := by
  have hq : AEMeasurable (fun u i ↦ quantile (μ i) u) (volume.restrict (Ioo 0 1)) :=
    AEMeasurable.of_eval fun i ↦ aemeasurable_quantile
  constructor
  · refine ⟨_, ?_, fun i ↦ ?_, expectedShortfall_sum_map_comonotoneCopula μ hμ hα⟩ <;>
      rw [map_comonotoneCopula_quantile_pi]
    · infer_instance
    · rw [AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply i).aemeasurable hq]
      exact (hasLaw_quantile (μ i)).map_eq
  · rintro r ⟨π, _, hm, rfl⟩
    have hint (i : ι) : Integrable (fun x : ι → ℝ ↦ x i) π :=
      (hm i ▸ hμ i).comp_aemeasurable (measurable_pi_apply i).aemeasurable
    refine (expectedShortfall_sum_le Finset.univ (fun i _ ↦ hint i) hα).trans_eq ?_
    simp only [expectedShortfall, valueAtRisk, hm, Measure.map_id]

section TwoLosses

variable (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {α : ℝ}

/-- **Quantiles of one uniform variable have additive value-at-risk**, for two losses: with `U`
uniform on `(0, 1)`, `VaR_α(q_μ(U) + q_ν(U)) = q_μ(α) + q_ν(α)`. It is
`valueAtRisk_quantile_sum` for the family `![μ, ν]`. -/
theorem valueAtRisk_quantile_add_quantile (hα : α ∈ Ioo 0 1) :
    valueAtRisk (fun u ↦ quantile μ u + quantile ν u) (volume.restrict (Ioo 0 1)) α =
      quantile μ α + quantile ν α := by
  have : ∀ i, IsProbabilityMeasure (![μ, ν] i) := Fin.forall_fin_two.2 ⟨‹_›, ‹_›⟩
  simpa [Fin.sum_univ_two] using valueAtRisk_quantile_sum ![μ, ν] hα Finset.univ

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
/-- **The comonotone coupling through the copula**: the comonotonicity copula `M`, pushed through
the quantile functions of the two margins, is the law of `(q_μ(U), q_ν(U))`. -/
lemma map_comonotoneCopula_quantile :
    (comonotoneCopula (Fin 2)).map (fun v ↦ (quantile μ (v 0), quantile ν (v 1))) =
      (volume.restrict (Ioo 0 1)).map fun u ↦ (quantile μ u, quantile ν u) := by
  have hq (i : Fin 2) (κ : Measure ℝ) :
      AEMeasurable (fun v ↦ quantile κ (v i)) (comonotoneCopula (Fin 2)) :=
    AEMeasurable.comp_measurable (g := quantile κ) (f := fun v : Fin 2 → ℝ ↦ v i)
      (by rw [isCopula_comonotoneCopula.map_eval i]; exact aemeasurable_quantile)
      (measurable_pi_apply i)
  exact AEMeasurable.map_map_of_aemeasurable ((hq 0 μ).prodMk (hq 1 ν)) (by fun_prop)

/-- **The worst case for expected shortfall of two losses**: among all couplings `π` of two
integrable margins `μ`, `ν`, the largest expected shortfall of the sum is `ES_α(μ) + ES_α(ν)`. It is
`isGreatest_expectedShortfall_sum` for the family `![μ, ν]`, with pairs in place of functions on
`Fin 2`. -/
theorem isGreatest_expectedShortfall_add (hμ : Integrable id μ) (hν : Integrable id ν)
    (hα : α ∈ Ioo 0 1) :
    IsGreatest {r | ∃ π : Measure (ℝ × ℝ), π.map Prod.fst = μ ∧ π.map Prod.snd = ν ∧
        expectedShortfall (fun p ↦ p.1 + p.2) π α = r}
      (expectedShortfall id μ α + expectedShortfall id ν α) := by
  have : ∀ i, IsProbabilityMeasure (![μ, ν] i) := Fin.forall_fin_two.2 ⟨‹_›, ‹_›⟩
  have h := isGreatest_expectedShortfall_sum ![μ, ν] (Fin.forall_fin_two.2 ⟨hμ, hν⟩) hα
  simp only [Fin.sum_univ_two, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  have hpair : Measurable fun x : Fin 2 → ℝ ↦ (x 0, x 1) := by fun_prop
  have hvec : Measurable fun p : ℝ × ℝ ↦ ![p.1, p.2] := by fun_prop
  constructor
  · obtain ⟨π, _, ⟨h₁, h₂⟩, hr⟩ := h.1
    refine ⟨π.map fun x ↦ (x 0, x 1), ?_, ?_, ?_⟩
    · rwa [Measure.map_map measurable_fst hpair]
    · rwa [Measure.map_map measurable_snd hpair]
    · simp only [expectedShortfall, valueAtRisk] at hr ⊢
      rwa [Measure.map_map (by fun_prop) hpair]
  · rintro r ⟨π, h₁, h₂, rfl⟩
    have : IsProbabilityMeasure (π.map Prod.fst) := h₁ ▸ ‹_›
    have := Measure.isProbabilityMeasure_of_map (μ := π) measurable_fst.aemeasurable
    refine h.2 ⟨π.map fun p ↦ ![p.1, p.2], inferInstance,
      ⟨?_, ?_⟩, ?_⟩
    · rwa [Measure.map_map (measurable_pi_apply 0) hvec]
    · rwa [Measure.map_map (measurable_pi_apply 1) hvec]
    · simp only [expectedShortfall, valueAtRisk]
      rw [Measure.map_map (by fun_prop) hvec]
      rfl

end TwoLosses

end MathFinLib
