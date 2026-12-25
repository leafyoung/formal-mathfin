/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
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

For expected shortfall the worst case is known exactly. Subadditivity bounds `ES_α(X + Y)` by
`ES_α(X) + ES_α(Y)` under every dependence, and the **comonotone coupling**, the quantile
transforms of one uniform variable (the comonotonicity copula with the given margins), attains the
bound (`isGreatest_expectedShortfall_add`). The same coupling has additive value-at-risk
(`valueAtRisk_quantile_add_quantile`), but that is not the largest value-at-risk over the
couplings in general, and no such claim is made here. When the tail above `α` of `n` equal
integrable marginals is completely mixable, `n · ES_α` is the largest `x` for which some coupling
gives the sum a value-at-risk of at least `x` at every level in `(α, 1)`
(`Risk/CompleteMixability/WorstValueAtRisk.lean`). The same worst case holds for any finite
family of integrable margins, not only two: the comonotone coupling maximizes
`ES_α(X₁ + ⋯ + X_n)` at `∑ i, ES_α(μ i)` (`isGreatest_expectedShortfall_sum`), and the
value-at-risk of the comonotone sum is the sum of the quantiles at every level
(`valueAtRisk_quantile_sum`). The two-loss theorem is the instance `ι := Fin 2`.

## Main definitions

* `capCall`: the capped call `x ↦ min ((x − t)⁺, c) / c`, valued in `[0, 1]`.

## Main results

* `valueAtRisk_sum_le_of_dual`: weak duality. A family of nonnegative functions covering the
  level `s`, with total mass at most `1 − α` under the marginals, bounds the value-at-risk of
  the sum by `s`, for every dependence.
* `one_le_sum_capCall`: the capped calls with thresholds `t` cover the level `∑ t i + c`.
* `valueAtRisk_sum_le_of_capCall`: the dual bound with capped calls.
* `valueAtRisk_quantile_add_quantile`: under a uniform variable `U`, the value-at-risk of
  `q_μ(U) + q_ν(U)` is `q_μ(α) + q_ν(α)`.
* `map_comonotoneCopula_quantile`: the comonotonicity copula pushed through the two quantile
  functions is the law of `(q_μ(U), q_ν(U))`.
* `isGreatest_expectedShortfall_add`: over all couplings of two integrable margins, the largest
  expected shortfall of the sum is `ES_α(μ) + ES_α(ν)`, attained by the comonotone coupling.
* `valueAtRisk_quantile_sum`: under a uniform variable `U`, the value-at-risk of the sum of
  the quantile functions of any finite family, over a finset of indices, is the sum of the
  quantiles.
* `isGreatest_expectedShortfall_sum`: over all couplings of finitely many integrable margins,
  the largest expected shortfall of the sum is `∑ i, ES_α(μ i)`, attained by the comonotone
  coupling. The two-loss theorem is the instance `ι := Fin 2`.

## References

* [P. Embrechts and G. Puccetti, *Bounds for functions of dependent risks*][EmbrechtsPuccetti2006]
* [G. Puccetti and L. Rüschendorf, *Bounds for joint portfolios of dependent
  risks*][PuccettiRuschendorf2012]
* [A. J. McNeil, R. Frey and P. Embrechts, *Quantitative Risk Management: Concepts, Techniques and
  Tools*][McNeilFreyEmbrechts]
* [R. Kaas, M. Goovaerts, J. Dhaene and M. Denuit, *Modern Actuarial Risk Theory: Using
  R*][KaasEtAl2008]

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

/-- The standard normal CDF pushes the standard normal law to the uniform law on `(0, 1)`. -/
private lemma hasLaw_Phi_uniform :
    HasLaw Phi (volume.restrict (Ioo 0 1)) (gaussianReal 0 1) := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  simpa only [cdf_gaussianReal_zero_one, id_eq] using
    hasLaw_cdf (μ := gaussianReal 0 1) HasLaw.id continuous_cdf

/-- Any law's quantile function, read through the standard normal CDF, is monotone: `Φ` takes
every real level into `(0, 1)`, where the quantile is monotone. -/
private lemma mono_quantile_comp_Phi (κ : Measure ℝ) : Monotone fun z ↦ quantile κ (Phi z) :=
  fun _ _ h ↦ monotoneOn_quantile (Phi_mem_Ioo _) (Phi_mem_Ioo _) (Phi_le_Phi h)

/-- Any law's quantile function, read through the standard normal CDF, is lower semicontinuous. -/
private lemma lsc_quantile_comp_Phi (κ : Measure ℝ) :
    LowerSemicontinuous fun z ↦ quantile κ (Phi z) := by
  refine lowerSemicontinuous_iff_isClosed_preimage.2 fun x ↦ ?_
  rw [show (fun z ↦ quantile κ (Phi z)) ⁻¹' Iic x = Phi ⁻¹' Iic (cdf κ x) from
    Set.ext fun z ↦ quantile_le_iff (Phi_mem_Ioo z)]
  exact isClosed_Iic.preimage continuous_Phi

section Comonotone

variable (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {α : ℝ}

/-- **Quantiles of one uniform variable have additive value-at-risk**: with `U` uniform on
`(0, 1)`, `VaR_α(q_μ(U) + q_ν(U)) = q_μ(α) + q_ν(α)`. It is comonotone additivity
(`valueAtRisk_add_of_comonotone`) with a standard normal as the common factor, through
`U = Φ(Z)`. -/
theorem valueAtRisk_quantile_add_quantile (hα : α ∈ Ioo 0 1) :
    valueAtRisk (fun u ↦ quantile μ u + quantile ν u) (volume.restrict (Ioo 0 1)) α =
      quantile μ α + quantile ν α := by
  have hq (κ : Measure ℝ) [IsProbabilityMeasure κ] :
      valueAtRisk (fun z ↦ quantile κ (Phi z)) (gaussianReal 0 1) α = quantile κ α :=
    valueAtRisk_eq_quantile ((hasLaw_quantile κ).comp hasLaw_Phi_uniform)
  have h := valueAtRisk_add_of_comonotone (P := gaussianReal 0 1) (Z := id) aemeasurable_id
    (mono_quantile_comp_Phi μ) (lsc_quantile_comp_Phi μ) (mono_quantile_comp_Phi ν)
    (lsc_quantile_comp_Phi ν) hα
  simp only [id_eq, hq] at h
  rw [← h, valueAtRisk, valueAtRisk, ← hasLaw_Phi_uniform.map_eq,
    AEMeasurable.map_map_of_aemeasurable
      (by rw [hasLaw_Phi_uniform.map_eq]; exact aemeasurable_quantile.add aemeasurable_quantile)
      hasLaw_Phi_uniform.aemeasurable]
  rfl

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
/-- **The comonotone coupling through the copula**: the comonotonicity copula `M`, pushed through
the quantile functions of the two margins, is the law of `(q_μ(U), q_ν(U))`. -/
lemma map_comonotoneCopula_quantile :
    (comonotoneCopula (Fin 2)).map (fun v ↦ (quantile μ (v 0), quantile ν (v 1))) =
      (volume.restrict (Ioo 0 1)).map fun u ↦ (quantile μ u, quantile ν u) := by
  have hM : (comonotoneCopula (Fin 2)).map (fun v ↦ v 0) = volume.restrict (Ioo 0 1) :=
    isCopula_comonotoneCopula.map_eval 0
  have h01 : ∀ᵐ v ∂comonotoneCopula (Fin 2), v 1 = v 0 :=
    (ae_map_iff (by fun_prop) (measurableSet_eq_fun (measurable_pi_apply 1)
      (measurable_pi_apply 0))).2 (ae_of_all _ fun _ ↦ rfl)
  have hf : AEMeasurable (fun u ↦ (quantile μ u, quantile ν u))
      ((comonotoneCopula (Fin 2)).map fun v ↦ v 0) :=
    hM ▸ aemeasurable_quantile.prodMk aemeasurable_quantile
  calc (comonotoneCopula (Fin 2)).map (fun v ↦ (quantile μ (v 0), quantile ν (v 1)))
      = (comonotoneCopula (Fin 2)).map
          ((fun u ↦ (quantile μ u, quantile ν u)) ∘ fun v ↦ v 0) :=
        Measure.map_congr (h01.mono fun v hv ↦ by simp [hv])
    _ = _ := by
        rw [← AEMeasurable.map_map_of_aemeasurable hf (measurable_pi_apply 0).aemeasurable, hM]

/-- **The comonotone coupling is the worst case for expected shortfall**: among all couplings `π`
of two integrable margins `μ`, `ν`, the expected shortfall of the sum is largest, and equal to
`ES_α(μ) + ES_α(ν)`, at the comonotone coupling `M ∘ (q_μ, q_ν)⁻¹`. -/
theorem isGreatest_expectedShortfall_add (hμ : Integrable id μ) (hν : Integrable id ν)
    (hα : α ∈ Ioo 0 1) :
    IsGreatest {r | ∃ π : Measure (ℝ × ℝ), π.map Prod.fst = μ ∧ π.map Prod.snd = ν ∧
        expectedShortfall (fun p ↦ p.1 + p.2) π α = r}
      (expectedShortfall id μ α + expectedShortfall id ν α) := by
  have hq : AEMeasurable (fun u ↦ (quantile μ u, quantile ν u)) (volume.restrict (Ioo 0 1)) :=
    aemeasurable_quantile.prodMk aemeasurable_quantile
  constructor
  · refine ⟨(comonotoneCopula (Fin 2)).map fun v ↦ (quantile μ (v 0), quantile ν (v 1)), ?_⟩
    rw [map_comonotoneCopula_quantile]
    refine ⟨?_, ?_, ?_⟩
    · rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hq]
      exact (hasLaw_quantile μ).map_eq
    · rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hq]
      exact (hasLaw_quantile ν).map_eq
    have hlaw : ((volume.restrict (Ioo 0 1)).map fun u ↦ (quantile μ u, quantile ν u)).map
          (fun p ↦ p.1 + p.2) =
        (volume.restrict (Ioo 0 1)).map fun u ↦ quantile μ u + quantile ν u :=
      AEMeasurable.map_map_of_aemeasurable (by fun_prop) hq
    have hsum : EqOn
        (valueAtRisk (fun p ↦ p.1 + p.2)
          ((volume.restrict (Ioo 0 1)).map fun u ↦ (quantile μ u, quantile ν u)))
        (fun u ↦ valueAtRisk id μ u + valueAtRisk id ν u) (Ioo α 1) := by
      intro u hu
      have hu' : u ∈ Ioo 0 1 := ⟨hα.1.trans hu.1, hu.2⟩
      have h := valueAtRisk_quantile_add_quantile μ ν hu'
      rw [valueAtRisk] at h
      simp only [valueAtRisk, hlaw, h, Measure.map_id]
    rw [expectedShortfall, setIntegral_congr_fun measurableSet_Ioo hsum,
      integral_add (integrableOn_valueAtRisk_Ioo hμ hα) (integrableOn_valueAtRisk_Ioo hν hα),
      mul_add, expectedShortfall, expectedShortfall]
  · rintro r ⟨π, h₁, h₂, rfl⟩
    have : IsProbabilityMeasure π := ⟨by
      rw [← preimage_univ (f := Prod.fst (α := ℝ) (β := ℝ)),
        ← Measure.map_apply measurable_fst MeasurableSet.univ, h₁, measure_univ]⟩
    have hfst : Integrable Prod.fst π :=
      (integrable_map_measure aestronglyMeasurable_id measurable_fst.aemeasurable).1 (h₁ ▸ hμ)
    have hsnd : Integrable Prod.snd π :=
      (integrable_map_measure aestronglyMeasurable_id measurable_snd.aemeasurable).1 (h₂ ▸ hν)
    refine (expectedShortfall_add_le hfst hsnd hα).trans_eq ?_
    congr 1
    · simp only [expectedShortfall, valueAtRisk, h₁, Measure.map_id]
    · simp only [expectedShortfall, valueAtRisk, h₂, Measure.map_id]

end Comonotone

/-! ### The comonotone coupling is the worst case for any finite family -/

section ComonotoneFamily

variable {ι : Type*} [Fintype ι] {μ : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)] {α : ℝ}

omit [Fintype ι] in
/-- Comonotone additivity along a finite family, in the standard-normal coordinates: the
partial sums of `Φ`-transformed quantile functions are themselves monotone and lower
semicontinuous, so `valueAtRisk_add_of_comonotone` applies one summand at a time. -/
private lemma valueAtRisk_gaussian_quantile_sum (hα : α ∈ Ioo 0 1) (s : Finset ι) :
    valueAtRisk (fun z ↦ ∑ i ∈ s, quantile (μ i) (Phi z)) (gaussianReal 0 1) α
      = ∑ i ∈ s, quantile (μ i) α := by
  induction s using Finset.cons_induction with
  | empty => simp only [Finset.sum_empty, valueAtRisk_const 0 hα]
  | cons j s hj ih =>
      have hg : Monotone fun z ↦ ∑ i ∈ s, quantile (μ i) (Phi z) := fun a b h ↦
        Finset.sum_le_sum fun i _ ↦ mono_quantile_comp_Phi (μ i) h
      have hgl : LowerSemicontinuous fun z ↦ ∑ i ∈ s, quantile (μ i) (Phi z) :=
        lowerSemicontinuous_sum fun i _ ↦ lsc_quantile_comp_Phi (μ i)
      have hqj : valueAtRisk (fun z ↦ quantile (μ j) (Phi z)) (gaussianReal 0 1) α
          = quantile (μ j) α :=
        valueAtRisk_eq_quantile ((hasLaw_quantile (μ j)).comp hasLaw_Phi_uniform)
      have hcom := valueAtRisk_add_of_comonotone (P := gaussianReal 0 1) (Z := id)
        aemeasurable_id (mono_quantile_comp_Phi (μ j)) (lsc_quantile_comp_Phi (μ j)) hg hgl hα
      simp only [id_eq] at hcom
      simp only [Finset.sum_cons]
      rw [hcom, hqj, ih]

omit [Fintype ι] in
/-- **Quantiles of one uniform variable have additive value-at-risk over any finite family**:
with `U` uniform on `(0, 1)`, `VaR_α(∑ i ∈ s, q_{μ i}(U)) = ∑ i ∈ s, q_{μ i}(α)` for any
finset `s` of indices. The comonotone sum has the same law in the standard-normal coordinates
where comonotone additivity is proved (`valueAtRisk_gaussian_quantile_sum`). -/
theorem valueAtRisk_quantile_sum (hα : α ∈ Ioo 0 1) (s : Finset ι) :
    valueAtRisk (fun u ↦ ∑ i ∈ s, quantile (μ i) u) (volume.restrict (Ioo 0 1)) α
      = ∑ i ∈ s, quantile (μ i) α := by
  have key : ∀ t : Finset ι,
      AEMeasurable (fun u ↦ ∑ i ∈ t, quantile (μ i) u) (volume.restrict (Ioo 0 1)) := by
    intro t
    induction t using Finset.cons_induction with
    | empty => simp
    | cons j t hj ih => simp only [Finset.sum_cons]; exact aemeasurable_quantile.add ih
  have hlaw : (volume.restrict (Ioo 0 1)).map (fun u ↦ ∑ i ∈ s, quantile (μ i) u)
      = (gaussianReal 0 1).map (fun z ↦ ∑ i ∈ s, quantile (μ i) (Phi z)) := by
    rw [← hasLaw_Phi_uniform.map_eq]
    exact AEMeasurable.map_map_of_aemeasurable
      (by rw [hasLaw_Phi_uniform.map_eq]; exact key s)
      hasLaw_Phi_uniform.aemeasurable
  rw [valueAtRisk, hlaw]
  exact valueAtRisk_gaussian_quantile_sum hα s

end ComonotoneFamily

/-- The expected shortfall of a coordinate of a coupling is the expected shortfall of its
marginal law. -/
private lemma expectedShortfall_coord {ι : Type*} [Fintype ι] {μ : ι → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μ i)] {π : Measure (ι → ℝ)}
    (hm : ∀ i, π.map (fun x ↦ x i) = μ i) {α : ℝ} (i : ι) :
    expectedShortfall (fun x : ι → ℝ ↦ x i) π α = expectedShortfall id (μ i) α := by
  simp only [expectedShortfall, valueAtRisk, hm i, Measure.map_id]

/-- **Subadditivity along the coordinates of a coupling**: `ES_α(∑ i, X i) ≤ ∑ i, ES_α(μ i)`
whenever the coordinates of `π` have the laws `μ i`. It is the subadditivity axiom of
`expectedShortfall_isCoherentRiskMeasure`, read over the coordinates. -/
private lemma expectedShortfall_sum_le {ι : Type*} [Fintype ι] (μ : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] {π : Measure (ι → ℝ)} [IsProbabilityMeasure π]
    (hm : ∀ i, π.map (fun x ↦ x i) = μ i) (hμ : ∀ i, Integrable id (μ i)) {α : ℝ}
    (hα : α ∈ Ioo 0 1) :
    expectedShortfall (fun x : ι → ℝ ↦ ∑ i, x i) π α
      ≤ ∑ i, expectedShortfall id (μ i) α := by
  have hint (i : ι) : Integrable (fun x : ι → ℝ ↦ x i) π :=
    (hm i ▸ hμ i).comp_aemeasurable (measurable_pi_apply i).aemeasurable
  have hcoh : expectedShortfall (fun x : ι → ℝ ↦ ∑ i, x i) π α
      ≤ ∑ i, expectedShortfall (fun x ↦ x i) π α :=
    (expectedShortfall_isCoherentRiskMeasure (P := π) hα).sum_le Finset.univ
      fun i _ ↦ hint i
  refine le_trans hcoh ?_
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact (expectedShortfall_coord hm i).le


/-- **The comonotone coupling is the worst case for expected shortfall over any finite
family**: among all couplings `π` of finitely many integrable margins `μ i`, the expected
shortfall of the sum is largest, and equal to `∑ i, ES_α(μ i)`, at the comonotone coupling,
the law of `u ↦ fun i ↦ quantile (μ i) u` for one uniform `u` on `(0, 1)`. The value-at-risk
of the sum is the sum of the quantiles at every level (`valueAtRisk_quantile_sum`), so the
coupling is what attains the subadditivity bound. The two-loss theorem
`isGreatest_expectedShortfall_add` is the instance `ι := Fin 2`. -/
theorem isGreatest_expectedShortfall_sum {ι : Type*} [Fintype ι] (μ : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (hμ : ∀ i, Integrable id (μ i)) {α : ℝ}
    (hα : α ∈ Ioo 0 1) :
    IsGreatest {r | ∃ π : Measure (ι → ℝ), IsProbabilityMeasure π ∧
        (∀ i, π.map (fun x ↦ x i) = μ i) ∧ expectedShortfall (fun x ↦ ∑ i, x i) π α = r}
      (∑ i, expectedShortfall id (μ i) α) := by
  have hφm : Measurable fun x : ι → ℝ ↦ ∑ i, x i :=
    Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
  have hg : AEMeasurable (fun u i ↦ quantile (μ i) u) (volume.restrict (Ioo 0 1)) :=
    AEMeasurable.of_eval fun i ↦ aemeasurable_quantile
  have hmargin : ∀ i, Measure.map (fun x : ι → ℝ ↦ x i)
      (Measure.map (fun u i ↦ quantile (μ i) u) (volume.restrict (Ioo 0 1))) = μ i := by
    intro i
    rw [AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply i).aemeasurable hg]
    exact (hasLaw_quantile (μ i)).map_eq
  constructor
  · -- the comonotone coupling attains the bound
    have hgprob : IsProbabilityMeasure (Measure.map (fun u i ↦ quantile (μ i) u)
        (volume.restrict (Ioo 0 1))) := by
      refine ⟨?_⟩
      rw [Measure.map_apply_of_aemeasurable hg MeasurableSet.univ]
      simp
    have hlaw : Measure.map (fun x : ι → ℝ ↦ ∑ i, x i)
        (Measure.map (fun u i ↦ quantile (μ i) u) (volume.restrict (Ioo 0 1)))
        = Measure.map (fun u ↦ ∑ i, quantile (μ i) u) (volume.restrict (Ioo 0 1)) := by
      rw [AEMeasurable.map_map_of_aemeasurable hφm.aemeasurable hg]
      rfl
    have hsum : EqOn
        (valueAtRisk (fun x : ι → ℝ ↦ ∑ i, x i)
          (Measure.map (fun u i ↦ quantile (μ i) u) (volume.restrict (Ioo 0 1))))
        (fun u ↦ ∑ i, valueAtRisk id (μ i) u) (Ioo α 1) := by
      intro u hu
      have hu' : u ∈ Ioo 0 1 := ⟨hα.1.trans hu.1, hu.2⟩
      have h := valueAtRisk_quantile_sum (μ := μ) hu' (Finset.univ : Finset ι)
      rw [valueAtRisk] at h
      simp only [valueAtRisk, hlaw, h, Measure.map_id]
    refine ⟨Measure.map (fun u i ↦ quantile (μ i) u) (volume.restrict (Ioo 0 1)), hgprob,
      hmargin, ?_⟩
    rw [expectedShortfall, setIntegral_congr_fun measurableSet_Ioo hsum,
      integral_finsetSum _ fun i _ ↦ integrableOn_valueAtRisk_Ioo (hμ i) hα, Finset.mul_sum]
    refine Finset.sum_congr rfl
      (f := fun i ↦ (1 - α)⁻¹ * ∫ u in Ioo α 1, valueAtRisk id (μ i) u)
      (g := fun i ↦ expectedShortfall id (μ i) α) fun i _ ↦ by
      rw [expectedShortfall]
  · -- subadditivity along the coordinates, coherence's finite-sum form
    rintro r ⟨π, hprob, hm, rfl⟩
    exact expectedShortfall_sum_le (μ := μ) hm hμ hα

end MathFinLib
