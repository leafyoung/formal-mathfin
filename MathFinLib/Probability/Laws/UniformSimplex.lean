/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Init
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Probability.ConditionalProbability

/-!
# The uniform law on the simplex

The simplex of `d + 1` weights is parametrised by its first `d` coordinates, which range over the
corner `{y ≥ 0, ∑ y ≤ 1}`; the last coordinate is what is left. The uniform law is the image of
normalised volume on the corner. The points lying above the fraction `s` of a given point `b` of
the simplex form a copy of the simplex scaled by `1 - s`, so their probability is `(1 - s) ^ d`.

## Main definitions

* `portfolioSimplex`: the ambient coordinate image of Mathlib's `StdSimplex`.
* `uniformSimplex`: the uniform law on the simplex of `d + 1` weights.

## Main results

* `uniformSimplex_real_le`: the probability of the points above `s • b`.
* `div_choose_le_integral_uniformSimplex`: a function which keeps at least `s ^ n` of its value at
  `b` on the points above `s • b` has mean at least that value divided by `(n + d).choose d`.

## References

* [T. M. Cover and J. A. Thomas, *Elements of Information Theory*][CoverThomas2006], §16.7

## Tags

uniform distribution, standard simplex, Dirichlet law, MSC 60E05
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Set Convexity
open scoped Pointwise

/-- The image of Mathlib's standard simplex in the ambient space of portfolio weights. -/
def portfolioSimplex (m : ℕ) : Set (Fin m → ℝ) :=
  Set.range (fun w : StdSimplex ℝ (Fin m) ↦ (w.weights : Fin m → ℝ))

/-- The ambient weights of the standard simplex are nonnegative and sum to one. -/
@[simp] theorem mem_portfolioSimplex {m : ℕ} {b : Fin m → ℝ} :
    b ∈ portfolioSimplex m ↔ (∀ i, 0 ≤ b i) ∧ ∑ i, b i = 1 := by
  rw [portfolioSimplex, StdSimplex.range_toFun_comp_weights]
  simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]

/-- The ambient image of the standard simplex is compact. -/
theorem isCompact_portfolioSimplex (m : ℕ) : IsCompact (portfolioSimplex m) :=
  isCompact_range (continuous_pi fun i ↦ StdSimplex.continuous_weights_apply ℝ i)

private def corner (d : ℕ) : Set (Fin d → ℝ) := {y | (∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ 1}

private def lift {d : ℕ} (y : Fin d → ℝ) : Fin (d + 1) → ℝ := Fin.snoc y (1 - ∑ i, y i)

/-- The uniform law on the simplex of `d + 1` weights: the first `d` coordinates are uniform on the
corner `{y ≥ 0, ∑ y ≤ 1}` and the last one is what is left. -/
noncomputable def uniformSimplex (d : ℕ) : Measure (Fin (d + 1) → ℝ) :=
  (volume[|{y : Fin d → ℝ | (∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ 1}]).map
    fun y ↦ Fin.snoc y (1 - ∑ i, y i)

private theorem uniformSimplex_eq (d : ℕ) : uniformSimplex d = (volume[|corner d]).map lift := rfl

private theorem continuous_lift (d : ℕ) : Continuous (lift (d := d)) := by
  refine continuous_pi fun i ↦ ?_
  induction i using Fin.lastCases with
  | last => simp only [lift, Fin.snoc_last]; fun_prop
  | cast i => simp only [lift, Fin.snoc_castSucc]; fun_prop

private theorem lift_mem_iff {d : ℕ} (y : Fin d → ℝ) :
    lift y ∈ portfolioSimplex (d + 1) ↔ y ∈ corner d := by
  simp [lift, corner, Fin.forall_fin_succ', Fin.sum_univ_castSucc]

private theorem measurableSet_corner (d : ℕ) : MeasurableSet (corner d) := by
  have h : corner d = lift ⁻¹' portfolioSimplex (d + 1) := by
    ext y; exact (lift_mem_iff y).symm
  rw [h]
  exact ((isCompact_portfolioSimplex _).isClosed.preimage (continuous_lift d)).measurableSet

private theorem volume_corner_ne_zero (d : ℕ) : volume (corner d) ≠ 0 := by
  have hsub : univ.pi (fun _ : Fin d ↦ Icc (0 : ℝ) (d + 1 : ℝ)⁻¹) ⊆ corner d := by
    refine fun y hy ↦ ⟨fun i ↦ (hy i (mem_univ i)).1, ?_⟩
    refine (Finset.sum_le_sum fun i _ ↦ (hy i (mem_univ i)).2).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← div_eq_mul_inv,
      div_le_one (by positivity)]
    linarith
  refine (lt_of_lt_of_le ?_ (measure_mono hsub)).ne'
  rw [volume_pi_pi]
  simp only [Real.volume_Icc, sub_zero, Finset.prod_const]
  exact pos_iff_ne_zero.2 (pow_ne_zero _ (ENNReal.ofReal_pos.2 (by positivity)).ne')

private theorem volume_corner_ne_top (d : ℕ) : volume (corner d) ≠ ⊤ := by
  have hsub : corner d ⊆ univ.pi fun _ : Fin d ↦ Icc (0 : ℝ) 1 := fun y hy i _ ↦
    ⟨hy.1 i, (Finset.single_le_sum (fun j _ ↦ hy.1 j) (Finset.mem_univ i)).trans hy.2⟩
  exact ((measure_mono hsub).trans_lt
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).measure_lt_top).ne

instance (d : ℕ) : IsProbabilityMeasure (uniformSimplex d) := by
  have : IsProbabilityMeasure (volume[|corner d]) :=
    cond_isProbabilityMeasure_of_finite (volume_corner_ne_zero d) (volume_corner_ne_top d)
  exact (Measure.isProbabilityMeasure_map_iff (continuous_lift d).measurable.aemeasurable).2 this

/-- The uniform law is carried by the simplex. -/
theorem ae_uniformSimplex_mem (d : ℕ) :
    ∀ᵐ b ∂uniformSimplex d, b ∈ portfolioSimplex (d + 1) := by
  rw [uniformSimplex_eq]
  refine (ae_map_iff (continuous_lift d).measurable.aemeasurable
    (isCompact_portfolioSimplex _).measurableSet).2 ?_
  exact Measure.ae_smul_measure ((ae_restrict_mem (measurableSet_corner d)).mono
    fun y hy ↦ (lift_mem_iff y).2 hy) _

/-- A continuous function is integrable under the uniform law. -/
theorem _root_.Continuous.integrable_uniformSimplex {d : ℕ} {f : (Fin (d + 1) → ℝ) → ℝ}
    (hf : Continuous f) : Integrable f (uniformSimplex d) := by
  have h := hf.continuousOn.integrableOn_compact (μ := uniformSimplex d)
    (isCompact_portfolioSimplex (d + 1))
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (ae_uniformSimplex_mem d)] at h

/-- The points of the simplex above the fraction `s` of a point `b` of it have probability
`(1 - s) ^ d`. -/
theorem uniformSimplex_real_le {d : ℕ} {b : Fin (d + 1) → ℝ} (hb : b ∈ portfolioSimplex (d + 1))
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (uniformSimplex d).real {c | ∀ i, s * b i ≤ c i} = (1 - s) ^ d := by
  have ⟨hb₀, hb₁⟩ := mem_portfolioSimplex.mp hb
  set z : Fin d → ℝ := fun i ↦ s * b i.castSucc with hz
  have hsum : ∑ i : Fin d, b i.castSucc = 1 - b (Fin.last d) := by
    rw [← hb₁, Fin.sum_univ_castSucc]; ring
  have hset : lift ⁻¹' {c | ∀ i, s * b i ≤ c i} ∩ corner d = (z + ·) '' ((1 - s) • corner d) := by
    ext y
    have himg : y ∈ (z + ·) '' ((1 - s) • corner d) ↔ y - z ∈ (1 - s) • corner d := by
      simp [image_add_left, sub_eq_neg_add]
    have hmem : y - z ∈ (1 - s) • corner d ↔
        (∀ i, z i ≤ y i) ∧ ∑ i, (y i - z i) ≤ 1 - s := by
      rcases hs1.eq_or_lt with rfl | h
      · have hne : (corner d).Nonempty := ⟨0, by simp [corner]⟩
        rw [sub_self, zero_smul_set hne, mem_zero, sub_eq_zero]
        refine ⟨fun e ↦ by simp [e], fun ⟨h1, h2⟩ ↦ funext fun i ↦ le_antisymm ?_ (h1 i)⟩
        have := (Finset.single_le_sum (fun j _ ↦ sub_nonneg.2 (h1 j)) (Finset.mem_univ i)).trans h2
        linarith
      · have hpos : 0 < 1 - s := sub_pos.2 h
        rw [mem_smul_set_iff_inv_smul_mem₀ hpos.ne']
        simp only [corner, mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, Pi.sub_apply,
          ← Finset.mul_sum, mul_nonneg_iff_of_pos_left (inv_pos.2 hpos), sub_nonneg,
          inv_mul_le_iff₀ hpos, mul_one]
    rw [himg, hmem]
    have hzs : ∑ i, z i = s * (1 - b (Fin.last d)) := by rw [hz, ← hsum, Finset.mul_sum]
    have hlast : (∀ i, s * b i ≤ lift y i) ↔
        (∀ i, z i ≤ y i) ∧ s * b (Fin.last d) ≤ 1 - ∑ i, y i := by
      simp [lift, hz, Fin.forall_fin_succ']
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, hlast, Finset.sum_sub_distrib, hzs,
      corner]
    constructor
    · rintro ⟨⟨h1, h2⟩, -⟩
      exact ⟨h1, by linarith⟩
    · rintro ⟨h1, h2⟩
      have h3 : s * b (Fin.last d) ≤ 1 - ∑ i, y i := by linarith
      refine ⟨⟨h1, h3⟩, fun i ↦ (mul_nonneg hs0 (hb₀ _)).trans (h1 i), ?_⟩
      linarith [mul_nonneg hs0 (hb₀ (Fin.last d))]
  have hE : MeasurableSet {c : Fin (d + 1) → ℝ | ∀ i, s * b i ≤ c i} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun i ↦ measurableSet_le measurable_const (measurable_pi_apply i)
  rw [uniformSimplex_eq, map_measureReal_apply (continuous_lift d).measurable hE, measureReal_def,
    cond_apply (measurableSet_corner d), inter_comm, hset, image_add_left, measure_preimage_add,
    Measure.addHaar_smul_of_nonneg _ (sub_nonneg.2 hs1), Module.finrank_fin_fun, mul_left_comm,
    ENNReal.inv_mul_cancel (volume_corner_ne_zero d) (volume_corner_ne_top d), mul_one,
    ENNReal.toReal_ofReal (pow_nonneg (sub_nonneg.2 hs1) _)]

/-- **A lower bound for means over the simplex.** Let `b` be a point of the simplex, `A ≥ 0` and
`f` an integrable function which is at least `s ^ n * A` at every point of the simplex above
`s • b`, for `0 ≤ s ≤ 1`. Then the mean of `f` under the uniform law is at least
`A / (n + d).choose d`. -/
theorem div_choose_le_integral_uniformSimplex {d n : ℕ} {b : Fin (d + 1) → ℝ}
    (hb : b ∈ portfolioSimplex (d + 1)) {f : (Fin (d + 1) → ℝ) → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hf : Integrable f (uniformSimplex d))
    (h : ∀ c ∈ portfolioSimplex (d + 1), ∀ s ∈ Icc (0 : ℝ) 1, (∀ i, s * b i ≤ c i) →
      s ^ n * A ≤ f c) :
    A / (n + d).choose d ≤ ∫ c, f c ∂uniformSimplex d := by
  -- the Beta integral at natural exponents
  have hbeta (n : ℕ) :
      ((n : ℝ) + 1) * ∫ s in (0 : ℝ)..1, s ^ n * (1 - s) ^ d = ((n + 1 + d).choose d : ℝ)⁻¹ := by
    have h := Complex.betaIntegral_eval_nat_add_one_right (u := n + 1)
      (by norm_cast; omega) d
    have hl : Complex.betaIntegral (n + 1) (d + 1) =
        ((∫ s in (0 : ℝ)..1, s ^ n * (1 - s) ^ d : ℝ) : ℂ) := by
      rw [Complex.betaIntegral, ← intervalIntegral.integral_ofReal]
      exact intervalIntegral.integral_congr fun x _ ↦ by simp
    have hp (k : ℕ) : (∏ j ∈ Finset.range (k + 1), ((n : ℝ) + 1 + j)) * n.factorial =
        (n + 1 + k).factorial := by
      induction k with
      | zero => simp [Nat.factorial_succ]
      | succ k ih =>
        rw [Finset.prod_range_succ, mul_right_comm, ih,
          show n + 1 + (k + 1) = n + 1 + k + 1 by ring,
          Nat.factorial_succ (n + 1 + k)]
        push_cast
        ring
    rw [hl] at h
    have h' : (∫ s in (0 : ℝ)..1, s ^ n * (1 - s) ^ d) =
        d.factorial / ∏ j ∈ Finset.range (d + 1), ((n : ℝ) + 1 + j) := by
      refine Complex.ofReal_injective (h.trans ?_)
      push_cast
      rfl
    have hpos : (0 : ℝ) < ∏ j ∈ Finset.range (d + 1), ((n : ℝ) + 1 + j) :=
      Finset.prod_pos fun j _ ↦ by positivity
    rw [h', Nat.cast_choose ℝ (Nat.le_add_left d (n + 1)), Nat.add_sub_cancel, inv_div, ← hp d,
      Nat.factorial_succ]
    have : (n.factorial : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
  -- `t c` is the largest fraction of `b` below `c`
  have ⟨hb₀, hb₁⟩ := mem_portfolioSimplex.mp hb
  have hsupp : (Finset.univ.filter fun i ↦ 0 < b i).Nonempty := by
    by_contra hne
    have : ∑ i, b i = 0 := Finset.sum_eq_zero fun i _ ↦
      le_antisymm (not_lt.1 fun hi ↦ hne ⟨i, by simpa using hi⟩) (hb₀ i)
    linarith
  set t : (Fin (d + 1) → ℝ) → ℝ := fun c ↦
    (Finset.univ.filter fun i ↦ 0 < b i).inf' hsupp fun i ↦ c i / b i with ht
  have hle (c) (hc : c ∈ portfolioSimplex (d + 1)) (s : ℝ) :
      s ≤ t c ↔ ∀ i, s * b i ≤ c i := by
    simp only [ht, Finset.le_inf'_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun h i ↦ ?_, fun h i hi ↦ (le_div_iff₀ hi).2 (h i)⟩
    rcases (hb₀ i).lt_or_eq with hi | hi
    · exact (le_div_iff₀ hi).1 (h i hi)
    · rw [← hi, mul_zero]; exact (mem_portfolioSimplex.mp hc).1 i
  have ht01 (c) (hc : c ∈ portfolioSimplex (d + 1)) : t c ∈ Icc (0 : ℝ) 1 := by
    have ⟨hc₀, hc₁⟩ := mem_portfolioSimplex.mp hc
    refine ⟨(hle c hc 0).2 fun i ↦ by simpa using hc₀ i, ?_⟩
    have := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ (hle c hc _).1 le_rfl i
    rwa [← Finset.mul_sum, hb₁, hc₁, mul_one] at this
  have htm : Measurable t := measurable_of_Ici fun s ↦ by
    have : t ⁻¹' Ici s = ⋂ i ∈ Finset.univ.filter (fun i ↦ 0 < b i), {c | s ≤ c i / b i} := by
      ext c
      simp [ht, Finset.le_inf'_iff]
    rw [this]
    exact Finset.measurableSet_biInter _ fun i _ ↦
      measurableSet_le measurable_const ((measurable_pi_apply i).div_const _)
  have hint : Integrable (fun c ↦ t c ^ n) (uniformSimplex d) :=
    Integrable.of_bound (htm.pow_const n).aestronglyMeasurable 1
      ((ae_uniformSimplex_mem d).mono fun c hc ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (ht01 c hc).1 _)]
        exact pow_le_one₀ (ht01 c hc).1 (ht01 c hc).2)
  have hmean : ((n + d).choose d : ℝ)⁻¹ ≤ ∫ c, t c ^ n ∂uniformSimplex d := by
    cases n with
    | zero => simp
    | succ n =>
      -- the layer cake, with the levels `s ^ (n + 1)`
      have hlay := lintegral_comp_eq_lintegral_meas_le_mul (uniformSimplex d) (f := t)
        (g := fun s ↦ ((n : ℝ) + 1) * s ^ n)
        ((ae_uniformSimplex_mem d).mono fun c hc ↦ (ht01 c hc).1) htm.aemeasurable
        (fun _ _ ↦ (by fun_prop : Continuous fun s : ℝ ↦ ((n : ℝ) + 1) * s ^ n).intervalIntegrable
          _ _)
        ((ae_restrict_mem measurableSet_Ioi).mono fun s hs ↦
          mul_nonneg (by positivity) (pow_nonneg (le_of_lt hs) _))
      have hprim (x : ℝ) : ∫ s in (0 : ℝ)..x, ((n : ℝ) + 1) * s ^ n = x ^ (n + 1) := by
        rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow n.succ_ne_zero, sub_zero,
          mul_div_cancel₀ _ (by positivity)]
      simp only [hprim] at hlay
      have hlevel : EqOn
          (fun s ↦ uniformSimplex d {c | s ≤ t c} * ENNReal.ofReal (((n : ℝ) + 1) * s ^ n))
          ((Ioc 0 1).indicator fun s ↦ ENNReal.ofReal (((n : ℝ) + 1) * (s ^ n * (1 - s) ^ d)))
          (Ioi 0) := by
        intro s hs
        by_cases h1 : s ≤ 1
        · have he : uniformSimplex d {c | s ≤ t c} = ENNReal.ofReal ((1 - s) ^ d) := by
            rw [← uniformSimplex_real_le hb (le_of_lt hs) h1, ofReal_measureReal]
            exact measure_congr (Filter.eventuallyEqSet_iff.2 ((ae_uniformSimplex_mem d).mono
              fun c hc ↦ hle c hc s))
          rw [indicator_of_mem (show s ∈ Ioc (0 : ℝ) 1 from ⟨hs, h1⟩)]
          dsimp only
          rw [he, ← ENNReal.ofReal_mul (pow_nonneg (sub_nonneg.2 h1) _)]
          congr 1
          ring
        · have he : uniformSimplex d {c | s ≤ t c} = 0 :=
            measure_eq_zero_iff_ae_notMem.2 ((ae_uniformSimplex_mem d).mono
              fun c hc (hs' : s ≤ t c) ↦ h1 (hs'.trans (ht01 c hc).2))
          rw [indicator_of_notMem fun hm : s ∈ Ioc (0 : ℝ) 1 ↦ h1 hm.2]
          simp [he]
      rw [setLIntegral_congr_fun measurableSet_Ioi hlevel,
        setLIntegral_indicator measurableSet_Ioc, inter_eq_left.2 Ioc_subset_Ioi_self,
        ← ofReal_integral_eq_lintegral_ofReal
          (by fun_prop : Continuous fun s : ℝ ↦
            ((n : ℝ) + 1) * (s ^ n * (1 - s) ^ d)).integrableOn_Ioc
          ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ mul_nonneg (by positivity)
            (mul_nonneg (pow_nonneg hs.1.le _) (pow_nonneg (sub_nonneg.2 hs.2) _))),
        ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
        hbeta,
        ← ofReal_integral_eq_lintegral_ofReal hint
          ((ae_uniformSimplex_mem d).mono fun c hc ↦ pow_nonneg (ht01 c hc).1 _)] at hlay
      exact le_of_eq ((ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae
        ((ae_uniformSimplex_mem d).mono fun c hc ↦ pow_nonneg (ht01 c hc).1 _))
        (by positivity)).1 hlay).symm
  calc A / (n + d).choose d = A * ((n + d).choose d : ℝ)⁻¹ := div_eq_mul_inv _ _
    _ ≤ A * ∫ c, t c ^ n ∂uniformSimplex d := mul_le_mul_of_nonneg_left hmean hA
    _ = ∫ c, t c ^ n * A ∂uniformSimplex d := by rw [integral_mul_const, mul_comm]
    _ ≤ ∫ c, f c ∂uniformSimplex d := integral_mono_ae (hint.mul_const A) hf
        ((ae_uniformSimplex_mem d).mono fun c hc ↦
          h c hc _ (ht01 c hc) ((hle c hc _).1 le_rfl))

end MathFinLib
