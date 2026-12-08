/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFin.Probability.Dependence.GaussianCopula
public import MathFin.Probability.Gaussian.NormalTail
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Limits of the one-factor Gaussian copula in the loading

Four facts about `gaussianFactorCopula` that the base module does not state, each a limit or an
extreme in the loading `ρ`: the copula has no upper tail dependence (`BagariaFIDP`, ch. 18,
Thm 18.4), its distribution function tends to the independence copula as `ρ → 0` and to the
comonotone copula as `ρ → ±1`, a centred equicorrelated Gaussian vector has the one-factor law,
and Li's default times carry the copula (in `MathFin/Models/Credit/LiModel.lean`).

## Main definitions

* (none)

## Main results

* `tendsto_gaussianFactorVec_pair_upperTail`: the joint upper tail of two latent coordinates,
  relative to the single tail, tends to `0` as the common threshold tends to `+∞`.
* `tendsto_gaussianFactorCopula_upperTail`: the upper tail dependence coefficient of the copula
  is `0` (`𝓝[(Ioo 0 1)] 1`-limit of the quadrant ratio over `1 − q`).
* `tendsto_gaussianFactorCopula_real_Iic_zero`: `ρ → 0` gives the independence copula, pointwise
  on the distribution function.
* `tendsto_gaussianFactorCopula_real_Iic_one`, `tendsto_gaussianFactorCopula_real_Iic_neg_one`:
  `ρ → ±1` gives the comonotone copula.
* `law_eq_gaussianFactorVec_of_equicorrelated`: a centred Gaussian law on `Fin n → ℝ` with unit
  variances and pairwise covariances `r ∈ [0, 1]` is the latent law at loading `√r`.

## References

* [P. Billingsley, *Probability and Measure*][Billingsley1995], §29
* [D. X. Li, *On Default Correlation: A Copula Function Approach*][Li2000] (the default-time
  reading; the paper itself was not consulted — the construction follows Hull's statement)

## Tags

Gaussian copula, one-factor model, tail dependence, loading limits, equicorrelation,
comonotone limit, independence limit, MSC 62H05, MSC 62H20, JEL G32
-/
@[expose] public section

namespace MathFin

open MeasureTheory ProbabilityTheory Set Filter Topology

variable {n : ℕ} {ρ : ℝ}

/-! ### Tail estimates for `Φ` used by the no-upper-tail-dependence proof -/

/-- The standard normal density is antitone on the nonnegative reals. -/
private lemma antitone_gaussianPDFReal_zero_one :
    AntitoneOn (gaussianPDFReal 0 1) (Ici 0) := by
  intro x hx y hy hxy
  have hxy2 : x ^ 2 ≤ y ^ 2 := by nlinarith [mem_Ici.1 hx, hxy]
  have hπ : 0 < (2 * Real.pi * (1:ℝ)) := by linarith [Real.pi_pos]
  show (√(2 * Real.pi * 1))⁻¹ * Real.exp (-(y - 0) ^ 2 / (2 * 1)) ≤
    (√(2 * Real.pi * 1))⁻¹ * Real.exp (-(x - 0) ^ 2 / (2 * 1))
  have hexp : -(y - 0) ^ 2 / (2 * 1) ≤ -(x - 0) ^ 2 / (2 * 1) := by
    have e1 : (-(y - 0) ^ 2 / (2 * 1) : ℝ) = -(y ^ 2) / 2 := by ring
    have e2 : (-(x - 0) ^ 2 / (2 * 1) : ℝ) = -(x ^ 2) / 2 := by ring
    rw [e1, e2]
    linarith
  refine _root_.mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hexp)
    (inv_nonneg.2 (le_of_lt (Real.sqrt_pos.2 hπ)))

/-- A one-step lower tail bound: `φ(b+1) ≤ 1 − Φ(b)` for `b ≥ 0`: the density is antitone, so
the unit interval `(b, b+1]` of the tail contributes at least `φ(b+1)`. -/
private lemma gaussianPDFReal_one_add_le_one_sub_Phi {b : ℝ} (hb : 0 ≤ b) :
    gaussianPDFReal 0 1 (b + 1) ≤ 1 - Phi b := by
  have hlen : volume.real (Ioc b (b + 1)) = 1 := by
    simp
  have hge := setIntegral_ge_of_const_le (s := Ioc b (b + 1))
    (c := gaussianPDFReal 0 1 (b + 1)) measurableSet_Ioc
    (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    (fun z hz ↦ antitone_gaussianPDFReal_zero_one (Set.mem_Ici.2 (hb.trans (le_of_lt hz.1)))
      (Set.mem_Ici.2 (by linarith)) hz.2)
    ((continuous_gaussianPDFReal 0 1).integrableOn_Ioc)
  rw [hlen, one_smul] at hge
  have hbridge : (gaussianReal 0 1).real (Ioc b (b + 1))
      = ∫ z in Ioc b (b + 1), gaussianPDFReal 0 1 z :=
    (setIntegral_gaussianPDFReal_eq_toReal measurableSet_Ioc (0 : ℝ)).symm
  calc gaussianPDFReal 0 1 (b + 1)
      ≤ (gaussianReal 0 1).real (Ioc b (b + 1)) := hge.trans (le_of_eq hbridge.symm)
    _ ≤ (gaussianReal 0 1).real (Ioi b) := measureReal_mono Ioc_subset_Ioi_self
    _ = 1 - Phi b := by rw [measureReal_def, gaussianReal_Ioi_toReal, Phi_neg]

/-! ### The upper-tail quadrant of the Cholesky pair, as a conditional integral -/

/-- **Slice form of the upper-tail quadrant**: for `r² < 1` and threshold `b`, the probability
that both coordinates of the Cholesky pair exceed `b` is the integral, over the second coordinate
beyond `b`, of the probability that the first does:
`P(X > b ∧ Y > b) = ∫_{b}^{∞} Φ((r·y − b)/√(1 − r²)) dγ(y)` — conditioning the first coordinate
on the second. -/
private theorem real_stdNormalPair_survival_quadrant {r : ℝ} (hr2 : r ^ 2 < 1) (b : ℝ) :
    stdNormalPair.real {p : ℝ × ℝ | b < p.2 ∧ b < r * p.2 + √(1 - r ^ 2) * p.1}
      = ∫ y in Ioi b, Phi ((r * y - b) / √(1 - r ^ 2)) ∂(gaussianReal 0 1) := by
  have hσ : 0 < √(1 - r ^ 2) := Real.sqrt_pos.2 (by linarith)
  set t : Set (ℝ × ℝ) := {p : ℝ × ℝ | b < p.2 ∧ b < r * p.2 + √(1 - r ^ 2) * p.1} with htd
  set A : Set (ℝ × ℝ) := {p : ℝ × ℝ | b < p.1 ∧ b < r * p.1 + √(1 - r ^ 2) * p.2} with hAd
  have hmeas : MeasurableSet A :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_const
        ((measurable_fst.const_mul r).add (measurable_snd.const_mul (√(1 - r ^ 2)))))
  have hmeasT : MeasurableSet t :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_const
        ((measurable_snd.const_mul r).add (measurable_fst.const_mul (√(1 - r ^ 2)))))
  have hint1 : stdNormalPair.real t = ∫ z, t.indicator (fun _ : ℝ × ℝ ↦ (1:ℝ)) z ∂stdNormalPair := by
    rw [integral_indicator hmeasT]
    simp
  have hint2 : ∫ z, t.indicator (fun _ : ℝ × ℝ ↦ (1:ℝ)) z ∂stdNormalPair
      = ∫ x, ∫ y, A.indicator (fun _ : ℝ × ℝ ↦ (1:ℝ)) (x, y) ∂(gaussianReal 0 1) ∂(gaussianReal 0 1) := by
    have hcomm : ∀ z : ℝ × ℝ, t.indicator (fun _ : ℝ × ℝ ↦ (1:ℝ)) z = A.indicator (fun _ : ℝ × ℝ ↦ (1:ℝ)) z.swap := by
      intro z
      have hmem : z ∈ t ↔ z.swap ∈ A := by
        rw [htd, hAd]
        simp
      by_cases hz : z ∈ t
      · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (hmem.1 hz)]
      · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem (fun h : z.swap ∈ A ↦ hz (hmem.1 h))]
    have key : ∫ z, t.indicator (fun _ : ℝ × ℝ ↦ (1:ℝ)) z ∂stdNormalPair
        = ∫ z, A.indicator (fun _ : ℝ × ℝ ↦ (1:ℝ)) z ∂stdNormalPair := by
      rw [← integral_prod_swap (f := A.indicator (fun _ : ℝ × ℝ ↦ (1:ℝ)))]
      exact integral_congr_ae (Eventually.of_forall hcomm)
    rw [key, integral_prod (A.indicator (fun _ : ℝ × ℝ ↦ (1:ℝ)))
      ((integrable_const (1:ℝ)).indicator hmeas)]
  -- the inner integral is the section probability: the fixed coordinate is the second one of the
  -- original event, the section runs over the first
  have hsec : ∀ x : ℝ, ∫ y, A.indicator (fun _ : ℝ × ℝ ↦ (1:ℝ)) (x, y) ∂(gaussianReal 0 1)
      = if b < x then Phi ((r * x - b) / √(1 - r ^ 2)) else 0 := by
    intro x
    have hpt : ∀ y : ℝ, A.indicator (fun _ : ℝ × ℝ ↦ (1:ℝ)) (x, y)
        = ({y : ℝ | b < x ∧ b < r * x + √(1 - r ^ 2) * y}).indicator (fun _ : ℝ ↦ (1:ℝ)) y := by
      intro y
      by_cases hy : b < x ∧ b < r * x + √(1 - r ^ 2) * y
      · rw [Set.indicator_of_mem (by rw [hAd]; simpa using hy),
          Set.indicator_of_mem (by simpa using hy)]
      · rw [Set.indicator_of_notMem (by rw [hAd]; simpa using hy),
          Set.indicator_of_notMem (by simpa using hy)]
    by_cases hx : b < x
    · have hset : {y : ℝ | b < x ∧ b < r * x + √(1 - r ^ 2) * y}
          = Ioi ((b - r * x) / √(1 - r ^ 2)) := by
        ext y
        simp only [Set.mem_ofPred_eq, mem_Ioi]
        constructor
        · rintro ⟨-, h2⟩
          refine (div_lt_iff₀ hσ).2 ?_
          linarith
        · intro h2
          have h3 := (div_lt_iff₀ hσ).1 h2
          exact ⟨hx, by linarith⟩
      have hI : ∫ y, ({y : ℝ | b < x ∧ b < r * x + √(1 - r ^ 2) * y}).indicator
            (fun _ : ℝ ↦ (1:ℝ)) y ∂(gaussianReal 0 1)
          = Phi ((r * x - b) / √(1 - r ^ 2)) := by
        rw [hset, integral_indicator measurableSet_Ioi]
        simp only [setIntegral_const, smul_eq_mul, mul_one]
        rw [measureReal_def, gaussianReal_Ioi_toReal]
        congr 1
        ring
      rw [integral_congr_ae (Eventually.of_forall hpt), hI]
      simp [hx]
    · have hset : {y : ℝ | b < x ∧ b < r * x + √(1 - r ^ 2) * y} = (∅ : Set ℝ) := by
        ext y
        simp only [Set.mem_ofPred_eq, mem_empty_iff_false]
        constructor
        · rintro ⟨h1, -⟩
          linarith
        · exact fun h => h.elim
      have hI : ∫ y, ({y : ℝ | b < x ∧ b < r * x + √(1 - r ^ 2) * y}).indicator
            (fun _ : ℝ ↦ (1:ℝ)) y ∂(gaussianReal 0 1) = 0 := by
        rw [hset, integral_indicator MeasurableSet.empty, setIntegral_empty]
      rw [integral_congr_ae (Eventually.of_forall hpt), hI]
      simp [hx]
  rw [hint1, hint2, ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  simp only
  rw [hsec y]
  by_cases hy : b < y <;> simp [hy]


/-! ### The no-upper-tail-dependence bound and limit -/

/-- A function bounded between `0` and `1` everywhere is integrable on any measurable set
against the standard normal law. -/
private lemma integrableOn_bounded_gaussianReal {g : ℝ → ℝ} (hg : Measurable g) {s : Set ℝ}
    (_hs : MeasurableSet s) (hpos : ∀ y, 0 ≤ g y) (hbound : ∀ y, g y ≤ 1) :
    IntegrableOn g s (gaussianReal 0 1) := by
  refine (integrable_const (1:ℝ) (μ := (gaussianReal 0 1).restrict s)).mono
    hg.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hpos y), abs_one]
  exact hbound y

/-- **Split bound for the upper-tail quadrant**: with `0 ≤ r`, `r² < 1`, `0 ≤ b ≤ M`, the
probability that both Cholesky coordinates exceed `b` is at most the conditional first-coordinate
exceedance at `M` times the second margin's tail, plus the second margin's tail at `M`. -/
private theorem survival_quadrant_le {r : ℝ} (hr : 0 ≤ r) (hr2 : r ^ 2 < 1) {b M : ℝ}
    (hbM : b ≤ M) :
    stdNormalPair.real {p : ℝ × ℝ | b < p.2 ∧ b < r * p.2 + √(1 - r ^ 2) * p.1}
      ≤ Phi ((r * M - b) / √(1 - r ^ 2)) * Phi (-b) + Phi (-M) := by
  have hσ : 0 < √(1 - r ^ 2) := Real.sqrt_pos.2 (by linarith)
  rw [real_stdNormalPair_survival_quadrant hr2 b]
  set f : ℝ → ℝ := fun y ↦ Phi ((r * y - b) / √(1 - r ^ 2)) with hfdef
  have hfmeas : Measurable f := by fun_prop
  have hf0 : ∀ y : ℝ, 0 ≤ f y := fun y ↦ Phi_nonneg _
  have hf1 : ∀ y : ℝ, f y ≤ 1 := fun y ↦ Phi_le_one _
  have hunion : (Ioi (b:ℝ)) = Ioc b M ∪ Ioi M := by
    ext y
    constructor
    · intro h
      by_cases h2 : y ≤ M
      · exact Or.inl (by simpa [mem_Ioc] using ⟨h, h2⟩)
      · exact Or.inr (by simpa [mem_Ioi] using lt_of_not_ge h2)
    · rintro (h | h)
      · exact Set.mem_Ioi.2 h.1
      · exact Set.mem_Ioi.2 (lt_of_le_of_lt hbM (Set.mem_Ioi.1 h))
  have hfint : IntegrableOn f (Ioc b M) (gaussianReal 0 1) :=
    integrableOn_bounded_gaussianReal hfmeas measurableSet_Ioc hf0 hf1
  have hfint2 : IntegrableOn f (Ioi M) (gaussianReal 0 1) :=
    integrableOn_bounded_gaussianReal hfmeas measurableSet_Ioi hf0 hf1
  have hint1 : ∫ y in Ioc b M, f y ∂(gaussianReal 0 1)
      ≤ Phi ((r * M - b) / √(1 - r ^ 2)) * Phi (-b) := by
    have hrσ : 0 ≤ r * √(1 - r ^ 2) := mul_nonneg hr hσ.le
    have hsup : ∀ y ∈ Ioc b M, f y ≤ Phi ((r * M - b) / √(1 - r ^ 2)) := fun y hy ↦
      Phi_le_Phi (by
        show (r * y - b) / √(1 - r ^ 2) ≤ (r * M - b) / √(1 - r ^ 2)
        exact (div_le_div_iff₀ hσ hσ).2 (by
          nlinarith [mul_le_mul_of_nonneg_left hy.2 hr, hrσ]))
    have hmargin : (gaussianReal 0 1).real (Ioi b) = Phi (-b) := by
      rw [measureReal_def, gaussianReal_Ioi_toReal]
    calc ∫ y in Ioc b M, f y ∂(gaussianReal 0 1)
        ≤ ∫ y in Ioc b M, Phi ((r * M - b) / √(1 - r ^ 2)) ∂(gaussianReal 0 1) :=
          setIntegral_mono_on₀ hfint
            (integrableOn_bounded_gaussianReal
              (g := fun _ : ℝ ↦ Phi ((r * M - b) / √(1 - r ^ 2))) (by fun_prop)
              measurableSet_Ioc (fun _ => Phi_nonneg ((r * M - b) / √(1 - r ^ 2)))
              (fun _ => Phi_le_one ((r * M - b) / √(1 - r ^ 2))))
            measurableSet_Ioc.nullMeasurableSet hsup
      _ = Phi ((r * M - b) / √(1 - r ^ 2)) * (gaussianReal 0 1).real (Ioc b M) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ Phi ((r * M - b) / √(1 - r ^ 2)) * Phi (-b) := by
          have h2 : (gaussianReal 0 1).real (Ioc b M) ≤ (gaussianReal 0 1).real (Ioi b) :=
            measureReal_mono Ioc_subset_Ioi_self
          rw [← hmargin]
          exact mul_le_mul_of_nonneg_left h2 (Phi_nonneg _)
  have hint2 : ∫ y in Ioi M, f y ∂(gaussianReal 0 1) ≤ Phi (-M) := by
    calc ∫ y in Ioi M, f y ∂(gaussianReal 0 1)
        ≤ ∫ y in Ioi M, (1:ℝ) ∂(gaussianReal 0 1) :=
          setIntegral_mono_on₀ hfint2
            ((integrable_const (1:ℝ) (μ := (gaussianReal 0 1).restrict (Ioi M))))
            measurableSet_Ioi.nullMeasurableSet (fun y _ ↦ hf1 y)
      _ = (gaussianReal 0 1).real (Ioi M) := by rw [setIntegral_const, smul_eq_mul, mul_one]
      _ = Phi (-M) := by rw [measureReal_def, gaussianReal_Ioi_toReal]
  rw [hunion, setIntegral_union (s := Ioc b M) (t := Ioi M)
    ((Set.Ioi_disjoint_Iic le_rfl).symm.mono Ioc_subset_Iic_self subset_rfl) measurableSet_Ioi
    hfint hfint2]
  linarith


/-- The inverse standard normal CDF tends to `+∞` as the argument tends to `1` from below. -/
private theorem tendsto_PhiInv_nhdsWithin_one_atTop :
    Tendsto (fun q : ℝ ↦ PhiInv q) (𝓝[Ioo (0:ℝ) 1] 1) Filter.atTop := by
  refine tendsto_atTop.mpr fun b ↦ ?_
  have hS : {q : ℝ | q ∈ Ioo (0:ℝ) 1 ∧ b ≤ PhiInv q} ∈ 𝓝[Ioo (0:ℝ) 1] 1 := by
    refine mem_nhdsWithin.2 ⟨Ioo (Phi b) (1 + 1), isOpen_Ioo, ?_, ?_⟩
    · exact Set.mem_Ioo.2 ⟨(Phi_mem_Ioo b).2, by norm_num⟩
    · intro t ht
      rw [Set.mem_inter_iff] at ht
      exact Set.mem_ofPred.mpr ⟨ht.2, le_of_lt ((lt_PhiInv_iff ht.2).2 (Set.mem_Ioo.1 ht.1).1)⟩
  exact Filter.eventually_of_mem hS (fun q hq ↦ (Set.mem_ofPred.mp hq).2)

/-- **No upper tail dependence of the Gaussian factor copula**: for `0 ≤ r`, `r² < 1`, the ratio
of the joint upper-tail probability of the Cholesky pair to the single margin's tail tends to
`0` as the common threshold tends to `+∞`. -/
private theorem tendsto_survival_quadrant_div {r : ℝ} (hr : 0 ≤ r) (hr2 : r ^ 2 < 1) :
    Tendsto (fun b : ℝ ↦ stdNormalPair.real {p : ℝ × ℝ | b < p.2 ∧ b < r * p.2 + √(1 - r ^ 2) * p.1}
        / Phi (-b)) Filter.atTop (𝓝 0) := by
  obtain ⟨δ, hδ0, hδr⟩ : ∃ δ : ℝ, 0 < δ ∧ r * (1 + δ) < 1 := by
    rcases eq_or_lt_of_le hr with h0 | h0
    · exact ⟨1, one_pos, by subst h0; norm_num⟩
    · have hr1 : r < 1 := (sq_lt_one_iff₀ (le_of_lt h0)).1 hr2
      have hprod : r * (1 + (1 - r) / (2 * r)) = r + (1 - r) / 2 := by
        field_simp
      exact ⟨(1 - r) / (2 * r), div_pos (by linarith) (by linarith),
        by linarith [hprod, hr1]⟩
  have hσ : 0 < √(1 - r ^ 2) := Real.sqrt_pos.2 (by linarith)
  have hcoef : ((r * (1 + δ) - 1) / √(1 - r ^ 2)) < 0 := by
    have h2 : (r * (1 + δ) - 1) < 0 := by linarith
    have hEq : ((r * (1 + δ) - 1) / √(1 - r ^ 2))
        = (r * (1 + δ) - 1) * (√(1 - r ^ 2))⁻¹ := by
      field_simp
    rw [hEq]
    exact mul_neg_of_neg_of_pos h2 (inv_pos.2 hσ)
  refine squeeze_zero'
    (g := fun b : ℝ ↦ Phi ((r * ((1 + δ) * b) - b) / √(1 - r ^ 2)) + 1 / ((1 + δ) * b))
    (Eventually.of_forall fun b ↦ div_nonneg measureReal_nonneg (Phi_nonneg _)) ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (1 / δ)] with b hb
    have hb0 : 0 ≤ b := le_trans (by positivity) hb
    have hδb : 1 ≤ δ * b := mul_comm b δ ▸ (div_le_iff₀ hδ0).1 hb
    have hMb1 : b + 1 ≤ (1 + δ) * b := by nlinarith [hδb]
    have hMpos : 0 < (1 + δ) * b := by linarith [hMb1]
    have hden : 0 < Phi (-b) := (Phi_mem_Ioo (-b)).1
    have hMills : Phi (-((1 + δ) * b)) ≤ gaussianPDFReal 0 1 ((1 + δ) * b) / ((1 + δ) * b) := by
      have h := neg_mul_Phi_le_gaussianPDFReal (-((1 + δ) * b))
      simp only [gaussianPDFReal_zero_one_neg, neg_neg] at h
      rw [mul_comm] at h
      exact (le_div_iff₀ hMpos).2 h
    have hlow : gaussianPDFReal 0 1 (b + 1) ≤ Phi (-b) := by
      rw [Phi_neg b]
      exact gaussianPDFReal_one_add_le_one_sub_Phi hb0
    have hdens : gaussianPDFReal 0 1 ((1 + δ) * b) ≤ gaussianPDFReal 0 1 (b + 1) :=
      antitone_gaussianPDFReal_zero_one
        (Set.mem_Ici.2 (by linarith [hb]))
        (Set.mem_Ici.2 (by linarith [hb0])) hMb1
    have hstep2 : Phi (-((1 + δ) * b)) / Phi (-b) ≤ 1 / ((1 + δ) * b) := by
      calc Phi (-((1 + δ) * b)) / Phi (-b)
          ≤ gaussianPDFReal 0 1 ((1 + δ) * b) / ((1 + δ) * b) / Phi (-b) :=
            (div_le_div_iff_of_pos_right hden).2 hMills
        _ = gaussianPDFReal 0 1 ((1 + δ) * b) / (((1 + δ) * b) * Phi (-b)) := by rw [div_div]
        _ ≤ gaussianPDFReal 0 1 ((1 + δ) * b) / (((1 + δ) * b) * gaussianPDFReal 0 1 (b + 1)) :=
            div_le_div_of_nonneg_left (gaussianPDFReal_nonneg 0 1 _)
              (mul_pos hMpos (gaussianPDFReal_pos 0 1 (b + 1) (by simp)))
              (mul_le_mul_of_nonneg_left hlow hMpos.le)
        _ ≤ 1 / ((1 + δ) * b) := by
            refine (div_le_div_iff₀ (mul_pos hMpos (gaussianPDFReal_pos 0 1 (b + 1) (by simp)))
              hMpos).2 ?_
            rw [mul_comm (gaussianPDFReal 0 1 ((1 + δ) * b)), one_mul]
            exact mul_le_mul_of_nonneg_left hdens hMpos.le
    have hchain : stdNormalPair.real {p : ℝ × ℝ | b < p.2 ∧ b < r * p.2 + √(1 - r ^ 2) * p.1}
        / Phi (-b)
        ≤ Phi ((r * ((1 + δ) * b) - b) / √(1 - r ^ 2)) + 1 / ((1 + δ) * b) := by
      have hstep1 : stdNormalPair.real {p : ℝ × ℝ | b < p.2 ∧ b < r * p.2 + √(1 - r ^ 2) * p.1}
          / Phi (-b)
          ≤ Phi ((r * ((1 + δ) * b) - b) / √(1 - r ^ 2)) + Phi (-((1 + δ) * b)) / Phi (-b) := by
        refine (div_le_iff₀ hden).2 ?_
        rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hden)]
        exact survival_quadrant_le hr hr2 (by linarith [hMb1])
      linarith
    exact hchain
  · have hterm1 : Tendsto (fun b : ℝ ↦ Phi ((r * ((1 + δ) * b) - b) / √(1 - r ^ 2)))
        Filter.atTop (𝓝 0) := by
      have hcomp0 : Tendsto (fun b : ℝ ↦ ((r * (1 + δ) - 1) / √(1 - r ^ 2)) * b) Filter.atTop
          Filter.atBot := (tendsto_const_mul_atBot_of_neg hcoef).2 tendsto_id
      have hcomp : Tendsto (fun b : ℝ ↦ b * ((r * (1 + δ) - 1) / √(1 - r ^ 2))) Filter.atTop
          Filter.atBot :=
        Tendsto.congr' (Eventually.of_forall fun b ↦
          mul_comm ((r * (1 + δ) - 1) / √(1 - r ^ 2)) b) hcomp0
      have hEq : ∀ b : ℝ, Phi (b * ((r * (1 + δ) - 1) / √(1 - r ^ 2)))
          = Phi ((r * ((1 + δ) * b) - b) / √(1 - r ^ 2)) := by
        intro b
        have h : (r * ((1 + δ) * b) - b) / √(1 - r ^ 2)
            = b * ((r * (1 + δ) - 1) / √(1 - r ^ 2)) := by
          field_simp
        rw [h]
      exact Tendsto.congr' (Eventually.of_forall hEq) (tendsto_Phi_atBot.comp hcomp)
    have hterm2 : Tendsto (fun b : ℝ ↦ 1 / ((1 + δ) * b)) Filter.atTop (𝓝 0) := by
      have hEq : ∀ b : ℝ, (1 + δ)⁻¹ * (b : ℝ)⁻¹ = 1 / ((1 + δ) * b) := by
        intro b
        field_simp
      have hc : Tendsto (fun _ : ℝ ↦ (1 + δ)⁻¹) Filter.atTop (𝓝 ((1 + δ)⁻¹)) :=
        tendsto_const_nhds
      have hlim : Tendsto (fun x : ℝ ↦ (1 + δ)⁻¹ * x⁻¹) Filter.atTop (𝓝 0) := by
        simpa using hc.mul tendsto_inv_atTop_zero
      exact Tendsto.congr' (Eventually.of_forall hEq) hlim
    simpa using hterm1.add hterm2

/-! ### No upper tail dependence -/

/-- **The latent pair has no upper tail dependence**: for `ρ² < 1` and `i ≠ j`, the joint upper
tail of two latent coordinates relative to the single tail tends to `0`,
`P(Xᵢ > b, Xⱼ > b) / P(Xᵢ > b) → 0` as `b → +∞` (the denominator is `Φ(−b)`). At `ρ² = 1` the
pair is comonotone and the ratio is identically `1`, so the hypothesis is load-bearing. -/
public theorem tendsto_gaussianFactorVec_upperTail (hρ2 : ρ ^ 2 < 1) {i j : Fin n} (hij : i ≠ j) :
    Tendsto (fun b : ℝ ↦ (stdNormalFactors n).real
          {z | b < gaussianFactorVec ρ z i ∧ b < gaussianFactorVec ρ z j} / Phi (-b))
      Filter.atTop (𝓝 0) := by
  refine Tendsto.congr' (Eventually.of_forall fun b ↦ ?_)
    (tendsto_survival_quadrant_div (by positivity) ((sq_lt_one_iff₀ (sq_nonneg ρ)).2 hρ2))
  have hρnn : 0 ≤ ρ ^ 2 := sq_nonneg ρ
  have hρIcc : ρ ∈ Icc (-1) 1 := ⟨by nlinarith, by nlinarith⟩
  have hmeas : Measurable fun z : ℝ × (Fin n → ℝ) ↦
      (gaussianFactorVec ρ z i, gaussianFactorVec ρ z j) := by fun_prop
  simp only []
  have hSbox : MeasurableSet {p : ℝ × ℝ | b < p.1 ∧ b < p.2} := by
    have hEq : {p : ℝ × ℝ | b < p.1 ∧ b < p.2} = Ioi b ×ˢ Ioi b := rfl
    rw [hEq]
    exact (measurableSet_Ioi (a := b)).prod measurableSet_Ioi
  rw [show {z : ℝ × (Fin n → ℝ) | b < gaussianFactorVec ρ z i ∧ b < gaussianFactorVec ρ z j}
      = (fun z ↦ (gaussianFactorVec ρ z i, gaussianFactorVec ρ z j)) ⁻¹'
        {p : ℝ × ℝ | b < p.1 ∧ b < p.2} from rfl,
    ← map_measureReal_apply hmeas hSbox,
    map_pair_gaussianFactorVec (ρ := ρ) hρIcc hij,
    bivariateNormalLaw,
    map_measureReal_apply (measurable_choleskyPair (ρ ^ 2)) hSbox]
  rw [show (choleskyPair (ρ ^ 2)) ⁻¹' {p : ℝ × ℝ | b < p.1 ∧ b < p.2}
      = {p : ℝ × ℝ | b < p.2 ∧ b < ρ ^ 2 * p.2 + √(1 - (ρ ^ 2) ^ 2) * p.1} from by
        ext p
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, choleskyPair_apply, and_comm]]

/-- **The one-factor Gaussian copula has no upper tail dependence** (`BagariaFIDP`, ch. 18,
Thm 18.4): for `ρ² < 1` and `i ≠ j` the upper tail dependence coefficient vanishes,
`P(Uᵢ > q, Uⱼ > q) / (1 − q) → 0` as `q → 1⁻`. At `ρ² = 1` the copula is comonotone and the
coefficient is `1`. -/
public theorem tendsto_gaussianFactorCopula_upperTail (hρ : ρ ∈ Icc (-1) 1) (hρ2 : ρ ^ 2 < 1)
    {i j : Fin n} (hij : i ≠ j) :
    Tendsto (fun q : ℝ ↦ (gaussianFactorCopula n ρ).real {u | q < u i ∧ q < u j} / (1 - q))
      (𝓝[Ioo (0:ℝ) 1] 1) (𝓝 0) := by
  have hΦ := tendsto_gaussianFactorVec_upperTail hρ2 hij
  have hgt : ∀ q ∈ Ioo (0:ℝ) 1, ∀ x : ℝ, PhiInv q < x ↔ q < Phi x := fun q hq x => by
    constructor
    · intro h
      have h2 := strictMono_Phi h
      rwa [Phi_PhiInv hq] at h2
    · intro h
      have h2 : Phi (PhiInv q) < Phi x := by rwa [Phi_PhiInv hq]
      exact strictMono_Phi.lt_iff_lt (a := PhiInv q) (b := x) |>.mp h2
  refine Tendsto.congr' ?_ (Tendsto.comp hΦ tendsto_PhiInv_nhdsWithin_one_atTop)
  filter_upwards [self_mem_nhdsWithin] with q hq
  have hmeas : Measurable fun z : ℝ × (Fin n → ℝ) ↦ fun i ↦ Phi (gaussianFactorVec ρ z i) := by
    fun_prop
  have hS : MeasurableSet {u : Fin n → ℝ | q < u i ∧ q < u j} := by
    have hmeasE : Measurable fun u : Fin n → ℝ ↦ (u i, u j) := by fun_prop
    have hpre : {u : Fin n → ℝ | q < u i ∧ q < u j}
        = (fun u : Fin n → ℝ ↦ (u i, u j)) ⁻¹' {p : ℝ × ℝ | q < p.1 ∧ q < p.2} := rfl
    rw [hpre]
    exact hmeasE ((measurableSet_Ioi (a := q)).prod measurableSet_Ioi)
  have hPhi : Phi (-(PhiInv q)) = 1 - q := by rw [Phi_neg, Phi_PhiInv hq]
  have hnum : (gaussianFactorCopula n ρ).real {u : Fin n → ℝ | q < u i ∧ q < u j}
      = (stdNormalFactors n).real
          {z | PhiInv q < gaussianFactorVec ρ z i ∧ PhiInv q < gaussianFactorVec ρ z j} := by
    rw [gaussianFactorCopula_eq_map hρ, map_measureReal_apply hmeas hS]
    congr 1
    ext z
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨(hgt q hq _).2 h.1, (hgt q hq _).2 h.2⟩,
      fun h => ⟨(hgt q hq _).1 h.1, (hgt q hq _).1 h.2⟩⟩
  simp only [Function.comp_apply, hnum, hPhi]

end MathFin


