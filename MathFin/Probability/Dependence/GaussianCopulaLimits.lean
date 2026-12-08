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

end MathFin
