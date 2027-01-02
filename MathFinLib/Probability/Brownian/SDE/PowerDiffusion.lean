/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla, Yang Ye
-/
module

public import MathFinLib.Probability.Brownian.SDE.AbsorbedPath
public import MathFinLib.Probability.Brownian.SDE.LinearEquation
public import MathFinLib.Probability.Brownian.ExitTime
public import MathFinLib.Probability.Brownian.Ito.Filtered.StoppedIntegral
public import MathFinLib.Probability.Brownian.Ito.Filtered.PredictableItoFormula
public import MathFinLib.Probability.Brownian.Ito.Filtered.ItoUntilExit
public import MathFinLib.Probability.Brownian.Ito.Filtered.LocalItoGradient
public import MathFinLib.Probability.Brownian.Ito.Filtered.LocalItoLinear
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Power diffusions absorbed at zero

The equation `dF = v F ^ β dW` with `0 ≤ β ≤ 1` and a continuous adapted volatility `v`, stopped
when `F` first hits zero. For `β < 1` the transform `X = F ^ (1 - β) / (1 - β)` turns it into

`dX = v dW - b v² / X dt`, `b = β / (2 (1 - β))`,

whose noise `M = ∫ v dW` does not depend on `X`. Path by path this is an ordinary equation, solved
by `absorbedPath`; Itô's formula on each interval where `X` is above a level gives back the equation
of `F = ((1 - β) X) ^ (1 / (1 - β))`.

For `β = 1` the equation is linear, and its solution from `f₀` is
`f₀ exp(∫₀ᵗ v dW - ½ ∫₀ᵗ v² ds)`, which never reaches zero for `f₀ > 0`. For uniqueness the process
is stopped at its exit from `(0, ∞)`, the linear equation is solved for the stopped process, and the
exit time is then the whole horizon. The SABR and CEV models are of this form.

## Main definitions

* `stateOfFwd`, `fwdOfState`: the Lamperti coordinate `X = F ^ (1 - β) / (1 - β)` and its inverse.
* `singularDrift`: the constant `b = β / (2 (1 - β))` in the drift `-b v² / X` of the coordinate.

## Main results

* `exists_absorbed_of_version`: existence for `dF = v F ^ β dW` with `0 ≤ β ≤ 1` and any continuous
  adapted `v`, from a version of `∫ v dW`.
* `exp_solves_linear_of_version`: at `β = 1` the exponential solves the equation.
* `ae_eq_exp_of_solves_linear`: at `β = 1` every nonnegative solution up to the first zero is the
  exponential.
* `stateOfFwd_drift`: the drift of the coordinate.
* `fwdOfState_stateOfFwd`: the two coordinates are inverse to each other.

## References

* [Z. Cao and S. Huang, *The Right Wing of the SABR Smile with an Absorbing
  Boundary*][CaoHuang2026], Section 2 and Appendix A

## Tags

absorption, strong solution, Lamperti transform, singular drift, linear stochastic differential
equation, MSC 60H10
-/

@[expose] public section

noncomputable section
namespace MathFinLib.PowerDiffusion

open MeasureTheory ProbabilityTheory Filter Topology
open MathFinLib.AbsorbedPath MathFinLib.Volterra
open MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto
open MathFinLib.AdaptedDrift (driftPath driftPath_zero stronglyAdapted_driftPath_of_continuous
  continuous_driftPath_of_integrableOn)
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.ItoLocalMartingale (nullsAlg nullAugmentation)
open scoped NNReal ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {β f₀ : ℝ}

/-! ### The Lamperti coordinate -/

/-- The constant `b = β / (2 (1 - β))` of the singular drift of the Lamperti coordinate. -/
def singularDrift (β : ℝ) : ℝ := β / (2 * (1 - β))

theorem singularDrift_nonneg (hβ : 0 ≤ β) (hβ1 : β < 1) : 0 ≤ singularDrift β :=
  div_nonneg hβ (by linarith)

theorem singularDrift_pos (hβ : 0 < β) (hβ1 : β < 1) : 0 < singularDrift β :=
  div_pos hβ (by linarith)

/-- The state `F ^ (1 - β) / (1 - β)` as a function of the forward. -/
def stateOfFwd (β f : ℝ) : ℝ := f ^ (1 - β) / (1 - β)

theorem continuous_stateOfFwd (hβ1 : β < 1) : Continuous (stateOfFwd β) :=
  (Real.continuous_rpow_const (sub_nonneg.2 hβ1.le)).div_const _

theorem stateOfFwd_pos (hβ1 : β < 1) {f : ℝ} (hf : 0 < f) : 0 < stateOfFwd β f :=
  div_pos (Real.rpow_pos_of_pos hf _) (sub_pos.2 hβ1)

theorem stateOfFwd_le (hβ1 : β < 1) {f g : ℝ} (hf : 0 ≤ f) (h : f ≤ g) :
    stateOfFwd β f ≤ stateOfFwd β g :=
  div_le_div_of_nonneg_right (Real.rpow_le_rpow hf h (sub_nonneg.2 hβ1.le)) (sub_nonneg.2 hβ1.le)

theorem stateOfFwd_lt_iff (hβ1 : β < 1) {f g : ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g) :
    stateOfFwd β f < stateOfFwd β g ↔ f < g := by
  rw [stateOfFwd, stateOfFwd, div_lt_div_iff_of_pos_right (sub_pos.2 hβ1),
    Real.rpow_lt_rpow_iff hf hg (sub_pos.2 hβ1)]

/-- Multiplying the forward by `eᵏ` multiplies its coordinate by `e ^ ((1 - β) k)`. -/
theorem stateOfFwd_mul_exp {f : ℝ} (hf : 0 ≤ f) (k : ℝ) :
    stateOfFwd β (f * Real.exp k) = stateOfFwd β f * Real.exp ((1 - β) * k) := by
  rw [stateOfFwd, stateOfFwd, Real.mul_rpow hf (Real.exp_pos k).le, ← Real.exp_mul, mul_comm k]
  ring

theorem hasDerivAt_stateOfFwd (hβ1 : β < 1) {f : ℝ} (hf : 0 < f) :
    HasDerivAt (stateOfFwd β) (f ^ (-β)) f := by
  have h : 1 - β ≠ 0 := (sub_pos.2 hβ1).ne'
  refine ((Real.hasDerivAt_rpow_const (p := 1 - β) (Or.inl hf.ne')).div_const _).congr_deriv ?_
  rw [show 1 - β - 1 = -β by ring]
  field_simp

theorem contDiffAt_stateOfFwd {f : ℝ} (hf : 0 < f) : ContDiffAt ℝ 2 (stateOfFwd β) f :=
  (contDiffAt_id.rpow_const_of_ne hf.ne').div_const _

/-- **The drift of the state** is `-b v² / X` when the forward has no drift and noise `v F ^ β`. -/
theorem stateOfFwd_drift (hβ1 : β < 1) {f : ℝ} (hf : 0 < f) (v : ℝ) :
    f ^ (-β) * 0 + 1 / 2 * (-β * f ^ (-β - 1)) * (v * f ^ β) ^ 2
      = -(singularDrift β * v ^ 2 / stateOfFwd β f) := by
  have h : 1 - β ≠ 0 := (sub_pos.2 hβ1).ne'
  have h1 : f ^ (-β - 1) * (f ^ β * f ^ β) * f ^ (1 - β) = 1 := by
    rw [← Real.rpow_add hf, ← Real.rpow_add hf, ← Real.rpow_add hf]
    ring_nf
    exact Real.rpow_zero f
  have h2 : f ^ (1 - β) ≠ 0 := (Real.rpow_pos_of_pos hf _).ne'
  rw [stateOfFwd, singularDrift]
  field_simp
  linear_combination (-β * v ^ 2) * h1

/-- The forward as a function of `X = F ^ (1 - β) / (1 - β)`. -/
def fwdOfState (β x : ℝ) : ℝ := ((1 - β) * x) ^ (1 / (1 - β))

/-- The two coordinates are inverse to each other on the nonnegative forwards. -/
theorem fwdOfState_stateOfFwd (hβ1 : β < 1) {f : ℝ} (hf : 0 ≤ f) :
    fwdOfState β (stateOfFwd β f) = f := by
  have h : 1 - β ≠ 0 := (sub_pos.2 hβ1).ne'
  rw [fwdOfState, stateOfFwd, mul_div_cancel₀ _ h, ← Real.rpow_mul hf, mul_one_div_cancel h,
    Real.rpow_one]

/-! ### The forward as a function of the coordinate -/

private lemma continuous_fwdOfState (hβ1 : β < 1) : Continuous (fwdOfState β) :=
  (Real.continuous_rpow_const (one_div_nonneg.2 (sub_nonneg.2 hβ1.le))).comp
    (continuous_const.mul continuous_id)

private lemma fwdOfState_nonneg (hβ1 : β < 1) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ fwdOfState β x :=
  Real.rpow_nonneg (mul_nonneg (sub_nonneg.2 hβ1.le) hx) _

private lemma fwdOfState_pos (hβ1 : β < 1) {x : ℝ} (hx : 0 < x) : 0 < fwdOfState β x :=
  Real.rpow_pos_of_pos (mul_pos (sub_pos.2 hβ1) hx) _

private lemma fwdOfState_zero (hβ1 : β < 1) : fwdOfState β 0 = 0 := by
  rw [fwdOfState, mul_zero, Real.zero_rpow (one_div_pos.2 (sub_pos.2 hβ1)).ne']

/-- `F ^ β` as a function of the state. -/
private lemma fwdOfState_rpow (hβ1 : β < 1) {x : ℝ} (hx : 0 < x) :
    fwdOfState β x ^ β = ((1 - β) * x) ^ (1 / (1 - β) - 1) := by
  have h : 1 - β ≠ 0 := (sub_pos.2 hβ1).ne'
  rw [fwdOfState, ← Real.rpow_mul (mul_pos (sub_pos.2 hβ1) hx).le]
  congr 1
  field_simp
  ring

private lemma hasDerivAt_fwdOfState (hβ1 : β < 1) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fwdOfState β) (((1 - β) * x) ^ (1 / (1 - β) - 1)) x := by
  have h : 1 - β ≠ 0 := (sub_pos.2 hβ1).ne'
  have hy : (1 - β) * x ≠ 0 := (mul_pos (sub_pos.2 hβ1) hx).ne'
  have h1 := ((hasDerivAt_id x).const_mul (1 - β)).rpow_const (p := 1 / (1 - β)) (Or.inl hy)
  refine h1.congr_deriv ?_
  simp only [id]
  field_simp

private lemma contDiffAt_fwdOfState (hβ1 : β < 1) {x : ℝ} (hx : 0 < x) :
    ContDiffAt ℝ 2 (fwdOfState β) x :=
  (contDiffAt_const.mul contDiffAt_id).rpow_const_of_ne (mul_pos (sub_pos.2 hβ1) hx).ne'

/-! ### The linear equation `dF = v F dW` -/

private lemma hasItoDifferential_exponent {W v L : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownian W ℱ μ)
    (hv : StronglyAdapted ℱ v) (hvc : ∀ ω, Continuous fun t ↦ v t ω)
    (hL : ∀ᵐ ω ∂μ, ∀ t ≤ T, L t ω
      = localItoMod hW (PathwiseSquareIntegrable.ofContinuous (T := T) hv hvc) t ω
        - 1 / 2 * driftPath (fun s ω ↦ v s ω ^ 2) t ω) :
    HasItoDifferential (IsBrownianFamily.singleton hW) T L
      (fun s ω ↦ 0 - 1 / 2 * ∑ _j : Unit, v s ω ^ 2) fun _ ↦ v := by
  have ha : StronglyAdapted ℱ fun s ω ↦ (0 : ℝ) - 1 / 2 * ∑ _j : Unit, v s ω ^ 2 := fun t ↦ by
    simp only [Fintype.sum_unique]
    exact stronglyMeasurable_const.sub (((hv t).pow 2).const_mul _)
  have hac (ω : Ω) : Continuous fun s ↦ (0 : ℝ) - 1 / 2 * ∑ _j : Unit, v s ω ^ 2 := by
    have := hvc ω
    fun_prop
  refine .of_eq (x := fun _ ↦ 0) (σ' := fun _ ↦ v) measurable_const
    (.of_continuousOn (StronglyAdapted.isStronglyPredictable_of_leftContinuous ha
      fun ω _ ↦ (hac ω).continuousWithinAt) fun ω ↦ (hac ω).continuousOn)
    (fun _ ↦ .ofContinuous hv hvc) (fun _ ↦ ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl) ?_
  filter_upwards [hL] with ω h t ht
  simp only [h t ht, driftPath, Fintype.sum_unique, zero_sub, integral_neg, integral_const_mul]
  ring

/-- **The linear equation `dF = v F dW`, from a version of its noise.** Let `v` be adapted with
continuous paths and let `∫ v dW` have an adapted version `M` that is continuous on every path. Then
`F_t = f₀ exp(M_t - M_0 - ½ ∫₀ᵗ v² ds)` is adapted and continuous, and solves
`F_t = f₀ + ∫₀ᵗ v_s F_s dW_s` almost surely at all times `t ≤ T`. The filtration need not contain
the null sets. -/
theorem exp_solves_linear_of_version {W v F : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownian W ℱ μ)
    (hWc : ∀ ω, Continuous fun t ↦ W t ω) (hv : StronglyAdapted ℱ v)
    (hvc : ∀ ω, Continuous fun t ↦ v t ω) (f₀ : ℝ) (T : ℝ≥0)
    (hM : StronglyAdapted ℱ M) (hMc : ∀ ω, Continuous fun t ↦ M t ω)
    (hMI : ∀ᵐ ω ∂μ, ∀ t ≤ T, M t ω
      = localItoMod hW (PathwiseSquareIntegrable.ofContinuous (T := T) hv hvc) t ω)
    (hF : ∀ t ω, F t ω
      = f₀ * Real.exp (M t ω - M 0 ω - 1 / 2 * driftPath (fun s ω ↦ v s ω ^ 2) t ω)) :
    StronglyAdapted ℱ F ∧ (∀ ω, Continuous fun t ↦ F t ω) ∧
      ∃ hS : PathwiseSquareIntegrable ℱ T fun t ω ↦ v t ω * F t ω,
        ∀ᵐ ω ∂μ, ∀ t ≤ T, F t ω = f₀ + localItoMod hW hS t ω := by
  have hv2 : StronglyAdapted ℱ fun t ω ↦ v t ω ^ 2 := fun t ↦ (hv t).pow 2
  have hv2c (ω : Ω) : Continuous fun t ↦ v t ω ^ 2 := (hvc ω).pow 2
  have hA := stronglyAdapted_driftPath_of_continuous hv2 hv2c
  have hAc (ω : Ω) : Continuous fun t ↦ driftPath (fun s ω ↦ v s ω ^ 2) t ω :=
    continuous_driftPath_of_integrableOn (b := fun s ω ↦ v s ω ^ 2) (ω := ω) fun t ↦
      ((hv2c ω).continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  have hFad : StronglyAdapted ℱ F := fun t ↦ by
    rw [show F t = _ from funext (hF t)]
    exact (Real.continuous_exp.comp_stronglyMeasurable
      (((hM t).sub ((hM 0).mono (ℱ.mono zero_le))).sub ((hA t).const_mul _))).const_mul _
  have hFc (ω : Ω) : Continuous fun t ↦ F t ω := by
    simp only [hF]
    exact continuous_const.mul (Real.continuous_exp.comp
      (((hMc ω).sub continuous_const).sub (continuous_const.mul (hAc ω))))
  have hS : PathwiseSquareIntegrable ℱ T fun t ω ↦ v t ω * F t ω :=
    .ofContinuous (fun t ↦ (hv t).mul (hFad t)) fun ω ↦ (hvc ω).mul (hFc ω)
  refine ⟨hFad, hFc, hS, ?_⟩
  -- the equation on the filtration with the null sets added, then back
  have hB := IsBrownianFamily.singleton hW
  have hBc : ∀ (_ : Unit) ω, Continuous fun t ↦ W t ω := fun _ ↦ hWc
  have hle (t : ℝ≥0) : ℱ t ≤ nullAugmentation ℱ μ t := le_sup_left
  have h0 := localItoMod_zero_ae hW hWc (PathwiseSquareIntegrable.ofContinuous (T := T) hv hvc)
  have hL := hasItoDifferential_exponent (T := T)
    (L := fun t ω ↦ M t ω - M 0 ω - 1 / 2 * driftPath (fun s ω ↦ v s ω ^ 2) t ω) hW hv hvc (by
      filter_upwards [hMI, h0] with ω h1 h2 t ht
      have h3 : M 0 ω = 0 := (h1 0 zero_le).trans h2
      simp only [h1 t ht, h3, sub_zero])
  have hE := (hL.nullAugmentation hBc).mul_exp (a := fun _ _ ↦ 0) (ξ := fun _ ↦ f₀) hBc
    le_sup_right measurable_const
  filter_upwards [hE.ae_forall_eq hBc (τ := fun _ s ω ↦ v s ω * F s ω)
      (fun _ ↦ hS.mono_filtration hle)
      (fun _ ↦ ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ by simp only [hF]),
    localItoMod_eq_of_le_filtration hle hW (hB.nullAugmentation.filtered ()) hWc hS
      (hS.mono_filtration hle)] with ω h1 h2 t ht
  have h3 := h1 t ht
  simp only [Fintype.sum_unique, h2 t ht] at h3
  rw [hF t ω, h3]
  simp [driftPath]

/-- **The linear equation `dF = v F dW` has one nonnegative solution up to the first zero.** Let `F`
be adapted, continuous and nonnegative, start at `f₀ > 0`, and solve
`F_t = f₀ + ∫₀ᵗ v_s F_s dW_s` up to its first zero. Then
`F_t = f₀ exp(∫₀ᵗ v dW - ½ ∫₀ᵗ v² ds)` almost surely at all times `t ≤ T`, so it has no zero.
No moment of `F` is assumed. -/
theorem ae_eq_exp_of_solves_linear {W v F : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownian W ℱ μ)
    (hWc : ∀ ω, Continuous fun t ↦ W t ω) (hv : StronglyAdapted ℱ v)
    (hvc : ∀ ω, Continuous fun t ↦ v t ω) (hF : StronglyAdapted ℱ F)
    (hFc : ∀ ω, Continuous fun t ↦ F t ω) (hFnn : ∀ t ω, 0 ≤ F t ω) (hF0 : ∀ ω, F 0 ω = f₀)
    (hf₀ : 0 < f₀) (hS : PathwiseSquareIntegrable ℱ T fun t ω ↦ v t ω * F t ω)
    (heq : ∀ᵐ ω ∂μ, ∀ t ≤ T, (∀ s < t, 0 < F s ω) → F t ω = f₀ + localItoMod hW hS t ω) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, F t ω = f₀ * Real.exp
      (localItoMod hW (PathwiseSquareIntegrable.ofContinuous (T := T) hv hvc) t ω
        - 1 / 2 * driftPath (fun s ω ↦ v s ω ^ 2) t ω) := by
  have hB := IsBrownianFamily.singleton hW
  have hBc : ∀ (_ : Unit) ω, Continuous fun t ↦ W t ω := fun _ ↦ hWc
  have hvS := PathwiseSquareIntegrable.ofContinuous (T := T) hv hvc
  set τ : Ω → ℝ≥0 := exitCap T F (Set.Ioi 0)
  have hτ : IsStop ℱ τ := isStop_exitCap isOpen_Ioi hF hFc
  have hτle (ω : Ω) : τ ω ≤ T := exitCap_le F (Set.Ioi 0) ω
  have hFτ0 (ω : Ω) (hlt : τ ω < T) : F (τ ω) ω = 0 := by
    rcases exitCap_cases (T := T) (V := Set.Ioi (0 : ℝ)) isOpen_Ioi (hFc ω) with hc | hc
    · exact absurd hc.1 hlt.ne
    · exact le_antisymm (not_lt.1 hc) (hFnn _ ω)
  have hψ := hS.stopFactor_mul hτ
  have hstop : ∀ᵐ ω ∂μ, ∀ t ≤ T, F (min t (τ ω)) ω = f₀ + localItoMod hW hψ t ω := by
    filter_upwards [heq, localItoMod_stop hW hWc hS hψ hτ
      (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl)] with ω h1 h2 t ht
    rw [h2 t ht]
    exact h1 _ ((min_le_right _ _).trans (hτle ω)) fun s hs ↦
      mem_of_lt_exitCap (hs.trans_le (min_le_right _ _))
  -- after its first zero the integrand of the stopped process is zero
  have hX : HasItoDifferential hB T (fun t ω ↦ F (min t (τ ω)) ω)
      (fun s ω ↦ 0 * F (min s (τ ω)) ω) fun _ s ω ↦ v s ω * F (min s (τ ω)) ω := by
    have h1 : HasItoDifferential hB T (fun t ω ↦ F (min t (τ ω)) ω) (fun _ _ ↦ 0)
        fun _ s ω ↦ stopFactor τ (s, ω) * (v s ω * F s ω) := by
      refine .of_eq (x := fun _ ↦ f₀) (σ' := fun _ s ω ↦ stopFactor τ (s, ω) * (v s ω * F s ω))
        measurable_const (PredictableMemLp.const 0) (fun _ ↦ hψ)
        (fun _ ↦ ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl) ?_
      filter_upwards [hstop] with ω h2 t ht
      simp [driftPath, h2 t ht]
    refine h1.congr (ae_of_all _ fun _ _ _ ↦ rfl)
      (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ (zero_mul _).symm)
      fun _ ↦ ae_of_all _ fun ω ↦ (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_
    simp only [stopFactor_apply]
    rcases le_or_gt s (τ ω) with h2 | h2
    · rw [if_pos h2, one_mul, min_eq_left h2]
    · rw [if_neg (not_le.2 h2), zero_mul, min_eq_right h2.le, hFτ0 ω (h2.trans_le hs.2),
        mul_zero]
  have hL := hasItoDifferential_exponent (T := T)
    (L := fun t ω ↦ localItoMod hW hvS t ω - 1 / 2 * driftPath (fun s ω ↦ v s ω ^ 2) t ω) hW hv hvc
    (ae_of_all _ fun _ _ _ ↦ rfl)
  filter_upwards [HasItoDifferential.ae_forall_eq_mul_exp (a := fun _ _ ↦ 0) (σ := fun _ ↦ v)
    hBc hX hL, localItoMod_zero_ae hW hWc hvS] with ω h1 h2 t ht
  have h2' : localItoMod hW hvS 0 ω = 0 := h2
  have hsol (u : ℝ≥0) (hu : u ≤ T) : F (min u (τ ω)) ω = f₀ * Real.exp
      (localItoMod hW hvS u ω - 1 / 2 * driftPath (fun s ω ↦ v s ω ^ 2) u ω) := by
    have h3 := h1 u hu
    simp only [min_eq_left (zero_le (a := τ ω)), hF0, h2', driftPath_zero, mul_zero,
      sub_zero] at h3
    exact h3
  -- the exponential has no zero, so the exit time is the horizon
  have hτT : τ ω = T := by
    refine (hτle ω).eq_or_lt.resolve_right fun hc ↦ ?_
    have h3 := hsol T le_rfl
    rw [min_eq_right (hτle ω), hFτ0 ω hc] at h3
    exact (mul_pos hf₀ (Real.exp_pos _)).ne h3
  have h3 := hsol t ht
  rwa [hτT, min_eq_left ht] at h3

/-! ### Existence -/

/-- **Existence of an absorbed power diffusion, from a version of its noise.** Let `v` be adapted
with continuous paths and let `∫ v dW` have an adapted version `M` that is continuous on every path.
Then some continuous adapted `F ≥ 0` starts at `f₀`, stays at zero once it is there, and before that
solves `F_t = f₀ + ∫₀ᵗ v_s F_s ^ β dW_s`. For the SABR model `v` is the volatility
(`SABR.exists_isAbsorbedSABR_of_version`); a deterministic `v` gives the CEV model. At `β = 1`
this is the exponential (`exp_solves_linear_of_version`). -/
theorem exists_absorbed_of_version {W v : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownian W ℱ μ)
    (hWc : ∀ ω, Continuous fun t ↦ W t ω) (hv : StronglyAdapted ℱ v)
    (hvc : ∀ ω, Continuous fun t ↦ v t ω) (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (hf₀ : 0 < f₀) (T : ℝ≥0)
    (hM : StronglyAdapted ℱ M) (hMc : ∀ ω, Continuous fun t ↦ M t ω)
    (hMI : ∀ᵐ ω ∂μ, ∀ t ≤ T, M t ω
      = localItoMod hW (PathwiseSquareIntegrable.ofContinuous (T := T) hv hvc) t ω) :
    ∃ F : ℝ≥0 → Ω → ℝ, StronglyAdapted ℱ F ∧ (∀ ω, Continuous fun t ↦ F t ω) ∧
      (∀ t ω, 0 ≤ F t ω) ∧ (∀ ω, F 0 ω = f₀) ∧ (∀ ω s t, s ≤ t → F s ω = 0 → F t ω = 0) ∧
      ∃ hS : PathwiseSquareIntegrable ℱ T fun t ω ↦ v t ω * F t ω ^ β,
        ∀ᵐ ω ∂μ, ∀ t ≤ T, (∀ s < t, 0 < F s ω) → F t ω = f₀ + localItoMod hW hS t ω := by
  rcases hβ1.eq_or_lt with rfl | hβ1
  · let F : ℝ≥0 → Ω → ℝ := fun t ω ↦
      f₀ * Real.exp (M t ω - M 0 ω - 1 / 2 * driftPath (fun s ω ↦ v s ω ^ 2) t ω)
    obtain ⟨hF, hFc, hS, heq⟩ := exp_solves_linear_of_version (F := F) hW hWc hv hvc f₀ T hM hMc
      hMI fun _ _ ↦ rfl
    have hpos (t : ℝ≥0) (ω : Ω) : 0 < F t ω := mul_pos hf₀ (Real.exp_pos _)
    have hS' : PathwiseSquareIntegrable ℱ T fun t ω ↦ v t ω * F t ω ^ (1 : ℝ) := by
      simpa only [Real.rpow_one] using hS
    refine ⟨F, hF, hFc, fun t ω ↦ (hpos t ω).le, fun ω ↦ by simp [F, driftPath],
      fun ω s t _ hs ↦ absurd hs (hpos s ω).ne', hS', ?_⟩
    filter_upwards [heq, localItoMod_congr hW hWc hS hS'
      (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ by simp only [Real.rpow_one])] with ω h1 h2 t ht _
    rw [h2 t ht]
    exact h1 t ht
  have hβ' : 0 < 1 - β := sub_pos.2 hβ1
  -- the data of the pathwise equation
  set x₀ : ℝ := stateOfFwd β f₀ with hx₀
  have hx₀0 : 0 < x₀ := stateOfFwd_pos hβ1 hf₀
  let p : ℝ≥0 → Ω → ℝ := fun t ω ↦ x₀ + (M t ω - M 0 ω)
  let q : ℝ≥0 → Ω → ℝ := fun t ω ↦ singularDrift β * v t ω ^ 2
  have hp : StronglyAdapted ℱ p := fun t ↦
    stronglyMeasurable_const.add ((hM t).sub ((hM 0).mono (ℱ.mono zero_le)))
  have hpc (ω : Ω) : Continuous (p · ω) :=
    continuous_const.add ((hMc ω).sub continuous_const)
  have hq : StronglyAdapted ℱ q := fun t ↦ ((hv t).pow 2).const_mul _
  have hqc (ω : Ω) : Continuous (q · ω) := continuous_const.mul ((hvc ω).pow 2)
  have hq0 (ω : Ω) (s : ℝ≥0) : 0 ≤ q s ω := mul_nonneg (singularDrift_nonneg hβ hβ1) (sq_nonneg _)
  have hp0 (ω : Ω) : p 0 ω = x₀ := by simp [p]
  choose x hx hlim using fun ω ↦ exists_isCutoffFamily (hpc ω) (hqc ω)
  obtain ⟨hXn, hX⟩ := stronglyAdapted_absorbedPath hp hpc hq hqc hx hlim
  have hXc (ω : Ω) : Continuous (absorbedPath (x ω)) :=
    (hx ω).continuous_absorbedPath (hpc ω) (hqc ω) (hq0 ω) (by rw [hp0]; exact hx₀0)
  have hX0 (ω : Ω) : absorbedPath (x ω) 0 = x₀ := by
    rw [(hx ω).absorbedPath_zero (hqc ω) (by rw [hp0]; exact hx₀0), hp0]
  let F : ℝ≥0 → Ω → ℝ := fun t ω ↦ fwdOfState β (absorbedPath (x ω) t)
  have hF : StronglyAdapted ℱ F := fun t ↦
    (continuous_fwdOfState hβ1).comp_stronglyMeasurable (hX t)
  have hFc (ω : Ω) : Continuous fun t ↦ F t ω := (continuous_fwdOfState hβ1).comp (hXc ω)
  have hFpos {ω : Ω} {t : ℝ≥0} (ht : 0 < F t ω) : ∃ n, Alive (x ω) n t := by
    by_contra hd
    refine ht.ne' ?_
    simp only [F, absorbedPath_of_dead hd, fwdOfState_zero hβ1]
  refine ⟨F, hF, hFc, fun t ω ↦ fwdOfState_nonneg hβ1 ((hx ω).absorbedPath_nonneg (hqc ω) t),
    fun ω ↦ ?_, fun ω s t hst hs ↦ ?_, ?_⟩
  · simp only [F, hX0, hx₀, fwdOfState_stateOfFwd hβ1 hf₀.le]
  · have h0 : absorbedPath (x ω) s = 0 := by
      by_contra hne
      exact (fwdOfState_pos hβ1 (((hx ω).absorbedPath_nonneg (hqc ω) s).lt_of_ne' hne)).ne' hs
    simp only [F, (hx ω).absorbedPath_absorbed (hqc ω) hst h0, fwdOfState_zero hβ1]
  -- the second derivative of the forward in the coordinate, and the drift, which vanishes
  have hne : 1 - β ≠ 0 := hβ'.ne'
  have hd2 {x : ℝ} (hx : 0 < x) : HasDerivAt (fun x ↦ ((1 - β) * x) ^ (1 / (1 - β) - 1))
      (β * ((1 - β) * x) ^ (1 / (1 - β) - 2)) x := by
    refine (((hasDerivAt_id x).const_mul (1 - β)).rpow_const (p := 1 / (1 - β) - 1)
      (Or.inl (mul_pos hβ' hx).ne')).congr_deriv ?_
    simp only [id]
    rw [show 1 / (1 - β) - 1 - 1 = 1 / (1 - β) - 2 by ring]
    field_simp
    ring
  have hdrift {x : ℝ} (hx : 0 < x) (v : ℝ) :
      ((1 - β) * x) ^ (1 / (1 - β) - 1) * -(singularDrift β * v ^ 2 / x)
        + 1 / 2 * (β * ((1 - β) * x) ^ (1 / (1 - β) - 2)) * v ^ 2 = 0 := by
    rw [show 1 / (1 - β) - 1 = (1 / (1 - β) - 2) + 1 by ring,
      Real.rpow_add_one (mul_pos hβ' hx).ne', singularDrift]
    field_simp
    ring
  -- the equation, up to each time at which the path is alive
  have hS : PathwiseSquareIntegrable ℱ T fun t ω ↦ v t ω * F t ω ^ β := .ofContinuous
    (fun t ↦ (hv t).mul ((Real.continuous_rpow_const hβ).comp_stronglyMeasurable (hF t)))
    fun ω ↦ (hvc ω).mul ((hFc ω).rpow_const fun _ ↦ Or.inr hβ)
  have hI (n : ℕ) : ∀ᵐ ω ∂μ, ∀ t ≤ T, (∀ s ≤ t, cutLevel n < x ω (n + 1) s) →
      fwdOfState β (x ω (n + 1) t) = f₀ + localItoMod hW hS t ω := by
    have hn := cutLevel_succ_lt n
    have hal {ω : Ω} {t : ℝ≥0} (ht : ∀ s ≤ t, cutLevel n ≤ x ω (n + 1) s) :
        Alive (x ω) (n + 1) t := fun s hs ↦ hn.trans_le (ht s hs)
    have hito := ito_until (T := T) (H := fun t ω ↦ v t ω * F t ω ^ β) hW hWc
      (hXn (n + 1)) (fun ω ↦ (hx ω).continuous (n + 1))
      (a := fun s ω ↦ cutDrift (q · ω) (cutLevel (n + 1)) s (x ω (n + 1) s))
      (fun s ↦ ((show Measurable fun z : ℝ × ℝ ↦ -(z.1 / max z.2 (cutLevel (n + 1))) by
        fun_prop).comp ((hq s).measurable.prodMk (hXn (n + 1) s).measurable)).stronglyMeasurable)
      (fun ω ↦ (continuous_cutDrift (hqc ω) (cutLevel_pos (n + 1))).comp
        (continuous_id.prodMk ((hx ω).continuous (n + 1))))
      hv hvc hS (c := x₀) (cutLevel_pos n) (fun _ ↦ contDiffAt_fwdOfState hβ1)
      (fun _ ↦ hasDerivAt_fwdOfState hβ1) (fun _ ↦ hd2) ?_ ?_
    · filter_upwards [hito] with ω hω t ht hs
      have h1 := hω t ht hs
      rw [h1, hx₀, fwdOfState_stateOfFwd hβ1 hf₀.le, setIntegral_eq_zero_of_forall_eq_zero,
        add_zero]
      intro s hs'
      have h2 : cutLevel n < x ω (n + 1) s := hs s hs'.2
      have h3 : 0 < x ω (n + 1) s := (cutLevel_pos n).trans h2
      simp only [cutDrift, max_eq_left (hn.trans h2).le]
      exact hdrift h3 _
    · filter_upwards [hMI, localItoMod_zero_ae hW hWc
        (PathwiseSquareIntegrable.ofContinuous (T := T) hv hvc)]
        with ω h1 h2 t ht _
      have h3 : M 0 ω = 0 := (h1 0 zero_le).trans h2
      rw [(hx ω).equation (n + 1) t]
      simp only [p, h3, h1 t ht, sub_zero]
      rw [add_right_comm]
      rfl
    · intro ω t ht
      have h3 : 0 < x ω (n + 1) t := (cutLevel_pos n).trans_le (ht t le_rfl)
      simp only [F, (hx ω).absorbedPath_eq (hqc ω) (hal ht) t le_rfl, fwdOfState_rpow hβ1 h3]
      ring
  have hcont := localItoMod_continuousOn hW hWc hS
  refine ⟨hS, ?_⟩
  filter_upwards [ae_all_iff.2 hI, hcont] with ω hω hc t ht hpos
  have halive {s : ℝ≥0} (hs : s ≤ T) (ha : ∃ n, Alive (x ω) n s) :
      F s ω = f₀ + localItoMod hW hS s ω := by
    obtain ⟨n, hn⟩ := ha
    have h1 := (hx ω).agree (hqc ω) hn n.le_succ
    rw [← hω n s hs fun r hr ↦ (hn r hr).trans_eq (h1 r hr)]
    simp only [F, (hx ω).absorbedPath_eq (hqc ω) hn s le_rfl, h1 s le_rfl]
  by_cases ha : ∃ n, Alive (x ω) n t
  · exact halive ht ha
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact ha (((hx ω).absorbedPath_pos_iff (hqc ω)).1 (by rw [hX0]; exact hx₀0))
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.2 ht0⟩
  have hl1 : Tendsto (fun s ↦ F s ω) (𝓝[<] t) (𝓝 (F t ω)) :=
    (hFc ω).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hl2 : Tendsto (fun s ↦ f₀ + localItoMod hW hS s ω) (𝓝[<] t)
      (𝓝 (f₀ + localItoMod hW hS t ω)) :=
    ((hc t ⟨zero_le, ht⟩).mono_left (nhdsWithin_mono t (show Set.Iio t ⊆ Set.Icc 0 T from
      fun s hs ↦ ⟨zero_le, (le_of_lt hs).trans ht⟩))).const_add f₀
  exact tendsto_nhds_unique_of_eventuallyEq hl1 hl2 (eventually_nhdsWithin_of_forall
    fun s (hs : s < t) ↦ halive (hs.le.trans ht) (hFpos (hpos s hs)))

end MathFinLib.PowerDiffusion
