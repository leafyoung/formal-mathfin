/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib

/-!
# A Cox–Ingersoll–Ross rate shifted to fit today's bond curve

The Cox–Ingersoll–Ross model has too few parameters to match every bond traded today. The usual
repair adds a deterministic shift: `r_t = V_t + φ(t)`, where `V` solves
`dV = κ(θ − V) dt + ξ√V dB` from a constant `v₀ ≥ 0`. The shifted rate is an affine short rate whose
two levels depend on time,

`dr = (κθ + φ'(t) + κ φ(t) − κ r) dt + √(ξ² r − ξ² φ(t)) dB`,

so the library's general bond price applies, with the slope loading of the unshifted model. It gives

`P(t, T) = exp(−∫_t^T φ ds) · exp(A(T − t) − B(T − t)(r_t − φ(t)))`.

Given a forward curve `f`, the shift `φ = f − f_CIR`, with `f_CIR` the forward curve of the
unshifted model, makes today's bond price `exp(−∫₀ᵀ f ds)` for every
maturity `T` up to which `V` solves its equation.

The inputs are a Brownian motion with continuous paths, the parameters with `κθ ≥ 0` and `ξ ≠ 0`,
and a shift with a continuous derivative. The measure is the pricing measure. The rate may be
negative where the shift is. It is bounded below on `[0, T]`, because `V ≥ 0` and the shift is
continuous, so the price theorem for rates bounded below applies.

## References

* [D. Brigo and F. Mercurio, *Interest Rate Models --- Theory and Practice*][BrigoMercurio2006]
-/

@[expose] public section

namespace MathFinLib.Examples.ShiftedCIRCurve

open MeasureTheory ProbabilityTheory Set MathFinLib MathFinLib.Rates
open MathFinLib.AdaptedDrift MathFinLib.FilteredIto
open MathFinLib.ItoIntegralL2 (timeMeasure setIntegral_timeMeasure_Ioc_eq_intervalIntegral)
open scoped NNReal

/-- The short-rate model of a Cox–Ingersoll–Ross rate plus the shift `φ` with derivative `φ'`. -/
noncomputable def model (κ θ ξ : ℝ) (φ φ' : ℝ → ℝ) : AffineShortRate :=
  ⟨fun t ↦ κ * θ + φ' t + κ * φ t, -κ, fun t ↦ -(ξ ^ 2 * φ t), ξ ^ 2⟩

variable {κ θ ξ v₀ : ℝ} {φ φ' : ℝ → ℝ}

/-- The bond loadings of the shifted model, for `ξ ≠ 0` and a differentiable shift: the slope is
that of the unshifted model. -/
theorem isBondLoading (hξ : ξ ≠ 0) (hφ : ∀ t, HasDerivAt φ (φ' t) t) (T : ℝ) :
    (model κ θ ξ φ φ').IsBondLoading T
      (fun t ↦ cirBondA κ θ ξ (T - t) - (∫ s in t..T, φ s) + cirBondB κ ξ (T - t) * φ t)
      fun t ↦ cirBondB κ ξ (T - t) := by
  have hφc : Continuous φ := continuous_iff_continuousAt.2 fun t ↦ (hφ t).continuousAt
  have hA (t : ℝ) := (hasDerivAt_cirBond_riccati κ θ hξ (T - t)).2.comp_const_sub T t
  have hB (t : ℝ) := (hasDerivAt_cirBond_riccati κ θ hξ (T - t)).1.comp_const_sub T t
  refine ⟨fun t _ ↦ ?_, fun t _ ↦ ?_, ?_, ?_⟩
  · exact ((((hA t).sub (intervalIntegral.integral_hasDerivAt_left (hφc.intervalIntegrable t T)
      (hφc.stronglyMeasurableAtFilter _ _) hφc.continuousAt)).add
        ((hB t).mul (hφ t))).congr_deriv (by simp only [model]; ring)).hasDerivWithinAt
  · exact ((hB t).congr_deriv (by simp only [model]; ring)).hasDerivWithinAt
  · simp [cirBondA_zero, cirBondB_zero]
  · simp [cirBondB_zero]

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {hB : IsFilteredPreBrownian B ℱ μ}
  {V : ℝ≥0 → Ω → ℝ} {t T : ℝ≥0}
  (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hξ : ξ ≠ 0) (hκθ : 0 ≤ κ * θ) (hv₀ : 0 ≤ v₀)
  (hφ : ∀ t, HasDerivAt φ (φ' t) t) (hφ' : Continuous φ')
  (hV : IsSquareRootDiffusion (.singleton hB) κ θ (fun _ ↦ ξ) T (fun _ ↦ v₀) V)
include hBc hκθ hv₀ hφ hφ' hV

/-- The shifted process is a short rate of the shifted model on `[0, T]`, when `V` solves the
Cox–Ingersoll–Ross equation there from a constant `v₀ ≥ 0`, `κθ ≥ 0`, the Brownian paths are
continuous and the shift has a continuous derivative. -/
theorem isSolution : (model κ θ ξ φ φ').IsSolution (.singleton hB) T (fun t ω ↦ V t ω + φ t)
    fun _ t ω ↦ ξ * √(V t ω) := by
  have hφc : Continuous φ := continuous_iff_continuousAt.2 fun t ↦ (hφ t).continuousAt
  have hshift : HasItoDifferential (.singleton hB) T (fun t (_ : Ω) ↦ φ t) (fun t _ ↦ φ' t)
      fun _ _ _ ↦ 0 :=
    .of_driftPath _ (fun _ ↦ hBc) (x := fun _ ↦ φ 0) measurable_const
      (.of_continuousOn (StronglyAdapted.isStronglyPredictable_of_leftContinuous
        (fun _ ↦ stronglyMeasurable_const)
        fun _ _ ↦ (hφ'.comp NNReal.continuous_coe).continuousWithinAt)
        fun _ ↦ (hφ'.comp NNReal.continuous_coe).continuousOn)
      (ae_of_all _ fun _ t _ ↦ by
        rw [driftPath, setIntegral_timeMeasure_Ioc_eq_intervalIntegral zero_le φ', NNReal.coe_zero,
          intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hφ s)
            (hφ'.intervalIntegrable _ _), add_sub_cancel])
  exact {
    adapted := fun t ↦ (hV.adapted t).add stronglyMeasurable_const
    continuous := fun ω ↦ (hV.continuous ω).add (hφc.comp NNReal.continuous_coe)
    hasItoDifferential := ((hV.hasItoDifferential fun _ ↦ hBc).add hshift fun _ ↦ hBc).congr
      (ae_of_all _ fun _ _ _ ↦ rfl)
      (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ by
        simp only [AffineShortRate.drift, model]; ring)
      fun _ ↦ ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ add_zero _
    sum_sq := (hV.ae_forall_nonneg (fun _ ↦ hBc) hκθ (ae_of_all _ fun _ ↦ hv₀)).mono
      fun ω h t ht ↦ by
        simp only [Finset.univ_unique, Finset.sum_singleton, mul_pow, Real.sq_sqrt (h t ht),
          AffineShortRate.rateVariance, model]
        ring }

include hξ in
/-- **The bond price of the shifted model.** Let `V` solve the Cox–Ingersoll–Ross equation on
`[0, T]` from a constant `v₀ ≥ 0`, for a Brownian motion with continuous paths, with `κθ ≥ 0` and
`ξ ≠ 0`, and let the shift `φ` have a continuous derivative. For `t ≤ T`, almost surely, it is
`exp(−∫_t^T φ ds)` times the Cox–Ingersoll–Ross price at the unshifted rate `r_t − φ(t) = V_t`. -/
theorem bondPrice_eq (ht : t ≤ T) :
    Contracts.bondPrice μ ℱ (Contracts.shortRateDiscount (driftPath fun t ω ↦ V t ω + φ t)) t T
      =ᵐ[μ] fun ω ↦ Real.exp (-∫ s in (t : ℝ)..T, φ s) * cirBondFormula κ θ ξ (V t ω) (T - t) := by
  have hφc : Continuous φ := continuous_iff_continuousAt.2 fun t ↦ (hφ t).continuousAt
  have hsol := isSolution (hB := hB) hBc hκθ hv₀ hφ hφ' hV
  have hl := isBondLoading (κ := κ) (θ := θ) hξ hφ T
  have h0 := hV.ae_forall_nonneg (fun _ ↦ hBc) hκθ (ae_of_all _ fun _ ↦ hv₀)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    hφc.continuousOn
  have hlow : ∀ᵐ ω ∂μ, ∀ s ≤ T, -C ≤ V s ω + φ s := h0.mono fun ω h s hs ↦ by
    have h1 := (abs_le.1 (hC s ⟨s.coe_nonneg, NNReal.coe_le_coe.2 hs⟩)).1
    linarith [h s hs]
  refine (AffineShortRate.IsSolution.bondPrice_eq_of_le (fun _ ↦ hBc) hsol hl
    (by simp only [model]; fun_prop) (by simp only [model]; fun_prop) hlow
    (fun s hs ↦ cirBondB_nonneg κ ξ (sub_nonneg.2 hs.2)) ht).trans (ae_of_all _ fun ω ↦ ?_)
  simp only [cirBondFormula, ← Real.exp_add]
  exact congrArg Real.exp (by ring)

include hξ in
/-- **The shift that fits today's curve.** Under the conditions of `bondPrice_eq`, let `f` be a
forward curve and let the shift be `f` less the forward curve
`κθ B(s) + (1 − κ B(s) − ½ ξ² B(s)²) v₀` of the unshifted model. Then the bond of maturity `T` is
worth `exp(−∫₀ᵀ f ds)` at time `0`, almost surely. -/
theorem bondPrice_zero_eq_of_fit {f : ℝ → ℝ}
    (hfit : ∀ s, φ s = f s - (κ * θ * cirBondB κ ξ s
      + (1 - κ * cirBondB κ ξ s - ξ ^ 2 / 2 * cirBondB κ ξ s ^ 2) * v₀)) :
    Contracts.bondPrice μ ℱ (Contracts.shortRateDiscount (driftPath fun t ω ↦ V t ω + φ t)) 0 T
      =ᵐ[μ] fun _ ↦ Real.exp (-∫ s in (0 : ℝ)..T, f s) := by
  have hφc : Continuous φ := continuous_iff_continuousAt.2 fun t ↦ (hφ t).continuousAt
  have hBL : Continuous (cirBondB κ ξ) := continuous_iff_continuousAt.2 fun s ↦
    (hasDerivAt_cirBond_riccati κ θ hξ s).1.continuousAt
  have hg : Continuous fun s ↦ κ * θ * cirBondB κ ξ s
      + (1 - κ * cirBondB κ ξ s - ξ ^ 2 / 2 * cirBondB κ ξ s ^ 2) * v₀ := by fun_prop
  have hint : ∫ s in (0 : ℝ)..T, φ s
      = (∫ s in (0 : ℝ)..T, f s) + Real.log (cirBondFormula κ θ ξ v₀ T) := by
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := T)
      (fun s _ ↦ hasDerivAt_neg_log_cirBondFormula κ θ hξ v₀ s) (hg.intervalIntegrable _ _)
    have h2 : f = fun s ↦ φ s + (κ * θ * cirBondB κ ξ s
        + (1 - κ * cirBondB κ ξ s - ξ ^ 2 / 2 * cirBondB κ ξ s ^ 2) * v₀) :=
      funext fun s ↦ by rw [hfit, sub_add_cancel]
    rw [h2, intervalIntegral.integral_add (hφc.intervalIntegrable _ _)
      (hg.intervalIntegrable _ _), h1]
    simp only [cirBondFormula, Real.log_exp, cirBondA_zero, cirBondB_zero]
    ring
  have hpos : 0 < cirBondFormula κ θ ξ v₀ T := Real.exp_pos _
  filter_upwards [bondPrice_eq (hB := hB) hBc hξ hκθ hv₀ hφ hφ' hV zero_le,
    IsScalarSDESolution.zero_ae (fun _ ↦ hBc) hV] with ω h h0
  rw [h, h0, NNReal.coe_zero, sub_zero, hint, neg_add, Real.exp_add, Real.exp_neg (Real.log _),
    Real.exp_log hpos, inv_mul_cancel_right₀ hpos.ne']

end MathFinLib.Examples.ShiftedCIRCurve
