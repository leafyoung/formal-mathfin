/-
Copyright (c) 2026 Andreas Löffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andreas Löffler
-/
module

public import MathFinLib.Pricing.DCF.Continuous.FiniteLiquidation
public import MathFinLib.Pricing.FTAP.ContinuousFTAP
public import MathFinLib.Pricing.Girsanov
public import MathFinLib.Probability.Brownian.GeometricBrownianMotion
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic

/-!
# Constant-coefficient P-side reinvested-wealth martingale

The unlevered cost of capital is the relative drift `μ` of the ex-dividend
value plus the payout yield `d`. This is a definition; whether it is
deterministic is a model assumption.

For the Brownian instance `V_u = V₀ exp((μ - σ² / 2)u + σ X_u)` with constant
`μ, σ, d`, the reinvested-wealth process is a true `P`-martingale indexed by
`ℝ≥0`, stopped at the finite horizon `T`. Dates in deterministic calculus
remain real-valued. The stopped process equals the pre-distribution value at
`T`, not the zero value after the final payment.

## Main definitions

`gbmValue` evaluates the canonical `MathFinLib.gbmValue` along a Brownian path
on nonnegative dates.

## Main results

`gbmValue_wacc_from_gains` specializes finite-horizon valuation to a Brownian unlevered value.

## References

* [L. Kruschwitz and A. Löffler, *Stochastic Discounted Cash Flow*][KruschwitzLoeffler2027].

## Tags

continuous time, discounted cash flow, JEL G32
-/

@[expose] public section


open MathFinLib.ItoIntegralL2 (natFiltration)
open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section

namespace MathFinLib.DCF.ContinuousTCF

/-- Reinvested wealth normalized by the payout discount equals discounting at
the relative drift. -/
theorem uplift_neg_cost_div {μ d : ℝ → ℝ} {t s : ℝ}
    (hμ : IntervalIntegrable μ volume t s) (hd : IntervalIntegrable d volume t s) :
    uplift (-(unleveredCost μ d)) t s / uplift (-d) t s = uplift (-μ) t s := by
  have h : (∫ u in t..s, (-(unleveredCost μ d)) u) =
      (∫ u in t..s, (-μ) u) + ∫ u in t..s, (-d) u := by
    simp only [Pi.neg_apply, unleveredCost, neg_add, intervalIntegral.integral_neg]
    exact (intervalIntegral.integral_add hμ.neg hd.neg).trans
      (by simp [intervalIntegral.integral_neg])
  rw [uplift, uplift, uplift, h, Real.exp_add]
  have : Real.exp (∫ u in t..s, (-d) u) ≠ 0 := (Real.exp_pos _).ne'
  field_simp

/-- Ex-dividend value with constant relative drift `μ` and volatility `σ`,
obtained by evaluating the canonical GBM value function along `X` on
nonnegative dates. -/
def gbmValue {Ω : Type*} (V₀ μ σ : ℝ) (X : ℝ≥0 → Ω → ℝ) (u : ℝ≥0) (ω : Ω) : ℝ :=
  MathFinLib.gbmValue V₀ μ σ (u : ℝ) (X u ω)

/-- Continuous paths make the discounted payout interval-integrable. -/
theorem gbmValue_flow_path {Ω : Type*}
    {X : ℝ≥0 → Ω → ℝ} (hXc : ∀ ω, Continuous fun t => X t ω)
    (V₀ μ σ d r : ℝ) (a b : ℝ) (ω : Ω) :
    IntervalIntegrable (fun z => Real.exp (-r * z) *
      (d * gbmValue V₀ μ σ X z.toNNReal ω)) volume a b := by
  have hc : Continuous (fun z : ℝ =>
      gbmValue V₀ μ σ X z.toNNReal ω) := by
    unfold gbmValue MathFinLib.gbmValue
    fun_prop (disch := assumption)
  have hf : Continuous (fun z : ℝ => Real.exp (-r * z) *
      (d * gbmValue V₀ μ σ X z.toNNReal ω)) := by
    fun_prop (disch := assumption)
  exact hf.intervalIntegrable a b

/-- The discounted payout is jointly measurable when the sections are
measurable and the paths are continuous. -/
theorem gbmValue_flow_joint {Ω : Type*} {m : MeasurableSpace Ω}
    {X : ℝ≥0 → Ω → ℝ} (hXm : ∀ t, Measurable (X t))
    (hXc : ∀ ω, Continuous fun t => X t ω) (V₀ μ σ d r : ℝ) :
    Measurable (fun z : Ω × ℝ => Real.exp (-r * z.2) *
      (d * gbmValue V₀ μ σ X z.2.toNNReal z.1)) := by
  have hj := measurable_uncurry_of_continuous_of_measurable hXc hXm
  have hx : Measurable (fun z : Ω × ℝ => X z.2.toNNReal z.1) :=
    hj.comp ((continuous_real_toNNReal.measurable.comp measurable_snd).prodMk measurable_fst)
  unfold gbmValue MathFinLib.gbmValue
  fun_prop

/-- Adapted continuous paths yield adapted cumulative discounted payouts. -/
theorem gbmValue_payments_adapted {Ω : Type*} {m : MeasurableSpace Ω}
    {F : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ}
    (hXa : StronglyAdapted F X)
    (hXc : ∀ ω, Continuous fun t => X t ω) (V₀ μ σ d r : ℝ) (t : ℝ≥0) :
    StronglyMeasurable[F t] (fun ω => ∫ z in (0 : ℝ)..(t : ℝ),
      Real.exp (-r * z) * (d * gbmValue V₀ μ σ X z.toNNReal ω)) := by
  let Y : ℝ≥0 → Ω → ℝ := fun s ω => X (min s t) ω
  have hYm : ∀ s, @Measurable Ω ℝ (F t) _ (Y s) := by
    intro s
    exact ((hXa (min s t)).mono (F.mono (min_le_right s t))).measurable
  have hYc : ∀ ω, Continuous fun s => Y s ω := by
    intro ω
    exact (hXc ω).comp (continuous_id.min continuous_const)
  let : MeasurableSpace Ω := F t
  have hj : @Measurable (Ω × ℝ) ℝ ((F t).prod inferInstance) _
      (fun z => Real.exp (-r * z.2) *
        (d * gbmValue V₀ μ σ Y z.2.toNNReal z.1)) :=
    gbmValue_flow_joint (m := F t) hYm hYc V₀ μ σ d r
  have hi := hj.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ)))
  convert hi using 1
  funext ω
  rw [intervalIntegral.integral_of_le t.coe_nonneg]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro z hz
  have hzt : z.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hz.2
  simp [gbmValue, MathFinLib.gbmValue, Y, min_eq_left hzt]

/-- A unit-initial-value discounted martingale determines the absolute first
moment for arbitrary signed initial value. -/
theorem gbmValue_abs_moment_of_martingale
    {Ω : Type*} {m : MeasurableSpace Ω} {Q : Measure Ω}
    [IsProbabilityMeasure Q] {F : Filtration ℝ≥0 m}
    {X : ℝ≥0 → Ω → ℝ} (V₀ μ σ ρ : ℝ) {T s : ℝ≥0} (hs : s ≤ T)
    (hX0 : ∀ᵐ ω ∂Q, X 0 ω = 0)
    (hM : Martingale (fun u : ℝ≥0 => fun ω =>
      Real.exp (-ρ * ((min u T : ℝ≥0) : ℝ)) *
        gbmValue 1 μ σ X (min u T) ω) F Q) :
    (∫ ω, |gbmValue V₀ μ σ X s ω| ∂Q) =
      |V₀| * Real.exp (ρ * (s : ℝ)) := by
  have hmean := hM.setIntegral_eq (show (0 : ℝ≥0) ≤ s from bot_le) MeasurableSet.univ
  simp only [Measure.restrict_univ, zero_min, min_eq_left hs, NNReal.coe_zero,
    mul_zero, Real.exp_zero, one_mul] at hmean
  have hzero : (∫ ω, gbmValue 1 μ σ X 0 ω ∂Q) = 1 := by
    have heq : gbmValue 1 μ σ X 0 =ᵐ[Q] fun _ => (1 : ℝ) := by
      filter_upwards [hX0] with ω hω
      simp [gbmValue, MathFinLib.gbmValue, hω]
    rw [integral_congr_ae heq]
    simp
  rw [hzero] at hmean
  have hpoint (ω : Ω) :
      |gbmValue V₀ μ σ X s ω| =
        (|V₀| * Real.exp (ρ * (s : ℝ))) *
          (Real.exp (-ρ * (s : ℝ)) * gbmValue 1 μ σ X s ω) := by
    simp only [gbmValue, MathFinLib.gbmValue, one_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hExp : Real.exp (ρ * (s : ℝ)) * Real.exp (-ρ * (s : ℝ)) = 1 := by
      rw [← Real.exp_add, show ρ * (s : ℝ) + -ρ * (s : ℝ) = 0 by ring,
        Real.exp_zero]
    calc
      _ = |V₀| * ((Real.exp (ρ * (s : ℝ)) *
          Real.exp (-ρ * (s : ℝ))) *
          Real.exp ((μ - σ ^ 2 / 2) * (s : ℝ) + σ * X s ω)) := by rw [hExp, one_mul]
      _ = _ := by ring
  simp_rw [hpoint]
  rw [integral_const_mul, ← hmean, mul_one]

/-- Integrability of a signed GBM value follows from the discounted
unit-initial-value martingale. -/
theorem gbmValue_integrable_of_martingale {Ω : Type*} {m : MeasurableSpace Ω}
    {Q : Measure Ω} {F : Filtration ℝ≥0 m}
    {X : ℝ≥0 → Ω → ℝ} (V₀ μ σ ρ : ℝ) {T s : ℝ≥0} (hs : s ≤ T)
    (hM : Martingale (fun u : ℝ≥0 => fun ω =>
      Real.exp (-ρ * ((min u T : ℝ≥0) : ℝ)) *
        gbmValue 1 μ σ X (min u T) ω) F Q) :
    Integrable (gbmValue V₀ μ σ X s) Q := by
  have hZ := hM.integrable s
  simp only [min_eq_left hs] at hZ
  have heq : gbmValue V₀ μ σ X s = fun ω =>
      (V₀ * Real.exp (ρ * (s : ℝ))) *
        (Real.exp (-ρ * (s : ℝ)) * gbmValue 1 μ σ X s ω) := by
    funext ω
    simp only [gbmValue, MathFinLib.gbmValue, one_mul]
    have hExp : Real.exp (ρ * (s : ℝ)) * Real.exp (-ρ * (s : ℝ)) = 1 := by
      rw [← Real.exp_add, show ρ * (s : ℝ) + -ρ * (s : ℝ) = 0 by ring,
        Real.exp_zero]
    calc
      _ = V₀ * ((Real.exp (ρ * (s : ℝ)) * Real.exp (-ρ * (s : ℝ))) *
          Real.exp ((μ - σ ^ 2 / 2) * (s : ℝ) + σ * X s ω)) := by rw [hExp, one_mul]
      _ = _ := by ring
  rw [heq]
  exact hZ.const_mul _

/-- Joint payout integrability on a finite interval follows from its
pointwise first moment and the integrability of each value. -/
theorem gbmValue_flow_integrable_prod {Ω : Type*} {m : MeasurableSpace Ω}
    {Q : Measure Ω} [IsProbabilityMeasure Q]
    {X : ℝ≥0 → Ω → ℝ} (V₀ μ σ d r : ℝ) {T s u : ℝ≥0}
    (huT : u ≤ T) (hXm : ∀ t, Measurable (X t))
    (hXc : ∀ ω, Continuous fun t => X t ω)
    (hVint : ∀ v ≤ T, Integrable (gbmValue V₀ μ σ X v) Q)
    (hMom : ∀ v ≤ T, (∫ ω, |gbmValue V₀ μ σ X v ω| ∂Q) =
      |V₀| * Real.exp ((r - d) * (v : ℝ))) :
    Integrable (fun z : Ω × ℝ => Real.exp (-r * z.2) *
      (d * gbmValue V₀ μ σ X z.2.toNNReal z.1))
      (Q.prod (volume.restrict (Set.Ioc (s : ℝ) (u : ℝ)))) := by
  let ν : Measure ℝ := volume.restrict (Set.Ioc (s : ℝ) (u : ℝ))
  have hj := (gbmValue_flow_joint hXm hXc V₀ μ σ d r).aestronglyMeasurable
      (μ := Q.prod ν)
  apply (integrable_prod_iff' hj).2
  have hmem : ∀ᵐ z ∂ν, z ∈ Set.Ioc (s : ℝ) (u : ℝ) :=
    ae_restrict_mem measurableSet_Ioc
  constructor
  · filter_upwards [hmem] with z hz
    have hzT : z.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr
      (hz.2.trans (NNReal.coe_le_coe.mpr huT))
    exact ((hVint z.toNNReal hzT).const_mul d).const_mul (Real.exp (-r * z))
  · have heq : (fun z => ∫ ω, ‖Real.exp (-r * z) *
        (d * gbmValue V₀ μ σ X z.toNNReal ω)‖ ∂Q) =ᵐ[ν]
        fun z => |d| * |V₀| * Real.exp (-d * z) := by
      filter_upwards [hmem] with z hz
      have hz0 : 0 ≤ z := le_trans s.coe_nonneg (le_of_lt hz.1)
      have hzT : z.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr
        (hz.2.trans (NNReal.coe_le_coe.mpr huT))
      have hzreal : (z.toNNReal : ℝ) = z := Real.coe_toNNReal z hz0
      simp_rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      simp_rw [← mul_assoc]
      rw [integral_const_mul, hMom z.toNNReal hzT, hzreal]
      rw [show -d * z = -r * z + (r - d) * z by ring, Real.exp_add]
      ring
    apply (Integrable.congr ?_ heq.symm)
    have hc : Continuous (fun z : ℝ => |d| * |V₀| * Real.exp (-d * z)) := by
      fun_prop
    exact hc.integrableOn_Ioc

/-- Finite-horizon interval payouts are integrable under the discounted
unit-value martingale and continuous-path hypotheses. -/
theorem gbmValue_flow_integrable_of_martingale {Ω : Type*} {m : MeasurableSpace Ω}
    {Q : Measure Ω} [IsProbabilityMeasure Q] {F : Filtration ℝ≥0 m}
    {X : ℝ≥0 → Ω → ℝ} (V₀ μ σ d r : ℝ) {T s u : ℝ≥0}
    (hsu : s ≤ u) (huT : u ≤ T)
    (hXm : ∀ t, Measurable (X t))
    (hXc : ∀ ω, Continuous fun t => X t ω)
    (hX0 : ∀ᵐ ω ∂Q, X 0 ω = 0)
    (hM : Martingale (fun u : ℝ≥0 => fun ω =>
      Real.exp (-(r - d) * ((min u T : ℝ≥0) : ℝ)) *
        gbmValue 1 μ σ X (min u T) ω) F Q) :
    Integrable (fun ω => ∫ z in (s : ℝ)..(u : ℝ),
      Real.exp (-r * z) * (d * gbmValue V₀ μ σ X z.toNNReal ω)) Q := by
  have hVint : ∀ v ≤ T, Integrable (gbmValue V₀ μ σ X v) Q :=
    fun _ hv => gbmValue_integrable_of_martingale V₀ μ σ (r - d) hv hM
  have hMom : ∀ v ≤ T, (∫ ω, |gbmValue V₀ μ σ X v ω| ∂Q) =
      |V₀| * Real.exp ((r - d) * (v : ℝ)) :=
    fun _ hv => gbmValue_abs_moment_of_martingale V₀ μ σ (r - d) hv hX0 hM
  have hp := gbmValue_flow_integrable_prod V₀ μ σ d r (s := s) huT hXm hXc hVint hMom
  have hi := hp.integral_prod_left
  simp_rw [intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hsu)]
  exact hi

/-- The expected absolute discounted payout has a finite deterministic
integral, including when the initial value is negative. -/
theorem gbmValue_flow_abs_integral {Ω : Type*} {m : MeasurableSpace Ω}
    {Q : Measure Ω} [IsProbabilityMeasure Q] {F : Filtration ℝ≥0 m}
    {X : ℝ≥0 → Ω → ℝ} (V₀ μ σ d r : ℝ) (T : ℝ≥0)
    (hXm : ∀ t, Measurable (X t))
    (hXc : ∀ ω, Continuous fun t => X t ω)
    (hX0 : ∀ᵐ ω ∂Q, X 0 ω = 0)
    (hM : Martingale (fun u : ℝ≥0 => fun ω =>
      Real.exp (-(r - d) * ((min u T : ℝ≥0) : ℝ)) *
        gbmValue 1 μ σ X (min u T) ω) F Q) :
    (∫ ω, (∫ z in (0 : ℝ)..(T : ℝ),
      |Real.exp (-r * z) * (d * gbmValue V₀ μ σ X z.toNNReal ω)|) ∂Q) =
    |d| * |V₀| * ∫ z in (0 : ℝ)..(T : ℝ), Real.exp (-d * z) := by
  have hVint : ∀ v ≤ T, Integrable (gbmValue V₀ μ σ X v) Q :=
    fun _ hv => gbmValue_integrable_of_martingale V₀ μ σ (r - d) hv hM
  have hMom : ∀ v ≤ T, (∫ ω, |gbmValue V₀ μ σ X v ω| ∂Q) =
      |V₀| * Real.exp ((r - d) * (v : ℝ)) :=
    fun _ hv => gbmValue_abs_moment_of_martingale V₀ μ σ (r - d) hv hX0 hM
  have hp := gbmValue_flow_integrable_prod V₀ μ σ d r (s := 0)
    le_rfl hXm hXc hVint hMom
  simp only [NNReal.coe_zero] at hp
  have hpabs : Integrable (fun z : Ω × ℝ =>
      |Real.exp (-r * z.2) * (d * gbmValue V₀ μ σ X z.2.toNNReal z.1)|)
      (Q.prod (volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ)))) := by
    simpa only [Real.norm_eq_abs] using hp.norm
  simp only [intervalIntegral.integral_of_le T.coe_nonneg]
  rw [integral_integral_swap hpabs]
  have heq : ∀ᵐ z ∂volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ)),
      (∫ ω, |Real.exp (-r * z) * (d * gbmValue V₀ μ σ X z.toNNReal ω)| ∂Q) =
      |d| * |V₀| * Real.exp (-d * z) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
    have hz0 : 0 ≤ z := le_of_lt hz.1
    have hzT : z.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hz.2
    have hzreal : (z.toNNReal : ℝ) = z := Real.coe_toNNReal z hz0
    simp_rw [abs_mul, abs_of_pos (Real.exp_pos _), ← mul_assoc]
    rw [integral_const_mul, hMom z.toNNReal hzT, hzreal]
    rw [show -d * z = -r * z + (r - d) * z by ring, Real.exp_add]
    ring
  rw [integral_congr_ae heq, integral_const_mul]

theorem gbmValue_zero {Ω : Type*} (V₀ μ σ : ℝ) (X : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    gbmValue V₀ μ σ X 0 ω = V₀ * Real.exp (σ * X 0 ω) := by
  simp [gbmValue, MathFinLib.gbmValue]

/-- **P-side reinvested-wealth martingale, constant coefficients.** With
`k = unleveredCost μ d`, the discounted reinvested-wealth process of the
constant-coefficient Brownian value is a true martingale under `P`, for the
horizon-`T` stopped process required by `discounted_price` and
the nonnegative-time DCF interface. -/
theorem gbmValue_reinvested_martingale {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ}
    [IsFilteredPreBrownian X 𝓕 P] (V₀ μ σ d : ℝ) (t : ℝ≥0) (T : ℝ≥0) :
    Martingale (fun u : ℝ≥0 =>
      (uplift (-(unleveredCost (fun _ => μ) (fun _ => d))) (t : ℝ) ((min u T : ℝ≥0) : ℝ) /
        uplift (-(fun _ : ℝ => d)) (t : ℝ) ((min u T : ℝ≥0) : ℝ)) •
        gbmValue V₀ μ σ X (min u T))
      𝓕 P := by
  have hs := (martingale_min_of_martingale
    (discountedGBM_isMartingale (X := X) (𝓕 := 𝓕) (P := P) V₀ μ σ) T).smul
      (Real.exp (μ * (t : ℝ)))
  convert hs using 1
  funext u ω
  rw [uplift_neg_cost_div intervalIntegrable_const intervalIntegrable_const,
    uplift_neg_const μ (t : ℝ) ((min u T : ℝ≥0) : ℝ)]
  simp only [Pi.smul_apply, smul_eq_mul, gbmValue, MathFinLib.gbmValue]
  set u' := (min u T : ℝ≥0)
  have h : -μ * ((u' : ℝ) - t) + ((μ - σ ^ 2 / 2) * (u' : ℝ) + σ * X u' ω) =
      μ * (t : ℝ) + (-μ * (u' : ℝ) +
        ((μ - σ ^ 2 / 2) * (u' : ℝ) + σ * X u' ω)) := by ring
  calc Real.exp (-μ * ((u' : ℝ) - t)) *
      (V₀ * Real.exp ((μ - σ ^ 2 / 2) * (u' : ℝ) + σ * X u' ω))
      = V₀ * Real.exp (-μ * ((u' : ℝ) - t) +
          ((μ - σ ^ 2 / 2) * (u' : ℝ) + σ * X u' ω)) := by
        rw [mul_left_comm, ← Real.exp_add]
    _ = V₀ * Real.exp (μ * (t : ℝ) +
          (-μ * (u' : ℝ) + ((μ - σ ^ 2 / 2) * (u' : ℝ) + σ * X u' ω))) := by
        rw [h]
    _ = Real.exp (μ * (t : ℝ)) *
          (Real.exp (-μ * (u' : ℝ)) *
            (V₀ * Real.exp ((μ - σ ^ 2 / 2) * (u' : ℝ) + σ * X u' ω))) := by
        rw [Real.exp_add, Real.exp_add]
        ring

/-- **Finite-horizon Q-side result on nonnegative times.** Set `ρ = r - d` and
tilt `P` by the constant Girsanov density with market price of risk
`(μ - ρ) / σ`. On the same probability space, filtration, and ex-dividend
value process as the P-side result, the discounted value is an EMM up to `T`,
and the reinvested wealth stopped at `T` is a true Q-martingale on `ℝ≥0`.

This statement is indexed by `ℝ≥0`, with no extension of the firm value
to negative times. -/
theorem gbmValue_reinvested_martingale_Q_nonneg
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} [SigmaFiniteFiltration P 𝓕]
    {X : ℝ≥0 → Ω → ℝ} [IsFilteredPreBrownian X 𝓕 P]
    (V₀ μ σ d r t : ℝ) (hσ : σ ≠ 0) (T : ℝ≥0) :
    let ρ := r - d
    let Q := P.withDensity fun ω ↦ ENNReal.ofReal
      (Real.exp (-((μ - ρ) / σ) * X T ω - ((μ - ρ) / σ) ^ 2 * (T : ℝ) / 2))
    IsEMM 𝓕 P
        (fun u : ℝ≥0 ↦ fun ω ↦ V₀ * Real.exp
          ((μ - ρ - σ ^ 2 / 2) * (u : ℝ) + σ * X u ω))
        T Q ∧
      Martingale
        (fun u : ℝ≥0 ↦
          (uplift (-(fun _ : ℝ ↦ r)) t ((min u T : ℝ≥0) : ℝ) /
            uplift (-(fun _ : ℝ ↦ d)) t ((min u T : ℝ≥0) : ℝ)) •
            gbmValue V₀ μ σ X (min u T))
        𝓕 Q := by
  let ρ : ℝ := r - d
  let Q : Measure Ω := P.withDensity fun ω ↦ ENNReal.ofReal
    (Real.exp (-((μ - ρ) / σ) * X T ω - ((μ - ρ) / σ) ^ 2 * (T : ℝ) / 2))
  have hEMM := bs_discounted_isEMM (P := P) (𝓕 := 𝓕) (X := X)
    V₀ ρ μ σ hσ T
  have hQ : Martingale
      (fun u : ℝ≥0 ↦ fun ω ↦ V₀ * Real.exp
        ((μ - ρ - σ ^ 2 / 2) * ((min u T : ℝ≥0) : ℝ) + σ * X (min u T) ω))
      𝓕 Q := hEMM.martingale
  refine ⟨?_, ?_⟩
  · change IsEMM 𝓕 P
      (fun u : ℝ≥0 ↦ fun ω ↦ V₀ * Real.exp
        ((μ - ρ - σ ^ 2 / 2) * (u : ℝ) + σ * X u ω))
      T Q
    exact hEMM
  ·
    have hscaled := hQ.smul (Real.exp (ρ * t))
    convert hscaled using 1
    funext u ω
    rw [uplift_neg_const r t ((min u T : ℝ≥0) : ℝ),
      uplift_neg_const d t ((min u T : ℝ≥0) : ℝ)]
    simp only [Pi.smul_apply, smul_eq_mul]
    have hratio : Real.exp (-r * (((min u T : ℝ≥0) : ℝ) - t)) /
        Real.exp (-d * (((min u T : ℝ≥0) : ℝ) - t)) =
        Real.exp (-ρ * (((min u T : ℝ≥0) : ℝ) - t)) := by
      rw [← Real.exp_sub]
      congr 1
      dsimp [ρ]
      ring
    rw [hratio]
    calc
      Real.exp (-ρ * (((min u T : ℝ≥0) : ℝ) - t)) *
          (V₀ * Real.exp ((μ - σ ^ 2 / 2) * ((min u T : ℝ≥0) : ℝ) +
            σ * X (min u T) ω))
          = V₀ * Real.exp
            (-ρ * (((min u T : ℝ≥0) : ℝ) - t) +
              ((μ - σ ^ 2 / 2) * ((min u T : ℝ≥0) : ℝ) +
              σ * X (min u T) ω)) := by
              rw [mul_left_comm, ← Real.exp_add]
      _ = V₀ * Real.exp
            (ρ * t + ((μ - ρ - σ ^ 2 / 2) * ((min u T : ℝ≥0) : ℝ) +
              σ * X (min u T) ω)) := by
              congr 2
              ring
      _ = Real.exp (ρ * t) *
            (V₀ * Real.exp ((μ - ρ - σ ^ 2 / 2) * ((min u T : ℝ≥0) : ℝ) +
              σ * X (min u T) ω)) := by
              rw [Real.exp_add]
              ring

/-- The constructed Q has the GBM absolute first moment for any signed
initial value and any date in the finite horizon. -/
theorem gbmValue_abs_moment_Q_nonneg
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} [SigmaFiniteFiltration P 𝓕]
    {X : ℝ≥0 → Ω → ℝ} [IsFilteredPreBrownian X 𝓕 P]
    (V₀ μ σ d r : ℝ) (hσ : σ ≠ 0) {T s : ℝ≥0} (hs : s ≤ T) :
    let Q := P.withDensity fun ω => ENNReal.ofReal
      (Real.exp (-((μ - (r - d)) / σ) * X T ω -
        ((μ - (r - d)) / σ) ^ 2 * (T : ℝ) / 2))
    (∫ ω, |gbmValue V₀ μ σ X s ω| ∂Q) =
      |V₀| * Real.exp ((r - d) * (s : ℝ)) := by
  let Q : Measure Ω := P.withDensity fun ω => ENNReal.ofReal
    (Real.exp (-((μ - (r - d)) / σ) * X T ω -
      ((μ - (r - d)) / σ) ^ 2 * (T : ℝ) / 2))
  have hq := gbmValue_reinvested_martingale_Q_nonneg
    (P := P) (𝓕 := 𝓕) (X := X) 1 μ σ d r 0 hσ T
  let : IsProbabilityMeasure Q := hq.1.isProb
  have hX0 : ∀ᵐ ω ∂P, X 0 ω = 0 :=
    (IsFilteredPreBrownian.toIsPreBrownianReal (X := X) (𝓕 := 𝓕)
      (P := P)).eval_zero_ae_eq_zero
  have hX0Q : ∀ᵐ ω ∂Q, X 0 ω = 0 :=
    (withDensity_absolutelyContinuous P _).ae_le hX0
  have hM : Martingale (fun u : ℝ≥0 => fun ω =>
      Real.exp (-(r - d) * ((min u T : ℝ≥0) : ℝ)) *
        gbmValue 1 μ σ X (min u T) ω) 𝓕 Q := by
    convert hq.2 using 1
    funext u ω
    rw [uplift_neg_const r 0 ((min u T : ℝ≥0) : ℝ),
      uplift_neg_const d 0 ((min u T : ℝ≥0) : ℝ)]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← Real.exp_sub]
    congr 1
    ring
  exact gbmValue_abs_moment_of_martingale V₀ μ σ (r - d) hs hX0Q hM

/-- The Girsanov-constructed Q makes the unlevered discounted gains a true
martingale provided the cumulative payout has the stated pathwise and
conditional-integrability properties. The remaining conditional-flow
identity is a separate regularity premise; this theorem does not assert a
levered gains EMM or a common EMM for two firms. -/
theorem gbmValue_discounted_gains_isEMM_Q_nonneg
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} [SigmaFiniteFiltration P 𝓕]
    {X : ℝ≥0 → Ω → ℝ} [IsFilteredPreBrownian X 𝓕 P]
    (V₀ μ σ d r : ℝ) (hσ : σ ≠ 0) (T : ℝ≥0)
    (Q : Measure Ω)
    (hQ : Q = P.withDensity fun ω => ENNReal.ofReal
      (Real.exp (-((μ - (r - d)) / σ) * X T ω -
        ((μ - (r - d)) / σ) ^ 2 * (T : ℝ) / 2)))
    (A : ℝ≥0 → Ω → ℝ)
    (hAform : ∀ u ω, A u ω = ∫ z in (0 : ℝ)..(u : ℝ),
      Real.exp (-r * z) * (d * gbmValue V₀ μ σ X z.toNNReal ω))
    (hAadapt : ∀ s ≤ T, StronglyMeasurable[𝓕 s] (A s))
    (hAint : ∀ s ≤ T, Integrable (A s) Q)
    (hQflowPath : ∀ s u, s ≤ u → u ≤ T → ∀ ω,
      IntervalIntegrable
        (fun z => Real.exp (-r * z) *
          (d * gbmValue V₀ μ σ X z.toNNReal ω)) volume (s : ℝ) (u : ℝ))
    (hQflowInt : ∀ s u, s ≤ u → u ≤ T →
      Integrable (fun ω => ∫ z in (s : ℝ)..(u : ℝ),
        Real.exp (-r * z) * (d * gbmValue V₀ μ σ X z.toNNReal ω))
        Q)
    (hQflowCond : ∀ s u, s ≤ u → u ≤ T →
      Q[(fun ω => ∫ z in (s : ℝ)..(u : ℝ),
        Real.exp (-r * z) * (d * gbmValue V₀ μ σ X z.toNNReal ω)) | 𝓕 s] =ᵐ[Q]
      fun ω => ∫ z in (s : ℝ)..(u : ℝ),
        d * (Real.exp (-d * (z - (s : ℝ))) *
          (Real.exp (-r * (s : ℝ)) * gbmValue V₀ μ σ X s ω))) :
    IsEMM 𝓕 P
      (fun u ω => Real.exp (-r * (u : ℝ)) * gbmValue V₀ μ σ X u ω + A u ω)
      T Q := by
  let ρ : ℝ := r - d
  let V : ℝ≥0 → Ω → ℝ := fun u ω => gbmValue V₀ μ σ X u ω
  have hq := gbmValue_reinvested_martingale_Q_nonneg
    (P := P) (𝓕 := 𝓕) (X := X) V₀ μ σ d r 0 hσ T
  have hEMM : IsEMM 𝓕 P
      (fun u ω => V₀ * Real.exp
        ((μ - ρ - σ ^ 2 / 2) * (u : ℝ) + σ * X u ω)) T Q := by
    rw [hQ]
    simpa [ρ] using hq.1
  have hM : Martingale
      (fun u : ℝ≥0 => fun ω =>
        Real.exp (-ρ * ((min u T : ℝ≥0) : ℝ)) * V (min u T) ω) 𝓕 Q := by
    rw [hQ]
    convert hq.2 using 1
    funext u ω
    rw [uplift_neg_const r 0 ((min u T : ℝ≥0) : ℝ),
      uplift_neg_const d 0 ((min u T : ℝ≥0) : ℝ)]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← Real.exp_sub]
    congr 1
    dsimp [ρ]
    ring
  have hVdiscounted (s : ℝ≥0) :
      (fun ω => V₀ * Real.exp
        ((μ - ρ - σ ^ 2 / 2) * (s : ℝ) + σ * X s ω)) =
      fun ω => Real.exp (-ρ * (s : ℝ)) * V s ω := by
    funext ω
    change MathFinLib.gbmValue V₀ (μ - ρ) σ (s : ℝ) (X s ω) =
      Real.exp (-ρ * (s : ℝ)) * MathFinLib.gbmValue V₀ μ σ (s : ℝ) (X s ω)
    exact (MathFinLib.exp_neg_mul_gbmValue V₀ μ ρ σ (s : ℝ) (X s ω)).symm
  have hVadapt : ∀ s ≤ T, StronglyMeasurable[𝓕 s] (V s) := by
    intro s hs
    have hdisc := hEMM.adapted hs
    rw [hVdiscounted s] at hdisc
    have heq : V s =
        (fun ω => Real.exp (ρ * (s : ℝ)) *
          (Real.exp (-ρ * (s : ℝ)) * V s ω)) := by
      funext ω
      have hexp : Real.exp (ρ * (s : ℝ)) *
          Real.exp (-ρ * (s : ℝ)) = 1 := by
        rw [← Real.exp_add, show ρ * (s : ℝ) + -ρ * (s : ℝ) = 0 by ring,
          Real.exp_zero]
      calc
        V s ω = (Real.exp (ρ * (s : ℝ)) *
            Real.exp (-ρ * (s : ℝ))) * V s ω := by rw [hexp, one_mul]
        _ = _ := by ring
    rw [heq]
    exact hdisc.const_mul _
  have hVint : ∀ s ≤ T,
      Integrable (fun ω => Real.exp (-r * (s : ℝ)) * V s ω) Q := by
    intro s hs
    have hdisc := hEMM.integrable hs
    rw [hVdiscounted s] at hdisc
    have heq :
        (fun ω => Real.exp (-r * (s : ℝ)) * V s ω) =
          fun ω => Real.exp (-d * (s : ℝ)) *
            (Real.exp (-ρ * (s : ℝ)) * V s ω) := by
      funext ω
      have hexp : Real.exp (-d * (s : ℝ)) *
          Real.exp (-ρ * (s : ℝ)) = Real.exp (-r * (s : ℝ)) := by
        rw [← Real.exp_add]
        congr 1
        dsimp [ρ]
        ring
      calc
        Real.exp (-r * (s : ℝ)) * V s ω =
            (Real.exp (-d * (s : ℝ)) *
              Real.exp (-ρ * (s : ℝ))) * V s ω := by rw [← hexp]
        _ = _ := by ring
    rw [heq]
    exact hdisc.const_mul _
  have hAincrement : ∀ s u, s ≤ u → u ≤ T →
      A u =ᵐ[Q] fun ω => A s ω +
        ∫ z in (s : ℝ)..(u : ℝ),
          Real.exp (-r * z) * (d * V z.toNNReal ω) := by
    intro s u hsu huT
    apply Filter.Eventually.of_forall
    intro ω
    change A u ω = A s ω +
      ∫ z in (s : ℝ)..(u : ℝ),
        Real.exp (-r * z) * (d * V z.toNNReal ω)
    rw [hAform u ω, hAform s ω]
    have h0s := hQflowPath 0 s bot_le (hsu.trans huT) ω
    have hsuPath := hQflowPath s u hsu huT ω
    have hsplit := intervalIntegral.integral_add_adjacent_intervals h0s hsuPath
    simpa [V] using hsplit.symm
  let : IsProbabilityMeasure Q := hEMM.isProb
  exact reinvested_martingale_discounted_gains_emm
    V A r d hEMM.toIsEquivProbMeasure hM hVadapt hVint hAadapt hAint
    hAincrement hQflowInt hQflowCond

/-- With continuous Brownian paths, payout adaptedness and integrability
follow from the model. The conditional-flow identity remains an explicit
premise. -/
theorem gbmValue_discounted_gains_isEMM_Q_of_continuous_paths
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} [SigmaFiniteFiltration P 𝓕]
    {X : ℝ≥0 → Ω → ℝ} [IsFilteredPreBrownian X 𝓕 P]
    (hXc : ∀ ω, Continuous fun t => X t ω)
    (V₀ μ σ d r : ℝ) (hσ : σ ≠ 0) (T : ℝ≥0)
    (Q : Measure Ω)
    (hQ : Q = P.withDensity fun ω => ENNReal.ofReal
      (Real.exp (-((μ - (r - d)) / σ) * X T ω -
        ((μ - (r - d)) / σ) ^ 2 * (T : ℝ) / 2)))
    (A : ℝ≥0 → Ω → ℝ)
    (hAform : ∀ u ω, A u ω = ∫ z in (0 : ℝ)..(u : ℝ),
      Real.exp (-r * z) * (d * gbmValue V₀ μ σ X z.toNNReal ω))
    (hQflowCond : ∀ s u, s ≤ u → u ≤ T →
      Q[(fun ω => ∫ z in (s : ℝ)..(u : ℝ),
        Real.exp (-r * z) * (d * gbmValue V₀ μ σ X z.toNNReal ω)) | 𝓕 s] =ᵐ[Q]
      fun ω => ∫ z in (s : ℝ)..(u : ℝ),
        d * (Real.exp (-d * (z - (s : ℝ))) *
          (Real.exp (-r * (s : ℝ)) * gbmValue V₀ μ σ X s ω))) :
    IsEMM 𝓕 P
      (fun u ω => Real.exp (-r * (u : ℝ)) * gbmValue V₀ μ σ X u ω + A u ω)
      T Q := by
  have hq := gbmValue_reinvested_martingale_Q_nonneg
    (P := P) (𝓕 := 𝓕) (X := X) 1 μ σ d r 0 hσ T
  have hQprob : IsProbabilityMeasure Q := by
    rw [hQ]
    exact hq.1.isProb
  let : IsProbabilityMeasure Q := hQprob
  have hX0 : ∀ᵐ ω ∂P, X 0 ω = 0 :=
    (IsFilteredPreBrownian.toIsPreBrownianReal (X := X) (𝓕 := 𝓕)
      (P := P)).eval_zero_ae_eq_zero
  have hX0Q : ∀ᵐ ω ∂Q, X 0 ω = 0 := by
    rw [hQ]
    exact (withDensity_absolutelyContinuous P _).ae_le hX0
  have hM : Martingale (fun u : ℝ≥0 => fun ω =>
      Real.exp (-(r - d) * ((min u T : ℝ≥0) : ℝ)) *
        gbmValue 1 μ σ X (min u T) ω) 𝓕 Q := by
    rw [hQ]
    convert hq.2 using 1
    funext u ω
    rw [uplift_neg_const r 0 ((min u T : ℝ≥0) : ℝ),
      uplift_neg_const d 0 ((min u T : ℝ≥0) : ℝ)]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← Real.exp_sub]
    congr 1
    ring
  have hXm : ∀ t, Measurable (X t) := fun t =>
    (((IsFilteredPreBrownian.stronglyAdapted (P := P)) t).mono
      (𝓕.le t)).measurable
  have hAadapt : ∀ s ≤ T, StronglyMeasurable[𝓕 s] (A s) := by
    intro s _
    have heq : A s = fun ω => ∫ z in (0 : ℝ)..(s : ℝ),
        Real.exp (-r * z) * (d * gbmValue V₀ μ σ X z.toNNReal ω) :=
      funext (hAform s)
    rw [heq]
    exact gbmValue_payments_adapted
      (IsFilteredPreBrownian.stronglyAdapted (P := P)) hXc V₀ μ σ d r s
  have hQflowPath : ∀ s u, s ≤ u → u ≤ T → ∀ ω,
      IntervalIntegrable
        (fun z => Real.exp (-r * z) *
          (d * gbmValue V₀ μ σ X z.toNNReal ω)) volume (s : ℝ) (u : ℝ) := by
    intro s u _ _ ω
    exact gbmValue_flow_path hXc V₀ μ σ d r (s : ℝ) (u : ℝ) ω
  have hQflowInt : ∀ s u, s ≤ u → u ≤ T →
      Integrable (fun ω => ∫ z in (s : ℝ)..(u : ℝ),
        Real.exp (-r * z) * (d * gbmValue V₀ μ σ X z.toNNReal ω)) Q := by
    intro s u hsu huT
    exact gbmValue_flow_integrable_of_martingale V₀ μ σ d r
      hsu huT hXm hXc hX0Q hM
  have hAint : ∀ s ≤ T, Integrable (A s) Q := by
    intro s hs
    have heq : A s = fun ω => ∫ z in (0 : ℝ)..(s : ℝ),
        Real.exp (-r * z) * (d * gbmValue V₀ μ σ X z.toNNReal ω) :=
      funext (hAform s)
    rw [heq]
    simpa only [NNReal.coe_zero] using hQflowInt 0 s bot_le hs
  exact gbmValue_discounted_gains_isEMM_Q_nonneg V₀ μ σ d r hσ T Q hQ A
    hAform hAadapt hAint hQflowPath hQflowInt hQflowCond

/-- Bridge to `discounted_price`: the existing theorem applies to the
constant-coefficient Brownian value, with the martingale premise derived. -/
theorem gbmValue_discounted_price {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ}
    [IsFilteredPreBrownian X 𝓕 P] (V₀ μ σ d : ℝ) {t s T : ℝ≥0}
    (ht : t ≤ s) (hs : s ≤ T) :
    (uplift (-(unleveredCost (fun _ => μ) (fun _ => d))) (t : ℝ) (s : ℝ)) •
        P[gbmValue V₀ μ σ X s | 𝓕 t] =ᵐ[P]
      (uplift (-(fun _ : ℝ => d)) (t : ℝ) (s : ℝ)) • gbmValue V₀ μ σ X t := by
  have hm := gbmValue_reinvested_martingale (P := P) (𝓕 := 𝓕) (X := X)
    V₀ μ σ d t T
  exact discounted_price_nnreal (M := P) (F := 𝓕) (gbmValue V₀ μ σ X)
    (fun _ => d) (unleveredCost (fun _ => μ) (fun _ => d)) ht hs hm

/-- The physical conditional mean has an explicit version at every future date. -/
theorem gbmValue_condExp {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ}
    [IsFilteredPreBrownian X 𝓕 P] (V₀ μ σ : ℝ) {t s : ℝ≥0} (ht : t ≤ s) :
    P[gbmValue V₀ μ σ X s | 𝓕 t] =ᵐ[P]
      fun ω => Real.exp (μ * ((s : ℝ) - (t : ℝ))) * gbmValue V₀ μ σ X t ω := by
  have h := gbmValue_discounted_price (P := P) (𝓕 := 𝓕) (X := X) V₀ μ σ 0 ht le_rfl
  have hk : unleveredCost (fun _ => μ) (fun _ => 0) = fun _ => μ := by
    funext u
    simp [unleveredCost]
  rw [hk, uplift_neg_const, uplift_neg_const, neg_zero, zero_mul, Real.exp_zero, one_smul,
    neg_mul, Real.exp_neg] at h
  filter_upwards [h] with ω hω
  simp only [Pi.smul_apply, smul_eq_mul] at hω
  rw [← hω, mul_inv_cancel_left₀ (Real.exp_pos _).ne']

/-- Fixed-date WACC valuation for the explicit constant-coefficient GBM.
The common gains EMM and integration regularity are retained. -/
theorem gbmValue_wacc_from_gains
    {Ω : Type*} [m : MeasurableSpace Ω]
    {P Q : Measure Ω}
    {F : Filtration ℝ≥0 m}
    {X : ℝ≥0 → Ω → ℝ} [IsFilteredPreBrownian X F P]
    (L A_U A_L : ℝ≥0 → Ω → ℝ) (V₀ μ σ d r τ l : ℝ)
    {t T : ℝ≥0} (ht : t ≤ T)
    (hQmarket :
      IsEMM F P
        (MathFinLib.DCF.Continuous.gains
          (fun s => uplift (-(fun _ : ℝ => r)) 0 (s : ℝ) • (gbmValue V₀ μ σ X) s) A_U) T Q ∧
      IsEMM F P
        (MathFinLib.DCF.Continuous.gains
          (fun s => uplift (-(fun _ : ℝ => r)) 0 (s : ℝ) • L s) A_L) T Q)
    (hA_U : ∀ s ω, A_U s ω =
      ∫ z in (0 : ℝ)..(s : ℝ),
        uplift (-(fun _ : ℝ => r)) 0 (z.toNNReal : ℝ) *
          (d * (gbmValue V₀ μ σ X) z.toNNReal ω))
    (hQvalueInt : ∀ s ≤ T, Integrable
      (fun ω => Real.exp (-r * (s : ℝ)) * (gbmValue V₀ μ σ X) s ω) Q)
    (hQflowPath : ∀ s u, s ≤ u → u ≤ T → ∀ ω,
      IntervalIntegrable
        (fun z => Real.exp (-r * z) * (d * (gbmValue V₀ μ σ X) z.toNNReal ω))
        volume (s : ℝ) (u : ℝ))
    (hVersions : HasConditionalFlowVersions F Q (gbmValue V₀ μ σ X) r d T)
    (ha : StronglyMeasurable[F t] (A_L t)) (hi : Integrable (A_L t) Q)
    (hA : ∀ s ω, A_L s ω =
      ∫ z in (0 : ℝ)..(s : ℝ),
        uplift (-(fun _ : ℝ => r)) 0 (z.toNNReal : ℝ) *
            (d * (gbmValue V₀ μ σ X) z.toNNReal ω) +
          τ * r * l *
            (uplift (-(fun _ : ℝ => r)) 0 (z.toNNReal : ℝ) *
              L z.toNNReal ω))
    (hpath : ∀ ω, IntervalIntegrable
      (fun z => uplift (-(fun _ : ℝ => r)) 0 (z.toNNReal : ℝ) *
          (d * (gbmValue V₀ μ σ X) z.toNNReal ω) +
        τ * r * l *
          (uplift (-(fun _ : ℝ => r)) 0 (z.toNNReal : ℝ) *
            L z.toNNReal ω))
      volume 0 (T : ℝ))
    (hintegrable : ∀ s ∈ Set.Icc (t : ℝ) (T : ℝ),
      Integrable (fun ω =>
        uplift (-(fun _ : ℝ => r)) 0 (s.toNNReal : ℝ) *
          L s.toNNReal ω) Q)
    (y : ℝ → Ω → ℝ)
    (hy : ∀ s ∈ Set.Icc (t : ℝ) (T : ℝ),
      y s =ᵐ[Q] Q[uplift (-(fun _ : ℝ => r)) 0 s • L s.toNNReal | F t])
    (hcy : ∀ᵐ ω ∂Q, Continuous (fun s => y s ω))
    (p : ℝ → Ω → ℝ)
    (hp : ∀ s ∈ Set.Icc (t : ℝ) (T : ℝ),
      p s =ᵐ[P] P[(gbmValue V₀ μ σ X) s.toNNReal | F t])
    (hc : ∀ᵐ ω ∂Q, Continuous (fun s => p s ω))
    (hterminal : L T =ᵐ[Q] (gbmValue V₀ μ σ X) T)
    (hf :
      let ν := volume.restrict (Set.Ioc (t : ℝ) (T : ℝ))
      Integrable (fun z : Ω × ℝ =>
        uplift (-(fun _ : ℝ => r)) 0 (z.2.toNNReal : ℝ) *
            (d * (gbmValue V₀ μ σ X) z.2.toNNReal z.1) +
          τ * r * l * (uplift (-(fun _ : ℝ => r)) 0
            (z.2.toNNReal : ℝ) * L z.2.toNNReal z.1))
        (Q.prod ν))
    :
    ∀ᵐ ω ∂Q,
      L t ω =
        (∫ s in (t : ℝ)..(T : ℝ),
          Real.exp (-((μ + d) - τ * r * l) * (s - (t : ℝ))) *
            (d * p s ω)) +
          Real.exp (-((μ + d) - τ * r * l) * ((T : ℝ) - (t : ℝ))) *
            p (T : ℝ) ω := by
  have : IsProbabilityMeasure P :=
    (IsFilteredPreBrownian.toIsPreBrownianReal (X := X) (𝓕 := F)
      (P := P)).isGaussianProcess.isProbabilityMeasure
  have hQvalueAdapt (s : ℝ≥0) (_ : s ≤ T) :
      StronglyMeasurable[F s] (gbmValue V₀ μ σ X s) := by
    have hx : Measurable[F s] (X s) :=
      (IsFilteredPreBrownian.stronglyAdapted (P := P) (X := X) (𝓕 := F) s).measurable
    apply Measurable.stronglyMeasurable
    unfold gbmValue MathFinLib.gbmValue
    fun_prop
  have h := finite_liquidation_from_gains_nnreal
    (gbmValue V₀ μ σ X) L A_U A_L μ d r τ l ht hQmarket hA_U
    hQvalueAdapt hQvalueInt hQflowPath
    hVersions
    ha hi hA hpath hintegrable y hy hcy p hp hc hterminal hf
    (gbmValue_reinvested_martingale (P := P) (𝓕 := F) (X := X) V₀ μ σ d t T)
  filter_upwards [h] with ω hω
  exact hω.2

end MathFinLib.DCF.ContinuousTCF

#print axioms MathFinLib.DCF.ContinuousTCF.uplift_neg_cost_div
#print axioms MathFinLib.DCF.ContinuousTCF.gbmValue_flow_path
#print axioms MathFinLib.DCF.ContinuousTCF.gbmValue_flow_joint
#print axioms MathFinLib.DCF.ContinuousTCF.gbmValue_payments_adapted
#print axioms MathFinLib.DCF.ContinuousTCF.gbmValue_abs_moment_of_martingale
#print axioms MathFinLib.DCF.ContinuousTCF.gbmValue_integrable_of_martingale
#print axioms MathFinLib.DCF.ContinuousTCF.gbmValue_flow_integrable_prod
#print axioms MathFinLib.DCF.ContinuousTCF.gbmValue_flow_integrable_of_martingale
#print axioms MathFinLib.DCF.ContinuousTCF.gbmValue_flow_abs_integral
#print axioms MathFinLib.DCF.ContinuousTCF.gbmValue_reinvested_martingale
#print axioms MathFinLib.DCF.ContinuousTCF.gbmValue_reinvested_martingale_Q_nonneg
#print axioms MathFinLib.DCF.ContinuousTCF.gbmValue_abs_moment_Q_nonneg
#print axioms MathFinLib.DCF.ContinuousTCF.gbmValue_discounted_gains_isEMM_Q_nonneg
#print axioms MathFinLib.DCF.ContinuousTCF.gbmValue_discounted_gains_isEMM_Q_of_continuous_paths
#print axioms MathFinLib.DCF.ContinuousTCF.gbmValue_discounted_price

#print axioms MathFinLib.DCF.ContinuousTCF.gbmValue_condExp
#print axioms MathFinLib.DCF.ContinuousTCF.gbmValue_wacc_from_gains
