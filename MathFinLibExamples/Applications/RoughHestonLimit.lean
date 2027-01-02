/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla, Raphael Coelho
-/
module

public import MathFinLib

/-!
# Does a rough Heston pricer return the Heston price when the roughness is switched off?

A desk replaces its Heston model by a rough one. The variance now solves a Volterra equation with
the fractional kernel `K(t) = t ^ (H - 1/2) / Γ(H + 1/2)`, where `0 < H < 1/2`, while the log-price
keeps its equation. Before the new code is used, it is run with `H = 1/2` and its prices are
compared with those of the old Heston code. Must the two agree, or does the Volterra equation have
solutions that the Heston equation does not have?

They must agree (`same_price`), for every contract that pays at fixed dates and reads the asset
only. With `H = 1/2` the kernel is `1`, a solution of the Volterra equation is a solution of the
Heston equation (`isRoughState_one_half_iff`), and that equation has uniqueness in law. So a
difference between the two codes on this test comes from a code, by a mistake or by its numerical
error, and not from the model.

The parameters are those of `HestonTwoDesks`: reversion at speed `2` to the variance `0.04`,
volatility of variance `0.5`, correlation `-0.7`, a rate of 3% and no dividends, the asset at 100
with the variance `0.09`.

For every `H > 0`, and so for the rough model, the kernels are square integrable and the
coefficients of the Volterra equation are path-integrable (`pathIntegrableCoeff_rough`): every
continuous adapted process has admissible integrands, and only the equation has to be checked.
At `H = 1/4`, the first-kind measure recovers a signed impulse, gives no more mass to the
second unit window than the first, and the example's variance drift at zero is `0.08` with no noise.
For a linear first-year variance history from `0.09` to `0.10`, the shifted memory term stays
between these two values and deconvolution recovers the signed drift in `[-0.12, -0.10]`.
A null-augmented Brownian filtration carries the cutoff approximations with one first-year
fourth-moment bound and one sixth-moment increment estimate proportional to `(t - s) ^ (3 / 2)`.
The first-year variance path laws are tight in uniform topology.
At cutoff `1/16`, both errors against the actual Heston variance row on nonnegative states
are at most `1/8`.
The desk also asks for the fair strike of a one-year variance swap under the rough model. The
noise has mean zero, so the mean variance solves the linear equation
`m t = 0.09 + ∫₀ᵗ K (t - s) κ (θ - m s) ds`, which has one continuous solution on the year, and the
strike is `∫₀¹ m`. It depends on `κ`, `θ`, the starting variance and `H`, and not on the volatility
of variance (`variance_swap_strike_of_solution`); the uncut variance equation has a weak
nonnegative solution with this strike for every such volatility
(`first_year_variance_swap_strike`).

## Scope

For `H < 1/2` existence is for the variance alone, and weak: nothing gives the log-price with it,
and no uniqueness of the solution is proved. The strike is proved for the solutions whose fourth
moments are bounded, and `m` is not computed in closed form or numerically.
Each desk takes the expectation under the measure for which its state solves the equation;
that the discounted asset is a martingale under it is not proved here. A payoff without a finite
mean has the value `0` on both desks.

## What the library supplies

* `MathFinLib.FilteredIto.IsVolterraSolution`: the notion of a solution of a Volterra equation, with
  coefficients that may have another kernel for each component.
* `MathFinLib.FilteredIto.PathIntegrableCoeff.of_kernels`: square-integrable kernels, one for each
  component, give path-integrable coefficients.
* `MathFinLib.FilteredIto.isVolterraSolution_const_iff`: without the first time in the coefficients
  its solutions are those of the stochastic differential equation.
* `MathFinLib.Heston.price_eq_of_solvesSDE`: a contract that pays at fixed dates has one price in
  two markets whose assets follow the Heston equation with the same parameters and the same start.
* `MathFinLib.Heston.exists_isVolterraSolution_roughVariance`: weak existence of a nonnegative
  rough variance for `0 < H < 1/2`.
* `MathFinLib.FilteredIto.IsVolterraSolution.mean_roughVariance_volterra`: the linear Volterra
  equation for the mean variance.
* `MathFinLib.Volterra.exists_volterra`, `MathFinLib.Volterra.eq_of_volterra`: that equation has
  one continuous solution.

## References

* [S. Heston, *A closed-form solution for options with stochastic volatility*][Heston1993]
* [E. Abi Jaber, M. Larsson and S. Pulido, *Affine Volterra processes*][AbiJaberLarssonPulido2019],
  Section 7
-/

@[expose] public section

noncomputable section

namespace MathFinLib.Examples.RoughHestonLimit

open MeasureTheory ProbabilityTheory MathFinLib.Contracts MathFinLib.Heston
open MathFinLib.FilteredIto
open MathFinLib.ItoIntegralL2 (timeMeasure timeMeasure_Ioc)
open MathFinLib.ItoLocalMartingale (nullAugmentation)
open scoped NNReal ENNReal

/-- The parameters of the test. -/
def params : Parameters where
  kappa := 2
  theta := 0.04
  xi := 0.5
  rho := -0.7
  r := 0.03
  q := 0

section Kernel

variable {H : ℝ}

/-- **The rough coefficients are admissible** for `H > 0`: for each `t ≤ T` the coefficients of the
Volterra equation read at `t` are path-integrable on `[0, t]`. -/
theorem pathIntegrableCoeff_rough (hH : 0 < H) {t T : ℝ≥0} (ht : t ≤ T) :
    PathIntegrableCoeff (fun s x i ↦ roughHestonKernel H (t - s) i * hestonDrift params x i)
      (fun s x i j ↦ roughHestonKernel H (t - s) i * hestonDiffusion params x i j) t := by
  have hbd (R : ℝ≥0) : ∃ C : ℝ, ∀ t ≤ T, ∀ x : Fin 2 → ℝ, ‖x‖ ≤ R →
      ‖hestonDrift params x‖ ≤ C ∧ ‖hestonDiffusion params x‖ ≤ C := by
    obtain ⟨C₁, h1⟩ := (isCompact_closedBall (0 : Fin 2 → ℝ) R).exists_bound_of_continuousOn
      (continuous_hestonDrift params).continuousOn
    obtain ⟨C₂, h2⟩ := (isCompact_closedBall (0 : Fin 2 → ℝ) R).exists_bound_of_continuousOn
      (continuous_hestonDiffusion params).continuousOn
    refine ⟨max C₁ C₂, fun _ _ x hx ↦ ?_⟩
    have hx' : x ∈ Metric.closedBall (0 : Fin 2 → ℝ) R := mem_closedBall_zero_iff.2 hx
    exact ⟨(h1 x hx').trans (le_max_left _ _), (h2 x hx').trans (le_max_right _ _)⟩
  exact .of_kernels (b := fun _ ↦ hestonDrift params) (σ := fun _ ↦ hestonDiffusion params)
    (measurable_roughHestonKernel H) (roughHestonKernel_integrableOn_sq hH T)
    ((continuous_hestonDrift params).measurable.comp measurable_snd)
    ((continuous_hestonDiffusion params).measurable.comp measurable_snd) hbd ht

/-- The variance response to a signed impulse `v` is `v * K_H`. At any positive observation
date, convolution with the complementary kernel recovers `v`, even though the response
itself changes with the observation date. No stochastic variance process is assumed. -/
theorem variance_impulse_size_from_deconvolution (hH : 0 < H) (hH₂ : H < 1 / 2)
    {t : ℝ≥0} (ht : 0 < t) (v : ℝ) :
    (∫ s in Set.Ioc 0 t, fractionalKernel (1 / 2 - H) (t - s) *
      (v * roughVarianceKernel H s) ∂timeMeasure) = v := by
  calc
    _ = v * ∫ s in Set.Ioc 0 t, fractionalKernel (1 / 2 - H) (t - s) *
        roughVarianceKernel H s ∂timeMeasure := by
      simp only [← integral_const_mul, mul_left_comm]
    _ = v := by rw [(roughVarianceKernel_resolvent hH hH₂ ht).2, mul_one]

/-- At `H = 1/4` the model's variance drift at zero is `0.08` and its noise vanishes there.
The locally finite first-kind measure recovers a signed impulse exactly and has no greater
mass in the second year than in the first. These checks do not assert stochastic existence. -/
theorem rough_variance_boundary_and_impulse (x v : ℝ) :
    hestonDrift params ![x, 0] 1 = 0.08 ∧ (∀ j, hestonDiffusion params ![x, 0] 1 j = 0) ∧
      ∃ L : Measure ℝ≥0, L (Set.Icc 1 2) ≤ L (Set.Icc 0 1) ∧ L (Set.Icc 0 1) < ∞ ∧
        (∫ s in Set.Icc 0 1, v * roughVarianceKernel (1 / 4) (1 - s) ∂L) = v := by
  obtain ⟨_, _, _, _, L, hpoints, hfinite, hwindow, hconvolution⟩ :=
    roughVarianceKernel_has_boundary_resolvent (H := 1 / 4) (by norm_num) (by norm_num)
  refine ⟨?_, fun _ ↦ ?_, L, ?_, hfinite 1, ?_⟩
  · norm_num [hestonDrift, params]
  · simp [hestonDiffusion]
  · have hs := hwindow 1 (show (0 : ℝ≥0) ≤ 1 from zero_le)
    norm_num at hs
    exact hs
  · let := hpoints
    rw [Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := L)).symm, integral_const_mul,
      (hconvolution 1 zero_lt_one).2, mul_one]

/-- For a first-year path increasing from `0.09` to `0.10`, the Heston variance drift is
negative. Applying the resolvent to the rough convolution recovers the unweighted signed
drift, whose first-year value lies between `-0.12` and `-0.10`. -/
theorem recover_first_year_variance_drift :
    let b (s : ℝ≥0) := hestonDrift params (fun _ ↦ 0.09 + 0.01 * (s : ℝ)) 1
    let L := fractionalResolventMeasure (3 / 4)
    let recovered := ∫ u in Set.Ioc (0 : ℝ≥0) 1,
      (∫ s in Set.Ioc 0 (1 - u), roughVarianceKernel (1 / 4) (1 - u - s) * b s ∂timeMeasure) ∂L
    (-0.12 : ℝ) ≤ recovered ∧ recovered ≤ -0.10 := by
  intro b L recovered
  have hb (s : ℝ≥0) : b s = -0.10 - 0.02 * (s : ℝ) := by
    norm_num [b, hestonDrift, params]
    ring
  have hbc : Continuous b := by
    rw [show b = (fun s : ℝ≥0 ↦ -0.10 - 0.02 * (s : ℝ)) from funext hb]
    exact continuous_const.sub (continuous_const.mul continuous_subtype_val)
  have hi : IntegrableOn b (Set.Ioc (0 : ℝ≥0) 1) timeMeasure :=
    (hbc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  have he : recovered = ∫ s in Set.Ioc (0 : ℝ≥0) 1, b s ∂timeMeasure := by
    dsimp only [recovered, L, roughVarianceKernel]
    rw [show (1 / 4 : ℝ) + 1 / 2 = 3 / 4 by norm_num]
    exact integral_fractionalResolvent_drift_convolution (α := 3 / 4)
      (by norm_num) (by norm_num) hbc.measurable hi
  have hm : timeMeasure (Set.Ioc (0 : ℝ≥0) 1) = 1 := by rw [timeMeasure_Ioc]; norm_num
  have hconst (r : ℝ) : ∫ _ in Set.Ioc (0 : ℝ≥0) 1, r ∂timeMeasure = r := by
    rw [setIntegral_const, measureReal_def, hm, ENNReal.toReal_one, one_smul]
  have hci (r : ℝ) : IntegrableOn (fun _ ↦ r) (Set.Ioc (0 : ℝ≥0) 1) timeMeasure :=
    integrableOn_const (by rw [hm]; exact ENNReal.one_ne_top) eNorm_ne_top
  rw [he, ← hconst (-0.12), ← hconst (-0.10)]
  constructor
  · refine setIntegral_mono_on (hci _) hi measurableSet_Ioc fun s hs ↦ ?_
    rw [hb]
    have hu : (s : ℝ) ≤ 1 := by exact_mod_cast hs.2
    linarith only [hu]
  · refine setIntegral_mono_on hi (hci _) measurableSet_Ioc fun s _ ↦ ?_
    rw [hb]
    have hl : 0 ≤ (s : ℝ) := s.2
    linarith only [hl]

/-- A first-year variance history increasing from `0.09` to `0.10` gives a shifted-memory past
term within that range. This includes the initial value with weight `1 - q(1)` and the history
with Stieltjes mass `q(1)`; it does not include the future noise. -/
theorem rough_memory_first_year_bounds :
    let w := fractionalShiftedMemoryStieltjes (α := 3 / 4) (by norm_num) (by norm_num)
      (h := 1 / 4) (by norm_num)
    let past := (1 - w 1) * 0.09 + ∫ s in Set.Ioc 0 1,
      (0.09 + 0.01 * ((1 - s : ℝ≥0) : ℝ)) ∂w.measure
    0.09 ≤ past ∧ past ≤ 0.10 := by
  intro w past
  let x (s : ℝ≥0) : ℝ := 0.09 + 0.01 * (s : ℝ)
  have hα : 0 < (3 / 4 : ℝ) := by norm_num
  have hα₁ : (3 / 4 : ℝ) < 1 := by norm_num
  have hh : 0 < (1 / 4 : ℝ≥0) := by norm_num
  have h0 : w 0 = 0 := fractionalShiftedMemoryWeight_zero _ _
  have hq : w 1 ∈ Set.Icc 0 1 := fractionalShiftedMemoryWeight_mem_Icc hα hα₁ hh 1
  have hm : w.measure (Set.Ioc 0 1) = ENNReal.ofReal (w 1) := by
    rw [w.measure_Ioc, h0, sub_zero]
  have hconst (r : ℝ) : ∫ _ in Set.Ioc 0 1, r ∂w.measure = w 1 * r := by
    rw [setIntegral_const, measureReal_def, hm, ENNReal.toReal_ofReal hq.1, smul_eq_mul]
  have hci (r : ℝ) : IntegrableOn (fun _ ↦ r) (Set.Ioc 0 1) w.measure := by
    refine integrableOn_const ?_ eNorm_ne_top
    rw [hm]
    exact ENNReal.ofReal_ne_top
  have hx : Continuous x := by
    unfold x
    exact continuous_const.add (continuous_const.mul continuous_subtype_val)
  have hi : IntegrableOn (fun s ↦ x (1 - s)) (Set.Ioc 0 1) w.measure :=
    (fractionalShiftedMemory_past_nonneg hα hα₁ hh (t := 1) hx.continuousOn
      (fun s _ ↦ by dsimp [x]; positivity)).1
  have hlow := setIntegral_mono_on (hci 0.09) hi measurableSet_Ioc fun s _ ↦
    (le_add_of_nonneg_right (by positivity : 0 ≤ (0.01 : ℝ) * ((1 - s : ℝ≥0) : ℝ)))
  have hhigh := setIntegral_mono_on hi (hci 0.10) measurableSet_Ioc fun s _ ↦ by
    have hs : ((1 - s : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast (tsub_le_self : 1 - s ≤ 1)
    dsimp [x]
    linarith only [hs]
  rw [hconst] at hlow hhigh
  change 0.09 ≤ (1 - w 1) * 0.09 + (∫ s in Set.Ioc 0 1, x (1 - s) ∂w.measure) ∧
    (1 - w 1) * 0.09 + (∫ s in Set.Ioc 0 1, x (1 - s) ∂w.measure) ≤ 0.10
  constructor
  · linarith only [hlow]
  · have h := mul_le_mul_of_nonneg_left (by norm_num : (0.09 : ℝ) ≤ 0.10)
      (sub_nonneg.mpr hq.2)
    linarith only [h, hhigh]

/-- In the first year the same cutoff solutions share a fourth-moment bound at deterministic times
and a sixth-moment bound on increments with exponent `3/2 > 1`. Neither bound is for a path
maximum. -/
theorem uniform_cutoff_variance_desk_with_increments :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (Q : Measure Ω) (_ : IsProbabilityMeasure Q)
      (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (B : Unit → ℝ≥0 → Ω → ℝ)
      (hB : IsBrownianFamily B 𝓕 Q) (V : {δ : ℝ // 0 < δ} → ℝ≥0 → Ω → Unit → ℝ),
        (∀ δ T, IsVolterraSolution hB
          (convCoeff (roughVarianceKernel (1 / 4))
            (fun _ v _ ↦ roughVarianceDriftApprox params.kappa params.theta δ.1 (v ())))
          (convCoeff (roughVarianceKernel (1 / 4))
            (fun _ v _ _ ↦ roughVarianceDiffusionApprox params.xi δ.1 (v ())))
          T (fun _ _ _ ↦ 0.09) (V δ)) ∧
        (∀ δ, ∀ᵐ ω ∂Q, V δ 0 ω () = 0.09) ∧
        (∃ M : ℝ≥0∞, M ≠ ∞ ∧ ∀ δ t, t ≤ 1 → ∫⁻ ω, ‖V δ t ω ()‖ₑ ^ (4 : ℝ) ∂Q ≤ M) ∧
        1 < (3 / 2 : ℝ) ∧
        ∃ C : ℝ≥0, ∀ δ s t, s ≤ t → t ≤ 1 →
          ∫⁻ ω, ‖V δ t ω () - V δ s ω ()‖ₑ ^ (6 : ℝ) ∂Q
            ≤ C * ((t - s : ℝ≥0) : ℝ≥0∞) ^ (3 / 2 : ℝ) := by
  obtain ⟨Ω, _, Q, _, 𝓕, B, hB, hBc, -⟩ := exists_isBrownianFamily Unit
  obtain ⟨V, hV, hstart, hmoment⟩ :=
    exists_roughVarianceApprox_family hB.nullAugmentation hBc le_sup_right
      (H := 1 / 4) (by norm_num) (by norm_num) params.kappa params.theta params.xi 0.09
  obtain ⟨M, hMfin, hM⟩ := hmoment 6 (by norm_num) 1
  obtain ⟨C, hC⟩ := roughVarianceApprox_family_increment_bound hB.nullAugmentation hBc
    (H := 1 / 4) (by norm_num) (by norm_num) params.kappa params.theta params.xi 0.09
    (p := 6) (by norm_num) (fun δ ↦ hV δ 1) hMfin hM
  refine ⟨Ω, _, Q, inferInstance, nullAugmentation 𝓕 Q, B, hB.nullAugmentation, V, hV, hstart,
    hmoment 4 (by norm_num) 1, by norm_num, C, fun δ s t hst ht ↦ ?_⟩
  simpa only [show (2 : ℝ) * (1 / 4) * (6 / 2) = 3 / 2 by norm_num] using hC δ s t hst ht

/-- All cutoffs of the desk variance share a fourth-moment bound at deterministic times in the
first year on the same Brownian filtration. The bound is not a fourth moment of the path maximum. -/
theorem uniform_cutoff_variance_desk :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (Q : Measure Ω) (_ : IsProbabilityMeasure Q)
      (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (B : Unit → ℝ≥0 → Ω → ℝ)
      (hB : IsBrownianFamily B 𝓕 Q) (V : {δ : ℝ // 0 < δ} → ℝ≥0 → Ω → Unit → ℝ),
        (∀ δ T, IsVolterraSolution hB
          (convCoeff (roughVarianceKernel (1 / 4))
            (fun _ v _ ↦ roughVarianceDriftApprox params.kappa params.theta δ.1 (v ())))
          (convCoeff (roughVarianceKernel (1 / 4))
            (fun _ v _ _ ↦ roughVarianceDiffusionApprox params.xi δ.1 (v ())))
          T (fun _ _ _ ↦ 0.09) (V δ)) ∧
        (∀ δ, ∀ᵐ ω ∂Q, V δ 0 ω () = 0.09) ∧
        ∃ M : ℝ≥0∞, M ≠ ∞ ∧ ∀ δ t, t ≤ 1 → ∫⁻ ω, ‖V δ t ω ()‖ₑ ^ (4 : ℝ) ∂Q ≤ M := by
  obtain ⟨Ω, _, Q, _, 𝓕, B, hB, V, hV, hstart, hmoment, -⟩ :=
    uniform_cutoff_variance_desk_with_increments
  exact ⟨Ω, _, Q, inferInstance, 𝓕, B, hB, V, hV, hstart, hmoment⟩

/-- The first-year cutoff laws are tight in the space of continuous variance paths with the
uniform topology. The random paths in the laws are exactly the restrictions of the cutoff
solutions, not separate modifications. No limiting law is identified. -/
theorem tight_cutoff_variance_desk :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (Q : Measure Ω) (_ : IsProbabilityMeasure Q)
      (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (B : Unit → ℝ≥0 → Ω → ℝ)
      (hB : IsBrownianFamily B 𝓕 Q) (V : {δ : ℝ // 0 < δ} → ℝ≥0 → Ω → Unit → ℝ)
      (U : {δ : ℝ // 0 < δ} → Ω → C(Set.Icc (0 : ℝ≥0) 1, ℝ)),
        (∀ δ T, IsVolterraSolution hB
          (convCoeff (roughVarianceKernel (1 / 4))
            (fun _ v _ ↦ roughVarianceDriftApprox params.kappa params.theta δ.1 (v ())))
          (convCoeff (roughVarianceKernel (1 / 4))
            (fun _ v _ _ ↦ roughVarianceDiffusionApprox params.xi δ.1 (v ())))
          T (fun _ _ _ ↦ 0.09) (V δ)) ∧
        (∀ δ ω t, U δ ω t = V δ t.1 ω ()) ∧ IsTightMeasureSet (Set.range fun δ ↦ Q.map (U δ)) := by
  obtain ⟨Ω, _, Q, _, 𝓕, B, hB, hBc, -⟩ := exists_isBrownianFamily Unit
  obtain ⟨V, hV, -, hmoment⟩ :=
    exists_roughVarianceApprox_family hB.nullAugmentation hBc le_sup_right
      (H := 1 / 4) (by norm_num) (by norm_num) params.kappa params.theta params.xi 0.09
  obtain ⟨M, hMfin, hM⟩ := hmoment (2 / (1 / 4)) (by norm_num) 1
  obtain ⟨U, hU, htight⟩ := roughVarianceApprox_family_tight hB.nullAugmentation hBc
    (H := 1 / 4) (by norm_num) (by norm_num) params.kappa params.theta params.xi 0.09
    (fun δ ↦ hV δ 1) hMfin hM
  exact ⟨Ω, _, Q, inferInstance, nullAugmentation 𝓕 Q, B, hB.nullAugmentation, V, U, hV, hU, htight⟩

/-- The example has a stochastic rough variance approximation at `H = 1/4` and cutoff `1/16`,
starting at `0.09`. On nonnegative variance states both errors against the actual Heston
variance row are at most `1/8`. The approximate path is not asserted to be nonnegative. -/
theorem cutoff_variance_desk :
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (Q : Measure Ω) (_ : IsProbabilityMeasure Q)
      (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (B : Unit → ℝ≥0 → Ω → ℝ)
      (hB : IsBrownianFamily B 𝓕 Q) (V : ℝ≥0 → Ω → Unit → ℝ),
        (∀ T, IsVolterraSolution hB
          (convCoeff (roughVarianceKernel (1 / 4))
            (fun _ v _ ↦ roughVarianceDriftApprox params.kappa params.theta (1 / 16) (v ())))
          (convCoeff (roughVarianceKernel (1 / 4))
            (fun _ v _ _ ↦ roughVarianceDiffusionApprox params.xi (1 / 16) (v ())))
          T (fun _ _ _ ↦ 0.09) V) ∧ ∀ᵐ ω ∂Q, V 0 ω () = 0.09) ∧
    ∀ z : Fin 2 → ℝ, 0 ≤ z 1 →
      |roughVarianceDriftApprox params.kappa params.theta (1 / 16) (z 1) -
        hestonDrift params z 1| ≤ 1 / 8 ∧
      |roughVarianceDiffusionApprox params.xi (1 / 16) (z 1) -
        hestonDiffusion params z 1 0| ≤ 1 / 8 := by
  constructor
  · obtain ⟨Ω, _, Q, _, 𝓕, B, hB, V, hV, hstart, -⟩ := uniform_cutoff_variance_desk
    let δ : {δ : ℝ // 0 < δ} := ⟨1 / 16, by norm_num⟩
    exact ⟨Ω, _, Q, inferInstance, 𝓕, B, hB, V δ, hV δ, hstart δ⟩
  · intro z hz
    have hs : Real.sqrt (1 / 16 : ℝ) = 1 / 4 := by
      rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hb : |params.kappa| * (1 / 16) = (1 / 8 : ℝ) := by norm_num [params]
    have hσ : |params.xi| * Real.sqrt (1 / 16) = (1 / 8 : ℝ) := by
      rw [hs]
      norm_num [params]
    simpa only [hb, hσ] using
      roughVarianceApprox_error_heston (δ := 1 / 16) params z (by norm_num) hz

end Kernel

section Limit

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 2 → ℝ≥0 → Ω → ℝ} {hB : IsBrownianFamily B ℱ Q}
  {Z : Ω → C(ℝ≥0, Fin 2 → ℝ)}

/-- **With `H = 1/2` the rough model is the Heston model**: the states are the solutions of the
Heston equation from the same start. -/
theorem isRoughState_one_half_iff (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) :
    (∀ T, IsRoughHestonState (1 / 2) params hB T (Real.log 100) 0.09 (fun t ω ↦ Z ω t)) ↔
      SolvesSDE hB (fun _ ↦ hestonDrift params) (fun _ ↦ hestonDiffusion params) Z ∧
        ∀ᵐ ω ∂Q, Z ω 0 = ![Real.log 100, 0.09] := by
  simp only [IsRoughHestonState, roughHestonKernel_one_half, Pi.one_apply, one_mul]
  rw [← forall_isSDESolution_iff hBc]
  exact forall_congr' fun T ↦ isVolterraSolution_const_iff hBc

end Limit

/-- **The test of the desk.** The rough code with `H = 1/2` and the Heston code give one price to
every contract that pays at fixed dates and reads the asset only. -/
theorem same_price {Ω Ω' : Type*} [mΩ : MeasurableSpace Ω] [mΩ' : MeasurableSpace Ω']
    {Q : Measure Ω} [IsProbabilityMeasure Q] {Q' : Measure Ω'} [IsProbabilityMeasure Q']
    {ℱ : Filtration ℝ≥0 mΩ} {ℱ' : Filtration ℝ≥0 mΩ'} {B : Fin 2 → ℝ≥0 → Ω → ℝ}
    {B' : Fin 2 → ℝ≥0 → Ω' → ℝ} {hB : IsBrownianFamily B ℱ Q} {hB' : IsBrownianFamily B' ℱ' Q'}
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hBc' : ∀ j ω, Continuous fun t ↦ B' j t ω)
    {Z : Ω → C(ℝ≥0, Fin 2 → ℝ)} {Z' : Ω' → C(ℝ≥0, Fin 2 → ℝ)}
    (hZ : ∀ T, IsRoughHestonState (1 / 2) params hB T (Real.log 100) 0.09 (fun t ω ↦ Z ω t))
    (hZ' : SolvesSDE hB' (fun _ ↦ hestonDrift params) (fun _ ↦ hestonDiffusion params) Z')
    (hZ0 : ∀ᵐ ω ∂Q', Z' ω 0 = ![Real.log 100, 0.09])
    {M : Market Unit Ω} {M' : Market Unit Ω'} (hN : M.IsMoneyMarket 0.03)
    (hN' : M'.IsMoneyMarket 0.03) (hS : ∀ t, M.asset () t =ᵐ[Q] fun ω ↦ Real.exp (Z ω t 0))
    (hS' : ∀ t, M'.asset () t =ᵐ[Q'] fun ω ↦ Real.exp (Z' ω t 0)) {c : Contract Unit}
    (hc : c.FixedDated) : M.price Q c = M'.price Q' c :=
  have h := (isRoughState_one_half_iff hBc).1 hZ
  price_eq_of_solvesSDE params hBc hBc' h.1 h.2 hZ' hZ0 hN hN' hS hS' hc

/-- **The strike of the one-year variance swap does not contain the volatility of variance.** Take
any solution on `[0, 1]` of the rough variance equation at `H = 1/4` with the desk's `κ`, `θ` and
starting variance, any volatility of variance `ξ` and fourth moments bounded by one finite number,
and any continuous `m` solving `m t = 0.09 + ∫₀ᵗ K (t - s) κ (θ - m s) ds`. Then `E[V t] = m t`
for `t ≤ 1`, and the integrated variance over the year has expectation `∫₀¹ m`. -/
theorem variance_swap_strike_of_solution {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {B : Unit → ℝ≥0 → Ω → ℝ}
    {hB : IsBrownianFamily B ℱ Q} (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) {ξ : ℝ}
    {V : ℝ≥0 → Ω → Unit → ℝ}
    (hV : IsVolterraSolution hB
      (convCoeff (roughVarianceKernel (1 / 4))
        (fun _ v _ ↦ params.kappa * (params.theta - v ())))
      (convCoeff (roughVarianceKernel (1 / 4)) (fun _ v _ _ ↦ ξ * Real.sqrt (v ())))
      1 (fun _ _ _ ↦ 0.09) V)
    {C : ℝ≥0∞} (hC : C ≠ ∞) (hmom : ∀ t, ∫⁻ ω, ‖V t ω ()‖ₑ ^ (4 : ℝ) ∂Q ≤ C)
    {m : ℝ≥0 → ℝ} (hm : Continuous m)
    (heq : ∀ t, m t = 0.09 + ∫ s in Set.Ioc 0 t,
      roughVarianceKernel (1 / 4) (t - s) * (params.kappa * (params.theta - m s)) ∂timeMeasure) :
    (∀ t ≤ 1, (∫ ω, V t ω () ∂Q) = m t) ∧
      Integrable (fun ω ↦ ∫ t in Set.Ioc 0 1, V t ω () ∂timeMeasure) Q ∧
      (∫ ω, ∫ t in Set.Ioc 0 1, V t ω () ∂timeMeasure ∂Q) =
        ∫ t in Set.Ioc 0 1, m t ∂timeMeasure := by
  have hVc (ω : Ω) : Continuous fun t ↦ V t ω () := (continuous_apply ()).comp (hV.continuous ω)
  have hVm (t : ℝ≥0) : Measurable fun ω ↦ V t ω () :=
    (measurable_pi_apply ()).comp ((hV.adapted t).mono (ℱ.le t)).measurable
  have hC' : C ^ (1 / 4 : ℝ) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hC
  have h4 (t : ℝ≥0) : eLpNorm (fun ω ↦ V t ω ()) 4 Q ≤ C ^ (1 / 4 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      (hVm t).aestronglyMeasurable]
    exact ENNReal.rpow_le_rpow (hmom t) (by norm_num)
  have h1 (t : ℝ≥0) : MemLp (fun ω ↦ V t ω ()) 1 Q :=
    MemLp.mono_exponent (q := 4) ((h4 t).trans_lt hC'.lt_top) (by norm_num)
  have hi (t : ℝ≥0) : Integrable (fun ω ↦ V t ω ()) Q := memLp_one_iff_integrable.1 (h1 t)
  have hb (t : ℝ≥0) : (∫ ω, ‖V t ω ()‖ ∂Q) ≤ (C ^ (1 / 4 : ℝ)).toReal := by
    rw [integral_norm_eq_lintegral_eNorm (hVm t).aestronglyMeasurable,
      ← eLpNorm_one_eq_lintegral_eNorm (hVm t).aestronglyMeasurable]
    exact ENNReal.toReal_mono hC'
      ((eLpNorm_le_eLpNorm_of_exponent_le (p := 1) (q := 4) (by norm_num)).trans (h4 t))
  have hc : Continuous fun t ↦ ∫ ω, V t ω () ∂Q :=
    (continuous_integral.comp (continuous_toLp_of_eLpNorm_le (p := 1) (q := 4)
      ENNReal.one_ne_top (by norm_num) hVc hC' h4 h1)).congr
      fun t ↦ integral_congr_ae (h1 t).coeFn_toLp
  have he : ∀ t ≤ 1, (∫ ω, V t ω () ∂Q) = m t :=
    Volterra.eq_of_volterra (k := roughVarianceKernel (1 / 4)) (p := fun _ ↦ 0.09)
      (g := fun _ v ↦ params.kappa * (params.theta - v)) (K := |params.kappa|)
      (measurable_fractionalKernel _) (integrableOn_fractionalKernel (by norm_num))
      (by fun_prop)
      (abs_nonneg _) (fun _ _ a b ↦ by
        rw [show params.kappa * (params.theta - a) - params.kappa * (params.theta - b) =
          params.kappa * (b - a) by ring, abs_mul, abs_sub_comm b a])
      hc hm (fun t ht ↦ hV.mean_roughVariance_volterra hBc (by norm_num) (fun s _ ↦ hi s)
        ⟨_, fun s _ ↦ hb s⟩ ht) (fun t _ ↦ heq t)
  have hj : Integrable (Function.uncurry fun t ω ↦ V t ω ())
      ((timeMeasure.restrict (Set.Ioc 0 1)).prod Q) := by
    have : IsFiniteMeasure (timeMeasure.restrict (Set.Ioc (0 : ℝ≥0) 1)) := ⟨by
      rw [Measure.restrict_apply_univ, timeMeasure_Ioc]
      exact ENNReal.ofReal_lt_top⟩
    have hJm := (measurable_uncurry_of_continuous_of_measurable hVc hVm).aestronglyMeasurable
      (μ := (timeMeasure.restrict (Set.Ioc 0 1)).prod Q)
    refine (integrable_prod_iff hJm).2 ⟨ae_of_all _ hi,
      .of_bound hJm.norm.integral_prod_right' (C ^ (1 / 4 : ℝ)).toReal (ae_of_all _ fun t ↦ ?_)⟩
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    exact hb t
  refine ⟨he, hj.integral_prod_right, ?_⟩
  exact (integral_integral_swap hj).symm.trans
    (setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ he t ht.2)

/-- **The desk's first-year variance swap.** There is one continuous `m`, solving the linear
equation `m t = 0.09 + ∫₀ᵗ K (t - s) κ (θ - m s) ds` at `H = 1/4`, such that for every volatility
of variance `ξ` the equation has a weak nonnegative solution whose integrated variance over the
first year has expectation `∫₀¹ m`. By `variance_swap_strike_of_solution` the same number is the
strike for every solution with bounded fourth moments. -/
theorem first_year_variance_swap_strike :
    ∃ m : ℝ≥0 → ℝ, Continuous m ∧
      (∀ t, m t = 0.09 + ∫ s in Set.Ioc 0 t,
        roughVarianceKernel (1 / 4) (t - s) * (params.kappa * (params.theta - m s))
          ∂timeMeasure) ∧
      ∀ ξ : ℝ, ∃ (Ω : Type) (_ : MeasurableSpace Ω) (Q : Measure Ω) (_ : IsProbabilityMeasure Q)
        (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (B : Unit → ℝ≥0 → Ω → ℝ)
        (hB : IsBrownianFamily B ℱ Q) (V : ℝ≥0 → Ω → Unit → ℝ),
        IsVolterraSolution hB
          (convCoeff (roughVarianceKernel (1 / 4))
            (fun _ v _ ↦ params.kappa * (params.theta - v ())))
          (convCoeff (roughVarianceKernel (1 / 4)) (fun _ v _ _ ↦ ξ * Real.sqrt (v ())))
          1 (fun _ _ _ ↦ 0.09) V ∧
        (∀ᵐ ω ∂Q, ∀ t, 0 ≤ V t ω ()) ∧
        (∫ ω, ∫ t in Set.Ioc 0 1, V t ω () ∂timeMeasure ∂Q) =
          ∫ t in Set.Ioc 0 1, m t ∂timeMeasure := by
  obtain ⟨m, hm, heq, -⟩ := Volterra.exists_volterra (k := roughVarianceKernel (1 / 4))
    (p := fun _ ↦ 0.09) (g := fun _ v ↦ params.kappa * (params.theta - v))
    (measurable_fractionalKernel _) (integrableOn_fractionalKernel (by norm_num))
    continuous_const (by fun_prop) fun _ ↦ ⟨|params.kappa|, abs_nonneg _, fun _ _ a b ↦ by
      rw [show params.kappa * (params.theta - a) - params.kappa * (params.theta - b) =
        params.kappa * (b - a) by ring, abs_mul, abs_sub_comm b a]⟩
  refine ⟨m, hm, heq, fun ξ ↦ ?_⟩
  obtain ⟨Ω, _, Q, _, ℱ, B, hB, V, hBc, hV, hpos, C, hC, hmom⟩ :=
    exists_isVolterraSolution_roughVariance (H := 1 / 4) (by norm_num) (by norm_num)
      params.kappa params.theta ξ 0.09 (by norm_num)
      (mul_nonneg (by norm_num [params]) (by norm_num [params])) 1
  exact ⟨Ω, _, Q, inferInstance, ℱ, B, hB, V, hV, hpos.mono fun _ h ↦ h.1,
    (variance_swap_strike_of_solution hBc hV hC hmom hm heq).2.2⟩

end MathFinLib.Examples.RoughHestonLimit
