/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, Yang Ye
-/
module

public import MathFinLib.Probability.Brownian.Ito.Filtered.ItoDriftless
public import MathFinLib.Probability.Brownian.SDE.ItoSubmartingale
public import MathFinLib.Probability.Brownian.SDE.ScalarSolution
public import MathFinLib.Probability.Martingales.ChangeOfMeasure

/-!
# The linear equation and geometric Brownian motion

The equation `dX = X (a dt + ∑ⱼ σⱼ dBʲ)`, whose coefficients `a` and `σⱼ` are processes, has the
solution

`X_t = X_0 exp(∫₀ᵗ (a - ½ ∑ⱼ σⱼ²) ds + ∑ⱼ ∫₀ᵗ σⱼ dBʲ)`

and no other one. The exponent enters as a process `L` with that differential, so no integral has to
be named. Existence is Itô's formula for the exponential. For uniqueness, `X e^{-L}` has no drift
and no noise, so it does not move; this asks nothing of the size of `X` or of the coefficients.

For predictable coefficients integrable along paths the solution exists. With `a = 0` it is the
initial value times a positive martingale, if `∫ σ dB` has bounded mean oscillation.

With constant coefficients the solution is geometric Brownian motion, the price of a stock in the
Black–Scholes model.

## Main results

* `HasItoDifferential.ae_forall_eq_zero`: a process without drift and noise does not move.
* `HasItoDifferential.mul_exp`: `ξ e^L` solves the linear equation.
* `HasItoDifferential.exists_linear`: the linear equation with predictable coefficients has a
  solution.
* `HasItoDifferential.exists_martingale_eq_mul`, `exists_martingale_of_linear_drift_eq_zero`:
  solutions without drift and with bounded mean oscillation are martingales.
* `HasItoDifferential.ae_forall_eq_mul_exp`: every solution is `X_0 e^{L - L_0}`.
* `isScalarSDESolution_geometric`: geometric Brownian motion solves `dX = m X dt + ∑ⱼ vⱼ X dBʲ`.
* `HasItoDifferential.ae_forall_eq_geometric`: it is the only one.

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  Section 5.6
* [B. Oksendal, *Stochastic Differential Equations*][Oksendal2003], Example 5.1.1

## Tags

linear stochastic differential equation, stochastic exponential, geometric Brownian motion,
strong solution, pathwise uniqueness, MSC 60H10
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open MathFinLib.AdaptedDrift (driftPath)
open MathFinLib.ItoLocalMartingale (nullsAlg nullAugmentation)
open MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto
open scoped NNReal

namespace MathFinLib

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} [Fintype J] {B : J → ℝ≥0 → Ω → ℝ} {hB : IsBrownianFamily B ℱ μ}
  {T : ℝ≥0}

/-! ### Processes as coefficients -/

namespace HasItoDifferential

variable {X L ℓ a : ℝ≥0 → Ω → ℝ} {σ : J → ℝ≥0 → Ω → ℝ}

/-- **A process without drift and noise does not move**: if `dX = 0` on `[0, T]`, then `X_t = X_0`
for all `t ≤ T`, almost surely. -/
theorem ae_forall_eq_zero (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (h : HasItoDifferential hB T X (fun _ _ ↦ 0) fun _ _ _ ↦ 0) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, X t ω = X 0 ω := by
  filter_upwards [h.ae_forall_eq_driftPath hBc] with ω h1 t ht
  rw [h1 t ht]
  simp [driftPath]

/-- **The solution of the linear equation.** Let `ξ` be known at time zero and
`dL = (a - ½ ∑ⱼ σⱼ²) dt + ∑ⱼ σⱼ dBʲ`. Then `X = ξ e^L` satisfies
`dX = a X dt + ∑ⱼ σⱼ X dBʲ`. -/
theorem mul_exp (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    {ξ : Ω → ℝ} (hξ : Measurable[ℱ 0] ξ)
    (hL : HasItoDifferential hB T L (fun s ω ↦ a s ω - 1 / 2 * ∑ j, σ j s ω ^ 2) σ) :
    HasItoDifferential hB T (fun t ω ↦ ξ ω * Real.exp (L t ω))
      (fun s ω ↦ a s ω * (ξ ω * Real.exp (L s ω)))
      fun j s ω ↦ σ j s ω * (ξ ω * Real.exp (L s ω)) := by
  have h1 : HasItoDifferential hB T (fun _ ω ↦ ξ ω) (fun _ _ ↦ 0) fun _ _ _ ↦ 0 :=
    of_measurable_zero hB hBc T hξ
  refine (h1.mul hBc h0 (hL.rexp hBc h0)).congr (ae_of_all _ fun _ _ _ ↦ rfl)
    (ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ ?_) fun j ↦ ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ ?_
  · simp only [zero_mul, Finset.sum_const_zero]
    ring
  · ring

/-- **The linear equation has one solution.** If `dX = a X dt + ∑ⱼ σⱼ X dBʲ` and
`dL = (a - ½ ∑ⱼ σⱼ²) dt + ∑ⱼ σⱼ dBʲ`, then `X_t = X_0 e^{L_t - L_0}` for all `t ≤ T`, almost
surely. The filtration is any. -/
theorem ae_forall_eq_mul_exp (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hX : HasItoDifferential hB T X (fun s ω ↦ a s ω * X s ω) fun j s ω ↦ σ j s ω * X s ω)
    (hL : HasItoDifferential hB T L (fun s ω ↦ a s ω - 1 / 2 * ∑ j, σ j s ω ^ 2) σ) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, X t ω = X 0 ω * Real.exp (L t ω - L 0 ω) := by
  -- `X e^{-L}` has neither drift nor noise
  have h1 := (hX.nullAugmentation hBc).mul hBc le_sup_right
    (((const hB.nullAugmentation hBc T 0).sub (hL.nullAugmentation hBc) hBc).rexp hBc le_sup_right)
  have h2 : HasItoDifferential hB.nullAugmentation T (fun t ω ↦ X t ω * Real.exp (0 - L t ω))
      (fun _ _ ↦ 0) fun _ _ _ ↦ 0 := by
    refine h1.congr (ae_of_all _ fun _ _ _ ↦ rfl) (ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ ?_)
      fun j ↦ ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ ?_
    · have h3 : ∑ j, σ j s ω * X s ω * ((0 - σ j s ω) * Real.exp (0 - L s ω))
          = -(X s ω * Real.exp (0 - L s ω)) * ∑ j, σ j s ω ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      have h4 : ∑ j, (0 - σ j s ω) ^ 2 = ∑ j, σ j s ω ^ 2 :=
        Finset.sum_congr rfl fun j _ ↦ by ring
      simp only [h3, h4]
      ring
    · ring
  filter_upwards [ae_forall_eq_zero hBc h2] with ω h t ht
  calc X t ω = X t ω * Real.exp (0 - L t ω) * Real.exp (L t ω) := by
        rw [mul_assoc, ← Real.exp_add, sub_add_cancel, Real.exp_zero, mul_one]
    _ = X 0 ω * Real.exp (L t ω - L 0 ω) := by
        rw [h t ht, mul_assoc, ← Real.exp_add]
        congr 2
        ring

/-- **The linear equation has a solution.** Let `a` be predictable and integrable in time, the `σⱼ`
predictable and square integrable in time, and `ξ` known at time zero. There is a continuous adapted
`L` from zero with `dL = (a - ½ ∑ⱼ σⱼ²) dt + ∑ⱼ σⱼ dBʲ`, and `X = ξ e^L` satisfies
`dX = a X dt + ∑ⱼ σⱼ X dBʲ`. The filtration contains the null sets. -/
theorem exists_linear (hB : IsBrownianFamily B ℱ μ) (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (h0 : nullsAlg mΩ μ ≤ ℱ 0) (ha : PredictableMemLp ℱ μ T 1 a)
    (hσ : ∀ j, PredictableMemLp ℱ μ T 2 (σ j)) {ξ : Ω → ℝ} (hξ : Measurable[ℱ 0] ξ) :
    ∃ L : ℝ≥0 → Ω → ℝ, StronglyAdapted ℱ L ∧ (∀ ω, Continuous fun t ↦ L t ω) ∧
      (∀ᵐ ω ∂μ, L 0 ω = 0) ∧
      HasItoDifferential hB T L (fun s ω ↦ a s ω - 1 / 2 * ∑ j, σ j s ω ^ 2) σ ∧
      HasItoDifferential hB T (fun t ω ↦ ξ ω * Real.exp (L t ω))
        (fun s ω ↦ a s ω * (ξ ω * Real.exp (L s ω)))
        fun j s ω ↦ σ j s ω * (ξ ω * Real.exp (L s ω)) := by
  choose σ' hσ' hσe using fun j ↦ (hσ j).exists_pathwiseSquareIntegrable
  have hℓ : PredictableMemLp ℱ μ T 1 fun s ω ↦ a s ω + -(1 / 2) * ∑ j, σ j s ω * σ j s ω :=
    ha.add ((PredictableMemLp.sum _ fun j ↦ (hσ j).mul (hσ j)).const_mul _)
  have hL : HasItoDifferential hB T (fun t ω ↦ 0
      + driftPath (fun s ω ↦ a s ω + -(1 / 2) * ∑ j, σ j s ω * σ j s ω) t ω
      + ∑ j, localItoMod (hB.filtered j) (hσ' j) t ω) _ σ :=
    .of_eq (x := fun _ ↦ 0) measurable_const hℓ hσ' hσe (ae_of_all _ fun _ _ _ ↦ rfl)
  obtain ⟨L, hLa, hLc, hLe⟩ := hL.exists_version hBc h0
  have hL' : HasItoDifferential hB T L (fun s ω ↦ a s ω - 1 / 2 * ∑ j, σ j s ω ^ 2) σ :=
    hL.congr (hLe.mono fun ω h t ht ↦ (h t ht).symm)
      (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ by simp only [← sq]; ring)
      fun _ ↦ ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl
  refine ⟨L, hLa, hLc, ?_, hL', hL'.mul_exp hBc h0 hξ⟩
  filter_upwards [hLe, ae_all_iff.2 fun j ↦
    localItoMod_zero_ae (hB.filtered j) (hBc j) (hσ' j)] with ω h1 h2
  rw [h1 0 zero_le, Finset.sum_eq_zero fun j _ ↦ h2 j]
  simp [driftPath]

/-- **A solution without drift is its initial value times a positive martingale**, if
`E[∫_t^T ∑ⱼ σⱼ² ds | ℱ_t] ≤ K`. For `dX = ∑ⱼ σⱼ X dBʲ` on `[0, T]` there is a positive continuous
martingale `E` from one with `X_{t ∧ T} = X_0 E_t`. The filtration contains the null sets. -/
theorem exists_martingale_eq_mul (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hX : HasItoDifferential hB T X (fun _ _ ↦ 0) fun j s ω ↦ σ j s ω * X s ω)
    (hσ : ∀ j, PredictableMemLp ℱ μ T 2 (σ j)) {K : ℝ}
    (hK : CondIntegralLE ℱ μ T (fun s ω ↦ ∑ j, σ j s ω ^ 2) K) :
    ∃ E : ℝ≥0 → Ω → ℝ, Martingale E ℱ μ ∧ (∀ ω, Continuous fun t ↦ E t ω) ∧
      (∀ t ω, 0 < E t ω) ∧ (∀ ω, E 0 ω = 1) ∧ ∀ᵐ ω ∂μ, ∀ t, X (min t T) ω = X 0 ω * E t ω := by
  obtain ⟨L, hLa, hLc, -, hL, -⟩ := exists_linear hB hBc h0 (T := T) (a := fun _ _ ↦ 0)
    (.const 0) hσ (ξ := fun _ ↦ 1) measurable_const
  obtain ⟨M, hM, -, -, hMe⟩ := (hL.congr (ae_of_all _ fun _ _ _ ↦ rfl)
    (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ zero_sub _)
    fun _ ↦ ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl).exists_martingale_exp h0 hBc hK
  refine ⟨fun t ω ↦ Real.exp (L (min t T) ω - L 0 ω), hM.congr (fun t ↦
    Real.continuous_exp.comp_stronglyMeasurable (((hLa _).mono (ℱ.mono (min_le_left t T))).sub
      ((hLa 0).mono (ℱ.mono zero_le)))) fun t ↦ hMe.mono fun ω h ↦ h t,
    fun ω ↦ Real.continuous_exp.comp
      (((hLc ω).comp (continuous_id.min continuous_const)).sub continuous_const),
    fun _ _ ↦ Real.exp_pos _, fun ω ↦ by simp, ?_⟩
  filter_upwards [ae_forall_eq_mul_exp (a := fun _ _ ↦ 0) hBc
    (hX.congr (ae_of_all _ fun _ _ _ ↦ rfl)
      (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ (zero_mul _).symm)
      fun _ ↦ ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl) hL] with ω h t
  exact h _ (min_le_right t T)

/-- **A solution without drift is a martingale** up to the horizon, if `X_0` is integrable and
`E[∫_t^T ∑ⱼ σⱼ² ds | ℱ_t] ≤ K`. For `dX = ∑ⱼ σⱼ X dBʲ` on `[0, T]`, almost surely `X` stopped at
`T` agrees at all times with a continuous martingale. The filtration contains the null sets. -/
theorem exists_martingale_of_linear_drift_eq_zero (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hX : HasItoDifferential hB T X (fun _ _ ↦ 0) fun j s ω ↦ σ j s ω * X s ω)
    (hσ : ∀ j, PredictableMemLp ℱ μ T 2 (σ j)) {K : ℝ}
    (hK : CondIntegralLE ℱ μ T (fun s ω ↦ ∑ j, σ j s ω ^ 2) K) (hi : Integrable (X 0) μ) :
    ∃ Y : ℝ≥0 → Ω → ℝ, Martingale Y ℱ μ ∧ (∀ ω, Continuous fun t ↦ Y t ω) ∧
      ∀ᵐ ω ∂μ, ∀ t, X (min t T) ω = Y t ω := by
  obtain ⟨E, hE, hEc, hEpos, hE1, he⟩ := exists_martingale_eq_mul hBc h0 hX hσ hK
  obtain ⟨Z, hZa, -, hZe⟩ := hX.exists_version hBc h0
  have h1 : Z 0 =ᵐ[μ] X 0 := hZe.mono fun ω h ↦ h 0 zero_le
  refine ⟨fun t ω ↦ Z 0 ω * E t ω,
    hE.mul_of_integrable_bot (fun t ↦ .of_forall fun ω ↦ (hEpos t ω).le)
      (by simpa only [bot_eq_zero] using hZa 0)
      (by simpa only [bot_eq_zero, hE1, mul_one] using hi.congr h1.symm),
    fun ω ↦ continuous_const.mul (hEc ω), ?_⟩
  filter_upwards [he, h1] with ω h2 h3 t
  rw [h2 t, h3]

end HasItoDifferential

/-! ### Constant coefficients: geometric Brownian motion -/

variable {ξ : Ω → ℝ} {m : ℝ} {v : J → ℝ}

/-- **Geometric Brownian motion solves its equation**: from every start `ξ` that is known at time
zero, `X_t = ξ exp((m - ½ ∑ⱼ vⱼ²) t + ∑ⱼ vⱼ Bʲ_t)` solves `dX = m X dt + ∑ⱼ vⱼ X dBʲ` on every
`[0, T]`. The filtration is any on which `B` is a Brownian family. -/
theorem isScalarSDESolution_geometric (hB : IsBrownianFamily B ℱ μ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hξ : Measurable[ℱ 0] ξ) (m : ℝ) (v : J → ℝ)
    (T : ℝ≥0) :
    IsScalarSDESolution hB (fun _ x ↦ m * x) (fun _ x j ↦ v j * x) T ξ fun t ω ↦
      ξ ω * Real.exp ((m - 1 / 2 * ∑ j, v j ^ 2) * t + ∑ j, v j * B j t ω) := by
  have hc : IsPathIntegrableCoeff (fun _ (x : Unit → ℝ) (_ : Unit) ↦ m * x ())
      fun _ x _ j ↦ v j * x () :=
    .of_continuous (by simp only [Function.uncurry_def]; fun_prop)
      (by simp only [Function.uncurry_def]; fun_prop)
  have hX (t : ℝ≥0) : Measurable[ℱ t] fun ω ↦
      ξ ω * Real.exp ((m - 1 / 2 * ∑ j, v j ^ 2) * t + ∑ j, v j * B j t ω) := by
    have hξt : Measurable[ℱ t] ξ := hξ.mono (ℱ.mono zero_le) le_rfl
    have hBt (j : J) : Measurable[ℱ t] (B j t) := ((hB.filtered j).stronglyAdapted t).measurable
    let : MeasurableSpace Ω := ℱ t
    exact hξt.mul (measurable_const.add
      (Finset.measurable_fun_sum _ fun j _ ↦ (hBt j).const_mul (v j))).exp
  have hle (t : ℝ≥0) : ℱ t ≤ nullAugmentation ℱ μ t := le_sup_left
  refine IsSDESolution.of_nullAugmentation hBc (hc T) (fun t ↦ Measurable.stronglyMeasurable <|
    @Measurable.of_eval _ _ _ (_) _ _ fun _ ↦ hX t)
    ((isScalarSDESolution_iff_hasItoDifferential (b := fun _ x ↦ m * x)
      (σ := fun _ x j ↦ v j * x) hBc (hc T)).2 ⟨fun t ↦
      ((hX t).mono (hle t) le_rfl).stronglyMeasurable, fun ω ↦ ?_, ?_,
      (HasItoDifferential.drift_add_brownian hB.nullAugmentation hBc T
        (m - 1 / 2 * ∑ j, v j ^ 2) v).mul_exp
        (a := fun _ _ ↦ m) hBc le_sup_right (hξ.mono (hle 0) le_rfl)⟩)
  · have h1 (j : J) := hBc j ω
    fun_prop
  · filter_upwards [ae_all_iff.2 fun j ↦ (hB.law j).eval_zero_ae_eq_zero] with ω h1
    simp [h1]

/-- **Geometric Brownian motion is the only solution.** Every process with
`dX = m X dt + ∑ⱼ vⱼ X dBʲ` on `[0, T]` and `X_0 = ξ` is
`ξ exp((m - ½ ∑ⱼ vⱼ²) t + ∑ⱼ vⱼ Bʲ_t)`, almost surely, at all times of `[0, T]`. No moment of `X` is
assumed, and no continuity of its paths. -/
theorem HasItoDifferential.ae_forall_eq_geometric (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    {X : ℝ≥0 → Ω → ℝ}
    (hX : HasItoDifferential hB T X (fun s ω ↦ m * X s ω) fun j s ω ↦ v j * X s ω)
    (hξ : X 0 =ᵐ[μ] ξ) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T,
      X t ω = ξ ω * Real.exp ((m - 1 / 2 * ∑ j, v j ^ 2) * t + ∑ j, v j * B j t ω) := by
  filter_upwards [ae_forall_eq_mul_exp (a := fun _ _ ↦ m) (σ := fun j _ _ ↦ v j) hBc hX
    (drift_add_brownian hB hBc T (m - 1 / 2 * ∑ j, v j ^ 2) v), hξ,
    ae_all_iff.2 fun j ↦ (hB.law j).eval_zero_ae_eq_zero] with ω h1 h2 h3 t ht
  rw [h1 t ht, h2]
  simp [h3]

end MathFinLib
