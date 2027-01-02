/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# Can finitely many Markov factors simulate a rough driver at every date?

A rough-volatility model is driven by `X_t = ∫₀ᵗ K(t - s) dB_s` with the fractional kernel of Hurst
index `0 < H < 1/2`. The kernel is not a finite sum of exponentials, so a simulation replaces the
driver by a weighted sum `S_t` of finitely many Ornstein–Uhlenbeck factors, each of which is Markov.

For every horizon `T` and every `ε > 0` there are finitely many factors such that, at every date
`t ≤ T` and for every `K`-Lipschitz payoff `φ`, the means of `φ(S_t)` and `φ(X_t)` differ by at most
`K √ε` (`exists_simulation`). One choice of factors serves all these dates and payoffs.

The theorem does not bound the number of factors and gives no weights or rates. The payoffs depend
on the driver at one date, not on its path. Option payoffs under rough volatility involve an
exponential of the driver, which is not Lipschitz, and are not covered. The time discretisation of
the factors is not treated.

## Main results

* `abs_integral_comp_sub_le`: the error of the mean of a Lipschitz payoff is at most `K` times the
  root mean square error.
* `exists_simulation`: finitely many factors with error at most `K √ε` at every date.

## References

* [E. Abi Jaber and O. El Euch, *Multifactor approximation of rough volatility
  models*][AbiJaberElEuch2019]

## Tags

rough volatility, Markovian approximation, Ornstein–Uhlenbeck factors, weak error, simulation,
JEL C63, JEL G13, MSC 91G60, MSC 60G22
-/

@[expose] public section

namespace MathFinLib.Examples.RoughDriverSimulation

open MeasureTheory ProbabilityTheory
open MathFinLib MathFinLib.WienerIntegralL2 MathFinLib.FractionalKernel
open scoped NNReal ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ}

/-- For a `K`-Lipschitz `φ` and square integrable `X` and `Y`, the means of `φ(X)` and `φ(Y)` differ
by at most `K` times the root mean square distance of `X` and `Y`. -/
theorem abs_integral_comp_sub_le {X Y : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) {K : ℝ≥0}
    {φ : ℝ → ℝ} (hφ : LipschitzWith K φ) :
    |(∫ ω, φ (X ω) ∂μ) - ∫ ω, φ (Y ω) ∂μ| ≤ K * √(∫ ω, (X ω - Y ω) ^ 2 ∂μ) := by
  have hint {V : Ω → ℝ} (hV : MemLp V 2 μ) : Integrable (fun ω ↦ φ (V ω)) μ := by
    refine (((hV.integrable one_le_two).norm.const_mul (K : ℝ)).add
      (integrable_const ‖φ 0‖)).mono'
      (hφ.continuous.comp_aestronglyMeasurable hV.aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
    have h := hφ.norm_sub_le (V ω) 0
    rw [sub_zero] at h
    exact (norm_le_norm_sub_add _ (φ 0)).trans (add_le_add h le_rfl)
  have hD : MemLp (fun ω ↦ X ω - Y ω) 2 μ := hX.sub hY
  have hDa : MemLp (fun ω ↦ |X ω - Y ω|) 2 μ := hD.abs
  have h1 : (∫ ω, |X ω - Y ω| ∂μ) ^ 2 ≤ ∫ ω, (X ω - Y ω) ^ 2 ∂μ := by
    have h := variance_nonneg (fun ω ↦ |X ω - Y ω|) μ
    rw [variance_eq_sub hDa] at h
    simp only [Pi.pow_apply, sq_abs] at h
    linarith
  rw [← integral_sub (hint hX) (hint hY)]
  calc |∫ ω, φ (X ω) - φ (Y ω) ∂μ|
      ≤ ∫ ω, |φ (X ω) - φ (Y ω)| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ ω, K * |X ω - Y ω| ∂μ :=
        integral_mono ((hint hX).sub (hint hY)).abs ((hD.integrable one_le_two).abs.const_mul _)
          fun ω ↦ by simpa only [Real.norm_eq_abs] using hφ.norm_sub_le (X ω) (Y ω)
    _ = K * ∫ ω, |X ω - Y ω| ∂μ := integral_const_mul _ _
    _ ≤ K * √(∫ ω, (X ω - Y ω) ^ 2 ∂μ) :=
        mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le h1) K.coe_nonneg

/-- **Finitely many factors serve every date.** For every horizon and `ε > 0` there are finitely
many positive rates and nonnegative weights such that at every `t ≤ T` the mean of any `K`-Lipschitz
payoff of the simulated driver is within `K √ε` of its mean on the rough driver. -/
theorem exists_simulation (hB : IsPreBrownianReal B μ) {H : ℝ} (hH : 0 < H) (hH2 : H < 1 / 2)
    (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Finset ℝ) (c : ℝ → ℝ), (∀ x ∈ s, 0 < x ∧ 0 ≤ c x) ∧ ∀ t ≤ T,
      ∀ (K : ℝ≥0) (φ : ℝ → ℝ), LipschitzWith K φ →
        |(∫ ω, φ (∑ x ∈ s, c x * wienerIntegralLp B hB t (ouKernelLp x t) ω) ∂μ)
          - ∫ ω, φ (wienerIntegralLp B hB t (fractionalKernelLp hH t) ω) ∂μ| ≤ K * √ε := by
  obtain ⟨s, c, hs, h⟩ := exists_sum_integral_sq_le hB hH hH2 T hε
  refine ⟨s, c, hs, fun t ht K φ hφ ↦ ?_⟩
  refine (abs_integral_comp_sub_le
    (memLp_finsetSum s fun x _ ↦ (Lp.memLp _).const_mul (c x)) (Lp.memLp _) hφ).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (h t ht)) K.coe_nonneg

end MathFinLib.Examples.RoughDriverSimulation
