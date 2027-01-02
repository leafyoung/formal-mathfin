/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib

/-!
# How often buy-and-hold gets ahead of the log-optimal portfolio

In a Black–Scholes market an investor splits the capital `w` between the stock and the bank and
never trades. A second investor keeps the fraction `(m - r) / σ²` of the same capital in the stock.
How likely is it that the first is ever `k` times as rich as the second? At most `1 / k`, whatever
the split, the drift and the horizon.

In units of the second wealth the first is a nonnegative supermartingale from `1`
(`ContinuousMarket.exists_supermartingale_wealth_div`), and the maximal inequality bounds the
probability that it ever reaches `k`.

**Inputs.** Constant coefficients with `σ ≠ 0`, a stock price `S₀ ≥ 0`, nonnegative holdings worth
`w > 0` at time zero, a level `k > 0`, and a Brownian motion with continuous paths. **Limits.** The
bound says nothing about the size of the shortfall when the first investor is behind, and it is not
claimed to be attained.

## Main results

* `MathFinLib.Examples.LogOptimalNumeraireScenario.measure_exists_mul_le_buyAndHold_le`

## References

* [J. B. Long, *The numeraire portfolio*][Long1990]

## Tags

log-optimal portfolio, numéraire portfolio, buy-and-hold, maximal inequality, MSC 91G10
-/

@[expose] public section

open MathFinLib MathFinLib.ContinuousMarket MathFinLib.Contracts.BlackScholes
open MathFinLib.FilteredIto MathFinLib.MertonPortfolio
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal

namespace MathFinLib.Examples.LogOptimalNumeraireScenario

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {r m σ w S₀ x y k : ℝ} {T : ℝ≥0}

/-- **Buy-and-hold is ever `k` times the log-optimal wealth with probability at most `1 / k`.** Hold
`x ≥ 0` shares of a stock with the price `S₀ ≥ 0` and `y ≥ 0` units of the bank account from time
zero on, worth `x S₀ + y = w > 0`. The probability that at some time up to `T` this is worth at
least `k > 0` times the wealth of the constant fraction `(m - r) / σ²`, from the same capital, is at
most `1 / k`. -/
theorem measure_exists_mul_le_buyAndHold_le (hB : IsFilteredPreBrownian W ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ W t ω) (hσ : σ ≠ 0) (hS₀ : 0 ≤ S₀) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hw : 0 < w) (hxy : x * S₀ + y = w) (hk : 0 < k) :
    μ {ω | ∃ t ≤ T, k * fractionWealth r m σ 0 w W (mertonFraction r m σ 1) t ω
      ≤ y * Real.exp (r * t) + x * pathAssets S₀ m σ W () t ω} ≤ ENNReal.ofReal (1 / k) := by
  let N := fractionWealth r m σ 0 w W (mertonFraction r m σ 1)
  let S (i : Option Unit) : ℝ≥0 → Ω → ℝ :=
    i.elim (fun t _ ↦ Real.exp (r * t)) fun _ ↦ pathAssets S₀ m σ W ()
  let c (i : Option Unit) : ℝ := i.elim y fun _ ↦ x
  have hN (t : ℝ≥0) (ω : Ω) : 0 < N t ω := fractionWealth_pos hw _ t ω
  have hF := (IsBrownianFamily.singleton hB).nullAugmentation (μ := μ)
  have hS (i : Option Unit) : HasItoDifferential hF T (S i)
      (fun s ω ↦ S i s ω * i.elim r fun _ ↦ m) fun _ s ω ↦ S i s ω * i.elim 0 fun _ ↦ σ := by
    cases i with
    | none =>
      simpa only [S, Option.elim_none, zero_mul, mul_comm] using
        HasItoDifferential.exp_mul hF (fun _ ↦ hBc) T r
    | some _ =>
      simpa only [S, Option.elim_some, mul_comm] using
        (hasItoDifferential_pathAssets hB hBc T S₀ m σ).nullAugmentation fun _ ↦ hBc
  have hθ (i : Option Unit) : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T,
      ∑ _j : Unit, (i.elim 0 fun _ ↦ σ) * ((m - r) / σ) = (i.elim r fun _ ↦ m) - r :=
    ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ by
      cases i with
      | none => simp
      | some _ => simpa using mul_div_cancel₀ (m - r) hσ
  have hV (t : ℝ≥0) (ω : Ω) : ∑ i, c i * S i t ω
      = y * Real.exp (r * t) + x * pathAssets S₀ m σ W () t ω := by
    simp [c, S, Fintype.sum_option]
  have hV0 (t : ℝ≥0) (ω : Ω) : 0 ≤ ∑ i, c i * S i t ω := by
    rw [hV, pathAssets]
    positivity
  have h1 : (fun ω ↦ (∑ i, c i * S i 0 ω) / N 0 ω) =ᵐ[μ] fun _ ↦ 1 := by
    filter_upwards [(IsBrownianFamily.singleton hB).ae_zero_eq_zero] with ω hω
    rw [hV]
    simp only [N, fractionWealth_mertonFraction_eq hσ, pathAssets, hω ()]
    simp [add_comm y, mul_comm S₀, hxy, hw.ne']
  obtain ⟨Y, -, hY, hYc, he⟩ := exists_supermartingale_wealth_div (fun _ ↦ hBc) le_sup_right
    ((hasItoDifferential_fractionWealth hB hBc hσ).nullAugmentation fun _ ↦ hBc) hS hθ
    (isSelfFinancingPortfolio_const (fun _ ↦ hBc) hS c) (ae_of_all _ fun ω t _ ↦ hN t ω)
    (ae_of_all _ fun ω t _ ↦ hV0 t ω) ((integrable_congr h1).2 (integrable_const 1))
  have hY1 : ∫ ω, Y 0 ω ∂μ = 1 := by
    have h : Y 0 =ᵐ[μ] fun _ ↦ 1 := by
      filter_upwards [he, h1] with ω h2 h3
      exact (by simpa using (h2 0).symm : Y 0 ω = _).trans h3
    simp [integral_congr_ae h]
  have hmax := hY.measure_exists_le_le
    (fun t ↦ he.mono fun ω h ↦ (div_nonneg (hV0 _ ω) (hN _ ω).le).trans_eq (h t))
    (ae_of_all _ fun ω t ↦ (hYc ω).continuousWithinAt) hk
  rw [bot_eq_zero, hY1] at hmax
  refine (measure_mono_ae ?_).trans hmax
  filter_upwards [he] with ω h ⟨t, ht, hkt⟩
  refine ⟨t, ?_⟩
  rw [← h t, min_eq_left ht, le_div_iff₀ (hN t ω), hV]
  exact hkt

end MathFinLib.Examples.LogOptimalNumeraireScenario
