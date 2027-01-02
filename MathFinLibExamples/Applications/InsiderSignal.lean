/-
Copyright (c) 2027 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# An insider's signal about a future stock price

In the Black–Scholes model an insider learns today a noisy value `L = B_T + N` of the Brownian
motion that drives the stock, at a future date `T`. What is her model of the stock, and how much
does the price path up to a date `t` say about her signal?

For her the stock has the drift `μ + σ α_t`, where `α_t = (L - B_t)/(T + v - t)` before `T`, and
the same volatility `σ`, with a new Brownian motion (`insider_log_price`). The mutual information
between the price path up to `t` and the signal is `½ log((T + v)/(T + v - t))` nats
(`klDiv_price_path_signal`). It depends on the dates and on the variance of the noise, and not on
`μ`, `σ ≠ 0` or the start of the price.

For example, let `T = 1` and let the signal be exact, so that she knows today the price at one
year. The price path of the first nine months then carries `log 2` nats, one bit, about what she
knows (`klDiv_price_path_nine_months`).

## What the library supplies

* `IsNoisySignal.isFilteredPreBrownian_sub_driftPath`: the Brownian motion of the insider.
* `IsNoisySignal.klDiv_path_signal`, `IsNoisySignal.half_integral_sq_informationDrift`: the mutual
  information of the signal and the Brownian path.
* `klDiv_map_of_leftInverse`: relative entropy does not depend on how the observation is coded, so the
  price path carries what the Brownian path does.

## Limits

The signal is Gaussian, of the form above, and the insider does not move the price. The drift is
not turned into a portfolio: neither her optimal strategy nor what the signal is worth to her in
expected utility or in money is proved. The information is that of the price path up to `t`, not of
all that is known at `t`. The Brownian paths are assumed continuous for the first statement.

## References

* [I. Pikovsky and I. Karatzas, *Anticipative portfolio optimization*][PikovskyKaratzas1996]
* [S. Ankirchner, S. Dereich and P. Imkeller, *The Shannon information of filtrations and the
  additional logarithmic utility of insiders*][AnkirchnerDereichImkeller2006], Lemma 6.2

## Tags

insider information, initial enlargement of filtration, information drift, mutual information,
Black-Scholes model, MSC 60G44, MSC 94A17, JEL G14
-/

@[expose] public section

namespace MathFinLib.Examples.InsiderSignal

open MeasureTheory ProbabilityTheory Set InformationTheory
open MathFinLib.Contracts.BlackScholes
open MathFinLib.AdaptedDrift (driftPath)
open scoped NNReal ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {B : ℝ≥0 → Ω → ℝ} {L : Ω → ℝ} {T v : ℝ≥0}

/-- **The insider's model of the stock.** Let `S` be the Black–Scholes stock with drift `μ`,
volatility `σ` and start `S₀ > 0`, driven by a Brownian motion `B` with continuous paths, and `L` a
noisy signal of `B_T`. There is a Brownian motion `W` for the filtration `𝓕 ∨ σ(L)` such that,
almost surely, for all `t`, `log S_t = log S₀ + ∫₀ᵗ (μ + σ α_s - σ²/2) ds + σ W_t`, with the
information drift `α`. -/
theorem insider_log_price (h : IsNoisySignal B 𝓕 P L T v) (hB : IsFilteredPreBrownian B 𝓕 P)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) {S₀ : ℝ} (hS₀ : 0 < S₀) (μ σ : ℝ) :
    ∃ W : ℝ≥0 → Ω → ℝ,
      IsFilteredPreBrownian W
        (𝓕 ⊔ Filtration.const ℝ≥0 (MeasurableSpace.comap L inferInstance) h.measurable.comap_le)
        P ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, Real.log (pathAssets S₀ μ σ B () t ω) = Real.log S₀
        + driftPath (fun s ω ↦ μ + σ * informationDrift B L T v s ω - σ ^ 2 / 2) t ω
        + σ * W t ω := by
  refine ⟨_, h.isFilteredPreBrownian_sub_driftPath hB hBc, ?_⟩
  filter_upwards [ae_all_iff.2 fun n : ℕ ↦ h.ae_integrableOn_informationDrift hB hBc n] with ω hω t
  obtain ⟨n, hn⟩ := exists_nat_ge t
  have hα : IntegrableOn (fun s ↦ informationDrift B L T v s ω) (Ioc 0 t)
      ItoIntegralL2.timeMeasure := (hω n).mono_set (Ioc_subset_Ioc_right hn)
  have hd : driftPath (fun s ω ↦ μ + σ * informationDrift B L T v s ω - σ ^ 2 / 2) t ω
      = (μ - σ ^ 2 / 2) * t + σ * driftPath (informationDrift B L T v) t ω := by
    have : IsFiniteMeasure (ItoIntegralL2.timeMeasure.restrict (Ioc 0 t)) :=
      inferInstanceAs (IsFiniteMeasure (FilteredIto.timeMeasureT t))
    have h1 : driftPath (fun _ (_ : Ω) ↦ μ - σ ^ 2 / 2) t ω = (μ - σ ^ 2 / 2) * t := by
      simp [driftPath, measureReal_def, ItoIntegralL2.timeMeasure_Ioc, mul_comm]
    rw [← h1]
    simp only [driftPath]
    rw [← integral_const_mul, ← integral_add (integrable_const _) (hα.const_mul σ)]
    exact integral_congr_ae (ae_of_all _ fun s ↦ by ring)
  rw [pathAssets, Real.log_mul hS₀.ne' (Real.exp_ne_zero _), Real.log_exp, hd]
  ring

/-- **What the price path says about the signal.** For `S₀ ≠ 0`, `σ ≠ 0`, `t ≤ T` and `t < T + v`,
the mutual information between the path of the stock up to `t` and the signal is
`½ log((T + v)/(T + v - t))`. -/
theorem klDiv_price_path_signal (h : IsNoisySignal B 𝓕 P L T v) (hB : IsFilteredPreBrownian B 𝓕 P)
    {S₀ σ : ℝ} (hS₀ : S₀ ≠ 0) (hσ : σ ≠ 0) (μ : ℝ) {t : ℝ≥0} (htT : t ≤ T) (ht : t < T + v) :
    klDiv (P.map fun ω ↦ ((fun u : Iic t ↦ pathAssets S₀ μ σ B () u ω), L ω))
        ((P.map fun ω (u : Iic t) ↦ pathAssets S₀ μ σ B () u ω).prod (P.map L))
      = ENNReal.ofReal (1 / 2 * Real.log (((T : ℝ) + v) / ((T : ℝ) + v - t))) := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hX : Measurable fun ω (u : Iic t) ↦ B u ω :=
    Measurable.of_eval fun u ↦ ((hB.stronglyAdapted u).mono (𝓕.le u)).measurable
  -- the price path is an invertible function of the Brownian path
  let G : (Iic t → ℝ) → (Iic t → ℝ) :=
    fun x u ↦ S₀ * Real.exp ((μ - σ ^ 2 / 2) * (u : ℝ≥0) + σ * x u)
  let F : (Iic t → ℝ) → (Iic t → ℝ) :=
    fun y u ↦ (Real.log (y u / S₀) - (μ - σ ^ 2 / 2) * (u : ℝ≥0)) / σ
  have hG : Measurable G := by fun_prop
  have hF : Measurable F := by fun_prop
  have hFG : Function.LeftInverse F G := fun x ↦ by
    funext u
    simp only [F, G, mul_div_cancel_left₀ _ hS₀, Real.log_exp, add_sub_cancel_left,
      mul_div_cancel_left₀ _ hσ]
  have hS : (P.map fun ω (u : Iic t) ↦ pathAssets S₀ μ σ B () u ω)
      = (P.map fun ω (u : Iic t) ↦ B u ω).map G := (Measure.map_map hG hX).symm
  have hJ : (P.map fun ω ↦ ((fun u : Iic t ↦ pathAssets S₀ μ σ B () u ω), L ω))
      = (P.map fun ω ↦ ((fun u : Iic t ↦ B u ω), L ω)).map (Prod.map G id) :=
    (Measure.map_map (hG.prodMap measurable_id) (hX.prodMk h.measurable)).symm
  have hQ : ((P.map fun ω (u : Iic t) ↦ B u ω).map G).prod (P.map L)
      = ((P.map fun ω (u : Iic t) ↦ B u ω).prod (P.map L)).map (Prod.map G id) := by
    conv_lhs => rw [← Measure.map_id (μ := P.map L)]
    exact Measure.map_prod_map _ _ hG measurable_id
  rw [hS, hJ, hQ, klDiv_map_of_leftInverse _ _ (hG.prodMap measurable_id)
      (hF.prodMap measurable_id) (hFG.prodMap fun _ ↦ rfl), h.klDiv_path_signal hB htT ht,
    h.half_integral_sq_informationDrift hB htT ht]

/-- **One bit.** The insider knows today the value `B_1`, so the price at one year. The price path
of the first nine months carries `log 2` nats about it. -/
theorem klDiv_price_path_nine_months [IsProbabilityMeasure P] (hB : IsFilteredPreBrownian B 𝓕 P)
    {S₀ σ : ℝ} (hS₀ : S₀ ≠ 0) (hσ : σ ≠ 0) (μ : ℝ) :
    klDiv (P.map fun ω ↦ ((fun u : Iic (3 / 4 : ℝ≥0) ↦ pathAssets S₀ μ σ B () u ω), B 1 ω))
        ((P.map fun ω (u : Iic (3 / 4 : ℝ≥0)) ↦ pathAssets S₀ μ σ B () u ω).prod (P.map (B 1)))
      = ENNReal.ofReal (Real.log 2) := by
  have h : IsNoisySignal B 𝓕 P (B 1) 1 0 :=
    isNoisySignal_eval ((hB.stronglyAdapted 1).mono (𝓕.le 1)).measurable
  have h34 : (3 / 4 : ℝ≥0) < 1 := by
    rw [← NNReal.coe_lt_coe]; norm_num
  rw [klDiv_price_path_signal h hB hS₀ hσ μ h34.le (by simpa using h34)]
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat]
  congr 1
  push_cast
  rw [show ((1 : ℝ) + 0) / (1 + 0 - 3 / 4) = 4 by norm_num, h4]
  ring

end MathFinLib.Examples.InsiderSignal
