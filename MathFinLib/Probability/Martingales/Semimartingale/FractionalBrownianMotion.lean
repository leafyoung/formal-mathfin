/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Probability.Analysis.FiniteMeasureCauchySchwarz
public import MathFinLib.Probability.Gaussian.FractionalBrownianMotion
public import MathFinLib.Probability.Martingales.Semimartingale.BichtelerDellacherie
import MathFinLib.Probability.Laws.Estimation
import Mathlib.Algebra.Order.Chebyshev

/-!
# Fractional Brownian motion with `0 < H < 1` is a semimartingale only for `H = 1/2`

Let `B` be a fractional Brownian motion with Hurst parameter `0 < H < 1`, `H ≠ 1/2`. Then `B` is no
semimartingale, for any filtration. The proof gives a trading rule. Adjacent increments over steps
of the same length have correlation `ρ = 2²ᴴ⁻¹ − 1 ≠ 0`. So hold one unit over each step, on the
side of the last increment if `ρ > 0` and against it if `ρ < 0`. Over `n` steps of length
`T / (n + 1)` the mean gain is `n (T / (n + 1))ᴴ |ρ| √(2/π)`, and the mean square is at most
`n² (T / (n + 1))²ᴴ`. By the inequality of Paley and Zygmund the gain is at least half its mean
with probability at least `ρ² / (2π)`, for every `n ≥ 1`. The mean tends to infinity because
`H < 1`. So the elementary integrals of integrands bounded by `1` are not bounded in probability,
as those of a semimartingale are (the easy half of the theorem of Bichteler and Dellacherie,
`IsIntegrator.isBoundedInProbability`).

The argument covers `H < 1/2` and `H > 1/2` together. It uses no covariance except that of adjacent
increments, and does not use the quadratic variation.

For `H = 1/2` the process is Brownian motion, a martingale for its own filtration. For `H = 1` the
definition allows `t Z` with `Z` standard normal, which is a semimartingale, so `H < 1` is needed.

## Main results

* `IsFractionalBrownianMotion.exists_simpleProcess_ofReal_le_measure`: the gain of the rule.
* `IsFractionalBrownianMotion.exists_forall_le_measure_simpleInt`: the elementary integrals reach
  every level with a probability bounded below.
* `IsFractionalBrownianMotion.not_isBoundedInProbability_of_simpleInt_eq`: the same for a process
  with the elementary integrals of `B`, in the form `¬ IsBoundedInProbability`.
* `IsFractionalBrownianMotion.not_isSemimartingale`: no semimartingale for `0 < H < 1`,
  `H ≠ 1/2`.
* `IsFractionalBrownianMotion.exists_isSemimartingale_iff`: with `0 < H < 1`, measurable values and
  every path continuous, a semimartingale for some filtration if and only if `H = 1/2`.

## References

* [L. C. G. Rogers, *Arbitrage with fractional Brownian motion*][Rogers1997]
* [G. Shevchenko, *Fractional Brownian motion in a nutshell*][Shevchenko2014], §2 for the
  persistence of the increments
* [K. Bichteler, *Stochastic Integration and Lᵖ-Theory of Semimartingales*][Bichteler1981]

## Tags

fractional Brownian motion, semimartingale, Bichteler–Dellacherie theorem, bounded in probability,
Paley–Zygmund inequality, momentum, MSC 60G22, MSC 60G48
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} {H : ℝ}
  {B : ℝ≥0 → Ω → ℝ}

/-- The sign of `x`, with the value `1` at `0`. -/
private noncomputable def side (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

/-- `side` is measurable. -/
private lemma measurable_side : Measurable side :=
  .ite measurableSet_Ici measurable_const measurable_const

/-- `side` has absolute value `1`. -/
private lemma abs_side (x : ℝ) : |side x| = 1 := by
  unfold side; split_ifs <;> simp

/-- `side x * x = |x|`. -/
private lemma side_mul_self (x : ℝ) : side x * x = |x| := by
  unfold side
  split_ifs with h
  · rw [one_mul, abs_of_nonneg h]
  · rw [neg_one_mul, abs_of_neg (not_le.1 h)]

/-- For a centred Gaussian pair `(X, Y)` with `Var X = v ≠ 0`, the mean of `side X · Y` is
`cov(X, Y) / v · √(2 v / π)`, that is the regression coefficient of `Y` on `X` times `E|X|`. -/
private lemma integral_side_mul {X Y : Ω → ℝ} (hXY : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) P)
    {v : ℝ≥0} (hv : v ≠ 0) (hX : HasLaw X (gaussianReal 0 v) P) (hY : ∫ ω, Y ω ∂P = 0) :
    ∫ ω, side (X ω) * Y ω ∂P = cov[X, Y; P] / v * √(2 * v / Real.pi) := by
  have := hXY.isProbabilityMeasure
  set a : ℝ := cov[X, Y; P] / v
  have hX2 := hXY.fst.memLp_two
  have hY2 := hXY.snd.memLp_two
  have hvX : cov[X, X; P] = v := by
    rw [covariance_self hX.aemeasurable, hX.variance_eq, variance_id_gaussianReal]
  have hX0 : ∫ ω, X ω ∂P = 0 := by rw [hX.integral_eq, integral_id_gaussianReal]
  have hZ : HasGaussianLaw (fun ω ↦ (X ω, Y ω - a * X ω)) P :=
    hXY.map_fun ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ - a • ContinuousLinearMap.fst ℝ ℝ ℝ))
  have hind : IndepFun X (fun ω ↦ Y ω - a * X ω) P := by
    refine hZ.indepFun_of_covariance_eq_zero ?_
    rw [covariance_fun_sub_right hX2 hY2 (hX2.const_mul a), covariance_const_mul_right, hvX]
    simp only [a]
    field_simp
    ring
  have hs := measurable_side
  have hZi : Integrable (fun ω ↦ Y ω - a * X ω) P :=
    (hY2.integrable one_le_two).sub ((hX2.integrable one_le_two).const_mul a)
  have h1 : ∫ ω, side (X ω) * (Y ω - a * X ω) ∂P = 0 := by
    have h := (hind.comp hs measurable_id).integral_fun_mul_eq_mul_integral
      (hs.comp_aemeasurable hX.aemeasurable).aestronglyMeasurable hZi.aestronglyMeasurable
    simp only [Function.comp_def, id] at h
    rw [h, integral_sub (hY2.integrable one_le_two) ((hX2.integrable one_le_two).const_mul a),
      integral_const_mul, hY, hX0]
    simp
  have h2 : ∫ ω, |X ω| ∂P = √(2 * v / Real.pi) := by
    have h := hX.integral_comp (f := fun x ↦ |x|) (by fun_prop)
    exact h.trans (integral_abs_gaussianReal v)
  have hZi' : Integrable (fun ω ↦ side (X ω) * (Y ω - a * X ω)) P := by
    refine hZi.bdd_mul (c := 1) (hs.comp_aemeasurable hX.aemeasurable).aestronglyMeasurable
      (.of_forall fun ω ↦ (abs_side _).le)
  rw [← h2, ← integral_const_mul, ← add_zero (∫ ω, a * |X ω| ∂P), ← h1,
    ← integral_add ((hX2.integrable one_le_two).abs.const_mul a) hZi']
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  beta_reduce
  rw [← side_mul_self (X ω)]
  ring

namespace IsFractionalBrownianMotion

/-- **The gain of following, or opposing, the last increment.** Let `H > 0`, `T > 0`, `n ≠ 0`,
and let `B` be adapted to `𝓕`. There is a simple `V` with `|V| ≤ 1` whose elementary integral over
`[0, T]` is at least `|ρ| / √(2π) · n (T / (n + 1))ᴴ` with probability at least `ρ² / (2π)`, where
`ρ = 2²ᴴ⁻¹ − 1`. -/
theorem exists_simpleProcess_ofReal_le_measure (hB : IsFractionalBrownianMotion H B P) (hH : 0 < H)
    (ha : StronglyAdapted 𝓕 B) {T : ℝ≥0} (hT : 0 < T) {n : ℕ} (hn : n ≠ 0) :
    ∃ V : SimpleProcess ℝ 𝓕, (∀ t ω, |V t ω| ≤ 1) ∧
      ENNReal.ofReal ((2 ^ (2 * H - 1) - 1) ^ 2 / (2 * Real.pi))
        ≤ P {ω | |2 ^ (2 * H - 1) - 1| / √(2 * Real.pi) * (n * (T / (n + 1)) ^ H)
          ≤ simpleInt V B T ω} := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  set ρ : ℝ := 2 ^ (2 * H - 1) - 1
  set d : ℝ := T / (n + 1) with hd
  have hd0 : 0 < d := by positivity
  set u : ℕ → ℝ≥0 := unifPart T (n + 1) with hu
  have hus (k : ℕ) : (u (k + 1) : ℝ) - u k = d := by
    rw [hu, unifPart_succ_sub]; push_cast; rfl
  set v : ℝ≥0 := (d ^ (2 * H)).toNNReal
  have hv : (v : ℝ) = (d ^ H) ^ 2 := by
    rw [Real.coe_toNNReal _ (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hd0.le]
    congr 1; push_cast; ring
  have hv0 : v ≠ 0 := by
    rw [← NNReal.coe_ne_zero, hv]; positivity
  set D : ℕ → Ω → ℝ := fun k ω ↦ B (u (k + 1)) ω - B (u k) ω with hD
  have hDl (k : ℕ) : HasLaw (D k) (gaussianReal 0 v) P := by
    have h := hB.hasLaw_sub hH (u k) (u (k + 1))
    rwa [hus, abs_of_nonneg hd0.le] at h
  have hD2 (k : ℕ) : MemLp (D k) 2 P := (hB.memLp_two _).sub (hB.memLp_two _)
  set W : ℕ → Ω → ℝ := fun k ω ↦ side ρ * side (D k ω) with hW
  have hW1 (k : ℕ) (ω : Ω) : |W k ω| ≤ 1 := by
    rw [hW, abs_mul, abs_side, abs_side, one_mul]
  have hWm (k : ℕ) : Measurable[𝓕 (u (k + 1))] (W k) := by
    have hm : Measurable[𝓕 (u (k + 1))] (D k) := (ha _).measurable.sub
      ((ha _).mono (𝓕.mono (unifPart_mono T (n + 1) k.le_succ))).measurable
    exact (measurable_side.comp hm).const_mul _
  obtain ⟨V, hV, hVi⟩ := exists_simpleInt_eq_sum (𝓕 := 𝓕) (t := fun k ↦ min (u (k + 1)) T)
    (fun i j hij ↦ min_le_min_right T (unifPart_mono T (n + 1) (by omega)))
    (W := fun k ω ↦ if k < n then W k ω else 0) (fun k ↦ by
      by_cases hk : k < n
      · have hk' : u (k + 1) ≤ T := unifPart_le_T (by omega)
        simp only [hk, ite_true]
        rw [min_eq_left hk']
        exact hWm k
      · simp only [hk, ite_false]; exact measurable_const) (fun k ω ↦ by
      split_ifs
      · exact hW1 k ω
      · simp) n (T := T) fun k ↦ min_le_right _ _
  have hVS (ω : Ω) : simpleInt V B T ω = ∑ k ∈ Finset.range n, W k ω * D (k + 1) ω := by
    rw [hVi]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk := Finset.mem_range.1 hk
    simp only [hk, ite_true, hD, hu]
    rw [min_eq_left (unifPart_le_T (T := T) (by omega)),
      min_eq_left (unifPart_le_T (T := T) (by omega))]
  have hWa (k : ℕ) : AEStronglyMeasurable (W k) P :=
    ((hWm k).mono (𝓕.le _) le_rfl).aestronglyMeasurable
  have hWD (k : ℕ) : MemLp (fun ω ↦ W k ω * D (k + 1) ω) 2 P :=
    (hD2 (k + 1)).of_le ((hWa k).mul (hD2 _).aestronglyMeasurable) (.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (abs_nonneg _) (hW1 k ω))
  have hSm : MemLp (simpleInt V B T) 2 P := by
    rw [funext hVS]; exact memLp_finsetSum _ fun k _ ↦ hWD k
  refine ⟨V, hV, ?_⟩
  have hE (k : ℕ) : ∫ ω, W k ω * D (k + 1) ω ∂P = |ρ| * (d ^ H * √(2 / Real.pi)) := by
    have hj : HasGaussianLaw (fun ω ↦ (D k ω, D (k + 1) ω)) P := by
      have h := (hB.isGaussianProcess.hasGaussianLaw_increments (t := fun i : Fin 3 ↦ u (k + i)))
      exact h.prodMk 0 1
    have hc : cov[D k, D (k + 1); P] = ρ * v := by
      rw [Real.coe_toNNReal _ (by positivity)]
      exact hB.covariance_sub_sub hH hd0.le (hus k) (hus (k + 1))
    have h0 : ∫ ω, D (k + 1) ω ∂P = 0 := by
      rw [(hDl _).integral_eq, integral_id_gaussianReal]
    have h := integral_side_mul hj hv0 (hDl k) h0
    have hv' : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hv0
    simp only [hW, mul_assoc]
    rw [integral_const_mul, h, hc, mul_div_cancel_right₀ _ hv', hv, mul_comm 2, mul_div_assoc,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), ← mul_assoc, side_mul_self]
  have hm : ∫ ω, simpleInt V B T ω ∂P = n * (|ρ| * (d ^ H * √(2 / Real.pi))) := by
    simp only [hVS]
    rw [integral_finsetSum _ fun k _ ↦ (hWD k).integrable one_le_two]
    simp only [hE, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hK : ∫ ω, simpleInt V B T ω ^ 2 ∂P ≤ n ^ 2 * (d ^ H) ^ 2 := by
    calc ∫ ω, simpleInt V B T ω ^ 2 ∂P
        ≤ ∫ ω, n * ∑ k ∈ Finset.range n, D (k + 1) ω ^ 2 ∂P := by
          refine integral_mono hSm.integrable_sq ((integrable_finsetSum _ fun k _ ↦
            (hD2 _).integrable_sq).const_mul _) fun ω ↦ ?_
          beta_reduce
          rw [hVS]
          refine sq_sum_le_card_mul_sum_sq.trans ?_
          rw [Finset.card_range]
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) n.cast_nonneg
          rw [mul_pow]
          exact mul_le_of_le_one_left (sq_nonneg _) ((sq_le_one_iff_abs_le_one _).2 (hW1 k ω))
      _ = n ^ 2 * (d ^ H) ^ 2 := by
          have hsq (k : ℕ) : ∫ ω, D k ω ^ 2 ∂P = (d ^ H) ^ 2 := by
            rw [← hv, Real.coe_toNNReal _ (by positivity)]
            simpa only [hus, abs_of_nonneg hd0.le] using hB.integral_sq_sub hH (u k) (u (k + 1))
          rw [integral_const_mul, integral_finsetSum _ fun k _ ↦ (hD2 _).integrable_sq]
          simp only [hsq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring
  have hπ := Real.pi_pos
  have h := paleyZygmund hSm (θ := 1 / 2) (c := (n : ℝ) * (|ρ| * (d ^ H * √(2 / Real.pi))))
    (by positivity) (by norm_num) (by norm_num) hm.ge hK
  have hsq : √(2 / Real.pi) / 2 = 1 / √(2 * Real.pi) := by
    rw [Real.sqrt_div' _ hπ.le, Real.sqrt_mul two_pos.le]
    have h2 := Real.sq_sqrt (two_pos (α := ℝ)).le
    field_simp
    exact h2
  have hhalf : |ρ| / √(2 * Real.pi) * (n * d ^ H)
      = 1 / 2 * (n * (|ρ| * (d ^ H * √(2 / Real.pi)))) := by
    rw [show 1 / 2 * (n * (|ρ| * (d ^ H * √(2 / Real.pi))))
      = n * (|ρ| * (d ^ H * (√(2 / Real.pi) / 2))) by ring, hsq]
    ring
  rw [hhalf]
  refine ENNReal.ofReal_le_of_le_toReal (le_of_mul_le_mul_left ?_
    (show (0 : ℝ) < n ^ 2 * (d ^ H) ^ 2 by positivity))
  refine le_of_eq_of_le ?_ h
  rw [mul_pow, mul_pow, mul_pow, mul_pow, sq_abs, Real.sq_sqrt (by positivity)]
  field_simp
  ring

/-- For `0 < H < 1`, `H ≠ 1/2`, `T > 0` and `B` adapted to `𝓕`, the elementary integrals over
`[0, T]` of the simple `V` with `|V| ≤ 1` reach every level with a probability bounded below by one
`ε > 0`. -/
theorem exists_forall_le_measure_simpleInt (hB : IsFractionalBrownianMotion H B P) (hH : 0 < H)
    (hH' : H < 1) (hne : H ≠ 1 / 2) (ha : StronglyAdapted 𝓕 B) {T : ℝ≥0} (hT : 0 < T) :
    ∃ ε : ℝ≥0∞, 0 < ε ∧ ∀ R : ℝ≥0, ∃ V : SimpleProcess ℝ 𝓕, (∀ t ω, |V t ω| ≤ 1) ∧
      ε ≤ P {ω | R ≤ simpleInt V B T ω} := by
  have hρ : (2 : ℝ) ^ (2 * H - 1) - 1 ≠ 0 := by
    rw [sub_ne_zero, ← Real.rpow_zero 2]
    intro h
    have := (Real.rpow_right_inj two_pos (by norm_num)).1 h
    exact hne (by linarith)
  have hπ := Real.pi_pos
  refine ⟨_, ENNReal.ofReal_pos.2 (by positivity :
    0 < ((2 : ℝ) ^ (2 * H - 1) - 1) ^ 2 / (2 * Real.pi)), fun R ↦ ?_⟩
  have hlim : Tendsto (fun n : ℕ ↦ |(2 : ℝ) ^ (2 * H - 1) - 1| / √(2 * Real.pi)
      * (n * (T / (n + 1)) ^ H)) atTop atTop := by
    refine Tendsto.const_mul_atTop (by positivity) ?_
    have h1 : Tendsto (fun n : ℕ ↦ ((T : ℝ) / 2) ^ H * (n : ℝ) ^ (1 - H)) atTop atTop :=
      ((tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop).const_mul_atTop
        (by positivity)
    refine tendsto_atTop_mono' _ ((eventually_ge_atTop 1).mono fun n hn ↦ ?_) h1
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < n := by linarith
    calc ((T : ℝ) / 2) ^ H * (n : ℝ) ^ (1 - H) = n * ((T : ℝ) / 2 / n) ^ H := by
          rw [Real.div_rpow (by positivity) hn0.le, Real.rpow_sub hn0, Real.rpow_one]; ring
      _ ≤ n * (T / (n + 1)) ^ H := by
          gcongr n * ?_ ^ H
          rw [div_div]
          gcongr
          linarith
  obtain ⟨n, hnR, hn0⟩ := ((hlim.eventually_ge_atTop (R : ℝ)).and (eventually_ne_atTop 0)).exists
  obtain ⟨V, hV, h⟩ := hB.exists_simpleProcess_ofReal_le_measure hH ha hT hn0
  exact ⟨V, hV, h.trans (measure_mono fun ω hω ↦ hnR.trans hω)⟩

/-- Let `0 < H < 1`, `H ≠ 1/2`, `T > 0` and `B` adapted to `𝓕`. A process `X` with the elementary
integrals of `B` over `[0, T]`, such as `B` itself or `B` stopped at `T`, is not bounded in
probability in the sense of `IsBoundedInProbability`. -/
theorem not_isBoundedInProbability_of_simpleInt_eq (hB : IsFractionalBrownianMotion H B P)
    (hH : 0 < H) (hH' : H < 1) (hne : H ≠ 1 / 2) (ha : StronglyAdapted 𝓕 B) {T : ℝ≥0}
    (hT : 0 < T) {X : ℝ≥0 → Ω → ℝ}
    (hX : ∀ (V : SimpleProcess ℝ 𝓕) ω, simpleInt V X T ω = simpleInt V B T ω) :
    ¬ IsBoundedInProbability 𝓕 P X := by
  intro h
  have := hB.isGaussianProcess.isProbabilityMeasure
  obtain ⟨ε, hε, hR⟩ := hB.exists_forall_le_measure_simpleInt hH hH' hne ha hT
  obtain ⟨R, hR'⟩ := h T (ε / 2) (ENNReal.half_pos hε.ne')
  obtain ⟨V, hV, hle⟩ := hR R
  refine (ENNReal.half_lt_self hε.ne' (hle.trans_lt (measure_lt_top _ _)).ne).not_ge
    (hle.trans ((measure_mono ?_).trans (hR' V hV)))
  intro ω hω
  rw [mem_ofPred_eq] at hω
  rw [mem_ofPred_eq, hX, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal (hω.trans (le_abs_self _))

/-- **Fractional Brownian motion with `0 < H < 1` and `H ≠ 1/2` is not a semimartingale**, for any
filtration. -/
theorem not_isSemimartingale (hB : IsFractionalBrownianMotion H B P) (hH : 0 < H)
    (hH' : H < 1) (hne : H ≠ 1 / 2) : ¬ IsSemimartingale 𝓕 P B := fun h ↦
  have := hB.isGaussianProcess.isProbabilityMeasure
  hB.not_isBoundedInProbability_of_simpleInt_eq hH hH' hne h.isIntegrator.adapted one_pos
    (fun _ _ ↦ rfl) h.isIntegrator.isBoundedInProbability

/-- **Fractional Brownian motion with `0 < H < 1` is a semimartingale only for `H = 1/2`.** Let the
values of `B` be measurable and every path continuous. Then `B` is a semimartingale for some
filtration if and only if `H = 1/2`. -/
theorem exists_isSemimartingale_iff (hB : IsFractionalBrownianMotion H B P) (hH : 0 < H)
    (hH' : H < 1) (hm : ∀ t, Measurable (B t)) (hc : ∀ ω, Continuous (B · ω)) :
    (∃ 𝓕 : Filtration ℝ≥0 mΩ, IsSemimartingale 𝓕 P B) ↔ H = 1 / 2 := by
  refine ⟨fun ⟨𝓕, h⟩ ↦ by_contra fun hne ↦ hB.not_isSemimartingale hH hH' hne h, ?_⟩
  rintro rfl
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hF := (isFractionalBrownianMotion_half_iff.1 hB).toIsPreBrownianReal.isFilteredPreBrownian hm
  have hM := IsPreBrownianReal.isMartingale B _ P (hX := hF)
  have hcad (ω : Ω) : IsCadlag (B · ω) := (hc ω).isCadlag
  exact ⟨_, isSemimartingale_of_isLocalMartingale
    (ProbabilityTheory.Martingale.IsLocalMartingale hM hcad) hF.stronglyAdapted hcad⟩

end IsFractionalBrownianMotion

end MathFinLib
