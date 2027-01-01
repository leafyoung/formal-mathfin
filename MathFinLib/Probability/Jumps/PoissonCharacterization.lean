/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Probability.Analysis.ExponentialEquation
public import MathFinLib.Probability.Jumps.PoissonArrivals
public import MathFinLib.Probability.Jumps.PoissonPgf
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Independence.Integration

/-!
# The Poisson process characterised by its increments

Let `N : ℝ≥0 → Ω → ℕ` start at `0` with nondecreasing right-continuous paths. Then `N` is a Poisson
process of some rate if and only if its increments are independent and stationary and two events do
not arrive at once, in the sense that `P(N_h ≥ 2) = o(h)` as `h ↓ 0`. So the Poisson law in
`IsPoissonProcess` is not a choice: it is forced by properties of the increments that do not mention
it.

The proof works with the generating function `E[z ^ N_t]`, which is multiplicative in `t` for
stationary independent increments. At `z = 0` it is the probability of no event, `P(N_t = 0)`. This
is nonincreasing in `t`, and tends to `1` at `0` by right-continuity, so it is `e^{-rt}` for a
finite `r ≥ 0`. For `|z| ≤ 1` the condition on `P(N_h ≥ 2)` gives
`E[z ^ N_h] = 1 + r h (z - 1) + o(h)`, and `E[z ^ N_t] = E[z ^ N_{t/n}] ^ n` tends to
`e^{rt(z - 1)}`, the generating function of the Poisson law. The waiting times are not used.

The condition on `P(N_h ≥ 2)` cannot be dropped: twice a Poisson process of positive rate has
stationary independent increments and is not a Poisson process. That jumps have size one is not a
hypothesis and is not concluded here; for a Poisson process it holds almost surely
(`IsPoissonProcess.ae_le_leftLim_add_one` in `PoissonInterarrivalIID.lean`).

## Main results

* `MathFinLib.exists_isPoissonProcess_of_indepIncrements`: a counting process with stationary
  independent increments and `P(N_h ≥ 2) = o(h)` is a Poisson process of some rate `r ≥ 0`.
* `MathFinLib.IsPoissonProcess.isLittleO_two_le`: a Poisson process has `P(N_h ≥ 2) = o(h)`.
* `MathFinLib.exists_isPoissonProcess_iff_indepIncrements`: the equivalence.
* `MathFinLib.integral_pow_add_of_indepIncrements`: for a counting process with stationary
  independent increments `E[z ^ N_t]` is multiplicative in `t`.
* `MathFinLib.norm_integral_pow_sub_le_two_mul`: the first-order expansion of a generating function,
  with the error `2 P(X ≥ 2)`.

## References

* [S. Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], Theorem 2.5 and (2.2)

## Tags

Poisson process, counting process, stationary increments, independent increments, probability
generating function, MSC 60G55, MSC 60G51
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Topology Set Asymptotics
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {N : ℝ≥0 → Ω → ℕ}

/-- For a counting process that starts at `0`, has nondecreasing paths and stationary independent
increments, the generating function `E[z ^ N_t]` is multiplicative in the time `t`. -/
theorem integral_pow_add_of_indepIncrements {𝕜 : Type*} [RCLike 𝕜] (hm : ∀ t, Measurable (N t))
    (h0 : ∀ ω, N 0 ω = 0) (hmono : ∀ ω, Monotone fun t ↦ N t ω) (hind : HasIndepIncrements N μ)
    (hstat : ∀ s h, μ.map (fun ω ↦ N (s + h) ω - N s ω) = μ.map (N h)) (z : 𝕜) (s h : ℝ≥0) :
    ∫ ω, z ^ N (s + h) ω ∂μ = (∫ ω, z ^ N s ω ∂μ) * ∫ ω, z ^ N h ω ∂μ := by
  have hz : Measurable fun n : ℕ ↦ z ^ n := measurable_from_nat
  have hi : IndepFun (N s) (fun ω ↦ N (s + h) ω - N s ω) μ :=
    (hind.indepFun_sub_sub (zero_le (a := s)) (le_add_of_nonneg_right (zero_le (a := h)))).congr
      (ae_of_all _ fun ω ↦ by simp [h0]) .rfl
  have hinc : Measurable fun ω ↦ N (s + h) ω - N s ω := (hm _).sub (hm s)
  calc ∫ ω, z ^ N (s + h) ω ∂μ
      = ∫ ω, z ^ N s ω * z ^ (N (s + h) ω - N s ω) ∂μ := by
        refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
        simp only [← pow_add]
        rw [Nat.add_sub_cancel' (hmono ω (le_add_of_nonneg_right zero_le))]
    _ = (∫ ω, z ^ N s ω ∂μ) * ∫ ω, z ^ (N (s + h) ω - N s ω) ∂μ :=
        (hi.comp hz hz).integral_fun_mul_eq_mul_integral
          (hz.comp (hm s)).aestronglyMeasurable (hz.comp hinc).aestronglyMeasurable
    _ = _ := by
        rw [← integral_map (f := fun n ↦ z ^ n) hinc.aemeasurable hz.aestronglyMeasurable, hstat,
          integral_map (hm h).aemeasurable hz.aestronglyMeasurable]

/-- The first-order expansion of the generating function: `E[z ^ X] - 1 - (z - 1) P(X ≥ 1)` is
at most `2 P(X ≥ 2)` in norm for `|z| ≤ 1`, where `P(X ≥ 1)` is written `1 - E[0 ^ X]`. -/
theorem norm_integral_pow_sub_le_two_mul [IsProbabilityMeasure μ] {X : Ω → ℕ} (hX : Measurable X)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖(∫ ω, z ^ X ω ∂μ) - 1 - (z - 1) * (1 - ((∫ ω, (0 : ℝ) ^ X ω ∂μ : ℝ) : ℂ))‖
      ≤ 2 * μ.real {ω | 2 ≤ X ω} := by
  have hint {w : ℂ} (hw : ‖w‖ ≤ 1) : Integrable (fun ω ↦ w ^ X ω) μ :=
    .of_bound ((measurable_from_nat (f := fun n ↦ w ^ n)).comp hX).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by simpa using pow_le_one₀ (norm_nonneg w) hw)
  have hzero : ((∫ ω, (0 : ℝ) ^ X ω ∂μ : ℝ) : ℂ) = ∫ ω, (0 : ℂ) ^ X ω ∂μ := by
    rw [← integral_complex_ofReal]
    simp
  have hset : MeasurableSet {ω | 2 ≤ X ω} := measurableSet_le measurable_const hX
  have hi0 := hint (w := 0) (by simp)
  have heq : (∫ ω, z ^ X ω ∂μ) - 1 - (z - 1) * (1 - ∫ ω, (0 : ℂ) ^ X ω ∂μ)
      = ∫ ω, (z ^ X ω - 1 - (z - 1) * (1 - (0 : ℂ) ^ X ω)) ∂μ := by
    have h1 : Integrable (fun _ : Ω ↦ (1 : ℂ)) μ := integrable_const _
    rw [integral_sub (f := fun ω ↦ z ^ X ω - 1) (g := fun ω ↦ (z - 1) * (1 - (0 : ℂ) ^ X ω))
      ((hint hz).sub h1) ((h1.sub hi0).const_mul _), integral_sub (hint hz) h1,
      integral_const_mul, integral_sub h1 hi0]
    simp
  rw [hzero, heq, ← integral_indicator_one hset, ← integral_const_mul]
  refine norm_integral_le_of_norm_le
    (((integrable_const (1 : ℝ)).indicator hset).const_mul 2) (ae_of_all _ fun ω ↦ ?_)
  rcases hn : X ω with _ | _ | n
  · simp [indicator, hn]
  · simp [indicator, hn]
  · have h2 : ‖z ^ (n + 2) - z‖ ≤ 1 + 1 := (norm_sub_le _ _).trans
      (add_le_add (by simpa using pow_le_one₀ (norm_nonneg z) hz) hz)
    simpa [indicator, hn, one_add_one_eq_two] using h2

/-- **Stationary independent increments and `P(N_h ≥ 2) = o(h)` force the Poisson law.** Let `N`
start at `0` with nondecreasing right-continuous paths, let its increments be independent and
stationary, and let `P(N_h ≥ 2) = o(h)` as `h ↓ 0`. Then `N` is a Poisson process of some rate
`r ≥ 0`. -/
theorem exists_isPoissonProcess_of_indepIncrements (hm : ∀ t, Measurable (N t))
    (h0 : ∀ ω, N 0 ω = 0) (hmono : ∀ ω, Monotone fun t ↦ N t ω)
    (hrc : ∀ ω t, ContinuousWithinAt (fun s ↦ N s ω) (Ici t) t) (hind : HasIndepIncrements N μ)
    (hstat : ∀ s h, μ.map (fun ω ↦ N (s + h) ω - N s ω) = μ.map (N h))
    (htwo : (fun h ↦ μ.real {ω | 2 ≤ N h ω}) =o[𝓝[>] 0] fun h : ℝ≥0 ↦ (h : ℝ)) :
    ∃ r : ℝ≥0, IsPoissonProcess N r μ := by
  have : IsProbabilityMeasure μ := (hind 0 (fun _ ↦ 0) monotone_const).isProbabilityMeasure
  have hle (t : ℝ≥0) (ω : Ω) : ‖(0 : ℝ) ^ N t ω‖ ≤ 1 := by
    simpa using pow_le_one₀ (le_refl (0 : ℝ)) zero_le_one
  have hsm (t : ℝ≥0) : AEStronglyMeasurable (fun ω ↦ (0 : ℝ) ^ N t ω) μ :=
    ((measurable_from_nat (f := fun n ↦ (0 : ℝ) ^ n)).comp (hm t)).aestronglyMeasurable
  obtain ⟨r, hr⟩ : ∃ r : ℝ≥0, ∀ t : ℝ≥0, ∫ ω, (0 : ℝ) ^ N t ω ∂μ = Real.exp (-(r * t)) := by
    refine exists_eq_exp_neg_mul_of_antitone
      (integral_pow_add_of_indepIncrements hm h0 hmono hind hstat 0) (fun s t hst ↦ ?_) ?_
    · exact integral_mono (.of_bound (hsm t) 1 (ae_of_all _ (hle t)))
        (.of_bound (hsm s) 1 (ae_of_all _ (hle s))) fun ω ↦
          pow_le_pow_of_le_one le_rfl zero_le_one (hmono ω hst)
    · have hlim := tendsto_integral_filter_of_dominated_convergence (l := 𝓝[>] (0 : ℝ≥0))
        (μ := μ) (F := fun t ω ↦ (0 : ℝ) ^ N t ω) (f := fun _ ↦ 1) (fun _ ↦ 1)
        (.of_forall hsm) (.of_forall fun t ↦ ae_of_all _ (hle t)) (integrable_const _)
        (ae_of_all _ fun ω ↦ tendsto_const_nhds.congr' <|
          ((eventually_eq_of_continuousWithinAt_nat (hrc ω 0)).filter_mono
            (nhdsWithin_mono _ Ioi_subset_Ici_self)).mono fun t ht ↦ by simp [ht, h0])
      simpa using hlim
  have hderiv {z : ℂ} (hz : ‖z‖ ≤ 1) :
      Tendsto (fun h : ℝ≥0 ↦ ((∫ ω, z ^ N h ω ∂μ) - 1) / (h : ℂ)) (𝓝[>] 0)
        (𝓝 (r * (z - 1))) := by
    have hexp : Tendsto (fun h : ℝ≥0 ↦ (1 - Real.exp (-(r * h))) / h) (𝓝[>] 0) (𝓝 r) := by
      have hd : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-(r * x))) r 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).const_mul (r : ℝ)).neg.exp).const_sub 1
      have hs := hd.tendsto_slope_zero_right
      have hc : Tendsto ((↑) : ℝ≥0 → ℝ) (𝓝[>] 0) (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.2 ⟨(NNReal.continuous_coe.tendsto' 0 0 rfl).mono_left
          nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun _ h ↦ h⟩
      refine (hs.comp hc).congr fun h ↦ ?_
      simp [div_eq_inv_mul]
    have hmain : Tendsto (fun h : ℝ≥0 ↦
        (z - 1) * (((1 - Real.exp (-(r * h))) / h : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 (r * (z - 1))) := by
      rw [mul_comm]
      exact ((Complex.continuous_ofReal.tendsto _).comp hexp).const_mul _
    have herr : Tendsto (fun h : ℝ≥0 ↦ ((∫ ω, z ^ N h ω ∂μ) - 1) / (h : ℂ)
        - (z - 1) * (((1 - Real.exp (-(r * h))) / h : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero_norm (fun h ↦ ?_) (by simpa using htwo.tendsto_div_nhds_zero.const_mul 2)
      have hb := norm_integral_pow_sub_le_two_mul (μ := μ) (hm h) hz
      rw [hr] at hb
      calc _ = ‖((∫ ω, z ^ N h ω ∂μ) - 1 -
            (z - 1) * (1 - (Real.exp (-(r * h)) : ℂ))) / (h : ℂ)‖ := by
            congr 1
            push_cast
            ring
        _ ≤ 2 * μ.real {ω | 2 ≤ N h ω} / h := by
            rw [norm_div, show ‖(h : ℂ)‖ = h by simp]
            gcongr
        _ = _ := mul_div_assoc _ _ _
    simpa using herr.add hmain
  have hgen (t : ℝ≥0) {z : ℂ} (hz : ‖z‖ ≤ 1) :
      ∫ ω, z ^ N t ω ∂μ = Complex.exp ((r * t : ℝ≥0) * (z - 1)) := by
    rcases eq_zero_or_pos t with rfl | ht
    · simp [h0]
    have hpow (n : ℕ) (h : ℝ≥0) : ∫ ω, z ^ N (n * h) ω ∂μ = (∫ ω, z ^ N h ω ∂μ) ^ n := by
      induction n with
      | zero => simp [h0]
      | succ n ih =>
        rw [Nat.cast_succ, add_one_mul, integral_pow_add_of_indepIncrements hm h0 hmono hind hstat,
          ih, pow_succ]
    have hdiv : Tendsto (fun n : ℕ ↦ t / n) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_const_div_atTop_nhds_zero_nat t,
        (eventually_gt_atTop 0).mono fun n hn ↦ div_pos ht (Nat.cast_pos.2 hn)⟩
    have hlim : Tendsto (fun n : ℕ ↦ (n : ℂ) * ((∫ ω, z ^ N (t / n) ω ∂μ) - 1)) atTop
        (𝓝 ((r * t : ℝ≥0) * (z - 1))) := by
      have h := ((hderiv hz).comp hdiv).const_mul (t : ℂ)
      rw [show (t : ℂ) * (r * (z - 1)) = (r * t : ℝ≥0) * (z - 1) by push_cast; ring] at h
      refine h.congr' ((eventually_gt_atTop 0).mono fun n hn ↦ ?_)
      have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
      have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
      simp only [Function.comp_apply]
      push_cast
      field
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_)
      (Complex.tendsto_one_add_pow_exp_of_tendsto hlim)
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [add_sub_cancel, ← hpow, mul_div_cancel₀ t (Nat.cast_pos.2 hn).ne']
  refine ⟨r, hm, h0, hmono, hrc, hind, fun s t hst ↦ ?_⟩
  obtain ⟨h, rfl⟩ := exists_add_of_le hst
  rw [hstat, add_tsub_cancel_left]
  have := (Measure.isProbabilityMeasure_map_iff (μ := μ) (hm h).aemeasurable).2 ‹_›
  refine measure_nat_ext_of_integral_pow fun z hz ↦ ?_
  rw [PoissonPgf.integral_pow_poissonMeasure_complex,
    integral_map (hm h).aemeasurable measurable_from_nat.aestronglyMeasurable, hgen h hz.le]

/-- **Two events of a Poisson process do not arrive at once**: `P(N_h ≥ 2) = o(h)` as `h ↓ 0`. -/
theorem IsPoissonProcess.isLittleO_two_le {r : ℝ≥0} (hN : IsPoissonProcess N r μ) :
    (fun h ↦ μ.real {ω | 2 ≤ N h ω}) =o[𝓝[>] 0] fun h : ℝ≥0 ↦ (h : ℝ) := by
  have := hN.isProbabilityMeasure
  have hbound (h : ℝ≥0) : μ.real {ω | 2 ≤ N h ω} ≤ (r * h : ℝ) ^ 2 := by
    have hlaw : μ.map (N h) = poissonMeasure (r * h) := by
      simpa [hN.zero] using hN.map_increment (zero_le (a := h))
    have hc : {n : ℕ | 2 ≤ n} = ({0, 1} : Set ℕ)ᶜ := by
      ext n
      simp only [mem_ofPred_eq, mem_compl_iff, mem_insert_iff, mem_singleton_iff]
      lia
    have h1 : μ.real {ω | 2 ≤ N h ω} = (poissonMeasure (r * h)).real {n | 2 ≤ n} := by
      rw [← hlaw, map_measureReal_apply (hN.measurable h) .of_discrete]
      rfl
    have h2 : (poissonMeasure (r * h)).real {0, 1}
        = Real.exp (-(r * h)) + Real.exp (-(r * h)) * (r * h) := by
      rw [← union_singleton, union_comm, measureReal_union (by simp) .of_discrete]
      simp [poissonMeasure_real_singleton]
    rw [h1, hc, probReal_compl_eq_one_sub .of_discrete, h2]
    nlinarith [Real.add_one_le_exp (-(r * h : ℝ)), show (0 : ℝ) ≤ r * h by positivity]
  have hsq : (fun h : ℝ≥0 ↦ (r * h : ℝ) ^ 2) =o[𝓝[>] 0] fun h : ℝ≥0 ↦ (h : ℝ) := by
    have ht : Tendsto (fun h : ℝ≥0 ↦ (r : ℝ) ^ 2 * h) (𝓝[>] 0) (𝓝 0) :=
      ((continuous_const.mul NNReal.continuous_coe).tendsto' _ _ (by simp)).mono_left
        nhdsWithin_le_nhds
    refine ((isLittleO_one_iff ℝ).2 ht).mul_isBigO (isBigO_refl (fun h : ℝ≥0 ↦ (h : ℝ)) _)
      |>.congr (fun h ↦ by ring) fun h ↦ one_mul _
  exact (IsBigO.of_bound 1 <| .of_forall fun h ↦ by
    simpa [abs_of_nonneg measureReal_nonneg] using hbound h).trans_isLittleO hsq

/-- **Poisson processes are the counting processes with stationary independent increments and
`P(N_h ≥ 2) = o(h)`.** For `N` which starts at `0` with nondecreasing right-continuous
paths, `N` is a Poisson process of some rate if and only if its increments are independent and
stationary and `P(N_h ≥ 2) = o(h)` as `h ↓ 0`. -/
theorem exists_isPoissonProcess_iff_indepIncrements (hm : ∀ t, Measurable (N t))
    (h0 : ∀ ω, N 0 ω = 0) (hmono : ∀ ω, Monotone fun t ↦ N t ω)
    (hrc : ∀ ω t, ContinuousWithinAt (fun s ↦ N s ω) (Ici t) t) :
    (∃ r : ℝ≥0, IsPoissonProcess N r μ) ↔
      HasIndepIncrements N μ ∧
      (∀ s h, μ.map (fun ω ↦ N (s + h) ω - N s ω) = μ.map (N h)) ∧
      (fun h ↦ μ.real {ω | 2 ≤ N h ω}) =o[𝓝[>] 0] fun h : ℝ≥0 ↦ (h : ℝ) := by
  refine ⟨fun ⟨r, hN⟩ ↦ ⟨hN.indepIncrements, fun s h ↦ ?_, hN.isLittleO_two_le⟩,
    fun ⟨hind, hstat, htwo⟩ ↦
      exists_isPoissonProcess_of_indepIncrements hm h0 hmono hrc hind hstat htwo⟩
  have h1 := hN.map_increment (zero_le (a := h))
  simp only [h0, tsub_zero] at h1
  rw [hN.map_increment (le_add_of_nonneg_right zero_le), add_tsub_cancel_left]
  exact h1.symm

end MathFinLib
