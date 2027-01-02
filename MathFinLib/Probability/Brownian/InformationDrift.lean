/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye, Raphael Coelho
-/
module

public import MathFinLib.Probability.Brownian.BrownianStrongMarkov
public import MathFinLib.Probability.Brownian.Ito.TimeMeasureIntegral
public import MathFinLib.Probability.Brownian.Wiener.BrownianNoise
public import MathFinLib.Probability.Brownian.Wiener.WienerIntegralIto
public import MathFinLib.Probability.Dependence.IndepPast
public import MathFinLib.Probability.Gaussian.IsonormalProcess
public import MathFinLib.Probability.Laws.Entropy.GaussianSignal
public import MathFinLib.Probability.Martingales.SquareIntegrableDriftPath

/-! # The information drift of a Gaussian signal

An observer knows from the start a noisy value `L = B_T + N` of a Brownian motion at a future time
`T`, where the noise `N ~ N(0, v)` is independent of the filtration `𝓕`. For this observer `B` is
no longer a Brownian motion: it has the **information drift** `α_s = (L − B_s)/(T + v − s)` before
`T`. For `v = 0` the observer knows `B_T` exactly and the drift is that of the Brownian bridge.

The proof is elementary. What is left of `B` after a time `s`, together with the noise, is
independent of `𝓕 s`, and the signal is a known value plus a signal of the same kind about the
restarted motion. So the statement about increments reduces to the time zero. There the value
`B_t − ∫₀ᵗ α ds` is in the closed linear span of the Gaussian process formed by `B` and `N`, hence
it is jointly Gaussian with `L`. Its covariance with `L` is `0` and its variance is `t`. Both are
time integrals of the covariances of the drift, moved out of the mean by Fubini's theorem. This uses
only that the `L²` norm `(T + v − s)^{-1/2}` of the drift is integrable, so no time near `T` has to
be excluded when `v = 0`.

## Main definitions

* `informationDrift`: the drift `α_s = (L − B_s)/(T + v − s)` for `s < T`, and `0` from `T` on.
* `IsNoisySignal`: the noise `L − B_T` has the law `N(0, v)` and is independent of the filtration.

## Main results

* `isNoisySignal_eval`: `B_T` itself is a noisy signal with `v = 0`.
* `IsNoisySignal.isFilteredPreBrownian_sub_driftPath`: `B_t − ∫₀ᵗ α_s ds` is a Brownian motion on
  `𝓕 ∨ σ(L)`, for all times; `IsNoisySignal.ae_continuous_sub_driftPath`: almost every path is
  continuous; `IsNoisySignal.indepFun_sub_driftPath_signal`: it is independent of `L`.
* `IsNoisySignal.ae_integrableOn_informationDrift`: almost every path of the drift is integrable.
* `IsNoisySignal.integral_sq_informationDrift`: `E[α_s²] = 1/(T + v − s)` for `s < T`.
* `IsNoisySignal.half_integral_sq_informationDrift`:
  `½ ∫₀ᵗ E[α_s²] ds = ½ log((T + v)/(T + v − t))` for `t ≤ T`, `t < T + v`.
* `IsNoisySignal.klDiv_path_signal`: this number is the mutual information between the path of `B`
  up to `t` and `L`, the relative entropy of their joint law with respect to the product of their
  laws.

* `integral_integral_inv_sub_min`: the integral of `1/(c − min x s)` over the square `[0, m]²`, for
  `0 ≤ m ≤ c`, which gives the variance above.

## Scope

Every path of `B` is assumed continuous for the integrability of the paths of the drift and for the
three statements about the process without its drift; the information formula does not need it. The
filtration on which the Brownian motion is stated is `𝓕 ∨ σ(L)` itself, without the usual
augmentation. The mutual information is that of `L` and the path of `B`, not of the whole
σ-algebra `𝓕 t`. Only Gaussian signals of this form are treated: the drift of a general signal from
the densities of its conditional law (Jacod's condition), and the gain in expected logarithmic
utility, are not proved.

## References

* [B. Øksendal and E. E. Røse, *A white noise approach to insider trading*][OksendalRose2015],
  Corollary 3.4 (the optimal portfolio for the exact future value, with this drift)
* [I. Pikovsky and I. Karatzas, *Anticipative portfolio optimization*][PikovskyKaratzas1996], the
  first proof of that corollary according to Øksendal and Røse
* [B. D'Auria and J. A. Salmerón, *Optimal portfolios with anticipating information on the
  stochastic interest rate*][DAuriaSalmeron2024], Proposition 3.6 (the drift for a
  Wiener integral known exactly)
* [J. Amendinger, P. Imkeller and M. Schweizer, *Additional logarithmic utility of an
  insider*][AmendingerImkellerSchweizer1998], Section 4.3 in the
  discussion paper SFB 373, 1998-25 (the same logarithm, as the gain in utility from the terminal
  value distorted by noise)
* [S. Ankirchner, S. Dereich and P. Imkeller, *The Shannon information of filtrations and the
  additional logarithmic utility of insiders*][AnkirchnerDereichImkeller2006], Example 2.13 (the
  drift, for noise that may vary in time), Theorem 5.8 and Lemma 5.12 (the mutual information is
  half the mean of the integrated square of the information drift), Lemma 6.2 (its value for a
  Gaussian variable with independent Gaussian noise)

## Tags

initial enlargement of filtration, insider information, Brownian bridge, information drift, mutual
information, MSC 60G44, MSC 60J65, MSC 94A17
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set InformationTheory
open MathFinLib.ItoIntegralL2 (timeMeasure timeMeasure_singleton
  setIntegral_timeMeasure_Ioc_eq_intervalIntegral setIntegral_timeMeasure_add_left)
open MathFinLib.AdaptedDrift
open MathFinLib.WienerIntegralIto (integrableOn_timeMeasure_coe_iff)
open scoped NNReal ENNReal

namespace MathFinLib

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-! ### The drift -/

/-- The factor `1/(T + v − s)` of the information drift before `T`, and `0` from `T` on. -/
private noncomputable def signalGain (T v s : ℝ≥0) : ℝ :=
  if s < T then ((T : ℝ) + v - s)⁻¹ else 0

/-- **The information drift** of a signal `L = B_T + N` with `N ~ N(0, v)`: at a time `s < T` it is
`(L − B_s)/(T + v − s)`, and from `T` on it is `0`. For `v = 0` it is the drift of the Brownian
bridge to `L = B_T`. -/
noncomputable def informationDrift (B : ℝ≥0 → Ω → ℝ) (L : Ω → ℝ) (T v s : ℝ≥0) (ω : Ω) : ℝ :=
  if s < T then (L ω - B s ω) / ((T : ℝ) + v - s) else 0

/-- `L` is a **noisy signal** of `B_T` with noise variance `v`: the noise `L − B_T` has the law
`N(0, v)` and is independent of the whole filtration. -/
structure IsNoisySignal (B : ℝ≥0 → Ω → ℝ) (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (L : Ω → ℝ)
    (T v : ℝ≥0) : Prop where
  measurable : Measurable L
  hasLaw : HasLaw (fun ω ↦ L ω - B T ω) (gaussianReal 0 v) P
  indep : Indep (MeasurableSpace.comap (fun ω ↦ L ω - B T ω) inferInstance) (⨆ t, 𝓕 t) P

private lemma informationDrift_eq (B : ℝ≥0 → Ω → ℝ) (L : Ω → ℝ) (T v s : ℝ≥0) (ω : Ω) :
    informationDrift B L T v s ω = signalGain T v s * (L ω - B s ω) := by
  unfold informationDrift signalGain
  split_ifs <;> ring

private lemma measurable_signalGain (T v : ℝ≥0) : Measurable (signalGain T v) :=
  Measurable.ite measurableSet_Iio (by fun_prop) measurable_const

private lemma measurable_informationDrift {B : ℝ≥0 → Ω → ℝ} (hB : ∀ s, Measurable (B s))
    (hBc : ∀ ω, Continuous fun s ↦ B s ω) {L : Ω → ℝ} (hL : Measurable L) (T v : ℝ≥0) :
    Measurable (Function.uncurry (informationDrift B L T v)) := by
  have h : Function.uncurry (informationDrift B L T v)
      = fun p : ℝ≥0 × Ω ↦ signalGain T v p.1 * (L p.2 - B p.1 p.2) :=
    funext fun p ↦ informationDrift_eq B L T v p.1 p.2
  rw [h]
  exact ((measurable_signalGain T v).comp measurable_fst).mul
    ((hL.comp measurable_snd).sub (measurable_uncurry_of_continuous_of_measurable hBc hB))

/-- The time integral of the drift is adapted when the signal is known from the start. -/
private lemma measurable_driftPath {𝓗 : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {L : Ω → ℝ}
    (hB : StronglyAdapted 𝓗 B) (hBc : ∀ ω, Continuous fun s ↦ B s ω)
    (hL : ∀ s, Measurable[𝓗 s] L) (T v t : ℝ≥0) :
    Measurable[𝓗 t] (driftPath (informationDrift B L T v) t) := by
  have h1 : IsStronglyProgressive 𝓗 fun s ω ↦ L ω - B s ω :=
    StronglyAdapted.isStronglyProgressive_of_continuous
      (fun s ↦ (hL s).stronglyMeasurable.sub (hB s)) fun ω ↦ continuous_const.sub (hBc ω)
  have h2 : IsStronglyProgressive 𝓗 fun s (_ : Ω) ↦ signalGain T v s := fun i ↦
    (((measurable_signalGain T v).comp measurable_subtype_coe).stronglyMeasurable).comp_measurable
      (@measurable_fst _ _ _ (𝓗 i))
  have h3 : IsStronglyProgressive 𝓗 (informationDrift B L T v) := by
    have h := h2.mul h1
    simp only [← informationDrift_eq] at h
    exact h
  exact (stronglyAdapted_driftPath_of_isStronglyProgressive h3 t).measurable

/-! ### Time integrals of the covariances -/

/-- A time integral over `(0, t]` of a function that vanishes from `T` on. -/
private lemma setIntegral_eq_intervalIntegral {T t : ℝ≥0} {F : ℝ≥0 → ℝ} {k : ℝ → ℝ}
    (h0 : ∀ s, T ≤ s → F s = 0) (h : ∀ s, s < min T t → F s = k s) :
    ∫ s in Ioc 0 t, F s ∂timeMeasure = ∫ x in (0 : ℝ)..(min T t : ℝ≥0), k x := by
  rw [← NNReal.coe_zero, ← setIntegral_timeMeasure_Ioc_eq_intervalIntegral zero_le k,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
      (Ioc_subset_Ioc_right (min_le_right T t)) fun s hs ↦ h0 s ?_]
  · refine setIntegral_congr_ae measurableSet_Ioc ?_
    have hne : ∀ᵐ s ∂timeMeasure, s ≠ min T t := by
      rw [ae_iff]
      simpa only [not_not, Set.ofPred_eq_eq_singleton] using timeMeasure_singleton (min T t)
    filter_upwards [hne] with s hs hs'
    exact h s (lt_of_le_of_ne hs'.2 hs)
  · by_contra hsT
    exact hs.2 ⟨hs.1.1, le_min (not_le.1 hsT).le hs.1.2⟩

/-- The double integral of `1/(c − min x s)` over `[0, m]²` is twice the integral of
`(m − x)/(c − x) = 1 − (c − m)/(c − x)`, also for `m = c`. -/
lemma integral_integral_inv_sub_min {c m : ℝ} (h0 : 0 ≤ m) (h : m ≤ c) :
    ∫ s in (0 : ℝ)..m, ∫ x in (0 : ℝ)..m, (c - min x s)⁻¹
      = 2 * ∫ x in (0 : ℝ)..m, (1 - (c - m) * (c - x)⁻¹) := by
  have hinv {s : ℝ} (h0 : 0 ≤ s) (h : s < c) :
      ∫ x in (0 : ℝ)..s, (c - x)⁻¹ = Real.log c - Real.log (c - s) := by
    rw [intervalIntegral.integral_comp_sub_left (fun x ↦ x⁻¹) c, sub_zero,
      integral_inv_of_pos (by linarith) (by linarith), Real.log_div (by linarith) (by linarith)]
  have hlog : IntervalIntegrable (fun x ↦ Real.log (c - x)) volume 0 m := by
    simpa using (intervalIntegral.intervalIntegrable_log' (a := c) (b := c - m)).comp_sub_left c
  have hinner {s : ℝ} (hs0 : 0 ≤ s) (hs : s < m) : ∫ x in (0 : ℝ)..m, (c - min x s)⁻¹
      = (Real.log c - Real.log (c - s)) + (1 - (c - m) * (c - s)⁻¹) := by
    have hc : Continuous fun x ↦ (c - min x s)⁻¹ :=
      Continuous.inv₀ (by fun_prop) fun x ↦ by linarith [min_le_right x s]
    have hcs : c - s ≠ 0 := by linarith
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 s)
      (hc.intervalIntegrable s m)]
    congr 1
    · rw [← hinv hs0 (hs.trans_le h)]
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le hs0] at hx
      simp only [min_eq_left hx.2]
    · rw [intervalIntegral.integral_congr (g := fun _ ↦ (c - s)⁻¹) fun x hx ↦ ?_,
        intervalIntegral.integral_const, smul_eq_mul]
      · field_simp
        ring
      · rw [uIcc_of_le hs.le] at hx
        simp only [min_eq_right hx.1]
  have hne : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ m := by simp [ae_iff]
  rw [intervalIntegral.integral_congr_ae (g := fun s ↦ (Real.log c - Real.log (c - s))
    + (1 - (c - m) * (c - s)⁻¹)) ?_]
  swap
  · filter_upwards [hne] with s hs hs'
    rw [uIoc_of_le h0] at hs'
    exact hinner hs'.1.le (lt_of_le_of_ne hs'.2 hs)
  rcases h.eq_or_lt with rfl | h
  · simp only [sub_self, zero_mul, sub_zero]
    rw [intervalIntegral.integral_add (intervalIntegrable_const.sub hlog)
      intervalIntegrable_const, intervalIntegral.integral_sub intervalIntegrable_const hlog,
      intervalIntegral.integral_comp_sub_left Real.log m, integral_log]
    simp
    ring
  · have hi : IntervalIntegrable (fun x ↦ (c - m) * (c - x)⁻¹) volume 0 m :=
      (ContinuousOn.intervalIntegrable (ContinuousOn.inv₀ (by fun_prop) fun x hx ↦ by
        rw [uIcc_of_le h0] at hx
        linarith [hx.2])).const_mul _
    rw [intervalIntegral.integral_add (intervalIntegrable_const.sub hlog)
      (intervalIntegrable_const.sub hi), intervalIntegral.integral_sub intervalIntegrable_const
      hlog, intervalIntegral.integral_sub intervalIntegrable_const hi,
      intervalIntegral.integral_const_mul, hinv h0 h,
      intervalIntegral.integral_comp_sub_left Real.log c, integral_log]
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    ring

/-! ### The decomposition at time zero -/

section Core

variable {W : ℝ≥0 → Ω → ℝ} {N : Ω → ℝ} {τ v : ℝ≥0}
  (hW : IsPreBrownianReal W P) (hWm : ∀ u, Measurable (W u))
  (hWc : ∀ ω, Continuous fun u ↦ W u ω) (hNm : Measurable N)
  (hN : HasLaw N (gaussianReal 0 v) P) (hi : IndepFun (fun ω u ↦ W u ω) N P)

/-- The noisy value. -/
local notation "L₀" => fun ω ↦ W τ ω + N ω

/-- The information drift of the noisy value. -/
local notation "α₀" => informationDrift W (fun ω ↦ W τ ω + N ω) τ v

include hW hN in
/-- The mean of the product with a value of the drift. -/
private lemma integral_mul_informationDrift {V : Ω → ℝ} (hV : MemLp V 2 P) (s : ℝ≥0) :
    ∫ ω, V ω * informationDrift W (fun ω ↦ W τ ω + N ω) τ v s ω ∂P
      = signalGain τ v s * (∫ ω, (W τ ω + N ω) * V ω ∂P - ∫ ω, V ω * W s ω ∂P) := by
  have hWi (u : ℝ≥0) := (hW.isGaussianProcess.hasGaussianLaw_eval u).memLp_two
  have hmul {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
      Integrable (fun ω ↦ f ω * g ω) P := hf.integrable_mul hg
  have h (ω : Ω) : V ω * informationDrift W (fun ω ↦ W τ ω + N ω) τ v s ω
      = signalGain τ v s * ((W τ ω + N ω) * V ω - V ω * W s ω) := by
    rw [informationDrift_eq]; ring
  simp_rw [h]
  have hL : MemLp (fun ω ↦ W τ ω + N ω) 2 P := (hWi τ).add hN.hasGaussianLaw.memLp_two
  rw [integral_const_mul, integral_sub (hmul hL hV) (hmul hV (hWi s))]

include hW hN hi in
/-- The covariance of the drift with the Brownian motion. -/
private lemma integral_eval_mul_informationDrift (b s : ℝ≥0) :
    ∫ ω, W b ω * informationDrift W (fun ω ↦ W τ ω + N ω) τ v s ω ∂P
      = signalGain τ v s * (min (τ : ℝ) b - min (b : ℝ) s) := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  rw [integral_mul_informationDrift hW hN (hW.isGaussianProcess.hasGaussianLaw_eval b).memLp_two,
    integral_eval_add_noise_mul_eval hW hN hi, WienerIntegralL2.integral_mul_eval hW,
    NNReal.coe_min]

include hW hN hi in
/-- The covariance of the drift with the signal is `1` before `τ`. -/
private lemma integral_signal_mul_informationDrift {s : ℝ≥0} (hs : s < τ) :
    ∫ ω, (W τ ω + N ω) * informationDrift W (fun ω ↦ W τ ω + N ω) τ v s ω ∂P = 1 := by
  have hs' : (s : ℝ) < τ := hs
  have hc : (τ : ℝ) + v - s ≠ 0 := by linarith [v.coe_nonneg]
  have hL := hasLaw_eval_add_noise hW hN hi τ
  have hL2 : ∫ ω, (W τ ω + N ω) * (W τ ω + N ω) ∂P = (τ : ℝ) + v := by
    simpa [sq] using integral_sq_of_hasLaw_gaussianReal hL
  rw [integral_mul_informationDrift hW hN hL.hasGaussianLaw.memLp_two, hL2,
    integral_eval_add_noise_mul_eval hW hN hi, min_eq_right hs'.le, signalGain, ite_eq_left hs,
    inv_mul_cancel₀ hc]

include hW hN in
private lemma memLp_informationDrift (s : ℝ≥0) :
    MemLp (informationDrift W (fun ω ↦ W τ ω + N ω) τ v s) 2 P := by
  have hWi (u : ℝ≥0) := (hW.isGaussianProcess.hasGaussianLaw_eval u).memLp_two
  exact ((((hWi τ).add hN.hasGaussianLaw.memLp_two).sub (hWi s)).const_mul
    (signalGain τ v s)).ae_eq (ae_of_all _ fun ω ↦ (informationDrift_eq W _ τ v s ω).symm)

include hW hN hi in
/-- The covariance of two values of the drift before `τ` is `1/(τ + v − min r s)`. -/
private lemma integral_informationDrift_mul {r s : ℝ≥0} (hr : r < τ) (hs : s < τ) :
    ∫ ω, informationDrift W (fun ω ↦ W τ ω + N ω) τ v s ω
        * informationDrift W (fun ω ↦ W τ ω + N ω) τ v r ω ∂P
      = ((τ : ℝ) + v - min (r : ℝ) s)⁻¹ := by
  have hr' : (r : ℝ) < τ := hr
  have hs' : (s : ℝ) < τ := hs
  have hcr : (τ : ℝ) + v - r ≠ 0 := by linarith [v.coe_nonneg]
  have hcs : (τ : ℝ) + v - s ≠ 0 := by linarith [v.coe_nonneg]
  rw [integral_mul_informationDrift hW hN (memLp_informationDrift hW hN s),
    integral_signal_mul_informationDrift hW hN hi hs]
  simp_rw [mul_comm (informationDrift W _ τ v s _) (W r _)]
  rw [integral_eval_mul_informationDrift hW hN hi, signalGain, signalGain, ite_eq_left hr,
    ite_eq_left hs, min_eq_right hr'.le]
  rcases le_total (r : ℝ) s with h | h
  · rw [min_eq_left h, sub_self, mul_zero, sub_zero, mul_one]
  · rw [min_eq_right h]
    field_simp
    ring

include hW hN hi in
/-- **The size of the drift**: `E[α_s²] = 1/(τ + v − s)` before `τ`. -/
private lemma integral_sq_informationDrift_core {s : ℝ≥0} (hs : s < τ) :
    ∫ ω, informationDrift W (fun ω ↦ W τ ω + N ω) τ v s ω ^ 2 ∂P = ((τ : ℝ) + v - s)⁻¹ := by
  simpa only [sq, min_self] using integral_informationDrift_mul hW hN hi hs hs

include hW hN hi in
/-- The `L²` norms of the drift are integrable in time: they are `(τ + v − s)^{-1/2}`. -/
private lemma lintegral_norm_informationDrift_ne_top (δ : ℝ≥0) :
    ∫⁻ s in Ioc 0 δ, (∫⁻ ω, ‖informationDrift W (fun ω ↦ W τ ω + N ω) τ v s ω‖ₑ ^ 2 ∂P)
      ^ (1 / 2 : ℝ) ∂timeMeasure ≠ ∞ := by
  let f : ℝ → ℝ := fun x ↦ ((τ : ℝ) + v - x) ^ (-(1 / 2) : ℝ)
  have hf : IntegrableOn (fun s : ℝ≥0 ↦ f s) (Ioc 0 τ) timeMeasure := by
    refine integrableOn_timeMeasure_coe_iff.2
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le τ.2).1 ?_)
    simpa [f] using (intervalIntegral.intervalIntegrable_rpow' (a := (τ : ℝ) + v) (b := v)
      (r := -(1 / 2)) (by norm_num)).comp_sub_left ((τ : ℝ) + v) (by simp)
  have hle : ∫⁻ s in Ioc 0 δ, (∫⁻ ω, ‖informationDrift W (fun ω ↦ W τ ω + N ω) τ v s ω‖ₑ ^ 2 ∂P)
      ^ (1 / 2 : ℝ) ∂timeMeasure
      ≤ ∫⁻ s in Ioc 0 τ, ENNReal.ofReal (f s) ∂timeMeasure := by
    refine le_trans (setLIntegral_mono' (g := (Ioc 0 τ).indicator fun s ↦ ENNReal.ofReal (f s))
      (measurableSet_Ioc : MeasurableSet (Ioc 0 δ)) fun s hs ↦ ?_)
      ((setLIntegral_le_lintegral _ _).trans_eq (lintegral_indicator measurableSet_Ioc _))
    rcases lt_or_ge s τ with hsτ | hsτ
    · have hs' : (s : ℝ) < τ := hsτ
      have hc : 0 < (τ : ℝ) + v - s := by linarith [v.coe_nonneg]
      have h1 : ∫⁻ ω, ‖informationDrift W (fun ω ↦ W τ ω + N ω) τ v s ω‖ₑ ^ 2 ∂P
          = ENNReal.ofReal ((τ : ℝ) + v - s)⁻¹ := by
        rw [← integral_sq_informationDrift_core hW hN hi hsτ, ofReal_integral_eq_lintegral_ofReal
          (memLp_informationDrift hW hN s).integrable_sq (ae_of_all _ fun ω ↦ sq_nonneg _)]
        refine lintegral_congr fun ω ↦ ?_
        rw [← eNorm_pow, Real.eNorm_of_nonneg (sq_nonneg _)]
      rw [indicator_of_mem (show s ∈ Ioc 0 τ from ⟨hs.1, hsτ.le⟩), h1,
        ENNReal.ofReal_rpow_of_pos (inv_pos.2 hc),
        Real.inv_rpow hc.le, ← Real.rpow_neg hc.le]
    · have h1 (ω : Ω) : informationDrift W (fun ω ↦ W τ ω + N ω) τ v s ω = 0 :=
        ite_eq_right hsτ.not_gt
      simp [h1]
  exact ne_top_of_le_ne_top hf.lintegral_lt_top.ne hle

include hWm hWc hNm in
private lemma measurable_informationDrift_core : Measurable (Function.uncurry α₀) :=
  measurable_informationDrift hWm hWc ((hWm τ).add hNm) τ v

include hW hWm hWc hNm hN hi in
private lemma ae_integrableOn_core (δ : ℝ≥0) :
    ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ α₀ s ω) (Ioc 0 δ) timeMeasure := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  exact ae_integrableOn_of_lintegral_ne_top (measurable_informationDrift_core hWm hWc hNm)
    (lintegral_norm_informationDrift_ne_top hW hN hi δ)

include hW hWm hWc hNm hN hi in
private lemma memLp_driftPath_core (δ : ℝ≥0) : MemLp (driftPath α₀ δ) 2 P := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  exact memLp_two_driftPath_of_lintegral_ne_top (measurable_informationDrift_core hWm hWc hNm)
    (lintegral_norm_informationDrift_ne_top hW hN hi δ)

include hW hWm hWc hNm hN hi in
/-- Fubini's theorem for the integral of the drift. -/
private lemma integral_mul_driftPath_core (δ : ℝ≥0) {V : Ω → ℝ} (hV : MemLp V 2 P) :
    ∫ ω, V ω * driftPath α₀ δ ω ∂P = ∫ s in Ioc 0 δ, ∫ ω, V ω * α₀ s ω ∂P ∂timeMeasure := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  exact integral_mul_driftPath_of_lintegral_ne_top (measurable_informationDrift_core hWm hWc hNm)
    (lintegral_norm_informationDrift_ne_top hW hN hi δ) hV

include hW hWm hWc hNm hN hi in
/-- The covariance of the signal with the integral of the drift up to `δ` is `min τ δ`. -/
private lemma integral_signal_mul_driftPath (δ : ℝ≥0) :
    ∫ ω, (W τ ω + N ω) * driftPath α₀ δ ω ∂P = min (τ : ℝ) δ := by
  have hL : MemLp L₀ 2 P :=
    (hW.isGaussianProcess.hasGaussianLaw_eval τ).memLp_two.add hN.hasGaussianLaw.memLp_two
  rw [integral_mul_driftPath_core (τ := τ) hW hWm hWc hNm hN hi δ hL,
    setIntegral_eq_intervalIntegral (T := τ) (k := fun _ ↦ 1) (fun s hs ↦ ?_) fun s hs ↦ ?_]
  · simp [NNReal.coe_min]
  · simp [informationDrift, hs.not_gt]
  · exact integral_signal_mul_informationDrift hW hN hi (hs.trans_le (min_le_left _ _))

include hW hWm hWc hNm hN hi in
/-- The covariance of `W_δ` with the integral of the drift up to `δ`. -/
private lemma integral_eval_mul_driftPath (δ : ℝ≥0) :
    ∫ ω, W δ ω * driftPath α₀ δ ω ∂P = ∫ x in (0 : ℝ)..(min τ δ : ℝ≥0),
      (1 - ((τ : ℝ) + v - (min τ δ : ℝ≥0)) * ((τ : ℝ) + v - x)⁻¹) := by
  rw [integral_mul_driftPath_core (τ := τ) hW hWm hWc hNm hN hi δ
      (hW.isGaussianProcess.hasGaussianLaw_eval δ).memLp_two,
    setIntegral_eq_intervalIntegral (T := τ) (fun s hs ↦ ?_) fun s hs ↦ ?_]
  · simp [informationDrift, hs.not_gt]
  · have hsτ : s < τ := hs.trans_le (min_le_left _ _)
    have hsδ : (s : ℝ) ≤ δ := (hs.trans_le (min_le_right _ _)).le
    have hsτ' : (s : ℝ) < τ := hsτ
    have hc : (τ : ℝ) + v - s ≠ 0 := by linarith [v.coe_nonneg]
    rw [integral_eval_mul_informationDrift hW hN hi, signalGain, ite_eq_left hsτ,
      min_eq_right hsδ, NNReal.coe_min]
    field_simp
    ring

include hW hWm hWc hNm hN hi in
/-- The mean square of the integral of the drift is twice its covariance with `W_δ`. -/
private lemma integral_driftPath_mul_self (δ : ℝ≥0) :
    ∫ ω, driftPath α₀ δ ω * driftPath α₀ δ ω ∂P = 2 * ∫ ω, W δ ω * driftPath α₀ δ ω ∂P := by
  have hmc : ((min τ δ : ℝ≥0) : ℝ) ≤ (τ : ℝ) + v := by
    rw [NNReal.coe_min]; exact (min_le_left _ _).trans (by simp)
  rw [integral_eval_mul_driftPath hW hWm hWc hNm hN hi,
    integral_mul_driftPath_core (τ := τ) hW hWm hWc hNm hN hi δ
      (memLp_driftPath_core hW hWm hWc hNm hN hi δ),
    ← integral_integral_inv_sub_min (NNReal.coe_nonneg _) hmc,
    setIntegral_eq_intervalIntegral (T := τ) (fun s hs ↦ ?_) fun s hs ↦ ?_]
  · simp [informationDrift, hs.not_gt]
  · have hsτ : s < τ := hs.trans_le (min_le_left _ _)
    simp_rw [mul_comm (driftPath α₀ δ _)]
    rw [integral_mul_driftPath_core (τ := τ) hW hWm hWc hNm hN hi δ
        (memLp_informationDrift hW hN s),
      setIntegral_eq_intervalIntegral (T := τ) (k := fun x ↦ ((τ : ℝ) + v - min x s)⁻¹)
        (fun r hr ↦ ?_) fun r hr ↦ ?_]
    · simp [informationDrift, hr.not_gt]
    · exact integral_informationDrift_mul hW hN hi (hr.trans_le (min_le_left _ _)) hsτ

include hW hWm hWc hNm hN hi in
/-- The variance of `W` without its drift at the time `δ`. -/
private lemma integral_sub_driftPath_mul_self (δ : ℝ≥0) :
    ∫ ω, (W δ ω - driftPath α₀ δ ω) * (W δ ω - driftPath α₀ δ ω) ∂P = δ := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  have hWi := (hW.isGaussianProcess.hasGaussianLaw_eval δ).memLp_two
  have hAi := memLp_driftPath_core (τ := τ) hW hWm hWc hNm hN hi δ
  have hWW : Integrable (fun ω ↦ W δ ω * W δ ω) P := hWi.integrable_mul hWi
  have hWA : Integrable (fun ω ↦ 2 * (W δ ω * driftPath α₀ δ ω)) P :=
    (hWi.integrable_mul hAi).const_mul 2
  have hAA : Integrable (fun ω ↦ driftPath α₀ δ ω * driftPath α₀ δ ω) P := hAi.integrable_mul hAi
  have h (ω : Ω) : (W δ ω - driftPath α₀ δ ω) * (W δ ω - driftPath α₀ δ ω)
      = W δ ω * W δ ω - 2 * (W δ ω * driftPath α₀ δ ω)
        + driftPath α₀ δ ω * driftPath α₀ δ ω := by ring
  simp_rw [h]
  have h1 : Integrable (fun ω ↦ W δ ω * W δ ω - 2 * (W δ ω * driftPath α₀ δ ω)) P := hWW.sub hWA
  rw [integral_add h1 hAA, integral_sub hWW hWA, integral_const_mul,
    integral_driftPath_mul_self hW hWm hWc hNm hN hi, WienerIntegralL2.integral_mul_eval hW,
    NNReal.coe_min, min_self]
  ring

include hW hWm hWc hNm hN hi in
/-- `W` without its drift is centred. -/
private lemma integral_sub_driftPath (δ : ℝ≥0) : ∫ ω, W δ ω - driftPath α₀ δ ω ∂P = 0 := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  have hAi := memLp_driftPath_core (τ := τ) hW hWm hWc hNm hN hi δ
  have hL0 : ∫ ω, (W τ ω + N ω) ∂P = 0 :=
    (hasLaw_eval_add_noise hW hN hi τ).integral_eq.trans integral_id_gaussianReal
  have h := integral_mul_driftPath_core (τ := τ) hW hWm hWc hNm hN hi δ (memLp_const (1 : ℝ))
  simp_rw [integral_mul_informationDrift hW hN (memLp_const (1 : ℝ))] at h
  simp only [mul_one, one_mul, hL0, hW.integral_eval, sub_zero, mul_zero, integral_zero] at h
  rw [integral_sub (hW.integrable_eval δ) (hAi.integrable one_le_two), hW.integral_eval, h,
    sub_zero]

include hW hWm hWc hNm hN hi in
/-- `W` without its drift at the time `δ` is jointly Gaussian with the signal: both are in the
closed linear span of the path of `W` and the noise. -/
private lemma isGaussianProcess_sub_driftPath_signal (δ : ℝ≥0) :
    IsGaussianProcess (fun b : Bool ↦
      if b then fun ω ↦ W δ ω - driftPath α₀ δ ω else L₀) P := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  have hWi := (hW.isGaussianProcess.hasGaussianLaw_eval δ).memLp_two
  have hWτ := (hW.isGaussianProcess.hasGaussianLaw_eval τ).memLp_two
  have hNi := hN.hasGaussianLaw.memLp_two
  have hAi := memLp_driftPath_core (τ := τ) hW hWm hWc hNm hN hi δ
  have h0 : ∀ o : Option ℝ≥0, ∫ ω, (o.elim N W : Ω → ℝ) ω ∂P = 0
    | none => hN.integral_eq.trans integral_id_gaussianReal
    | some u => hW.integral_eval u
  refine isGaussianProcess_of_forall_orthogonal
    (hW.isGaussianProcess.option_elim hN.hasGaussianLaw hi) h0
    (fun b ↦ by cases b <;> first | exact hWτ.add hNi | exact hWi.sub hAi) fun V hV hort ↦ ?_
  have hVW (u : ℝ≥0) : ∫ ω, V ω * W u ω ∂P = 0 := hort (some u)
  have hVL : ∫ ω, (W τ ω + N ω) * V ω ∂P = 0 := by
    have h (ω : Ω) : (W τ ω + N ω) * V ω = V ω * W τ ω + V ω * N ω := by ring
    have h1 : Integrable (fun ω ↦ V ω * W τ ω) P := hV.integrable_mul hWτ
    have h2 : Integrable (fun ω ↦ V ω * N ω) P := hV.integrable_mul hNi
    simp_rw [h]
    rw [integral_add h1 h2, hVW, show ∫ ω, V ω * N ω ∂P = 0 from hort none, add_zero]
  have hVA : ∫ ω, V ω * driftPath α₀ δ ω ∂P = 0 := by
    rw [integral_mul_driftPath_core (τ := τ) hW hWm hWc hNm hN hi δ hV]
    simp_rw [integral_mul_informationDrift hW hN hV]
    simp [hVL, hVW]
  intro b
  cases b
  · simpa [mul_comm] using hVL
  · have h1 : Integrable (fun ω ↦ V ω * W δ ω) P := hV.integrable_mul hWi
    have h2 : Integrable (fun ω ↦ V ω * driftPath α₀ δ ω) P := hV.integrable_mul hAi
    simp only [ite_true, mul_sub]
    rw [integral_sub h1 h2, hVW, hVA, sub_zero]

include hW hWm hWc hNm hN hi in
/-- **The decomposition at time zero.** Without its drift the Brownian motion has the law
`N(0, δ)` at the time `δ`, and it is independent of the signal. -/
private theorem hasLaw_indepFun_core (δ : ℝ≥0) :
    HasLaw (fun ω ↦ W δ ω - driftPath α₀ δ ω) (gaussianReal 0 δ) P ∧
      IndepFun (fun ω ↦ W δ ω - driftPath α₀ δ ω) L₀ P := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  set U : Ω → ℝ := fun ω ↦ W δ ω - driftPath α₀ δ ω with hU
  have hWi := (hW.isGaussianProcess.hasGaussianLaw_eval δ).memLp_two
  have hAi := memLp_driftPath_core (τ := τ) hW hWm hWc hNm hN hi δ
  have hUi : MemLp U 2 P := hWi.sub hAi
  have hLi : MemLp L₀ 2 P :=
    (hW.isGaussianProcess.hasGaussianLaw_eval τ).memLp_two.add hN.hasGaussianLaw.memLp_two
  have hUL : HasGaussianLaw (fun ω ↦ (U ω, W τ ω + N ω)) P := by
    simpa using (isGaussianProcess_sub_driftPath_signal hW hWm hWc hNm hN hi δ
      ).hasGaussianLaw_prodMk (s := true) (t := false)
  have hU0 : ∫ ω, U ω ∂P = 0 := integral_sub_driftPath hW hWm hWc hNm hN hi δ
  have hcov : ∫ ω, (W τ ω + N ω) * U ω ∂P = 0 := by
    have h1 : Integrable (fun ω ↦ (W τ ω + N ω) * W δ ω) P := hLi.integrable_mul hWi
    have h2 : Integrable (fun ω ↦ (W τ ω + N ω) * driftPath α₀ δ ω) P := hLi.integrable_mul hAi
    simp only [hU, mul_sub]
    rw [integral_sub h1 h2, integral_signal_mul_driftPath hW hWm hWc hNm hN hi,
      integral_eval_add_noise_mul_eval hW hN hi, sub_self]
  refine ⟨⟨hUi.aestronglyMeasurable.aemeasurable, ?_⟩,
    hUL.indepFun_of_covariance_eq_zero ?_⟩
  · have hV : Var[U; P] = δ := by
      rw [variance_of_integral_eq_zero hUi.aestronglyMeasurable.aemeasurable hU0,
        ← integral_sub_driftPath_mul_self (τ := τ) hW hWm hWc hNm hN hi δ]
      simp only [sq, hU]
    rw [hUL.fst.map_eq_gaussianReal, hU0, hV, Real.toNNReal_coe]
  · rw [covariance_eq_sub hUi hLi, hU0, zero_mul, sub_zero, ← hcov]
    simp only [Pi.mul_apply, mul_comm]

end Core

/-! ### The theorems -/

/-- **The exact future value.** `B_T` itself is a noisy signal of `B_T`, with noise variance
`0`. -/
theorem isNoisySignal_eval [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
    {T : ℝ≥0} (hB : Measurable (B T)) : IsNoisySignal B 𝓕 P (B T) T 0 where
  measurable := hB
  hasLaw := ⟨by fun_prop, by simp⟩
  indep := by
    simp only [sub_self, MeasurableSpace.comap_const]
    exact indep_bot_left _

namespace IsNoisySignal

variable {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ} {L : Ω → ℝ} {T v : ℝ≥0}

variable (h : IsNoisySignal B 𝓕 P L T v) (hB : IsFilteredPreBrownian B 𝓕 P)
  (hBc : ∀ ω, Continuous fun t ↦ B t ω)

include h hB in
/-- The Brownian motion restarted at `s` and the noise are together independent of `𝓕 s`, and
independent of each other. -/
private lemma indep_restart (s : ℝ≥0) :
    Indep (MeasurableSpace.comap (fun ω u ↦ B (s + u) ω - B s ω) inferInstance
        ⊔ MeasurableSpace.comap (fun ω ↦ L ω - B T ω) inferInstance) (𝓕 s) P ∧
      IndepFun (fun ω u ↦ B (s + u) ω - B s ω) (fun ω ↦ L ω - B T ω) P := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hm (t : ℝ≥0) : Measurable[⨆ t, 𝓕 t] (B t) :=
    (hB.stronglyAdapted t).measurable.mono (le_iSup (fun t ↦ 𝓕 t) t) le_rfl
  have hW : MeasurableSpace.comap (fun ω u ↦ B (s + u) ω - B s ω) inferInstance ≤ ⨆ t, 𝓕 t := by
    refine Measurable.comap_le ?_
    let : MeasurableSpace Ω := ⨆ t, 𝓕 t
    exact Measurable.of_eval fun u ↦ (hm (s + u)).sub (hm s)
  have hle : ⨆ t, 𝓕 t ≤ mΩ := iSup_le 𝓕.le
  have hN : MeasurableSpace.comap (fun ω ↦ L ω - B T ω) inferInstance ≤ mΩ :=
    (h.measurable.sub ((hm T).mono hle le_rfl)).comap_le
  exact ⟨indep_sup_of_indep_sup (hW.trans hle) hN (𝓕.le s) (hB.indep_randomShift s)
      (indep_of_indep_of_le_right h.indep (sup_le hW (le_iSup (fun t ↦ 𝓕 t) s))),
    ((IndepFun_iff_Indep _ _ _).2 (indep_of_indep_of_le_right h.indep hW)).symm⟩

/-- The drift after `s` is the drift of the restarted motion, whose signal is the increment of the
Brownian motion to `T` and the noise. -/
private lemma informationDrift_add (B : ℝ≥0 → Ω → ℝ) (L : Ω → ℝ) (T v s r : ℝ≥0) (ω : Ω) :
    informationDrift B L T v (s + r) ω
      = informationDrift (fun u ω ↦ B (s + u) ω - B s ω)
          (fun ω ↦ (B (s + (T - s)) ω - B s ω) + (L ω - B T ω)) (T - s) v r ω := by
  unfold informationDrift
  simp only [lt_tsub_iff_left]
  split_ifs with hr
  · have hs : s ≤ T := le_self_add.trans hr.le
    rw [add_tsub_cancel_of_le hs, NNReal.coe_sub hs, NNReal.coe_add]
    congr 1 <;> ring
  · rfl

include h hB in
/-- The whole Brownian path is independent of the noise. -/
private lemma indepFun_path_noise : IndepFun (fun ω u ↦ B u ω) (fun ω ↦ L ω - B T ω) P := by
  refine ((IndepFun_iff_Indep _ _ _).2 (indep_of_indep_of_le_right h.indep ?_)).symm
  refine Measurable.comap_le ?_
  let : MeasurableSpace Ω := ⨆ t, 𝓕 t
  exact Measurable.of_eval fun u ↦
    (hB.stronglyAdapted u).measurable.mono (le_iSup (fun t ↦ 𝓕 t) u) le_rfl

include h hB in
/-- **The size of the drift**: `E[α_s²] = 1/(T + v − s)` before `T`. -/
theorem integral_sq_informationDrift {s : ℝ≥0} (hs : s < T) :
    ∫ ω, informationDrift B L T v s ω ^ 2 ∂P = ((T : ℝ) + v - s)⁻¹ := by
  simpa using integral_sq_informationDrift_core hB.toIsPreBrownianReal h.hasLaw
    (h.indepFun_path_noise hB) hs

include h hB in
/-- **The information formula.** Half the time integral of the mean square of the drift is
`½ log((T + v)/(T + v − t))` for `t ≤ T`, `t < T + v`. -/
theorem half_integral_sq_informationDrift {t : ℝ≥0} (htT : t ≤ T) (ht : t < T + v) :
    1 / 2 * ∫ s in Ioc 0 t, ∫ ω, informationDrift B L T v s ω ^ 2 ∂P ∂timeMeasure
      = 1 / 2 * Real.log (((T : ℝ) + v) / ((T : ℝ) + v - t)) := by
  have ht' : (t : ℝ) < (T : ℝ) + v := by exact_mod_cast ht
  have ht0 : (0 : ℝ) ≤ t := t.coe_nonneg
  rw [setIntegral_eq_intervalIntegral (T := T) (k := fun x ↦ ((T : ℝ) + v - x)⁻¹)
    (fun s hs ↦ by simp [informationDrift, hs.not_gt])
    (fun s hs ↦ h.integral_sq_informationDrift hB (hs.trans_le (min_le_left _ _))),
    min_eq_right htT, intervalIntegral.integral_comp_sub_left (fun x ↦ x⁻¹), sub_zero,
    integral_inv_of_pos (by linarith) (by linarith)]

include h hB hBc in
/-- Almost every path of the drift is integrable over `(0, t]`. -/
theorem ae_integrableOn_informationDrift (t : ℝ≥0) :
    ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ informationDrift B L T v s ω) (Ioc 0 t) timeMeasure := by
  have hBm := hB.measurable_eval
  simpa using ae_integrableOn_core (τ := T) hB.toIsPreBrownianReal hBm hBc
    (h.measurable.sub (hBm T)) h.hasLaw (h.indepFun_path_noise hB) t

include h hB hBc in
/-- Almost every path of the process without its drift is continuous. -/
theorem ae_continuous_sub_driftPath :
    ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω - driftPath (informationDrift B L T v) t ω := by
  filter_upwards [h.ae_integrableOn_informationDrift hB hBc T] with ω hω
  refine (hBc ω).sub (continuous_driftPath_of_integrableOn fun t ↦ ?_)
  refine IntegrableOn.of_forall_sdiff_eq_zero (s := Ioc 0 T ∩ Ioc 0 t)
    (hω.mono_set inter_subset_left) measurableSet_Ioc fun s hs ↦
      ite_eq_right fun hsT ↦ hs.2 ⟨⟨hs.1.1, hsT.le⟩, hs.1⟩

include h hB hBc in
/-- The increment from `s` to `t` of the process without its drift is the value at `t - s` of the
same process for the Brownian motion restarted at `s`, with the signal restarted with it. -/
private lemma ae_sub_driftPath_restart {s t : ℝ≥0} (hst : s ≤ t) :
    (fun ω ↦ (B (s + (t - s)) ω - B s ω) - driftPath
        (informationDrift (fun u ω ↦ B (s + u) ω - B s ω)
          (fun ω ↦ (B (s + (T - s)) ω - B s ω) + (L ω - B T ω)) (T - s) v) (t - s) ω)
      =ᵐ[P] fun ω ↦ (B t ω - driftPath (informationDrift B L T v) t ω)
        - (B s ω - driftPath (informationDrift B L T v) s ω) := by
  filter_upwards [h.ae_integrableOn_informationDrift hB hBc t] with ω hω
  have h1 := setIntegral_timeMeasure_add_left (r := s) (t := t - s)
    (f := fun r ↦ informationDrift B L T v r ω) (by rwa [add_tsub_cancel_of_le hst])
  simp only [informationDrift_add, add_tsub_cancel_of_le hst] at h1
  simp only [driftPath, add_tsub_cancel_of_le hst] at h1 ⊢
  rw [h1]
  ring

include h hB hBc in
/-- The increments of the process without its drift: their law, and their independence of what an
observer of `𝓕` and of the signal knows. -/
private lemma hasLaw_indep_increment {s t : ℝ≥0} (hst : s ≤ t) :
    HasLaw (fun ω ↦ (B t ω - driftPath (informationDrift B L T v) t ω)
        - (B s ω - driftPath (informationDrift B L T v) s ω)) (gaussianReal 0 (t - s)) P ∧
      Indep (MeasurableSpace.comap (fun ω ↦ (B t ω - driftPath (informationDrift B L T v) t ω)
        - (B s ω - driftPath (informationDrift B L T v) s ω)) inferInstance)
        (𝓕 s ⊔ MeasurableSpace.comap L inferInstance) P := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hBm := hB.measurable_eval
  let W : ℝ≥0 → Ω → ℝ := fun u ω ↦ B (s + u) ω - B s ω
  let N : Ω → ℝ := fun ω ↦ L ω - B T ω
  have hWm (u : ℝ≥0) : Measurable (W u) := (hBm _).sub (hBm _)
  have hWc (ω : Ω) : Continuous fun u ↦ W u ω :=
    ((hBc ω).comp (continuous_const.add continuous_id)).sub continuous_const
  have hNm : Measurable N := h.measurable.sub (hBm T)
  obtain ⟨hind, hWN⟩ := h.indep_restart hB s
  let V : Ω → ℝ := fun ω ↦ W (T - s) ω + N ω
  let U : Ω → ℝ := fun ω ↦ W (t - s) ω - driftPath (informationDrift W V (T - s) v) (t - s) ω
  obtain ⟨hU, hUV⟩ : HasLaw U (gaussianReal 0 (t - s)) P ∧ IndepFun U V P :=
    hasLaw_indepFun_core (hB.toIsPreBrownianReal.shift s) hWm hWc hNm h.hasLaw hWN (t - s)
  have hUae : U =ᵐ[P] fun ω ↦ (B t ω - driftPath (informationDrift B L T v) t ω)
      - (B s ω - driftPath (informationDrift B L T v) s ω) :=
    h.ae_sub_driftPath_restart hB hBc hst
  refine ⟨hU.congr hUae.symm, indep_comap_of_ae_eq hUae ?_⟩
  have hVle : MeasurableSpace.comap V inferInstance ≤ mΩ := ((hWm _).add hNm).comap_le
  have hWNle : MeasurableSpace.comap (fun ω u ↦ B (s + u) ω - B s ω) inferInstance
      ⊔ MeasurableSpace.comap (fun ω ↦ L ω - B T ω) inferInstance ≤ mΩ :=
    sup_le (Measurable.of_eval hWm).comap_le hNm.comap_le
  -- the σ-algebra of the restarted motion and the noise
  set H : MeasurableSpace Ω := MeasurableSpace.comap (fun ω u ↦ B (s + u) ω - B s ω) inferInstance
    ⊔ MeasurableSpace.comap (fun ω ↦ L ω - B T ω) inferInstance with hH
  have hWH (u : ℝ≥0) : Measurable[H] (W u) :=
    ((measurable_pi_apply u).comp (comap_measurable fun ω u ↦ B (s + u) ω - B s ω)).mono
      le_sup_left le_rfl
  have hNH : Measurable[H] N := (comap_measurable _).mono le_sup_right le_rfl
  have hVH : Measurable[H] V := (hWH _).add hNH
  have hUH : Measurable[H] U := by
    refine (hWH _).sub ?_
    exact measurable_driftPath (𝓗 := Filtration.const ℝ≥0 H hWNle)
      (fun u ↦ (hWH u).stronglyMeasurable) hWc (fun _ ↦ hVH) _ _ _
  have hUVs : Indep (MeasurableSpace.comap V inferInstance ⊔ 𝓕 s)
      (MeasurableSpace.comap U inferInstance) P := by
    refine indep_sup_of_indep_sup hVle (𝓕.le s) (hUH.comap_le.trans hWNle)
      ((IndepFun_iff_Indep _ _ _).1 hUV.symm) ?_
    exact (indep_of_indep_of_le_left hind (sup_le hVH.comap_le hUH.comap_le)).symm
  refine (indep_of_indep_of_le_left hUVs (sup_le le_sup_right ?_)).symm
  -- the signal is `V` plus a value of the Brownian motion known at `s`
  have hL : L = fun ω ↦ V ω + B (min s T) ω := by
    funext ω
    simp only [V, W, N]
    rcases le_total s T with hs | hs
    · rw [add_tsub_cancel_of_le hs, min_eq_left hs]; ring
    · rw [tsub_eq_zero_of_le hs, add_zero, min_eq_right hs]; ring
  refine Measurable.comap_le ?_
  rw [hL]
  exact ((comap_measurable V).mono le_sup_left le_rfl).add
    (((hB.stronglyAdapted _).mono (𝓕.mono (min_le_left s T))).measurable.mono le_sup_right le_rfl)

include h hB hBc in
/-- **The drift from initial information.** Let `L` be a noisy signal of the future value `B_T` of
a Brownian motion on the filtration `𝓕`. For an observer who knows `L` from the start, on the
filtration `𝓕 ∨ σ(L)`, the process `B_t − ∫₀ᵗ α_s ds` with the drift `α_s = (L − B_s)/(T + v − s)`
before `T` is a Brownian motion. It is one on all of `[0, ∞)`, also for the exact value
`L = B_T`, where the drift is unbounded near `T`. -/
theorem isFilteredPreBrownian_sub_driftPath :
    IsFilteredPreBrownian (fun t ω ↦ B t ω - driftPath (informationDrift B L T v) t ω)
      (𝓕 ⊔ Filtration.const ℝ≥0 (MeasurableSpace.comap L inferInstance) h.measurable.comap_le)
      P := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hBm := hB.measurable_eval
  set 𝒢 := 𝓕 ⊔ Filtration.const ℝ≥0 (MeasurableSpace.comap L inferInstance) h.measurable.comap_le
  have hBG (t : ℝ≥0) : Measurable[𝒢 t] (B t) :=
    (hB.stronglyAdapted t).measurable.mono (show 𝓕 t ≤ 𝓕 t ⊔ _ from le_sup_left) le_rfl
  have hLG (t : ℝ≥0) : Measurable[𝒢 t] L :=
    (comap_measurable L).mono (show _ ≤ 𝓕 t ⊔ _ from le_sup_right) le_rfl
  have hadapted (t : ℝ≥0) :
      Measurable[𝒢 t] fun ω ↦ B t ω - driftPath (informationDrift B L T v) t ω :=
    (hBG t).sub (measurable_driftPath (fun s ↦ (hBG s).stronglyMeasurable) hBc hLG T v t)
  have hind (s t : ℝ≥0) (hst : s ≤ t) := (h.hasLaw_indep_increment hB hBc hst).2
  refine ⟨HasIndepIncrements.isPreBrownianReal_of_hasLaw (fun t ↦ ?_)
    (hasIndepIncrements_of_indep_past 𝒢 hadapted hind), fun t ↦ (hadapted t).stronglyMeasurable,
    hind⟩
  refine (by simpa using (h.hasLaw_indep_increment hB hBc (zero_le (a := t))).1 :
    HasLaw _ (gaussianReal 0 t) P).congr ?_
  filter_upwards [hB.eval_zero_ae_eq_zero] with ω hω
  simp [hω, driftPath_zero]

include h hB hBc in
/-- The Brownian motion of the informed observer is independent of the signal. -/
theorem indepFun_sub_driftPath_signal :
    IndepFun (fun ω t ↦ B t ω - driftPath (informationDrift B L T v) t ω) L P := by
  have h1 := (h.isFilteredPreBrownian_sub_driftPath hB hBc).indep_randomShift 0
  rw [IndepFun_iff_Indep]
  refine indep_of_indep_of_le_right (indep_comap_of_ae_eq ?_ h1)
    (show _ ≤ 𝓕 0 ⊔ _ from le_sup_right)
  filter_upwards [hB.eval_zero_ae_eq_zero] with ω hω
  funext t
  simp [randomShift, hω, driftPath_zero]

include h hB in
/-- **The mutual information.** The relative entropy of the joint law of the Brownian path up to `t`
and the signal, with respect to the product of their laws, is half the time integral of the mean
square of the drift, for `t ≤ T` and `t < T + v`. By `half_integral_sq_informationDrift` it is
`½ log((T + v)/(T + v − t))`. -/
theorem klDiv_path_signal {t : ℝ≥0} (htT : t ≤ T) (ht : t < T + v) :
    klDiv (P.map fun ω ↦ ((fun u : Iic t ↦ B u ω), L ω))
        ((P.map fun ω (u : Iic t) ↦ B u ω).prod (P.map L))
      = ENNReal.ofReal
        (1 / 2 * ∫ s in Ioc 0 t, ∫ ω, informationDrift B L T v s ω ^ 2 ∂P ∂timeMeasure) := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hBm := hB.measurable_eval
  have hNm : Measurable fun ω ↦ L ω - B T ω := h.measurable.sub (hBm T)
  obtain ⟨hind, hWN⟩ := h.indep_restart hB t
  have hX : Measurable[𝓕 t] fun ω (u : Iic t) ↦ B u ω := by
    let : MeasurableSpace Ω := 𝓕 t
    exact Measurable.of_eval fun u ↦ ((hB.stronglyAdapted u).mono (𝓕.mono u.2)).measurable
  -- what is left of the signal after `t`
  let M : Ω → ℝ := fun ω ↦ (B (t + (T - t)) ω - B t ω) + (L ω - B T ω)
  have hM (ω : Ω) : M ω = L ω - B t ω := by
    simp only [M, add_tsub_cancel_of_le htT, sub_add_sub_cancel']
  have hMm : Measurable M := ((hBm _).sub (hBm _)).add hNm
  have hMl : HasLaw M (gaussianReal 0 ((T - t) + v)) P :=
    hasLaw_eval_add_noise (hB.toIsPreBrownianReal.shift t) h.hasLaw
      hWN (T - t)
  have hLl : HasLaw L (gaussianReal 0 (T + v)) P :=
    (hasLaw_eval_add_noise hB.toIsPreBrownianReal h.hasLaw (h.indepFun_path_noise hB) T).congr
      (ae_of_all _ fun ω ↦ (add_sub_cancel (B T ω) (L ω)).symm)
  have hXM : IndepFun (fun ω (u : Iic t) ↦ B u ω) M P := by
    refine ((IndepFun_iff_Indep _ _ _).2 (indep_of_indep_of_le_left
      (indep_of_indep_of_le_right hind hX.comap_le) (Measurable.comap_le ?_))).symm
    exact (((measurable_pi_apply (T - t)).comp
      (comap_measurable fun ω u ↦ B (t + u) ω - B t ω)).mono le_sup_left le_rfl).add
      ((comap_measurable fun ω ↦ L ω - B T ω).mono le_sup_right le_rfl)
  have ha : (T - t) + v ≠ 0 := by
    rw [tsub_add_eq_add_tsub htT]
    exact (tsub_pos_of_lt ht).ne'
  rw [klDiv_map_prodMk_add_gaussian (hX.mono (𝓕.le t) le_rfl)
    (f := fun w ↦ w ⟨t, mem_Iic.2 le_rfl⟩) (measurable_pi_apply _) hMm
    (fun ω ↦ by rw [hM]; ring) hXM ha hMl hLl,
    h.half_integral_sq_informationDrift hB htT ht]
  rw [NNReal.coe_add, NNReal.coe_add, NNReal.coe_sub htT, sub_add_eq_add_sub]

end IsNoisySignal

end MathFinLib
