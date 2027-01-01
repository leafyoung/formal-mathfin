/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Brownian.SDE.ContinuousFlow
public import MathFinLib.Probability.Brownian.SDE.VolterraKernel
public import MathFinLib.Probability.Brownian.SDE.VolterraPath
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
public import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# Stochastic Volterra equations with Lipschitz coefficients

The convolution equation

`X t = g t + ∫₀ᵗ K(t - s) b(s, X s) ds + ∫₀ᵗ K(t - s) σ(s, X s) dB s`

for a finite Brownian family `B`, Lipschitz coefficients `b`, `σ`, a continuous deterministic
forcing `g` and a kernel with Hölder increments in `L²` (`IsVolterraKernel`), which may be singular
at `0`. On a filtration that contains the null sets at time zero it has a solution on `[0, ∞)`, in
the sense of `IsVolterraSolution`, with bounded moments of every order on bounded times. Any two
solutions on `[0, T]` agree almost surely at all times of `[0, T]`; no moment is assumed, and of the
kernel only that it is square integrable.

Both proofs rest on one estimate. For `p ≥ 2` and a weight `k`, the `p`-th moment of
`∫₀ᵗ k(s) β_s ds + ∫₀ᵗ k(s) γ_s dB_s` with `‖β_s‖, ‖γ_s‖ ≤ a_s` is at most a constant times
`(∫₀ᵗ k²)^{p/2 - 1} ∫₀ᵗ k(s)² E a_s^p ds`, by the Burkholder-Davis-Gundy inequality and Hölder's.
With `k(s) = K(t - s)` it makes the Picard step a contraction for the weight `e^{-β t}`, so no
Gronwall inequality for a singular kernel is needed. With `k` the difference of two translates of
`K` it gives the increments of the solution, and Kolmogorov's criterion its continuous version.

## Main results

* `rpow_lintegral_mul_le`: Hölder's inequality for a weighted integral.
* `IsVolterraSolution.ae_forall_eq_of_lipschitzWith`: pathwise uniqueness.
* `exists_isVolterraSolution_of_isLipschitzCoeff`: existence, with all moments.
* `IsVolterraSolution.exists_uniform_moment_bound`: a bound independent of the coefficient index
  for solutions with common linear growth and constant forcing.
* `IsVolterraSolution.exists_uniform_increment_bound`: an increment moment bound for such
  families with bounded deterministic-time moments, using the kernel's `L²` exponent.

## References

* [E. Abi Jaber, M. Larsson and S. Pulido, *Affine Volterra processes*][AbiJaberLarssonPulido2019],
  the increment estimate in Section 2 and Theorem 3.3
* [M. A. Berger and V. J. Mizel, *Volterra equations with Itô integrals. I*][BergerMizel1980]

## Tags

stochastic Volterra equation, singular kernel, existence and uniqueness, rough volatility,
Picard iteration, MSC 60H10, MSC 45D05
-/

@[expose] public section

noncomputable section

namespace MathFinLib.FilteredIto

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathFinLib.ItoIntegralL2 (timeMeasure timeMeasure_Ioc measurePreserving_sub_left_timeMeasure)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open MathFinLib.AdaptedDrift (driftPath)
open MathFinLib.FilteredIto.LocalIto
open scoped NNReal ENNReal

/-! ### The estimate -/

/-- **Hölder's inequality for a weighted integral**: `(∫ w f)^q ≤ (∫ w)^(q − 1) ∫ w f^q` for
`q ≥ 1`. -/
theorem rpow_lintegral_mul_le {ν : Measure ℝ≥0} {w f : ℝ≥0 → ℝ≥0∞} (hw : Measurable w)
    (hf : Measurable f) {q : ℝ} (hq : 1 ≤ q) :
    (∫⁻ s, w s * f s ∂ν) ^ q ≤ (∫⁻ s, w s ∂ν) ^ (q - 1) * ∫⁻ s, w s * f s ^ q ∂ν := by
  have h := rpow_lintegral_le_measure_univ_rpow_mul (ν.withDensity w) f hq
  rw [lintegral_withDensity_eq_lintegral_mul _ hw hf,
    lintegral_withDensity_eq_lintegral_mul _ hw (hf.pow_const q),
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
  simpa only [Pi.mul_apply] using h

variable {Ω ι J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} [Fintype ι] [Fintype J] {B : J → ℝ≥0 → Ω → ℝ}

/-- **The moment of a weighted drift and noise.** For `p ≥ 2` and `t ≤ T`, with `‖β‖, ‖γ‖ ≤ a`. -/
private theorem exists_lintegral_volterra_rpow_le (hB : IsBrownianFamily B ℱ μ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) {p : ℝ} (hp : 2 ≤ p) (T : ℝ≥0) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ t ≤ T, ∀ (k : ℝ≥0 → ℝ) (β : ℝ≥0 → Ω → ι → ℝ)
      (γ : ℝ≥0 → Ω → ι → J → ℝ) (a : ℝ≥0 → Ω → ℝ≥0∞), Measurable k →
      Measurable (Function.uncurry a) → (∀ s ω, ‖β s ω‖ₑ ≤ a s ω) → (∀ s ω, ‖γ s ω‖ₑ ≤ a s ω) →
      ∀ hγ : ∀ i j, PathwiseSquareIntegrable ℱ t fun s ω ↦ k s * γ s ω i j,
      ∫⁻ ω, ‖fun i ↦ ∫ s in Ioc 0 t, k s * β s ω i ∂timeMeasure
          + ∑ j, localItoMod (hB.filtered j) (hγ i j) t ω‖ₑ ^ p ∂μ
        ≤ C * (∫⁻ s in Ioc 0 t, ‖k s‖ₑ ^ 2 ∂timeMeasure) ^ (p / 2 - 1)
          * ∫⁻ s in Ioc 0 t, ‖k s‖ₑ ^ 2 * ∫⁻ ω, a s ω ^ p ∂μ ∂timeMeasure := by
  have hp0 : 0 < p := two_pos.trans_le hp
  have hp1 : 1 ≤ p := one_le_two.trans hp
  set n : ℝ≥0∞ := (Fintype.card ι : ℝ≥0∞) with hn
  set m : ℝ≥0∞ := (Fintype.card J : ℝ≥0∞) with hm
  set c₁ : ℝ≥0∞ := 2 ^ (p - 1) with hc₁
  set c₂ : ℝ≥0∞ := (T : ℝ≥0∞) ^ (p / 2) with hc₂
  set c₃ : ℝ≥0∞ := n ^ (p - 1) with hc₃
  set c₄ : ℝ≥0∞ := (bdgConst p : ℝ≥0∞) * m ^ (p / 2) with hc₄
  have hc₄t : c₄ ≠ ∞ := ENNReal.mul_ne_top ENNReal.coe_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) (ENNReal.natCast_ne_top _))
  have hc₃t : c₃ ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by linarith) (ENNReal.natCast_ne_top _)
  refine ⟨c₁ * (c₂ + c₃ * (n * c₄)), ?_, fun t ht k β γ a hk ha hβ hγa hγ ↦ ?_⟩
  · exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofNat_ne_top)
      (ENNReal.add_ne_top.2 ⟨ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.coe_ne_top,
        ENNReal.mul_ne_top hc₃t (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hc₄t)⟩)
  set W : ℝ≥0∞ := ∫⁻ s in Ioc 0 t, ‖k s‖ₑ ^ 2 ∂timeMeasure with hW
  set W' : ℝ≥0∞ := W ^ (p / 2 - 1) with hW'
  let P (ω : Ω) : ℝ≥0∞ := ∫⁻ s in Ioc 0 t, ‖k s‖ₑ ^ 2 * a s ω ^ p ∂timeMeasure
  let Q (ω : Ω) : ℝ≥0∞ := ∫⁻ s in Ioc 0 t, ‖k s‖ₑ ^ 2 * a s ω ^ 2 ∂timeMeasure
  have hk2 : Measurable fun s ↦ ‖k s‖ₑ ^ 2 := hk.eNorm.pow_const 2
  have has (ω : Ω) : Measurable fun s ↦ a s ω := ha.comp (measurable_id.prodMk measurable_const)
  have hPz : Measurable fun z : ℝ≥0 × Ω ↦ ‖k z.1‖ₑ ^ 2 * a z.1 z.2 ^ p :=
    (hk2.comp measurable_fst).mul (ha.pow_const p)
  have hPm : Measurable P := hPz.lintegral_prod_left'
  have hQP (ω : Ω) : Q ω ^ (p / 2) ≤ W' * P ω := by
    refine (rpow_lintegral_mul_le hk2 ((has ω).pow_const 2) (by linarith : 1 ≤ p / 2)).trans_eq ?_
    have h (s : ℝ≥0) : (a s ω ^ 2) ^ (p / 2) = a s ω ^ p := by
      rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
      congr 1
      ring
    simp only [h, hW', hW, P]
  -- the noise
  let N (i : ι) : ℝ≥0 → Ω → ℝ := fun u ω ↦ ∑ j, localItoMod (hB.filtered j) (hγ i j) u ω
  have hNm (i : ι) : Measurable fun ω ↦ ‖N i t ω‖ₑ ^ p := by
    refine (Measurable.eNorm ?_).pow_const p
    exact Finset.measurable_fun_sum _ fun j _ ↦ (((localItoMod_isStronglyPredictable
      (hB.filtered j) (hBc j) (hγ i j)).stronglyAdapted t).mono (ℱ.le t)).measurable
  have hM (i : ι) : ∫⁻ ω, ‖N i t ω‖ₑ ^ p ∂μ ≤ c₄ * (W' * ∫⁻ ω, P ω ∂μ) := by
    have hN : HasItoDifferential hB t (N i) (fun _ _ ↦ 0) fun j s ω ↦ k s * γ s ω i j :=
      HasItoDifferential.of_eq (x := fun _ ↦ 0) measurable_const (.const 0) (hγ i)
        (fun _ ↦ ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl)
        (ae_of_all _ fun ω s _ ↦ by simp [N, driftPath])
    have hN0 : ∀ᵐ ω ∂μ, N i 0 ω = 0 := by
      filter_upwards [ae_all_iff.2 fun j ↦
        localItoMod_zero_ae (hB.filtered j) (hBc j) (hγ i j)] with ω h
      exact Finset.sum_eq_zero fun j _ ↦ h j
    calc ∫⁻ ω, ‖N i t ω‖ₑ ^ p ∂μ
      _ ≤ ∫⁻ ω, runningSup (fun s ↦ N i s ω - N i 0 ω) t ^ p ∂μ := by
          refine lintegral_mono_ae (hN0.mono fun ω h ↦ ENNReal.rpow_le_rpow ?_ hp0.le)
          simpa only [h, sub_zero] using
            enorm_le_runningSup (fun s ↦ N i s ω - N i 0 ω) (le_refl t)
      _ ≤ bdgConst p * ∫⁻ ω, (∫⁻ s in Ioc 0 t, ∑ j, ‖k s * γ s ω i j‖ₑ ^ 2
            ∂timeMeasure) ^ (p / 2) ∂μ := hN.lintegral_runningSup_sub_rpow_le hBc hp0
      _ ≤ bdgConst p * ∫⁻ ω, m ^ (p / 2) * (W' * P ω) ∂μ := by
          refine mul_le_mul' le_rfl (lintegral_mono fun ω ↦ ?_)
          have h1 : ∫⁻ s in Ioc 0 t, ∑ j, ‖k s * γ s ω i j‖ₑ ^ 2 ∂timeMeasure ≤ m * Q ω := by
            rw [← lintegral_const_mul' m _ (ENNReal.natCast_ne_top _)]
            refine lintegral_mono fun s ↦ ?_
            refine (Finset.sum_le_card_nsmul _ _ (‖k s‖ₑ ^ 2 * a s ω ^ 2) fun j _ ↦ ?_).trans_eq
              (by simp [hm])
            rw [eNorm_mul, mul_pow]
            exact mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le ((eNorm_le_iff_norm_le.2
              ((norm_le_pi_norm (γ s ω i) j).trans (norm_le_pi_norm (γ s ω) i))).trans
                (hγa s ω)) 2)
          refine (ENNReal.rpow_le_rpow h1 (by positivity)).trans ?_
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
          exact mul_le_mul' le_rfl (hQP ω)
      _ = c₄ * (W' * ∫⁻ ω, P ω ∂μ) := by
          rw [lintegral_const_mul _ (hPm.const_mul W'), lintegral_const_mul _ hPm, ← mul_assoc]
  -- the bound on each path
  have hpath (ω : Ω) : ‖fun i ↦ ∫ s in Ioc 0 t, k s * β s ω i ∂timeMeasure + N i t ω‖ₑ ^ p
      ≤ c₁ * (c₂ * (W' * P ω) + c₃ * ∑ i, ‖N i t ω‖ₑ ^ p) := by
    set D : ℝ≥0∞ := ∫⁻ s in Ioc 0 t, ‖k s‖ₑ * a s ω ∂timeMeasure with hD
    have h1 : ‖fun i ↦ ∫ s in Ioc 0 t, k s * β s ω i ∂timeMeasure + N i t ω‖ₑ
        ≤ D + ∑ i, ‖N i t ω‖ₑ := by
      rw [← edist_zero_right]
      refine edist_pi_le_iff.2 fun i ↦ ?_
      rw [Pi.zero_apply, edist_zero_right]
      refine (eNorm_add_le _ _).trans (add_le_add ?_
        (Finset.single_le_sum (f := fun i ↦ ‖N i t ω‖ₑ) (fun _ _ ↦ zero_le) (Finset.mem_univ i)))
      refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun s ↦ ?_)
      rw [eNorm_mul]
      exact mul_le_mul' le_rfl ((eNorm_le_iff_norm_le.2 (norm_le_pi_norm _ i)).trans (hβ s ω))
    have h2 : D ^ p ≤ c₂ * (W' * P ω) := by
      have h3 : D ^ (2 : ℝ) ≤ (t : ℝ≥0∞) * Q ω := by
        have h := rpow_lintegral_le_measure_univ_rpow_mul (timeMeasure.restrict (Ioc 0 t))
          (fun s ↦ ‖k s‖ₑ * a s ω) one_le_two
        rw [show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.rpow_one, Measure.restrict_apply_univ,
          timeMeasure_Ioc, NNReal.coe_zero, sub_zero, ENNReal.ofReal_coe_nnreal] at h
        have h4 (s : ℝ≥0) : (‖k s‖ₑ * a s ω) ^ (2 : ℝ) = ‖k s‖ₑ ^ 2 * a s ω ^ 2 := by
          rw [ENNReal.rpow_two, mul_pow]
        simpa only [h4] using h
      have h5 : D ^ p = (D ^ (2 : ℝ)) ^ (p / 2) := by
        rw [← ENNReal.rpow_mul]
        congr 1
        ring
      rw [h5]
      refine (ENNReal.rpow_le_rpow h3 (by positivity)).trans ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
      exact mul_le_mul' (ENNReal.rpow_le_rpow (ENNReal.coe_le_coe.2 ht) (by positivity)) (hQP ω)
    refine (ENNReal.rpow_le_rpow h1 hp0.le).trans
      ((ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp1).trans
        (mul_le_mul' le_rfl (add_le_add h2 ?_)))
    refine (ENNReal.rpow_sum_le_const_mul_sum_rpow _ _ hp1).trans_eq ?_
    rw [Finset.card_univ]
  -- integration
  have hsum : Measurable fun ω ↦ ∑ i, ‖N i t ω‖ₑ ^ p :=
    Finset.measurable_fun_sum _ fun i _ ↦ hNm i
  have hEP : ∫⁻ ω, P ω ∂μ
      = ∫⁻ s in Ioc 0 t, ‖k s‖ₑ ^ 2 * ∫⁻ ω, a s ω ^ p ∂μ ∂timeMeasure := by
    rw [lintegral_lintegral_swap (f := fun ω s ↦ ‖k s‖ₑ ^ 2 * a s ω ^ p)
      (hPz.comp measurable_swap).aemeasurable]
    refine lintegral_congr fun s ↦ ?_
    exact lintegral_const_mul _ ((ha.comp (measurable_const.prodMk measurable_id)).pow_const p)
  rw [← hEP]
  calc _ ≤ ∫⁻ ω, c₁ * (c₂ * (W' * P ω) + c₃ * ∑ i, ‖N i t ω‖ₑ ^ p) ∂μ := lintegral_mono hpath
    _ = c₁ * (c₂ * (W' * ∫⁻ ω, P ω ∂μ) + c₃ * ∑ i, ∫⁻ ω, ‖N i t ω‖ₑ ^ p ∂μ) := by
      have h1 : Measurable fun ω ↦ c₂ * (W' * P ω) := (hPm.const_mul W').const_mul c₂
      have h2 : Measurable fun ω ↦ c₂ * (W' * P ω) + c₃ * ∑ i, ‖N i t ω‖ₑ ^ p :=
        h1.add (hsum.const_mul c₃)
      rw [lintegral_const_mul _ h2, lintegral_add_left h1, lintegral_const_mul _
          (hPm.const_mul W'), lintegral_const_mul _ hPm, lintegral_const_mul _ hsum,
        lintegral_finsetSum _ fun i _ ↦ hNm i]
    _ ≤ c₁ * (c₂ * (W' * ∫⁻ ω, P ω ∂μ) + c₃ * (n * (c₄ * (W' * ∫⁻ ω, P ω ∂μ)))) := by
      refine mul_le_mul' le_rfl (add_le_add le_rfl (mul_le_mul' le_rfl ?_))
      refine (Finset.sum_le_sum fun i _ ↦ hM i).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = _ := by ring

/-! ### Uniqueness -/

/-- A function that is bounded and is at most a convolution of itself with a locally integrable
kernel vanishes. -/
private lemma eq_zero_of_le_convolution {w u : ℝ≥0 → ℝ≥0∞} (hw : Measurable w)
    (hwt : ∀ r, w r ≠ ∞) {T : ℝ≥0} (hfin : ∫⁻ r in Ioc 0 T, w r ∂timeMeasure ≠ ∞) {c M : ℝ≥0∞}
    (hc : c ≠ ∞) (hM : M ≠ ∞) (huM : ∀ t, 0 < t → t ≤ T → u t ≤ M)
    (h : ∀ t ≤ T, u t ≤ c * ∫⁻ s in Ioc 0 t, w (t - s) * u s ∂timeMeasure) :
    ∀ t, 0 < t → t ≤ T → u t = 0 := by
  obtain ⟨β, -, hβ⟩ := Volterra.exists_exp_bound_of_le_add_convolution hw hwt hfin hc
  intro t ht₀ ht
  have h₀ := hβ (A := 0) hM huM (fun s _ hs ↦ by simpa only [zero_add] using h s hs)
    t ht₀ ht
  exact nonpos_iff_eq_zero.mp (by simpa only [mul_zero, zero_mul] using h₀)

variable {hB : IsBrownianFamily B ℱ μ} {K : ℝ≥0 → ℝ} {b : ℝ≥0 → (ι → ℝ) → ι → ℝ}
  {σ : ℝ≥0 → (ι → ℝ) → ι → J → ℝ} {T : ℝ≥0}

/-- **Pathwise uniqueness for a Lipschitz convolution equation.** Let `K` be square integrable on
`(0, T]` and let `b` and `σ` be Lipschitz in the state, uniformly on `[0, T]`. Two solutions on
`[0, T]` with the same forcing, for the same Brownian family, agree almost surely at all times of
`[0, T]`. No moment is assumed, and the forcing may be random. -/
theorem IsVolterraSolution.ae_forall_eq_of_lipschitzWith {g X Y : ℝ≥0 → Ω → ι → ℝ}
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hKm : Measurable K)
    (hK : ∫⁻ r in Ioc 0 T, ‖K r‖ₑ ^ 2 ∂timeMeasure ≠ ∞)
    (hL : ∃ L : ℝ≥0, ∀ t ≤ T, LipschitzWith L (b t) ∧ LipschitzWith L (σ t))
    (hX : IsVolterraSolution hB (convCoeff K b) (convCoeff K σ) T g X)
    (hY : IsVolterraSolution hB (convCoeff K b) (convCoeff K σ) T g Y) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, X t ω = Y t ω := by
  obtain ⟨L, hL⟩ := hL
  obtain ⟨C, hCt, hC⟩ := exists_lintegral_volterra_rpow_le (ι := ι) hB hBc (p := 2) le_rfl T
  set D : ℝ≥0 → Ω → ι → ℝ := fun t ω ↦ X t ω - Y t ω with hD
  have hDa : StronglyAdapted ℱ D := fun t ↦ (hX.adapted t).sub (hY.adapted t)
  have hDc (ω : Ω) : Continuous fun t ↦ D t ω := (hX.continuous ω).sub (hY.continuous ω)
  obtain ⟨τ, hτ, hτT, hτb, hτe⟩ := exists_isStop_norm_le hDa hDc T
  have hDj : Measurable (Function.uncurry D) :=
    measurable_uncurry_of_continuous_of_measurable hDc fun t ↦ ((hDa t).mono (ℱ.le t)).measurable
  have key (n : ℕ) : ∀ t, 0 < t → t ≤ T → ∀ᵐ ω ∂μ, t ≤ τ n ω → D t ω = 0 := by
    set E : ℝ≥0 → Ω → ι → ℝ := fun s ω ↦ stopFactor (τ n) (s, ω) • D s ω with hE
    have hEj : Measurable (Function.uncurry E) :=
      ((measurable_stopFactor (hτ n)).mono ℱ.predictable_le_prod le_rfl).smul hDj
    set u : ℝ≥0 → ℝ≥0∞ := fun s ↦ ∫⁻ ω, ‖E s ω‖ₑ ^ (2 : ℝ) ∂μ with hu
    have hEle (s : ℝ≥0) (ω : Ω) (hs : 0 < s) : ‖E s ω‖ ≤ n := by
      simp only [hE, stopFactor_apply]
      split_ifs with h
      · rw [one_smul]
        exact hτb n ω s hs h
      · rw [zero_smul, norm_zero]
        exact Nat.cast_nonneg n
    have huM (s : ℝ≥0) (hs : 0 < s) (_ : s ≤ T) : u s ≤ (n : ℝ≥0∞) ^ (2 : ℝ) := by
      refine (lintegral_mono fun ω ↦ ENNReal.rpow_le_rpow ?_ two_pos.le).trans_eq (by
        rw [lintegral_const, measure_univ, mul_one])
      rw [← ofReal_norm, ← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (hEle s ω hs)
    have hstep (t : ℝ≥0) (ht : t ≤ T) : u t ≤ C * (L : ℝ≥0∞) ^ (2 : ℝ)
        * ∫⁻ s in Ioc 0 t, ‖K (t - s)‖ₑ ^ 2 * u s ∂timeMeasure := by
      set β : ℝ≥0 → Ω → ι → ℝ := fun s ω ↦
        stopFactor (τ n) (s, ω) • (b s (X s ω) - b s (Y s ω)) with hβdef
      set γ : ℝ≥0 → Ω → ι → J → ℝ := fun s ω ↦
        stopFactor (τ n) (s, ω) • (σ s (X s ω) - σ s (Y s ω)) with hγdef
      set a : ℝ≥0 → Ω → ℝ≥0∞ := fun s ω ↦ L * ‖E s ω‖ₑ with hadef
      have hle (s : ℝ≥0) (ω : Ω) (hs : s ≤ τ n ω) :
          stopFactor (τ n) (s, ω) = 1 ∧ s ≤ T :=
        ⟨by rw [stopFactor_apply, ite_eq_left hs], hs.trans (hτT n ω)⟩
      have h0 (s : ℝ≥0) (ω : Ω) (hs : ¬s ≤ τ n ω) : stopFactor (τ n) (s, ω) = 0 := by
        rw [stopFactor_apply, ite_eq_right hs]
      have hβa (s : ℝ≥0) (ω : Ω) : ‖β s ω‖ₑ ≤ a s ω := by
        by_cases hs : s ≤ τ n ω
        · obtain ⟨h1, h2⟩ := hle s ω hs
          simp only [hβdef, hadef, hE, h1, one_smul]
          exact enorm_sub_le_of_lipschitzWith (hL s h2).1 _ _
        · simp only [hβdef, h0 s ω hs, zero_smul, eNorm_zero]
          exact zero_le
      have hγa (s : ℝ≥0) (ω : Ω) : ‖γ s ω‖ₑ ≤ a s ω := by
        by_cases hs : s ≤ τ n ω
        · obtain ⟨h1, h2⟩ := hle s ω hs
          simp only [hγdef, hadef, hE, h1, one_smul]
          exact enorm_sub_le_of_lipschitzWith (hL s h2).2 _ _
        · simp only [hγdef, h0 s ω hs, zero_smul, eNorm_zero]
          exact zero_le
      have hsub (i : ι) (j : J) : PathwiseSquareIntegrable ℱ t fun s ω ↦
          convCoeff K σ t s (X s ω) i j - convCoeff K σ t s (Y s ω) i j :=
        (hX.diffusion t ht i j).sub (hY.diffusion t ht i j)
      have hγ (i : ι) (j : J) :
          PathwiseSquareIntegrable ℱ t fun s ω ↦ K (t - s) * γ s ω i j := by
        have e : (fun s ω ↦ K (t - s) * γ s ω i j) = fun s ω ↦ stopFactor (τ n) (s, ω)
            * (convCoeff K σ t s (X s ω) i j - convCoeff K σ t s (Y s ω) i j) := by
          funext s ω
          simp only [hγdef, convCoeff, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
          ring
        rw [e]
        exact (hsub i j).stopFactor_mul (hτ n)
      have ha : Measurable (Function.uncurry a) := hEj.eNorm.const_mul _
      have h1 := hC t ht (fun s ↦ K (t - s)) β γ a
        (hKm.comp (measurable_const.sub measurable_id)) ha hβa hγa hγ
      rw [show (2 : ℝ) / 2 - 1 = 0 by norm_num, ENNReal.rpow_zero, mul_one] at h1
      have h2 : ∀ᵐ ω ∂μ, t ≤ τ n ω → (fun i ↦ ∫ s in Ioc 0 t, K (t - s) * β s ω i ∂timeMeasure
          + ∑ j, localItoMod (hB.filtered j) (hγ i j) t ω) = D t ω := by
        have h3 (i : ι) (j : J) := localItoMod_sub (hB.filtered j) (hBc j)
          (hX.diffusion t ht i j) (hY.diffusion t ht i j) (hsub i j)
        have h4 (i : ι) (j : J) := localItoMod_eq_until (hB.filtered j) (hBc j) (hsub i j)
          (hγ i j) (hτ n) (ae_of_all _ fun ω s _ hs ↦ by
            simp only [hγdef, (hle s ω hs).1, convCoeff, Pi.smul_apply, Pi.sub_apply,
              smul_eq_mul, mul_sub, one_mul])
        filter_upwards [hX.equation t ht, hY.equation t ht,
          ae_all_iff.2 fun i ↦ ae_all_iff.2 (h3 i),
          ae_all_iff.2 fun i ↦ ae_all_iff.2 (h4 i)] with ω eX eY e3 e4 htτ
        funext i
        have hdrift : ∫ s in Ioc 0 t, K (t - s) * β s ω i ∂timeMeasure
            = (∫ s in Ioc 0 t, convCoeff K b t s (X s ω) i ∂timeMeasure)
              - ∫ s in Ioc 0 t, convCoeff K b t s (Y s ω) i ∂timeMeasure := by
          rw [← integral_sub (hX.drift t ht i ω) (hY.drift t ht i ω)]
          refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
          simp only [hβdef, (hle s ω (hs.2.trans htτ)).1, convCoeff, Pi.smul_apply,
            Pi.sub_apply, smul_eq_mul, mul_sub, one_mul]
        have hnoise : ∑ j, localItoMod (hB.filtered j) (hγ i j) t ω
            = (∑ j, localItoMod (hB.filtered j) (hX.diffusion t ht i j) t ω)
              - ∑ j, localItoMod (hB.filtered j) (hY.diffusion t ht i j) t ω := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by
            rw [← e4 i j t le_rfl htτ, e3 i j t le_rfl]
        simp only [hD, Pi.sub_apply]
        rw [eX i, eY i, hdrift, hnoise]
        ring
      have h5 : u t ≤ C * ∫⁻ s in Ioc 0 t, ‖K (t - s)‖ₑ ^ 2
          * ∫⁻ ω, a s ω ^ (2 : ℝ) ∂μ ∂timeMeasure := by
        refine le_trans (lintegral_mono_ae ?_) h1
        filter_upwards [h2] with ω h
        refine ENNReal.rpow_le_rpow ?_ two_pos.le
        by_cases htτ : t ≤ τ n ω
        · rw [h htτ]
          simp only [hE, (hle t ω htτ).1, one_smul, le_refl]
        · simp only [hE, h0 t ω htτ, zero_smul, eNorm_zero]
          exact zero_le
      refine h5.trans_eq ?_
      have h6 (s : ℝ≥0) : ∫⁻ ω, a s ω ^ (2 : ℝ) ∂μ = (L : ℝ≥0∞) ^ (2 : ℝ) * u s := by
        simp only [hadef, ENNReal.mul_rpow_of_nonneg _ _ two_pos.le]
        exact lintegral_const_mul' _ _
          (ENNReal.rpow_ne_top_of_nonneg two_pos.le ENNReal.coe_ne_top)
      simp only [h6, mul_left_comm _ ((L : ℝ≥0∞) ^ (2 : ℝ))]
      rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg two_pos.le ENNReal.coe_ne_top),
        mul_assoc]
    have hz := eq_zero_of_le_convolution (w := fun r ↦ ‖K r‖ₑ ^ 2) (u := u)
      (hKm.eNorm.pow_const 2) (fun _ ↦ ENNReal.pow_ne_top eNorm_ne_top) hK
      (ENNReal.mul_ne_top hCt (ENNReal.rpow_ne_top_of_nonneg two_pos.le ENNReal.coe_ne_top))
      (ENNReal.rpow_ne_top_of_nonneg two_pos.le (ENNReal.natCast_ne_top n)) huM hstep
    intro t ht0 ht
    have hm : Measurable fun ω ↦ ‖E t ω‖ₑ ^ (2 : ℝ) :=
      (hEj.comp (measurable_const.prodMk measurable_id)).eNorm.pow_const _
    filter_upwards [(lintegral_eq_zero_iff hm).1 (hz t ht0 ht)] with ω h htτ
    have h1 : ‖E t ω‖ₑ = 0 := (ENNReal.rpow_eq_zero_iff_of_pos two_pos).1 h
    rw [eNorm_eq_zero] at h1
    simpa only [hE, stopFactor_apply, ite_eq_left htτ, one_smul] using h1
  have hat (t : ℝ≥0) (ht : t ≤ T) : ∀ᵐ ω ∂μ, X t ω = Y t ω := by
    rcases (zero_le (a := t)).eq_or_lt with rfl | ht0
    · filter_upwards [hX.zero_ae hBc, hY.zero_ae hBc] with ω h1 h2
      rw [h1, h2]
    filter_upwards [ae_all_iff.2 fun n ↦ key n t ht0 ht] with ω h
    obtain ⟨n, hn⟩ := (hτe ω).exists
    exact sub_eq_zero.1 (h n (ht.trans_eq hn.symm))
  have h (i : ι) := ae_forall_eq_of_continuousOn (μ := μ) (X := fun t ω ↦ X t ω i)
    (Y := fun t ω ↦ Y t ω i) T
    (ae_of_all _ fun ω ↦ ((continuous_apply i).comp (hX.continuous ω)).continuousOn)
    (ae_of_all _ fun ω ↦ ((continuous_apply i).comp (hY.continuous ω)).continuousOn)
    (fun t ht ↦ (hat t ht).mono fun ω h ↦ congrFun h i)
  filter_upwards [ae_all_iff.2 h] with ω h t ht
  exact funext fun i ↦ h i t ht

/-! ### The integral part of the equation -/

/-- The drift and noise at a fixed time, with the diffusion integrability witness at that time. -/
private def volterraPartAt (hB : IsBrownianFamily B ℱ μ)
    {X : ℝ≥0 → Ω → ι → ℝ} {t : ℝ≥0}
    (hdiff : ∀ i j, PathwiseSquareIntegrable ℱ t fun s ω ↦ convCoeff K σ t s (X s ω) i j)
    (ω : Ω) : ι → ℝ := fun i ↦
  ∫ s in Ioc 0 t, K (t - s) * b s (X s ω) i ∂timeMeasure
    + ∑ j, localItoMod (hB.filtered j) (hdiff i j) t ω

/-- The drift and noise of the equation along a continuous adapted process. -/
private def volterraPart (hB : IsBrownianFamily B ℱ μ)
    (hc : ∀ t, PathIntegrableCoeff (convCoeff K b t) (convCoeff K σ t) t)
    {X : ℝ≥0 → Ω → ι → ℝ} (hX : StronglyAdapted ℱ X) (hXc : ∀ ω, Continuous fun t ↦ X t ω)
    (t : ℝ≥0) (ω : Ω) : ι → ℝ :=
  volterraPartAt hB (K := K) (b := b) (σ := σ) (X := X) (t := t)
    ((hc t).pathwiseSquareIntegrable hX hXc) ω

section Part

variable {hc : ∀ t, PathIntegrableCoeff (convCoeff K b t) (convCoeff K σ t) t}
  {X Y : ℝ≥0 → Ω → ι → ℝ} {hX : StronglyAdapted ℱ X} {hXc : ∀ ω, Continuous fun t ↦ X t ω}
  {hY : StronglyAdapted ℱ Y} {hYc : ∀ ω, Continuous fun t ↦ Y t ω}

private lemma stronglyAdapted_volterraPart (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hKm : Measurable K) (hb : Measurable (Function.uncurry b)) :
    StronglyAdapted ℱ fun t ω ↦ volterraPart hB hc hX hXc t ω := by
  intro t
  refine Measurable.stronglyMeasurable (@Measurable.of_eval _ _ _ (ℱ t) _ _ fun i ↦ ?_)
  refine (StronglyMeasurable.add ?_ (Finset.stronglyMeasurable_fun_sum _ fun j _ ↦
    (localItoMod_isStronglyPredictable (hB.filtered j) (hBc j)
      ((hc t).pathwiseSquareIntegrable hX hXc i j)).stronglyAdapted t)).measurable
  have h : (fun ω ↦ ∫ s in Ioc 0 t, K (t - s) * b s (X s ω) i ∂timeMeasure)
      = fun ω ↦ ∫ s in Ioc 0 t, K (t - s) * b (min s t) (X (min s t) ω) i ∂timeMeasure :=
    funext fun ω ↦ setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
      simp only [min_eq_left hs.2]
  rw [h]
  let : MeasurableSpace Ω := ℱ t
  have h1 : StronglyMeasurable (Function.uncurry fun (s : ℝ≥0) (ω : Ω) ↦ X (min s t) ω) :=
    stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
      (fun ω ↦ (hXc ω).comp (continuous_id.min continuous_const))
      (fun s ↦ (hX (min s t)).mono (ℱ.mono (min_le_right s t)))
  have h2 : Measurable fun z : Ω × ℝ≥0 ↦ b (min z.2 t) (X (min z.2 t) z.1) i :=
    (measurable_pi_apply i).comp (hb.comp ((measurable_snd.min measurable_const).prodMk
      (h1.measurable.comp measurable_swap)))
  have h3 : StronglyMeasurable fun z : Ω × ℝ≥0 ↦
      K (t - z.2) * b (min z.2 t) (X (min z.2 t) z.1) i :=
    ((hKm.comp (measurable_const.sub measurable_snd)).mul h2).stronglyMeasurable
  exact h3.integral_prod_right'

private lemma volterraPart_zero (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) :
    ∀ᵐ ω ∂μ, volterraPart hB hc hX hXc 0 ω = 0 := by
  have h (i : ι) (j : J) := localItoMod_zero_ae (hB.filtered j) (hBc j)
    ((hc 0).pathwiseSquareIntegrable hX hXc i j)
  filter_upwards [ae_all_iff.2 fun i ↦ ae_all_iff.2 (h i)] with ω h
  funext i
  simp only [volterraPart, volterraPartAt, Ioc_self, Measure.restrict_empty,
    integral_zero_measure, zero_add, Pi.zero_apply]
  exact Finset.sum_eq_zero fun j _ ↦ h i j

/-- On a probability space, the moment of a nonnegative observable bounded by linear growth
is controlled by the moment of the state and the growth constant. -/
theorem _root_.MeasureTheory.lintegral_rpow_le_of_eNorm_growth
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {X : Ω → E} {a : Ω → ℝ≥0∞} {L : ℝ≥0∞}
    {p : ℝ} (hp : 1 ≤ p) (hXm : Measurable X) (ha : ∀ ω, a ω ≤ L * (‖X ω‖ₑ + 1)) :
    ∫⁻ ω, a ω ^ p ∂μ ≤ L ^ p * 2 ^ (p - 1) * (∫⁻ ω, ‖X ω‖ₑ ^ p ∂μ + 1) := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have h (ω : Ω) : a ω ^ p ≤ L ^ p * 2 ^ (p - 1) * (‖X ω‖ₑ ^ p + 1) := by
    refine (ENNReal.rpow_le_rpow (ha ω) hp0).trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0, mul_assoc]
    refine mul_le_mul' le_rfl ((ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp).trans_eq ?_)
    rw [ENNReal.one_rpow]
  refine (lintegral_mono h).trans_eq ?_
  rw [lintegral_const_mul _ ((hXm.eNorm.pow_const p).add_const 1),
    lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]

/-- The sum of the two coefficient norms grows at most linearly. -/
private lemma enorm_coeff_le_of_lipschitzCoeff {L : ℝ≥0} (hL : LipschitzCoeff b σ T L)
    {s : ℝ≥0} (hs : s ≤ T) (x : ι → ℝ) :
    ‖b s x‖ₑ + ‖σ s x‖ₑ ≤ (2 * L : ℝ≥0∞) * (‖x‖ₑ + 1) := by
  refine (add_le_add (hL.enorm_drift_le hs x) (hL.enorm_diffusion_le hs x)).trans_eq ?_
  rw [ENNReal.coe_one]
  ring

/-- The size of the coefficients along a process. -/
private lemma exists_lintegral_coeff_rpow_le (hL : IsLipschitzCoeff b σ) {p : ℝ} (hp : 1 ≤ p)
    (T : ℝ≥0) : ∃ c : ℝ≥0∞, c ≠ ∞ ∧ ∀ X : ℝ≥0 → Ω → ι → ℝ, ∀ s ≤ T,
      Measurable (X s) → ∫⁻ ω, (‖b s (X s ω)‖ₑ + ‖σ s (X s ω)‖ₑ) ^ p ∂μ
        ≤ c * (∫⁻ ω, ‖X s ω‖ₑ ^ p ∂μ + 1) := by
  obtain ⟨L, hL⟩ := hL T
  refine ⟨(2 * L : ℝ≥0∞) ^ p * 2 ^ (p - 1), ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (zero_le_one.trans hp)
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.coe_ne_top))
    (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofNat_ne_top),
    fun X s hs hXm ↦ lintegral_rpow_le_of_eNorm_growth hp hXm
      fun ω ↦ enorm_coeff_le_of_lipschitzCoeff hL hs (X s ω)⟩

/-- A family of convolution solutions with a square-integrable kernel, constant initial state and a
common linear growth bound has uniformly bounded moments of order `p ≥ 2` on the given horizon, if
each member already has bounded moments of that order. The bound is independent of any Lipschitz
constants. Here the moments are at deterministic times, not moments of a path maximum. -/
theorem IsVolterraSolution.exists_uniform_moment_bound {Λ : Type*}
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    {β : Λ → ℝ≥0 → (ι → ℝ) → ι → ℝ} {σ' : Λ → ℝ≥0 → (ι → ℝ) → ι → J → ℝ}
    {X : Λ → ℝ≥0 → Ω → ι → ℝ} {v₀ : ι → ℝ} {N : ℝ≥0} {p : ℝ} (hp : 2 ≤ p)
    (hKm : Measurable K) (hK : ∫⁻ r in Ioc 0 N, ‖K r‖ₑ ^ 2 ∂timeMeasure ≠ ∞)
    (hb : ∀ a, Measurable (Function.uncurry (β a)))
    (hσ : ∀ a, Measurable (Function.uncurry (σ' a)))
    {L : ℝ≥0∞} (hL : L ≠ ∞)
    (hG : ∀ a s x, ‖β a s x‖ₑ + ‖σ' a s x‖ₑ ≤ L * (‖x‖ₑ + 1))
    (hX : ∀ a, IsVolterraSolution hB (convCoeff K (β a)) (convCoeff K (σ' a)) N
      (fun _ _ ↦ v₀) (X a))
    (hM : ∀ a, ∃ M : ℝ≥0∞, M ≠ ∞ ∧ ∀ t ≤ N, ∫⁻ ω, ‖X a t ω‖ₑ ^ p ∂μ ≤ M) :
    ∃ M : ℝ≥0∞, M ≠ ∞ ∧ ∀ a t, t ≤ N → ∫⁻ ω, ‖X a t ω‖ₑ ^ p ∂μ ≤ M := by
  obtain ⟨C, hC, hbdg⟩ := exists_lintegral_volterra_rpow_le (ι := ι) hB hBc hp N
  let w (r : ℝ≥0) := ‖K r‖ₑ ^ 2
  have hw : Measurable w := hKm.eNorm.pow_const 2
  let W := ∫⁻ r in Ioc 0 N, w r ∂timeMeasure
  let R : ℝ≥0∞ := 2 ^ (p - 1)
  let D := L ^ p * R
  let U := C * W ^ (p / 2 - 1) * D
  let A := R * (‖v₀‖ₑ ^ p + U * W)
  let u (a : Λ) (t : ℝ≥0) := ∫⁻ ω, ‖X a t ω‖ₑ ^ p ∂μ
  have hp₀ : 0 ≤ p := zero_le_two.trans hp
  have hR : R ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofNat_ne_top
  have hD : D ≠ ∞ := ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp₀ hL) hR
  have hU : U ≠ ∞ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top hC (ENNReal.rpow_ne_top_of_nonneg (by linarith) hK)) hD
  have hv : ‖v₀‖ₑ ^ p ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hp₀ eNorm_ne_top
  have hA : A ≠ ∞ := ENNReal.mul_ne_top hR (ENNReal.add_ne_top.2 ⟨hv, ENNReal.mul_ne_top hU hK⟩)
  have hrec (a : Λ) (t : ℝ≥0) (ht : t ≤ N) :
      u a t ≤ A + R * U * ∫⁻ s in Ioc 0 t, w (t - s) * u a s ∂timeMeasure := by
    have hXm (s : ℝ≥0) : Measurable (X a s) := (((hX a).adapted s).mono (ℱ.le s)).measurable
    have hXj : Measurable (Function.uncurry (X a)) :=
      measurable_uncurry_of_continuous_of_measurable (hX a).continuous hXm
    let v (s : ℝ≥0) (ω : Ω) := ‖β a s (X a s ω)‖ₑ + ‖σ' a s (X a s ω)‖ₑ
    have harg : Measurable fun z : ℝ≥0 × Ω ↦ (z.1, X a z.1 z.2) :=
      measurable_fst.prodMk hXj
    have hβm : Measurable (fun z : ℝ≥0 × Ω ↦ β a z.1 (X a z.1 z.2)) := (hb a).comp harg
    have hσm : Measurable (fun z : ℝ≥0 × Ω ↦ σ' a z.1 (X a z.1 z.2)) := (hσ a).comp harg
    have hvm : Measurable (Function.uncurry v) := hβm.eNorm.add hσm.eNorm
    have hvg (s : ℝ≥0) : ∫⁻ ω, v s ω ^ p ∂μ ≤ D * (u a s + 1) := by
      exact lintegral_rpow_le_of_eNorm_growth (μ := μ) (X := X a s) (a := v s) (L := L)
        (one_le_two.trans hp) (hXm s) fun ω ↦ hG a s (X a s ω)
    let d (ω : Ω) (i : ι) := (∫ s in Ioc 0 t, K (t - s) * β a s (X a s ω) i ∂timeMeasure)
      + ∑ j, localItoMod (hB.filtered j) ((hX a).diffusion t ht i j) t ω
    have he : ∀ᵐ ω ∂μ, X a t ω = v₀ + d ω := by
      filter_upwards [(hX a).equation t ht] with ω h
      funext i
      rw [h i]
      simp only [d, convCoeff, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_assoc]
    have hpart := hbdg t ht (fun s ↦ K (t - s)) (fun s ω ↦ β a s (X a s ω))
      (fun s ω ↦ σ' a s (X a s ω)) v (hKm.comp (measurable_const.sub measurable_id)) hvm
      (fun _ _ ↦ le_self_add) (fun _ _ ↦ le_add_self) ((hX a).diffusion t ht)
    have hW : ∫⁻ s in Ioc 0 t, w (t - s) ∂timeMeasure ≤ W := by
      rw [(measurePreserving_sub_left_timeMeasure t).lintegral_comp hw]
      exact lintegral_mono_set (Ioc_subset_Ioc_right ht)
    have hpart' : ∫⁻ ω, ‖d ω‖ₑ ^ p ∂μ ≤
        U * ∫⁻ s in Ioc 0 t, w (t - s) * (u a s + 1) ∂timeMeasure := by
      refine hpart.trans ?_
      have hconv : ∫⁻ s in Ioc 0 t, w (t - s) * (∫⁻ ω, v s ω ^ p ∂μ) ∂timeMeasure ≤
          D * ∫⁻ s in Ioc 0 t, w (t - s) * (u a s + 1) ∂timeMeasure := by
        rw [← lintegral_const_mul' _ _ hD]
        refine setLIntegral_mono' measurableSet_Ioc fun s _ ↦ ?_
        rw [mul_left_comm]
        exact mul_le_mul' le_rfl (hvg s)
      calc
        _ ≤ (C * W ^ (p / 2 - 1)) * (D * ∫⁻ s in Ioc 0 t, w (t - s) * (u a s + 1) ∂timeMeasure) :=
          mul_le_mul' (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hW (by linarith))) hconv
        _ = _ := by simp only [U, mul_assoc]
    have hsplit : ∫⁻ s in Ioc 0 t, w (t - s) * (u a s + 1) ∂timeMeasure ≤
        (∫⁻ s in Ioc 0 t, w (t - s) * u a s ∂timeMeasure) + W := by
      have hwm : Measurable (fun s : ℝ≥0 ↦ w (t - s)) :=
        hw.comp (measurable_const.sub measurable_id)
      simp only [mul_add, mul_one]
      rw [lintegral_add_right _ hwm]
      exact add_le_add le_rfl hW
    calc
      u a t ≤ ∫⁻ ω, R * (‖v₀‖ₑ ^ p + ‖d ω‖ₑ ^ p) ∂μ := by
        refine lintegral_mono_ae (he.mono fun ω h ↦ ?_)
        rw [h]
        exact (ENNReal.rpow_le_rpow (eNorm_add_le _ _) hp₀).trans
          (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ (one_le_two.trans hp))
      _ = R * (‖v₀‖ₑ ^ p + ∫⁻ ω, ‖d ω‖ₑ ^ p ∂μ) := by
        rw [lintegral_const_mul' _ _ hR, lintegral_add_left measurable_const, lintegral_const,
          measure_univ, mul_one]
      _ ≤ _ := by
        refine (mul_le_mul' le_rfl (add_le_add le_rfl
          (hpart'.trans (mul_le_mul' le_rfl hsplit)))).trans_eq ?_
        dsimp only [A]
        ring
  obtain ⟨k, hk, hbound⟩ := Volterra.exists_exp_bound_of_le_add_convolution hw
    (fun _ ↦ ENNReal.pow_ne_top eNorm_ne_top) hK (ENNReal.mul_ne_top hR hU)
  refine ⟨2 * A * ENNReal.ofReal (Real.exp (k * N)) + ‖v₀‖ₑ ^ p,
    ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hA)
      ENNReal.ofReal_ne_top, hv⟩, fun a t ht ↦ ?_⟩
  rcases (zero_le (a := t)).eq_or_lt with rfl | ht₀
  · have he : u a 0 = ‖v₀‖ₑ ^ p := by
      have hz : (fun ω ↦ ‖X a 0 ω‖ₑ ^ p) =ᵐ[μ] (fun _ ↦ ‖v₀‖ₑ ^ p) :=
        ((hX a).zero_ae hBc).mono fun _ h ↦ congrArg (fun x : ι → ℝ ↦ ‖x‖ₑ ^ p) h
      dsimp only [u]
      rw [lintegral_congr_ae hz, lintegral_const, measure_univ, mul_one]
    change u a 0 ≤ _
    rw [he]
    exact le_add_self
  · obtain ⟨M, hMfin, hMLe⟩ := hM a
    exact (hbound hMfin (fun t _ ht ↦ hMLe t ht) (fun t _ ht ↦ hrec a t ht) t ht₀ ht).trans
      ((mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
        (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 ht) hk)))).trans le_self_add)

/-- **The moments of the integral part** are bounded by a convolution of those of the process. -/
private lemma exists_lintegral_volterraPart_rpow_le (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hKm : Measurable K) (hL : IsLipschitzCoeff b σ) {p : ℝ} (hp : 2 ≤ p) (T : ℝ≥0)
    (hK : ∫⁻ r in Ioc 0 T, ‖K r‖ₑ ^ 2 ∂timeMeasure ≠ ∞) :
    ∃ c : ℝ≥0∞, c ≠ ∞ ∧ ∀ (X : ℝ≥0 → Ω → ι → ℝ) (hX : StronglyAdapted ℱ X)
      (hXc : ∀ ω, Continuous fun t ↦ X t ω), ∀ t ≤ T,
      ∫⁻ ω, ‖volterraPart hB hc hX hXc t ω‖ₑ ^ p ∂μ
        ≤ c * ∫⁻ s in Ioc 0 t, ‖K (t - s)‖ₑ ^ 2 * (∫⁻ ω, ‖X s ω‖ₑ ^ p ∂μ + 1) ∂timeMeasure := by
  have hp1 : 1 ≤ p := one_le_two.trans hp
  have hb : Measurable (Function.uncurry b) := by
    obtain ⟨L, hL⟩ := hL T
    exact hL.measurable_drift
  have hσ : Measurable (Function.uncurry σ) := by
    obtain ⟨L, hL⟩ := hL T
    exact hL.measurable_diffusion
  obtain ⟨C, hCt, hC⟩ := exists_lintegral_volterra_rpow_le (ι := ι) hB hBc hp T
  obtain ⟨c, hct, hc'⟩ := exists_lintegral_coeff_rpow_le (μ := μ) hL hp1 T
  set W : ℝ≥0∞ := ∫⁻ r in Ioc 0 T, ‖K r‖ₑ ^ 2 ∂timeMeasure with hW
  have hWp : W ^ (p / 2 - 1) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by linarith) hK
  refine ⟨C * W ^ (p / 2 - 1) * c, ENNReal.mul_ne_top (ENNReal.mul_ne_top hCt hWp) hct,
    fun X hX hXc t ht ↦ ?_⟩
  have hXj : Measurable (Function.uncurry X) :=
    measurable_uncurry_of_continuous_of_measurable hXc fun t ↦ ((hX t).mono (ℱ.le t)).measurable
  have hbX : Measurable fun z : ℝ≥0 × Ω ↦ b z.1 (X z.1 z.2) := hb.comp (measurable_fst.prodMk hXj)
  have hσX : Measurable fun z : ℝ≥0 × Ω ↦ σ z.1 (X z.1 z.2) := hσ.comp (measurable_fst.prodMk hXj)
  have h1 := hC t ht (fun s ↦ K (t - s)) (fun s ω ↦ b s (X s ω)) (fun s ω ↦ σ s (X s ω))
    (fun s ω ↦ ‖b s (X s ω)‖ₑ + ‖σ s (X s ω)‖ₑ) (hKm.comp (measurable_const.sub measurable_id))
    (hbX.eNorm.add hσX.eNorm) (fun _ _ ↦ le_self_add) (fun _ _ ↦ le_add_self)
    (fun i j ↦ (hc t).pathwiseSquareIntegrable hX hXc i j)
  refine h1.trans ?_
  have h2 : ∫⁻ s in Ioc 0 t, ‖K (t - s)‖ₑ ^ 2 ∂timeMeasure ≤ W := by
    rw [(measurePreserving_sub_left_timeMeasure t).lintegral_comp
      (hKm.eNorm.pow_const 2)]
    exact lintegral_mono_set (Ioc_subset_Ioc_right ht)
  have h3 : ∫⁻ s in Ioc 0 t, ‖K (t - s)‖ₑ ^ 2
        * ∫⁻ ω, (‖b s (X s ω)‖ₑ + ‖σ s (X s ω)‖ₑ) ^ p ∂μ ∂timeMeasure
      ≤ c * ∫⁻ s in Ioc 0 t, ‖K (t - s)‖ₑ ^ 2 * (∫⁻ ω, ‖X s ω‖ₑ ^ p ∂μ + 1) ∂timeMeasure := by
    rw [← lintegral_const_mul' _ _ hct]
    refine setLIntegral_mono' measurableSet_Ioc fun s hs ↦ ?_
    rw [mul_left_comm]
    exact mul_le_mul' le_rfl (hc' X s (hs.2.trans ht) ((hX s).mono (ℱ.le s)).measurable)
  rw [mul_assoc (C * W ^ (p / 2 - 1))]
  exact mul_le_mul' (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow h2 (by linarith))) h3

/-- **The difference of the integral parts** of two processes. -/
private lemma exists_lintegral_volterraPart_sub_rpow_le
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hKm : Measurable K) (hL : IsLipschitzCoeff b σ)
    {p : ℝ} (hp : 2 ≤ p) (T : ℝ≥0) (hK : ∫⁻ r in Ioc 0 T, ‖K r‖ₑ ^ 2 ∂timeMeasure ≠ ∞) :
    ∃ c : ℝ≥0∞, c ≠ ∞ ∧ ∀ (X Y : ℝ≥0 → Ω → ι → ℝ) (hX : StronglyAdapted ℱ X)
      (hXc : ∀ ω, Continuous fun t ↦ X t ω) (hY : StronglyAdapted ℱ Y)
      (hYc : ∀ ω, Continuous fun t ↦ Y t ω), ∀ t ≤ T,
      ∫⁻ ω, ‖volterraPart hB hc hX hXc t ω - volterraPart hB hc hY hYc t ω‖ₑ ^ p ∂μ
        ≤ c * ∫⁻ s in Ioc 0 t, ‖K (t - s)‖ₑ ^ 2 * ∫⁻ ω, ‖X s ω - Y s ω‖ₑ ^ p ∂μ
          ∂timeMeasure := by
  have hp0 : 0 ≤ p := zero_le_two.trans hp
  obtain ⟨L, hLc⟩ := hL T
  have hb := hLc.measurable_drift
  have hσ := hLc.measurable_diffusion
  obtain ⟨C, hCt, hC⟩ := exists_lintegral_volterra_rpow_le (ι := ι) hB hBc hp T
  set W : ℝ≥0∞ := ∫⁻ r in Ioc 0 T, ‖K r‖ₑ ^ 2 ∂timeMeasure with hW
  have hWp : W ^ (p / 2 - 1) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by linarith) hK
  have h2L : (2 * L : ℝ≥0∞) ^ p ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hp0
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.coe_ne_top)
  refine ⟨C * W ^ (p / 2 - 1) * (2 * L : ℝ≥0∞) ^ p,
    ENNReal.mul_ne_top (ENNReal.mul_ne_top hCt hWp) h2L, fun X Y hX hXc hY hYc t ht ↦ ?_⟩
  have hXj : Measurable (Function.uncurry X) :=
    measurable_uncurry_of_continuous_of_measurable hXc fun t ↦ ((hX t).mono (ℱ.le t)).measurable
  have hYj : Measurable (Function.uncurry Y) :=
    measurable_uncurry_of_continuous_of_measurable hYc fun t ↦ ((hY t).mono (ℱ.le t)).measurable
  set β : ℝ≥0 → Ω → ι → ℝ := fun s ω ↦ b s (X s ω) - b s (Y s ω) with hβ
  set γ : ℝ≥0 → Ω → ι → J → ℝ := fun s ω ↦ σ s (X s ω) - σ s (Y s ω) with hγdef
  have hβm : Measurable fun z : ℝ≥0 × Ω ↦ β z.1 z.2 :=
    (hb.comp (measurable_fst.prodMk hXj)).sub (hb.comp (measurable_fst.prodMk hYj))
  have hγm : Measurable fun z : ℝ≥0 × Ω ↦ γ z.1 z.2 :=
    (hσ.comp (measurable_fst.prodMk hXj)).sub (hσ.comp (measurable_fst.prodMk hYj))
  have hXi (i : ι) (j : J) := (hc t).pathwiseSquareIntegrable (ℱ := ℱ) hX hXc i j
  have hYi (i : ι) (j : J) := (hc t).pathwiseSquareIntegrable (ℱ := ℱ) hY hYc i j
  have e (i : ι) (j : J) : (fun s ω ↦ K (t - s) * γ s ω i j)
      = fun s ω ↦ convCoeff K σ t s (X s ω) i j - convCoeff K σ t s (Y s ω) i j := by
    funext s ω
    simp only [hγdef, convCoeff, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_sub]
  have hγ (i : ι) (j : J) : PathwiseSquareIntegrable ℱ t fun s ω ↦ K (t - s) * γ s ω i j := by
    rw [e i j]
    exact (hXi i j).sub (hYi i j)
  have h1 := hC t ht (fun s ↦ K (t - s)) β γ (fun s ω ↦ ‖β s ω‖ₑ + ‖γ s ω‖ₑ)
    (hKm.comp (measurable_const.sub measurable_id)) (hβm.eNorm.add hγm.eNorm)
    (fun _ _ ↦ le_self_add) (fun _ _ ↦ le_add_self) hγ
  have h2 : ∀ᵐ ω ∂μ, volterraPart hB hc hX hXc t ω - volterraPart hB hc hY hYc t ω
      = fun i ↦ ∫ s in Ioc 0 t, K (t - s) * β s ω i ∂timeMeasure
        + ∑ j, localItoMod (hB.filtered j) (hγ i j) t ω := by
    have h3 (i : ι) (j : J) : ∀ᵐ ω ∂μ, localItoMod (hB.filtered j) (hγ i j) t ω
        = localItoMod (hB.filtered j) (hXi i j) t ω
          - localItoMod (hB.filtered j) (hYi i j) t ω := by
      have hs : PathwiseSquareIntegrable ℱ t fun s ω ↦
          convCoeff K σ t s (X s ω) i j - convCoeff K σ t s (Y s ω) i j := (hXi i j).sub (hYi i j)
      filter_upwards [localItoMod_sub (hB.filtered j) (hBc j) (hXi i j) (hYi i j) hs,
        localItoMod_congr (hB.filtered j) (hBc j) hs (hγ i j)
          (ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ congrFun (congrFun (e i j) s) ω)] with ω h4 h5
      rw [h5 t le_rfl, h4 t le_rfl]
    filter_upwards [ae_all_iff.2 fun i ↦ ae_all_iff.2 (h3 i)] with ω h3
    funext i
    have hdrift : ∫ s in Ioc 0 t, K (t - s) * β s ω i ∂timeMeasure
        = (∫ s in Ioc 0 t, K (t - s) * b s (X s ω) i ∂timeMeasure)
          - ∫ s in Ioc 0 t, K (t - s) * b s (Y s ω) i ∂timeMeasure := by
      have hdX : IntegrableOn (fun s ↦ K (t - s) * b s (X s ω) i) (Ioc 0 t) timeMeasure :=
        (hc t).drift (hXc ω) i
      have hdY : IntegrableOn (fun s ↦ K (t - s) * b s (Y s ω) i) (Ioc 0 t) timeMeasure :=
        (hc t).drift (hYc ω) i
      rw [← integral_sub hdX hdY]
      refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
      simp only [hβ, Pi.sub_apply, mul_sub]
    simp only [volterraPart, volterraPartAt, Pi.sub_apply]
    rw [hdrift, Finset.sum_congr rfl fun j _ ↦ h3 i j, Finset.sum_sub_distrib]
    ring
  refine (lintegral_congr_ae (h2.mono fun ω h ↦ by rw [h])).trans_le (h1.trans ?_)
  have h4 : ∫⁻ s in Ioc 0 t, ‖K (t - s)‖ₑ ^ 2 ∂timeMeasure ≤ W := by
    rw [(measurePreserving_sub_left_timeMeasure t).lintegral_comp
      (hKm.eNorm.pow_const 2)]
    exact lintegral_mono_set (Ioc_subset_Ioc_right ht)
  have h5 : ∫⁻ s in Ioc 0 t, ‖K (t - s)‖ₑ ^ 2 * ∫⁻ ω, (‖β s ω‖ₑ + ‖γ s ω‖ₑ) ^ p ∂μ
        ∂timeMeasure
      ≤ (2 * L : ℝ≥0∞) ^ p * ∫⁻ s in Ioc 0 t, ‖K (t - s)‖ₑ ^ 2 * ∫⁻ ω, ‖X s ω - Y s ω‖ₑ ^ p ∂μ
        ∂timeMeasure := by
    rw [← lintegral_const_mul' _ _ h2L]
    refine setLIntegral_mono' measurableSet_Ioc fun s hs ↦ ?_
    rw [mul_left_comm]
    refine mul_le_mul' le_rfl ?_
    rw [← lintegral_const_mul' _ _ h2L]
    refine lintegral_mono fun ω ↦ ?_
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0]
    refine ENNReal.rpow_le_rpow ?_ hp0
    rw [two_mul, add_mul]
    exact add_le_add (enorm_sub_le_of_lipschitzWith (hLc.lipschitz_drift s (hs.2.trans ht)) _ _)
      (enorm_sub_le_of_lipschitzWith (hLc.lipschitz_diffusion s (hs.2.trans ht)) _ _)
  rw [mul_assoc (C * W ^ (p / 2 - 1))]
  exact mul_le_mul' (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow h4 (by linarith))) h5

end Part

/-! ### Increments -/

/-- An integrand on `(0, s]`, continued by zero, has on a longer horizon the same integral. -/
private lemma localItoMod_extend {W φ : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownian W ℱ μ)
    (hWc : ∀ ω, Continuous fun t ↦ W t ω) {s t : ℝ≥0} (hst : s ≤ t)
    (hφ : PathwiseSquareIntegrable ℱ s φ)
    (hψ : PathwiseSquareIntegrable ℱ t fun u ω ↦ stopFactor (fun _ ↦ s) (u, ω) * φ u ω) :
    ∀ᵐ ω ∂μ, localItoMod hW hψ t ω = localItoMod hW hφ s ω := by
  have h1 := localItoMod_congr hW hWc (hψ.mono_horizon hst) hφ (ae_of_all _ fun ω ↦
    (ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ by
      rw [stopFactor_apply, ite_eq_left hu.2, one_mul])
  have h2 := localItoMod_eq_of_le_horizon hW hWc (hψ.mono_horizon hst) hψ hst
  have h3 := localItoMod_stop hW hWc hψ hψ (isStop_const s) (ae_of_all _ fun ω ↦
    ae_of_all _ fun u ↦ by
      simp only [stopFactor_apply]
      split_ifs <;> simp)
  filter_upwards [h1, h2, h3] with ω h1 h2 h3
  rw [h3 t le_rfl, min_eq_right hst, ← h2 s le_rfl, h1 s le_rfl]

/-- The mean square distance of the kernel read backwards from two times. -/
private lemma lintegral_sq_kernel_sub_le (hKm : Measurable K) {C : ℝ≥0∞} {γ : ℝ} {N s t : ℝ≥0}
    (hC : ∀ h ≤ N, ∫⁻ r in Ioc 0 h, ‖K r‖ₑ ^ 2 ∂timeMeasure ≤ C * (h : ℝ≥0∞) ^ γ ∧
      ∫⁻ r in Ioc 0 N, ‖K (r + h) - K r‖ₑ ^ 2 ∂timeMeasure ≤ C * (h : ℝ≥0∞) ^ γ)
    (hst : s ≤ t) (ht : t ≤ N) :
    ∫⁻ u in Ioc 0 t, ‖K (t - u) - (Iic s).indicator (fun u ↦ K (s - u)) u‖ₑ ^ 2 ∂timeMeasure
      ≤ 2 * C * ((t - s : ℝ≥0) : ℝ≥0∞) ^ γ := by
  have hh : t - s ≤ N := tsub_le_self.trans ht
  have hF : Measurable fun r ↦ ‖K r‖ₑ ^ 2 := hKm.eNorm.pow_const 2
  have h1 : ∫⁻ u in Ioc 0 s, ‖K (t - u) - (Iic s).indicator (fun u ↦ K (s - u)) u‖ₑ ^ 2
      ∂timeMeasure ≤ C * ((t - s : ℝ≥0) : ℝ≥0∞) ^ γ := by
    have hm : Measurable fun r ↦ ‖K (r + (t - s)) - K r‖ₑ ^ 2 :=
      ((hKm.comp (measurable_add_const _)).sub hKm).eNorm.pow_const 2
    have h : ∫⁻ u in Ioc 0 s, ‖K (t - u) - (Iic s).indicator (fun u ↦ K (s - u)) u‖ₑ ^ 2
        ∂timeMeasure = ∫⁻ u in Ioc 0 s, ‖K ((s - u) + (t - s)) - K (s - u)‖ₑ ^ 2 ∂timeMeasure :=
      setLIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by
        rw [indicator_of_mem (mem_Iic.2 hu.2), add_comm, tsub_add_tsub_cancel hst hu.2]
    rw [h, (measurePreserving_sub_left_timeMeasure s).lintegral_comp hm]
    exact (lintegral_mono_set (Ioc_subset_Ioc_right (hst.trans ht))).trans (hC _ hh).2
  have h2 : ∫⁻ u in Ioc s t, ‖K (t - u) - (Iic s).indicator (fun u ↦ K (s - u)) u‖ₑ ^ 2
      ∂timeMeasure ≤ C * ((t - s : ℝ≥0) : ℝ≥0∞) ^ γ := by
    set F : ℝ≥0 → ℝ≥0∞ := (Iio (t - s)).indicator fun r ↦ ‖K r‖ₑ ^ 2 with hFdef
    have hFm : Measurable F := hF.indicator measurableSet_Iio
    calc _ ≤ ∫⁻ u in Ioc s t, F (t - u) ∂timeMeasure := by
          refine setLIntegral_mono' measurableSet_Ioc fun u hu ↦ ?_
          have h3 : t - u < t - s := tsub_lt_tsub_left_of_le hu.2 hu.1
          rw [indicator_of_notMem (notMem_Iic.2 hu.1), sub_zero, hFdef,
            indicator_of_mem (mem_Iio.2 h3)]
      _ ≤ ∫⁻ u in Ioc 0 t, F (t - u) ∂timeMeasure :=
          lintegral_mono_set (Ioc_subset_Ioc_left zero_le)
      _ = ∫⁻ r in Ioc 0 t, F r ∂timeMeasure :=
          (measurePreserving_sub_left_timeMeasure t).lintegral_comp hFm
      _ ≤ ∫⁻ r in Ioc 0 (t - s), ‖K r‖ₑ ^ 2 ∂timeMeasure := by
          rw [hFdef, lintegral_indicator measurableSet_Iio,
            Measure.restrict_restrict measurableSet_Iio]
          exact lintegral_mono_set fun r hr ↦ ⟨hr.2.1, le_of_lt hr.1⟩
      _ ≤ _ := (hC _ hh).1
  calc _ ≤ _ := lintegral_mono_set (show Ioc 0 t ⊆ Ioc 0 s ∪ Ioc s t from fun u hu ↦
        (le_or_gt u s).imp (fun h ↦ ⟨hu.1, h⟩) fun h ↦ ⟨h, hu.2⟩)
    _ ≤ _ := lintegral_union_le _ _ _
    _ ≤ C * ((t - s : ℝ≥0) : ℝ≥0∞) ^ γ + C * ((t - s : ℝ≥0) : ℝ≥0∞) ^ γ := add_le_add h1 h2
    _ = _ := by ring

/-- **The increments of the integral part** under common linear growth and moment bounds. -/
private lemma exists_lintegral_volterraPart_increment_le
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) {γ : ℝ} (hK : IsVolterraKernel K γ)
    {p : ℝ} (hp : 2 ≤ p) (N : ℝ≥0) {L M : ℝ≥0∞} (hL : L ≠ ∞) (hM : M ≠ ∞) :
    ∃ M' : ℝ≥0, ∀ {b : ℝ≥0 → (ι → ℝ) → ι → ℝ} {σ : ℝ≥0 → (ι → ℝ) → ι → J → ℝ}
      {X : ℝ≥0 → Ω → ι → ℝ},
      Measurable (Function.uncurry b) → Measurable (Function.uncurry σ) →
      (∀ u ≤ N, ∀ x, ‖b u x‖ₑ + ‖σ u x‖ₑ ≤ L * (‖x‖ₑ + 1)) →
      StronglyAdapted ℱ X → (∀ ω, Continuous fun t ↦ X t ω) →
      (∀ u ≤ N, ∫⁻ ω, ‖X u ω‖ₑ ^ p ∂μ ≤ M) →
      (∀ t ≤ N, ∀ i ω, IntegrableOn
        (fun u ↦ convCoeff K b t u (X u ω) i) (Ioc 0 t) timeMeasure) →
      ∀ (hdiff : ∀ t ≤ N, ∀ i j,
        PathwiseSquareIntegrable ℱ t fun u ω ↦ convCoeff K σ t u (X u ω) i j)
        (s t : ℝ≥0) (hst : s ≤ t) (ht : t ≤ N),
      ∫⁻ ω, ‖volterraPartAt hB (K := K) (b := b) (σ := σ) (X := X) (t := t) (hdiff t ht) ω -
        volterraPartAt hB (K := K) (b := b) (σ := σ) (X := X) (t := s) (hdiff s (hst.trans ht)) ω‖ₑ
        ^ p ∂μ ≤ M' * ((t - s : ℝ≥0) : ℝ≥0∞) ^ (γ * (p / 2)) := by
  have hp0 : 0 ≤ p := zero_le_two.trans hp
  have hp1 : 1 ≤ p := one_le_two.trans hp
  have hKm := hK.measurable
  obtain ⟨C, hCt, hC⟩ := exists_lintegral_volterra_rpow_le (ι := ι) hB hBc hp N
  let c : ℝ≥0∞ := L ^ p * 2 ^ (p - 1)
  have hct : c ≠ ∞ := ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp0 hL)
    (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofNat_ne_top)
  obtain ⟨CK, hCK⟩ := hK.bound N
  set A : ℝ≥0∞ := C * (2 * CK) ^ (p / 2) * (c * (M + 1)) with hA
  have hAt : A ≠ ∞ := ENNReal.mul_ne_top (ENNReal.mul_ne_top hCt
    (ENNReal.rpow_ne_top_of_nonneg (by positivity)
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.coe_ne_top)))
    (ENNReal.mul_ne_top hct (ENNReal.add_ne_top.2 ⟨hM, ENNReal.one_ne_top⟩))
  refine ⟨A.toNNReal, fun {b σ X} hb hσ hG hX hXc hXM hdr hdiff s t hst ht ↦ ?_⟩
  rw [ENNReal.coe_toNNReal hAt]
  have hXj : Measurable (Function.uncurry X) :=
    measurable_uncurry_of_continuous_of_measurable hXc fun t ↦ ((hX t).mono (ℱ.le t)).measurable
  have hbX : Measurable fun z : ℝ≥0 × Ω ↦ b z.1 (X z.1 z.2) := hb.comp (measurable_fst.prodMk hXj)
  have hσX : Measurable fun z : ℝ≥0 × Ω ↦ σ z.1 (X z.1 z.2) := hσ.comp (measurable_fst.prodMk hXj)
  set k : ℝ≥0 → ℝ := fun u ↦ K (t - u) - (Iic s).indicator (fun u ↦ K (s - u)) u with hk
  have hkm : Measurable k := (hKm.comp (measurable_const.sub measurable_id)).sub
    ((hKm.comp (measurable_const.sub measurable_id)).indicator measurableSet_Iic)
  have hXt (i : ι) (j : J) := hdiff t ht i j
  have hXs (i : ι) (j : J) := hdiff s (hst.trans ht) i j
  have hψ (i : ι) (j : J) : PathwiseSquareIntegrable ℱ t fun u ω ↦
      stopFactor (fun _ ↦ s) (u, ω) * convCoeff K σ s u (X u ω) i j := by
    refine ⟨(measurable_stopFactor (isStop_const s)).stronglyMeasurable.mul (hXs i j).predictable,
      fun ω ↦ ?_⟩
    have h : (fun u ↦ (stopFactor (fun _ : Ω ↦ s) (u, ω) * convCoeff K σ s u (X u ω) i j) ^ 2)
        = (Iic s).indicator fun u ↦ convCoeff K σ s u (X u ω) i j ^ 2 := by
      funext u
      rw [stopFactor_apply, indicator_apply]
      simp only [mem_Iic]
      split_ifs <;> simp
    rw [h, integrable_indicator_iff measurableSet_Iic, IntegrableOn, timeMeasureT,
      Measure.restrict_restrict measurableSet_Iic, inter_comm, Ioc_inter_Iic, min_eq_right hst]
    exact (hXs i j).integrable_sq ω
  have e (i : ι) (j : J) : (fun u ω ↦ k u * σ u (X u ω) i j)
      = fun u ω ↦ convCoeff K σ t u (X u ω) i j
        - stopFactor (fun _ ↦ s) (u, ω) * convCoeff K σ s u (X u ω) i j := by
    funext u ω
    simp only [hk, convCoeff, Pi.smul_apply, smul_eq_mul, stopFactor_apply, indicator_apply,
      mem_Iic]
    split_ifs <;> ring
  have hγ (i : ι) (j : J) : PathwiseSquareIntegrable ℱ t fun u ω ↦ k u * σ u (X u ω) i j := by
    rw [e i j]
    exact (hXt i j).sub (hψ i j)
  have h1 := hC t ht k (fun u ω ↦ b u (X u ω)) (fun u ω ↦ σ u (X u ω))
    (fun u ω ↦ ‖b u (X u ω)‖ₑ + ‖σ u (X u ω)‖ₑ) hkm (hbX.eNorm.add hσX.eNorm)
    (fun _ _ ↦ le_self_add) (fun _ _ ↦ le_add_self) hγ
  have h2 : ∀ᵐ ω ∂μ, volterraPartAt hB (K := K) (b := b) (σ := σ) (X := X) (t := t) hXt ω -
      volterraPartAt hB (K := K) (b := b) (σ := σ) (X := X) (t := s) hXs ω
      = fun i ↦ ∫ u in Ioc 0 t, k u * b u (X u ω) i ∂timeMeasure
        + ∑ j, localItoMod (hB.filtered j) (hγ i j) t ω := by
    have h3 (i : ι) (j : J) : ∀ᵐ ω ∂μ, localItoMod (hB.filtered j) (hγ i j) t ω
        = localItoMod (hB.filtered j) (hXt i j) t ω
          - localItoMod (hB.filtered j) (hXs i j) s ω := by
      have hd : PathwiseSquareIntegrable ℱ t fun u ω ↦ convCoeff K σ t u (X u ω) i j
          - stopFactor (fun _ ↦ s) (u, ω) * convCoeff K σ s u (X u ω) i j :=
        (hXt i j).sub (hψ i j)
      filter_upwards [localItoMod_sub (hB.filtered j) (hBc j) (hXt i j) (hψ i j) hd,
        localItoMod_congr (hB.filtered j) (hBc j) hd (hγ i j)
          (ae_of_all _ fun ω ↦ ae_of_all _ fun u ↦ congrFun (congrFun (e i j) u) ω),
        localItoMod_extend (hB.filtered j) (hBc j) hst (hXs i j) (hψ i j)] with ω h4 h5 h6
      rw [h5 t le_rfl, h4 t le_rfl, h6]
    filter_upwards [ae_all_iff.2 fun i ↦ ae_all_iff.2 (h3 i)] with ω h3
    funext i
    have hdrift : ∫ u in Ioc 0 t, k u * b u (X u ω) i ∂timeMeasure
        = (∫ u in Ioc 0 t, K (t - u) * b u (X u ω) i ∂timeMeasure)
          - ∫ u in Ioc 0 s, K (s - u) * b u (X u ω) i ∂timeMeasure := by
      have hdt : IntegrableOn (fun u ↦ K (t - u) * b u (X u ω) i) (Ioc 0 t) timeMeasure :=
        hdr t ht i ω
      have hds : IntegrableOn (fun u ↦ K (s - u) * b u (X u ω) i) (Ioc 0 s) timeMeasure :=
        hdr s (hst.trans ht) i ω
      have hind : IntegrableOn ((Iic s).indicator fun u ↦ K (s - u) * b u (X u ω) i) (Ioc 0 t)
          timeMeasure := by
        rw [IntegrableOn, integrable_indicator_iff measurableSet_Iic, IntegrableOn,
          Measure.restrict_restrict measurableSet_Iic, inter_comm, Ioc_inter_Iic, min_eq_right hst]
        exact hds
      have h7 : ∫ u in Ioc 0 t, (Iic s).indicator (fun u ↦ K (s - u) * b u (X u ω) i) u
          ∂timeMeasure = ∫ u in Ioc 0 s, K (s - u) * b u (X u ω) i ∂timeMeasure := by
        rw [setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic, min_eq_right hst]
      rw [← h7, ← integral_sub hdt hind]
      refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
      simp only [hk, indicator_apply, mem_Iic]
      split_ifs <;> ring
    simp only [volterraPartAt, Pi.sub_apply]
    rw [hdrift, Finset.sum_congr rfl fun j _ ↦ h3 i j, Finset.sum_sub_distrib]
    ring
  refine (lintegral_congr_ae (h2.mono fun ω h ↦ by rw [h])).trans_le (h1.trans ?_)
  have h4 := lintegral_sq_kernel_sub_le hKm hCK hst ht
  set W : ℝ≥0∞ := ∫⁻ u in Ioc 0 t, ‖k u‖ₑ ^ 2 ∂timeMeasure with hW
  have h5 : ∫⁻ u in Ioc 0 t, ‖k u‖ₑ ^ 2
        * ∫⁻ ω, (‖b u (X u ω)‖ₑ + ‖σ u (X u ω)‖ₑ) ^ p ∂μ ∂timeMeasure
      ≤ W * (c * (M + 1)) := by
    rw [hW, ← lintegral_mul_const _ (hkm.eNorm.pow_const 2)]
    refine setLIntegral_mono' measurableSet_Ioc fun u hu ↦ mul_le_mul' le_rfl ?_
    have huN := hu.2.trans ht
    exact (lintegral_rpow_le_of_eNorm_growth (μ := μ) (X := X u)
      (a := fun ω ↦ ‖b u (X u ω)‖ₑ + ‖σ u (X u ω)‖ₑ)
      hp1 ((hX u).mono (ℱ.le u)).measurable (fun ω ↦ hG u huN (X u ω))).trans
      (mul_le_mul' le_rfl (add_le_add (hXM u huN) le_rfl))
  have h6 : W ^ (p / 2 - 1) * W = W ^ (p / 2) := by
    conv_rhs => rw [show p / 2 = (p / 2 - 1) + 1 by ring]
    rw [ENNReal.rpow_add_of_nonneg _ _ (by linarith) zero_le_one, ENNReal.rpow_one]
  calc C * W ^ (p / 2 - 1) * ∫⁻ u in Ioc 0 t, ‖k u‖ₑ ^ 2
          * ∫⁻ ω, (‖b u (X u ω)‖ₑ + ‖σ u (X u ω)‖ₑ) ^ p ∂μ ∂timeMeasure
      ≤ C * W ^ (p / 2 - 1) * (W * (c * (M + 1))) := mul_le_mul' le_rfl h5
    _ = C * W ^ (p / 2) * (c * (M + 1)) := by
        rw [← h6]
        ring
    _ ≤ C * (2 * CK * ((t - s : ℝ≥0) : ℝ≥0∞) ^ γ) ^ (p / 2) * (c * (M + 1)) :=
        mul_le_mul' (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow h4 (by positivity))) le_rfl
    _ = A * ((t - s : ℝ≥0) : ℝ≥0∞) ^ (γ * (p / 2)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0 ≤ p / 2), ← ENNReal.rpow_mul, hA]
        ring

/-- A family of convolution solutions with the same constant forcing, common linear growth,
and a uniform moment bound of order `p ≥ 2` has a uniform increment moment bound on `[0, T]`.
If the kernel has `L²` increment exponent `γ`, the bound is proportional to
`(t - s) ^ (γ * (p / 2))` for `s ≤ t ≤ T`. -/
theorem IsVolterraSolution.exists_uniform_increment_bound {Λ : Type*}
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    {β : Λ → ℝ≥0 → (ι → ℝ) → ι → ℝ} {σ' : Λ → ℝ≥0 → (ι → ℝ) → ι → J → ℝ}
    {X : Λ → ℝ≥0 → Ω → ι → ℝ} {v₀ : ι → ℝ} {p γ : ℝ} (hp : 2 ≤ p)
    (hK : IsVolterraKernel K γ) (hb : ∀ a, Measurable (Function.uncurry (β a)))
    (hσ : ∀ a, Measurable (Function.uncurry (σ' a))) {L M : ℝ≥0∞} (hL : L ≠ ∞)
    (hG : ∀ a u, u ≤ T → ∀ x, ‖β a u x‖ₑ + ‖σ' a u x‖ₑ ≤ L * (‖x‖ₑ + 1))
    (hX : ∀ a, IsVolterraSolution hB (convCoeff K (β a)) (convCoeff K (σ' a)) T
      (fun _ _ ↦ v₀) (X a))
    (hMfin : M ≠ ∞) (hM : ∀ a t, t ≤ T → ∫⁻ ω, ‖X a t ω‖ₑ ^ p ∂μ ≤ M) :
    ∃ C : ℝ≥0, ∀ a s t, s ≤ t → t ≤ T →
      ∫⁻ ω, ‖X a t ω - X a s ω‖ₑ ^ p ∂μ
        ≤ C * ((t - s : ℝ≥0) : ℝ≥0∞) ^ (γ * (p / 2)) := by
  obtain ⟨C, hC⟩ := exists_lintegral_volterraPart_increment_le (ι := ι) (hB := hB)
    hBc hK hp T hL hMfin
  refine ⟨C, fun a s t hst ht ↦ ?_⟩
  have hEq (u : ℝ≥0) (hu : u ≤ T) :
      ∀ᵐ ω ∂μ, X a u ω = v₀ + volterraPartAt hB (K := K) (b := β a) (σ := σ' a)
        (X := X a) (t := u) ((hX a).diffusion u hu) ω := by
    filter_upwards [(hX a).equation u hu] with ω h
    funext i
    simpa only [volterraPartAt, convCoeff, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_assoc]
      using h i
  refine (lintegral_congr_ae ?_).trans_le
    (hC (hb a) (hσ a) (hG a) (hX a).adapted (hX a).continuous (hM a)
      (hX a).drift (hX a).diffusion s t hst ht)
  filter_upwards [hEq s (hst.trans ht), hEq t ht] with ω hs he
  rw [hs, he, add_sub_add_left_eq_sub]

/-- The integral-part estimate for the Lipschitz Picard iteration. -/
private lemma exists_lintegral_volterraPart_increment_le_of_isLipschitzCoeff
    {hc : ∀ t, PathIntegrableCoeff (convCoeff K b t) (convCoeff K σ t) t}
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) {γ : ℝ} (hK : IsVolterraKernel K γ)
    (hL : IsLipschitzCoeff b σ) {p : ℝ} (hp : 2 ≤ p) (N : ℝ≥0) {M : ℝ≥0∞} (hM : M ≠ ∞) :
    ∃ C : ℝ≥0, ∀ (X : ℝ≥0 → Ω → ι → ℝ) (hX : StronglyAdapted ℱ X)
      (hXc : ∀ ω, Continuous fun t ↦ X t ω), (∀ u ≤ N, ∫⁻ ω, ‖X u ω‖ₑ ^ p ∂μ ≤ M) →
      ∀ s t, s ≤ t → t ≤ N →
      ∫⁻ ω, ‖volterraPart hB hc hX hXc t ω - volterraPart hB hc hX hXc s ω‖ₑ ^ p ∂μ
        ≤ C * ((t - s : ℝ≥0) : ℝ≥0∞) ^ (γ * (p / 2)) := by
  obtain ⟨L, hLc⟩ := hL N
  obtain ⟨C, hC⟩ := exists_lintegral_volterraPart_increment_le (ι := ι) (hB := hB)
    hBc hK hp N (L := 2 * L) (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.coe_ne_top) hM
  refine ⟨C, fun X hX hXc hXM s t hst ht ↦ ?_⟩
  exact hC hLc.measurable_drift hLc.measurable_diffusion
    (fun _ hu x ↦ enorm_coeff_le_of_lipschitzCoeff hLc hu x) hX hXc hXM
    (fun u _ i ω ↦ (hc u).drift (hXc ω) i)
    (fun u _ ↦ (hc u).pathwiseSquareIntegrable hX hXc) s t hst ht

/-! ### Existence -/

/-- **Existence with moments of one order** `p`, large enough for the continuity of the paths. -/
private theorem exists_volterraSolution_rpow (hB : IsBrownianFamily B ℱ μ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (h0 : nullsAlg mΩ μ ≤ ℱ 0) {γ : ℝ}
    (hK : IsVolterraKernel K γ) (hL : IsLipschitzCoeff b σ)
    (hc : ∀ t, PathIntegrableCoeff (convCoeff K b t) (convCoeff K σ t) t) {g : ℝ≥0 → ι → ℝ}
    (hg : Continuous g) {p : ℝ} (hp : 2 ≤ p) (hpγ : 1 < γ * (p / 2)) :
    ∃ (X : ℝ≥0 → Ω → ι → ℝ) (hX : StronglyAdapted ℱ X) (hXc : ∀ ω, Continuous fun t ↦ X t ω),
      (∀ t, ∀ᵐ ω ∂μ, X t ω = g t + volterraPart hB hc hX hXc t ω) ∧
      ∀ T : ℝ≥0, ∃ M : ℝ≥0∞, M ≠ ∞ ∧ ∀ t ≤ T, ∫⁻ ω, ‖X t ω‖ₑ ^ p ∂μ ≤ M := by
  have hp0 : 0 < p := two_pos.trans_le hp
  have hp1 : 1 ≤ p := one_le_two.trans hp
  have hKm := hK.measurable
  have hb : Measurable (Function.uncurry b) := by
    obtain ⟨L, h⟩ := hL 0
    exact h.measurable_drift
  have hw : Measurable fun r ↦ ‖K r‖ₑ ^ 2 := hKm.eNorm.pow_const 2
  have hwt (r : ℝ≥0) : ‖K r‖ₑ ^ 2 ≠ ∞ := ENNReal.pow_ne_top eNorm_ne_top
  have htwo : (2 : ℝ≥0∞) ^ (p - 1) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofNat_ne_top
  -- the processes with bounded moments, and one step of the iteration
  let Mom (X : ℝ≥0 → Ω → ι → ℝ) : Prop :=
    ∀ T : ℝ≥0, ∃ M : ℝ≥0∞, M ≠ ∞ ∧ ∀ t ≤ T, ∫⁻ ω, ‖X t ω‖ₑ ^ p ∂μ ≤ M
  have hgb (T : ℝ≥0) : ∃ G : ℝ≥0∞, G ≠ ∞ ∧ ∀ t ≤ T, ‖g t‖ₑ ^ p ≤ G := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
      hg.continuousOn
    refine ⟨ENNReal.ofReal C ^ p, ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top,
      fun t ht ↦ ENNReal.rpow_le_rpow ?_ hp0.le⟩
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hC t ⟨zero_le, ht⟩)
  have hadd (x y : ι → ℝ) : ‖x + y‖ₑ ^ p ≤ 2 ^ (p - 1) * (‖x‖ₑ ^ p + ‖y‖ₑ ^ p) :=
    (ENNReal.rpow_le_rpow (eNorm_add_le _ _) hp0.le).trans
      (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp1)
  have hsubr (x y : ι → ℝ) : ‖x - y‖ₑ ^ p ≤ 2 ^ (p - 1) * (‖x‖ₑ ^ p + ‖y‖ₑ ^ p) :=
    (ENNReal.rpow_le_rpow eNorm_sub_le hp0.le).trans
      (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp1)
  have hvm {X : ℝ≥0 → Ω → ι → ℝ} (hX : StronglyAdapted ℱ X)
      (hXc : ∀ ω, Continuous fun t ↦ X t ω) (t : ℝ≥0) :
      Measurable fun ω ↦ volterraPart hB hc hX hXc t ω :=
    ((stronglyAdapted_volterraPart hBc hKm hb t).mono (ℱ.le t)).measurable
  -- the bound for the image of a process
  have himg (T : ℝ≥0) : ∃ A c : ℝ≥0∞, A ≠ ∞ ∧ c ≠ ∞ ∧ ∀ (X : ℝ≥0 → Ω → ι → ℝ)
      (hX : StronglyAdapted ℱ X) (hXc : ∀ ω, Continuous fun t ↦ X t ω), ∀ t ≤ T,
      ∫⁻ ω, ‖g t + volterraPart hB hc hX hXc t ω‖ₑ ^ p ∂μ
        ≤ A + c * ∫⁻ s in Ioc 0 t, ‖K (t - s)‖ₑ ^ 2 * ∫⁻ ω, ‖X s ω‖ₑ ^ p ∂μ ∂timeMeasure := by
    obtain ⟨c, hct, hc'⟩ := exists_lintegral_volterraPart_rpow_le (ℱ := ℱ) (hB := hB) (hc := hc)
      hBc hKm hL hp T (hK.lintegral_sq_ne_top T)
    obtain ⟨G, hGt, hG⟩ := hgb T
    set W : ℝ≥0∞ := ∫⁻ r in Ioc 0 T, ‖K r‖ₑ ^ 2 ∂timeMeasure with hW
    refine ⟨2 ^ (p - 1) * (G + c * W), 2 ^ (p - 1) * c, ENNReal.mul_ne_top htwo
      (ENNReal.add_ne_top.2 ⟨hGt, ENNReal.mul_ne_top hct (hK.lintegral_sq_ne_top T)⟩),
      ENNReal.mul_ne_top htwo hct, fun X hX hXc t ht ↦ ?_⟩
    have hwm : Measurable fun s ↦ ‖K (t - s)‖ₑ ^ 2 := hw.comp (measurable_const.sub measurable_id)
    have hWt : ∫⁻ s in Ioc 0 t, ‖K (t - s)‖ₑ ^ 2 ∂timeMeasure ≤ W := by
      rw [(measurePreserving_sub_left_timeMeasure t).lintegral_comp hw]
      exact lintegral_mono_set (Ioc_subset_Ioc_right ht)
    have h1 : ∫⁻ ω, ‖g t + volterraPart hB hc hX hXc t ω‖ₑ ^ p ∂μ
        ≤ 2 ^ (p - 1) * (‖g t‖ₑ ^ p + ∫⁻ ω, ‖volterraPart hB hc hX hXc t ω‖ₑ ^ p ∂μ) := by
      refine (lintegral_mono fun ω ↦ hadd _ _).trans_eq ?_
      rw [lintegral_const_mul' _ _ htwo, lintegral_add_left measurable_const, lintegral_const,
        measure_univ, mul_one]
    have h2 : ∫⁻ s in Ioc 0 t, ‖K (t - s)‖ₑ ^ 2 * (∫⁻ ω, ‖X s ω‖ₑ ^ p ∂μ + 1) ∂timeMeasure
        ≤ (∫⁻ s in Ioc 0 t, ‖K (t - s)‖ₑ ^ 2 * ∫⁻ ω, ‖X s ω‖ₑ ^ p ∂μ ∂timeMeasure) + W := by
      simp only [mul_add, mul_one]
      rw [lintegral_add_right _ hwm]
      exact add_le_add le_rfl hWt
    refine h1.trans ?_
    refine (mul_le_mul' le_rfl (add_le_add (hG t ht)
      ((hc' X hX hXc t ht).trans (mul_le_mul' le_rfl h2)))).trans_eq ?_
    ring
  have hstep (X : {X : ℝ≥0 → Ω → ι → ℝ //
      StronglyAdapted ℱ X ∧ (∀ ω, Continuous fun t ↦ X t ω) ∧ Mom X}) :
      ∃ Z : {X : ℝ≥0 → Ω → ι → ℝ //
      StronglyAdapted ℱ X ∧ (∀ ω, Continuous fun t ↦ X t ω) ∧ Mom X}, ∀ t, ∀ᵐ ω ∂μ,
      Z.1 t ω = g t + volterraPart hB hc X.2.1 X.2.2.1 t ω := by
    obtain ⟨X, hX, hXc, hXM⟩ := X
    obtain ⟨V, hVa, hVc, hV⟩ := exists_continuous_adapted_version (μ := μ) h0
      (stronglyAdapted_volterraPart (hB := hB) (hc := hc) (hX := hX) (hXc := hXc) hBc hKm hb)
      (volterraPart_zero hBc) hp0 hpγ fun N ↦ by
        obtain ⟨M, hMt, hM⟩ := hXM N
        obtain ⟨M', hM'⟩ := exists_lintegral_volterraPart_increment_le_of_isLipschitzCoeff
          (hB := hB) (hc := hc) hBc hK hL hp N hMt
        exact ⟨M', hM' X hX hXc hM⟩
    have hZ (t : ℝ≥0) : ∀ᵐ ω ∂μ, g t + V t ω = g t + volterraPart hB hc hX hXc t ω :=
      (hV t).mono fun ω h ↦ by rw [h]
    refine ⟨⟨fun t ω ↦ g t + V t ω, fun t ↦ stronglyMeasurable_const.add (hVa t),
      fun ω ↦ hg.add (hVc ω), fun T ↦ ?_⟩, hZ⟩
    obtain ⟨A, c, hAt, hct, h⟩ := himg T
    obtain ⟨M, hMt, hM⟩ := hXM T
    set W : ℝ≥0∞ := ∫⁻ r in Ioc 0 T, ‖K r‖ₑ ^ 2 ∂timeMeasure with hW
    refine ⟨A + c * (W * M), ENNReal.add_ne_top.2 ⟨hAt, ENNReal.mul_ne_top hct
      (ENNReal.mul_ne_top (hK.lintegral_sq_ne_top T) hMt)⟩, fun t ht ↦ ?_⟩
    refine (lintegral_congr_ae ((hZ t).mono fun ω h ↦ by dsimp only; rw [h])).trans_le
      ((h X hX hXc t ht).trans (add_le_add le_rfl (mul_le_mul' le_rfl ?_)))
    have hwm : Measurable fun s ↦ ‖K (t - s)‖ₑ ^ 2 := hw.comp (measurable_const.sub measurable_id)
    refine (setLIntegral_mono' measurableSet_Ioc fun s hs ↦
      mul_le_mul' le_rfl (hM s (hs.2.trans ht))).trans ?_
    rw [lintegral_mul_const _ hwm]
    refine mul_le_mul' ?_ le_rfl
    rw [(measurePreserving_sub_left_timeMeasure t).lintegral_comp hw]
    exact lintegral_mono_set (Ioc_subset_Ioc_right ht)
  choose Φ hΦ using hstep
  have hX0 : Mom fun t (_ : Ω) ↦ g t := fun T ↦ by
    obtain ⟨G, hGt, hG⟩ := hgb T
    exact ⟨G, hGt, fun t ht ↦ by
      rw [lintegral_const, measure_univ, mul_one]
      exact hG t ht⟩
  let X0 : {X : ℝ≥0 → Ω → ι → ℝ //
      StronglyAdapted ℱ X ∧ (∀ ω, Continuous fun t ↦ X t ω) ∧ Mom X} :=
    ⟨fun t _ ↦ g t, fun _ ↦ stronglyMeasurable_const, fun _ ↦ hg, hX0⟩
  let Z (n : ℕ) : {X : ℝ≥0 → Ω → ι → ℝ //
      StronglyAdapted ℱ X ∧ (∀ ω, Continuous fun t ↦ X t ω) ∧ Mom X} := Φ^[n] X0
  have hZ (n : ℕ) (t : ℝ≥0) : ∀ᵐ ω ∂μ,
      (Z (n + 1)).1 t ω = g t + volterraPart hB hc (Z n).2.1 (Z n).2.2.1 t ω := by
    rw [show Z (n + 1) = Φ (Z n) from Function.iterate_succ_apply' Φ n _]
    exact hΦ _ t
  have hZa (n : ℕ) (t : ℝ≥0) : StronglyMeasurable[ℱ t] ((Z n).1 t) := (Z n).2.1 t
  have hZm (n : ℕ) (t : ℝ≥0) : Measurable ((Z n).1 t) := ((hZa n t).mono (ℱ.le t)).measurable
  -- uniform moments and geometric decay
  have hdecay (T : ℝ≥0) : ∃ B₀ c₁ D : ℝ≥0∞, B₀ ≠ ∞ ∧ c₁ ≠ ∞ ∧ D ≠ ∞ ∧
      (∀ n, ∀ t ≤ T, ∫⁻ ω, ‖(Z n).1 t ω‖ₑ ^ p ∂μ ≤ B₀) ∧
      (∀ n, ∀ t ≤ T, ∫⁻ ω, ‖(Z (n + 1)).1 t ω - (Z n).1 t ω‖ₑ ^ p ∂μ ≤ D * 2⁻¹ ^ n) ∧
      ∀ (X Y : ℝ≥0 → Ω → ι → ℝ) (hX : StronglyAdapted ℱ X)
        (hXc : ∀ ω, Continuous fun t ↦ X t ω) (hY : StronglyAdapted ℱ Y)
        (hYc : ∀ ω, Continuous fun t ↦ Y t ω), ∀ t ≤ T,
        ∫⁻ ω, ‖volterraPart hB hc hX hXc t ω - volterraPart hB hc hY hYc t ω‖ₑ ^ p ∂μ
          ≤ c₁ * ∫⁻ s in Ioc 0 t, ‖K (t - s)‖ₑ ^ 2 * ∫⁻ ω, ‖X s ω - Y s ω‖ₑ ^ p ∂μ
            ∂timeMeasure := by
    obtain ⟨A, c₂, hAt, hc₂t, himg⟩ := himg T
    obtain ⟨c₁, hc₁t, hdiff⟩ := exists_lintegral_volterraPart_sub_rpow_le (ℱ := ℱ) (hB := hB)
      (hc := hc) hBc hKm hL hp T (hK.lintegral_sq_ne_top T)
    obtain ⟨G, hGt, hG⟩ := hgb T
    obtain ⟨β, hβ0, hβ⟩ := Volterra.exists_forall_mul_lintegral_exp_le hw hwt
      (hK.lintegral_sq_ne_top T) (ENNReal.add_ne_top.2 ⟨hc₁t, hc₂t⟩)
    set e : ℝ≥0 → ℝ≥0∞ := fun s ↦ ENNReal.ofReal (Real.exp (β * s)) with he
    have he1 (s : ℝ≥0) : 1 ≤ e s :=
      ENNReal.one_le_ofReal.2 (Real.one_le_exp (mul_nonneg hβ0 s.2))
    have heT (s : ℝ≥0) (hs : s ≤ T) : e s ≤ e T := ENNReal.ofReal_le_ofReal
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 hs) hβ0))
    have hwm (t : ℝ≥0) : Measurable fun s ↦ ‖K (t - s)‖ₑ ^ 2 * e s :=
      (hw.comp (measurable_const.sub measurable_id)).mul (by fun_prop)
    -- the convolution of the weight with a function below a multiple of it
    have hconv (t : ℝ≥0) (ht : t ≤ T) (c E : ℝ≥0∞) (hcle : c ≤ c₁ + c₂) (u : ℝ≥0 → ℝ≥0∞)
        (hu : ∀ s ≤ t, u s ≤ E * e s) :
        c * ∫⁻ s in Ioc 0 t, ‖K (t - s)‖ₑ ^ 2 * u s ∂timeMeasure ≤ E * (2⁻¹ * e t) := by
      calc c * ∫⁻ s in Ioc 0 t, ‖K (t - s)‖ₑ ^ 2 * u s ∂timeMeasure
          ≤ (c₁ + c₂) * ∫⁻ s in Ioc 0 t, E * (‖K (t - s)‖ₑ ^ 2 * e s) ∂timeMeasure :=
            mul_le_mul' hcle (setLIntegral_mono' measurableSet_Ioc fun s hs ↦
              (mul_le_mul' le_rfl (hu s hs.2)).trans_eq (by ring))
        _ = E * ((c₁ + c₂) * ∫⁻ s in Ioc 0 t, ‖K (t - s)‖ₑ ^ 2 * e s ∂timeMeasure) := by
            rw [lintegral_const_mul _ (hwm t)]
            ring
        _ ≤ E * (2⁻¹ * e t) := mul_le_mul' le_rfl (hβ t ht)
    set B₀ : ℝ≥0∞ := 2 * A + G with hB₀
    have hB₀t : B₀ ≠ ∞ := ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofNat_ne_top hAt, hGt⟩
    have hA : A ≤ B₀ * 2⁻¹ := by
      have h : A = 2 * A * 2⁻¹ := by
        rw [mul_comm 2 A, mul_assoc, ENNReal.mul_inv_cancel (by norm_num) ENNReal.ofNat_ne_top,
          mul_one]
      conv_lhs => rw [h]
      exact mul_le_mul' le_self_add le_rfl
    have hu (n : ℕ) : ∀ t ≤ T, ∫⁻ ω, ‖(Z n).1 t ω‖ₑ ^ p ∂μ ≤ B₀ * e t := by
      induction n with
      | zero =>
        intro t ht
        change ∫⁻ _ : Ω, ‖g t‖ₑ ^ p ∂μ ≤ B₀ * e t
        rw [lintegral_const, measure_univ, mul_one]
        exact (hG t ht).trans (le_add_self.trans (le_mul_of_one_le_right zero_le (he1 t)))
      | succ n ih =>
        intro t ht
        refine (lintegral_congr_ae ((hZ n t).mono fun ω h ↦ by rw [h])).trans_le
          ((himg _ (Z n).2.1 (Z n).2.2.1 t ht).trans ?_)
        refine (add_le_add (hA.trans (le_mul_of_one_le_right zero_le (he1 t)))
          (hconv t ht c₂ B₀ le_add_self _ fun s hs ↦ ih s (hs.trans ht))).trans_eq ?_
        rw [← mul_assoc, ← add_mul, ← mul_add, ENNReal.inv_two_add_inv_two, mul_one]
    have huT (n : ℕ) (t : ℝ≥0) (ht : t ≤ T) : ∫⁻ ω, ‖(Z n).1 t ω‖ₑ ^ p ∂μ ≤ B₀ * e T :=
      (hu n t ht).trans (mul_le_mul' le_rfl (heT t ht))
    set D₀ : ℝ≥0∞ := 2 ^ (p - 1) * (B₀ * e T + B₀ * e T) with hD₀
    have hBe : B₀ * e T ≠ ∞ := ENNReal.mul_ne_top hB₀t ENNReal.ofReal_ne_top
    have hD₀t : D₀ ≠ ∞ := ENNReal.mul_ne_top htwo (ENNReal.add_ne_top.2 ⟨hBe, hBe⟩)
    have hd (n : ℕ) : ∀ t ≤ T,
        ∫⁻ ω, ‖(Z (n + 1)).1 t ω - (Z n).1 t ω‖ₑ ^ p ∂μ ≤ D₀ * 2⁻¹ ^ n * e t := by
      induction n with
      | zero =>
        intro t ht
        rw [pow_zero, mul_one]
        refine le_trans ?_ (le_mul_of_one_le_right zero_le (he1 t))
        refine (lintegral_mono fun ω ↦ hsubr _ _).trans ?_
        rw [lintegral_const_mul' _ _ htwo, lintegral_add_left ((hZm _ t).eNorm.pow_const p)]
        exact mul_le_mul' le_rfl (add_le_add (huT _ t ht) (huT _ t ht))
      | succ n ih =>
        intro t ht
        have h1 : ∀ᵐ ω ∂μ, (Z (n + 2)).1 t ω - (Z (n + 1)).1 t ω
            = volterraPart hB hc (Z (n + 1)).2.1 (Z (n + 1)).2.2.1 t ω
              - volterraPart hB hc (Z n).2.1 (Z n).2.2.1 t ω := by
          filter_upwards [hZ (n + 1) t, hZ n t] with ω h2 h3
          rw [h2, h3, add_sub_add_left_eq_sub]
        refine (lintegral_congr_ae (h1.mono fun ω h ↦ by rw [h])).trans_le
          ((hdiff _ _ (Z (n + 1)).2.1 (Z (n + 1)).2.2.1 (Z n).2.1 (Z n).2.2.1 t ht).trans ?_)
        refine (hconv t ht c₁ (D₀ * 2⁻¹ ^ n) le_self_add _ fun s hs ↦
          ih s (hs.trans ht)).trans_eq ?_
        rw [pow_succ]
        ring
    refine ⟨B₀ * e T, c₁, D₀ * e T, hBe, hc₁t,
      ENNReal.mul_ne_top hD₀t ENNReal.ofReal_ne_top, huT, fun n t ht ↦ ?_, hdiff⟩
    refine (hd n t ht).trans ((mul_le_mul' le_rfl (heT t ht)).trans_eq ?_)
    ring
  -- the limit, at each time
  set Y : ℝ≥0 → Ω → ι → ℝ := fun t ω ↦ limUnder atTop fun n ↦ (Z n).1 t ω with hY
  have hYa : StronglyAdapted ℱ Y := fun t ↦ by
    let : MeasurableSpace Ω := ℱ t
    exact StronglyMeasurable.limUnder fun n ↦ hZa n t
  have hYm (t : ℝ≥0) : Measurable (Y t) := ((hYa t).mono (ℱ.le t)).measurable
  have hlim (t : ℝ≥0) : (∀ᵐ ω ∂μ, Tendsto (fun n ↦ (Z n).1 t ω) atTop (𝓝 (Y t ω))) ∧
      Tendsto (fun n ↦ ∫⁻ ω, ‖(Z n).1 t ω - Y t ω‖ₑ ^ p ∂μ) atTop (𝓝 0) := by
    obtain ⟨-, -, D, -, -, hDt, -, hd, -⟩ := hdecay t
    set p' : ℝ≥0∞ := ENNReal.ofReal p with hp'
    have hp'0 : p' ≠ 0 := by simpa [hp'] using hp0
    have hp'1 : 1 ≤ p' := by simpa [hp'] using ENNReal.ofReal_le_ofReal hp1
    have hsn (f : Ω → ι → ℝ) (hfm : AEStronglyMeasurable f μ) :
        eLpNorm f p' μ = (∫⁻ ω, ‖f ω‖ₑ ^ p ∂μ) ^ (1 / p) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp'0 ENNReal.ofReal_ne_top hfm,
        ENNReal.toReal_ofReal hp0.le]
    have hf (n : ℕ) : AEStronglyMeasurable ((Z n).1 t) μ := (hZm n t).aestronglyMeasurable
    set r : ℝ≥0∞ := 2⁻¹ ^ (1 / p) with hr
    set E : ℝ≥0∞ := D ^ (1 / p) with hE
    have hr1 : r < 1 := ENNReal.rpow_lt_one (ENNReal.inv_lt_one.2 ENNReal.one_lt_two)
      (by positivity)
    have hr0 : r ≠ 0 := (ENNReal.rpow_pos (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top)
      (ENNReal.inv_ne_top.2 two_ne_zero)).ne'
    have hrt : (1 - r)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (tsub_pos_of_lt hr1).ne'
    have hEt : E * (1 - r)⁻¹ ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) hDt) hrt
    have hinc (k : ℕ) : eLpNorm ((Z (k + 1)).1 t - (Z k).1 t) p' μ ≤ E * r ^ k := by
      rw [hsn _ ((hf (k + 1)).sub (hf k))]
      refine (ENNReal.rpow_le_rpow (hd k t le_rfl) (by positivity)).trans_eq ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), hE, hr, ← ENNReal.rpow_natCast,
        ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_comm (k : ℝ)]
    set B' : ℕ → ℝ≥0∞ := fun N ↦ (E * (1 - r)⁻¹ + 1) * r ^ N with hB'
    have hB't : ∑' N, B' N ≠ ∞ := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
      exact ENNReal.mul_ne_top (ENNReal.add_ne_top.2 ⟨hEt, ENNReal.one_ne_top⟩) hrt
    have hcau (N n m : ℕ) (hNn : N ≤ n) (hNm : N ≤ m) :
        eLpNorm ((Z n).1 t - (Z m).1 t) p' μ < B' N := by
      have key (n m : ℕ) (hNn : N ≤ n) (hnm : n ≤ m) :
          eLpNorm ((Z m).1 t - (Z n).1 t) p' μ < B' N := by
        have h1 : (Z m).1 t - (Z n).1 t
            = ∑ k ∈ Finset.Ico n m, ((Z (k + 1)).1 t - (Z k).1 t) :=
          (Finset.sum_Ico_sub (fun k ↦ (Z k).1 t) hnm).symm
        have h2 : ∑ k ∈ Finset.Ico n m, E * r ^ k ≤ E * (1 - r)⁻¹ * r ^ N := by
          rw [← Finset.mul_sum, mul_assoc]
          refine mul_le_mul' le_rfl ?_
          rw [Finset.sum_Ico_eq_sum_range]
          refine (CompleteLattice.summable.sum_le_tsum _ (fun _ _ ↦ zero_le)).trans ?_
          simp only [pow_add]
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, mul_comm]
          exact mul_le_mul' le_rfl (pow_le_pow_of_le_one zero_le hr1.le hNn)
        rw [h1]
        refine (eLpNorm_sum_le hp'1).trans_lt
          ((Finset.sum_le_sum fun k _ ↦ hinc k).trans_lt (h2.trans_lt ?_))
        rw [hB']
        dsimp only
        rw [add_mul, one_mul]
        exact ENNReal.lt_add_right (ENNReal.mul_ne_top hEt
          (ENNReal.pow_ne_top (ne_top_of_lt hr1))) (pow_ne_zero N hr0)
      rcases le_total n m with h | h
      · rw [eLpNorm_sub_comm]
        exact key n m hNn h
      · exact key m n hNm h
    have hae : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ (Z n).1 t ω) atTop (𝓝 (Y t ω)) :=
      (Lp.ae_tendsto_of_cauchy_eLpNorm hf hp'1 hB't hcau).mono fun ω h ↦ tendsto_nhds_limUnder h
    refine ⟨hae, ?_⟩
    have h := Lp.cauchy_tendsto_of_tendsto hf (Y t) hB't hcau hae
    have h2 := (ENNReal.continuous_rpow_const (y := p)).tendsto 0 |>.comp h
    rw [ENNReal.zero_rpow_of_pos hp0] at h2
    refine h2.congr fun n ↦ ?_
    dsimp only [Function.comp_apply]
    rw [hsn _ ((hf n).sub (hYm t).aestronglyMeasurable), ← ENNReal.rpow_mul,
      one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
    rfl
  -- the moments of the limit
  have hfatou (F : ℕ → Ω → ι → ℝ) (G : Ω → ι → ℝ) (hF : ∀ n, Measurable (F n))
      (h : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ F n ω) atTop (𝓝 (G ω))) (M : ℝ≥0∞)
      (hM : ∀ n, ∫⁻ ω, ‖F n ω‖ₑ ^ p ∂μ ≤ M) : ∫⁻ ω, ‖G ω‖ₑ ^ p ∂μ ≤ M := by
    have h1 : ∫⁻ ω, ‖G ω‖ₑ ^ p ∂μ = ∫⁻ ω, liminf (fun n ↦ ‖F n ω‖ₑ ^ p) atTop ∂μ :=
      lintegral_congr_ae (h.mono fun ω h ↦ (((ENNReal.continuous_rpow_const.tendsto _).comp
        ((continuous_eNorm.tendsto _).comp h)).liminf_eq).symm)
    rw [h1]
    refine (lintegral_liminf_le fun n ↦ (hF n).eNorm.pow_const p).trans ?_
    exact liminf_le_of_frequently_le' (Frequently.of_forall hM)
  have hYM (T : ℝ≥0) : ∃ M : ℝ≥0∞, M ≠ ∞ ∧ ∀ t ≤ T, ∫⁻ ω, ‖Y t ω‖ₑ ^ p ∂μ ≤ M := by
    obtain ⟨B₀, -, -, hB₀t, -, -, hu, -, -⟩ := hdecay T
    exact ⟨B₀, hB₀t, fun t ht ↦ hfatou (fun n ↦ (Z n).1 t) (Y t) (fun n ↦ hZm n t) (hlim t).1 B₀
      fun n ↦ hu n t ht⟩
  -- the continuous version
  have hY0 : ∀ᵐ ω ∂μ, Y 0 ω = g 0 := by
    have h (n : ℕ) : ∀ᵐ ω ∂μ, (Z (n + 1)).1 0 ω = g 0 := by
      filter_upwards [hZ n 0, volterraPart_zero (hB := hB) (hc := hc) (hX := (Z n).2.1)
        (hXc := (Z n).2.2.1) hBc] with ω h1 h2
      rw [h1, h2, add_zero]
    filter_upwards [ae_all_iff.2 h, (hlim 0).1] with ω h1 h2
    refine tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).2 h2) ?_
    simp only [h1]
    exact tendsto_const_nhds
  obtain ⟨V, hVa, hVc, hV⟩ := exists_continuous_adapted_version (μ := μ) h0
    (U := fun t ω ↦ Y t ω - g t) (fun t ↦ (hYa t).sub stronglyMeasurable_const)
    (hY0.mono fun ω h ↦ by simp only [h, sub_self]) hp0 hpγ fun N ↦ by
      obtain ⟨B₀, -, -, hB₀t, -, -, hu, -, -⟩ := hdecay N
      obtain ⟨M', hM'⟩ := exists_lintegral_volterraPart_increment_le_of_isLipschitzCoeff
        (hB := hB) (hc := hc) hBc hK hL hp N hB₀t
      refine ⟨M', fun s t hst ht ↦ ?_⟩
      refine hfatou (fun n ω ↦ ((Z (n + 1)).1 t ω - g t) - ((Z (n + 1)).1 s ω - g s)) _
        (fun n ↦ ((hZm _ t).sub measurable_const).sub ((hZm _ s).sub measurable_const)) ?_ _
        fun n ↦ ?_
      · filter_upwards [(hlim t).1, (hlim s).1] with ω h1 h2
        exact (((tendsto_add_atTop_iff_nat 1).2 h1).sub_const _).sub
          (((tendsto_add_atTop_iff_nat 1).2 h2).sub_const _)
      · refine (lintegral_congr_ae ?_).trans_le
          (hM' _ (Z n).2.1 (Z n).2.2.1 (fun u hu' ↦ hu n u hu') s t hst ht)
        filter_upwards [hZ n t, hZ n s] with ω h1 h2
        rw [h1, h2, add_sub_cancel_left, add_sub_cancel_left]
  set X : ℝ≥0 → Ω → ι → ℝ := fun t ω ↦ g t + V t ω with hX
  have hXa : StronglyAdapted ℱ X := fun t ↦ stronglyMeasurable_const.add (hVa t)
  have hXc (ω : Ω) : Continuous fun t ↦ X t ω := hg.add (hVc ω)
  have hXm (t : ℝ≥0) : Measurable (X t) := ((hXa t).mono (ℱ.le t)).measurable
  have hXY (t : ℝ≥0) : ∀ᵐ ω ∂μ, X t ω = Y t ω :=
    (hV t).mono fun ω h ↦ by simp only [hX, h, add_sub_cancel]
  refine ⟨X, hXa, hXc, fun t ↦ ?_, fun T ↦ ?_⟩
  swap
  · obtain ⟨M, hMt, hM⟩ := hYM T
    exact ⟨M, hMt, fun t ht ↦ (lintegral_congr_ae ((hXY t).mono fun ω h ↦ by rw [h])).trans_le
      (hM t ht)⟩
  -- the limit solves the equation
  obtain ⟨B₀, c₁, -, hB₀t, hc₁t, -, hu, -, hdiff⟩ := hdecay t
  obtain ⟨MY, hMYt, hMY⟩ := hYM t
  have hdist (u : ℝ≥0) : Tendsto (fun n ↦ ∫⁻ ω, ‖X u ω - (Z n).1 u ω‖ₑ ^ p ∂μ) atTop (𝓝 0) := by
    refine (hlim u).2.congr fun n ↦ lintegral_congr_ae ((hXY u).mono fun ω h ↦ ?_)
    dsimp only
    rw [h, ← eNorm_neg, neg_sub]
  have hI : Tendsto (fun n ↦ ∫⁻ s in Ioc 0 t, ‖K (t - s)‖ₑ ^ 2
      * ∫⁻ ω, ‖X s ω - (Z n).1 s ω‖ₑ ^ p ∂μ ∂timeMeasure) atTop (𝓝 0) := by
    set M : ℝ≥0∞ := 2 ^ (p - 1) * (MY + B₀) with hM
    have hMt : M ≠ ∞ := ENNReal.mul_ne_top htwo (ENNReal.add_ne_top.2 ⟨hMYt, hB₀t⟩)
    have hwm : Measurable fun s ↦ ‖K (t - s)‖ₑ ^ 2 := hw.comp (measurable_const.sub measurable_id)
    have hXj : Measurable (Function.uncurry X) :=
      measurable_uncurry_of_continuous_of_measurable hXc hXm
    have hum (n : ℕ) : Measurable fun s ↦ ∫⁻ ω, ‖X s ω - (Z n).1 s ω‖ₑ ^ p ∂μ := by
      have hZj : Measurable (Function.uncurry (Z n).1) :=
        measurable_uncurry_of_continuous_of_measurable (Z n).2.2.1 (hZm n)
      exact ((hXj.sub hZj).eNorm.pow_const p).lintegral_prod_right'
    have h := tendsto_lintegral_of_dominated_convergence (μ := timeMeasure.restrict (Ioc 0 t))
      (F := fun n s ↦ ‖K (t - s)‖ₑ ^ 2 * ∫⁻ ω, ‖X s ω - (Z n).1 s ω‖ₑ ^ p ∂μ)
      (f := fun _ ↦ 0) (fun s ↦ ‖K (t - s)‖ₑ ^ 2 * M) (fun n ↦ hwm.mul (hum n))
      (fun n ↦ by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        refine mul_le_mul' le_rfl ((lintegral_mono fun ω ↦ hsubr _ _).trans ?_)
        rw [lintegral_const_mul' _ _ htwo, lintegral_add_left ((hXm s).eNorm.pow_const p)]
        refine mul_le_mul' le_rfl (add_le_add ?_ (hu n s hs.2))
        exact (lintegral_congr_ae ((hXY s).mono fun ω h ↦ by rw [h])).trans_le (hMY s hs.2))
      (by
        rw [lintegral_mul_const _ hwm,
          (measurePreserving_sub_left_timeMeasure t).lintegral_comp hw]
        exact ENNReal.mul_ne_top (hK.lintegral_sq_ne_top t) hMt)
      (ae_of_all _ fun s ↦ by
        have h := ENNReal.Tendsto.const_mul (a := ‖K (t - s)‖ₑ ^ 2) (hdist s) (Or.inr (hwt _))
        rwa [mul_zero] at h)
    rwa [lintegral_zero] at h
  have hz : ∫⁻ ω, ‖g t + volterraPart hB hc hXa hXc t ω - X t ω‖ₑ ^ p ∂μ = 0 := by
    have hbound (n : ℕ) : ∫⁻ ω, ‖g t + volterraPart hB hc hXa hXc t ω - X t ω‖ₑ ^ p ∂μ
        ≤ 2 ^ (p - 1) * (c₁ * (∫⁻ s in Ioc 0 t, ‖K (t - s)‖ₑ ^ 2
            * ∫⁻ ω, ‖X s ω - (Z n).1 s ω‖ₑ ^ p ∂μ ∂timeMeasure)
          + ∫⁻ ω, ‖X t ω - (Z (n + 1)).1 t ω‖ₑ ^ p ∂μ) := by
      have h1 : ∀ᵐ ω ∂μ, ‖g t + volterraPart hB hc hXa hXc t ω - X t ω‖ₑ ^ p
          ≤ 2 ^ (p - 1) * (‖volterraPart hB hc hXa hXc t ω
              - volterraPart hB hc (Z n).2.1 (Z n).2.2.1 t ω‖ₑ ^ p
            + ‖X t ω - (Z (n + 1)).1 t ω‖ₑ ^ p) := by
        filter_upwards [hZ n t] with ω h
        have e : g t + volterraPart hB hc hXa hXc t ω - X t ω
            = (volterraPart hB hc hXa hXc t ω - volterraPart hB hc (Z n).2.1 (Z n).2.2.1 t ω)
              - (X t ω - (Z (n + 1)).1 t ω) := by
          rw [h]
          abel
        rw [e]
        exact hsubr _ _
      refine (lintegral_mono_ae h1).trans ?_
      have h2 : Measurable fun ω ↦ ‖X t ω - (Z (n + 1)).1 t ω‖ₑ ^ p :=
        ((hXm t).sub (hZm _ t)).eNorm.pow_const p
      rw [lintegral_const_mul' _ _ htwo, lintegral_add_right _ h2]
      exact mul_le_mul' le_rfl (add_le_add
        (hdiff _ _ hXa hXc (Z n).2.1 (Z n).2.2.1 t le_rfl) le_rfl)
    have h0' : Tendsto (fun n ↦ 2 ^ (p - 1) * (c₁ * (∫⁻ s in Ioc 0 t, ‖K (t - s)‖ₑ ^ 2
          * ∫⁻ ω, ‖X s ω - (Z n).1 s ω‖ₑ ^ p ∂μ ∂timeMeasure)
        + ∫⁻ ω, ‖X t ω - (Z (n + 1)).1 t ω‖ₑ ^ p ∂μ)) atTop (𝓝 0) := by
      have h1 := (ENNReal.Tendsto.const_mul (a := c₁) hI (Or.inr hc₁t)).add
        ((tendsto_add_atTop_iff_nat 1).2 (hdist t))
      rw [mul_zero, add_zero] at h1
      have h2 := ENNReal.Tendsto.const_mul (a := 2 ^ (p - 1)) h1 (Or.inr htwo)
      rwa [mul_zero] at h2
    exact nonpos_iff_eq_zero.1 (ge_of_tendsto' h0' hbound)
  have hm : Measurable fun ω ↦ ‖g t + volterraPart hB hc hXa hXc t ω - X t ω‖ₑ ^ p :=
    ((measurable_const.add (hvm hXa hXc t)).sub (hXm t)).eNorm.pow_const p
  filter_upwards [(lintegral_eq_zero_iff hm).1 hz] with ω h
  have h1 : ‖g t + volterraPart hB hc hXa hXc t ω - X t ω‖ₑ = 0 :=
    (ENNReal.rpow_eq_zero_iff_of_pos hp0).1 h
  rw [eNorm_eq_zero, sub_eq_zero] at h1
  exact h1.symm

/-- **A Lipschitz convolution equation has a solution.** Let `K` have Hölder increments in `L²`
(`IsVolterraKernel`; it may be singular at `0`), let `b` and `σ` be Lipschitz coefficients, `g` a
continuous forcing, and `ℱ` a filtration that contains the null sets at time zero. There is a
process that solves `X t = g t + ∫₀ᵗ K(t - s) b(s, X s) ds + ∫₀ᵗ K(t - s) σ(s, X s) dB s` on every
`[0, T]`, and whose moments of every order are bounded on bounded times. -/
theorem exists_isVolterraSolution_of_isLipschitzCoeff (hB : IsBrownianFamily B ℱ μ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (h0 : nullsAlg mΩ μ ≤ ℱ 0) {γ : ℝ}
    (hK : IsVolterraKernel K γ) (hL : IsLipschitzCoeff b σ) {g : ℝ≥0 → ι → ℝ}
    (hg : Continuous g) :
    ∃ X : ℝ≥0 → Ω → ι → ℝ,
      (∀ T, IsVolterraSolution hB (convCoeff K b) (convCoeff K σ) T (fun t _ ↦ g t) X) ∧
      ∀ q : ℝ, 0 ≤ q → ∀ T : ℝ≥0, ∃ M : ℝ≥0∞, M ≠ ∞ ∧ ∀ t ≤ T, ∫⁻ ω, ‖X t ω‖ₑ ^ q ∂μ ≤ M := by
  have hc (t : ℝ≥0) : PathIntegrableCoeff (convCoeff K b t) (convCoeff K σ t) t := by
    obtain ⟨L, hLc⟩ := hL t
    refine PathIntegrableCoeff.convCoeff hK.measurable (hK.integrableOn_sq t)
      hLc.measurable_drift hLc.measurable_diffusion (fun R ↦ ⟨L * R + L, fun s hs x hx ↦ ?_⟩)
      le_rfl
    have h : (L : ℝ) * (‖x‖ + 1) ≤ L * R + L := by
      rw [mul_add, mul_one]
      exact add_le_add (mul_le_mul_of_nonneg_left hx L.2) le_rfl
    exact ⟨(hLc.norm_drift_le hs x).trans h, (hLc.norm_diffusion_le hs x).trans h⟩
  have hγ := hK.pos
  have hsol {X : ℝ≥0 → Ω → ι → ℝ} (hX : StronglyAdapted ℱ X)
      (hXc : ∀ ω, Continuous fun t ↦ X t ω)
      (h : ∀ t, ∀ᵐ ω ∂μ, X t ω = g t + volterraPart hB hc hX hXc t ω) (T : ℝ≥0) :
      IsVolterraSolution hB (convCoeff K b) (convCoeff K σ) T (fun t _ ↦ g t) X :=
    ⟨hX, hXc, fun t _ i ω ↦ (hc t).drift (hXc ω) i,
      fun t _ ↦ (hc t).pathwiseSquareIntegrable hX hXc,
      fun t _ ↦ (h t).mono fun ω h i ↦ by
        rw [h]
        simp only [volterraPart, volterraPartAt, Pi.add_apply, add_assoc]
        rfl⟩
  set p₀ : ℝ := 2 + 4 / γ with hp₀
  have hp₀2 : 2 ≤ p₀ := le_add_of_nonneg_right (div_nonneg (by norm_num) hγ.le)
  have hpγ (p : ℝ) (hp : p₀ ≤ p) : 1 < γ * (p / 2) := by
    have h : γ * (p₀ / 2) = γ + 2 := by
      rw [hp₀]
      field_simp
      ring
    have := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hp zero_le_two) hγ.le
    linarith
  obtain ⟨X, hX, hXc, hXe, -⟩ := exists_volterraSolution_rpow hB hBc h0 hK hL hc hg hp₀2
    (hpγ p₀ le_rfl)
  refine ⟨X, hsol hX hXc hXe, fun q hq T ↦ ?_⟩
  set p : ℝ := max p₀ q with hp
  obtain ⟨X', hX', hX'c, hX'e, hX'M⟩ := exists_volterraSolution_rpow hB hBc h0 hK hL hc hg
    (hp₀2.trans (le_max_left _ q)) (hpγ p (le_max_left _ _))
  obtain ⟨M, hMt, hM⟩ := hX'M T
  have heq : ∀ᵐ ω ∂μ, ∀ t ≤ T, X t ω = X' t ω := by
    obtain ⟨L, hLc⟩ := hL T
    exact (hsol hX hXc hXe T).ae_forall_eq_of_lipschitzWith hBc hK.measurable
      (hK.lintegral_sq_ne_top T)
      ⟨L, fun t ht ↦ ⟨hLc.lipschitz_drift t ht, hLc.lipschitz_diffusion t ht⟩⟩
      (hsol hX' hX'c hX'e T)
  refine ⟨M + 1, ENNReal.add_ne_top.2 ⟨hMt, ENNReal.one_ne_top⟩, fun t ht ↦ ?_⟩
  have h1 : ∀ᵐ ω ∂μ, ‖X t ω‖ₑ ^ q ≤ ‖X' t ω‖ₑ ^ p + 1 := by
    filter_upwards [heq] with ω h
    rw [h t ht]
    rcases le_total ‖X' t ω‖ₑ 1 with h1 | h1
    · exact (ENNReal.rpow_le_one h1 hq).trans le_add_self
    · exact (ENNReal.rpow_le_rpow_of_exponent_le h1 (le_max_right _ _)).trans le_self_add
  refine (lintegral_mono_ae h1).trans ?_
  rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  exact add_le_add (hM t ht) le_rfl

end MathFinLib.FilteredIto
