/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import Mathlib

/-!
# Modified Bessel `K₀` as the removable-singularity limit of DLMF 10.27.4

The modified Bessel function of the second kind is defined at non-integer order by
(DLMF 10.27.4; Abramowitz–Stegun, 10th printing (1972), 9.6.2)

  `K_ν(x) = π/2 · (I_{-ν}(x) - I_ν(x)) / sin(νπ)`,  `I_ν(x) = Σ_k (x/2)^{2k+ν} / (k! Γ(k+ν+1))`

(DLMF 10.25.2). At integer order the quotient is `0/0`, and DLMF says "limiting values are
taken". At order zero the limiting value is the series (DLMF 10.31.1 at `n = 0`;
A&S 9.6.11)

  `K₀(x) = -ln(x/2) · I₀(x) + Σ_k (ψ(k+1)) (x²/4)^k / (k!)²`,  `ψ(k+1) = H_k - γ`.

This file proves that the quotient has a removable singularity at `ν = 0` whose value is that
series. The formula is transcribed from QuantLib's `ql/math/modifiedbessel.cpp`, whose
integer-order branch evaluates exactly this series (with `digammaInteger(k+1) = H_k - γ`).

## Main results

* `MathFin.hasDerivAt_inv_Gamma_neg_nat`: `(1/Γ)'(-m) = (-1)^m m!`, the entire-function form of
  the residue of `Γ` at `-m`.
* `MathFin.hasDerivAt_inv_Gamma_nat_add_one`: `(1/Γ)'(m+1) = -(H_m - γ)/m!`.
* `MathFin.hasDerivAt_besselI_zero`: the order derivative of `I_ν` at `ν = 0` (DLMF 10.38.1 at
  `ν = 0`, written with `(1/Γ)'` instead of `ψ`).
* `MathFin.tendsto_besselKQuot_zero`: the headline, `besselKQuot ν x → besselKZero x` as
  `ν → 0`, `ν ≠ 0`, over complex `ν`; `MathFin.tendsto_besselKQuot_zero_real` is the real-order
  version.

## Scope

This is a statement about the defining formula 10.27.4 and the series 10.31.1; Bessel's
equation, integral representations and asymptotics of `K` are not formalized here. Only order
zero is treated; integer orders `n ≥ 1` (where a finite head `Σ_{k<n}` appears through
`hasDerivAt_inv_Gamma_neg_nat`) are not. The large-argument expansion (DLMF 10.40.2) that the
same QuantLib routine switches to for `|x| ≥ 13` is not a limit statement and is not covered.
The argument `x` is real and positive, which avoids the branch cuts of `log` and `cpow`.
-/

@[expose] public section

namespace MathFin

open Complex Filter Topology
open scoped Nat Real

/-! ### Definitions -/

/-- The modified Bessel function of the first kind as its defining power series,
`I_ν(x) = Σ_k (x/2)^{ν+2k} / (Γ(k+ν+1) k!)` (DLMF 10.25.2), for complex order `ν` and real
argument `x`. The reciprocal `(Γ ·)⁻¹` makes the terms with `k + ν + 1 ∈ {0, -1, …}` vanish. -/
noncomputable def besselI (ν : ℂ) (x : ℝ) : ℂ :=
  ∑' k : ℕ, ((x / 2 : ℝ) : ℂ) ^ (ν + 2 * k) * (Gamma (k + ν + 1))⁻¹ / k !

/-- The non-integer-order formula `π/2 · (I_{-ν}(x) - I_ν(x)) / sin(νπ)` (DLMF 10.27.4), which
is `0/0` at integer `ν`. -/
noncomputable def besselKQuot (ν : ℂ) (x : ℝ) : ℂ :=
  π / 2 * (besselI (-ν) x - besselI ν x) / sin (π * ν)

/-- The order-zero series `-ln(x/2) · Σ_k (x²/4)^k/(k!)² + Σ_k (H_k - γ) (x²/4)^k/(k!)²`
(DLMF 10.31.1 at `n = 0`; A&S 9.6.11), with `ψ(k+1) = H_k - γ` (DLMF 5.4.14). -/
noncomputable def besselKZero (x : ℝ) : ℝ :=
  -Real.log (x / 2) * ∑' k : ℕ, (x ^ 2 / 4) ^ k / (k ! : ℝ) ^ 2
    + ∑' k : ℕ, ((harmonic k : ℝ) - Real.eulerMascheroniConstant) * (x ^ 2 / 4) ^ k
      / (k ! : ℝ) ^ 2

/-! ### Derivatives of `1/Γ` at the integers -/

/-- The recursion `1/Γ(s) = s/Γ(s+1)`, differentiated. -/
private lemma hasDerivAt_inv_Gamma_of_add_one {s d : ℂ}
    (h : HasDerivAt (fun t : ℂ => (Gamma t)⁻¹) d (s + 1)) :
    HasDerivAt (fun t : ℂ => (Gamma t)⁻¹) ((Gamma (s + 1))⁻¹ + s * d) s := by
  have h2 : HasDerivAt (fun t : ℂ => t * (Gamma (t + 1))⁻¹) (1 * (Gamma (s + 1))⁻¹ + s * d) s :=
    (hasDerivAt_id' s).mul (h.comp_add_const s 1)
  rw [show (fun t : ℂ => (Gamma t)⁻¹) = fun t => id t * (Gamma (t + 1))⁻¹ from
    funext one_div_Gamma_eq_self_mul_one_div_Gamma_add_one]
  simpa using h2

/-- The derivative of the entire function `1/Γ` at a pole of `Γ`: `(1/Γ)'(-m) = (-1)^m m!`
(equivalently `ψ(s)/Γ(s) → (-1)^{m+1} m!` as `s → -m`). -/
theorem hasDerivAt_inv_Gamma_neg_nat (m : ℕ) :
    HasDerivAt (fun s : ℂ => (Gamma s)⁻¹) ((-1) ^ m * m !) (-m) := by
  induction m with
  | zero =>
    have h := hasDerivAt_inv_Gamma_of_add_one (s := 0)
      (differentiable_one_div_Gamma _).hasDerivAt
    simpa using h
  | succ m ih =>
    have h := hasDerivAt_inv_Gamma_of_add_one (s := -((m + 1 : ℕ) : ℂ))
      (d := (-1) ^ m * m !) (by convert ih using 2; push_cast; ring)
    convert h using 1
    · rw [show -((m + 1 : ℕ) : ℂ) + 1 = -(m : ℂ) by push_cast; ring, Gamma_neg_nat_eq_zero]
      push_cast [Nat.factorial_succ]
      ring

/-- The derivative of `1/Γ` at a positive integer: `(1/Γ)'(m+1) = -ψ(m+1)/m! = -(H_m - γ)/m!`. -/
theorem hasDerivAt_inv_Gamma_nat_add_one (m : ℕ) :
    HasDerivAt (fun s : ℂ => (Gamma s)⁻¹)
      (-((harmonic m : ℂ) - Real.eulerMascheroniConstant) / m !) (m + 1) := by
  have hm : (m ! : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  have h := (hasDerivAt_Gamma_nat m).inv (by rw [Gamma_nat_eq_factorial]; exact hm)
  rw [Gamma_nat_eq_factorial] at h
  refine h.congr_deriv ?_
  rw [div_eq_div_iff (pow_ne_zero 2 hm) hm]
  ring

/-! ### A uniform bound on `1/Γ` along `s + ℕ` -/

/-- Iterating `1/Γ(s+1) = (1/Γ(s))/s` while `‖s + j‖ ≥ 1/2`: `‖1/Γ(s+k)‖ ≤ 2^k ‖1/Γ(s)‖`. -/
private lemma norm_inv_Gamma_add_nat_le {s : ℂ} (hs : 1 / 2 ≤ s.re) (k : ℕ) :
    ‖(Gamma (s + k))⁻¹‖ ≤ 2 ^ k * ‖(Gamma s)⁻¹‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hre : 1 / 2 ≤ (s + k).re := by
      simp only [add_re, natCast_re]; linarith [k.cast_nonneg (α := ℝ)]
    have hnorm : 1 / 2 ≤ ‖s + k‖ := hre.trans (re_le_norm _)
    rw [one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (s + k), norm_mul] at ih
    rw [Nat.cast_succ, ← add_assoc, pow_succ]
    nlinarith [norm_nonneg (Gamma (s + k + 1))⁻¹]

/-! ### The order derivative of `I_ν` at `ν = 0` -/

/-- `I_ν(x) = (x/2)^ν · Σ_k ((x/2)²)^k / (Γ(k+ν+1) k!)`. -/
private lemma besselI_eq_cpow_mul {x : ℝ} (hx : x ≠ 0) (ν : ℂ) :
    besselI ν x = ((x / 2 : ℝ) : ℂ) ^ ν *
      ∑' k : ℕ, (((x / 2 : ℝ) : ℂ) ^ 2) ^ k * (Gamma (k + ν + 1))⁻¹ / k ! := by
  have hc : ((x / 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast div_ne_zero hx two_ne_zero
  rw [besselI, ← tsum_mul_left]
  congr 1
  funext k
  rw [cpow_add _ _ hc, show (2 * (k : ℂ)) = ((2 * k : ℕ) : ℂ) by push_cast; ring, cpow_natCast,
    pow_mul]
  ring

/-- Termwise differentiation (Weierstrass) of the order-dependent factor
`Σ_k y^k / (Γ(k+ν+1) k!)` of `I_ν` at `ν = 0`, using `(1/Γ)'(k+1) = -(H_k - γ)/k!`. -/
private lemma hasDerivAt_besselI_factor (y : ℂ) :
    HasDerivAt (fun ν : ℂ => ∑' k : ℕ, y ^ k * (Gamma (k + ν + 1))⁻¹ / k !)
      (∑' k : ℕ, y ^ k * (-((harmonic k : ℂ) - Real.eulerMascheroniConstant) / k !) / k !) 0 := by
  set F : ℕ → ℂ → ℂ := fun k ν => y ^ k * (Gamma (k + ν + 1))⁻¹ / k ! with hF
  have hcont : ContinuousOn (fun ν : ℂ => (Gamma (ν + 1))⁻¹) (Metric.closedBall 0 (1 / 2)) :=
    (differentiable_one_div_Gamma.continuous.comp (continuous_id.add continuous_const)).continuousOn
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) (1 / 2)).exists_bound_of_continuousOn hcont
  set u : ℕ → ℝ := fun k => M * ((2 * ‖y‖) ^ k / k !) with hu_def
  have hu : Summable u := (Real.summable_pow_div_factorial _).mul_left M
  have hdiff : ∀ k, DifferentiableOn ℂ (F k) (Metric.ball 0 (1 / 2)) := fun k =>
    (((differentiable_one_div_Gamma.comp
      (((differentiable_const _).add differentiable_id).add (differentiable_const _))).const_mul
        _).div_const _).differentiableOn
  have hle : ∀ k ν, ν ∈ Metric.ball (0 : ℂ) (1 / 2) → ‖F k ν‖ ≤ u k := by
    intro k ν hν
    have hre : 1 / 2 ≤ (ν + 1).re := by
      have h1 := (abs_re_le_norm ν).trans (le_of_lt (mem_ball_zero_iff.mp hν))
      simp only [add_re, one_re]
      linarith [neg_abs_le ν.re]
    have hb := norm_inv_Gamma_add_nat_le hre k
    rw [show ν + 1 + k = k + ν + 1 by ring] at hb
    have hMν := hM ν (Metric.ball_subset_closedBall hν)
    calc ‖F k ν‖ = ‖y‖ ^ k * ‖(Gamma (k + ν + 1))⁻¹‖ / k ! := by
          simp [hF]
      _ ≤ ‖y‖ ^ k * (2 ^ k * M) / k ! := by
          gcongr
          exact hb.trans (by gcongr)
      _ = u k := by
          show _ = M * ((2 * ‖y‖) ^ k / k !)
          rw [mul_pow]; ring
  have hz : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (1 / 2) := Metric.mem_ball_self (by norm_num)
  have hsum := hasSum_deriv_of_summable_norm hu hdiff Metric.isOpen_ball hle hz
  have hDiffAt : DifferentiableAt ℂ (fun ν => ∑' k, F k ν) 0 :=
    (differentiableOn_tsum_of_summable_norm hu hdiff Metric.isOpen_ball hle).differentiableAt
      (Metric.isOpen_ball.mem_nhds hz)
  have hterm : ∀ k : ℕ, deriv (F k) 0 =
      y ^ k * (-((harmonic k : ℂ) - Real.eulerMascheroniConstant) / k !) / k ! := by
    intro k
    have hin : HasDerivAt (fun ν : ℂ => (k : ℂ) + ν + 1) 1 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_add (k : ℂ)).add_const 1
    have hρ : HasDerivAt (fun s : ℂ => (Gamma s)⁻¹)
        (-((harmonic k : ℂ) - Real.eulerMascheroniConstant) / k !) ((k : ℂ) + 0 + 1) := by
      rw [add_zero]; exact hasDerivAt_inv_Gamma_nat_add_one k
    have h := ((hρ.comp (0 : ℂ) hin).const_mul (y ^ k)).div_const (k ! : ℂ)
    rw [mul_one] at h
    exact h.deriv
  have htsum := hsum.tsum_eq
  simp_rw [hterm] at htsum
  rw [htsum]
  exact hDiffAt.hasDerivAt

/-- The order derivative of `I_ν(x)` at `ν = 0` (DLMF 10.38.1 at `ν = 0`):
`∂_ν I_ν(x)|_{ν=0} = ln(x/2) · I₀(x) - Σ_k (H_k - γ) (x²/4)^k / (k!)²`. -/
theorem hasDerivAt_besselI_zero {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun ν => besselI ν x)
      (Real.log (x / 2) * ∑' k : ℕ, ((x ^ 2 / 4 : ℝ) : ℂ) ^ k / (k ! : ℂ) ^ 2
        - ∑' k : ℕ, ((harmonic k : ℂ) - Real.eulerMascheroniConstant) * ((x ^ 2 / 4 : ℝ) : ℂ) ^ k
          / (k ! : ℂ) ^ 2) 0 := by
  set c : ℂ := ((x / 2 : ℝ) : ℂ) with hc_def
  have hc : c ≠ 0 := by rw [hc_def]; exact_mod_cast div_ne_zero hx.ne' two_ne_zero
  have hy : c ^ 2 = ((x ^ 2 / 4 : ℝ) : ℂ) := by rw [hc_def]; push_cast; ring
  have hpow : HasDerivAt (fun ν : ℂ => c ^ ν) (c ^ (0 : ℂ) * log c) 0 :=
    (hasStrictDerivAt_const_cpow (Or.inl hc)).hasDerivAt
  have h : HasDerivAt
      (fun ν : ℂ => c ^ ν * ∑' k : ℕ, (c ^ 2) ^ k * (Gamma (k + ν + 1))⁻¹ / k !)
      (c ^ (0 : ℂ) * log c * ∑' k : ℕ, (c ^ 2) ^ k * (Gamma (k + 0 + 1))⁻¹ / k ! +
        c ^ (0 : ℂ) * ∑' k : ℕ, (c ^ 2) ^ k *
          (-((harmonic k : ℂ) - Real.eulerMascheroniConstant) / k !) / k !) 0 :=
    hpow.mul (hasDerivAt_besselI_factor (c ^ 2))
  rw [show (fun ν => besselI ν x) = fun ν : ℂ =>
      c ^ ν * ∑' k : ℕ, (c ^ 2) ^ k * (Gamma (k + ν + 1))⁻¹ / k ! from
    funext (besselI_eq_cpow_mul hx.ne')]
  refine h.congr_deriv ?_
  rw [cpow_zero, one_mul, one_mul, hc_def, ← ofReal_log (by positivity), ← hc_def, hy,
    sub_eq_add_neg, ← tsum_neg]
  congr 2
  · refine tsum_congr fun k => ?_
    rw [add_zero, Gamma_nat_eq_factorial]
    ring
  · funext k
    ring

/-! ### The removable singularity at `ν = 0` -/

/-- **`K₀` is the limit of the non-integer-order formula.** The quotient
`π/2 · (I_{-ν}(x) - I_ν(x)) / sin(νπ)` (DLMF 10.27.4), which is `0/0` at `ν = 0`, tends to the
order-zero series `-ln(x/2) I₀(x) + Σ_k (H_k - γ) (x²/4)^k/(k!)²` (DLMF 10.31.1 at `n = 0`) as
`ν → 0` through complex `ν ≠ 0`. -/
theorem tendsto_besselKQuot_zero {x : ℝ} (hx : 0 < x) :
    Tendsto (fun ν => besselKQuot ν x) (𝓝[≠] 0) (𝓝 (besselKZero x)) := by
  set D : ℂ := Real.log (x / 2) * ∑' k : ℕ, ((x ^ 2 / 4 : ℝ) : ℂ) ^ k / (k ! : ℂ) ^ 2
    - ∑' k : ℕ, ((harmonic k : ℂ) - Real.eulerMascheroniConstant) * ((x ^ 2 / 4 : ℝ) : ℂ) ^ k
      / (k ! : ℂ) ^ 2 with hD
  have hI : HasDerivAt (fun ν => besselI ν x) D 0 := hasDerivAt_besselI_zero hx
  have hIneg : HasDerivAt (fun ν => besselI (-ν) x) (-D) 0 := by
    have h0 : HasDerivAt (fun ν => besselI ν x) D (-0) := by rwa [neg_zero]
    have h : HasDerivAt (fun ν => besselI (-ν) x) (D * (-1)) 0 :=
      h0.comp (0 : ℂ) (hasDerivAt_neg (0 : ℂ))
    exact h.congr_deriv (by ring)
  have hN : HasDerivAt (fun ν => besselI (-ν) x - besselI ν x) (-D - D) 0 := hIneg.sub hI
  have hS : HasDerivAt (fun ν : ℂ => sin (π * ν)) π 0 := by
    have h : HasDerivAt (fun ν : ℂ => sin (π * ν)) (cos ((π : ℂ) * 0) * ((π : ℂ) * 1)) 0 :=
      (hasDerivAt_sin ((π : ℂ) * 0)).comp (0 : ℂ) ((hasDerivAt_id (0 : ℂ)).const_mul (π : ℂ))
    exact h.congr_deriv (by simp)
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hlim := (hN.tendsto_slope.div hS.tendsto_slope hπ).const_mul ((π : ℂ) / 2)
  have hval : (π : ℂ) / 2 * ((-D - D) / π) = besselKZero x := by
    rw [besselKZero, hD]
    push_cast
    field_simp
    ring
  rw [← hval]
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ν hν
  have hν' : ν ≠ 0 := hν
  show (π : ℂ) / 2 * (slope _ 0 ν / slope _ 0 ν) = _
  rw [slope_def_field, slope_def_field]
  simp only [besselKQuot, neg_zero, sub_self, sub_zero, mul_zero, sin_zero]
  rw [div_div_div_cancel_right₀ hν', mul_div_assoc]
  push_cast
  ring

/-- The real-order version of `tendsto_besselKQuot_zero`: `ν → 0` through real `ν ≠ 0`, the
form in which QuantLib evaluates `K_ν`. -/
theorem tendsto_besselKQuot_zero_real {x : ℝ} (hx : 0 < x) :
    Tendsto (fun ν : ℝ => besselKQuot ν x) (𝓝[≠] 0) (𝓝 (besselKZero x)) := by
  have hofReal : Tendsto (fun ν : ℝ => (ν : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ν hν
      exact ofReal_ne_zero.mpr hν
  exact (tendsto_besselKQuot_zero hx).comp hofReal

end MathFin
