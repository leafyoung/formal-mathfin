/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Models.Jumps.MertonPrices

/-!
# The Merton call price solves its integro-differential equation

In Merton's jump-diffusion with jump intensity `Λ`, Gaussian log-jump law `ν`
(`mertonLogJumpLaw k δ`) and mean relative jump `k = ∫ (e^y - 1) dν`, the call price `V(t, S)`
before the expiry `T` satisfies

  `∂_t V + ½σ²S² ∂_SS V + (r - Λk) S ∂_S V - r V + Λ ∫ (V(t, S e^y) - V(t, S)) dν(y) = 0`.

The equation is proved from the Poisson series of Black–Scholes prices, term by term. Over a time
to maturity `τ` the expected number of jumps is `Λτ`, so `τ` enters the series through the
Poisson weights, the conditional spots `S e^{-kΛτ} (1 + k)ⁿ` and the conditional volatilities
`√(σ² + nδ²/τ)`.

* One more jump, averaged over its law, moves the `n`-jump price to the `(n + 1)`-jump price: a
  Gaussian mixture of Black–Scholes prices is a Black–Scholes price.
* The weights `wₙ` of `Poisson(Λτ)` have `τ`-derivative `Λ(wₙ₋₁ - wₙ)`. Summed against the
  conditional prices this is the jump integral.
* The total variance `σ²τ + nδ²` of the `n`-jump price grows at the rate `σ²` for every `n`. The
  derivative of the `n`-jump price is therefore the Black–Scholes operator with volatility `σ` and
  drift `r - Λk`.

## Main results

* `integral_mertonCallTerm_mul_exp`: the mean over one jump of the `n`-jump price is the
  `(n + 1)`-jump price.
* `integrable_mertonCallFormula_mul_exp`, `integral_mertonCallFormula_mul_exp`: the price after a
  jump is integrable, and its mean is the Poisson mean of the `(n + 1)`-jump prices.
* `hasDerivAt_mertonCallFormula_tau`: the derivative of the series in the time to maturity.
* `mertonCallPrice_satisfies_pide`: the integro-differential equation for the call price.

## References

* [R. C. Merton, *Option pricing when underlying stock returns are discontinuous*][Merton1976],
  for the model. The original was not consulted for the equation, which is taken from the next
  reference.
* [M. Abedi, *Entropic Dynamics of Jump-Diffusion Option Pricing*][Abedi2026], equation (71),
  which attributes the equation to Merton.

## Tags

Merton jump-diffusion, partial integro-differential equation, PIDE, theta, Poisson mixture,
term-by-term differentiation, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Real Filter Set
open scoped NNReal Topology Nat

variable {S K r σ T k δ : ℝ} {Λ : ℝ≥0}

/-! ### The jump integral -/

private lemma mertonSpot_mul_exp (S k y : ℝ) (Λ : ℝ≥0) (n : ℕ) :
    mertonSpot (S * rexp y) k Λ n = mertonSpot S k Λ n * rexp y := by
  unfold mertonSpot
  ring

private lemma mertonSpot_succ (S k : ℝ) (Λ : ℝ≥0) (n : ℕ) :
    mertonSpot S k Λ (n + 1) = mertonSpot S k Λ n * (1 + k) := by
  unfold mertonSpot
  ring

/-- **One more jump.** The mean of the `n`-jump call price over one jump of the spot is the
`(n + 1)`-jump call price: the log-jump adds `δ²` to the total variance and its mean multiplies
the conditional spot by `1 + k`. -/
theorem integral_mertonCallTerm_mul_exp (hS : 0 < S) (hK : 0 < K) (hσ : 0 < σ) (hT : 0 < T)
    (hk : -1 < k) (n : ℕ) :
    ∫ y, mertonCallTerm (S * rexp y) K r σ T k δ Λ n ∂mertonLogJumpLaw k δ
      = mertonCallTerm S K r σ T k δ Λ (n + 1) := by
  have hvar : mertonVol σ δ T (n + 1) ^ 2 * T
      = mertonVol σ δ T n ^ 2 * T + ((δ ^ 2).toNNReal : ℝ) := by
    rw [mertonVol_sq_mul σ δ hT, mertonVol_sq_mul σ δ hT, Real.coe_toNNReal _ (sq_nonneg δ)]
    push_cast
    ring
  simp only [mertonCallTerm_eq_bsCallFormula, mertonSpot_mul_exp]
  rw [mertonLogJumpLaw, integral_bsCallFormula_mul_exp_gaussianReal_of_sq
    (mertonSpot_pos hS hk Λ n) hK (mertonVol_pos hσ hT n) (mertonVol_pos hσ hT (n + 1)) hT _ hvar,
    Real.coe_toNNReal _ (sq_nonneg δ), sub_add_cancel, Real.exp_log (by linarith),
    mertonSpot_succ]

private lemma integrable_mertonCallTerm_mul_exp (hS : 0 < S) (hK : 0 < K) (hσ : 0 < σ)
    (hT : 0 < T) (hk : -1 < k) (n : ℕ) :
    Integrable (fun y ↦ mertonCallTerm (S * rexp y) K r σ T k δ Λ n) (mertonLogJumpLaw k δ) := by
  simp only [mertonCallTerm_eq_bsCallFormula, mertonSpot_mul_exp]
  exact integrable_bsCallFormula_mul_exp aemeasurable_id (integrable_exp_gaussianReal _ _)
    (mertonSpot_pos hS hk Λ n) hK (mertonVol_pos hσ hT n) hT

private lemma summable_weights_mul_mertonCallTerm_succ (hS : 0 < S) (hK : 0 < K) (hσ : 0 < σ)
    (hT : 0 < T) (hk : -1 < k) :
    Summable fun n : ℕ ↦
      rexp (-(Λ : ℝ)) * (Λ : ℝ) ^ n / n ! * mertonCallTerm S K r σ T k δ Λ (n + 1) := by
  refine Summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg (by positivity) (mertonCallTerm_nonneg δ Λ hS hK hσ hT hk _))
    (fun n ↦ ?_) ((summable_weights_mul_mertonSpot S k Λ).mul_right (1 + k))
  rw [mul_assoc _ (mertonSpot S k Λ n), ← mertonSpot_succ]
  exact mul_le_mul_of_nonneg_left (mertonCallTerm_le_spot δ Λ hS hK hk _) (by positivity)

/-- The Merton call price after a jump is integrable over the log-jump law: it is nonnegative and
at most the spot. -/
theorem integrable_mertonCallFormula_mul_exp (hS : 0 < S) (hK : 0 < K) (hσ : 0 < σ) (hT : 0 < T)
    (hk : -1 < k) :
    Integrable (fun y ↦ mertonCallFormula (S * rexp y) K r σ T k δ Λ) (mertonLogJumpLaw k δ) := by
  have hpos (y : ℝ) : 0 < S * rexp y := mul_pos hS (Real.exp_pos y)
  have hcont : Continuous fun y ↦ mertonCallFormula (S * rexp y) K r σ T k δ Λ :=
    continuous_iff_continuousAt.2 fun y ↦
      (hasDerivAt_mertonCallFormula_spot hK hσ hT hk (hpos y)).continuousAt.comp
        (f := fun y ↦ S * rexp y) (by fun_prop)
  refine ((integrable_exp_gaussianReal _ _).const_mul S).mono' hcont.aestronglyMeasurable
    (ae_of_all _ fun y ↦ ?_)
  have h0 : 0 ≤ mertonCallFormula (S * rexp y) K r σ T k δ Λ :=
    integral_nonneg fun n ↦ mertonCallTerm_nonneg δ Λ (hpos y) hK hσ hT hk n
  rw [Real.norm_of_nonneg h0]
  exact (integral_mono (integrable_mertonCallTerm δ Λ (hpos y) hK hσ hT hk)
    (integrable_mertonSpot Λ (hpos y) hk)
    fun n ↦ mertonCallTerm_le_spot δ Λ (hpos y) hK hk n).trans_eq (integral_mertonSpot _ k Λ)

/-- **The mean Merton price after a jump** is the Poisson mean of the `(n + 1)`-jump prices. -/
theorem integral_mertonCallFormula_mul_exp (hS : 0 < S) (hK : 0 < K) (hσ : 0 < σ) (hT : 0 < T)
    (hk : -1 < k) :
    ∫ y, mertonCallFormula (S * rexp y) K r σ T k δ Λ ∂mertonLogJumpLaw k δ
      = ∑' n : ℕ, rexp (-(Λ : ℝ)) * (Λ : ℝ) ^ n / n !
          * mertonCallTerm S K r σ T k δ Λ (n + 1) := by
  have hterm (n : ℕ) : ∫ y, rexp (-(Λ : ℝ)) * (Λ : ℝ) ^ n / n !
        * mertonCallTerm (S * rexp y) K r σ T k δ Λ n ∂mertonLogJumpLaw k δ
      = rexp (-(Λ : ℝ)) * (Λ : ℝ) ^ n / n ! * mertonCallTerm S K r σ T k δ Λ (n + 1) := by
    rw [integral_const_mul, integral_mertonCallTerm_mul_exp hS hK hσ hT hk]
  simp only [mertonCallFormula_eq_tsum]
  rw [← integral_tsum_of_summable_integral_norm
    (fun n ↦ (integrable_mertonCallTerm_mul_exp hS hK hσ hT hk n).const_mul _)]
  · exact tsum_congr hterm
  · refine (summable_weights_mul_mertonCallTerm_succ (r := r) (δ := δ) (Λ := Λ)
      hS hK hσ hT hk).congr fun n ↦ ?_
    rw [← hterm]
    exact integral_congr_ae (ae_of_all _ fun y ↦ (Real.norm_of_nonneg (mul_nonneg (by positivity)
      (mertonCallTerm_nonneg δ Λ (mul_pos hS (Real.exp_pos y)) hK hσ hT hk n))).symm)

/-! ### The derivative in the time to maturity -/

/-- The derivative of the `n`-jump call price in the time to maturity `t`, with `Λt` expected
jumps. -/
private noncomputable def mertonCallTermRate (S K r σ k δ : ℝ) (Λ : ℝ≥0) (n : ℕ) (t : ℝ) : ℝ :=
  mertonSpot S k (Λ * t.toNNReal) n
      * gaussianPDFReal 0 1 (bsd1 (mertonSpot S k (Λ * t.toNNReal) n) K r (mertonVol σ δ t n) t)
      * (σ ^ 2 / (2 * (mertonVol σ δ t n * √t)))
    + r * (K * rexp (-(r * t))
      * Phi (bsd2 (mertonSpot S k (Λ * t.toNNReal) n) K r (mertonVol σ δ t n) t))
    - k * Λ * (mertonSpot S k (Λ * t.toNNReal) n
      * Phi (bsd1 (mertonSpot S k (Λ * t.toNNReal) n) K r (mertonVol σ δ t n) t))

/-- **The `n`-jump price in the time to maturity.** The total variance `σ²t + nδ²` moves at the
rate `σ²` and the conditional spot at the rate `-kΛ` times itself. The contributions of `d₁` and
`d₂` combine through `sϕ(d₁) = Ke^{-rt}ϕ(d₂)` (`bs_identity`), so only the derivative of
`d₁ - d₂ = √(σ²t + nδ²)` remains. -/
private lemma hasDerivAt_mertonCallTerm_tau (hS : 0 < S) (hK : 0 < K) (hσ : 0 < σ)
    (hk : -1 < k) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u ↦ mertonCallTerm S K r σ u k δ (Λ * u.toNNReal) n)
      (mertonCallTermRate S K r σ k δ Λ n t) t := by
  unfold mertonCallTermRate
  set s : ℝ → ℝ := fun u ↦ mertonSpot S k (Λ * u.toNNReal) n with hs_def
  set w : ℝ → ℝ := fun u ↦ mertonVol σ δ u n * √u
  have hspos (u : ℝ) : 0 < s u := mertonSpot_pos hS hk _ n
  have hwpos : 0 < w t := mul_pos (mertonVol_pos hσ ht n) (Real.sqrt_pos.2 ht)
  have hw_eq {u : ℝ} (hu : 0 < u) : w u = √(σ ^ 2 * u + n * δ ^ 2) := by
    rw [← mertonVol_sq_mul σ δ hu n, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (mertonVol_pos hσ hu n).le]
  have hw : HasDerivAt w (σ ^ 2 / (2 * w t)) t := by
    have h := ((((hasDerivAt_id t).const_mul (σ ^ 2)).add_const ((n : ℝ) * δ ^ 2)).sqrt
      (by simp only [id]; positivity)).congr_of_eventuallyEq
        ((eventually_gt_nhds ht).mono fun u hu ↦ hw_eq hu)
    refine h.congr_deriv ?_
    rw [hw_eq ht, mul_one, id]
  have hs : HasDerivAt s (-(k * Λ) * s t) t := by
    have h : HasDerivAt (fun u ↦ S * rexp (-(k * Λ) * u) * (1 + k) ^ n)
        (S * (rexp (-(k * Λ) * t) * (-(k * Λ))) * (1 + k) ^ n) t :=
      (((hasDerivAt_const_mul (-(k * Λ : ℝ))).exp).const_mul S).mul_const _
    have hexp {u : ℝ} (hu : 0 < u) : s u = S * rexp (-(k * Λ) * u) * (1 + k) ^ n := by
      simp only [hs_def, mertonSpot, NNReal.coe_mul, Real.coe_toNNReal _ hu.le]
      ring_nf
    refine (h.congr_of_eventuallyEq
      ((eventually_gt_nhds ht).mono fun u hu ↦ hexp hu)).congr_deriv ?_
    rw [hexp ht]
    ring
  have hd1 : DifferentiableAt ℝ (fun u ↦ bsd1 (s u) K r (mertonVol σ δ u n) u) t := by
    have hvol : DifferentiableAt ℝ (fun u ↦ mertonVol σ δ u n) t := by
      unfold mertonVol
      exact (((differentiableAt_const _).fun_div differentiableAt_fun_id ht.ne').const_add _).sqrt
        (by positivity)
    unfold bsd1
    exact (((hs.differentiableAt.div_const K).log (div_pos (hspos t) hK).ne').add
      (((hvol.pow 2).div_const 2).const_add r |>.mul differentiableAt_id)).div
        hw.differentiableAt hwpos.ne'
  have hd2 := hd1.hasDerivAt.sub hw
  have hdisc : HasDerivAt (fun u ↦ K * rexp (-r * u)) (K * (rexp (-r * t) * -r)) t :=
    (hasDerivAt_const_mul (-r)).exp.const_mul K
  have h := (hs.mul ((hasDerivAt_Phi _).comp t hd1.hasDerivAt)).sub
    (hdisc.mul ((hasDerivAt_Phi _).comp t hd2))
  refine h.congr_deriv ?_
  have hid := bs_identity (r := r) (hspos t) hK (mertonVol_pos (δ := δ) hσ ht n) ht
  rw [bsd2] at hid
  simp only [Function.comp_apply, Pi.sub_apply, bsd2, neg_mul] at hid ⊢
  linear_combination (deriv (fun u ↦ bsd1 (s u) K r (mertonVol σ δ u n) u) t
    - σ ^ 2 / (2 * w t)) * hid

/-- A bound for the derivative of the `n`-jump price, with `n` only in the conditional spot. -/
private lemma abs_mertonCallTerm_tau_le (hS : 0 < S) (hK : 0 < K) (hσ : 0 < σ) (hk : -1 < k)
    (n : ℕ) {t : ℝ} (ht : 0 < t) :
    |mertonCallTermRate S K r σ k δ Λ n t|
      ≤ mertonSpot S k (Λ * t.toNNReal) n * (σ / (2 * √t) + |k| * Λ)
        + |r| * (K * rexp (-(r * t))) := by
  unfold mertonCallTermRate
  have hs := (mertonSpot_pos hS hk (Λ * t.toNNReal) n).le
  have hv := le_mertonVol δ hσ.le ht n
  have hsq : 0 < √t := Real.sqrt_pos.2 ht
  have hfrac : σ ^ 2 / (2 * (mertonVol σ δ t n * √t)) ≤ σ / (2 * √t) := by
    rw [div_le_div_iff₀ (by positivity [mertonVol_pos (δ := δ) hσ ht n]) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 2 * σ * √t)]
  set s := mertonSpot S k (Λ * t.toNNReal) n
  set d₁ := bsd1 s K r (mertonVol σ δ t n) t
  set d₂ := bsd2 s K r (mertonVol σ δ t n) t
  have hv0 := mertonVol_pos (δ := δ) hσ ht n
  have h1 : |s * gaussianPDFReal 0 1 d₁ * (σ ^ 2 / (2 * (mertonVol σ δ t n * √t)))|
      ≤ s * (σ / (2 * √t)) := by
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg hs (gaussianPDFReal_nonneg 0 1 _)) (by positivity))]
    exact mul_le_mul (mul_le_of_le_one_right hs (gaussianPDFReal_zero_one_le_one _)) hfrac
      (by positivity) hs
  have h2 : |r * (K * rexp (-(r * t)) * Phi d₂)| ≤ |r| * (K * rexp (-(r * t))) := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg (by positivity) (Phi_nonneg _))]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) (Phi_le_one _))
      (abs_nonneg r)
  have h3 : |k * Λ * (s * Phi d₁)| ≤ |k| * Λ * s := by
    rw [abs_mul, abs_mul, NNReal.abs_eq, abs_of_nonneg (mul_nonneg hs (Phi_nonneg _))]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hs (Phi_le_one _)) (by positivity)
  linarith [abs_sub (s * gaussianPDFReal 0 1 d₁ * (σ ^ 2 / (2 * (mertonVol σ δ t n * √t)))
    + r * (K * rexp (-(r * t)) * Phi d₂)) (k * Λ * (s * Phi d₁)),
    abs_add_le (s * gaussianPDFReal 0 1 d₁ * (σ ^ 2 / (2 * (mertonVol σ δ t n * √t))))
      (r * (K * rexp (-(r * t)) * Phi d₂))]

/-- **Theta of the Merton series.** With `ΛT` expected jumps over the time to maturity `T`, the
derivative of the call price in `T` is the Black–Scholes operator at the volatility `σ` and the
drift `r - Λk`, applied through `mertonGamma` and `mertonDelta`, plus the jump integral. -/
theorem hasDerivAt_mertonCallFormula_tau (hS : 0 < S) (hK : 0 < K) (hσ : 0 < σ) (hT : 0 < T)
    (hk : -1 < k) :
    HasDerivAt (fun u ↦ mertonCallFormula S K r σ u k δ (Λ * u.toNNReal))
      (1 / 2 * σ ^ 2 * S ^ 2 * mertonGamma S K r σ T k δ (Λ * T.toNNReal)
        + (r - Λ * k) * S * mertonDelta S K r σ T k δ (Λ * T.toNNReal)
        - r * mertonCallFormula S K r σ T k δ (Λ * T.toNNReal)
        + Λ * ∫ y, (mertonCallFormula (S * rexp y) K r σ T k δ (Λ * T.toNNReal)
            - mertonCallFormula S K r σ T k δ (Λ * T.toNNReal)) ∂mertonLogJumpLaw k δ) T := by
  set A : ℕ → ℝ → ℝ := mertonCallTermRate S K r σ k δ Λ with hA
  set C : ℕ → ℝ → ℝ := fun n t ↦ mertonCallTerm S K r σ t k δ (Λ * t.toNNReal) n with hC
  set W : ℕ → ℝ → ℝ := fun n t ↦ rexp (-(Λ * t)) * (Λ * t) ^ n / n ! with hW
  set P : ℕ → ℝ → ℝ := fun n t ↦ rexp (-(Λ * t)) * (n * (Λ * t) ^ (n - 1)) / n ! with hP
  have hmean {t : ℝ} (ht : 0 < t) : ((Λ * t.toNNReal : ℝ≥0) : ℝ) = Λ * t := by
    rw [NNReal.coe_mul, Real.coe_toNNReal _ ht.le]
  have hseries {t : ℝ} (ht : 0 < t) :
      mertonCallFormula S K r σ t k δ (Λ * t.toNNReal) = ∑' n, W n t * C n t := by
    rw [mertonCallFormula_eq_tsum, hmean ht]
  have hP0 (t : ℝ) : P 0 t = 0 := by simp [hP]
  have hPsucc (n : ℕ) (t : ℝ) : P (n + 1) t = W n t := by
    simp only [hP, hW, Nat.factorial_succ, Nat.add_sub_cancel, Nat.cast_mul]
    field_simp
  have hweight (n : ℕ) (t : ℝ) : HasDerivAt (W n) (Λ * (P n t - W n t)) t := by
    have hl : HasDerivAt (fun u ↦ (Λ : ℝ) * u) Λ t := hasDerivAt_const_mul _
    refine ((hl.fun_neg.exp.mul (hl.pow n)).div_const _).congr_deriv ?_
    simp only [hP, hW, Pi.pow_apply]
    ring
  -- the bounds on `(T / 2, 2 T)`
  have hT2 : 0 < T / 2 := half_pos hT
  set x : ℝ := Λ * (2 * T)
  have hx0 : 0 ≤ x := by positivity
  have h1k : 0 < 1 + k := by linarith
  set B : ℝ := S * rexp (|k| * x)
  set D : ℝ := σ / (2 * √(T / 2)) + |k| * Λ
  set E : ℝ := |r| * (K * rexp (|r| * (2 * T)))
  set q : ℕ → ℝ := fun n ↦ x ^ n / n ! with hq
  set p : ℕ → ℝ := fun n ↦ n * x ^ (n - 1) / n ! with hp
  have hpsucc (n : ℕ) : p (n + 1) = q n := by
    simp only [hp, hq, Nat.factorial_succ, Nat.add_sub_cancel, Nat.cast_mul]
    field_simp
  have hqsum : Summable q := Real.summable_pow_div_factorial x
  have hqM : Summable fun n ↦ q n * (1 + k) ^ n :=
    (Real.summable_pow_div_factorial (x * (1 + k))).congr fun n ↦ by
      simp only [hq, mul_pow]
      ring
  have hpM : Summable fun n ↦ p n * (1 + k) ^ n := by
    refine (summable_nat_add_iff 1).1 ((hqM.mul_right (1 + k)).congr fun n ↦ ?_)
    rw [hpsucc]
    ring
  have hu : Summable fun n ↦ (Λ * B) * (p n * (1 + k) ^ n + q n * (1 + k) ^ n)
      + (B * D * (q n * (1 + k) ^ n) + E * q n) :=
    ((hpM.add hqM).mul_left _).add ((hqM.mul_left _).add (hqsum.mul_left _))
  have hderiv (n : ℕ) (t : ℝ) (ht : t ∈ Ioo (T / 2) (2 * T)) :
      HasDerivAt (fun u ↦ W n u * C n u)
        (Λ * (P n t - W n t) * C n t + W n t * A n t) t :=
    (hweight n t).mul (hasDerivAt_mertonCallTerm_tau hS hK hσ hk n (hT2.trans ht.1))
  have hbound (n : ℕ) (t : ℝ) (ht : t ∈ Ioo (T / 2) (2 * T)) :
      ‖Λ * (P n t - W n t) * C n t + W n t * A n t‖
        ≤ (Λ * B) * (p n * (1 + k) ^ n + q n * (1 + k) ^ n)
          + (B * D * (q n * (1 + k) ^ n) + E * q n) := by
    have ht0 : 0 < t := hT2.trans ht.1
    have hΛt : 0 ≤ (Λ : ℝ) * t := by positivity
    have hxt : (Λ : ℝ) * t ≤ x := mul_le_mul_of_nonneg_left ht.2.le Λ.2
    have hexp : rexp (-(Λ * t)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 hΛt)
    have hW0 : 0 ≤ W n t := by positivity
    have hP0' : 0 ≤ P n t := by positivity
    have hWq : W n t ≤ q n := div_le_div_of_nonneg_right
      ((mul_le_of_le_one_left (by positivity) hexp).trans (pow_le_pow_left₀ hΛt hxt n))
      (by positivity)
    have hPp : P n t ≤ p n := div_le_div_of_nonneg_right
      ((mul_le_of_le_one_left (by positivity) hexp).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hΛt hxt _) (by positivity))) (by positivity)
    have hspot0 := (mertonSpot_pos hS hk (Λ * t.toNNReal) n).le
    have hspot : mertonSpot S k (Λ * t.toNNReal) n ≤ B * (1 + k) ^ n := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hS.le)
        (by positivity)
      rw [hmean ht0, ← neg_mul]
      exact mul_le_mul (neg_le_abs k) hxt hΛt (abs_nonneg k)
    have hC0 : 0 ≤ C n t := mertonCallTerm_nonneg δ _ hS hK hσ ht0 hk n
    have hCB : C n t ≤ B * (1 + k) ^ n := (mertonCallTerm_le_spot δ _ hS hK hk n).trans hspot
    have hAB : |A n t| ≤ B * (1 + k) ^ n * D + E := by
      refine (abs_mertonCallTerm_tau_le hS hK hσ hk n ht0).trans (add_le_add
        (mul_le_mul hspot (add_le_add_left ?_ _) (by positivity) (by positivity)) ?_)
      · exact div_le_div_of_nonneg_left hσ.le (by positivity)
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht.1.le) two_pos.le)
      · refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK.le)
          (abs_nonneg r)
        rw [← neg_mul]
        exact mul_le_mul (neg_le_abs r) ht.2.le ht0.le (abs_nonneg r)
    have hPW : |P n t - W n t| ≤ p n + q n :=
      abs_le.2 ⟨by linarith, by linarith⟩
    calc ‖Λ * (P n t - W n t) * C n t + W n t * A n t‖
        ≤ Λ * |P n t - W n t| * C n t + W n t * |A n t| := by
          refine (abs_add_le _ _).trans_eq ?_
          rw [abs_mul, abs_mul, abs_mul, NNReal.abs_eq, abs_of_nonneg hC0, abs_of_nonneg hW0]
      _ ≤ Λ * (p n + q n) * (B * (1 + k) ^ n) + q n * (B * (1 + k) ^ n * D + E) := by
          gcongr
      _ = _ := by ring
  have hTmem : T ∈ Ioo (T / 2) (2 * T) := ⟨half_lt_self hT, by linarith⟩
  have hCsum : Summable fun n ↦ W n T * C n T := by
    have h := summable_weights_mul_mertonCallTerm (r := r) (δ := δ) (Λ := Λ * T.toNNReal)
      hS hK hσ hT hk
    rwa [hmean hT] at h
  have hmain := (hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo hderiv hbound
    hTmem hCsum hTmem).congr_of_eventuallyEq ((eventually_gt_nhds hT).mono fun _ ↦ hseries)
  refine hmain.congr_deriv (HasSum.tsum_eq ?_)
  have hjump : HasSum (fun n ↦ P n T * C n T)
      (∫ y, mertonCallFormula (S * rexp y) K r σ T k δ (Λ * T.toNNReal)
        ∂mertonLogJumpLaw k δ) := by
    refine (hasSum_nat_add_iff' 1).1 ?_
    rw [Finset.sum_range_one, hP0, zero_mul, sub_zero,
      integral_mertonCallFormula_mul_exp hS hK hσ hT hk]
    have h := (summable_weights_mul_mertonCallTerm_succ (r := r) (δ := δ)
      (Λ := Λ * T.toNNReal) hS hK hσ hT hk).hasSum
    simp only [hPsucc]
    rw [hmean hT] at h ⊢
    exact h
  have hprice : HasSum (fun n ↦ W n T * C n T)
      (mertonCallFormula S K r σ T k δ (Λ * T.toNNReal)) := hseries hT ▸ hCsum.hasSum
  have hdelta : HasSum _ (mertonDelta S K r σ T k δ (Λ * T.toNNReal)) :=
    (summable_mertonDelta_terms hk S).hasSum
  have hgamma : HasSum _ (mertonGamma S K r σ T k δ (Λ * T.toNNReal)) :=
    (summable_mertonGamma_terms hσ hT hk hS).hasSum
  rw [hmean hT] at hdelta hgamma
  rw [integral_sub (integrable_mertonCallFormula_mul_exp hS hK hσ hT hk) (integrable_const _),
    integral_const, probReal_univ, one_smul]
  refine ((((hgamma.mul_left (1 / 2 * σ ^ 2 * S ^ 2)).add
    (hdelta.mul_left ((r - Λ * k) * S))).sub (hprice.mul_left r)).add
      ((hjump.sub hprice).mul_left (Λ : ℝ))).congr_fun fun n ↦ ?_
  have hvol := (mertonVol_pos (δ := δ) hσ hT n).ne'
  have hsq := (Real.sqrt_pos.2 hT).ne'
  simp only [hA, hC, hW, mertonCallTermRate, mertonCallTerm, neg_mul]
  rw [mertonSpot_eq_mul_one S]
  field_simp
  ring

/-- **Merton's integro-differential equation.** Let `V(u, s)` be the Merton call price at time `u`
and spot `s`, for the expiry `T`, with `Λ(T - u)` expected jumps over the remaining life. The mean
relative jump under the log-jump law `ν` is `k`. For `K > 0`, `σ > 0`, `k > -1`, every `t < T` and
every `S > 0`, the price is
differentiable in time and twice differentiable in the spot, the price change at a jump is
integrable, and
`∂_t V + ½σ²S² ∂_SS V + (r - Λk) S ∂_S V - r V + Λ ∫ (V(t, S e^y) - V(t, S)) dν(y) = 0`. -/
theorem mertonCallPrice_satisfies_pide {t : ℝ} (hS : 0 < S) (hK : 0 < K) (hσ : 0 < σ)
    (hk : -1 < k) (ht : t < T) :
    let V : ℝ → ℝ → ℝ := fun u s ↦ mertonCallPrice s K r σ (T - u) k δ (Λ * (T - u).toNNReal)
    ∫ y, (rexp y - 1) ∂mertonLogJumpLaw k δ = k ∧ ∃ Vt VS VSS : ℝ,
      HasDerivAt (fun u ↦ V u S) Vt t ∧
      HasDerivAt (V t) VS S ∧
      HasDerivAt (deriv (V t)) VSS S ∧
      Integrable (fun y ↦ V t (S * rexp y) - V t S) (mertonLogJumpLaw k δ) ∧
      Vt + 1 / 2 * σ ^ 2 * S ^ 2 * VSS + (r - Λ * k) * S * VS - r * V t S
        + Λ * ∫ y, (V t (S * rexp y) - V t S) ∂mertonLogJumpLaw k δ = 0 := by
  intro V
  have hτ : 0 < T - t := sub_pos.2 ht
  have hV {u s : ℝ} (hu : u < T) (hs : 0 < s) :
      V u s = mertonCallFormula s K r σ (T - u) k δ (Λ * (T - u).toNNReal) :=
    mertonCallPrice_eq_formula hs hK hσ (sub_pos.2 hu) hk
  have hjump (y : ℝ) := hV ht (mul_pos hS (Real.exp_pos y))
  have hVt := ((hasDerivAt_mertonCallFormula_tau (r := r) (δ := δ) (Λ := Λ) hS hK hσ hτ
    hk).comp t ((hasDerivAt_id t).const_sub T)).congr_of_eventuallyEq
      ((eventually_lt_nhds ht).mono fun u hu ↦ hV hu hS)
  refine ⟨?_, _, _, _, hVt, hasDerivAt_mertonCallPrice_spot hK hσ hτ hk hS,
    hasDerivAt_deriv_mertonCallPrice_spot hK hσ hτ hk hS, ?_, ?_⟩
  · rw [mertonLogJumpLaw, integral_sub (integrable_exp_gaussianReal _ _) (integrable_const _),
      integral_exp_mertonJump hk, integral_const, probReal_univ, one_smul, add_sub_cancel_left]
  · simp only [hjump]
    exact (integrable_mertonCallFormula_mul_exp hS hK hσ hτ hk).sub (integrable_const _)
  · simp only [hjump, hV ht hS]
    ring

end MathFinLib
