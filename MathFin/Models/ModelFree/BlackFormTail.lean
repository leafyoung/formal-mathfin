/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, Yang Ye
-/
module

public import MathFin.Models.BlackScholes.LargeStrikeBounds
public import MathFin.Models.LocalVol.ForwardSmile
public import MathFin.Probability.Gaussian.NormalTail

/-!
# The tail condition for the Black form

A total-variance smile `w > 0` prices the forward-normalised call at log-strike `k` by the Black
form `blackForm k (w k) = Φ(d₊) − eᵏΦ(d₋)`. Roper's Theorem 2.1 asks of a call price function
that it vanish at large strikes. For the Black form this is a condition on `d₊` alone: the call
tends to `0` exactly when `d₊(k, w k) → −∞`.

The easy direction is the bound `0 ≤ eᵏΦ(d₋) ≤ 1/|d₋|` (the Mills bound `−xΦ(x) ≤ φ(x)`,
transported by `eᵏφ(d₋) = φ(d₊) ≤ 1`). Conversely, if `d₊` stays above some `y` along a sequence
of strikes, then `Φ(d₊) ≥ Φ(−|y|)` there, while `k = √w(√w/2 − d₊)` forces `√w` to grow, so the
same Mills bound makes `eᵏΦ(d₋)` small and the call stays away from `0`.

The SVI tail condition (`SVI.tendsto_bsSmile_zero_iff`) is the instance at the raw SVI variance.

## Main results

* `blackForm_tendsto_zero_iff_dpl_tendsto_atBot`: for an everywhere-positive total variance `w`,
  `blackForm k (w k) → 0` as `k → ∞` iff `d₊(k, w k) → −∞`.
* `bsV_eq_mul_blackForm`: the call in log-moneyness is the spot times the Black form,
  `bsV K r σ S T = S · blackForm (log (K / S) − rT) ((σ√T)²)`.
* `blackForm_le_exp_neg_dpl_sq`, `mul_gaussianPDFReal_le_blackForm`: the two large-strike
  bounds on the Black form in log-moneyness — where `d₊ ≤ 0`,
  `blackForm k w ≤ exp (−d₊(k, w)² / 2)`, and at `k ≥ 0`, for every `0 < η < 1`,
  `η · √w · φ(k / ((1 − η) √w) + √w / 2) ≤ blackForm k w`.

## References

* [Gulisashvili, *Asymptotic equivalence in Lee's moment formulas for the implied volatility and
  Piterbarg's conjecture*][Gulisashvili2010], Section 4 (the large-strike bounds at general
  scales, read here at the Black form)
* [Roper, *Arbitrage free implied volatility surfaces*][Roper2010], Theorem 2.1

## Tags

tail condition, Black form, total variance, large-strike behaviour, call price function,
no-arbitrage, smile, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFin

open ProbabilityTheory ForwardSmile Filter Topology

/-- **The tail condition for the Black form.** For an everywhere-positive total variance `w`,
the Black form `blackForm k (w k)` tends to `0` as `k → ∞` iff `d₊(k, w k)` tends to `−∞`. -/
theorem blackForm_tendsto_zero_iff_dpl_tendsto_atBot (w : ℝ → ℝ) (hw : ∀ k, 0 < w k) :
    Tendsto (fun k ↦ blackForm k (w k)) atTop (𝓝 0) ↔
      Tendsto (fun k ↦ dpl k (w k)) atTop atBot := by
  -- the Mills bound, transported by `eᵏφ(d₋) = φ(d₊) ≤ 1`
  have hmills (k : ℝ) : -dmi k (w k) * (Real.exp k * Phi (dmi k (w k))) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left (neg_mul_Phi_le_gaussianPDFReal (dmi k (w k)))
      (Real.exp_pos k).le
    rw [exp_mul_pdf_dmi (hw k)] at this
    linarith [gaussianPDFReal_zero_one_le_one (dpl k (w k))]
  have hE (k : ℝ) : 0 ≤ Real.exp k * Phi (dmi k (w k)) :=
    mul_nonneg (Real.exp_pos k).le (Phi_nonneg _)
  refine ⟨fun h ↦ tendsto_atBot.2 fun y ↦ ?_, fun h ↦ ?_⟩
  · set δ := Phi (-|y|)
    have hδ : 0 < δ := (Phi_mem_Ioo _).1
    set R := 4 / δ
    filter_upwards [(tendsto_order.1 h).2 (δ / 2) (half_pos hδ),
      eventually_ge_atTop (max 0 (R * (R / 2 + |y|)))] with k hlt hk
    by_contra hy
    have hy : y < dpl k (w k) := not_le.1 hy
    have hk0 : 0 ≤ k := (le_max_left _ _).trans hk
    have hs : 0 < Real.sqrt (w k) := Real.sqrt_pos.2 (hw k)
    -- `k = √w (√w/2 − d₊) < √w (R/2 + |y|)` would contradict `k ≥ R (R/2 + |y|)` were `√w ≤ R`
    have hRs : R < Real.sqrt (w k) := by
      by_contra hle
      have hk1 : k = Real.sqrt (w k) * (Real.sqrt (w k) / 2 - dpl k (w k)) := by
        rw [dpl_eq]; field_simp; ring
      have : Real.sqrt (w k) * (Real.sqrt (w k) / 2 - dpl k (w k)) < R * (R / 2 + |y|) :=
        (mul_lt_mul_of_pos_left (by linarith [neg_abs_le y]) hs).trans_le
          (mul_le_mul_of_nonneg_right (not_lt.1 hle) (by positivity))
      linarith [(le_max_right _ _).trans hk]
    have hd : 2 / δ ≤ -dmi k (w k) := by
      have : 0 ≤ k / Real.sqrt (w k) := div_nonneg hk0 hs.le
      rw [dmi_eq, neg_sub', neg_div]
      linarith [show R / 2 = 2 / δ by ring]
    have h6 : 2 / δ * (Real.exp k * Phi (dmi k (w k))) ≤ 1 :=
      (mul_le_mul_of_nonneg_right hd (hE k)).trans (hmills k)
    rw [div_mul_eq_mul_div, div_le_iff₀ hδ] at h6
    have h4 : δ ≤ Phi (dpl k (w k)) := strictMono_Phi.monotone (by linarith [neg_abs_le y])
    have h5 : blackForm k (w k) = Phi (dpl k (w k)) - Real.exp k * Phi (dmi k (w k)) := rfl
    linarith
  · have hneg : Tendsto (fun k ↦ -dmi k (w k)) atTop atTop := by
      refine tendsto_atTop_mono (fun k ↦ ?_) (tendsto_neg_atBot_atTop.comp h)
      have : dmi k (w k) = dpl k (w k) - Real.sqrt (w k) := by rw [dmi_eq, dpl_eq]; ring
      simp only [Function.comp_apply, this]
      linarith [Real.sqrt_nonneg (w k)]
    have hE0 : Tendsto (fun k ↦ Real.exp k * Phi (dmi k (w k))) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (tendsto_inv_atTop_zero.comp hneg) (Eventually.of_forall hE) ?_
      filter_upwards [hneg.eventually_gt_atTop 0] with k hk
      rw [Function.comp_apply, ← one_div, le_div_iff₀ hk]
      linarith [hmills k]
    simpa [blackForm] using (tendsto_Phi_atBot.comp h).sub hE0

/-- **The Black form prices the call**: the Black–Scholes call, in the log-moneyness
`k = log (K / S) − rT` and the total variance `w = (σ√T)²`, is the spot times the Black form:
`d₁ = d₊(k, w)` and `d₂ = d₋(k, w)` (`bsd1_eq_neg_sub`, at `√w = σ√T`), and the strike leg
carries `e^k = K e^{-rT} / S`. -/
theorem bsV_eq_mul_blackForm {K r σ S T : ℝ} (hK : 0 < K) (hS : 0 < S) (hσ : 0 < σ)
    (hT : 0 < T) :
    bsV K r σ S T =
      S * blackForm (Real.log (K / S) - r * T) ((σ * Real.sqrt T) ^ 2) := by
  have hsq : Real.sqrt ((σ * Real.sqrt T) ^ 2) = σ * Real.sqrt T :=
    Real.sqrt_sq (by positivity)
  set k := Real.log (K / S) - r * T with hk
  have hKe : K * Real.exp (-(r * T)) = S * Real.exp k := by
    rw [hk, Real.exp_sub, Real.exp_log (div_pos hK hS), Real.exp_neg]
    field_simp
  have hd1 : bsd1 S K r σ T = dpl k ((σ * Real.sqrt T) ^ 2) := by
    rw [bsd1_eq_neg_sub S K r hσ.ne' hT, dpl_eq, hsq]
    ring
  have hd2 : bsd2 S K r σ T = dmi k ((σ * Real.sqrt T) ^ 2) := by
    rw [bsd2, hd1, dpl_eq, hsq]
    unfold dmi
    rw [hsq]
    field_simp
    ring
  rw [bsV, hd1, hd2, blackForm, hKe]
  ring

/-- **The large-strike upper bound on the Black form**: where `d₊ ≤ 0`, dropping the strike leg
and applying the Chernoff bound `Φ(−x) ≤ exp (−x² / 2)` gives
`blackForm k w ≤ exp (−d₊(k, w)² / 2)` — the log-moneyness form of
`bsV_le_mul_exp_neg_bsd1_sq`. -/
theorem blackForm_le_exp_neg_dpl_sq {k w : ℝ} (h : dpl k w ≤ 0) :
    blackForm k w ≤ Real.exp (-(dpl k w) ^ 2 / 2) := by
  have h1 : blackForm k w ≤ Phi (dpl k w) := by
    have hp : (0:ℝ) ≤ Real.exp k * Phi (dmi k w) :=
      mul_nonneg (Real.exp_pos k).le (Phi_nonneg _)
    unfold blackForm
    linarith
  calc blackForm k w ≤ Phi (dpl k w) := h1
    _ = Phi (-(-dpl k w)) := by rw [neg_neg]
    _ ≤ Real.exp (-(-dpl k w) ^ 2 / 2) := Phi_neg_le_exp (by linarith)
    _ = Real.exp (-(dpl k w) ^ 2 / 2) := by rw [neg_sq]

/-- **The large-strike lower bound on the Black form**: at a log-moneyness `k ≥ 0`, for every
`0 < η < 1`, the mean-value bound of `mul_gaussianPDFReal_le_bsV` reads
`η · √w · φ(k / ((1 − η) √w) + √w / 2) ≤ blackForm k w` — the transport of the bound through
`bsV_eq_mul_blackForm` at the unit maturity. -/
theorem mul_gaussianPDFReal_le_blackForm {k w η : ℝ} (hw : 0 < w) (hk : 0 ≤ k)
    (hη : 0 < η) (hη1 : η < 1) :
    η * Real.sqrt w *
        gaussianPDFReal 0 1 (k / ((1 - η) * Real.sqrt w) + Real.sqrt w / 2)
      ≤ blackForm k w := by
  have hK : 0 < Real.exp k := Real.exp_pos k
  have htr := mul_gaussianPDFReal_le_bsV (K := Real.exp k) (r := 0) (σ := Real.sqrt w) (S := 1)
    (T := 1) one_pos hK (Real.sqrt_pos.2 hw) one_pos
    (by rw [Real.log_div (Real.exp_pos k).ne' one_ne_zero, Real.log_one, Real.log_exp,
      zero_mul, sub_zero, sub_zero]; exact hk)
    hη hη1
  rw [bsV_eq_mul_blackForm (K := Real.exp k) (r := 0) (σ := Real.sqrt w) (S := 1) (T := 1)
    hK one_pos (Real.sqrt_pos.2 hw) one_pos] at htr
  simp only [Real.log_div (Real.exp_pos k).ne' one_ne_zero, Real.log_one, Real.log_exp,
    sub_zero, Real.sqrt_one, mul_one, Real.sq_sqrt hw.le, one_mul] at htr
  exact htr

end MathFin
