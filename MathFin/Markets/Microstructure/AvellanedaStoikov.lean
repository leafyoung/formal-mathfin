/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFin.Markets.Microstructure.MarketMakingRiccati
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Avellaneda–Stoikov quotes: inventory shift, limits and the intensity-sup maximiser

Avellaneda and Stoikov (*High-frequency trading in a limit order book*, Quantitative Finance
8(3), 2008) quote, for a mid `s` following `dS = σ dW`, fill intensities `A e^{-κδ}` and CARA
risk aversion `γ`, around the reservation price `r = s − q γ σ² τ` (their eq. (29), `τ = T − t`)
with spread `γ σ² τ + (2/γ) log (1 + γ/κ)` (their eq. (30)). These are, for interior
inventories, the first-order short-horizon expansion of the exact inventory-bounded quotes of
Guéant, Lehalle and
Fernandez-Tapia (*Dealing with the inventory risk*, Math. Financ. Econ. 7, 2013, footnote 8;
next to the inventory bounds the expansion gains a boundary term).

We state the closed forms on the library's quote constant `quoteConstA γ 1 κ` and prove:

* `asBid_eq_mmQuoteBid`, `asAsk_eq_mmQuoteAsk`: the A-S quotes are the `MarketMakingRiccati` greedy
  quotes with `A(t) = γ σ² (T − t) / 2`, `B = 0`, `z = 1`.
* `asReservation_succ`: one more unit of inventory lowers the reservation price by `γ σ² τ`.
* `asBid_neg`: the symmetry `δᵇ(−q) = δᵃ(q)`.
* `asSpread_pos`, `quoteConstA_one_pos`: the spread is positive.
* `tendsto_quoteConstA_one_zero`, `tendsto_asSpread_gamma_zero`: as `γ → 0⁺` the spread tends to
  `2/κ`.
* `quoteConstA_one_strictAntiOn_kappa`: the constant `c`, hence the spread at fixed `γ σ² τ`,
  is strictly decreasing in `κ`.
* `expIntensityGain_le`: `δ* = −p + log (1 + γ/κ) / γ` attains the sup of the
  exponential-intensity gain; `expIntensityQuote_neg_eq` identifies it with
  `MarketMakingRiccati`'s quote map `expIntensityQuote c (−p)` (that file's `p` has the opposite
  sign convention). Uniqueness of the maximiser is not proved here.

## Scope

Statements about the closed forms only. Not formalised: the stochastic control problem, the
HJB equation, its CARA reduction, and the GLFT linear system.

## Tags

Avellaneda–Stoikov, market making, reservation price, bid-ask spread, inventory risk
-/

@[expose] public section

namespace MathFin

open Real Filter Topology Set

/-- **A-S reservation price** `r = s − q γ σ² τ` (Avellaneda–Stoikov eq. (29)). -/
noncomputable def asReservation (s q γ σ τ : ℝ) : ℝ := s - q * γ * σ ^ 2 * τ

/-- **A-S bid distance** `δᵇ = c + ((1 + 2q)/2) γ σ² τ`, `c = log (1 + γ/κ) / γ`. -/
noncomputable def asBid (γ σ κ τ q : ℝ) : ℝ :=
  quoteConstA γ 1 κ + (1 + 2 * q) / 2 * (γ * σ ^ 2 * τ)

/-- **A-S ask distance** `δᵃ = c + ((1 − 2q)/2) γ σ² τ`. -/
noncomputable def asAsk (γ σ κ τ q : ℝ) : ℝ :=
  quoteConstA γ 1 κ + (1 - 2 * q) / 2 * (γ * σ ^ 2 * τ)

variable {γ σ κ τ q : ℝ}

/-- The spread is Avellaneda–Stoikov eq. (30), independent of the inventory. -/
theorem asBid_add_asAsk :
    asBid γ σ κ τ q + asAsk γ σ κ τ q = γ * σ ^ 2 * τ + 2 * quoteConstA γ 1 κ := by
  unfold asBid asAsk; ring

/-- The quotes are centred on the reservation price: `((s − δᵇ) + (s + δᵃ))/2 = r`. -/
theorem asReservation_eq_midpoint (s : ℝ) :
    asReservation s q γ σ τ = ((s - asBid γ σ κ τ q) + (s + asAsk γ σ κ τ q)) / 2 := by
  unfold asReservation asBid asAsk; ring

/-- **Inventory shift**: one more unit lowers the reservation price by `γ σ² τ`. -/
theorem asReservation_succ (s : ℝ) :
    asReservation s (q + 1) γ σ τ = asReservation s q γ σ τ - γ * σ ^ 2 * τ := by
  unfold asReservation; ring

/-- **Symmetry**: `δᵇ(−q) = δᵃ(q)`. -/
theorem asBid_neg : asBid γ σ κ τ (-q) = asAsk γ σ κ τ q := by
  unfold asBid asAsk; ring

/-- At the horizon the bid distance equals the constant `c` (the ask follows by `asBid_neg`). -/
theorem asBid_tau_zero : asBid γ σ κ 0 q = quoteConstA γ 1 κ := by
  simp [asBid]

/-- The A-S bid is the `MarketMakingRiccati` greedy bid with `A(t) = γ σ² (T − t)/2`, `B = 0`,
`z = 1`. -/
theorem asBid_eq_mmQuoteBid (T t : ℝ) :
    asBid γ σ κ (T - t) q =
      mmQuoteBid (fun t ↦ γ * σ ^ 2 * (T - t) / 2) (fun _ ↦ 0) 1 (quoteConstA γ 1 κ) t q := by
  unfold asBid mmQuoteBid expIntensityQuote; ring

/-- The A-S ask is the `MarketMakingRiccati` greedy ask with the same `A`, `B`, `z`. -/
theorem asAsk_eq_mmQuoteAsk (T t : ℝ) :
    asAsk γ σ κ (T - t) q =
      mmQuoteAsk (fun t ↦ γ * σ ^ 2 * (T - t) / 2) (fun _ ↦ 0) 1 (quoteConstA γ 1 κ) t q := by
  unfold asAsk mmQuoteAsk expIntensityQuote; ring

/-- The quote constant is positive. -/
theorem quoteConstA_one_pos (hγ : 0 < γ) (hκ : 0 < κ) : 0 < quoteConstA γ 1 κ := by
  unfold quoteConstA
  have : 0 < Real.log (1 + γ * 1 / κ) :=
    Real.log_pos (by have := div_pos (mul_pos hγ one_pos) hκ; linarith)
  positivity

/-- **Positivity of the spread** for `τ ≥ 0`. -/
theorem asSpread_pos (hγ : 0 < γ) (hκ : 0 < κ) (hτ : 0 ≤ τ) :
    0 < asBid γ σ κ τ q + asAsk γ σ κ τ q := by
  rw [asBid_add_asAsk]
  have := quoteConstA_one_pos hγ hκ
  have : 0 ≤ γ * σ ^ 2 * τ := by positivity
  linarith

/-- **Risk-neutral limit of the quote constant**: `log (1 + γ/κ)/γ → 1/κ` as `γ → 0⁺`. -/
theorem tendsto_quoteConstA_one_zero (κ : ℝ) :
    Tendsto (fun γ ↦ quoteConstA γ 1 κ) (𝓝[>] 0) (𝓝 (1 / κ)) := by
  have h := (Real.tendsto_mul_log_one_add_div_atTop (1 / κ)).comp tendsto_inv_nhdsGT_zero
  refine h.congr fun γ ↦ ?_
  simp only [Function.comp, quoteConstA, mul_one, one_div, div_inv_eq_mul]
  ring_nf

/-- **Risk-neutral limit of the spread**: as `γ → 0⁺` the A-S spread tends to `2/κ`. -/
theorem tendsto_asSpread_gamma_zero (σ κ τ q : ℝ) :
    Tendsto (fun γ ↦ asBid γ σ κ τ q + asAsk γ σ κ τ q) (𝓝[>] 0) (𝓝 (2 / κ)) := by
  have hc := tendsto_quoteConstA_one_zero κ
  have hlin : Tendsto (fun γ : ℝ ↦ γ * σ ^ 2 * τ) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun γ : ℝ ↦ γ * σ ^ 2 * τ) (𝓝 0) (𝓝 (0 * σ ^ 2 * τ)) :=
      ((continuous_id.mul continuous_const).mul continuous_const).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  have := hlin.add (hc.const_mul 2)
  simp only [funext fun γ ↦ (asBid_add_asAsk (γ := γ) (σ := σ) (κ := κ) (τ := τ) (q := q))]
  convert this using 2; ring

/-- **The quote constant `c` is strictly decreasing in `κ`** (for fixed `γ > 0`); by
`asBid_add_asAsk` so is the spread at fixed `γ σ² τ`. -/
theorem quoteConstA_one_strictAntiOn_kappa (hγ : 0 < γ) :
    StrictAntiOn (fun κ ↦ quoteConstA γ 1 κ) (Ioi 0) := by
  intro κ₁ h₁ κ₂ h₂ hlt
  simp only [mem_Ioi] at h₁ h₂
  change 1 / (γ * 1) * Real.log (1 + γ * 1 / κ₂) < 1 / (γ * 1) * Real.log (1 + γ * 1 / κ₁)
  have hd : γ * 1 / κ₂ < γ * 1 / κ₁ := by
    rw [mul_one]; exact div_lt_div_of_pos_left hγ h₁ hlt
  have hpos : 0 < 1 + γ * 1 / κ₂ := by
    have := div_pos (mul_pos hγ one_pos) h₂; linarith
  have hlog : Real.log (1 + γ * 1 / κ₂) < Real.log (1 + γ * 1 / κ₁) :=
    Real.log_lt_log hpos (by linarith)
  have hg : 0 < 1 / (γ * 1) := by positivity
  exact mul_lt_mul_of_pos_left hlog hg

/-- **Pointwise maximiser of the exponential-intensity Hamiltonian** (cf. the proof of GLFT 2013,
Thm. 1; derived in the companion spec, section 2): for `A ≥ 0` and `γ, κ > 0`, the gain
`(A/γ) e^{−κδ} (1 − e^{−γ(δ + p)})` attains its sup at `δ* = −p + log (1 + γ/κ)/γ`.
-/
theorem expIntensityGain_le (A p δ : ℝ) (hA : 0 ≤ A) (hγ : 0 < γ) (hκ : 0 < κ) :
    A / γ * Real.exp (-κ * δ) * (1 - Real.exp (-γ * (δ + p))) ≤
      A / γ * Real.exp (-κ * (-p + quoteConstA γ 1 κ)) *
        (1 - Real.exp (-γ * (-p + quoteConstA γ 1 κ + p))) := by
  set c := quoteConstA γ 1 κ with hc
  have hκγ : 0 < κ + γ := by linarith
  have hcl : γ * c = Real.log ((κ + γ) / κ) := by
    rw [hc, quoteConstA]; field_simp
  have hystar : Real.exp (-γ * c) = κ / (κ + γ) := by
    rw [show -γ * c = -(γ * c) by ring, hcl, Real.exp_neg, Real.exp_log (by positivity)]
    field_simp
  have hq : (1 : ℝ) - κ / (κ + γ) = γ / (κ + γ) := by field_simp; ring
  rw [show -γ * (-p + c + p) = -γ * c by ring, hystar, hq, mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hA hγ.le)
  set y := Real.exp (-γ * (δ + p)) with hy
  have hy0 : 0 < y := Real.exp_pos _
  by_cases h : 1 - y ≤ 0
  · exact (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le h).trans (by positivity)
  push Not at h
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul (by positivity) h.ne',
    Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_exp]
  -- two tangent-line bounds `log x ≤ x - 1`, weights `κ/γ` and `1`, telescope to `0`
  have hlogy : Real.log y = -γ * (δ + p) := by rw [hy, Real.log_exp]
  have h1 := Real.log_le_sub_one_of_pos (show 0 < y * ((κ + γ) / κ) by positivity)
  rw [Real.log_mul hy0.ne' (by positivity), hlogy, ← hcl] at h1
  have h2 := Real.log_le_sub_one_of_pos (show 0 < (1 - y) * ((κ + γ) / γ) by positivity)
  rw [Real.log_mul h.ne' (by positivity)] at h2
  have h3 : Real.log (γ / (κ + γ)) = -Real.log ((κ + γ) / γ) := by
    rw [← Real.log_inv, inv_div]
  have h1' := mul_le_mul_of_nonneg_left h1 (div_pos hκ hγ).le
  have e1 : κ / γ * (-γ * (δ + p) + γ * c) = -κ * (δ + p) + κ * c := by field_simp
  have e2 : κ / γ * (y * ((κ + γ) / κ) - 1) + ((1 - y) * ((κ + γ) / γ) - 1) = 0 := by
    field_simp; ring
  rw [e1] at h1'
  rw [h3]
  linarith

/-- The maximiser of `expIntensityGain_le` is `MarketMakingRiccati`'s quote map at `−p`. -/
theorem expIntensityQuote_neg_eq (p : ℝ) :
    expIntensityQuote (quoteConstA γ 1 κ) (-p) = -p + quoteConstA γ 1 κ := rfl

end MathFin
