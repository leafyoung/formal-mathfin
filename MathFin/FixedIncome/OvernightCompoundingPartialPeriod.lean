/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFin.FixedIncome.FRA

/-!
# Compounded overnight accrual at a date inside a fixing period

An overnight-indexed coupon compounds the fixings `rᵢ` over value-date
periods of year fraction `δᵢ`. Accrued to a date that lies `s` into period `n`,
the accrual factor is the first `n` full periods compounded, times period `n`
clipped to its elapsed span:

`C(n, s) = (∏_{i<n} (1 + rᵢ δᵢ)) · (1 + rₙ s)`.

On the forecast part the simple forward fixings `Fᵢ = (P(vᵢ)/P(vᵢ₊₁) - 1)/δᵢ`
telescope: `∏_{i ∈ [j, n)} (1 + Fᵢ δᵢ) = P(vⱼ)/P(vₙ)`. When the accrual date is
not a value date the telescoping product therefore closes one period early and
the clipped forward factor `1 + Fₙ s` is multiplied back on.

## Results

* `prod_Ico_forward_telescope`: the telescoping discount-factor identity.
* `clippedCompoundFactor_past_forecast`: the accrual factor with realized fixings
  before `j` and forward fixings from `j` on equals the past product times
  `P(vⱼ)/P(vₙ)` times the clipped forward factor.
* `clippedCompoundFactor_full_period`: at `s = δₙ` the clipped factor is the
  factor over `n + 1` full periods, so the two branches agree on a value date.
* `clippedCompoundFactor_congr`: the accrual factor depends only on fixings up
  to the accrual date.
* `proRataAccrual_not_causal`: the linear pro-rata of the whole-coupon
  compounded amount does depend on later fixings.
* `clippedAccrual_lt_proRataAccrual_flat`: for a flat positive fixing over
  equal periods, the pro-rata accrual strictly overstates the compounded
  accrual at every intermediate value date.
-/

set_option autoImplicit false

@[expose] public section

namespace MathFin

open Finset

/-- Compound factor over the first `n` full periods with fixings `r` and year
fractions `δ`. -/
def compoundFactor (r δ : ℕ → ℝ) (n : ℕ) : ℝ := ∏ i ∈ range n, (1 + r i * δ i)

/-- Accrual factor at a date `s` years into period `n`: `n` full periods, then
period `n` clipped to the elapsed span `s`. -/
def clippedCompoundFactor (r δ : ℕ → ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  compoundFactor r δ n * (1 + r n * s)

/-- Accrual of a whole-coupon compounded amount pro-rated linearly by elapsed
year fraction `t` over total year fraction `T`, over `N` periods. -/
noncomputable def proRataAccrual (r δ : ℕ → ℝ) (N : ℕ) (t T : ℝ) : ℝ :=
  (compoundFactor r δ N - 1) * t / T

/-- A simple forward fixing compounds back to the discount-factor ratio. -/
theorem one_add_fraForwardRate_mul {P1 P2 δ : ℝ} (hδ : δ ≠ 0) (hP2 : P2 ≠ 0) :
    1 + fraForwardRate P1 P2 δ * δ = P1 / P2 := by
  unfold fraForwardRate
  field_simp
  ring

/-- Telescoping: compounding the simple forward fixings of a discount curve `P`
over the periods `[j, m)` gives `P j / P m`. -/
theorem prod_Ico_forward_telescope {P δ : ℕ → ℝ} (hδ : ∀ i, δ i ≠ 0) (hP : ∀ i, P i ≠ 0)
    {j m : ℕ} (hjm : j ≤ m) :
    ∏ i ∈ Ico j m, (1 + fraForwardRate (P i) (P (i + 1)) (δ i) * δ i) = P j / P m := by
  induction m, hjm using Nat.le_induction with
  | base => simp [div_self (hP j)]
  | succ m hjm ih =>
    rw [prod_Ico_succ_top hjm, ih, one_add_fraForwardRate_mul (hδ m) (hP (m + 1))]
    field_simp [hP m]

/-- The accrual factor with realized fixings `r` before period `j` and the
curve's forward fixings from `j` on: the forecast part telescopes to
`P j / P n` and the clipped period contributes `1 + Fₙ s`. -/
theorem clippedCompoundFactor_past_forecast {r P δ : ℕ → ℝ} (hδ : ∀ i, δ i ≠ 0)
    (hP : ∀ i, P i ≠ 0) {j n : ℕ} (hjn : j ≤ n) (s : ℝ) :
    clippedCompoundFactor
        (fun i ↦ if i < j then r i else fraForwardRate (P i) (P (i + 1)) (δ i)) δ n s =
      compoundFactor r δ j * (P j / P n) *
        (1 + fraForwardRate (P n) (P (n + 1)) (δ n) * s) := by
  unfold clippedCompoundFactor compoundFactor
  rw [← prod_range_mul_prod_Ico _ hjn, ← prod_Ico_forward_telescope hδ hP hjn]
  simp only [if_neg (Nat.not_lt.mpr hjn)]
  congr 2
  · exact prod_congr rfl fun i hi ↦ by simp [mem_range.mp hi]
  · exact prod_congr rfl fun i hi ↦ by simp [Nat.not_lt.mpr (mem_Ico.mp hi).1]

/-- On a value date (`s = δₙ`) the clipped factor is the full factor over
`n + 1` periods: the clipped and full-telescope branches agree. -/
theorem clippedCompoundFactor_full_period (r δ : ℕ → ℝ) (n : ℕ) :
    clippedCompoundFactor r δ n (δ n) = compoundFactor r δ (n + 1) := by
  simp [clippedCompoundFactor, compoundFactor, prod_range_succ]

/-- The accrual factor depends only on the fixings up to the accrual date. -/
theorem clippedCompoundFactor_congr {r r' δ : ℕ → ℝ} {n : ℕ} (h : ∀ i ≤ n, r i = r' i)
    (s : ℝ) : clippedCompoundFactor r δ n s = clippedCompoundFactor r' δ n s := by
  unfold clippedCompoundFactor compoundFactor
  rw [h n le_rfl, prod_congr rfl fun i hi ↦ by rw [h i (mem_range.mp hi).le]]

/-- The pro-rata accrual is not causal: two fixing paths agreeing on the only
elapsed period give different pro-rata accruals, while their clipped accrual
factors agree. -/
theorem proRataAccrual_not_causal :
    clippedCompoundFactor (fun _ ↦ 0) (fun _ ↦ 1) 0 1 =
        clippedCompoundFactor (fun i ↦ if i = 0 then 0 else 1) (fun _ ↦ 1) 0 1 ∧
      proRataAccrual (fun _ ↦ 0) (fun _ ↦ 1) 2 1 2 ≠
        proRataAccrual (fun i ↦ if i = 0 then 0 else 1) (fun _ ↦ 1) 2 1 2 := by
  refine ⟨clippedCompoundFactor_congr (fun i hi ↦ by simp [Nat.le_zero.mp hi]) 1, ?_⟩
  norm_num [proRataAccrual, compoundFactor, prod_range_succ]

/-- `S n / n`, with `S n = ∑_{i<n} xⁱ`, strictly increases on `n ≥ 1` when
`x > 1`: the average of an increasing geometric sequence increases. -/
private theorem geom_sum_div_lt_succ {x : ℝ} (hx : 1 < x) {n : ℕ} (hn : 1 ≤ n) :
    (∑ i ∈ range n, x ^ i) / n < (∑ i ∈ range (n + 1), x ^ i) / (n + 1 : ℕ) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hterm : ∑ i ∈ range n, x ^ i < ∑ _i ∈ range n, x ^ n :=
    sum_lt_sum_of_nonempty (nonempty_range_iff.mpr (by omega)) fun i hi ↦
      pow_lt_pow_right₀ hx (mem_range.mp hi)
  rw [sum_const, card_range, nsmul_eq_mul] at hterm
  rw [div_lt_div_iff₀ hn' (by positivity), sum_range_succ]
  push_cast
  linarith

/-- Pro-rata overstates compounding. With a flat fixing `a > 0` over periods of
equal year fraction `δ > 0`, at the end of period `k` of an `m`-period coupon
(`0 < k < m`) the compounded accrual `(1 + aδ)ᵏ - 1` is strictly below the
pro-rata accrual `((1 + aδ)ᵐ - 1) · k / m`. -/
theorem clippedAccrual_lt_proRataAccrual_flat {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) {k m : ℕ}
    (hk : 0 < k) (hkm : k < m) :
    compoundFactor (fun _ ↦ a) (fun _ ↦ δ) k - 1 <
      proRataAccrual (fun _ ↦ a) (fun _ ↦ δ) m (k * δ) (m * δ) := by
  set x := 1 + a * δ with hxdef
  have hx : 1 < x := by have := mul_pos ha hδ; linarith
  have hgeom (n : ℕ) : x ^ n - 1 = (∑ i ∈ range n, x ^ i) * (a * δ) := by
    rw [← geom_sum_mul]
    congr 1
    rw [hxdef]
    ring
  -- averages of the geometric sums increase from `k` to `m`
  have hmono : (∑ i ∈ range k, x ^ i) / k < (∑ i ∈ range m, x ^ i) / m := by
    induction m, hkm using Nat.le_induction with
    | base => exact geom_sum_div_lt_succ hx hk
    | succ m hkm ih => exact ih.trans (geom_sum_div_lt_succ hx (by omega))
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hm' : (0 : ℝ) < m := by exact_mod_cast hk.trans hkm
  simp only [proRataAccrual, compoundFactor, prod_const, card_range, ← hxdef]
  rw [hgeom, hgeom, lt_div_iff₀ (by positivity)]
  rw [div_lt_div_iff₀ hk' hm'] at hmono
  have hc : 0 < a * δ * δ := by positivity
  nlinarith [mul_lt_mul_of_pos_left hmono hc]

end MathFin
