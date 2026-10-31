/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import Mathlib

/-!
# The Bjerksund–Stensland trigger price at unit perpetual exponent

The Bjerksund–Stensland (1993) approximation of an American call prices the strategy of
exercising at a flat trigger price
`I = B₀ + (B∞ − B₀)(1 − e^{h})`, `h = −(bT + 2σ√T)·B₀/(B∞ − B₀)`, built from the perpetual
exponent `β = (1/2 − b/σ²) + √((b/σ² − 1/2)² + 2r/σ²)` (cost of carry `b = r − q`), the
perpetual trigger `B∞ = β/(β − 1)·X` and the zero-maturity trigger `B₀ = max(X, r/(r − b)·X)`.
At `β = 1` the formula is `∞·0`. This file locates `β = 1` and takes the limit of `I` there.
The definitions are transcribed from QuantLib's `bjerksundstenslandengine.cpp`.

The limit is the value branch that engine uses within `10⁻⁸` of `β = 1`: as `β → 1⁺`,
`I → B₀ + (bT + 2σ√T)·B₀`, which in model parameters is `I → X(1 + rT + 2σ√T)` as `q → 0⁺`.

## What the formalization forces

* **`β = 1` is a locus, not a point.** With a nonnegative radicand, `β = 1` exactly when
  `q = 0` and `r ≥ −σ²/2` (`bsBeta_eq_one_iff`), because the radicand exceeds
  `(1/2 + b/σ²)²` by exactly `2q/σ²`. For `q > 0`, `β > 1` (`one_lt_bsBeta`), so the limit is
  one-sided, `β → 1⁺`. The radicand hypothesis is needed: Lean's `√x = 0` for `x < 0` is the
  floor `√max(0, ·)`, and with that floor `β = 1` also at `q < 0`, `r = q − σ²/2`.
* **`B₀` must stay bounded, i.e. `r ≤ 0`.** For `r > 0`, `B₀ = (r/q)·X → ∞` as `q → 0⁺` and the
  exponent `h` tends to `−(rT + 2σ√T)·2r/σ²`, not `0` (`tendsto_bsTriggerExponent_pos_rate`), so
  `B₀ + (bT + 2σ√T)·B₀` is not the limit there. A guard on `|β − 1|` alone also fires in that
  regime; the headline theorem carries `r ≤ 0` as a hypothesis.
* **Substitution is not the limit.** Lean's `x / 0 = 0` makes `B∞` total at `β = 1`, where it
  is `0`, and the formula then evaluates to `X·e^{c}` (`bsTrigger_at_unit_beta`), which differs
  from the limit `X(1 + c)` for `c ≠ 0` (`bsTrigger_at_unit_beta_ne`). The same totality makes
  `bsB0` at `r = b` equal to `X`, which matches the engine's own `r = b` branch.
* **The resolution is quantitative.** With `y = B∞ − B₀ → +∞` and `a = c·B₀`,
  `|y(1 − e^{−a/y}) − a| ≤ a²/|y|` for `|a/y| ≤ 1` (`abs_mul_one_sub_exp_neg_div_sub_le`).

## Scope (disclosed)

* Statements are about the closed-form functions `β`, `B∞`, `B₀`, `I` only. Nothing is proved
  about the American option value, the approximation's `φ` function, or the first-passage law
  behind it.
* The limits of the engine's Greek inputs (`∂I/∂q`, `∂I/∂r`, `∂I/∂σ`) at `β = 1` are not
  covered here.
* The put case is the put–call transformation `P(S, X, r, q) = C(X, S, q, r)`; it is not
  formalized. Under it the locus becomes `r = 0`, `q ≥ −σ²/2`.

## References

* P. Bjerksund and G. Stensland, "Closed-form approximation of American options",
  *Scandinavian Journal of Management* 9 (Supplement 1) (1993), S87–S99.
* P. Bjerksund and G. Stensland, "Closed form valuation of American options",
  Discussion Paper 2002/09, Norwegian School of Economics (NHH), 2002.

## Main results

* `bsBeta_isRoot`: `β` solves `σ²/2·β² + (b − σ²/2)·β − r = 0`.
* `bsBeta_eq_one_iff`: `β = 1 ↔ q = 0 ∧ r ≥ −σ²/2`.
* `one_lt_bsBeta`: `β > 1` for `q > 0`.
* `tendsto_mul_one_sub_exp_neg_div`: `y(1 − e^{−a/y}) → a₀` as `a → a₀`, `y → +∞`.
* `tendsto_bsTrigger_unit_beta`: `I → B₀ + c·B₀` as `β → 1⁺`.
* `tendsto_bsTrigger_zero_dividend`: `I → X(1 + rT + 2σ√T)` as `q → 0⁺`, for `−σ²/2 ≤ r ≤ 0`.
* `bsTrigger_at_unit_beta`: the `β = 1` substitution value is `X·e^{c}`.
* `tendsto_bsTriggerExponent_pos_rate`: for `r > 0`, `h → −(rT + 2σ√T)·2r/σ²`.
-/

@[expose] public section

namespace MathFin

open Real Filter Topology

/-- The Bjerksund–Stensland perpetual exponent
`β = (1/2 − b/σ²) + √((b/σ² − 1/2)² + 2r/σ²)`, with cost of carry `b = r − q`. -/
noncomputable def bsBeta (r b σ : ℝ) : ℝ :=
  (1 / 2 - b / σ ^ 2) + √((b / σ ^ 2 - 1 / 2) ^ 2 + 2 * r / σ ^ 2)

/-- The perpetual trigger `B∞ = β/(β − 1)·X`. -/
noncomputable def bsBInf (β X : ℝ) : ℝ := β / (β - 1) * X

/-- The zero-maturity trigger `B₀ = max(X, r/(r − b)·X)`. -/
noncomputable def bsB0 (r b X : ℝ) : ℝ := max X (r / (r - b) * X)

/-- The flat trigger price `I = B₀ + (B∞ − B₀)(1 − e^{h})`, `h = −c·B₀/(B∞ − B₀)`, where `c` is
the total `bT + 2σ√T`. -/
noncomputable def bsTrigger (B0 BInf c : ℝ) : ℝ :=
  B0 + (BInf - B0) * (1 - Real.exp (-(c * B0) / (BInf - B0)))

/-- The radicand of `bsBeta` minus the square of `1/2 + b/σ²` is `2q/σ²`, for `b = r − q`. -/
private lemma bsRadicand_eq (r q σ : ℝ) :
    ((r - q) / σ ^ 2 - 1 / 2) ^ 2 + 2 * r / σ ^ 2 =
      (1 / 2 + (r - q) / σ ^ 2) ^ 2 + 2 * q / σ ^ 2 := by
  ring

/-- **`β` is a root of the perpetual characteristic quadratic**: when the radicand is
nonnegative, `σ²/2·β² + (b − σ²/2)·β − r = 0`. This pins `bsBeta` intrinsically. -/
theorem bsBeta_isRoot {r b σ : ℝ} (hσ : σ ≠ 0)
    (hR : 0 ≤ (b / σ ^ 2 - 1 / 2) ^ 2 + 2 * r / σ ^ 2) :
    σ ^ 2 / 2 * bsBeta r b σ ^ 2 + (b - σ ^ 2 / 2) * bsBeta r b σ - r = 0 := by
  have hs : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  have ht := Real.sq_sqrt hR
  unfold bsBeta
  generalize √((b / σ ^ 2 - 1 / 2) ^ 2 + 2 * r / σ ^ 2) = t at ht ⊢
  obtain ⟨B, rfl⟩ : ∃ B, b = σ ^ 2 * B := ⟨b / σ ^ 2, by field_simp⟩
  obtain ⟨ρ, rfl⟩ : ∃ ρ, r = σ ^ 2 * ρ := ⟨r / σ ^ 2, by field_simp⟩
  have h1 : σ ^ 2 * B / σ ^ 2 = B := mul_div_cancel_left₀ B hs
  have h2 : 2 * (σ ^ 2 * ρ) / σ ^ 2 = 2 * ρ := by field_simp
  simp only [h1, h2] at ht ⊢
  linear_combination (σ ^ 2 / 2) * ht

/-- **Where `β = 1`.** With cost of carry `b = r − q` and a nonnegative radicand,
`β = 1` exactly when `q = 0` and `r ≥ −σ²/2`. -/
theorem bsBeta_eq_one_iff {r q σ : ℝ} (hσ : 0 < σ)
    (hR : 0 ≤ ((r - q) / σ ^ 2 - 1 / 2) ^ 2 + 2 * r / σ ^ 2) :
    bsBeta r (r - q) σ = 1 ↔ q = 0 ∧ -(σ ^ 2 / 2) ≤ r := by
  have hs : 0 < σ ^ 2 := by positivity
  have hE := bsRadicand_eq r q σ
  have key : bsBeta r (r - q) σ = 1 ↔
      √(((r - q) / σ ^ 2 - 1 / 2) ^ 2 + 2 * r / σ ^ 2) = 1 / 2 + (r - q) / σ ^ 2 := by
    unfold bsBeta; constructor <;> intro h <;> linarith
  rw [key]
  constructor
  · intro h
    have hm : 0 ≤ 1 / 2 + (r - q) / σ ^ 2 := h ▸ Real.sqrt_nonneg _
    have h2 := Real.sq_sqrt hR
    rw [h, hE] at h2
    have hq : q = 0 := by
      have : 2 * q / σ ^ 2 = 0 := by linarith
      simpa [hs.ne'] using this
    subst hq
    refine ⟨rfl, ?_⟩
    have : 0 ≤ (1 / 2 + r / σ ^ 2) * σ ^ 2 := by simpa using mul_nonneg hm hs.le
    field_simp at this
    linarith
  · rintro ⟨rfl, hr⟩
    have hm : 0 ≤ 1 / 2 + (r - 0) / σ ^ 2 := by
      rw [sub_zero, ← neg_le_iff_add_nonneg', le_div_iff₀ hs]; linarith
    rw [hE, mul_zero, zero_div, add_zero, Real.sqrt_sq hm]

/-- **`β > 1` for a positive dividend yield**: the radicand exceeds `(1/2 + b/σ²)²` by
`2q/σ² > 0`. -/
theorem one_lt_bsBeta {r q σ : ℝ} (hσ : 0 < σ) (hq : 0 < q) : 1 < bsBeta r (r - q) σ := by
  have hs : 0 < σ ^ 2 := by positivity
  have hlt : (1 / 2 + (r - q) / σ ^ 2) ^ 2 < ((r - q) / σ ^ 2 - 1 / 2) ^ 2 + 2 * r / σ ^ 2 := by
    rw [bsRadicand_eq]; have : 0 < 2 * q / σ ^ 2 := by positivity
    linarith
  have := Real.lt_sqrt_of_sq_lt hlt
  unfold bsBeta
  linarith

/-- **The `∞·0` resolution, quantitatively**: for `y ≠ 0` and `|a/y| ≤ 1`,
`|y(1 − e^{−a/y}) − a| ≤ a²/|y|`, from `|eˣ − 1 − x| ≤ x²`. -/
theorem abs_mul_one_sub_exp_neg_div_sub_le {a y : ℝ} (hy : y ≠ 0) (h : |a / y| ≤ 1) :
    |y * (1 - Real.exp (-a / y)) - a| ≤ a ^ 2 / |y| := by
  have hx : |-a / y| ≤ 1 := by rwa [neg_div, abs_neg]
  have hb := Real.abs_exp_sub_one_sub_id_le hx
  have e : y * (1 - Real.exp (-a / y)) - a = -y * (Real.exp (-a / y) - 1 - -a / y) := by
    field_simp; ring
  have hy' : 0 < |y| := abs_pos.2 hy
  rw [e, abs_mul, abs_neg]
  calc |y| * |Real.exp (-a / y) - 1 - -a / y| ≤ |y| * (-a / y) ^ 2 :=
        mul_le_mul_of_nonneg_left hb hy'.le
    _ = a ^ 2 / |y| := by
        rw [div_pow, neg_sq, ← sq_abs y]; field_simp

/-- **The `∞·0` limit**: if `a → a₀` and `y → +∞` along `l`, then `y(1 − e^{−a/y}) → a₀`. -/
theorem tendsto_mul_one_sub_exp_neg_div {ι : Type*} {l : Filter ι} {a y : ι → ℝ} {a₀ : ℝ}
    (ha : Tendsto a l (𝓝 a₀)) (hy : Tendsto y l atTop) :
    Tendsto (fun x ↦ y x * (1 - Real.exp (-(a x) / y x))) l (𝓝 a₀) := by
  have hyinv := tendsto_inv_atTop_zero.comp hy
  have hay : Tendsto (fun x ↦ a x / y x) l (𝓝 0) := by
    simpa [div_eq_mul_inv] using ha.mul hyinv
  have hbd : Tendsto (fun x ↦ a x ^ 2 / y x) l (𝓝 0) := by
    simpa [div_eq_mul_inv, sq, mul_assoc] using ha.mul hay
  have hpos : ∀ᶠ x in l, 0 < y x := hy.eventually_gt_atTop 0
  have hsmall : ∀ᶠ x in l, |a x / y x| ≤ 1 := by
    filter_upwards [hay.eventually (Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) one_pos)]
      with x hx using abs_le.2 hx
  have hdiff : Tendsto (fun x ↦ y x * (1 - Real.exp (-(a x) / y x)) - a x) l (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hbd
    filter_upwards [hpos, hsmall] with x hx hs
    simpa [Real.norm_eq_abs, abs_of_pos hx] using
      abs_mul_one_sub_exp_neg_div_sub_le hx.ne' hs
  simpa using hdiff.add ha

/-- `B∞ = β/(β − 1)·X → +∞` as `β → 1⁺`, for `X > 0`. -/
theorem tendsto_bsBInf_atTop {ι : Type*} {l : Filter ι} {β : ι → ℝ} {X : ℝ} (hX : 0 < X)
    (hβ : Tendsto β l (𝓝[>] 1)) : Tendsto (fun x ↦ bsBInf (β x) X) l atTop := by
  rw [tendsto_nhdsWithin_iff] at hβ
  have h0 : Tendsto (fun x ↦ β x - 1) l (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
    ⟨by simpa using hβ.1.sub_const 1, hβ.2.mono fun x hx ↦ Set.mem_Ioi.2 (sub_pos.2 hx)⟩
  have h := tendsto_atTop_add_const_left l X
    ((tendsto_inv_nhdsGT_zero.comp h0).const_mul_atTop hX)
  refine h.congr' ?_
  filter_upwards [hβ.2] with x hx
  have : β x - 1 ≠ 0 := sub_ne_zero.2 (ne_of_gt hx)
  simp only [Function.comp_apply, bsBInf]
  field_simp
  ring

/-- **The trigger limit along any filter**: if `β → 1⁺`, `B₀ → B₀*` and `c → c*`, then
`I = bsTrigger B₀ (bsBInf β X) c → B₀* + c*·B₀*`, for `X > 0`. -/
theorem tendsto_bsTrigger {ι : Type*} {l : Filter ι} {β B0 c : ι → ℝ} {X B₀ c₀ : ℝ}
    (hX : 0 < X) (hβ : Tendsto β l (𝓝[>] 1)) (hB0 : Tendsto B0 l (𝓝 B₀))
    (hc : Tendsto c l (𝓝 c₀)) :
    Tendsto (fun x ↦ bsTrigger (B0 x) (bsBInf (β x) X) (c x)) l (𝓝 (B₀ + c₀ * B₀)) := by
  have hy : Tendsto (fun x ↦ bsBInf (β x) X - B0 x) l atTop := by
    simpa [sub_eq_add_neg] using (tendsto_bsBInf_atTop hX hβ).atTop_add hB0.neg
  exact hB0.add (tendsto_mul_one_sub_exp_neg_div (hc.mul hB0) hy)

/-- **The value limit at unit exponent**: for fixed `B₀`, `c` and `X > 0`,
`bsTrigger B₀ (bsBInf β X) c → B₀ + c·B₀` as `β → 1⁺`. -/
theorem tendsto_bsTrigger_unit_beta {X : ℝ} (hX : 0 < X) (B0 c : ℝ) :
    Tendsto (fun β ↦ bsTrigger B0 (bsBInf β X) c) (𝓝[>] 1) (𝓝 (B0 + c * B0)) :=
  tendsto_bsTrigger hX tendsto_id tendsto_const_nhds tendsto_const_nhds

/-- `β → 1⁺` as the dividend yield `q → 0⁺`, when `r ≥ −σ²/2`. -/
theorem tendsto_bsBeta_zero_dividend {r σ : ℝ} (hσ : 0 < σ) (hr : -(σ ^ 2 / 2) ≤ r) :
    Tendsto (fun q ↦ bsBeta r (r - q) σ) (𝓝[>] 0) (𝓝[>] 1) := by
  have hR : 0 ≤ ((r - 0) / σ ^ 2 - 1 / 2) ^ 2 + 2 * r / σ ^ 2 := by
    rw [bsRadicand_eq, mul_zero, zero_div, add_zero]; positivity
  have h1 : bsBeta r (r - 0) σ = 1 := (bsBeta_eq_one_iff hσ hR).2 ⟨rfl, hr⟩
  have hcont : Continuous fun q ↦ bsBeta r (r - q) σ := by unfold bsBeta; fun_prop
  exact tendsto_nhdsWithin_iff.2 ⟨(hcont.tendsto' 0 1 h1).mono_left nhdsWithin_le_nhds,
    eventually_nhdsWithin_of_forall fun q hq ↦ one_lt_bsBeta hσ hq⟩

/-- **The trigger limit at zero dividend yield** (headline, model parameters). For `σ > 0`,
`X > 0` and `−σ²/2 ≤ r ≤ 0`, as `q → 0⁺` the flat trigger
`I = B₀ + (B∞ − B₀)(1 − e^{h})` with `b = r − q` and `c = bT + 2σ√T` tends to
`X + (rT + 2σ√T)·X = X(1 + rT + 2σ√T)`. -/
theorem tendsto_bsTrigger_zero_dividend {r σ T X : ℝ} (hσ : 0 < σ) (hX : 0 < X)
    (hr0 : -(σ ^ 2 / 2) ≤ r) (hr : r ≤ 0) :
    Tendsto (fun q ↦ bsTrigger (bsB0 r (r - q) X) (bsBInf (bsBeta r (r - q) σ) X)
        ((r - q) * T + 2 * σ * √T))
      (𝓝[>] 0) (𝓝 (X + (r * T + 2 * σ * √T) * X)) := by
  have hB0 : Tendsto (fun q ↦ bsB0 r (r - q) X) (𝓝[>] 0) (𝓝 X) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q (hq : 0 < q)
    have : r / q * X ≤ X :=
      (mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hr hq.le) hX.le).trans hX.le
    simp only [bsB0, sub_sub_cancel, max_eq_left this]
  have hc : Tendsto (fun q ↦ (r - q) * T + 2 * σ * √T) (𝓝[>] 0) (𝓝 (r * T + 2 * σ * √T)) :=
    ((by fun_prop : Continuous fun q : ℝ ↦ (r - q) * T + 2 * σ * √T).tendsto' 0 _
      (by simp)).mono_left nhdsWithin_le_nhds
  exact tendsto_bsTrigger hX (tendsto_bsBeta_zero_dividend hσ hr0) hB0 hc

/-- **Substitution is not the limit.** Lean's `x / 0 = 0` makes `B∞ = β/(β − 1)·X` total at
`β = 1`, where it is `0`, and the trigger formula then evaluates to `X·e^{c}`. -/
theorem bsTrigger_at_unit_beta {X : ℝ} (hX : X ≠ 0) (c : ℝ) :
    bsTrigger X (bsBInf 1 X) c = X * Real.exp c := by
  have h0 : bsBInf 1 X = 0 := by simp [bsBInf]
  have hc : -(c * X) / (0 - X) = c := by field_simp; ring
  rw [h0, bsTrigger, hc]
  ring

/-- The `β = 1` substitution value `X·e^{c}` differs from the limit `X + c·X` whenever
`X ≠ 0` and `c ≠ 0`. -/
theorem bsTrigger_at_unit_beta_ne {X c : ℝ} (hX : X ≠ 0) (hc : c ≠ 0) :
    bsTrigger X (bsBInf 1 X) c ≠ X + c * X := by
  rw [bsTrigger_at_unit_beta hX]
  intro h
  have he : Real.exp c = c + 1 := mul_left_cancel₀ hX (by rw [h]; ring)
  exact (Real.add_one_lt_exp hc).ne' he

/-- **Why `r ≤ 0` is needed.** For `r > 0` the zero-maturity trigger `B₀ = (r/q)·X` is
unbounded as `q → 0⁺`, and the exponent `h = −c·B₀/(B∞ − B₀)` does not tend to `0`: it tends to
`−(rT + 2σ√T)·2r/σ²`. So `I − B₀ = (B∞ − B₀)(1 − e^{h})` is not resolved by the `∞·0` limit
of `tendsto_bsTrigger`. -/
theorem tendsto_bsTriggerExponent_pos_rate {r σ T X : ℝ} (hσ : 0 < σ) (hX : 0 < X)
    (hr : 0 < r) :
    Tendsto (fun q ↦ -(((r - q) * T + 2 * σ * √T) * bsB0 r (r - q) X) /
        (bsBInf (bsBeta r (r - q) σ) X - bsB0 r (r - q) X))
      (𝓝[>] 0) (𝓝 (-(r * T + 2 * σ * √T) * (2 * r / σ ^ 2))) := by
  have hs : 0 < σ ^ 2 := by positivity
  set β := fun q ↦ bsBeta r (r - q) σ with hβdef
  have hβ := tendsto_nhdsWithin_iff.1 (tendsto_bsBeta_zero_dividend (r := r) hσ (by linarith))
  set c := fun q : ℝ ↦ (r - q) * T + 2 * σ * √T with hcdef
  -- the closed form after cancelling `X/q`, using the root identity
  have heq : ∀ᶠ q in 𝓝[>] 0, -(c q * r) / (β q * (σ ^ 2 * β q / 2 + r - q) - r) =
      -(c q * bsB0 r (r - q) X) / (bsBInf (β q) X - bsB0 r (r - q) X) := by
    filter_upwards [Ioo_mem_nhdsGT hr, hβ.2] with q ⟨hq, hqr⟩ (hb : 1 < β q)
    have hR : 0 ≤ ((r - q) / σ ^ 2 - 1 / 2) ^ 2 + 2 * r / σ ^ 2 := by
      rw [bsRadicand_eq]; positivity
    have hroot := bsBeta_isRoot hσ.ne' hR
    have hB0 : bsB0 r (r - q) X = r / q * X := by
      have : X ≤ r / q * X := le_mul_of_one_le_left hX.le ((one_le_div hq).2 hqr.le)
      simp only [bsB0, sub_sub_cancel, max_eq_right this]
    have hb1 : β q - 1 ≠ 0 := sub_ne_zero.2 hb.ne'
    have hBInf : bsBInf (β q) X = β q * (σ ^ 2 * β q / 2 + r - q) / q * X := by
      simp only [bsBInf]
      congr 1
      rw [div_eq_div_iff hb1 hq.ne']
      simp only [hβdef]
      linear_combination (-bsBeta r (r - q) σ) * hroot
    have hXq : X / q ≠ 0 := div_ne_zero hX.ne' hq.ne'
    rw [hB0, hBInf, ← mul_div_mul_left _ _ hXq]
    congr 1 <;> field_simp
  have hq0 : Tendsto (fun q : ℝ ↦ q) (𝓝[>] 0) (𝓝 0) :=
    (continuous_id.tendsto 0).mono_left nhdsWithin_le_nhds
  have hc : Tendsto c (𝓝[>] 0) (𝓝 (r * T + 2 * σ * √T)) :=
    ((by fun_prop : Continuous c).tendsto' 0 _ (by simp [hcdef])).mono_left nhdsWithin_le_nhds
  have hden : Tendsto (fun q ↦ β q * (σ ^ 2 * β q / 2 + r - q) - r) (𝓝[>] 0)
      (𝓝 (1 * (σ ^ 2 * 1 / 2 + r - 0) - r)) :=
    (hβ.1.mul ((((hβ.1.const_mul (σ ^ 2)).div_const 2).add_const r).sub hq0)).sub_const r
  have hne : 1 * (σ ^ 2 * 1 / 2 + r - 0) - r ≠ 0 := by
    have : 1 * (σ ^ 2 * 1 / 2 + r - 0) - r = σ ^ 2 / 2 := by ring
    rw [this]; positivity
  have h := ((hc.mul_const r).neg).div hden hne
  have hv : -(((r * T + 2 * σ * √T)) * r) / (1 * (σ ^ 2 * 1 / 2 + r - 0) - r) =
      -(r * T + 2 * σ * √T) * (2 * r / σ ^ 2) := by
    field_simp; ring
  rw [hv] at h
  exact h.congr' heq

end MathFin
