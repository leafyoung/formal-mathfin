/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import Mathlib

/-!
# The variance of Levy's arithmetic-Asian moment match, and its zero-volatility limit

Levy's approximation (E. Levy, "Pricing European average rate currency options",
*J. International Money and Finance* 11(5), 1992, 474–491) prices a continuously
averaged arithmetic Asian option by matching a lognormal to the first two moments of
the average `A`. In units normalised to the averaging window (carry `x = b·T`, total
variance `w = σ²·T`, spot `1`), QuantLib's `ContinuousArithmeticAsianLevyEngine` uses

* `E[A] = φ(x)` with `φ(x) = (eˣ − 1)/x`, `φ(0) = 1` (`levyPhi`, QuantLib's
  `exponentialIntegral`), and
* before QuantLib PR #2926, `E[A²] = 2/(x+w) · (φ(2x+w) − φ(x))`
  (`levyNaiveSecondMoment`).

The matched log-variance is `V = log(E[A²]/E[A]²)`. The closed form loses `V` as
`w → 0`: `E[A²]` and `E[A]²` agree to `O(w)`, so `V` is the difference of two nearly
equal numbers, and the closed form also divides `0/0` at `x + w = 0` and `2x + w = 0`.
PR #2926 replaced it by the covariance integral

  `2 ∫₀¹ ∫₀ᵗ e^{x(s+t)} (e^{ws} − 1) ds dt`   (`levyVariance`),

with `V = log1p(levyVariance / φ(x)²)` (`levyLogVariance`).

## Main results

* `levyNaiveSecondMoment_eq`: where the old closed form is defined
  (`x ≠ 0`, `x + w ≠ 0`, `2x + w ≠ 0`), it equals `φ(x)² + levyVariance x w`. The
  integral is exactly the old second moment minus `E[A]²`, so the subtraction is gone.
* `levyVariance_eq_divDiff`: on distinct nodes, `levyVariance x w = 2w · φ[x, 2x, 2x+w]`
  (second divided difference), the form the fixed engine expands as a series.
* `levyNaiveSecondMoment_singular`: at `w = −x > 0` the old form divides by zero
  while the true second moment is positive.
* `levyVariance_pos`: `levyVariance x w > 0` for `w > 0`, at every carry `x`.
* `levyVariance_le`: the carry-uniform bound `levyVariance x w ≤ 2e^{2|x|}(eʷ − 1)`.
* `tendsto_levyVariance_zero_vol`, `tendsto_levyLogVariance_zero_vol`: as `w ↓ 0⁺`
  the variance and the matched log-variance tend to `0` through positive values.

## Scope (disclosed)

* The moment formulas themselves (`E[A] = φ(x)`, the closed-form `E[A²]` of the
  geometric-Brownian average) are Levy's and are taken as the engine's definitions,
  not derived from a stochastic model here. What is proven is that the PR's integral
  agrees with the old closed form wherever that form is defined, is positive, and
  degenerates correctly.
* The truncated, interval-doubled series QuantLib uses to *evaluate* the divided
  difference is floating-point numerics and is not formalized.
* The price-level statement (matched price → discounted deterministic payoff as
  `w ↓ 0⁺`) is the composition of `tendsto_levyLogVariance_zero_vol` with a `σ ↓ 0⁺`
  limit of the Garman normal form `bsVGarman`; it is not in this file.
-/

@[expose] public section

namespace MathFin

namespace LevyAsian

open Real Filter Topology intervalIntegral

/-- `φ(x) = (eˣ − 1)/x`, extended by `φ(0) = 1`: the normalised mean of the
continuous arithmetic average (QuantLib's `exponentialIntegral`). -/
noncomputable def levyPhi (x : ℝ) : ℝ :=
  if x = 0 then 1 else (Real.exp x - 1) / x

/-- The normalised second moment of the average as the closed form used before
QuantLib PR #2926: `2/(x+w) · (φ(2x+w) − φ(x))`. -/
noncomputable def levyNaiveSecondMoment (x w : ℝ) : ℝ :=
  2 / (x + w) * (levyPhi (2 * x + w) - levyPhi x)

/-- The integrand of the covariance integral, `e^{x(s+t)} (e^{ws} − 1)`. -/
noncomputable def levyIntegrand (x w s t : ℝ) : ℝ :=
  Real.exp (x * (s + t)) * (Real.exp (w * s) - 1)

/-- The normalised variance of the average as the covariance integral of PR #2926:
`2 ∫₀¹ ∫₀ᵗ e^{x(s+t)} (e^{ws} − 1) ds dt`. -/
noncomputable def levyVariance (x w : ℝ) : ℝ :=
  2 * ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..t, levyIntegrand x w s t

/-- The matched log-variance `V = log(1 + Var A / E[A]²)` (the engine's `log1p`). -/
noncomputable def levyLogVariance (x w : ℝ) : ℝ :=
  Real.log (1 + levyVariance x w / levyPhi x ^ 2)

/-! ### Basic facts -/

/-- The normalised mean is positive at every carry. -/
theorem levyPhi_pos (x : ℝ) : 0 < levyPhi x := by
  unfold levyPhi
  split_ifs with hx
  · exact one_pos
  · rcases lt_or_gt_of_ne hx with hneg | hpos
    · exact div_pos_of_neg_of_neg (by linarith [Real.exp_lt_one_iff.2 hneg]) hneg
    · exact div_pos (by linarith [Real.one_lt_exp_iff.2 hpos]) hpos

private lemma continuous_levyIntegrand (x w : ℝ) :
    Continuous (Function.uncurry fun t s => levyIntegrand x w s t) := by
  unfold levyIntegrand
  fun_prop

/-- At zero volatility the integrand, hence the variance, vanishes. -/
theorem levyVariance_zero_vol (x : ℝ) : levyVariance x 0 = 0 := by
  simp [levyVariance, levyIntegrand]

/-! ### Positivity -/

/-- **The covariance integral is strictly positive for every positive variance**,
at every carry `x` — unlike the pre-fix closed form, which could evaluate to zero or a
negative number. -/
theorem levyVariance_pos (x : ℝ) {w : ℝ} (hw : 0 < w) : 0 < levyVariance x w := by
  have hcont := continuous_levyIntegrand x w
  have hinner : Continuous fun t => ∫ s in (0 : ℝ)..t, levyIntegrand x w s t :=
    continuous_parametric_intervalIntegral_of_continuous hcont continuous_id
  refine mul_pos two_pos (intervalIntegral_pos_of_pos_on
    (hinner.intervalIntegrable _ _) (fun t ht => ?_) one_pos)
  refine intervalIntegral_pos_of_pos_on
    ((hcont.comp (Continuous.prodMk_right t)).intervalIntegrable _ _) (fun s hs => ?_) ht.1
  exact mul_pos (Real.exp_pos _)
    (by linarith [Real.one_lt_exp_iff.2 (mul_pos hw hs.1)])

/-! ### The covariance integral is the old closed form minus `E[A]²` -/

/-- The inner integral in closed form (FTC), for `x ≠ 0`, `x + w ≠ 0`. -/
private lemma inner_integral_eq {x w : ℝ} (hx : x ≠ 0) (hxw : x + w ≠ 0) (t : ℝ) :
    (∫ s in (0 : ℝ)..t, levyIntegrand x w s t) =
      Real.exp (x * t) * ((Real.exp ((x + w) * t) - 1) / (x + w) - (Real.exp (x * t) - 1) / x) := by
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t, HasDerivAt
      (fun s => Real.exp (x * t) * (Real.exp ((x + w) * s) / (x + w) - Real.exp (x * s) / x))
      (levyIntegrand x w s t) s := by
    intro s _
    have h1 := (((hasDerivAt_id s).const_mul (x + w)).exp.div_const (x + w))
    have h2 := (((hasDerivAt_id s).const_mul x).exp.div_const x)
    refine ((h1.sub h2).const_mul (Real.exp (x * t))).congr_deriv ?_
    simp only [levyIntegrand, id]
    rw [show x * (s + t) = x * t + x * s by ring, show (x + w) * s = x * s + w * s by ring,
      Real.exp_add, Real.exp_add]
    field_simp
  rw [integral_eq_sub_of_hasDerivAt hderiv
    (((continuous_levyIntegrand x w).comp (Continuous.prodMk_right t)).intervalIntegrable 0 t)]
  simp only [mul_zero, Real.exp_zero]
  field_simp
  ring

/-- **The covariance integral is exactly what the old closed form subtracted.** Where
the pre-#2926 closed form is defined (`x ≠ 0`, `x + w ≠ 0`, `2x + w ≠ 0`), the
normalised second moment `2/(x+w)·(φ(2x+w) − φ(x))` equals `φ(x)² + levyVariance x w`:
the integral is `E[A²] − E[A]²` itself, so the engine no longer forms the difference of
the two nearly equal moments. -/
theorem levyNaiveSecondMoment_eq {x w : ℝ} (hx : x ≠ 0) (hxw : x + w ≠ 0)
    (h2xw : 2 * x + w ≠ 0) :
    levyNaiveSecondMoment x w = levyPhi x ^ 2 + levyVariance x w := by
  have h2x : 2 * x ≠ 0 := mul_ne_zero two_ne_zero hx
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt
      (fun t => Real.exp ((2 * x + w) * t) / ((x + w) * (2 * x + w))
        - Real.exp (x * t) / ((x + w) * x) - Real.exp (2 * x * t) / (2 * x * x)
        + Real.exp (x * t) / (x * x))
      (∫ s in (0 : ℝ)..t, levyIntegrand x w s t) t := by
    intro t _
    have h1 := ((hasDerivAt_id t).const_mul (2 * x + w)).exp.div_const ((x + w) * (2 * x + w))
    have h2 := ((hasDerivAt_id t).const_mul x).exp.div_const ((x + w) * x)
    have h3 := ((hasDerivAt_id t).const_mul (2 * x)).exp.div_const (2 * x * x)
    have h4 := ((hasDerivAt_id t).const_mul x).exp.div_const (x * x)
    refine (((h1.sub h2).sub h3).add h4).congr_deriv ?_
    rw [inner_integral_eq hx hxw t]
    simp only [id, mul_one]
    rw [mul_div_mul_right _ _ h2xw, mul_div_mul_right _ _ hx,
      show (2 * x + w) * t = x * t + (x + w) * t by ring,
      show 2 * x * t = x * t + x * t by ring, Real.exp_add, Real.exp_add]
    field_simp
    ring
  have hinner : Continuous fun t => ∫ s in (0 : ℝ)..t, levyIntegrand x w s t :=
    continuous_parametric_intervalIntegral_of_continuous (continuous_levyIntegrand x w)
      continuous_id
  unfold levyVariance levyNaiveSecondMoment levyPhi
  rw [integral_eq_sub_of_hasDerivAt hderiv (hinner.intervalIntegrable _ _),
    if_neg h2xw, if_neg hx]
  simp only [mul_one, mul_zero, Real.exp_zero]
  have e1 : Real.exp (2 * x + w) = Real.exp x ^ 2 * Real.exp w := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]; ring_nf
  have e2 : Real.exp (2 * x) = Real.exp x ^ 2 := by
    rw [sq, ← Real.exp_add]; ring_nf
  rw [e1, e2]
  field_simp
  ring

/-- **The divided-difference form the fixed engine expands.** On distinct nodes the
variance is `2w · φ[x, 2x, 2x+w]`, the second divided difference of `φ`, written here
as `2w · ((φ[2x, 2x+w] − φ[x, 2x]) / (x + w))`. The explicit factor `w` is the
`O(σ²)` that the old closed form recovered only by cancellation; QuantLib expands the
divided difference in complete homogeneous polynomials instead of evaluating it. -/
theorem levyVariance_eq_divDiff {x w : ℝ} (hx : x ≠ 0) (hw : w ≠ 0) (hxw : x + w ≠ 0)
    (h2xw : 2 * x + w ≠ 0) :
    levyVariance x w = 2 * w * (((levyPhi (2 * x + w) - levyPhi (2 * x)) / w
      - (levyPhi (2 * x) - levyPhi x) / x) / (x + w)) := by
  have h2x : 2 * x ≠ 0 := mul_ne_zero two_ne_zero hx
  have h : levyVariance x w = levyNaiveSecondMoment x w - levyPhi x ^ 2 := by
    rw [levyNaiveSecondMoment_eq hx hxw h2xw]; ring
  rw [h]
  unfold levyNaiveSecondMoment levyPhi
  rw [if_neg h2xw, if_neg hx, if_neg h2x]
  have e2 : Real.exp (2 * x) = Real.exp x ^ 2 := by
    rw [sq, ← Real.exp_add]; ring_nf
  rw [e2]
  field_simp
  ring

/-- **The old closed form breaks at `b = −σ²`.** For negative carry `x < 0` and
`w = −x > 0` (a legitimate volatility), the pre-#2926 closed form divides by
`x + w = 0`; in C++ this is `NaN`, and under Lean's `a / 0 = 0` convention it is the
junk value `0`. The true second moment `φ(x)² + levyVariance x w` is a positive real. -/
theorem levyNaiveSecondMoment_singular {x : ℝ} (hx : x < 0) :
    levyNaiveSecondMoment x (-x) = 0 ∧ 0 < levyPhi x ^ 2 + levyVariance x (-x) := by
  refine ⟨by simp [levyNaiveSecondMoment], ?_⟩
  exact add_pos (pow_pos (levyPhi_pos x) 2) (levyVariance_pos x (neg_pos.2 hx))

/-! ### The zero-volatility limit -/

/-- A carry-uniform bound: `levyVariance x w ≤ 2 e^{2|x|} (eʷ − 1)` for `w ≥ 0`. -/
theorem levyVariance_le (x : ℝ) {w : ℝ} (hw : 0 ≤ w) :
    levyVariance x w ≤ 2 * (Real.exp (2 * |x|) * (Real.exp w - 1)) := by
  set M := Real.exp (2 * |x|) * (Real.exp w - 1) with hM
  have hM0 : 0 ≤ M := mul_nonneg (Real.exp_pos _).le (by linarith [Real.add_one_le_exp w])
  have hcont := continuous_levyIntegrand x w
  have hinner : Continuous fun t => ∫ s in (0 : ℝ)..t, levyIntegrand x w s t :=
    continuous_parametric_intervalIntegral_of_continuous hcont continuous_id
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) t, levyIntegrand x w s t ≤ M := by
    intro t ht s hs
    have hs1 : s ≤ 1 := hs.2.trans ht.2
    have hexp : Real.exp (x * (s + t)) ≤ Real.exp (2 * |x|) := by
      refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
      rw [abs_mul, abs_of_nonneg (add_nonneg hs.1 ht.1)]
      nlinarith [mul_le_mul_of_nonneg_left (by linarith [ht.2] : s + t ≤ 2) (abs_nonneg x)]
    have hws : Real.exp (w * s) - 1 ≤ Real.exp w - 1 := by
      have : w * s ≤ w := by nlinarith
      linarith [Real.exp_le_exp.2 this]
    have hws0 : 0 ≤ Real.exp (w * s) - 1 := by
      linarith [Real.add_one_le_exp (w * s), mul_nonneg hw hs.1]
    exact mul_le_mul hexp hws hws0 (Real.exp_pos _).le
  have hinner_le : ∀ t ∈ Set.Icc (0 : ℝ) 1, (∫ s in (0 : ℝ)..t, levyIntegrand x w s t) ≤ M := by
    intro t ht
    calc (∫ s in (0 : ℝ)..t, levyIntegrand x w s t) ≤ ∫ _ in (0 : ℝ)..t, M :=
          integral_mono_on ht.1
            ((hcont.comp (Continuous.prodMk_right t)).intervalIntegrable _ _)
            intervalIntegrable_const (hpt t ht)
      _ = t * M := by simp
      _ ≤ M := by nlinarith [ht.2]
  have hout : (∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..t, levyIntegrand x w s t) ≤ M := by
    calc (∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..t, levyIntegrand x w s t)
          ≤ ∫ _ in (0 : ℝ)..1, M :=
          integral_mono_on zero_le_one (hinner.intervalIntegrable _ _)
            intervalIntegrable_const hinner_le
      _ = M := by simp
  unfold levyVariance
  linarith

/-- **The variance vanishes with the volatility, through positive values**: as
`w ↓ 0⁺`, `levyVariance x w → 0⁺`, at every carry `x`. -/
theorem tendsto_levyVariance_zero_vol (x : ℝ) :
    Tendsto (levyVariance x) (𝓝[>] 0) (𝓝[>] 0) := by
  have hup : Tendsto (fun w => 2 * (Real.exp (2 * |x|) * (Real.exp w - 1))) (𝓝[>] 0)
      (𝓝 0) := by
    have h : Continuous fun w => 2 * (Real.exp (2 * |x|) * (Real.exp w - 1)) := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  have hpos : ∀ᶠ w in 𝓝[>] (0 : ℝ), 0 < levyVariance x w := by
    filter_upwards [self_mem_nhdsWithin] with w hw using levyVariance_pos x hw
  have hlim : Tendsto (levyVariance x) (𝓝[>] 0) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
      (hpos.mono fun _ h => h.le)
      (by filter_upwards [self_mem_nhdsWithin] with w hw using levyVariance_le x (le_of_lt hw))
  exact tendsto_nhdsWithin_iff.2 ⟨hlim, hpos⟩

/-- **The matched log-variance vanishes with the volatility, through positive
values**: `V = log(1 + Var A / φ(x)²) → 0⁺` as `w ↓ 0⁺`, at every carry. This is the
moment-side input of the deterministic limit of the Levy price: the matched lognormal
degenerates to the point mass at `E[A]`. -/
theorem tendsto_levyLogVariance_zero_vol (x : ℝ) :
    Tendsto (levyLogVariance x) (𝓝[>] 0) (𝓝[>] 0) := by
  have hφ : 0 < levyPhi x ^ 2 := pow_pos (levyPhi_pos x) 2
  have hV := tendsto_levyVariance_zero_vol x
  have hratio : Tendsto (fun w => 1 + levyVariance x w / levyPhi x ^ 2) (𝓝[>] 0) (𝓝 1) := by
    simpa using ((tendsto_nhdsWithin_iff.1 hV).1.div_const (levyPhi x ^ 2)).const_add 1
  have hlog : Tendsto (levyLogVariance x) (𝓝[>] 0) (𝓝 0) := by
    have hg : Tendsto Real.log (𝓝 1) (𝓝 (Real.log 1)) :=
      (Real.continuousAt_log one_ne_zero).tendsto
    rw [Real.log_one] at hg
    exact hg.comp hratio
  refine tendsto_nhdsWithin_iff.2 ⟨hlog, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with w hw
  exact Real.log_pos (by linarith [div_pos (levyVariance_pos x hw) hφ])

end LevyAsian

end MathFin
