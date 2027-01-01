/-
Copyright (c) 2026 Amadeo Rodríguez Ribas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Amadeo Rodríguez Ribas, Raphael Coelho
-/
module

public import MathFinLib.Probability.Laws.GammaPoissonMixturePgf
public import Mathlib.Analysis.Analytic.Binomial
public import Mathlib.Analysis.PSeries
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Poisson.Basic

import Mathlib.Probability.ProbabilityMassFunction.Basic

/-!
# The Sundt–Jewell characterization of the `(a, b, 0)` class

A mass function `p` on `ℕ` is in the `(a, b, 0)` class if `pₙ = (a + b/n) pₙ₋₁` for `n ≥ 1`
(`IsAB0`). It is the class of claim counts for which Panjer's recursion holds
(`Insurance/PanjerRecursion.lean`). Sundt and Jewell proved that a probability mass function in the
class is one of four: the point mass at `0`, a Poisson, a negative binomial or a binomial law, and
that `(a, b)` determines the law. Here it is an equivalence (`isAB0_iff`): for `p ≥ 0` with sum `1`,
the relation holds for `(a, b)` exactly if

* `a + b = 0` and `p` is the point mass at `0`;
* `a = 0`, `b > 0` and `p` is the Poisson law of rate `b`;
* `0 < a < 1`, `a + b > 0` and `p` is the negative binomial law of shape `(a + b) / a`;
* `a < 0`, `b = -a (m + 1)` for some `m ≥ 1` and `p` is the binomial law of `m` trials with success
  probability `-a / (1 - a)`.

The point mass, the Poisson and the binomial laws are Mathlib's measures. Mathlib has no negative
binomial law with a real shape, so its mass function is defined here (`negBinomialMass`). It is tied
to the library's Poisson–Gamma mixture: its generating function is the one of the mixture
(`tsum_negBinomialMass_mul_pow_eq_mixture`), with `a = β / (1 + β)` for the Gamma scale `β`.

The proof iterates the relation to `pₙ = p₀ ∏_{k < n} (a + b/(k + 1))` and splits on the signs of
`a + b` and `a`. For `a ≥ 1` the ratio test does not decide at `a = 1`; there each factor exceeds
`k/(k + 1)`, the product telescopes and `p` dominates a harmonic series. For `a < 0` the factors
become negative, so one of them has to vanish, and this gives the number of trials.

## Main definitions

* `IsAB0`: the `(a, b, 0)` relation `p (n + 1) = (a + b / (n + 1)) * p n` of a mass function.
* `negBinomialMass`: the negative binomial mass function with a real shape.

## Main results

* `isAB0_iff`: the characterization of the probability mass functions in the `(a, b, 0)` class.
* `IsAB0.eq_prod`: `pₙ = p₀ ∏_{k < n} (a + b/(k + 1))`.
* `IsAB0.lt_one`: a probability mass function in the class with `a + b > 0` has `a < 1`.
* `IsAB0.eq_dirac`, `IsAB0.eq_poissonMeasure`, `IsAB0.eq_negBinomialMass`, `IsAB0.eq_binomial`: the
  four cases.
* `isAB0_dirac`, `isAB0_poissonMeasure`, `isAB0_negBinomialMass`, `isAB0_binomial`: the four laws
  are in the class.
* `negBinomialMass_nonneg`, `hasSum_negBinomialMass`: the negative binomial mass function is a
  probability mass function.
* `hasSum_negBinomialMass_mul_pow`: its generating function is `((1 - a) / (1 - a z)) ^ r`.
* `tsum_negBinomialMass_mul_pow_eq_mixture`: this is the generating function of the Poisson–Gamma
  mixture.

## References

* [B. Sundt and W. S. Jewell, *Further results on recursive evaluation of compound
  distributions*][SundtJewell1981], Theorem 1
* [Klugman, Panjer and Willmot, *Loss Models*][KlugmanPanjerWillmot], §6.5

## Tags

(a, b, 0) class, Panjer class, Sundt–Jewell theorem, claim count, Poisson distribution, binomial
distribution, negative binomial distribution, MSC 60E05, MSC 91G05, JEL G22
-/

@[expose] public section

namespace MathFinLib

open Finset MeasureTheory ProbabilityTheory
open scoped Nat unitInterval

/-! ### The relation -/

/-- The **`(a, b, 0)` relation** of a mass function `p` on `ℕ`: `pₙ = (a + b/n) pₙ₋₁` for `n ≥ 1`,
written with `n + 1` for `n`. The Poisson law is `(0, λ, 0)`, the binomial and the negative
binomial laws are in the class with their own `a` and `b`. -/
def IsAB0 (a b : ℝ) (p : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, p (n + 1) = (a + b / ((n : ℝ) + 1)) * p n

/-- The **negative binomial mass function** with real shape `r` and parameter `a`,
`r (r + 1) ⋯ (r + n - 1) / n! · (1 - a)^r aⁿ`. For the Poisson law mixed over a Gamma law of scale
`β`, `a = β / (1 + β)`. -/
noncomputable def negBinomialMass (r a : ℝ) (n : ℕ) : ℝ :=
  (ascPochhammer ℝ n).eval r / n ! * (1 - a) ^ r * a ^ n

namespace IsAB0

variable {a b : ℝ} {p : ℕ → ℝ}

lemma mul_eq (hp : IsAB0 a b p) (n : ℕ) :
    ((n : ℝ) + 1) * p (n + 1) = (a * ((n : ℝ) + 1) + b) * p n := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [hp n]
  field_simp

/-- The relation iterated: `pₙ = p₀ ∏_{k < n} (a + b/(k + 1))`. -/
theorem eq_prod (hp : IsAB0 a b p) (n : ℕ) :
    p n = p 0 * ∏ k ∈ range n, (a + b / ((k : ℝ) + 1)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [hp n, ih, prod_range_succ]; ring

/-- A probability mass function in the class charges `0`. -/
lemma zero_pos (hp : IsAB0 a b p) (h0 : ∀ n, 0 ≤ p n) (h1 : HasSum p 1) : 0 < p 0 := by
  refine (h0 0).lt_of_ne' fun h ↦ one_ne_zero (h1.unique ?_)
  rw [show p = fun _ ↦ 0 from funext fun n ↦ by rw [hp.eq_prod n, h, zero_mul]]
  exact hasSum_zero

lemma zero_le_add (hp : IsAB0 a b p) (h0 : ∀ n, 0 ≤ p n) (h1 : HasSum p 1) : 0 ≤ a + b := by
  have h : p 1 = (a + b) * p 0 := by simpa using hp 0
  exact nonneg_of_mul_nonneg_left (h ▸ h0 1) (hp.zero_pos h0 h1)

/-- For `a + b = 0` the law is the point mass at `0`. -/
theorem eq_dirac (hp : IsAB0 a b p) (h1 : HasSum p 1) (hab : a + b = 0) :
    p = fun n ↦ (Measure.dirac 0).real {n} := by
  have hz (n : ℕ) : p (n + 1) = 0 := by
    induction n with
    | zero => simpa [hab] using hp 0
    | succ n ih => rw [hp, ih, mul_zero]
  have h0 : p 0 = 1 := (hasSum_single 0 fun n hn ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact hz k).unique h1
  ext n
  cases n with
  | zero => simp [h0, measureReal_def]
  | succ n => simp [hz, measureReal_def]

/-- For `a = 0 < b` the law is Poisson of rate `b`. -/
theorem eq_poissonMeasure (hp : IsAB0 0 b p) (h1 : HasSum p 1) (hb : 0 < b) :
    p = fun n ↦ (poissonMeasure b.toNNReal).real {n} := by
  have hpn (n : ℕ) : p n = p 0 * (b ^ n / n !) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [hp n, ih, Nat.factorial_succ]
      push_cast
      field_simp
      ring
  have hexp : HasSum (fun n : ℕ ↦ b ^ n / n !) (Real.exp b) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp b
  have h2 : p 0 * Real.exp b = 1 :=
    ((hexp.mul_left (p 0)).congr_fun fun n ↦ hpn n).unique h1
  ext n
  rw [hpn n, eq_div_of_mul_eq (Real.exp_pos b).ne' h2, poissonMeasure_real_singleton,
    Real.coe_toNNReal b hb.le, Real.exp_neg]
  ring

/-- **A probability mass function in the class has `a < 1`**, unless it is the point mass at `0`.
For `a ≥ 1` each factor `a + b/(k + 1)` exceeds `k/(k + 1)`, so `pₙ₊₁ ≥ p₀ (a + b)/(n + 1)`, and the
harmonic series diverges. The ratio test does not decide the case `a = 1`. -/
theorem lt_one (hp : IsAB0 a b p) (h0 : ∀ n, 0 ≤ p n) (h1 : HasSum p 1) (hab : 0 < a + b) :
    a < 1 := by
  by_contra! ha
  have hC : 0 < p 0 * (a + b) := mul_pos (hp.zero_pos h0 h1) hab
  have hlow (n : ℕ) : p 0 * (a + b) * (1 / ((n : ℝ) + 1)) ≤ p (n + 1) := by
    induction n with
    | zero => rw [hp 0]; simp [mul_comm]
    | succ n ih =>
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hfac : ((n : ℝ) + 1) / ((n : ℝ) + 1 + 1) ≤ a + b / (((n + 1 : ℕ) : ℝ) + 1) := by
        push_cast
        rw [div_le_iff₀ (by positivity), add_mul, div_mul_cancel₀ _ (by positivity)]
        nlinarith
      rw [hp (n + 1)]
      calc p 0 * (a + b) * (1 / (((n + 1 : ℕ) : ℝ) + 1))
          = ((n : ℝ) + 1) / ((n : ℝ) + 1 + 1) * (p 0 * (a + b) * (1 / ((n : ℝ) + 1))) := by
            push_cast
            field_simp
        _ ≤ _ := mul_le_mul hfac ih (by positivity) (le_trans (by positivity) hfac)
  have hs : Summable fun n : ℕ ↦ p 0 * (a + b) * (1 / ((n : ℝ) + 1)) :=
    .of_nonneg_of_le (fun n ↦ by positivity) hlow ((summable_nat_add_iff 1).2 h1.summable)
  refine Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).1 ?_)
  simpa using (summable_mul_left_iff hC.ne').1 hs

end IsAB0

/-! ### The negative binomial law -/

/-- The **generating function of the negative binomial law**: `∑ₙ pₙ zⁿ = ((1 - a)/(1 - a z))^r`,
the binomial series with a real exponent. -/
theorem hasSum_negBinomialMass_mul_pow (r : ℝ) {a z : ℝ} (ha : a < 1) (hz : |a * z| < 1) :
    HasSum (fun n ↦ negBinomialMass r a n * z ^ n) (((1 - a) / (1 - a * z)) ^ r) := by
  have hball : a * z ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_one]
    exact hz
  have h := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero r).hasSum hball
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add] at h
  rw [Real.div_rpow (by linarith) (by linarith [(abs_lt.1 hz).2]), div_eq_mul_one_div]
  refine (h.mul_left ((1 - a) ^ r)).congr_fun fun n ↦ ?_
  have hc : Ring.choose (r + n - 1) n = (ascPochhammer ℝ n).eval r / n ! := by
    rw [← Ring.multichoose_eq, eq_div_iff (by positivity), mul_comm, ← nsmul_eq_mul,
      Ring.factorial_nsmul_multichoose_eq_ascPochhammer, Polynomial.ascPochhammer_smeval_eq_eval]
  rw [hc, negBinomialMass, mul_pow]
  ring

/-- The negative binomial mass function sums to `1`. -/
theorem hasSum_negBinomialMass (r : ℝ) {a : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1) :
    HasSum (negBinomialMass r a) 1 := by
  have h := hasSum_negBinomialMass_mul_pow r (z := 1) ha₁ (by rwa [mul_one, abs_of_pos ha₀])
  simpa [div_self (sub_pos.2 ha₁).ne'] using h

theorem negBinomialMass_nonneg {r a : ℝ} (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1) (n : ℕ) :
    0 ≤ negBinomialMass r a n := by
  have := ascPochhammer_pos n r hr
  have := Real.rpow_pos_of_pos (sub_pos.2 ha₁) r
  unfold negBinomialMass
  positivity

/-- **The negative binomial law has the generating function of the Poisson–Gamma mixture**: for a
Poisson law mixed over a Gamma law of shape `r` and scale `β`, the parameter is
`a = β / (1 + β)`. -/
theorem tsum_negBinomialMass_mul_pow_eq_mixture {r β z : ℝ} (hr : 0 < r) (hβ : 0 < β)
    (hz : |β / (1 + β) * z| < 1) :
    ∑' n, negBinomialMass r (β / (1 + β)) n * z ^ n
      = ∫ lam, (∫ n, z ^ n ∂poissonMeasure lam.toNNReal) ∂gammaMeasure r (1 / β) := by
  have hβ1 : 0 < 1 + β := by positivity
  rw [GammaPoissonMixturePgf.integral_integral_pow_poissonMeasure_gammaMeasure_eq_negBinomial hr hβ]
  · exact (hasSum_negBinomialMass_mul_pow r ((div_lt_one hβ1).2 (by linarith)) hz).tsum_eq
  · have h := (abs_lt.1 hz).2
    rw [div_mul_eq_mul_div, div_lt_one hβ1] at h
    rw [one_add_div hβ.ne', lt_div_iff₀ hβ]
    linarith

/-! ### The four laws are in the class -/

/-- The point mass at `0` is `(a, -a, 0)` for every `a`. -/
theorem isAB0_dirac (a : ℝ) : IsAB0 a (-a) fun n ↦ (Measure.dirac 0).real {n} := by
  intro n
  cases n <;> simp [measureReal_def]

/-- **The Poisson mass function is in the `(a, b, 0)` class** with `a = 0` and `b = λ`:
`pₙ = (λ / n) pₙ₋₁`. -/
theorem isAB0_poissonMeasure (r : NNReal) :
    IsAB0 0 r (fun n ↦ (poissonMeasure r).real {n}) := by
  intro n
  simp only [poissonMeasure_real_singleton, Nat.factorial_succ]
  push_cast
  field_simp
  ring

/-- **The negative binomial mass function is in the `(a, b, 0)` class** with `b = (r - 1) a`. -/
theorem isAB0_negBinomialMass (r a : ℝ) : IsAB0 a ((r - 1) * a) (negBinomialMass r a) := by
  intro n
  simp only [negBinomialMass, ascPochhammer_succ_eval, Nat.factorial_succ]
  push_cast
  field_simp
  ring

/-- **The binomial mass function is in the `(a, b, 0)` class** with `a = -q / (1 - q)` and
`b = (m + 1) q / (1 - q)`. -/
theorem isAB0_binomial (m : ℕ) {q : I} (hq : (q : ℝ) < 1) :
    IsAB0 (-q / (1 - q)) ((m + 1) * q / (1 - q)) fun n ↦ (binomial m q).real {n} := by
  intro n
  have hq' : (1 : ℝ) - q ≠ 0 := by linarith
  simp only [binomial_real_singleton]
  rcases lt_trichotomy n m with h | rfl | h
  · have hc : (m.choose (n + 1) : ℝ) * ((n : ℝ) + 1) = m.choose n * ((m : ℝ) - n) := by
      rw [← Nat.cast_sub h.le]
      exact_mod_cast Nat.choose_succ_right_eq m n
    rw [show m - n = m - (n + 1) + 1 by omega, pow_succ (1 - (q : ℝ)),
      eq_div_of_mul_eq (by positivity) hc]
    field_simp
    ring
  · simp only [Nat.choose_succ_self, Nat.cast_zero, zero_mul]
    field_simp
    ring
  · simp [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_lt h)]

/-! ### The characterization -/

namespace IsAB0

variable {a b : ℝ} {p : ℕ → ℝ}

/-- Two mass functions with the same sum and the same `(a, b, 0)` relation are equal. -/
lemma eq_of_hasSum {q : ℕ → ℝ} (hp : IsAB0 a b p) (hq : IsAB0 a b q) (hp1 : HasSum p 1)
    (hq1 : HasSum q 1) : p = q := by
  have hprop (n : ℕ) : q 0 * p n = p 0 * q n := by rw [hp.eq_prod n, hq.eq_prod n]; ring
  have h0 : q 0 = p 0 := by
    simpa using (hp1.mul_left (q 0)).unique ((hq1.mul_left (p 0)).congr_fun hprop)
  have hne : p 0 ≠ 0 := fun h ↦ one_ne_zero (hp1.unique (by
    rw [show p = fun _ ↦ 0 from funext fun n ↦ by rw [hp.eq_prod n, h, zero_mul]]
    exact hasSum_zero))
  exact funext fun n ↦ mul_left_cancel₀ hne (h0 ▸ hprop n)

/-- For `0 < a < 1` the law is negative binomial of shape `(a + b) / a`. -/
theorem eq_negBinomialMass (hp : IsAB0 a b p) (h1 : HasSum p 1) (ha₀ : 0 < a) (ha₁ : a < 1) :
    p = negBinomialMass ((a + b) / a) a := by
  refine hp.eq_of_hasSum ?_ h1 (hasSum_negBinomialMass _ ha₀ ha₁)
  convert isAB0_negBinomialMass ((a + b) / a) a using 1
  field_simp
  ring

/-- For `a < 0 < a + b` the law is binomial. The factors `a + b/(k + 1)` tend to `a < 0`, and the
first one that is not positive has to vanish, since `p ≥ 0`. Its index is the number of trials. -/
theorem eq_binomial (hp : IsAB0 a b p) (h0 : ∀ n, 0 ≤ p n) (h1 : HasSum p 1) (ha : a < 0)
    (hab : 0 < a + b) :
    ∃ m : ℕ, ∃ q : I, 1 ≤ m ∧ b = -a * ((m : ℝ) + 1) ∧ (q : ℝ) = -a / (1 - a) ∧
      p = fun n ↦ (binomial m q).real {n} := by
  classical
  have hex : ∃ k : ℕ, a + b / ((k : ℝ) + 1) ≤ 0 := by
    obtain ⟨k, hk⟩ := exists_nat_gt (b / -a)
    rw [div_lt_iff₀ (by linarith)] at hk
    refine ⟨k, ?_⟩
    have : b / ((k : ℝ) + 1) ≤ -a := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  obtain ⟨m, hm, hmin⟩ : ∃ m : ℕ, a + b / ((m : ℝ) + 1) ≤ 0 ∧
      ∀ k < m, 0 < a + b / ((k : ℝ) + 1) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun k hk ↦ not_le.1 (Nat.find_min hex hk)⟩
  have hpm : 0 < p m := by
    rw [hp.eq_prod m]
    exact mul_pos (hp.zero_pos h0 h1) (prod_pos fun k hk ↦ hmin k (mem_range.1 hk))
  have hzero : a + b / ((m : ℝ) + 1) = 0 :=
    hm.antisymm (nonneg_of_mul_nonneg_left (hp m ▸ h0 (m + 1)) hpm)
  have hb : b = -a * ((m : ℝ) + 1) := by
    have : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp at hzero
    linarith
  have h1a : 0 < 1 - a := by linarith
  have hq : -a / (1 - a) ∈ I :=
    ⟨div_nonneg (by linarith) h1a.le, (div_le_one h1a).2 (by linarith)⟩
  refine ⟨m, ⟨_, hq⟩, Nat.one_le_iff_ne_zero.2 ?_, hb, rfl, ?_⟩
  · rintro rfl
    norm_num at hzero
    linarith
  · have hlt : -a / (1 - a) < 1 := (div_lt_one h1a).2 (by linarith)
    refine hp.eq_of_hasSum ?_ h1 ?_
    · convert isAB0_binomial m (q := ⟨_, hq⟩) hlt using 1
      · field_simp
        ring
      · rw [hb]
        field_simp
        ring
    · let q := (binomial m ⟨-a / (1 - a), hq⟩).toPMF
      have hs := ENNReal.hasSum_toReal q.tsum_coe_ne_top
      rwa [← ENNReal.tsum_toReal_eq q.apply_ne_top, q.tsum_coe, ENNReal.toReal_one] at hs

end IsAB0

/-- **The Sundt–Jewell theorem.** A probability mass function `p` on `ℕ` satisfies
`pₙ = (a + b/n) pₙ₋₁` for `n ≥ 1` exactly if it is the point mass at `0` (`a + b = 0`), the Poisson
law of rate `b` (`a = 0 < b`), the negative binomial law of shape `(a + b) / a` (`0 < a < 1`,
`a + b > 0`) or the binomial law of `m ≥ 1` trials with success probability `-a / (1 - a)` (`a < 0`,
`b = -a (m + 1)`). -/
theorem isAB0_iff {a b : ℝ} {p : ℕ → ℝ} (h0 : ∀ n, 0 ≤ p n) (h1 : HasSum p 1) :
    IsAB0 a b p ↔
      (a + b = 0 ∧ p = fun n ↦ (Measure.dirac 0).real {n}) ∨
      (a = 0 ∧ 0 < b ∧ p = fun n ↦ (poissonMeasure b.toNNReal).real {n}) ∨
      (0 < a ∧ a < 1 ∧ 0 < a + b ∧ p = negBinomialMass ((a + b) / a) a) ∨
      (a < 0 ∧ ∃ m : ℕ, ∃ q : I, 1 ≤ m ∧ b = -a * ((m : ℝ) + 1) ∧ (q : ℝ) = -a / (1 - a) ∧
        p = fun n ↦ (binomial m q).real {n}) := by
  constructor
  · intro hp
    rcases (hp.zero_le_add h0 h1).eq_or_lt' with hab | hab
    · exact .inl ⟨hab, hp.eq_dirac h1 hab⟩
    rcases lt_trichotomy a 0 with ha | rfl | ha
    · exact .inr (.inr (.inr ⟨ha, hp.eq_binomial h0 h1 ha hab⟩))
    · rw [zero_add] at hab
      exact .inr (.inl ⟨rfl, hab, hp.eq_poissonMeasure h1 hab⟩)
    · have ha₁ := hp.lt_one h0 h1 hab
      exact .inr (.inr (.inl ⟨ha, ha₁, hab, hp.eq_negBinomialMass h1 ha ha₁⟩))
  · rintro (⟨hab, rfl⟩ | ⟨rfl, hb, rfl⟩ | ⟨ha, -, -, rfl⟩ | ⟨ha, m, q, -, rfl, hq, rfl⟩)
    · rw [eq_neg_of_add_eq_zero_right hab]
      exact isAB0_dirac a
    · simpa only [Real.coe_toNNReal b hb.le] using isAB0_poissonMeasure b.toNNReal
    · convert isAB0_negBinomialMass ((a + b) / a) a using 1
      field_simp
      ring
    · have h1a : 0 < 1 - a := by linarith
      convert isAB0_binomial m (q := q) (by rw [hq, div_lt_one h1a]; linarith) using 1 <;>
      · rw [hq]
        field_simp
        ring

end MathFinLib
