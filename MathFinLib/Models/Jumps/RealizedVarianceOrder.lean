/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, Yang Ye
-/
module

public import MathFinLib.Probability.Jumps.ExpMartingaleIndepIncrements
public import MathFinLib.Probability.Jumps.PoissonArrivals
public import MathFinLib.Probability.Jumps.PoissonPgf
public import MathFinLib.Probability.Jumps.PoissonRandomMeasure
public import MathFinLib.Probability.Jumps.CompoundPoissonMoments
public import MathFinLib.Pricing.Market
public import MathFinLib.Probability.Brownian.UnifPart

/-!
# A call on realized variance can be cheaper than the call on quadratic variation

Keller-Ressel and Griessler show that the realized variance of a square-integrable semimartingale
with conditionally independent increments and symmetric jumps dominates its quadratic variation in
increasing convex order. In §6 they say that the same order seems to hold in Lévy models with
asymmetric jumps, which their proof does not cover. It does not hold in general
(`exists_call_realizedVariance_lt_call_quadraticVariation`).

The log price is `X_t = a N_t − Λ (e^a − 1) t`, with `N` a Poisson process of rate `Λ`: all jumps
have size `a`, and `e^X` is a martingale. Take `Λ = 1/2`, the `n` periods `[k, k + 1]` and the call
with strike `n a² / 5`. For a small jump each squared increment `a² (ΔN − q)²`, with
`q = (e^a − 1) / (2 a)` close to `1/2`, is at least `a² / 5`, so the call on realized variance is
always exercised and its price is the mean of the payoff without the positive part. The call on the
quadratic variation `a² N_n` keeps the value of the option to expire worthless when `N_n = 0`.

The quadratic variation of `X` over `[0, T]` is taken to be `a² N_T`, the sum of its squared jumps.
`tendstoInMeasure_sum_sq_increment_poissonLogPrice` shows that this is the limit in probability of
the realized variance along equal partitions, which is how the source introduces it.

The jumps of the example have one sign, upwards for `a > 0` and downwards for `a < 0`, and the
partition is chosen before the jump size: the jump size allowed shrinks as `n` grows. Lévy models
with jumps of both signs that are not symmetric, the behaviour for a fixed jump size along fine
partitions, and the order of predictable quadratic variation are not treated.

## Main definitions

* `poissonLogPrice`: the compensated Poisson log price `a N_t − Λ (e^a − 1) t`.
* `poissonMarket`: the market with the price `e^X` and the constant numéraire `1`.

## Main results

* `isCadlag_poissonLogPrice`, `indep_increment_poissonLogPrice`, `map_increment_poissonLogPrice`:
  the log price is a Lévy process.
* `martingale_exp_poissonLogPrice`: the price `e^X` is a martingale.
* `isPricingMeasure_poissonMarket`: the reference measure prices the market.
* `tendstoInMeasure_sum_sq_increment_poissonLogPrice`: the quadratic variation is `a² N_T`.
* `integral_call_realizedVariance_lt_integral_call_quadraticVariation`: the call on realized
  variance is strictly cheaper.
* `exists_call_realizedVariance_lt_call_quadraticVariation`: for every number of periods there is
  such a market and an increasing convex payoff for which the order fails.

## References

* [Keller-Ressel and Griessler, *Convex order of discrete, continuous and predictable quadratic
  variation*][KellerResselGriessler2014], §6

## Tags

realized variance, quadratic variation, variance option, convex order, Lévy process, Poisson
process, MSC 60G51, MSC 60E15, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {N : ℝ≥0 → Ω → ℕ} {Λ : ℝ≥0}

/-- The **compensated Poisson log price** `X_t = a N_t − Λ (e^a − 1) t`: jumps of the one size `a`
at the arrivals of `N`, and the drift that makes `e^X` a martingale when `N` has rate `Λ`. -/
noncomputable def poissonLogPrice (a : ℝ) (Λ : ℝ≥0) (N : ℝ≥0 → Ω → ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  a * N t ω - Λ * (Real.exp a - 1) * t

/-- The increment of a Poisson process over `[s, t]` has the Poisson law. -/
private lemma hasLaw_increment (hN : IsPoissonProcess N Λ P) {s t : ℝ≥0} (hst : s ≤ t) :
    HasLaw (fun ω ↦ N t ω - N s ω) (poissonMeasure (Λ * (t - s))) P :=
  ⟨((hN.measurable t).sub (hN.measurable s)).aemeasurable, hN.map_increment hst⟩

private lemma hasLaw_count (hN : IsPoissonProcess N Λ P) (t : ℝ≥0) :
    HasLaw (N t) (poissonMeasure (Λ * t)) P := by
  simpa [hN.zero] using hasLaw_increment hN (zero_le (a := t))

/-- A function of an increment is integrable if it is integrable under the Poisson law. -/
private lemma integrable_comp_increment (hN : IsPoissonProcess N Λ P) {s t : ℝ≥0} (hst : s ≤ t)
    {f : ℕ → ℝ} (hf : Integrable f (poissonMeasure (Λ * (t - s)))) :
    Integrable (fun ω ↦ f (N t ω - N s ω)) P := by
  have h := hasLaw_increment hN hst
  rw [← h.map_eq] at hf
  exact hf.comp_aemeasurable h.aemeasurable

/-! ### The log price is a Lévy process -/

/-- The log price starts at `0`. -/
theorem poissonLogPrice_zero (hN : IsPoissonProcess N Λ P) (a : ℝ) (ω : Ω) :
    poissonLogPrice a Λ N 0 ω = 0 := by
  simp [poissonLogPrice, hN.zero]

/-- The paths of the log price are càdlàg. -/
theorem isCadlag_poissonLogPrice (hN : IsPoissonProcess N Λ P) (a : ℝ) (ω : Ω) :
    IsCadlag fun t ↦ poissonLogPrice a Λ N t ω :=
  (isCadlag_comp_nat (hN.mono ω) (hN.rightCont ω) fun d ↦ a * d).sub
    (by fun_prop : Continuous fun t : ℝ≥0 ↦ Λ * (Real.exp a - 1) * (t : ℝ)).isCadlag

/-- The log price is adapted to the filtration of the counting process. -/
theorem measurable_filtration_poissonLogPrice (hN : IsPoissonProcess N Λ P) (a : ℝ) (t : ℝ≥0) :
    Measurable[hN.filtration t] (poissonLogPrice a Λ N t) :=
  ((measurable_from_nat (f := fun d ↦ (d : ℝ))).comp
    (hN.measurable_filtration le_rfl)).const_mul a |>.sub_const _

/-- An increment of the log price is a function of the increment of the counting process. -/
private lemma poissonLogPrice_sub (hN : IsPoissonProcess N Λ P) (a : ℝ) {s t : ℝ≥0} (hst : s ≤ t) :
    (fun ω ↦ poissonLogPrice a Λ N t ω - poissonLogPrice a Λ N s ω) =
      (fun d : ℕ ↦ a * d - Λ * (Real.exp a - 1) * (t - s : ℝ≥0)) ∘ fun ω ↦ N t ω - N s ω := by
  ext ω
  simp only [poissonLogPrice, Function.comp_apply, Nat.cast_sub (hN.mono ω hst), NNReal.coe_sub hst]
  ring

/-- The increments of the log price are independent of the past. -/
theorem indep_increment_poissonLogPrice (hN : IsPoissonProcess N Λ P) (a : ℝ) {s t : ℝ≥0}
    (hst : s ≤ t) :
    Indep (MeasurableSpace.comap
      (fun ω ↦ poissonLogPrice a Λ N t ω - poissonLogPrice a Λ N s ω) inferInstance)
      (hN.filtration s) P := by
  rw [poissonLogPrice_sub hN a hst, ← MeasurableSpace.comap_comp]
  exact indep_of_indep_of_le_left (hN.indep_increment hst)
    (MeasurableSpace.comap_mono measurable_from_nat.comap_le)

/-- The increments of the log price are stationary. -/
theorem map_increment_poissonLogPrice (hN : IsPoissonProcess N Λ P) (a : ℝ) (s h : ℝ≥0) :
    P.map (fun ω ↦ poissonLogPrice a Λ N (s + h) ω - poissonLogPrice a Λ N s ω) =
      P.map (poissonLogPrice a Λ N h) := by
  have hmap {s t : ℝ≥0} (hst : s ≤ t) :
      P.map (fun ω ↦ poissonLogPrice a Λ N t ω - poissonLogPrice a Λ N s ω) =
        (poissonMeasure (Λ * (t - s))).map
          fun d : ℕ ↦ a * d - Λ * (Real.exp a - 1) * (t - s : ℝ≥0) := by
    have hm : Measurable fun ω ↦ N t ω - N s ω := (hN.measurable t).sub (hN.measurable s)
    rw [poissonLogPrice_sub hN a hst, ← Measure.map_map measurable_from_nat hm,
      hN.map_increment hst]
  have h0 : poissonLogPrice a Λ N h =
      fun ω ↦ poissonLogPrice a Λ N h ω - poissonLogPrice a Λ N 0 ω := by
    ext ω
    rw [poissonLogPrice_zero hN, sub_zero]
  rw [h0, hmap le_self_add, hmap zero_le, add_tsub_cancel_left, tsub_zero]

/-- **The price `e^X` is a martingale** for the filtration of the counting process. -/
theorem martingale_exp_poissonLogPrice (hN : IsPoissonProcess N Λ P) (a : ℝ) :
    Martingale (fun t ω ↦ Real.exp (poissonLogPrice a Λ N t ω)) hN.filtration P := by
  have := hN.isProbabilityMeasure
  have hpow (d : ℕ) : Real.exp (a * d) = Real.exp a ^ d := by
    rw [mul_comm, Real.exp_nat_mul]
  refine martingale_exp_sub_of_indep_increments (X := fun t ω ↦ a * (N t ω : ℝ))
    (ψ := fun t ↦ Λ * (Real.exp a - 1) * t) (fun t ↦ ?_) (fun s t hst ↦ ?_) (fun t ↦ ?_)
    fun s t hst ↦ ?_
  · exact ((measurable_from_nat.comp (hN.measurable_filtration le_rfl) :
      Measurable[hN.filtration t] fun ω ↦ (N t ω : ℝ)).const_mul a).stronglyMeasurable
  · refine indep_of_indep_of_le_left (hN.indep_increment hst) ?_
    have h : (fun ω ↦ a * (N t ω : ℝ) - a * N s ω) =
        (fun d : ℕ ↦ a * (d : ℝ)) ∘ fun ω ↦ N t ω - N s ω := by
      ext ω
      simp [Nat.cast_sub (hN.mono ω hst), mul_sub]
    rw [h, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono measurable_from_nat.comap_le
  · simp_rw [hpow]
    simpa [hN.zero] using integrable_comp_increment hN (zero_le (a := t))
      (PoissonPgf.integrable_pow_poissonMeasure _ (Real.exp a))
  · have h (ω : Ω) : Real.exp (a * (N t ω : ℝ) - a * N s ω) = Real.exp a ^ (N t ω - N s ω) := by
      rw [← hpow, Nat.cast_sub (hN.mono ω hst), mul_sub]
    simp_rw [h]
    refine ((hasLaw_increment hN hst).integral_comp (f := fun d ↦ Real.exp a ^ d)
      Measurable.of_discrete.aestronglyMeasurable).trans ?_
    rw [PoissonPgf.integral_pow_poissonMeasure, NNReal.coe_mul, NNReal.coe_sub hst]
    congr 1
    ring

/-- **The compensated Poisson market**: the information of the counting process, one asset with the
price `e^X` and the constant numéraire `1`. -/
noncomputable def poissonMarket (hN : IsPoissonProcess N Λ P) (a : ℝ) : Market Unit Ω where
  P := P
  𝓕 := hN.filtration
  asset _ t ω := Real.exp (poissonLogPrice a Λ N t ω)
  numeraire _ _ := 1
  numeraire_pos _ _ := one_pos
  asset_adapted _ t := (measurable_filtration_poissonLogPrice hN a t).exp.stronglyMeasurable
  numeraire_adapted _ := stronglyMeasurable_const

/-- **The reference measure is a pricing measure of the compensated Poisson market**, up to every
date. -/
theorem isPricingMeasure_poissonMarket (hN : IsPoissonProcess N Λ P) (a : ℝ) (T : ℝ≥0) :
    (poissonMarket hN a).IsPricingMeasure T P := by
  have := hN.isProbabilityMeasure
  refine .of_isEquivProbMeasure ⟨this, .rfl, .rfl⟩ fun i ↦ ?_
  have h : (fun t ↦ (poissonMarket hN a).deflated i (min t T)) =
      fun t ω ↦ Real.exp (poissonLogPrice a Λ N (min t T) ω) := by
    ext t ω
    simp [Market.deflated, poissonMarket]
  rw [h]
  exact martingale_min_of_martingale (martingale_exp_poissonLogPrice hN a) T

/-- The log price is square-integrable. -/
theorem memLp_two_poissonLogPrice (hN : IsPoissonProcess N Λ P) (a : ℝ) (t : ℝ≥0) :
    MemLp (poissonLogPrice a Λ N t) 2 P := by
  have := hN.isProbabilityMeasure
  have h : MemLp (fun n : ℕ ↦ (n : ℝ)) 2 (poissonMeasure (Λ * t)) :=
    (memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).2
      (integrable_natCast_sq_poissonMeasure _)
  rw [← (hasLaw_count hN t).map_eq] at h
  exact ((h.comp_of_map (hasLaw_count hN t).aemeasurable).const_mul a).sub (memLp_const _)

/-! ### The quadratic variation -/

/-- **The quadratic variation of the log price is `a² N_T`**: the realized variance along `n + 1`
equal steps of `[0, T]` tends to it in probability. -/
theorem tendstoInMeasure_sum_sq_increment_poissonLogPrice (hN : IsPoissonProcess N Λ P) (a : ℝ)
    (T : ℝ≥0) :
    TendstoInMeasure P (fun (n : ℕ) ω ↦ ∑ k ∈ Finset.range (n + 1),
        (poissonLogPrice a Λ N ((k + 1) * T / (n + 1)) ω -
          poissonLogPrice a Λ N (k * T / (n + 1)) ω) ^ 2)
      atTop fun ω ↦ a ^ 2 * N T ω := by
  have := hN.isProbabilityMeasure
  set c : ℝ := Λ * (Real.exp a - 1) with hc
  simp only [← Nat.cast_add_one, ← unifPart_eq_mul_div]
  set u : ℕ → ℕ → ℝ≥0 := fun n ↦ unifPart T (n + 1) with hu
  set D : ℕ → ℕ → Ω → ℕ := fun n k ω ↦ N (u n (k + 1)) ω - N (u n k) ω with hD
  set h : ℕ → ℝ := fun n ↦ T / (n + 1) with hh
  have hmono (n k : ℕ) : u n k ≤ u n (k + 1) := unifPart_mono _ _ k.le_succ
  have hstep (n k : ℕ) : u n (k + 1) - u n k = T / (n + 1) := by
    rw [← Nat.cast_add_one]
    exact unifPart_succ_tsub _ _ _
  have hcast (n k : ℕ) (ω : Ω) : (D n k ω : ℝ) = N (u n (k + 1)) ω - N (u n k) ω :=
    Nat.cast_sub (hN.mono ω (hmono n k))
  -- the increments add up to the count
  have htel (n : ℕ) (ω : Ω) : ∑ k ∈ Finset.range (n + 1), (D n k ω : ℝ) = N T ω := by
    have h1 : u n (n + 1) = T := unifPart_self T n.succ_ne_zero
    have h0 : u n 0 = 0 := unifPart_zero _ _
    simp_rw [hcast]
    rw [Finset.sum_range_sub (fun k ↦ (N (u n k) ω : ℝ)), h1, h0, hN.zero, Nat.cast_zero, sub_zero]
  have hwidth (n k : ℕ) : ((u n (k + 1) : ℝ≥0) : ℝ) - u n k = h n := by
    rw [← NNReal.coe_sub (hmono n k), hstep]
    simp [hh]
  -- the realized variance minus the quadratic variation
  set E : ℕ → Ω → ℝ := fun n ω ↦
    a ^ 2 * ∑ k ∈ Finset.range (n + 1), ((D n k ω : ℝ) ^ 2 - D n k ω) with hE
  set F : ℕ → Ω → ℝ := fun n ω ↦ -(2 * a * c * h n) * N T ω + (n + 1) * (c * h n) ^ 2 with hF
  have hsplit (n : ℕ) (ω : Ω) : (∑ k ∈ Finset.range (n + 1),
      (poissonLogPrice a Λ N (u n (k + 1)) ω - poissonLogPrice a Λ N (u n k) ω) ^ 2) -
        a ^ 2 * N T ω = E n ω + F n ω := by
    have hterm (k : ℕ) : (poissonLogPrice a Λ N (u n (k + 1)) ω -
        poissonLogPrice a Λ N (u n k) ω) ^ 2 =
          a ^ 2 * ((D n k ω : ℝ) ^ 2 - D n k ω) + a ^ 2 * D n k ω
            - 2 * a * c * h n * D n k ω + (c * h n) ^ 2 := by
      have : poissonLogPrice a Λ N (u n (k + 1)) ω - poissonLogPrice a Λ N (u n k) ω =
          a * D n k ω - c * h n := by
        rw [← hwidth n k, hcast]
        simp only [poissonLogPrice, ← hc]
        ring
      rw [this]
      ring
    simp only [hterm, hE, hF, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      htel, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    ring
  have hsq (n k : ℕ) : Integrable (fun ω ↦ (D n k ω : ℝ) ^ 2 - D n k ω) P :=
    integrable_comp_increment hN (hmono n k) (f := fun d ↦ (d : ℝ) ^ 2 - d)
      ((integrable_natCast_sq_poissonMeasure _).sub
        (PoissonPgf.integrable_natCast_poissonMeasure _))
  have hmom (n k : ℕ) : ∫ ω, ((D n k ω : ℝ) ^ 2 - D n k ω) ∂P = (Λ * h n) ^ 2 := by
    refine ((hasLaw_increment hN (hmono n k)).integral_comp (f := fun d : ℕ ↦ (d : ℝ) ^ 2 - d)
      Measurable.of_discrete.aestronglyMeasurable).trans ?_
    rw [integral_sub (integrable_natCast_sq_poissonMeasure _)
      (PoissonPgf.integrable_natCast_poissonMeasure _), poissonMeasure_integral_sq,
      poissonMeasure_integral_id, hstep]
    simp [hh]
  have hEi (n : ℕ) : Integrable (E n) P :=
    (integrable_finsetSum _ fun k _ ↦ hsq n k).const_mul _
  have hNT : Integrable (fun ω ↦ (N T ω : ℝ)) P := by
    simpa [hN.zero] using integrable_comp_increment hN (zero_le (a := T))
      (f := fun d ↦ (d : ℝ)) (PoissonPgf.integrable_natCast_poissonMeasure _)
  have hFi (n : ℕ) : Integrable (F n) P := (hNT.const_mul _).add (integrable_const _)
  have hE0 (n : ℕ) (ω : Ω) : 0 ≤ E n ω := by
    refine mul_nonneg (sq_nonneg a) (Finset.sum_nonneg fun k _ ↦ sub_nonneg.2 ?_)
    exact_mod_cast Nat.le_self_pow two_ne_zero (D n k ω)
  have hh0 : Tendsto h atTop (𝓝 0) := by
    simpa only [hh, mul_one_div, mul_zero] using
      tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (T : ℝ)
  have hbound : Tendsto (fun n ↦ a ^ 2 * (Λ ^ 2 * T * h n)
      + |2 * a * c| * h n * (∫ ω, (N T ω : ℝ) ∂P) + c ^ 2 * T * h n) atTop (𝓝 0) := by
    simpa using (((hh0.const_mul (Λ ^ 2 * T : ℝ)).const_mul (a ^ 2)).add
      ((hh0.const_mul |2 * a * c|).mul_const (∫ ω, (N T ω : ℝ) ∂P))).add
      (hh0.const_mul (c ^ 2 * T))
  have hT (n : ℕ) : ((n : ℝ) + 1) * h n = T := by
    simp only [hh]
    exact mul_div_cancel₀ _ (by positivity)
  have hint : Tendsto (fun n ↦ ∫ ω, ‖E n ω + F n ω‖ ∂P) atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ integral_nonneg fun ω ↦ norm_nonneg _) (fun n ↦ ?_) hbound
    have hh' : 0 ≤ h n := by positivity
    calc ∫ ω, ‖E n ω + F n ω‖ ∂P
        ≤ ∫ ω, (E n ω + (|2 * a * c| * h n * N T ω + (n + 1) * (c * h n) ^ 2)) ∂P := by
          refine integral_mono ((hEi n).add (hFi n)).norm
            ((hEi n).add ((hNT.const_mul _).add (integrable_const _))) fun ω ↦ ?_
          refine (norm_add_le _ _).trans (add_le_add (Real.norm_of_nonneg (hE0 n ω)).le ?_)
          refine (norm_add_le _ _).trans (add_le_add (le_of_eq ?_) (le_of_eq ?_))
          · rw [norm_mul, norm_neg, Real.norm_natCast, Real.norm_eq_abs, abs_mul (2 * a * c),
              abs_of_nonneg hh']
          · rw [Real.norm_of_nonneg (by positivity)]
      _ = a ^ 2 * (Λ ^ 2 * T * h n) + |2 * a * c| * h n * (∫ ω, (N T ω : ℝ) ∂P)
            + c ^ 2 * T * h n := by
          have hsum : ∫ ω, E n ω ∂P = a ^ 2 * (Λ ^ 2 * T * h n) := by
            simp only [hE]
            rw [integral_const_mul, integral_finsetSum _ fun k _ ↦ hsq n k]
            simp only [hmom, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            push_cast
            linear_combination a ^ 2 * Λ ^ 2 * h n * hT n
          rw [integral_add (hEi n) (by exact (hNT.const_mul _).add (integrable_const _)),
            integral_add (hNT.const_mul _) (integrable_const _), hsum, integral_const_mul,
            integral_const, probReal_univ, one_smul]
          linear_combination c ^ 2 * h n * hT n
  have key : TendstoInMeasure P (fun (n : ℕ) ω ↦ ∑ k ∈ Finset.range (n + 1),
      (poissonLogPrice a Λ N (u n (k + 1)) ω - poissonLogPrice a Λ N (u n k) ω) ^ 2)
      atTop fun ω ↦ a ^ 2 * N T ω := by
    refine tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero ?_
    have heq (n : ℕ) : eLpNorm ((fun ω ↦ ∑ k ∈ Finset.range (n + 1),
        (poissonLogPrice a Λ N (u n (k + 1)) ω - poissonLogPrice a Λ N (u n k) ω) ^ 2) -
          fun ω ↦ a ^ 2 * N T ω) 1 P = ENNReal.ofReal (∫ ω, ‖E n ω + F n ω‖ ∂P) := by
      have hfun : ((fun ω ↦ ∑ k ∈ Finset.range (n + 1),
          (poissonLogPrice a Λ N (u n (k + 1)) ω - poissonLogPrice a Λ N (u n k) ω) ^ 2) -
            fun ω ↦ a ^ 2 * N T ω) = fun ω ↦ E n ω + F n ω := funext (hsplit n)
      have hi : Integrable (fun ω ↦ E n ω + F n ω) P := (hEi n).add (hFi n)
      rw [hfun, eLpNorm_one_eq_lintegral_eNorm hi.aestronglyMeasurable,
        ofReal_integral_norm_eq_lintegral_eNorm hi]
    simp only [heq]
    simpa using ENNReal.tendsto_ofReal hint
  simpa only [hu, Nat.cast_add_one] using key

/-! ### The two calls -/

/-- **A call on realized variance is cheaper than the same call on quadratic variation.** Rate
`1/2`, jump size `a` with `0 < |a| ≤ 1/10` and `5 a² < 4 e^{−n/2}`, the `n` periods `[k, k + 1]` and
the strike `n a² / 5`. Both payoffs are integrable. -/
theorem integral_call_realizedVariance_lt_integral_call_quadraticVariation
    (hN : IsPoissonProcess N (1 / 2) P) {a : ℝ} (ha0 : a ≠ 0) (ha : |a| ≤ 1 / 10) {n : ℕ}
    (hn : n ≠ 0) (han : 5 * a ^ 2 < 4 * Real.exp (-(n / 2))) :
    let RV : Ω → ℝ := fun ω ↦ ∑ k ∈ Finset.range n,
      (poissonLogPrice a (1 / 2) N (k + 1) ω - poissonLogPrice a (1 / 2) N k ω) ^ 2
    let QV : Ω → ℝ := fun ω ↦ a ^ 2 * N n ω
    let K : ℝ := n * a ^ 2 / 5
    Integrable (fun ω ↦ max (RV ω - K) 0) P ∧ Integrable (fun ω ↦ max (QV ω - K) 0) P ∧
      ∫ ω, max (RV ω - K) 0 ∂P < ∫ ω, max (QV ω - K) 0 ∂P := by
  intro RV QV K
  have := hN.isProbabilityMeasure
  set q : ℝ := (Real.exp a - 1) / (2 * a) with hq
  have hqa : |q - 1 / 2| ≤ |a| / 2 := by
    have h1 := Real.abs_exp_sub_one_sub_id_le (ha.trans (by norm_num))
    have h2 : q - 1 / 2 = (Real.exp a - 1 - a) / (2 * a) := by
      rw [hq]
      field_simp
    rw [h2, abs_div, abs_mul, abs_two, div_le_iff₀ (by positivity)]
    exact h1.trans_eq (by rw [← sq_abs]; ring)
  obtain ⟨hq1, hq2⟩ := abs_le.1 (hqa.trans (div_le_div_of_nonneg_right ha zero_le_two))
  -- every squared increment is at least `a² / 5`
  have hfloor (d : ℕ) : 1 / 5 ≤ ((d : ℝ) - q) ^ 2 := by
    rcases d with _ | _ | d
    · norm_num
      nlinarith
    · norm_num
      nlinarith
    · have : (0 : ℝ) ≤ d := d.cast_nonneg
      push_cast
      nlinarith
  set D : ℕ → Ω → ℕ := fun k ω ↦ N (k + 1) ω - N k ω with hD
  have hmono (k : ℕ) : (k : ℝ≥0) ≤ k + 1 := le_self_add
  have hRV (ω : Ω) : RV ω - K = ∑ k ∈ Finset.range n, a ^ 2 * (((D k ω : ℝ) - q) ^ 2 - 1 / 5) := by
    have hterm (k : ℕ) : (poissonLogPrice a (1 / 2) N (k + 1) ω -
        poissonLogPrice a (1 / 2) N k ω) ^ 2 = a ^ 2 * ((D k ω : ℝ) - q) ^ 2 := by
      rw [← mul_pow, hD]
      simp only [poissonLogPrice, Nat.cast_sub (hN.mono ω (hmono k)), hq]
      push_cast
      field_simp
      ring
    simp only [RV, K, hterm, mul_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    ring
  have hRV0 (ω : Ω) : 0 ≤ RV ω - K := by
    rw [hRV]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (sq_nonneg a) (sub_nonneg.2 (hfloor _))
  have hlaw (k : ℕ) : HasLaw (D k) (poissonMeasure (1 / 2)) P := by
    have := hasLaw_increment hN (hmono k)
    rwa [add_tsub_cancel_left, mul_one] at this
  have hexp (d : ℕ) : a ^ 2 * (((d : ℝ) - q) ^ 2 - 1 / 5) =
      a ^ 2 * (d : ℝ) ^ 2 - 2 * a ^ 2 * q * d + a ^ 2 * (q ^ 2 - 1 / 5) := by ring
  have hi1 (r : ℝ≥0) := PoissonPgf.integrable_natCast_poissonMeasure r
  have hi2 (r : ℝ≥0) := integrable_natCast_sq_poissonMeasure r
  have hg : Integrable (fun d : ℕ ↦ a ^ 2 * (((d : ℝ) - q) ^ 2 - 1 / 5))
      (poissonMeasure (1 / 2)) := by
    simp only [hexp]
    exact (((hi2 _).const_mul _).sub ((hi1 _).const_mul _)).add (integrable_const _)
  have hmean : ∫ d : ℕ, a ^ 2 * (((d : ℝ) - q) ^ 2 - 1 / 5) ∂poissonMeasure (1 / 2) =
      a ^ 2 * (1 / 2 + (q - 1 / 2) ^ 2 - 1 / 5) := by
    simp only [hexp]
    rw [integral_add (by exact ((hi2 _).const_mul _).sub ((hi1 _).const_mul _))
        (integrable_const _), integral_sub ((hi2 _).const_mul _) ((hi1 _).const_mul _),
      integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul,
      poissonMeasure_integral_sq, poissonMeasure_integral_id]
    push_cast
    ring
  have hcomp (k : ℕ) : Integrable (fun ω ↦ a ^ 2 * (((D k ω : ℝ) - q) ^ 2 - 1 / 5)) P := by
    have h := hg
    rw [← (hlaw k).map_eq] at h
    exact h.comp_aemeasurable (hlaw k).aemeasurable
  have hRVi : Integrable (fun ω ↦ max (RV ω - K) 0) P := by
    simp_rw [max_eq_left (hRV0 _), hRV]
    exact integrable_finsetSum _ fun k _ ↦ hcomp k
  have hRVval : ∫ ω, max (RV ω - K) 0 ∂P = n * a ^ 2 * (1 / 2 + (q - 1 / 2) ^ 2 - 1 / 5) := by
    simp_rw [max_eq_left (hRV0 _), hRV]
    have h (k : ℕ) : ∫ ω, a ^ 2 * (((D k ω : ℝ) - q) ^ 2 - 1 / 5) ∂P =
        a ^ 2 * (1 / 2 + (q - 1 / 2) ^ 2 - 1 / 5) :=
      ((hlaw k).integral_comp (f := fun d : ℕ ↦ a ^ 2 * (((d : ℝ) - q) ^ 2 - 1 / 5))
        Measurable.of_discrete.aestronglyMeasurable).trans hmean
    rw [integral_finsetSum _ fun k _ ↦ hcomp k]
    simp only [h, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]
  -- the call on the quadratic variation
  have hc : HasLaw (N n) (poissonMeasure (1 / 2 * n)) P := hasLaw_count hN n
  have hNi : Integrable (fun ω ↦ (N n ω : ℝ)) P := by
    have h := hi1 (1 / 2 * n)
    rw [← hc.map_eq] at h
    exact h.comp_aemeasurable hc.aemeasurable
  have hQVi : Integrable (fun ω ↦ max (QV ω - K) 0) P :=
    ((hNi.const_mul _).sub (integrable_const _)).pos_part
  have hNmean : ∫ ω, (N n ω : ℝ) ∂P = n / 2 := by
    refine (hc.integral_comp (f := fun d : ℕ ↦ (d : ℝ))
      Measurable.of_discrete.aestronglyMeasurable).trans ?_
    rw [poissonMeasure_integral_id]
    push_cast
    ring
  set Z : Set Ω := {ω | N n ω = 0} with hZ
  have hZm : MeasurableSet Z := hN.measurable n (measurableSet_singleton 0)
  have hZp : P.real Z = Real.exp (-(n / 2)) := by
    have : Z = N n ⁻¹' {0} := rfl
    rw [measureReal_def, this, ← Measure.map_apply (hN.measurable n) (measurableSet_singleton 0),
      hc.map_eq, ← measureReal_def, poissonMeasure_real_singleton]
    simp [div_eq_inv_mul]
  have hlow : n * a ^ 2 * (1 / 2 - 1 / 5) + n * a ^ 2 / 5 * Real.exp (-(n / 2)) ≤
      ∫ ω, max (QV ω - K) 0 ∂P := by
    have hpt (ω : Ω) : a ^ 2 * (N n ω : ℝ) - K + Z.indicator (fun _ ↦ K) ω ≤
        max (QV ω - K) 0 := by
      by_cases h : ω ∈ Z
      · rw [Set.indicator_of_mem h, sub_add_cancel]
        have h0 : N n ω = 0 := h
        simp [h0]
      · rw [Set.indicator_of_notMem h, add_zero]
        exact le_max_left _ _
    have hA : Integrable (fun ω ↦ a ^ 2 * (N n ω : ℝ) - K) P :=
      (hNi.const_mul _).sub (integrable_const _)
    have hB : Integrable (Z.indicator fun _ ↦ K) P := (integrable_const K).indicator hZm
    refine le_of_eq_of_le ?_ (integral_mono (hA.add hB) hQVi hpt)
    simp only [Pi.add_apply]
    rw [integral_add hA hB, integral_sub (hNi.const_mul _) (integrable_const _),
      integral_const_mul, hNmean, integral_indicator_const K hZm, hZp, integral_const,
      probReal_univ, one_smul, smul_eq_mul]
    simp only [K]
    ring
  refine ⟨hRVi, hQVi, hRVval.trans_lt (lt_of_lt_of_le ?_ hlow)⟩
  have hsmall : (q - 1 / 2) ^ 2 < Real.exp (-(n / 2)) / 5 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hqa 2
    rw [sq_abs, div_pow, sq_abs] at h
    linarith
  have hpos : (0 : ℝ) < n * a ^ 2 :=
    mul_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)) (by positivity)
  nlinarith [mul_lt_mul_of_pos_left hsmall hpos]

/-- **The increasing convex order between realized variance and quadratic variation fails in a Lévy
model with asymmetric jumps.** For every number `n` of periods there are a Poisson process and a
jump size for which `e^X` is a martingale, `X` is square-integrable with quadratic variation `a² N`,
and an increasing convex payoff is worth strictly less on the realized variance over the `n` periods
than on the quadratic variation. -/
theorem exists_call_realizedVariance_lt_call_quadraticVariation {n : ℕ} (hn : n ≠ 0) :
    ∃ (P : Measure (ℝ≥0 → ℝ)) (N : ℝ≥0 → (ℝ≥0 → ℝ) → ℕ) (a : ℝ)
      (hN : IsPoissonProcess N (1 / 2) P) (f : ℝ → ℝ),
      0 < a ∧
      Martingale (fun t ω ↦ Real.exp (poissonLogPrice a (1 / 2) N t ω)) hN.filtration P ∧
      (∀ t, MemLp (poissonLogPrice a (1 / 2) N t) 2 P) ∧
      TendstoInMeasure P (fun (m : ℕ) ω ↦ ∑ k ∈ Finset.range (m + 1),
          (poissonLogPrice a (1 / 2) N ((k + 1) * n / (m + 1)) ω -
            poissonLogPrice a (1 / 2) N (k * n / (m + 1)) ω) ^ 2)
        atTop (fun ω ↦ a ^ 2 * N n ω) ∧
      ConvexOn ℝ Set.univ f ∧ Monotone f ∧
      Integrable (fun ω ↦ f (∑ k ∈ Finset.range n,
        (poissonLogPrice a (1 / 2) N (k + 1) ω - poissonLogPrice a (1 / 2) N k ω) ^ 2)) P ∧
      Integrable (fun ω ↦ f (a ^ 2 * N n ω)) P ∧
      ∫ ω, f (∑ k ∈ Finset.range n,
          (poissonLogPrice a (1 / 2) N (k + 1) ω - poissonLogPrice a (1 / 2) N k ω) ^ 2) ∂P <
        ∫ ω, f (a ^ 2 * N n ω) ∂P := by
  obtain ⟨P, N, -, hN⟩ := exists_isPoissonProcess (1 / 2)
  set e : ℝ := Real.exp (-(n / 2)) with he
  have he0 : 0 < e := Real.exp_pos _
  have he1 : e ≤ 1 := Real.exp_le_one_iff.2 (by simp only [Left.neg_nonpos_iff]; positivity)
  set a : ℝ := e / 10 with ha
  have ha0 : 0 < a := by positivity
  have ha1 : |a| ≤ 1 / 10 := by
    rw [abs_of_pos ha0, ha]
    linarith
  have han : 5 * a ^ 2 < 4 * e := by
    rw [ha]
    nlinarith
  obtain ⟨h1, h2, h3⟩ :=
    integral_call_realizedVariance_lt_integral_call_quadraticVariation hN ha0.ne' ha1 hn han
  refine ⟨P, N, a, hN, fun x ↦ max (x - n * a ^ 2 / 5) 0, ha0, martingale_exp_poissonLogPrice hN a,
    memLp_two_poissonLogPrice hN a,
    by simpa using tendstoInMeasure_sum_sq_increment_poissonLogPrice hN a n, ?_,
    fun x y h ↦ max_le_max (sub_le_sub_right h _) le_rfl, h1, h2, h3⟩
  exact ((convexOn_id convex_univ).sub (concaveOn_const _ convex_univ)).sup
    (convexOn_const 0 convex_univ)

end MathFinLib
