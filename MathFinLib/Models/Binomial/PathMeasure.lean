/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, Yang Ye
-/
module

public import MathFinLib.Models.Binomial.EuropeanReplication
public import MathFinLib.Models.Binomial.SnellEnvelope
public import MathFinLib.Probability.Discrete.SnellEnvelope
public import MathFinLib.Probability.Discrete.MarkovPathMeasure
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Topology.Separation.CompletelyRegular

/-!
# The binomial price as an expectation over coin-flip paths

`binomialPrice u d r g N S₀` (`Models/Binomial/Model.lean`) is the backward-induction price of the
`N`-step CRR tree, and `Models/Binomial/SnellEnvelope.lean` works on coin-flip paths `ω : ℕ → Bool`
with the spot `spotPath S₀ u d N ω = S₀ · ∏_{i<N} (u if ωᵢ else d)`, without a measure on paths.
Here the paths get one: `coinFlipMeasure q`, the infinite product of Mathlib's
`bernoulliMeasure` on `Bool` (the law of i.i.d. `Bernoulli(q)` flips). With `q = crrUpProb u d r`
the backward recursion is an expectation over whole paths under i.i.d. `Bernoulli(crrUpProb)`
flips (risk-neutral under `BinomialNoArb`, `crrUpProb_mul_up_add`, which is not assumed here):

  `binomialPrice u d r g N S₀ = e^{−rN} · ∫ g(spotPath S₀ u d N ω) d(coinFlipMeasure q)(ω)`.

The cylinder probabilities `q^{#up}(1 − q)^{#down}` are not assumed: they come from
`Measure.infinitePi_pi`, the product-measure formula. The
library's other probabilistic form of the price, `binomialPrice_eq_integral_convPow`
(`Models/Binomial/CRRCharFun.lean`), integrates over the law of the terminal log-return instead.

## Main definitions

* `coinMeasure`: the law of one `Bernoulli(q)` flip on `Bool`.
* `coinFlipMeasure`: the law of i.i.d. `Bernoulli(q)` flips on `ℕ → Bool`, the infinite product of
  `coinMeasure`.
* `flips`: the first `N` flips of a path.
* `binomialExerciseReward`: the discounted exercise payoff along a binomial path.
* `flipFiltration`: the natural filtration of the coin flips, `ℱₙ = σ(ω₀, …, ω_{n−1})`.

## Main results

* `coinFlipMeasure_eq_markovPathMeasure` — the coin-flip measure is the Markov path measure of the
  constant `Bernoulli(q)` kernel (`Probability/Discrete/MarkovPathMeasure`).
* `coinFlipMeasure_cylinder` — the first `n + 1` flips of a path have probability
  `∏_{k ≤ n} Bernoulli(q)(path k)`.
* `integral_comp_flips` — the integral of a function of the first `N` flips is the finite sum
  over the `2^N` flip sequences weighted by their probabilities.
* `binomialPrice_eq_sum` — the backward recursion unrolled into that finite sum.
* `binomialPrice_eq_integral_coinFlipMeasure` — the price as an expectation over paths.
* `measurable_spotPath`, `abs_spotPath_le` — the spot after `k` flips is a measurable, bounded
  function of the path.
* `stronglyMeasurable_flipFiltration_iff` — a real function is `ℱₙ`-strongly measurable for
  `flipFiltration` exactly when it is the library's `PathAdaptedAt n` (it depends only on the
  first `n` flips).
* `martingale_of_oneStep` — a path process adapted to the flips whose node averages
  `q M_{n+1}(…,↑) + (1 − q) M_{n+1}(…,↓) = M_n` close up is a Mathlib `Martingale` under
  `coinFlipMeasure q`; the independence of the flips comes from `iIndepFun_infinitePi`.
* `supermartingale_of_oneStep` — a path process adapted to the flips up to `N` whose node averages
  do not increase before `N`, frozen at `N`, is a Mathlib `Supermartingale` under
  `coinFlipMeasure q`.
* `martingale_discountedSpot`, `martingale_discountedTreeValue` — the discounted CRR spot and
  the discounted tree price are Mathlib martingales under `coinFlipMeasure (crrUpProb …)`.
* `snell_ae_eq_snellEnvelope` — the tree's pathwise Snell envelope `snell` is, almost surely and
  at times `k ≤ N`, the library's Snell envelope `snellEnvelope`
  (`Probability/Discrete/SnellEnvelope.lean`) of the same payoff for the flip filtration under
  `coinFlipMeasure`: `snell` is its explicit form, computed by the node-average conditional
  expectation (`condExp_flipFiltration_succ`).
* `supermartingale_snell` — the pathwise `snell`, frozen at the horizon, is a Mathlib
  `Supermartingale` for `flipFiltration` under `coinFlipMeasure`.
* `snell_le_of_supermartingale` — for `0 < q < 1` and an adapted payoff, `snell` lies, on every path
  and at times `k ≤ N`, below every Mathlib `Supermartingale` for `flipFiltration` that dominates
  the payoff almost surely at the exercise times and at the horizon: an instance of
  `snellEnvelope_le_supermartingale`.
* `bermudanPrice_snell_minimal` — the same for the discounted `bermudanPrice` and the discounted
  payoff, under `BinomialNoArb` and `q = crrUpProb u d r`.
* `bermudanPrice_le_of_supermartingale_dominating`, `bermudanPrice_is_snell_envelope` — under
  `BinomialNoArb`, `bermudanPrice E` is the smallest function of the steps to go and the spot that
  dominates the payoff at the exercise dates and at maturity and is a one-step supermartingale.
* `snellEnvelope_discounted_bermudanPrice` — the Snell envelope of the discounted payoff
  `e^{−rn} g(Sₙ)` is, at every time `k ≤ N` and almost surely, the discounted `bermudanPrice`.

## References

* [J. C. Cox, S. A. Ross and M. Rubinstein, *Option pricing: a simplified
  approach*][CoxRossRubinstein1979]
* [D. Lamberton and B. Lapeyre, *Introduction to Stochastic Calculus Applied to
  Finance*][LambertonLapeyre2008], §2.2
* [S. E. Shreve, *Stochastic Calculus for Finance I: The Binomial Asset Pricing Model*][ShreveSCFI],
  Ch. 4; §2.4

## Tags

coin-flip measure, risk-neutral expectation, Bernoulli product measure, Snell envelope, path space,
binomial filtration, MSC 91G20, MSC 60G42, JEL G13
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

/-- The law of one `Bernoulli(q)` flip on `Bool`: `true` with probability `q`, `false` with
probability `1 − q` (Mathlib's `bernoulliMeasure`). -/
noncomputable def coinMeasure (q : ℝ≥0) (hq : q ≤ 1) : Measure Bool :=
  bernoulliMeasure true false ⟨q, q.2, by exact_mod_cast hq⟩

instance (q : ℝ≥0) (hq : q ≤ 1) : IsProbabilityMeasure (coinMeasure q hq) := by
  unfold coinMeasure bernoulliMeasure
  refine ⟨?_⟩
  simp only [measure_univ]

lemma coinMeasure_singleton (q : ℝ≥0) (hq : q ≤ 1) (b : Bool) :
    coinMeasure q hq {b} = if b then (q : ℝ≥0∞) else 1 - q := by
  cases b
  · rw [coinMeasure, bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton _)
      (by simp) (by simp)]
    rw [← ENNReal.coe_one, ← ENNReal.coe_sub]
    congr 1
    ext
    simp [NNReal.coe_sub hq]
  · rw [coinMeasure, bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton _)
      (by simp) (by simp)]
    rfl

/-- The law of i.i.d. `Bernoulli(q)` coin flips on `ℕ → Bool`: the infinite product of
`Bernoulli(q)` measures. -/
noncomputable def coinFlipMeasure (q : ℝ≥0) (hq : q ≤ 1) : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ ↦ coinMeasure q hq

instance (q : ℝ≥0) (hq : q ≤ 1) : IsProbabilityMeasure (coinFlipMeasure q hq) := by
  unfold coinFlipMeasure
  infer_instance

/-- **Cylinder probabilities of the coin-flip measure.** The event that a path agrees with
`path` up to time `n` has probability `∏_{k ≤ n} Bernoulli(q)(path k)`: the product-measure
formula `infinitePi_pi` on the box `∏_{k ≤ n} {path k}`. -/
theorem coinFlipMeasure_cylinder (q : ℝ≥0) (hq : q ≤ 1) (path : ℕ → Bool) (n : ℕ) :
    coinFlipMeasure q hq (pathCylinder path n)
      = ∏ k ∈ range (n + 1), if path k then (q : ℝ≥0∞) else 1 - q := by
  have : pathCylinder path n = Set.pi (range (n + 1) : Finset ℕ) fun k ↦ {path k} := by
    ext ω
    simp [pathCylinder]
  rw [this, coinFlipMeasure, Measure.infinitePi_pi _ fun _ _ ↦ measurableSet_singleton _]
  exact prod_congr rfl fun k _ ↦ coinMeasure_singleton q hq _

section Martingale

variable {q : ℝ≥0} (hq : q ≤ 1)

/-- The `n`-th flip is independent of the first `n`. -/
lemma indep_flip_flipFiltration (n : ℕ) :
    Indep (MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω n) inferInstance) (flipFiltration n)
      (coinFlipMeasure q hq) :=
  indep_infinitePi_flipFiltration (coinMeasure q hq) n

/-- The expected value of the `n`-th flip indicator is `q`. -/
lemma integral_flip_indicator (n : ℕ) :
    ∫ ω, (if ω n then (1 : ℝ) else 0) ∂coinFlipMeasure q hq = q := by
  have hmap : (coinFlipMeasure q hq).map (fun ω ↦ ω n) = coinMeasure q hq :=
    Measure.infinitePi_map_eval _ n
  have h := integral_map (μ := coinFlipMeasure q hq) (φ := fun ω : ℕ → Bool ↦ ω n)
    (f := fun b : Bool ↦ if b then (1 : ℝ) else 0) (measurable_pi_apply n).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable
  rw [hmap] at h
  refine h.symm.trans ?_
  rw [integral_fintype Integrable.of_finite]
  simp [measureReal_def, coinMeasure_singleton]

end Martingale

lemma flips_preimage_singleton (n : ℕ) (x : Fin (n + 1) → Bool) :
    flips (n + 1) ⁻¹' {x} = pathCylinder (fun k ↦ if h : k < n + 1 then x ⟨k, h⟩ else false) n := by
  ext ω
  simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff, flips, pathCylinder,
    Set.mem_ofPred_eq]
  constructor
  · intro h k hk
    rw [dite_eq_left (Nat.lt_succ_of_le hk)]
    exact h ⟨k, Nat.lt_succ_of_le hk⟩
  · intro h i
    have hi := h i (Nat.le_of_lt_succ i.isLt)
    rwa [dite_eq_left i.isLt] at hi

/-- The probability that the first `N` flips are `x` is `∏ᵢ Bernoulli(q)(xᵢ)`. -/
theorem coinFlipMeasure_flips_preimage (q : ℝ≥0) (hq : q ≤ 1) (N : ℕ) (x : Fin N → Bool) :
    coinFlipMeasure q hq (flips N ⁻¹' {x}) = ∏ i, if x i then (q : ℝ≥0∞) else 1 - q := by
  simpa only [coinFlipMeasure, coinMeasure_singleton] using
    infinitePi_flips_preimage (coinMeasure q hq) N x

/-- **Full support on cylinders.** For `0 < q < 1`, every finite flip sequence has positive
probability. -/
theorem coinFlipMeasure_flips_preimage_pos {q : ℝ≥0} (hq0 : 0 < q) (hq1 : q < 1) (N : ℕ)
    (x : Fin N → Bool) : 0 < coinFlipMeasure q hq1.le (flips N ⁻¹' {x}) := by
  rw [coinFlipMeasure_flips_preimage, pos_iff_ne_zero, Finset.prod_ne_zero_iff]
  intro i _
  split_ifs
  · exact_mod_cast hq0.ne'
  · exact (tsub_pos_iff_lt.2 (by exact_mod_cast hq1)).ne'

/-- **Almost-sure equality of functions of finitely many flips is pointwise equality**, for
`0 < q < 1`: the cylinder through every path has positive probability. -/
theorem PathAdaptedAt.eq_of_ae_eq {q : ℝ≥0} (hq0 : 0 < q) (hq1 : q < 1) {n : ℕ}
    {f g : (ℕ → Bool) → ℝ} (hf : PathAdaptedAt n f) (hg : PathAdaptedAt n g)
    (h : f =ᵐ[coinFlipMeasure q hq1.le] g) (ω : ℕ → Bool) : f ω = g ω := by
  by_contra hne
  refine (coinFlipMeasure_flips_preimage_pos hq0 hq1 n (flips n ω)).ne' ?_
  refine measure_mono_null (fun ω' (hω' : flips n ω' = flips n ω) ↦ ?_) (ae_iff.1 h)
  have hagree : ∀ i, i < n → ω' i = ω i := fun i hi ↦ congrFun hω' ⟨i, hi⟩
  change ¬ f ω' = g ω'
  rw [hf ω' ω hagree, hg ω' ω hagree]
  exact hne

/-- An almost-sure inequality between functions of the first `n` flips holds on every path, for
`0 < q < 1`. -/
private lemma PathAdaptedAt.le_of_ae_le {q : ℝ≥0} (hq0 : 0 < q) (hq1 : q < 1) {n : ℕ}
    {f g : (ℕ → Bool) → ℝ} (hf : PathAdaptedAt n f) (hg : PathAdaptedAt n g)
    (h : f ≤ᵐ[coinFlipMeasure q hq1.le] g) (ω : ℕ → Bool) : f ω ≤ g ω :=
  max_eq_right_iff.1 <| PathAdaptedAt.eq_of_ae_eq (f := fun ω ↦ max (f ω) (g ω)) hq0 hq1
    (fun ω ω' hω ↦ by simp only [hf ω ω' hω, hg ω ω' hω]) hg (h.mono fun _ ↦ max_eq_right) ω

/-- **Integrals of functions of finitely many flips are finite sums.** For any
`F : (Fin N → Bool) → ℝ`, the expectation of `F` of the first `N` flips is the sum over the
`2^N` flip sequences `x` of `F x` weighted by `∏ᵢ Bernoulli(q)(xᵢ)`. -/
theorem integral_comp_flips (q : ℝ≥0) (hq : q ≤ 1) (N : ℕ) (F : (Fin N → Bool) → ℝ) :
    ∫ ω, F (flips N ω) ∂coinFlipMeasure q hq
      = ∑ x, (∏ i, if x i then (q : ℝ) else 1 - q) * F x := by
  have mass (b : Bool) : (coinMeasure q hq).real {b} = if b then (q : ℝ) else 1 - q := by
    cases b <;> simp [measureReal_def, coinMeasure_singleton,
      ENNReal.toReal_sub_of_le (by exact_mod_cast hq : (q : ℝ≥0∞) ≤ 1) ENNReal.one_ne_top]
  simpa only [coinFlipMeasure, mass] using integral_infinitePi_flips (coinMeasure q hq) N F

/-- **The backward recursion unrolled.** For `q = crrUpProb u d r`, the `N`-step binomial
price is `e^{−rN}` times the sum over the `2^N` up/down sequences `x` of
`(∏ᵢ (q if xᵢ else 1 − q)) · g(S · ∏ᵢ (u if xᵢ else d))`. -/
theorem binomialPrice_eq_sum (u d r q : ℝ) (hq : crrUpProb u d r = q) (g : ℝ → ℝ) (N : ℕ)
    (S : ℝ) :
    binomialPrice u d r g N S = Real.exp (-(r * N)) *
      ∑ x : Fin N → Bool, (∏ i, if x i then q else 1 - q) * g (S * ∏ i, if x i then u else d) := by
  induction N generalizing S with
  | zero => simp
  | succ n ih =>
    have hsplit : ∑ x : Fin (n + 1) → Bool,
          (∏ i, if x i then q else 1 - q) * g (S * ∏ i, if x i then u else d)
        = q * ∑ y : Fin n → Bool,
            (∏ i, if y i then q else 1 - q) * g (S * u * ∏ i, if y i then u else d)
          + (1 - q) * ∑ y : Fin n → Bool,
            (∏ i, if y i then q else 1 - q) * g (S * d * ∏ i, if y i then u else d) := by
      rw [← (Fin.consEquiv fun _ : Fin (n + 1) ↦ Bool).sum_comp, Fintype.sum_prod_type,
          Fintype.sum_bool,
        mul_sum, mul_sum]
      simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero,
        Fin.cons_succ, Bool.false_eq_true, ↓reduceIte, mul_assoc]
    rw [binomialPrice_succ, hq, ih, ih, hsplit,
      show -(r * ((n + 1 : ℕ) : ℝ)) = -r + -(r * n) by push_cast; ring, Real.exp_add]
    ring

/-- **The binomial price is an expectation over coin-flip paths.** If the CRR
risk-neutral up-probability `crrUpProb u d r` is `q ∈ [0, 1]`, then for every payoff `g`,
horizon `N` and spot `S₀`,

  `binomialPrice u d r g N S₀ = e^{−rN} · ∫ g(spotPath S₀ u d N ω) d(coinFlipMeasure q)(ω)`,

where `coinFlipMeasure q` is the infinite product measure of i.i.d. `Bernoulli(q)` flips
on `ℕ → Bool`. -/
theorem binomialPrice_eq_integral_coinFlipMeasure (u d r : ℝ) (g : ℝ → ℝ) {q : ℝ≥0}
    (hq : q ≤ 1) (hqcrr : crrUpProb u d r = q) (N : ℕ) (S₀ : ℝ) :
    binomialPrice u d r g N S₀
      = Real.exp (-(r * N)) * ∫ ω, g (spotPath S₀ u d N ω) ∂coinFlipMeasure q hq := by
  have hspot (ω : ℕ → Bool) :
      g (spotPath S₀ u d N ω) = g (S₀ * ∏ i, if flips N ω i then u else d) := by
    rw [spotPath, ← Fin.prod_univ_eq_prod_range]
    rfl
  rw [binomialPrice_eq_sum u d r (q : ℝ) hqcrr g N S₀]
  congr 1
  rw [integral_congr_ae (ae_of_all _ hspot), integral_comp_flips q hq N
    fun x ↦ g (S₀ * ∏ i, if x i then u else d)]

/-- The spot after `k` flips is a measurable function of the path. -/
theorem measurable_spotPath (S₀ u d : ℝ) (k : ℕ) : Measurable (spotPath S₀ u d k) :=
  measurable_const.mul (Finset.measurable_prod _ fun i _ ↦
    (measurable_of_countable fun b : Bool ↦ if b then u else d).comp (measurable_pi_apply i))

/-- The spot after `k` flips is at most `|S₀| · max(|u|, |d|)ᵏ` in absolute value, along every
path. -/
theorem abs_spotPath_le (S₀ u d : ℝ) (k : ℕ) (ω : ℕ → Bool) :
    |spotPath S₀ u d k ω| ≤ |S₀| * max |u| |d| ^ k := by
  rw [spotPath, abs_mul, abs_prod]
  gcongr
  calc ∏ i ∈ range k, |if ω i then u else d| ≤ ∏ _i ∈ range k, max |u| |d| :=
        prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ by split_ifs <;> simp
    _ = max |u| |d| ^ k := by simp

/-- The i.i.d. Bernoulli law is the Markov path law with a constant Bernoulli kernel. -/
theorem coinFlipMeasure_eq_markovPathMeasure (q : ℝ≥0) (hq : q ≤ 1) :
    coinFlipMeasure q hq
      = markovPathMeasure (PMF.bernoulli q hq) fun _ ↦ PMF.bernoulli q hq := by
  have hcoin : coinMeasure q hq = (PMF.bernoulli q hq).toMeasure := by
    refine Measure.ext_of_singleton fun b ↦ ?_
    rw [coinMeasure_singleton, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    cases b <;> simp [PMF.bernoulli_apply, ENNReal.coe_sub]
  rw [coinFlipMeasure, hcoin, infinitePi_eq_markovPathMeasure]

section Martingale

variable {q : ℝ≥0} (hq : q ≤ 1)

/-- **The conditional expectation of a function of `n + 1` flips is its node average.** For `f`
depending only on the first `n + 1` flips, `E[f | ℱₙ](ω) = q f(ω, flip n up) + (1 − q) f(ω, flip n
down)` almost surely, because the next flip is independent of the past
(`indep_flip_flipFiltration`, from `iIndepFun_infinitePi`). -/
theorem condExp_flipFiltration_succ {n : ℕ} {f : (ℕ → Bool) → ℝ} (hf : PathAdaptedAt (n + 1) f) :
    (coinFlipMeasure q hq)[f | flipFiltration n] =ᵐ[coinFlipMeasure q hq]
      fun ω ↦ (q : ℝ) * f (Function.update ω n true) + (1 - q) * f (Function.update ω n false) := by
  simpa [coinFlipMeasure, Fintype.sum_bool, measureReal_def, coinMeasure_singleton,
    ENNReal.toReal_sub_of_le (by exact_mod_cast hq : (q : ℝ≥0∞) ≤ 1) ENNReal.one_ne_top, add_comm]
    using condExp_infinitePi_flipFiltration_succ (coinMeasure q hq) hf

/-- **One-step node averages make a martingale.** A path process `M` adapted to the flips
(`Mₙ` depends only on the first `n` flips) whose node averages close up,
`q Mₙ₊₁(ω, flip n up) + (1 − q) Mₙ₊₁(ω, flip n down) = Mₙ(ω)`, is a Mathlib `Martingale` for
the natural flip filtration under i.i.d. `Bernoulli(q)` flips
(`condExp_flipFiltration_succ`). -/
theorem martingale_of_oneStep {M : ℕ → (ℕ → Bool) → ℝ} (hM : ∀ n, PathAdaptedAt n (M n))
    (hstep : ∀ n ω, (q : ℝ) * M (n + 1) (Function.update ω n true)
      + (1 - q) * M (n + 1) (Function.update ω n false) = M n ω) :
    Martingale M flipFiltration (coinFlipMeasure q hq) :=
  martingale_nat (fun n ↦ stronglyMeasurable_flipFiltration_iff.2 (hM n))
    (fun n ↦ (hM n).integrable (coinFlipMeasure q hq)) fun n ↦
      ((condExp_flipFiltration_succ hq (hM (n + 1))).trans (ae_of_all _ (hstep n))).symm

/-- **One-step node averages make a supermartingale.** Let `Uₙ` depend only on the first `n` flips
for `n ≤ N`, and let its node averages not increase before `N`:
`q Uₙ₊₁(ω, flip n up) + (1 − q) Uₙ₊₁(ω, flip n down) ≤ Uₙ(ω)` for `n < N`. Then `U` frozen at the
horizon, `n ↦ U (min n N)`, is a Mathlib `Supermartingale` for the flip filtration under i.i.d.
`Bernoulli(q)` flips. -/
theorem supermartingale_of_oneStep {N : ℕ} {U : ℕ → (ℕ → Bool) → ℝ}
    (hU : ∀ n ≤ N, PathAdaptedAt n (U n))
    (hstep : ∀ n < N, ∀ ω, (q : ℝ) * U (n + 1) (Function.update ω n true)
      + (1 - q) * U (n + 1) (Function.update ω n false) ≤ U n ω) :
    Supermartingale (fun n ↦ U (min n N)) flipFiltration (coinFlipMeasure q hq) := by
  have had (n : ℕ) : PathAdaptedAt n (U (min n N)) :=
    (hU _ (min_le_right n N)).mono (min_le_left n N)
  refine supermartingale_nat (fun n ↦ stronglyMeasurable_flipFiltration_iff.2 (had n))
    (fun n ↦ (had n).integrable (coinFlipMeasure q hq)) fun n ↦
      (condExp_flipFiltration_succ hq (had (n + 1))).trans_le (ae_of_all _ fun ω ↦ ?_)
  rcases lt_or_ge n N with hn | hn
  · simpa only [min_eq_left hn.le, min_eq_left (Nat.succ_le_of_lt hn)] using hstep n hn ω
  · have hflip (b : Bool) : U N (Function.update ω n b) = U N ω :=
      hU N le_rfl _ _ fun i hi ↦ Function.update_of_ne (by omega) _ _
    simp only [min_eq_right hn, min_eq_right (hn.trans n.le_succ), hflip]
    linarith

/-- **A process adapted to the flips is a martingale exactly when its node averages close up**,
for `0 < q < 1` (every node has positive probability, so the almost-sure identity holds at
every path). The converse of `martingale_of_oneStep`. -/
theorem oneStep_of_martingale (hq0 : 0 < q) (hq1 : q < 1) {M : ℕ → (ℕ → Bool) → ℝ}
    (hM : Martingale M flipFiltration (coinFlipMeasure q hq1.le)) (n : ℕ) (ω : ℕ → Bool) :
    (q : ℝ) * M (n + 1) (Function.update ω n true)
      + (1 - q) * M (n + 1) (Function.update ω n false) = M n ω := by
  have hn1 : PathAdaptedAt (n + 1) (M (n + 1)) :=
    stronglyMeasurable_flipFiltration_iff.1 (hM.stronglyAdapted (n + 1))
  have hn : PathAdaptedAt n (M n) := stronglyMeasurable_flipFiltration_iff.1 (hM.stronglyAdapted n)
  have hae := (condExp_flipFiltration_succ hq1.le hn1).symm.trans
    (hM.2 n (n + 1) n.le_succ)
  refine PathAdaptedAt.eq_of_ae_eq hq0 hq1 (fun ω ω' h ↦ ?_) hn hae ω
  have h1 := hn1.fixFlip true ω ω' h
  have h2 := hn1.fixFlip false ω ω' h
  simp only at h1 h2
  rw [h1, h2]

end Martingale

/-- **The discounted CRR spot is a martingale** under i.i.d. `Bernoulli(crrUpProb)` flips,
for the natural flip filtration: the Mathlib `Martingale` form of `discountedSpot_step`. -/
theorem martingale_discountedSpot {u d r : ℝ} (h : BinomialNoArb u d r) (S₀ : ℝ) {q : ℝ≥0}
    (hq : q ≤ 1) (hqcrr : crrUpProb u d r = q) :
    Martingale (discountedSpot S₀ u d r) flipFiltration (coinFlipMeasure q hq) :=
  martingale_of_oneStep hq (pathAdaptedAt_discountedSpot S₀ u d r) fun n ω ↦ by
    simpa [hqcrr] using discountedSpot_step h S₀ n ω

/-- **The discounted tree price of a European claim is a martingale** under i.i.d.
`Bernoulli(crrUpProb)` flips: the Mathlib `Martingale` form of `discountedTreeValue_step`. -/
theorem martingale_discountedTreeValue (u d r : ℝ) (g : ℝ → ℝ) (N : ℕ) (S₀ : ℝ) {q : ℝ≥0}
    (hq : q ≤ 1) (hqcrr : crrUpProb u d r = q) :
    Martingale (discountedTreeValue u d r g N S₀) flipFiltration (coinFlipMeasure q hq) :=
  martingale_of_oneStep hq (pathAdaptedAt_discountedTreeValue u d r g N S₀) fun n ω ↦ by
    simpa [hqcrr] using discountedTreeValue_step u d r g N S₀ n ω

section Snell

variable {q : ℝ≥0} (hq : q ≤ 1) {E : Set ℕ} {Z : ℕ → (ℕ → Bool) → ℝ}

/-- **The pathwise Snell envelope is the Snell envelope, with `j` steps left from time `k`.** For a
payoff process adapted to the flips, `snellAux E q Z j k` agrees almost surely under
`coinFlipMeasure q` with `snellEnvelopeAux` for the flip filtration, whose exercise times are those
`i` with `N - i ∈ E` (`N = k + j` the horizon): the conditional expectation of the recursion is the
node average (`condExp_flipFiltration_succ`). -/
theorem snellAux_ae_eq_snellEnvelopeAux (hZ : ∀ n, PathAdaptedAt n (Z n)) (N : ℕ) :
    ∀ j k, k + j = N → snellAux E (q : ℝ) Z j k =ᵐ[coinFlipMeasure q hq]
      snellEnvelopeAux (coinFlipMeasure q hq) flipFiltration {i | N - i ∈ E} Z j k := by
  intro j
  induction j with
  | zero => exact fun k _ ↦ Filter.EventuallyEq.rfl
  | succ j ih =>
    intro k hk
    have hnode := condExp_flipFiltration_succ hq
      (pathAdaptedAt_snellAux (E := E) (q := (q : ℝ)) hZ j (k + 1))
    have hcongr := condExp_congr_ae (m := flipFiltration k) (ih (k + 1) (by omega)).symm
    have hkX : k ∈ {i | N - i ∈ E} ↔ j + 1 ∈ E := by
      change N - k ∈ E ↔ _
      rw [show N - k = j + 1 by omega]
    by_cases hj : j + 1 ∈ E
    · filter_upwards [hnode, hcongr] with ω h1 h2
      rw [snellAux_succ_of_mem hj, snellEnvelopeAux_succ_of_mem (hkX.2 hj)]
      beta_reduce
      rw [h2, h1]
    · filter_upwards [hnode, hcongr] with ω h1 h2
      rw [snellAux_succ_of_notMem hj, snellEnvelopeAux_succ_of_notMem (mt hkX.1 hj), h2, h1]

/-- **The tree's Snell envelope is an instance of the library's.** For a payoff process adapted to
the flips, `snell E q Z N k` is, almost surely under `coinFlipMeasure q` and for `k ≤ N`, the Snell
envelope `snellEnvelope` of `Z` for the flip filtration with horizon `N`, exercisable at the times
`i` with `N - i ∈ E` (`E` counts the steps still to go). `snell` is its explicit form: the
conditional expectations are node averages. -/
theorem snell_ae_eq_snellEnvelope (hZ : ∀ n, PathAdaptedAt n (Z n)) {N k : ℕ} (hk : k ≤ N) :
    snell E (q : ℝ) Z N k =ᵐ[coinFlipMeasure q hq]
      snellEnvelope (coinFlipMeasure q hq) flipFiltration {i | N - i ∈ E} Z N k := by
  rw [snellEnvelope, min_eq_left hk]
  exact snellAux_ae_eq_snellEnvelopeAux hq hZ N (N - k) k (by omega)

/-- **The tree's Snell envelope is a Mathlib supermartingale.** For a payoff process adapted to the
flips, `k ↦ snell E q Z N (min k N)`, the pathwise envelope frozen at the horizon `N`, is a
`Supermartingale` for `flipFiltration` under `coinFlipMeasure q`: it is almost surely the library's
`snellEnvelope` at every time (`snell_ae_eq_snellEnvelope`), which is one
(`snellEnvelope_supermartingale`), and it is adapted and integrable because it depends only on the
first `k` flips. Past `N` the pathwise `snell` is the payoff again, so the freezing is needed. -/
theorem supermartingale_snell (hZ : ∀ n, PathAdaptedAt n (Z n)) (N : ℕ) :
    Supermartingale (fun k ↦ snell E (q : ℝ) Z N (min k N)) flipFiltration
      (coinFlipMeasure q hq) := by
  have hZ' : ∀ i, Integrable (Z i) (coinFlipMeasure q hq) :=
    fun i ↦ (hZ i).integrable (coinFlipMeasure q hq)
  have key (k : ℕ) : snell E (q : ℝ) Z N (min k N) =ᵐ[coinFlipMeasure q hq]
      snellEnvelope (coinFlipMeasure q hq) flipFiltration {i | N - i ∈ E} Z N k := by
    rcases le_total k N with hk | hk
    · rw [min_eq_left hk]
      exact snell_ae_eq_snellEnvelope hq hZ hk
    · rw [min_eq_right hk, snellEnvelope_after_horizon hk]
      simpa only [snellEnvelope_after_horizon le_rfl] using
        snell_ae_eq_snellEnvelope hq (E := E) hZ le_rfl
  have hsuper := snellEnvelope_supermartingale (P := coinFlipMeasure q hq)
    (𝓕 := flipFiltration) (X := {i | N - i ∈ E})
    (fun n ↦ (stronglyMeasurable_flipFiltration_iff.2 (hZ n)).measurable) hZ' N
  refine ⟨fun k ↦ stronglyMeasurable_flipFiltration_iff.2 ?_, fun i j hij ↦ ?_, fun k ↦ ?_⟩
  · exact (pathAdaptedAt_snellAux (E := E) (q := (q : ℝ)) hZ (N - min k N) (min k N)).mono
      (min_le_left k N)
  · exact (condExp_congr_ae (key j)).trans_le ((hsuper.2.1 i j hij).trans_eq (key i).symm)
  · exact (hsuper.integrable k).congr (key k).symm

/-- **Minimality of the tree's Snell envelope.** Let `0 < q < 1` and let `Z` be adapted to the
flips. A Mathlib `Supermartingale` `U` for `flipFiltration` under `coinFlipMeasure q` that dominates
`Z` almost surely at the horizon `N` and at the exercise times `k ≤ N` (those with `N - k ∈ E`)
dominates `snell E q Z N k` at every `k ≤ N` and on **every** path. It is
`snellEnvelope_le_supermartingale` for the flip filtration. The bound holds at every path because
both sides depend on the first `k` flips only, and every node has positive probability. -/
theorem snell_le_of_supermartingale (hq0 : 0 < q) (hq1 : q < 1)
    (hZ : ∀ n, PathAdaptedAt n (Z n)) {N : ℕ} {U : ℕ → (ℕ → Bool) → ℝ}
    (hU : Supermartingale U flipFiltration (coinFlipMeasure q hq1.le))
    (hdom : ∀ k ≤ N, (N - k = 0 ∨ N - k ∈ E) → Z k ≤ᵐ[coinFlipMeasure q hq1.le] U k)
    {k : ℕ} (hk : k ≤ N) (ω : ℕ → Bool) : snell E (q : ℝ) Z N k ω ≤ U k ω :=
  PathAdaptedAt.le_of_ae_le hq0 hq1 (pathAdaptedAt_snellAux hZ (N - k) k)
    (stronglyMeasurable_flipFiltration_iff.1 (hU.stronglyAdapted k))
    ((snell_ae_eq_snellEnvelope hq1.le hZ hk).trans_le <|
      snellEnvelope_le_supermartingale hU (fun n ↦ (hZ n).integrable (coinFlipMeasure q hq1.le))
        (fun j hj h ↦ hdom j hj (h.symm.imp_left fun h ↦ by omega)) hk) ω

/-- The payoff from exercise at a tree date, in initial money-market units. -/
noncomputable def binomialExerciseReward (S₀ u d r : ℝ) (g : ℝ → ℝ)
    (n : ℕ) (ω : ℕ → Bool) : ℝ := Real.exp (-r * n) * g (spotPath S₀ u d n ω)

/-- The discounted exercise reward at a tree date depends only on the observed flips. -/
theorem binomialExerciseReward_pathAdaptedAt (S₀ u d r : ℝ) (g : ℝ → ℝ) (n : ℕ) :
    PathAdaptedAt n (binomialExerciseReward S₀ u d r g n) := by
  intro ω ω' h
  simp only [binomialExerciseReward, pathAdaptedAt_spotPath S₀ u d n ω ω' h]

/-- **The Bermudan price is the Snell envelope of the discounted payoff.** Under i.i.d.
`Bernoulli(crrUpProb u d r)` flips, the Snell envelope (`snellEnvelope`) of the discounted
payoff `e^{−rn} g(Sₙ)` for the flip filtration, exercisable at the times `i` with `N - i ∈ E`, is
at time `k ≤ N` the discounted `bermudanPrice E` with `N - k` steps to go at the spot `S_k`. -/
theorem snellEnvelope_discounted_bermudanPrice (u d r : ℝ) (g : ℝ → ℝ) (S₀ : ℝ)
    (hqcrr : crrUpProb u d r = q) {N k : ℕ} (hk : k ≤ N) :
    snellEnvelope (coinFlipMeasure q hq) flipFiltration {i | N - i ∈ E}
        (fun n ω ↦ Real.exp (-r * n) * g (spotPath S₀ u d n ω)) N k
      =ᵐ[coinFlipMeasure q hq] fun ω ↦
        Real.exp (-r * k) * bermudanPrice E u d r g (N - k) (spotPath S₀ u d k ω) := by
  refine (snell_ae_eq_snellEnvelope hq (E := E) (binomialExerciseReward_pathAdaptedAt S₀ u d r g)
    hk).symm.trans (ae_of_all _ fun ω ↦ ?_)
  rw [snell, ← hqcrr]
  exact snellAux_eq_discounted_bermudanPrice E u d r g S₀ (N - k) k ω

/-- **Snell minimality at the price.** Under `BinomialNoArb` and `q = crrUpProb u d r`, a Mathlib
`Supermartingale` `U` for `flipFiltration` under `coinFlipMeasure q` that dominates the discounted
payoff `e^{−rk} g(S_k)` almost surely at the horizon `N` and at the exercise times `k ≤ N` (those
with `N - k ∈ E`) dominates the discounted price `e^{−rk} · bermudanPrice E` with `N - k` steps to
go, at every `k ≤ N` and on every path. It is `snell_le_of_supermartingale` for the discounted
payoff. -/
theorem bermudanPrice_snell_minimal (E : Set ℕ) (u d r : ℝ) (g : ℝ → ℝ) (S₀ : ℝ)
    (hna : BinomialNoArb u d r) (hqcrr : crrUpProb u d r = q) {N : ℕ}
    {U : ℕ → (ℕ → Bool) → ℝ} (hU : Supermartingale U flipFiltration (coinFlipMeasure q hq))
    (hU_ge : ∀ k ≤ N, (N - k = 0 ∨ N - k ∈ E) →
      (fun ω ↦ Real.exp (-r * k) * g (spotPath S₀ u d k ω)) ≤ᵐ[coinFlipMeasure q hq] U k)
    {k : ℕ} (hk : k ≤ N) (ω : ℕ → Bool) :
    Real.exp (-r * k) * bermudanPrice E u d r g (N - k) (spotPath S₀ u d k ω) ≤ U k ω := by
  obtain ⟨hq0, hq1⟩ := hqcrr ▸ crrUpProb_mem_Ioo hna
  rw [← snellAux_eq_discounted_bermudanPrice, hqcrr]
  exact snell_le_of_supermartingale (by exact_mod_cast hq0) (by exact_mod_cast hq1)
    (binomialExerciseReward_pathAdaptedAt S₀ u d r g) hU hU_ge hk ω

/-- **Snell envelope upper bound (Markov form).** Under `BinomialNoArb`, any function
`V : ℕ → ℝ → ℝ` that dominates the payoff at maturity and at the exercise dates (`hV_g`) and
satisfies the one-step supermartingale condition (`hV_super`) is bounded below by `bermudanPrice E`
at every step and spot. It is `bermudanPrice_snell_minimal` at time `0` for the discounted process
`U_k(ω) = e^{−rk}·V_{n−k}(S_k(ω))` along the spot path from `S`, frozen at the horizon `n`, which is
a supermartingale by `supermartingale_of_oneStep`: its node average is `hV_super`
(`crrUpProb_average_discounted`). -/
theorem bermudanPrice_le_of_supermartingale_dominating
    {u d r : ℝ} (h : BinomialNoArb u d r) (E : Set ℕ) (g : ℝ → ℝ) (V : ℕ → ℝ → ℝ)
    (hV_g : ∀ n, (n = 0 ∨ n ∈ E) → ∀ S, g S ≤ V n S)
    (hV_super : ∀ n S,
      binomialOptionPriceOnePeriod u d r (V n (S * u)) (V n (S * d)) ≤
        V (n + 1) S) :
    ∀ n S, bermudanPrice E u d r g n S ≤ V n S := by
  intro n S
  obtain ⟨hq0, hq1⟩ := crrUpProb_mem_Ioo h
  obtain ⟨p, hp⟩ : ∃ p : ℝ≥0, crrUpProb u d r = p := ⟨⟨_, hq0.le⟩, rfl⟩
  have hp1 : p ≤ 1 := by exact_mod_cast hp ▸ hq1.le
  have hU := supermartingale_of_oneStep hp1 (N := n)
    (U := fun k ω ↦ Real.exp (-r * k) * V (n - k) (spotPath S u d k ω))
    (fun k _ ω ω' hω ↦ by simp only [pathAdaptedAt_spotPath S u d k ω ω' hω])
    fun k hk ω ↦ by
      rw [← hp, spotPath_update_succ_true, spotPath_update_succ_false,
        crrUpProb_average_discounted, show n - k = (n - (k + 1)) + 1 by omega]
      exact mul_le_mul_of_nonneg_left (hV_super _ _) (Real.exp_pos _).le
  have key := bermudanPrice_snell_minimal hp1 E u d r g S h hp hU
    (fun k hk hkE ↦ ae_of_all _ fun ω ↦ by
      simpa only [min_eq_left hk] using
        mul_le_mul_of_nonneg_left (hV_g _ hkE _) (Real.exp_pos _).le)
    n.zero_le fun _ ↦ true
  simpa [spotPath] using key

/-- **Snell envelope theorem (packaged form)**: under `BinomialNoArb`, `bermudanPrice E u d r g` is
the smallest function `V : ℕ → ℝ → ℝ` that simultaneously dominates the
payoff at maturity and at the exercise dates and satisfies the one-step supermartingale
property.

The statement makes the universal characterization visible: for *any* V
satisfying the two properties, `bermudanPrice E ≤ V`. -/
theorem bermudanPrice_is_snell_envelope
    {u d r : ℝ} (h : BinomialNoArb u d r) (E : Set ℕ) (g : ℝ → ℝ) :
    (∀ n, (n = 0 ∨ n ∈ E) → ∀ S, g S ≤ bermudanPrice E u d r g n S) ∧
    (∀ n S,
      binomialOptionPriceOnePeriod u d r
        (bermudanPrice E u d r g n (S * u)) (bermudanPrice E u d r g n (S * d)) ≤
      bermudanPrice E u d r g (n + 1) S) ∧
    (∀ (V : ℕ → ℝ → ℝ),
      (∀ n, (n = 0 ∨ n ∈ E) → ∀ S, g S ≤ V n S) →
      (∀ n S,
        binomialOptionPriceOnePeriod u d r (V n (S * u)) (V n (S * d)) ≤
          V (n + 1) S) →
      ∀ n S, bermudanPrice E u d r g n S ≤ V n S) :=
  ⟨fun _ hn S ↦ le_bermudanPrice hn u d r g S,
   bermudanPrice_supermartingale E u d r g,
   bermudanPrice_le_of_supermartingale_dominating h E g⟩

end Snell

end MathFinLib
