/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Pricing.DiscreteMarket
public import MathFinLib.Probability.Analysis.IndepFreezing
public import MathFinLib.Probability.Brownian.BrownianMartingale
public import MathFinLib.Probability.Gaussian.GaussianPartialMoments
public import MathFinLib.Probability.Gaussian.TiltedNormalSequence
public import Mathlib.Analysis.SpecificLimits.ArithmeticGeometric

/-!
# The GJR-GARCH model and its locally risk-neutral measure

In the GARCH model of Glosten, Jagannathan and Runkle (GJR-GARCH) a negative shock can raise the
next variance more than a positive one of the same size. Under the physical measure `P` the shocks
`ε₁, ε₂, …` are independent standard normal variables and

  `ln (S_{t+1} / S_t) = r + λ √h_{t+1} − h_{t+1} / 2 + √h_{t+1} ε_{t+1}` for `t ≥ 0`,
  `h_{t+1} = β₀ + h_t [β₁ + β₂ ε_t² + β₃ max(0, −ε_t)²]` for `t ≥ 1`,

with a rate `r` per period, a unit risk premium `λ` and an initial variance `h₁`. For a horizon of
`n` periods this file constructs a probability measure `Q`, equivalent to `P`, under which the
`ε_t + λ` are independent and the first `n` of them are standard normal. In the shocks
`ϵ_t = ε_t + λ` the premium disappears from the return and moves into the variance:

  `ln (S_{t+1} / S_t) = r − h_{t+1} / 2 + √h_{t+1} ϵ_{t+1}`,
  `h_{t+1} = β₀ + h_t [β₁ + β₂ (ϵ_t − λ)² + β₃ max(0, −ϵ_t + λ)²]`.

The discounted price is a `Q`-martingale up to `n`, so `Q` is a pricing measure of the market whose
one asset is the discounted price, held constant between integer dates. This is Duan's locally
risk-neutral measure for the model. `Q` depends on the horizon, and equivalence is claimed on a
finite horizon only.

Under `Q` the mean variance follows `𝔼[h_{t+1}] = β₀ + φ 𝔼[h_t]` for `1 ≤ t ≤ n`, with
`φ = β₁ + (β₂ + β₃ N(λ)) (1 + λ²) + β₃ λ n(λ)`, where `N` and `n` are the standard normal
distribution function and density. When `φ < 1` the mean of `h_{n+1}` under the measure of the
horizon `n` converges to `β₀ / (1 − φ)` as `n → ∞`. Under `P` the factor is the value
of `φ` at `λ = 0`, which is `β₁ + β₂ + β₃ / 2`.

**Indexing.** Sequences start at `0`. The shock `ε t` is the source's `ε_{t+1}`, `condVariance e t`
is its `h_{t+1}`, and `price` keeps its index. The information at date `t` is that of the first `t`
shocks (`incrementFiltration`), so the variance of the next return is known.

`Q` is `P` tilted by `exp (−λ (ε₁ + ⋯ + ε_n))`, the change of measure of
`Probability/Gaussian/TiltedNormalSequence.lean`.
The martingale property is the freezing lemma (`condExp_comp_prodMk_of_indep`) with the known
variance held fixed.

## Main definitions

* `GJRGarch`: the parameters `β₀, β₁, β₂, β₃` and `h₁`, all nonnegative.
* `GJRGarch.varianceFactor`: the factor by which a shock multiplies the variance.
* `GJRGarch.condVariance`, `GJRGarch.price`: the variance and the price along a sequence of shocks.
* `GJRGarch.discountedPrice`: the price in units of the bank account.
* `GJRGarch.pricingMeasure`: the locally risk-neutral measure for a horizon.
* `GJRGarch.persistence`: the factor `φ` as a function of `λ`.

## Main results

* `GJRGarch.isEquivProbMeasure_pricingMeasure`, `GJRGarch.iIndepFun_pricingMeasure`,
  `GJRGarch.hasLaw_pricingMeasure`: `Q` is equivalent to `P`, the `ε_t + λ` are `Q`-independent, and
  up to the horizon they are standard normal.
* `GJRGarch.condVariance_nonneg`, `GJRGarch.price_pos`: the variance is nonnegative, and the price
  positive if it starts so.
* `GJRGarch.isEMM_pricingMeasure`, `GJRGarch.isPricingMeasure_pricingMeasure`: the discounted price
  is a `Q`-martingale up to the horizon, and `Q` is a pricing measure of the market of that one
  asset.
* `GJRGarch.integral_varianceFactor`: the mean of the factor that multiplies `h_t` is `φ`, which is
  nonnegative (`GJRGarch.persistence_nonneg`).
* `GJRGarch.persistence_zero_lt`: a positive premium raises the persistence when `β₂ + β₃ > 0`.
* `GJRGarch.integrable_condVariance`, `GJRGarch.integral_condVariance`: up to the horizon the
  variance is `Q`-integrable, with its mean in closed form.
* `GJRGarch.integral_condVariance_succ`, `GJRGarch.tendsto_integral_condVariance`: the recursion of
  the mean variance under `Q`, and its limit when `φ < 1`.
* `GJRGarch.tendsto_integral_condVariance_physical`: the limit under `P`, which is the case `λ = 0`
  (`GJRGarch.persistence_zero`, `GJRGarch.pricingMeasure_zero`).

## References

* [Duan, Gauthier, Simonato and Sasseville, *Approximating the GJR-GARCH and EGARCH option pricing
  models analytically*][DuanGauthierSimonatoSasseville2006], §2.1, equations (1a), (1b), (2a), (2b)
  and the stationarity conditions after them, read in the journal's revised proof. The authors take
  `β₀ > 0`; the results here need `β₀ ≥ 0`. Their weak stationarity is not treated, only the mean of
  the variance.
* [Glosten, Jagannathan and Runkle, *On the relation between the expected value and the volatility
  of the nominal excess return on stocks*][GlostenJagannathanRunkle1993], for the variance
  recursion, and [Duan, *The GARCH option pricing model*][Duan1995], for the pricing measure, both
  as cited in the paper above.

## Tags

GJR-GARCH, asymmetric GARCH, leverage effect, locally risk-neutral valuation, option pricing,
equivalent martingale measure, MSC 91G20, MSC 60G42, JEL C22, JEL G13
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology

namespace MathFinLib

/-- **The parameters of a GJR-GARCH variance**: the coefficients of
`h_{t+1} = β₀ + h_t [β₁ + β₂ ε_t² + β₃ max(0, −ε_t)²]` and the first variance `h₁`. They are
nonnegative, which keeps every variance nonnegative (`GJRGarch.condVariance_nonneg`). -/
structure GJRGarch where
  /-- The constant term. -/
  β₀ : ℝ
  /-- The weight of the previous variance. -/
  β₁ : ℝ
  /-- The weight of the squared shock. -/
  β₂ : ℝ
  /-- The additional weight of a negative shock, the leverage effect. -/
  β₃ : ℝ
  /-- The variance of the first period. -/
  h₁ : ℝ
  β₀_nonneg : 0 ≤ β₀
  β₁_nonneg : 0 ≤ β₁
  β₂_nonneg : 0 ≤ β₂
  β₃_nonneg : 0 ≤ β₃
  h₁_nonneg : 0 ≤ h₁

namespace GJRGarch

variable (m : GJRGarch) {S₀ r lam : ℝ}

/-- The factor `β₁ + β₂ x² + β₃ max(0, −x)²` by which a shock `x` multiplies the variance. -/
def varianceFactor (x : ℝ) : ℝ := m.β₁ + m.β₂ * x ^ 2 + m.β₃ * max 0 (-x) ^ 2

/-- **The GJR-GARCH variance** along a sequence of shocks `e`: `condVariance e 0 = h₁`, and
`condVariance e (t + 1) = β₀ + condVariance e t * (β₁ + β₂ e_t² + β₃ max(0, −e_t)²)`. The value
at `t` is the variance of the return over the period from `t` to `t + 1`. -/
def condVariance (e : ℕ → ℝ) : ℕ → ℝ
  | 0 => m.h₁
  | t + 1 => m.β₀ + condVariance e t * m.varianceFactor (e t)

/-- **The price** along a sequence of shocks `e`, from `S₀`: over the period from `t` to `t + 1`,
whose variance is `h = condVariance e t`, the log return is `r + λ √h − h / 2 + √h e_t`. -/
noncomputable def price (S₀ r lam : ℝ) (e : ℕ → ℝ) : ℕ → ℝ
  | 0 => S₀
  | t + 1 => price S₀ r lam e t *
      Real.exp (r + lam * √(m.condVariance e t) - m.condVariance e t / 2 +
        √(m.condVariance e t) * e t)

/-- **The persistence of the mean variance**
`φ(λ) = β₁ + (β₂ + β₃ N(λ)) (1 + λ²) + β₃ λ n(λ)`, with `N` and `n` the standard normal distribution
function and density. It is the mean of the variance factor at `Z − λ` for a standard normal `Z`
(`integral_varianceFactor`). -/
noncomputable def persistence (lam : ℝ) : ℝ :=
  m.β₁ + (m.β₂ + m.β₃ * Phi lam) * (1 + lam ^ 2) + m.β₃ * lam * gaussianPDFReal 0 1 lam

/-- The variance factor is nonnegative. -/
theorem varianceFactor_nonneg (x : ℝ) : 0 ≤ m.varianceFactor x := by
  have := m.β₁_nonneg
  have := m.β₂_nonneg
  have := m.β₃_nonneg
  unfold varianceFactor
  positivity

/-- The variance is nonnegative at every date, for every sequence of shocks. -/
theorem condVariance_nonneg (e : ℕ → ℝ) : ∀ t, 0 ≤ m.condVariance e t
  | 0 => m.h₁_nonneg
  | _ + 1 => add_nonneg m.β₀_nonneg
      (mul_nonneg (condVariance_nonneg e _) (m.varianceFactor_nonneg _))

/-- From a positive initial price the price stays positive. -/
theorem price_pos (hS : 0 < S₀) (e : ℕ → ℝ) (t : ℕ) : 0 < m.price S₀ r lam e t := by
  induction t with
  | zero => exact hS
  | succ t ih => exact mul_pos ih (Real.exp_pos _)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ε : ℕ → Ω → ℝ}

/-- **The locally risk-neutral measure for a horizon of `n` periods**: `P` with a density
proportional to `exp (−λ (ε₀ + ⋯ + ε_{n−1}))`. For measurable shocks that are
independent and standard normal under a probability measure `P` it is a probability measure
equivalent to `P` (`isEquivProbMeasure_pricingMeasure`). When the exponential is not integrable it
is the zero measure. -/
noncomputable def pricingMeasure (P : Measure Ω) (ε : ℕ → Ω → ℝ) (lam : ℝ) (n : ℕ) : Measure Ω :=
  P.tilted fun ω ↦ -lam * ∑ i ∈ range n, ε i ω

section Filtration

variable (hε : ∀ t, Measurable (ε t))

private theorem measurable_condVariance (t : ℕ) :
    Measurable[incrementFiltration ε hε t] fun ω ↦ m.condVariance (ε · ω) t := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    have h1 := ih.mono ((incrementFiltration ε hε).mono t.le_succ) le_rfl
    have h2 := measurable_incrementFiltration hε t.lt_succ_self
    simp only [condVariance, varianceFactor]
    fun_prop

private theorem measurable_price (t : ℕ) :
    Measurable[incrementFiltration ε hε t] fun ω ↦ m.price S₀ r lam (ε · ω) t := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    have h0 := ih.mono ((incrementFiltration ε hε).mono t.le_succ) le_rfl
    have h1 := (m.measurable_condVariance hε t).mono
      ((incrementFiltration ε hε).mono t.le_succ) le_rfl
    have h2 := measurable_incrementFiltration hε t.lt_succ_self
    simp only [price]
    fun_prop

end Filtration

/-! ### The shocks under the pricing measure -/

section Measure

variable [IsProbabilityMeasure P] (hε : ∀ t, Measurable (ε t)) (hind : iIndepFun ε P)
  (hlaw : ∀ t, HasLaw (ε t) (gaussianReal 0 1) P)
include hε hind hlaw

/-- **The locally risk-neutral measure is equivalent to `P`**, for measurable shocks that are
independent and standard normal under the probability measure `P`, on each finite horizon `n`. -/
theorem isEquivProbMeasure_pricingMeasure (n : ℕ) :
    IsEquivProbMeasure P (pricingMeasure P ε lam n) :=
  isEquivProbMeasure_tilted_sum_gaussian hε hind hlaw n

/-- **The shifted shocks are independent under the pricing measure.** Let the measurable shocks
`ε t` be independent and standard normal under the probability measure `P`. Then the `ε t + λ`, for
all `t`, are independent under the locally risk-neutral measure of every horizon. -/
theorem iIndepFun_pricingMeasure (n : ℕ) :
    iIndepFun (fun t ω ↦ ε t ω + lam) (pricingMeasure P ε lam n) :=
  iIndepFun_add_tilted_sum_gaussian hε hind hlaw n

/-- **The shifted shocks are standard normal under the pricing measure up to the horizon.** Let the
measurable shocks `ε t` be independent and standard normal under the probability measure `P`. For
`t < n` the shock `ε t + λ` is standard normal under the locally risk-neutral measure of the
horizon `n`. -/
theorem hasLaw_pricingMeasure {n t : ℕ} (h : t < n) :
    HasLaw (fun ω ↦ ε t ω + lam) (gaussianReal 0 1) (pricingMeasure P ε lam n) :=
  hasLaw_add_tilted_sum_gaussian hε hind hlaw h

end Measure

/-! ### The discounted price is a martingale -/

/-- The discounted price `e^{−rt} S_t` along random shocks `ε`. -/
noncomputable def discountedPrice (S₀ r lam : ℝ) (ε : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  Real.exp (-r * t) * m.price S₀ r lam (ε · ω) t

/-- Over one period the discounted price is multiplied by `exp (√h (ε t + λ) − (√h)² / 2)`, with `h`
the variance of the period. -/
theorem discountedPrice_succ (t : ℕ) (ω : Ω) :
    m.discountedPrice S₀ r lam ε (t + 1) ω = m.discountedPrice S₀ r lam ε t ω *
      Real.exp (√(m.condVariance (ε · ω) t) * (ε t ω + lam) -
        √(m.condVariance (ε · ω) t) ^ 2 / 2) := by
  rw [discountedPrice, discountedPrice, price, Real.sq_sqrt (m.condVariance_nonneg _ t),
    mul_left_comm, ← Real.exp_add, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
  congr 2
  push_cast
  ring

/-- For measurable shocks the discounted price at `t` is known from the first `t` of them. -/
theorem stronglyMeasurable_discountedPrice (hε : ∀ t, Measurable (ε t)) (t : ℕ) :
    StronglyMeasurable[incrementFiltration ε hε t] (m.discountedPrice S₀ r lam ε t) :=
  ((m.measurable_price hε t).const_mul _).stronglyMeasurable

/-- One step of the martingale: if the shock `ε t` is independent of the past and `ε t + λ` is
standard normal, the integrability of the discounted price passes from `t` to `t + 1`, and the
conditional mean of the later price is the earlier one. -/
private theorem discountedPrice_step {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hε : ∀ t, Measurable (ε t)) {t : ℕ}
    (hind : Indep (MeasurableSpace.comap (ε t) inferInstance) (incrementFiltration ε hε t) μ)
    (hlaw : HasLaw (fun ω ↦ ε t ω + lam) (gaussianReal 0 1) μ)
    (hint : Integrable (m.discountedPrice S₀ r lam ε t) μ) :
    Integrable (m.discountedPrice S₀ r lam ε (t + 1)) μ ∧
      m.discountedPrice S₀ r lam ε t =ᵐ[μ]
        μ[m.discountedPrice S₀ r lam ε (t + 1) | incrementFiltration ε hε t] := by
  let X : Ω → ℝ × ℝ := fun ω ↦ (m.discountedPrice S₀ r lam ε t ω, √(m.condVariance (ε · ω) t))
  let g : (ℝ × ℝ) × ℝ → ℝ := fun p ↦ p.1.1 * Real.exp (p.1.2 * p.2 - p.1.2 ^ 2 / 2)
  have hg : Measurable g := by fun_prop
  have hX : Measurable[incrementFiltration ε hε t] X :=
    (m.stronglyMeasurable_discountedPrice hε t).measurable.prodMk
      (m.measurable_condVariance hε t).sqrt
  have hX' : Measurable X := hX.mono ((incrementFiltration ε hε).le t) le_rfl
  have hYi : Indep (MeasurableSpace.comap (fun ω ↦ ε t ω + lam) inferInstance)
      (incrementFiltration ε hε t) μ :=
    indep_of_indep_of_le_left hind
      ((comap_measurable (ε t)).add_const lam).comap_le
  have hone (s : ℝ) : ∫ y, Real.exp (s * y - s ^ 2 / 2) ∂gaussianReal 0 1 = 1 :=
    integral_exp_mul_sub_sq_div_two_stdNormal HasLaw.id s
  have hexp (s : ℝ) : Integrable (fun y ↦ Real.exp (s * y - s ^ 2 / 2)) (gaussianReal 0 1) :=
    .of_integral_ne_zero (by rw [hone]; exact one_ne_zero)
  have hgi : Integrable (fun ω ↦ g (X ω, ε t ω + lam)) μ := by
    rw [integrable_comp_prodMk_iff_of_indepFun
      ((IndepFun_iff_Indep _ _ _).2 (indep_of_indep_of_le_right hYi hX.comap_le).symm)
      ⟨hX'.aemeasurable, rfl⟩ hlaw hg.aestronglyMeasurable,
      integrable_prod_iff hg.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun p ↦ (hexp p.2).const_mul p.1, ?_⟩
    simp only [g, norm_mul, Real.norm_eq_abs, Real.abs_exp, integral_const_mul, hone, mul_one]
    exact (integrable_map_measure (by fun_prop) hX'.aemeasurable).2 hint.abs
  have hsucc : m.discountedPrice S₀ r lam ε (t + 1) = fun ω ↦ g (X ω, ε t ω + lam) :=
    funext fun ω ↦ m.discountedPrice_succ t ω
  rw [hsucc]
  refine ⟨hgi, .trans (ae_of_all _ fun ω ↦ ?_) (condExp_comp_prodMk_of_indep
    ((incrementFiltration ε hε).le t) hX hlaw hYi hg.stronglyMeasurable hgi).symm⟩
  simp only [g, X, integral_const_mul, hone, mul_one]

section EMM

variable [IsProbabilityMeasure P] (hε : ∀ t, Measurable (ε t)) (hind : iIndepFun ε P)
  (hlaw : ∀ t, HasLaw (ε t) (gaussianReal 0 1) P)
include hind hlaw

/-- **The locally risk-neutral measure is an equivalent martingale measure.** Let the measurable
shocks be independent and standard normal under the probability measure `P`. Under the locally
risk-neutral measure of the horizon `n` the discounted price, frozen at `n`, is a martingale for the
information of the shocks. No sign is asked of `S₀`, `r` or `λ`. -/
theorem isEMM_pricingMeasure (n : ℕ) :
    IsEMM (incrementFiltration ε hε) P (m.discountedPrice S₀ r lam ε) n
      (pricingMeasure P ε lam n) := by
  have hQ := isEquivProbMeasure_pricingMeasure (lam := lam) hε hind hlaw n
  have := hQ.isProb
  have hint : ∀ t ≤ n, Integrable (m.discountedPrice S₀ r lam ε t) (pricingMeasure P ε lam n) := by
    intro t
    induction t with
    | zero => exact fun _ ↦ integrable_const (Real.exp (-r * (0 : ℕ)) * S₀)
    | succ t ih =>
      exact fun h ↦ (m.discountedPrice_step (μ := pricingMeasure P ε lam n) hε
        (indep_tilted_sum_gaussian hε hind hlaw n t)
        (hasLaw_pricingMeasure hε hind hlaw h) (ih (Nat.le_of_succ_le h))).1
  refine ⟨hQ, martingale_nat (fun t ↦ (m.stronglyMeasurable_discountedPrice hε _).mono
    ((incrementFiltration ε hε).mono (min_le_left t n))) (fun t ↦ hint _ (min_le_right t n))
      fun t ↦ ?_⟩
  rcases lt_or_ge t n with h | h
  · rw [min_eq_left h.le, min_eq_left (Nat.succ_le_of_lt h)]
    exact (m.discountedPrice_step (μ := pricingMeasure P ε lam n) hε
      (indep_tilted_sum_gaussian hε hind hlaw n t)
      (hasLaw_pricingMeasure hε hind hlaw h) (hint t h.le)).2
  · rw [min_eq_right h, min_eq_right (h.trans t.le_succ),
      condExp_of_stronglyMeasurable ((incrementFiltration ε hε).le t)
        ((m.stronglyMeasurable_discountedPrice hε n).mono ((incrementFiltration ε hε).mono h))
        (hint n le_rfl)]

open Contracts.DiscreteMarket in
/-- **The locally risk-neutral measure prices the market of the discounted price.** Let the
measurable shocks be independent and standard normal under the probability measure `P`. The locally
risk-neutral measure of the horizon `n` is a pricing measure up to `n` of the market whose asset is
the discounted price, held constant between integer dates, with the information of the shocks. -/
theorem isPricingMeasure_pricingMeasure (n : ℕ) :
    (toMarket P (incrementFiltration ε hε) (fun _ : Unit ↦ m.discountedPrice S₀ r lam ε) n
      fun _ t _ ↦ m.stronglyMeasurable_discountedPrice hε t).IsPricingMeasure n
        (pricingMeasure P ε lam n) :=
  isPricingMeasure_toMarket_of_isEMM (m.isEMM_pricingMeasure hε hind hlaw n)

end EMM

/-! ### The mean variance -/

/-- The variance factor at a shifted standard normal is integrable. -/
private theorem integrable_varianceFactor_gaussian (c : ℝ) :
    Integrable (fun y ↦ m.varianceFactor (y - c)) (gaussianReal 0 1) := by
  have h2 : MemLp (fun y : ℝ ↦ y - c) 2 (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).sub (memLp_const c)
  have h3 : Integrable (fun y : ℝ ↦ max 0 (-(y - c)) ^ 2) (gaussianReal 0 1) := by
    refine h2.integrable_sq.mono' (by fun_prop) (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← neg_sq (y - c)]
    rcases le_total 0 (-(y - c)) with h | h
    · rw [max_eq_right h]
    · rw [max_eq_left h]
      nlinarith [sq_nonneg (y - c)]
  exact ((integrable_const _).add (h2.integrable_sq.const_mul _)).add (h3.const_mul _)

/-- **The mean of the variance factor**: for a standard normal `Z`,
`𝔼[β₁ + β₂ (Z − λ)² + β₃ max(0, −Z + λ)²] = β₁ + (β₂ + β₃ N(λ)) (1 + λ²) + β₃ λ n(λ)`. The square of
the negative part is the whole square less its part on `Z > λ`, whose mean comes from the truncated
moments of the normal law. -/
theorem integral_varianceFactor {Z : Ω → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P) (lam : ℝ) :
    ∫ ω, m.varianceFactor (Z ω - lam) ∂P = m.persistence lam := by
  have h2 : MemLp (fun y : ℝ ↦ y - lam) 2 (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).sub (memLp_const lam)
  have hsq : ∫ y, (y - lam) ^ 2 ∂gaussianReal 0 1 = 1 + lam ^ 2 := by
    have := integral_sq_of_hasLaw_gaussianReal
      (gaussianReal_sub_const (HasLaw.id (μ := gaussianReal 0 1)) lam)
    simpa [add_comm] using this
  have hsplit (y : ℝ) : max 0 (-(y - lam)) ^ 2 =
      (y - lam) ^ 2 - (Set.Ioi lam).indicator (fun y ↦ (y - lam) ^ 2) y := by
    rcases le_or_gt y lam with h | h
    · rw [Set.indicator_of_notMem (Set.notMem_Ioi.2 h), max_eq_right (by linarith)]
      ring
    · rw [Set.indicator_of_mem (Set.mem_Ioi.2 h), max_eq_left (by linarith)]
      ring
  have htail : ∫ y, (Set.Ioi lam).indicator (fun y ↦ (y - lam) ^ 2) y ∂gaussianReal 0 1 =
      (1 + lam ^ 2) * (1 - Phi lam) - lam * gaussianPDFReal 0 1 lam := by
    have hpt (y : ℝ) : gaussianPDFReal 0 1 y • (Set.Ioi lam).indicator (fun y ↦ (y - lam) ^ 2) y =
        (Set.Ioi lam).indicator (fun y ↦ y ^ 2 * gaussianPDFReal 0 1 y -
          2 * lam * (y * gaussianPDFReal 0 1 y) + lam ^ 2 * gaussianPDFReal 0 1 y) y := by
      by_cases h : y ∈ Set.Ioi lam
      · simp only [Set.indicator_of_mem h, smul_eq_mul]
        ring
      · simp only [Set.indicator_of_notMem h, smul_zero]
    have i1 := integrable_sq_mul_gaussianPDFReal_volume.integrableOn (s := Set.Ioi lam)
    have i2 := (integrable_id_mul_gaussianPDFReal_volume.const_mul (2 * lam)).integrableOn
      (s := Set.Ioi lam)
    have i3 := ((integrable_gaussianPDFReal 0 1).const_mul (lam ^ 2)).integrableOn
      (s := Set.Ioi lam)
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    simp only [hpt]
    rw [integral_indicator measurableSet_Ioi, integral_add (by exact i1.sub i2) i3,
      integral_sub i1 i2, integral_const_mul, integral_const_mul,
      integral_sq_mul_gaussianPDFReal_Ioi,
      integral_id_mul_gaussianPDFReal_Ioi, integral_gaussianPDFReal_Ioi]
    ring
  have hind := h2.integrable_sq.indicator (measurableSet_Ioi (a := lam))
  refine (hZ.integral_comp (m.integrable_varianceFactor_gaussian lam).aestronglyMeasurable).trans ?_
  simp only [varianceFactor, hsplit]
  rw [integral_add (by exact (integrable_const _).add (h2.integrable_sq.const_mul _))
      (by exact (h2.integrable_sq.sub hind).const_mul _),
    integral_add (integrable_const _) (h2.integrable_sq.const_mul _), integral_const_mul,
    integral_const_mul, integral_sub h2.integrable_sq hind, hsq, htail]
  simp only [integral_const, probReal_univ, one_smul, persistence]
  ring

/-- At `λ = 0` the persistence is `β₁ + β₂ + β₃ / 2`, its value under the physical measure. -/
theorem persistence_zero : m.persistence 0 = m.β₁ + m.β₂ + m.β₃ / 2 := by
  rw [persistence, Phi_zero]
  ring

/-- **The risk premium raises the persistence**: for `λ > 0` and `β₂ + β₃ > 0`,
`φ(0) < φ(λ)`. -/
theorem persistence_zero_lt (hlam : 0 < lam) (hβ : 0 < m.β₂ + m.β₃) :
    m.persistence 0 < m.persistence lam := by
  have h2 := m.β₂_nonneg
  have h3 := m.β₃_nonneg
  have hN : Phi 0 ≤ Phi lam := Phi_le_Phi hlam.le
  rw [Phi_zero] at hN
  have hpos : 0 < (m.β₂ + m.β₃ / 2) * lam ^ 2 := mul_pos (by linarith) (pow_pos hlam 2)
  have hn : 0 ≤ m.β₃ * lam * gaussianPDFReal 0 1 lam :=
    mul_nonneg (mul_nonneg h3 hlam.le) (gaussianPDFReal_nonneg 0 1 lam)
  have hb : 0 ≤ m.β₃ * (Phi lam - 1 / 2) * (1 + lam ^ 2) :=
    mul_nonneg (mul_nonneg h3 (by linarith)) (by positivity)
  rw [m.persistence_zero, persistence]
  linarith

/-- The persistence is nonnegative, for a premium `λ` of either sign. -/
theorem persistence_nonneg (lam : ℝ) : 0 ≤ m.persistence lam := by
  rw [← m.integral_varianceFactor (HasLaw.id (μ := gaussianReal 0 1)) lam]
  exact integral_nonneg fun _ ↦ m.varianceFactor_nonneg _

/-- Without a risk premium the locally risk-neutral measure of a probability measure `P` is `P`. -/
theorem pricingMeasure_zero [IsProbabilityMeasure P] (n : ℕ) : pricingMeasure P ε 0 n = P := by
  simp [pricingMeasure]

section Mean

variable [IsProbabilityMeasure P] (hε : ∀ t, Measurable (ε t)) (hind : iIndepFun ε P)
  (hlaw : ∀ t, HasLaw (ε t) (gaussianReal 0 1) P)
include hε hind hlaw

private theorem integrable_condVariance_and_integral {n t : ℕ} (h : t ≤ n) :
    Integrable (fun ω ↦ m.condVariance (ε · ω) t) (pricingMeasure P ε lam n) ∧
      ∫ ω, m.condVariance (ε · ω) t ∂pricingMeasure P ε lam n =
        m.β₀ * ∑ i ∈ range t, m.persistence lam ^ i + m.persistence lam ^ t * m.h₁ := by
  have := (isEquivProbMeasure_pricingMeasure (lam := lam) hε hind hlaw n).isProb
  induction t with
  | zero => exact ⟨integrable_const _, by simp [condVariance]⟩
  | succ t ih =>
    obtain ⟨hi, he⟩ := ih (Nat.le_of_succ_le h)
    have hZ := hasLaw_pricingMeasure (lam := lam) hε hind hlaw h
    have hf := m.integral_varianceFactor hZ lam
    have hfi := hZ.integrable_comp (m.integrable_varianceFactor_gaussian lam)
    simp only [Function.comp_def, add_sub_cancel_right] at hf hfi
    have hvf : Measurable m.varianceFactor := by unfold varianceFactor; fun_prop
    have hI : IndepFun (fun ω ↦ m.condVariance (ε · ω) t) (fun ω ↦ m.varianceFactor (ε t ω))
        (pricingMeasure P ε lam n) :=
      (IndepFun_iff_Indep _ _ _).2 (indep_of_indep_of_le_left
        (indep_of_indep_of_le_right (indep_tilted_sum_gaussian hε hind hlaw n t)
          (m.measurable_condVariance hε t).comap_le)
        (hvf.comp (comap_measurable (ε t))).comap_le).symm
    have hp := hI.integrable_mul hi hfi
    refine ⟨(integrable_const m.β₀).add hp, ?_⟩
    simp only [condVariance]
    rw [integral_add (integrable_const _) (by exact hp),
      hI.integral_fun_mul_eq_mul_integral hi.aestronglyMeasurable hfi.aestronglyMeasurable, he, hf,
      geom_sum_succ]
    simp only [integral_const, probReal_univ, one_smul]
    ring

/-- Let the measurable shocks be independent and standard normal under the probability measure `P`.
For `t ≤ n` the variance at `t` is integrable under the locally risk-neutral measure of the horizon
`n`. -/
theorem integrable_condVariance {n t : ℕ} (h : t ≤ n) :
    Integrable (fun ω ↦ m.condVariance (ε · ω) t) (pricingMeasure P ε lam n) :=
  (m.integrable_condVariance_and_integral hε hind hlaw h).1

/-- **The mean variance in closed form.** Let the measurable shocks be independent and standard
normal under the probability measure `P`. For `t ≤ n` the variance at `t` has mean
`β₀ (1 + φ + ⋯ + φ^{t−1}) + φ^t h₁` under the locally risk-neutral measure of the horizon `n`, where
`φ` is the persistence. -/
theorem integral_condVariance {n t : ℕ} (h : t ≤ n) :
    ∫ ω, m.condVariance (ε · ω) t ∂pricingMeasure P ε lam n =
      m.β₀ * ∑ i ∈ range t, m.persistence lam ^ i + m.persistence lam ^ t * m.h₁ :=
  (m.integrable_condVariance_and_integral hε hind hlaw h).2

/-- **The recursion of the mean variance under the pricing measure**: `𝔼[h_{t+1}] = β₀ + φ 𝔼[h_t]`,
with `φ` the persistence. Let the measurable shocks be independent and standard normal under the
probability measure `P`; the recursion holds for `t < n` under the locally risk-neutral measure of
the horizon `n`. Both means are finite (`integrable_condVariance`). -/
theorem integral_condVariance_succ {n t : ℕ} (h : t < n) :
    ∫ ω, m.condVariance (ε · ω) (t + 1) ∂pricingMeasure P ε lam n =
      m.β₀ + m.persistence lam * ∫ ω, m.condVariance (ε · ω) t ∂pricingMeasure P ε lam n := by
  rw [m.integral_condVariance hε hind hlaw (Nat.succ_le_of_lt h),
    m.integral_condVariance hε hind hlaw h.le, geom_sum_succ, pow_succ']
  ring

/-- **The long-run mean variance under the pricing measure.** Let the measurable shocks be
independent and standard normal under the probability measure `P`, and let the persistence `φ` be
below `1`. As `n → ∞` the mean of the variance at `n`, under the locally risk-neutral measure of the
horizon `n`, converges to `β₀ / (1 − φ)`. -/
theorem tendsto_integral_condVariance (hφ : m.persistence lam < 1) :
    Tendsto (fun n ↦ ∫ ω, m.condVariance (ε · ω) n ∂pricingMeasure P ε lam n) atTop
      (𝓝 (m.β₀ / (1 - m.persistence lam))) := by
  refine (tendsto_arithGeom_nhds_of_lt_one (u₀ := m.h₁) (m.persistence_nonneg lam) hφ).congr
    fun n ↦ ?_
  rw [arithGeom_eq_add_sum, m.integral_condVariance hε hind hlaw le_rfl, add_comm]

/-- **The long-run mean variance under the physical measure.** Let the measurable shocks be
independent and standard normal under the probability measure `P`. If `β₁ + β₂ + β₃ / 2 < 1`, the
mean variance converges to `β₀ / (1 − (β₁ + β₂ + β₃ / 2))`. It is the case `λ = 0` of
`tendsto_integral_condVariance`. -/
theorem tendsto_integral_condVariance_physical (hφ : m.β₁ + m.β₂ + m.β₃ / 2 < 1) :
    Tendsto (fun n ↦ ∫ ω, m.condVariance (ε · ω) n ∂P) atTop
      (𝓝 (m.β₀ / (1 - (m.β₁ + m.β₂ + m.β₃ / 2)))) := by
  rw [← m.persistence_zero] at hφ ⊢
  simpa only [pricingMeasure_zero] using m.tendsto_integral_condVariance hε hind hlaw hφ

end Mean

end GJRGarch

end MathFinLib
