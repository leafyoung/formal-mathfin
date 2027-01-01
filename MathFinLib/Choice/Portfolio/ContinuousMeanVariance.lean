/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Choice.Portfolio.StochasticDiscountFactor
public import MathFinLib.Pricing.ContinuousSelfFinancing
public import MathFinLib.Probability.Analysis.LpMulIsometry
public import MathFinLib.Probability.Brownian.Ito.ItoIntegralCovariation
public import MathFinLib.Probability.Brownian.SDE.GeometricBrownianMotion
public import MathFinLib.Probability.Martingales.SquareIntegrableDriftPath

/-!
# Mean-variance portfolio selection in continuous time

An investor with the wealth `x` trades a stock `dS = m S dt + σ S dB` and a bank account with the
rate `r` until the time `T > 0`, and wants the expected terminal wealth `z` with the least variance.
The Brownian motion `B` has continuous paths, `S₀ ≠ 0` and `σ ≠ 0`. Let `θ = (m - r) / σ` be the
market price of risk, `θ ≠ 0`. The answer (Zhou and Li) is

`min Var X_T = (z - x e^{rT})² / (e^{θ² T} - 1)`,

attained by a strategy that holds the amount `-(θ / σ) (X_t - g e^{-r (T - t)})` in the stock,
where `g = (z - x e^{(r - θ²) T}) / (1 - e^{-θ² T})`: the position is `(m - r) / σ²` times the
amount by which the wealth is below the discounted target `g e^{-r (T - t)}`.

The strategies are the self-financing portfolios of shares and units of the bank account whose
amount in the stock is square integrable over `Ω × (0, T]`. The wealth may become negative. The
control may depend on the whole past.

The lower bound uses no control theory. The density `Z_T = exp(-θ B_T - θ² T / 2)` prices every such
wealth, `E[Z_T X_T] = x e^{rT}`, so it prices the excess wealth `X_T - x e^{rT}` at zero. The bound
is then the Hansen–Jagannathan inequality of the one-period theory
(`Choice/Portfolio/StochasticDiscountFactor.lean`) for this discount factor, with
`Var Z_T = e^{θ² T} - 1`. For the feedback strategy the distance `X_t - g e^{-r (T - t)}` is a
geometric Brownian motion from `x - g e^{-rT}` with drift `r - θ²` and volatility `-θ`, which gives
its mean and its variance.

The target mean `z` is any real number. Chiu and Zhou ask for `z ≥ x e^{rT}`, the efficient part;
the formula for the least variance does not need it. The statement follows their Theorem 3.1; the
article of Zhou and Li is cited for the result, and its text was not consulted.

## Main definitions

* `ContinuousMeanVariance.wealth`: the value of shares and units of the bank account.
* `ContinuousMeanVariance.IsSquareIntegrableStrategy`: a self-financing strategy whose amount in the
  stock is square integrable.

## Main results

* `ContinuousMeanVariance.isLeast_variance`: the least variance for a given mean.
* `ContinuousMeanVariance.exists_feedback_strategy`: a strategy with the feedback rule above, the
  mean `z` and the least variance.
* `ContinuousMeanVariance.IsSquareIntegrableStrategy.integral_density_mul_wealth`: the density
  prices the terminal wealth of every strategy.
* `ContinuousMeanVariance.IsSquareIntegrableStrategy.sq_sub_le_mul_variance`: the lower bound for
  the variance.

## References

* [X. Y. Zhou and D. Li, *Continuous-time mean-variance portfolio selection: a stochastic LQ
  framework*][ZhouLi2000]
* [C. H. Chiu and X. Y. Zhou, *The premium of dynamic trading*][ChiuZhou2011], Theorem 3.1

## Tags

mean-variance portfolio selection, efficient frontier, market price of risk, state-price density,
feedback strategy, MSC 91G10, MSC 93E20, JEL G11
-/

@[expose] public section

noncomputable section
namespace MathFinLib.ContinuousMeanVariance

open MeasureTheory ProbabilityTheory Filter Set
open MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto MathFinLib.ContinuousMarket
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.AdaptedDrift (driftPath)
open MathFinLib.ItoLocalMartingale (nullsAlg nullAugmentation)
open scoped NNReal ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {S₀ m r σ x z : ℝ}
  {Δ ψ X a : ℝ≥0 → Ω → ℝ}

/-- The value at the time `t` of `Δ` shares of the stock `S₀ exp((m - σ²/2) t + σ B_t)` and `ψ`
units of the bank account `e^{rt}`. -/
def wealth (S₀ m r σ : ℝ) (B Δ ψ : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  Δ t ω * gbmValue S₀ m σ t (B t ω) + ψ t ω * Real.exp (r * t)

/-- **A square-integrable self-financing strategy from the wealth `x`**: predictable holdings, `Δ`
shares of the stock and `ψ` units of the bank account, that are self-financing on `[0, T]`, are
worth `x` at time zero, and hold an amount `Δ S` in the stock with `E ∫₀ᵀ (Δ S)² dt < ∞`. The
wealth may become negative. -/
structure IsSquareIntegrableStrategy (hB : IsFilteredPreBrownian B ℱ μ) (S₀ m r σ : ℝ) (T : ℝ≥0)
    (x : ℝ) (Δ ψ : ℝ≥0 → Ω → ℝ) : Prop where
  selfFinancing : IsSelfFinancingPortfolio (.singleton hB) T
    ![fun t ω ↦ gbmValue S₀ m σ t (B t ω), fun t _ ↦ Real.exp (r * t)] ![Δ, ψ]
  initial : wealth S₀ m r σ B Δ ψ 0 =ᵐ[μ] fun _ ↦ x
  lintegral_sq_lt_top : ∫⁻ ω, ∫⁻ s in Ioc 0 T,
    ENNReal.ofReal ((Δ s ω * gbmValue S₀ m σ s (B s ω)) ^ 2) ∂timeMeasure ∂μ < ∞

/-! ### The price of a terminal wealth -/

/-- **The price of a terminal wealth.** Let the Brownian motion have continuous paths, let `a` be
predictable, and let `dX = (r X + a (m - r)) dt + σ a dB`, `X_0 = x`, with
`E ∫₀ᵀ a² dt < ∞`, and let `σ θ = m - r`. Then `X_T` is square integrable and
`E[Z_T X_T] = x e^{rT}` for the density `Z_T = exp(-θ B_T - θ² T / 2)`. -/
private theorem integral_density_mul (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) {θ : ℝ} (hθ : σ * θ = m - r)
    (hX : HasItoDifferential (.singleton hB) T X (fun s ω ↦ r * X s ω + a s ω * (m - r))
      fun _ s ω ↦ σ * a s ω) (hX0 : X 0 =ᵐ[μ] fun _ ↦ x) (ha : IsStronglyPredictable ℱ a)
    (ha2 : ∫⁻ ω, ∫⁻ s in Ioc 0 T, ENNReal.ofReal (a s ω ^ 2) ∂timeMeasure ∂μ < ∞) :
    MemLp (X T) 2 μ ∧
      ∫ ω, gbmValue 1 0 (-θ) T (B T ω) * X T ω ∂μ = x * Real.exp (r * T) := by
  have hBc' : ∀ (_ : Unit) ω, Continuous fun t ↦ B t ω := fun _ ↦ hBc
  have h0 : nullsAlg mΩ μ ≤ nullAugmentation ℱ μ 0 := le_sup_right
  have hle (t : ℝ≥0) : ℱ t ≤ nullAugmentation ℱ μ t := le_sup_left
  let ν := (timeMeasureT T).prod μ
  -- the noise `φ = e^{-rs} σ a` of the discounted wealth
  let φ (s : ℝ≥0) (ω : Ω) : ℝ := Real.exp (-r * s) * (σ * a s ω)
  have hφ : IsStronglyPredictable ℱ φ :=
    (isStronglyPredictable_comp (f := fun (s : ℝ≥0) _ ↦ Real.exp (-r * s)) (by fun_prop)
      hB.stronglyAdapted hBc).mul (ha.const_mul σ)
  have haν : MemLp (Function.uncurry a) 2 ν :=
    memLp_prod_of_energy_lt_top (ha.mono ℱ.predictable_le_prod) ha2
  have hφν : MemLp (Function.uncurry φ) 2 ν := by
    refine (haν.const_mul (Real.exp (|r| * T) * |σ|)).mono
      (hφ.mono ℱ.predictable_le_prod).aestronglyMeasurable ?_
    have h1 : ∀ᵐ p ∂ν, p.1 ∈ Ioc 0 T :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [h1] with p hp
    have h2 : -r * (p.1 : ℝ) ≤ |r| * T :=
      (mul_le_mul_of_nonneg_right ((neg_le_abs r)) p.1.2).trans
        (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 hp.2) (abs_nonneg r))
    simp only [Function.uncurry, φ, Real.norm_eq_abs, abs_mul, Real.abs_exp, abs_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 h2) (by positivity)
  have hφt : MemLp (Function.uncurry φ) 2 (trimMeasureT (μ := μ) T ℱ) := by
    refine memLp_iff.mpr ?_
    rw [trimMeasureT, eLpNorm_trim ℱ.predictable_le_prod hφ]
    exact hφν.eLpNorm_lt_top
  -- the density `Z`, `dZ = -θ Z dB`
  let Z (t : ℝ≥0) (ω : Ω) : ℝ := gbmValue 1 0 (-θ) t (B t ω)
  have hZp : IsStronglyPredictable ℱ Z :=
    isStronglyPredictable_gbmValue hB.stronglyAdapted hBc 1 0 (-θ)
  have hZt : MemLp (Function.uncurry fun s ω ↦ -θ * Z s ω) 2 (trimMeasureT (μ := μ) T ℱ) :=
    (memLp_trimMeasureT_gbmValue hB hBc T 1 0 (-θ)).const_mul (-θ)
  have hZν : MemLp (fun p : ℝ≥0 × Ω ↦ -θ * Z p.1 p.2) 2 ν :=
    memLp_of_memLp_trim ℱ.predictable_le_prod hZt
  have hZ2 : MemLp (Z T) 2 μ := memLp_two_gbmValue hB.toIsPreBrownianReal 1 0 (-θ) T
  have hZm : Martingale Z ℱ μ := by
    have h := hB.waldExponential_isMartingale (-θ)
    have e : (fun (t : ℝ≥0) ω ↦ Real.exp (-θ * B t ω - (-θ) ^ 2 * t / 2)) = Z := by
      funext t ω
      simp only [Z, gbmValue, one_mul]
      congr 1
      ring
    rwa [e] at h
  have hZ0 : ∀ᵐ ω ∂μ, Z 0 ω = 1 := by
    filter_upwards [hB.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω h
    simp [Z, gbmValue, h]
  have hZI : Z T =ᵐ[μ] fun ω ↦ 1 + itoIntegralCLM hB T (hZt.toLp _) ω := by
    have hd := (hasItoDifferential_gbmValue hB hBc T 1 0 (-θ)).nullAugmentation hBc'
    simp only [zero_mul] at hd
    have h := hd.ae_eq_add_itoProcessCLM hB hBc
      (((hZp.isStronglyProgressive.stronglyAdapted 0)).measurable) hZt le_rfl
    rw [itoProcessCLM_terminal_eq] at h
    filter_upwards [h, hZ0] with ω h1 h2
    rw [← h2]
    exact h1
  -- the discounted wealth without its drift, `dM = φ dB`
  let D (t : ℝ≥0) (ω : Ω) : ℝ := X t ω * Real.exp (-r * t)
  have hφL : PredictableMemLp (nullAugmentation ℱ μ) μ T 2 φ := by
    refine PredictableMemLp.of_ae h0 (predictable_mono hle hφ) ?_
    filter_upwards [hφν.integrable_sq.prod_left_ae] with ω h
    exact (memLp_two_iff_integrable_sq ((hφ.mono ℱ.predictable_le_prod).comp_measurable
      measurable_prodMk_right).aestronglyMeasurable).2 h
  have hM : HasItoDifferential (IsBrownianFamily.singleton hB).nullAugmentation T
      (fun t ω ↦ D t ω - driftPath (fun s ω ↦ θ * φ s ω) t ω) (fun _ _ ↦ 0) fun _ ↦ φ := by
    have h1 := (hX.nullAugmentation hBc').mul hBc' h0
      (HasItoDifferential.exp_mul (IsBrownianFamily.singleton hB).nullAugmentation hBc' T (-r))
    have h2 := HasItoDifferential.of_driftPath (T := T)
      (IsBrownianFamily.singleton hB).nullAugmentation hBc'
      (x := fun _ ↦ 0) measurable_const ((hφL.mono_exponent one_le_two).const_mul θ)
      (ae_of_all _ fun _ _ _ ↦ (zero_add _).symm)
    refine (h1.sub h2 hBc').congr (ae_of_all _ fun _ _ _ ↦ rfl)
      (ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ ?_)
      fun _ ↦ ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ ?_
    · simp only [φ, mul_zero, Finset.sum_const_zero, add_zero]
      rw [← hθ]
      ring
    · simp only [φ]
      ring
  have hD0 : ∀ᵐ ω ∂μ, D 0 ω - driftPath (fun s ω ↦ θ * φ s ω) 0 ω = x := by
    filter_upwards [hX0] with ω h
    simp [D, h, driftPath]
  have hDI : D T =ᵐ[μ] fun ω ↦ x + itoIntegralCLM hB T (hφt.toLp _) ω
      + driftPath (fun s ω ↦ θ * φ s ω) T ω := by
    let N (t : ℝ≥0) (ω : Ω) : ℝ :=
      if t = 0 then x else D t ω - driftPath (fun s ω ↦ θ * φ s ω) t ω
    have hN : ∀ᵐ ω ∂μ, ∀ t ≤ T, D t ω - driftPath (fun s ω ↦ θ * φ s ω) t ω = N t ω := by
      filter_upwards [hD0] with ω h t _
      by_cases ht : t = 0
      · simp only [N, ht, ite_true, h]
      · simp only [N, ht, ite_false]
    have hN0 : N 0 = fun _ ↦ x := funext fun ω ↦ ite_eq_left rfl
    have h := (hM.congr hN (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl)
      fun _ ↦ ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl).ae_eq_add_itoProcessCLM hB hBc
        (by rw [hN0]; exact measurable_const) hφt le_rfl
    rw [itoProcessCLM_terminal_eq, hN0] at h
    filter_upwards [h, hN] with ω h1 h2
    rw [← sub_eq_iff_eq_add, h2 T le_rfl]
    exact h1
  set IZ := itoIntegralCLM hB T (hZt.toLp _) with hIZ
  set Iφ := itoIntegralCLM hB T (hφt.toLp _) with hIφ
  let P : Ω → ℝ := driftPath (fun s ω ↦ θ * φ s ω) T
  have hP : MemLp P 2 μ := memLp_two_driftPath (hφ.const_mul θ) (hφν.const_mul θ)
  have hD2 : MemLp (D T) 2 μ :=
    (((memLp_const x).add (Lp.memLp Iφ)).add hP).ae_eq hDI.symm
  have hcross : ∫ ω, IZ ω * Iφ ω ∂μ = ∫ p, -θ * Z p.1 p.2 * φ p.1 p.2 ∂ν := by
    rw [← inner_eq_integral_mul, hIZ, hIφ, ItoIntegralCovariation.inner_itoIntegralCLM,
      inner_eq_integral_mul]
    have h1 : ∫ p, -θ * Z p.1 p.2 * φ p.1 p.2 ∂ν
        = ∫ p, -θ * Z p.1 p.2 * φ p.1 p.2 ∂(trimMeasureT (μ := μ) T ℱ) :=
      integral_trim _ ((hZp.const_mul (-θ)).mul hφ)
    rw [h1]
    refine integral_congr_ae ?_
    filter_upwards [hZt.coeFn_toLp, hφt.coeFn_toLp] with p h2 h3
    rw [h2, h3]
    rfl
  have hprice : ∫ ω, Z T ω * D T ω ∂μ = x := by
    have i1 : Integrable (fun ω ↦ IZ ω * Iφ ω) μ := (Lp.memLp IZ).integrable_mul (Lp.memLp Iφ)
    have i2 : Integrable (fun ω ↦ Z T ω * P ω) μ := hZ2.integrable_mul hP
    have i3 := (Lp.memLp IZ).integrable one_le_two
    have i4 := (Lp.memLp Iφ).integrable one_le_two
    have j1 : Integrable (fun ω ↦ x + Iφ ω) μ := (integrable_const x).add i4
    have j2 : Integrable (fun ω ↦ x + Iφ ω + x * IZ ω) μ := j1.add (i3.const_mul x)
    have j3 : Integrable (fun ω ↦ x + Iφ ω + x * IZ ω + IZ ω * Iφ ω) μ := j2.add i1
    have e1 : ∫ ω, Z T ω * D T ω ∂μ
        = ∫ ω, (x + Iφ ω + x * IZ ω + IZ ω * Iφ ω + Z T ω * P ω) ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hZI, hDI] with ω h1 h2
      rw [h2, mul_add, h1]
      ring
    have hZφ : ∫ p, Z p.1 p.2 * (θ * φ p.1 p.2) ∂ν = -∫ p, -θ * Z p.1 p.2 * φ p.1 p.2 ∂ν := by
      rw [← integral_neg]
      exact integral_congr_ae (ae_of_all _ fun p ↦ by ring)
    rw [e1, integral_add j3 i2, integral_add j2 i1, integral_add j1 (i3.const_mul x),
      integral_add (integrable_const x) i4, integral_const_mul, hcross,
      hZm.integral_mul_driftPath (f := fun s ω ↦ θ * φ s ω) hZ2 (hφ.const_mul θ)
        (hφν.const_mul θ) ?_, hZφ, hIZ, hIφ,
      integral_itoIntegralCLM, integral_itoIntegralCLM]
    · simp
    · exact (hZν.integrable_mul hφν).neg.congr (ae_of_all _ fun p ↦ by
        change -(-θ * Z p.1 p.2 * φ p.1 p.2) = Z p.1 p.2 * (θ * φ p.1 p.2)
        ring)
  have hXD (ω : Ω) : X T ω = D T ω * Real.exp (r * T) := by
    simp only [D]
    rw [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
  constructor
  · rw [show X T = fun ω ↦ D T ω * Real.exp (r * T) from funext hXD]
    exact hD2.mul_const _
  · simp only [hXD, ← mul_assoc]
    rw [integral_mul_const]
    exact congrArg (· * _) hprice

/-! ### The least variance -/

/-- For a Brownian motion with continuous paths, shares `Δ` and units `ψ` of the bank account are
self-financing exactly if they are predictable and their value solves
`dX = (r X + Δ S (m - r)) dt + σ Δ S dB`. -/
private theorem isSelfFinancingPortfolio_iff_wealth (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) :
    IsSelfFinancingPortfolio (.singleton hB) T
        ![fun t ω ↦ gbmValue S₀ m σ t (B t ω), fun t _ ↦ Real.exp (r * t)] ![Δ, ψ] ↔
      (∀ i, IsStronglyPredictable ℱ (![Δ, ψ] i)) ∧
        HasItoDifferential (.singleton hB) T (wealth S₀ m r σ B Δ ψ)
          (fun s ω ↦ r * wealth S₀ m r σ B Δ ψ s ω
            + Δ s ω * gbmValue S₀ m σ s (B s ω) * (m - r))
          fun _ s ω ↦ σ * (Δ s ω * gbmValue S₀ m σ s (B s ω)) := by
  rw [isSelfFinancingPortfolio_iff (fun _ ↦ hBc)
    (b := ![fun s ω ↦ m * gbmValue S₀ m σ s (B s ω), fun s _ ↦ r * Real.exp (r * s)])
    (σ := ![fun _ s ω ↦ σ * gbmValue S₀ m σ s (B s ω), fun _ _ _ ↦ 0]) fun i ↦ by
      fin_cases i
      exacts [hasItoDifferential_gbmValue hB hBc T S₀ m σ,
        HasItoDifferential.exp_mul (.singleton hB) (fun _ ↦ hBc) T r]]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero]
  have e1 (s : ℝ≥0) (ω : Ω) : Δ s ω * (m * gbmValue S₀ m σ s (B s ω))
      + ψ s ω * (r * Real.exp (r * s)) = r * wealth S₀ m r σ B Δ ψ s ω
        + Δ s ω * gbmValue S₀ m σ s (B s ω) * (m - r) := by
    simp only [wealth]
    ring
  have e2 (s : ℝ≥0) (ω : Ω) : Δ s ω * (σ * gbmValue S₀ m σ s (B s ω))
      = σ * (Δ s ω * gbmValue S₀ m σ s (B s ω)) := mul_left_comm _ _ _
  simp only [e1, e2]
  rfl

/-- **The price of a terminal wealth.** Let the Brownian motion have continuous paths and `σ ≠ 0`.
With `θ = (m - r) / σ` the terminal wealth `X_T` of a square-integrable self-financing strategy
from `x` is square integrable, and `E[exp(-θ B_T - θ² T / 2) X_T] = x e^{rT}`. -/
theorem IsSquareIntegrableStrategy.integral_density_mul_wealth
    {hB : IsFilteredPreBrownian B ℱ μ} (h : IsSquareIntegrableStrategy hB S₀ m r σ T x Δ ψ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hσ : σ ≠ 0) :
    MemLp (wealth S₀ m r σ B Δ ψ T) 2 μ ∧
      ∫ ω, gbmValue 1 0 (-((m - r) / σ)) T (B T ω) * wealth S₀ m r σ B Δ ψ T ω ∂μ
        = x * Real.exp (r * T) :=
  integral_density_mul hB hBc (mul_div_cancel₀ _ hσ)
    ((isSelfFinancingPortfolio_iff_wealth hB hBc).1 h.selfFinancing).2 h.initial
    ((h.selfFinancing.predictable 0).mul
      (isStronglyPredictable_gbmValue hB.stronglyAdapted hBc S₀ m σ))
    h.lintegral_sq_lt_top

/-- **The lower bound for the variance.** Let the Brownian motion have continuous paths and
`σ ≠ 0`. With `θ = (m - r) / σ`, the terminal wealth `X_T` of every square-integrable
self-financing strategy from `x` satisfies
`(E X_T - x e^{rT})² ≤ (e^{θ² T} - 1) Var X_T`. -/
theorem IsSquareIntegrableStrategy.sq_sub_le_mul_variance
    {hB : IsFilteredPreBrownian B ℱ μ} (h : IsSquareIntegrableStrategy hB S₀ m r σ T x Δ ψ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hσ : σ ≠ 0) :
    (∫ ω, wealth S₀ m r σ B Δ ψ T ω ∂μ - x * Real.exp (r * T)) ^ 2
      ≤ (Real.exp (((m - r) / σ) ^ 2 * T) - 1) * Var[wealth S₀ m r σ B Δ ψ T; μ] := by
  obtain ⟨hX, hZX⟩ := h.integral_density_mul_wealth hBc hσ
  have hB' := hB.toIsPreBrownianReal
  have hZ := memLp_two_gbmValue hB' 1 0 (-((m - r) / σ)) T
  have hZ1 : ∫ ω, gbmValue 1 0 (-((m - r) / σ)) T (B T ω) ∂μ = 1 := by
    simp [integral_gbmValue hB']
  have hprice : ∫ ω, gbmValue 1 0 (-((m - r) / σ)) T (B T ω)
      * (wealth S₀ m r σ B Δ ψ T ω - x * Real.exp (r * T)) ∂μ = 0 := by
    have hi : Integrable (fun ω ↦ gbmValue 1 0 (-((m - r) / σ)) T (B T ω)
        * wealth S₀ m r σ B Δ ψ T ω) μ := hZ.integrable_mul hX
    simp only [mul_sub]
    rw [integral_sub hi ((hZ.integrable one_le_two).mul_const _), hZX, integral_mul_const, hZ1,
      one_mul, sub_self]
  have hX' : MemLp (fun ω ↦ wealth S₀ m r σ B Δ ψ T ω - x * Real.exp (r * T)) 2 μ :=
    hX.sub (memLp_const _)
  have h := hansenJagannathan_sq hZ hX' hprice
  rw [hZ1, one_mul, integral_sub (hX.integrable one_le_two) (integrable_const _),
    variance_sub_const hX.aestronglyMeasurable, variance_gbmValue hB'] at h
  simpa using h

/-- **The feedback strategy of Zhou and Li.** Let `θ = (m - r) / σ ≠ 0` and
`g = (z - x e^{(r - θ²) T}) / (1 - e^{-θ² T})`, with `S₀ ≠ 0`, `σ ≠ 0` and `T > 0`, and let the
Brownian motion have continuous paths. For all real `x` and `z` there is a square-integrable
self-financing strategy from `x` that holds the amount `-(θ / σ) (X_t - g e^{-r (T - t)})` in the
stock at every time and in every scenario, where `X` is its wealth. Its terminal wealth has the
mean `z` and the variance `(z - x e^{rT})² / (e^{θ² T} - 1)`. -/
theorem exists_feedback_strategy (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hS₀ : S₀ ≠ 0) (hσ : σ ≠ 0) (hmr : m ≠ r) (hT : 0 < T)
    (x z : ℝ) :
    let θ := (m - r) / σ
    let g := (z - x * Real.exp ((r - θ ^ 2) * T)) / (1 - Real.exp (-θ ^ 2 * T))
    ∃ Δ ψ, IsSquareIntegrableStrategy hB S₀ m r σ T x Δ ψ ∧
      (∀ t ω, Δ t ω * gbmValue S₀ m σ t (B t ω)
        = -(θ / σ) * (wealth S₀ m r σ B Δ ψ t ω - g * Real.exp (-r * (T - t)))) ∧
      ∫ ω, wealth S₀ m r σ B Δ ψ T ω ∂μ = z ∧
      Var[wealth S₀ m r σ B Δ ψ T; μ]
        = (z - x * Real.exp (r * T)) ^ 2 / (Real.exp (θ ^ 2 * T) - 1) := by
  intro θ g
  have hθ : θ ≠ 0 := div_ne_zero (sub_ne_zero.2 hmr) hσ
  have hσθ : m - r = σ * θ := (mul_div_cancel₀ _ hσ).symm
  let c := g * Real.exp (-r * T)
  -- the distance to the target is a geometric Brownian motion
  let Y (t : ℝ≥0) (ω : Ω) : ℝ := gbmValue (x - c) (r - θ ^ 2) (-θ) t (B t ω)
  let S (t : ℝ≥0) (ω : Ω) : ℝ := gbmValue S₀ m σ t (B t ω)
  have hS (t : ℝ≥0) (ω : Ω) : S t ω ≠ 0 := mul_ne_zero hS₀ (Real.exp_pos _).ne'
  let Δ (t : ℝ≥0) (ω : Ω) : ℝ := -(θ / σ) * Y t ω * (S t ω)⁻¹
  let ψ (t : ℝ≥0) (ω : Ω) : ℝ := c + (1 + θ / σ) * Y t ω * Real.exp (-r * t)
  have hΔ (t : ℝ≥0) (ω : Ω) : Δ t ω * S t ω = -(θ / σ) * Y t ω :=
    inv_mul_cancel_right₀ (hS t ω) _
  have hψ (t : ℝ≥0) (ω : Ω) : ψ t ω * Real.exp (r * t)
      = c * Real.exp (r * t) + (1 + θ / σ) * Y t ω := by
    have h : Real.exp (-r * t) * Real.exp (r * t) = 1 := by
      rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
    linear_combination (1 + θ / σ) * Y t ω * h
  have hW (t : ℝ≥0) (ω : Ω) : wealth S₀ m r σ B Δ ψ t ω = Y t ω + c * Real.exp (r * t) := by
    change Δ t ω * S t ω + _ = _
    rw [hΔ, hψ]
    ring
  have hYp : IsStronglyPredictable ℱ Y :=
    isStronglyPredictable_gbmValue hB.stronglyAdapted hBc _ _ _
  have hSp : IsStronglyPredictable ℱ S :=
    isStronglyPredictable_gbmValue hB.stronglyAdapted hBc _ _ _
  have hYd := hasItoDifferential_gbmValue hB hBc T (x - c) (r - θ ^ 2) (-θ)
  have hNd := HasItoDifferential.exp_mul (.singleton hB) (fun _ ↦ hBc) T r
  have hWT : wealth S₀ m r σ B Δ ψ T = fun ω ↦ Y T ω + g := by
    funext ω
    rw [hW, mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
  have hE : 0 < Real.exp (θ ^ 2 * T) - 1 :=
    sub_pos.2 (Real.one_lt_exp_iff.2 (mul_pos (sq_pos_of_ne_zero hθ) hT))
  have hY2 := memLp_two_gbmValue hB.toIsPreBrownianReal (x - c) (r - θ ^ 2) (-θ) T
  have hYm := integral_gbmValue hB.toIsPreBrownianReal (x - c) (r - θ ^ 2) (-θ) T
  have hYv := variance_gbmValue hB.toIsPreBrownianReal (x - c) (r - θ ^ 2) (-θ) T
  refine ⟨Δ, ψ, ⟨?_, ?_, ?_⟩, fun t ω ↦ ?_, ?_, ?_⟩
  · refine (isSelfFinancingPortfolio_iff_wealth hB hBc).2 ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i
      · exact (hYp.const_mul _).mul hSp.inv₀
      · exact stronglyMeasurable_const.add
          ((hYp.const_mul _).mul (isStronglyPredictable_comp
            (f := fun (s : ℝ≥0) _ ↦ Real.exp (-r * s)) (by fun_prop) hB.stronglyAdapted hBc))
    · refine (hYd.add (hNd.const_mul (fun _ ↦ hBc) c) fun _ ↦ hBc).congr
        (ae_of_all _ fun ω t _ ↦ (hW t ω).symm) (ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ ?_)
        fun _ ↦ ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ ?_
      · change (r - θ ^ 2) * Y s ω + c * (r * Real.exp (r * s))
          = r * wealth S₀ m r σ B Δ ψ s ω + Δ s ω * S s ω * (m - r)
        have h : (m - r) * (θ / σ) = θ ^ 2 := by rw [hσθ]; field_simp
        rw [hW, hΔ]
        linear_combination Y s ω * h
      · change -θ * Y s ω + c * 0 = σ * (Δ s ω * S s ω)
        rw [hΔ]
        field_simp
        ring
  · filter_upwards [hB.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω h
    rw [hW]
    simp [Y, gbmValue, h]
  · have h1 := (memLp_trimMeasureT_gbmValue hB hBc T (x - c) (r - θ ^ 2) (-θ)).const_mul (-(θ / σ))
    have h2 := ((memLp_two_iff_integrable_sq h1.aestronglyMeasurable).1 h1).lintegral_lt_top
    rw [lintegral_trimMeasureT ((hYp.const_mul _).measurable.pow_const 2).ennreal_ofReal] at h2
    change ∫⁻ ω, ∫⁻ s in Ioc 0 T, ENNReal.ofReal ((Δ s ω * S s ω) ^ 2) ∂timeMeasure ∂μ < ∞
    simp only [hΔ]
    exact h2
  · change Δ t ω * S t ω = _
    have h1 : g * Real.exp (-r * (T - t)) = c * Real.exp (r * t) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    rw [hΔ, hW, h1, add_sub_cancel_right]
  · have h1 : 1 - Real.exp (-θ ^ 2 * T) ≠ 0 :=
      (sub_pos.2 (Real.exp_lt_one_iff.2 (by
        rw [neg_mul]; exact neg_neg_of_pos (mul_pos (sq_pos_of_ne_zero hθ) hT)))).ne'
    have h2 : g * (1 - Real.exp (-θ ^ 2 * T)) = z - x * Real.exp ((r - θ ^ 2) * T) :=
      div_mul_cancel₀ _ h1
    have h3 : Real.exp (-r * T) * Real.exp ((r - θ ^ 2) * T) = Real.exp (-θ ^ 2 * T) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hWT, integral_add (hY2.integrable one_le_two) (integrable_const g), hYm]
    simp only [integral_const, probReal_univ, one_smul]
    linear_combination h2 - g * h3
  · have key {E R u : ℝ} (hE : E ≠ 0) (hR : R ≠ 0) (hE1 : E - 1 ≠ 0)
        (hu : u = (z - x * (R / E)) / ((E - 1) / E)) :
        ((x * R - u) / R) ^ 2 * (R ^ 2 / E ^ 2) * (E - 1) = (z - x * R) ^ 2 / (E - 1) := by
      have h : x * R - u = E * (x * R - z) / (E - 1) := by
        rw [hu]
        field_simp
        ring
      rw [h]
      field_simp
      ring
    have h2 : 1 - Real.exp (-θ ^ 2 * T) = (Real.exp (θ ^ 2 * T) - 1) / Real.exp (θ ^ 2 * T) := by
      rw [sub_div, div_self (Real.exp_pos _).ne', neg_mul, Real.exp_neg, one_div]
    have h3 : Real.exp ((r - θ ^ 2) * T) = Real.exp (r * T) / Real.exp (θ ^ 2 * T) := by
      rw [sub_mul, Real.exp_sub]
    have h4 : Real.exp (2 * (r - θ ^ 2) * T)
        = Real.exp (r * T) ^ 2 / Real.exp (θ ^ 2 * T) ^ 2 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_sub]
      congr 1
      push_cast
      ring
    have h5 : x - c = (x * Real.exp (r * T) - g) / Real.exp (r * T) := by
      simp only [c]
      rw [neg_mul, Real.exp_neg]
      field_simp
    rw [hWT, variance_add_const hY2.aestronglyMeasurable, hYv, h4, h5, neg_sq]
    exact key (Real.exp_pos _).ne' (Real.exp_pos _).ne' hE.ne' (by rw [← h2, ← h3])

/-- **Continuous-time mean-variance selection** (Zhou and Li). Let the stock have the price
`S₀ exp((m - σ²/2) t + σ B_t)` for a Brownian motion `B` with continuous paths, `S₀ ≠ 0`, `σ ≠ 0`,
`m ≠ r` and `T > 0`, and let `θ = (m - r) / σ`. Among the square-integrable self-financing
strategies from `x` whose terminal wealth has the mean `z`, the least variance of the terminal
wealth is `(z - x e^{rT})² / (e^{θ² T} - 1)`. A strategy that attains it is in
`exists_feedback_strategy`. -/
theorem isLeast_variance (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hS₀ : S₀ ≠ 0) (hσ : σ ≠ 0) (hmr : m ≠ r) (hT : 0 < T)
    (x z : ℝ) :
    IsLeast {v | ∃ Δ ψ, IsSquareIntegrableStrategy hB S₀ m r σ T x Δ ψ ∧
        ∫ ω, wealth S₀ m r σ B Δ ψ T ω ∂μ = z ∧ v = Var[wealth S₀ m r σ B Δ ψ T; μ]}
      ((z - x * Real.exp (r * T)) ^ 2 / (Real.exp (((m - r) / σ) ^ 2 * T) - 1)) := by
  obtain ⟨Δ, ψ, h, -, hm, hv⟩ := exists_feedback_strategy hB hBc hS₀ hσ hmr hT x z
  refine ⟨⟨Δ, ψ, h, hm, hv.symm⟩, ?_⟩
  rintro _ ⟨Δ, ψ, h, rfl, rfl⟩
  have hθ : 0 < ((m - r) / σ) ^ 2 := sq_pos_of_ne_zero (div_ne_zero (sub_ne_zero.2 hmr) hσ)
  refine (div_le_iff₀' (sub_pos.2 (Real.one_lt_exp_iff.2 (mul_pos hθ hT)))).2 ?_
  exact h.sq_sub_le_mul_variance hBc hσ

end MathFinLib.ContinuousMeanVariance
