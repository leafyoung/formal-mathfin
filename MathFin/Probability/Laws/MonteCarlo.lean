/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye, Raphael Coelho
-/
module

public import MathFin.Init
public import Mathlib.Probability.CentralLimitTheorem
public import Mathlib.Probability.StrongLaw
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance

/-!
# The Monte Carlo estimator: consistency and error bars

The estimator every simulation pricer is, in any measurable space of draws. For draws
`Z : ℕ → Ω → E` and a payoff `H : E → ℝ`, `sampleMean H Z n` is the average of the first `n`
sampled payoffs `H (Z i)`.

* **Consistency (strong law).** If the draws are pairwise independent, identically distributed, and
  `H ∘ Z 0` is integrable, the sample mean converges almost surely to `𝔼[H ∘ Z 0]`
  (`sampleMean_tendsto_ae`). This is Mathlib's Etemadi strong law (`strong_law_ae_real`): pairwise
  independence is all it uses.
* **Error bars (CLT).** If the draws are independent (`iIndepFun`) and identically distributed and
  `H ∘ Z 0` is in `L²`, then `√n · (sampleMean n − 𝔼[H ∘ Z 0])` converges in distribution to the
  centred normal law of variance `Var[H ∘ Z 0]` (`sampleMean_clt`; library form
  `sampleMean_clt_library`, Mathlib's `tendstoInDistribution_inv_sqrt_mul_sum_sub`). Unlike the
  strong law this needs full independence. A scheme whose draws are dependent, such as
  antithetic pairs, fits both parts once the draw is taken to be the pair and `H` the pair's
  average, since the pairs are independent and identically distributed — the antithetic section
  below makes that corollary explicit.
* **Antithetic pairs.** For a reflected draw (`ρ` the antithetic map, the draw law symmetric
  under `ρ`), the pair-average payoff `antitheticPairPayoff H ρ` estimates the same mean
  (`antitheticPairPayoff_integral_eq`); consistency at the pair (`antitheticPairPayoff_tendsto_ae`)
  and the CLT at the pair (`antitheticPairPayoff_clt`) are the two results above at that payoff;
  its variance splits as `Var[H]/2 + cov[H, H∘ρ]/2` (`antitheticPairPayoff_variance`), so a
  negatively correlated reflection cannot worsen the estimator
  (`antitheticPairPayoff_variance_le_half`), and a monotone payoff of a reflected real draw
  anticorrelates with its reflection (`covariance_monotone_neg_nonpos`, the antitone form
  `covariance_antitone_neg_nonpos`) — Owen's monotone safe harbor.

Nothing here knows about prices: the law of the draws, the payoff and the identification of
`𝔼[H ∘ Z 0]` with a price are the caller's. `MathFin/Models/BlackScholes/MonteCarloPricer.lean`
reads the standard normal draw and the Black–Scholes payoffs.

## Main definitions

* `MathFin.MonteCarlo.sampleMean`: the average of `n` sampled payoffs `H (Z i ω)`.
* `MathFin.MonteCarlo.antitheticPairPayoff`: the pair-average payoff `(H z + H (ρ z))/2` at a
  draw `z` and its antithetic image `ρ z`.

## Main results

* `MathFin.MonteCarlo.sampleMean_tendsto_ae`: almost-sure convergence to `𝔼[H ∘ Z 0]` under
  pairwise independence.
* `MathFin.MonteCarlo.sampleMean_clt_library`, `MathFin.MonteCarlo.sampleMean_clt`: the CLT, in
  Mathlib's form and in the desk form `√n · (sampleMean n − 𝔼) ⇒ 𝓝(0, Var)`.
* `MathFin.MonteCarlo.antitheticPairPayoff_integral_eq`: the pair-average payoff has the crude
  mean, for a draw law symmetric under the antithetic map.
* `MathFin.MonteCarlo.antitheticPairPayoff_tendsto_ae`: consistency at the pair, under pairwise
  independence of the pair draws.
* `MathFin.MonteCarlo.antitheticPairPayoff_clt`: the CLT at the pair, under full independence.
* `MathFin.MonteCarlo.antitheticPairPayoff_variance`: `Var[H~] = Var[H]/2 + cov[H, H∘ρ]/2`.
* `MathFin.MonteCarlo.antitheticPairPayoff_variance_le_half`: at most half the crude variance
  when the reflection anticorrelates.
* `MathFin.MonteCarlo.covariance_monotone_neg_nonpos`,
  `MathFin.MonteCarlo.covariance_antitone_neg_nonpos`: the monotone safe harbor,
  `cov[g∘W, g∘(-·)∘W] ≤ 0` for a symmetrically reflected real draw (two-copy argument).
* `MathFin.MonteCarlo.identDistrib_neg_of_gaussian`: the reflection symmetry of a Gaussian
  draw, discharging the safe harbor's symmetry hypothesis;
  `MathFin.MonteCarlo.covariance_monotone_neg_nonpos_gaussian` and
  `MathFin.MonteCarlo.covariance_antitone_neg_nonpos_gaussian` are the concrete instances.

## References

* [P. Glasserman, *Monte Carlo Methods in Financial Engineering*][Glasserman2003], §1.1; §1.1.2
* [A. B. Owen, *Monte Carlo theory, methods and examples*][OwenMC], §8.2
* [J. M. Hammersley and K. W. Morton, *A new Monte Carlo technique: antithetic
  variates*][HammersleyMorton1956]

## Tags

Monte Carlo, law of large numbers, central limit theorem, estimator consistency, sample mean,
antithetic variates, simulation pricing, MSC 65C05, MSC 60F15, MSC 60F05, JEL C63
-/

@[expose] public section

namespace MathFin.MonteCarlo

open MeasureTheory ProbabilityTheory Filter Function
open scoped Topology

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {mE : MeasurableSpace E} {μ : Measure Ω}
  {Z : ℕ → Ω → E} {H : E → ℝ}

/-- **The Monte Carlo sample mean**: the average of `n` payoffs `H (Z i)` of the draws `Z i`. -/
noncomputable def sampleMean (H : E → ℝ) (Z : ℕ → Ω → E) (n : ℕ) (ω : Ω) : ℝ :=
  (∑ i ∈ Finset.range n, H (Z i ω)) / (n : ℝ)

/-- **Monte Carlo consistency** (strong law, Etemadi's pairwise form): for pairwise independent,
identically distributed draws and a measurable payoff `H` with `H ∘ Z 0` integrable, the sample
mean converges almost surely to `𝔼[H ∘ Z 0]`. -/
theorem sampleMean_tendsto_ae (hH : Measurable H) (hint : Integrable (fun ω ↦ H (Z 0 ω)) μ)
    (hid : ∀ i, IdentDistrib (Z i) (Z 0) μ μ) (hindep : _root_.Pairwise ((· ⟂ᵢ[μ] ·) on Z)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ sampleMean H Z n ω) atTop (𝓝 (∫ ω', H (Z 0 ω') ∂μ)) :=
  strong_law_ae_real (X := fun i ω ↦ H (Z i ω)) hint
    (fun _ _ hij ↦ (hindep hij).comp hH hH) fun i ↦ (hid i).comp hH

/-- **Monte Carlo error bars**, library form: for independent, identically distributed draws and a
measurable payoff `H` with `H ∘ Z 0 ∈ L²`,
`(√n)⁻¹ · (∑_{i<n} H (Z i) − n · 𝔼[H ∘ Z 0]) ⇒ 𝓝(0, Var[H ∘ Z 0])` in distribution, against any
random variable `Y` of that Gaussian law. -/
theorem sampleMean_clt_library [IsProbabilityMeasure μ] (hH : Measurable H)
    (hL2 : MemLp (fun ω ↦ H (Z 0 ω)) 2 μ) (hid : ∀ i, IdentDistrib (Z i) (Z 0) μ μ)
    (hindep : iIndepFun Z μ) {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {μ' : Measure Ω'}
    [IsProbabilityMeasure μ'] {Y : Ω' → ℝ}
    (hY : HasLaw Y (gaussianReal 0 (Var[fun ω ↦ H (Z 0 ω); μ]).toNNReal) μ') :
    TendstoInDistribution
      (fun (n : ℕ) (ω : Ω) ↦ (Real.sqrt (n : ℝ))⁻¹ *
        (∑ i ∈ Finset.range n, H (Z i ω) - (n : ℝ) * ∫ ω', H (Z 0 ω') ∂μ))
      atTop Y (fun _ ↦ μ) μ' :=
  tendstoInDistribution_inv_sqrt_mul_sum_sub hY hL2 (hindep.comp (fun _ ↦ H) fun _ ↦ hH)
    fun i ↦ (hid i).comp hH

/-- **Monte Carlo error bars**, desk form: `√n · (sampleMean n − 𝔼[H ∘ Z 0]) ⇒ 𝓝(0, Var[H ∘ Z 0])`
in distribution, for independent, identically distributed draws and `H ∘ Z 0 ∈ L²`. The limit is
`gaussianReal 0 (Var[H ∘ Z 0; μ]).toNNReal`, not the standard normal. -/
theorem sampleMean_clt [IsProbabilityMeasure μ] (hH : Measurable H)
    (hL2 : MemLp (fun ω ↦ H (Z 0 ω)) 2 μ) (hid : ∀ i, IdentDistrib (Z i) (Z 0) μ μ)
    (hindep : iIndepFun Z μ) :
    TendstoInDistribution
      (fun (n : ℕ) (ω : Ω) ↦ Real.sqrt (n : ℝ) *
        (sampleMean H Z n ω - ∫ ω', H (Z 0 ω') ∂μ))
      atTop (id : ℝ → ℝ) (fun _ ↦ μ)
      (gaussianReal 0 (Var[fun ω ↦ H (Z 0 ω); μ]).toNNReal) := by
  have hlib := sampleMean_clt_library (μ' := gaussianReal 0
      (Var[fun ω ↦ H (Z 0 ω); μ]).toNNReal) (Y := (id : ℝ → ℝ))
    hH hL2 hid hindep ⟨by fun_prop, Measure.map_id⟩
  -- the library's integrand is the desk estimator: `(√n)⁻¹ · (s − n·m) = √n · (s/n − m)`
  have key (s m x : ℝ) (hx : 0 ≤ x) :
      (Real.sqrt x)⁻¹ * (s - x * m) = Real.sqrt x * (s / x - m) := by
    rcases eq_or_lt_of_le hx with h0 | hpos
    · subst h0
      simp
    have hx0 : x ≠ 0 := ne_of_gt hpos
    have hsx : Real.sqrt x ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
    field_simp [Real.mul_self_sqrt hx]
    rw [Real.sq_sqrt hx]
  refine TendstoInDistribution.congr (fun n ↦ ?_) Filter.EventuallyEq.rfl hlib
  filter_upwards with ω
  simp only [sampleMean]
  exact key _ _ _ (by positivity)

/-! ### Antithetic pairs

Antithetic sampling (Hammersley–Morton; Owen §8.2) replaces each payoff `H z` with the pair
average `(H z + H (ρ z))/2` at a reflected draw `ρ z`: one draw space, two evaluations. The
pair-averaged estimator is the sample mean of the pair-average payoff, to which the two results
above apply directly — the pairs, not the draws, are what have to be independent. What is new
here is the mean preservation, the variance identity, and the monotone safe harbor
`ρ = -` gives for a symmetric draw law. -/

variable {ρ : E → E}

/-- The antithetic pair-average payoff: `H` at a draw and at its antithetic image `ρ z`,
averaged. Owen's §8.2 reflected pair `(f(x), f(x̃))` with `x̃ − c = −(x − c)`, at the center
`c = 0` of a reflected draw space; `ρ` need not be involutive for what follows. -/
noncomputable def antitheticPairPayoff (H : E → ℝ) (ρ : E → E) (z : E) : ℝ :=
  (H z + H (ρ z)) / 2

private theorem measurable_antitheticPairPayoff (hH : Measurable H) (hρ : Measurable ρ) :
    Measurable (antitheticPairPayoff H ρ) := by
  have hEq : antitheticPairPayoff H ρ = fun x ↦ (1 / 2 : ℝ) * (H x + H (ρ x)) := by
    funext x
    simp only [antitheticPairPayoff]
    ring
  rw [hEq]
  exact Measurable.const_mul (hH.add (hH.comp hρ)) (1 / 2 : ℝ)

/-- The mean of the pair-average payoff is the mean of `H`: a symmetric draw makes the reflected
payoff an equal-mean copy. -/
theorem antitheticPairPayoff_integral_eq (hH : Measurable H)
    (hint : Integrable (fun ω ↦ H (Z 0 ω)) μ)
    (hsymm : IdentDistrib (fun ω ↦ ρ (Z 0 ω)) (fun ω ↦ Z 0 ω) μ μ) :
    ∫ ω, antitheticPairPayoff H ρ (Z 0 ω) ∂μ = ∫ ω, H (Z 0 ω) ∂μ := by
  have hρZ : IdentDistrib (fun ω ↦ H (ρ (Z 0 ω))) (fun ω ↦ H (Z 0 ω)) μ μ :=
    hsymm.comp hH
  have hintρ : Integrable (fun ω ↦ H (ρ (Z 0 ω))) μ := hρZ.symm.integrable_snd hint
  have hpairEq : (fun ω ↦ antitheticPairPayoff H ρ (Z 0 ω))
      = fun ω ↦ (1 / 2 : ℝ) * (H (Z 0 ω) + H (ρ (Z 0 ω))) := by
    funext ω
    simp only [antitheticPairPayoff]
    ring
  have hpair : Integrable (fun ω ↦ (1 / 2 : ℝ) * (H (Z 0 ω) + H (ρ (Z 0 ω)))) μ :=
    (hint.add hintρ).const_mul _
  rw [hpairEq, integral_const_mul, integral_add hint hintρ, hρZ.integral_eq]
  ring

/-- **Antithetic consistency** (the strong law at the pair): with independent, identically
distributed draws and a symmetric draw law under an antithetic map `ρ`, the pair-average
estimator — the sample mean of `antitheticPairPayoff H ρ` — converges almost surely to
`𝔼[H ∘ Z 0]`. Only pairwise independence of the pair draws is used (Etemadi). -/
theorem antitheticPairPayoff_tendsto_ae (hH : Measurable H) (hρ : Measurable ρ)
    (hint : Integrable (fun ω ↦ H (Z 0 ω)) μ)
    (hid : ∀ i, IdentDistrib (Z i) (Z 0) μ μ)
    (hindep : _root_.Pairwise ((· ⟂ᵢ[μ] ·) on Z))
    (hsymm : IdentDistrib (fun ω ↦ ρ (Z 0 ω)) (fun ω ↦ Z 0 ω) μ μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ sampleMean (antitheticPairPayoff H ρ) Z n ω) atTop
      (𝓝 (∫ ω', H (Z 0 ω') ∂μ)) := by
  have hpairMeas : Measurable (antitheticPairPayoff H ρ) :=
    measurable_antitheticPairPayoff hH hρ
  have hintρ : Integrable (fun ω ↦ H (ρ (Z 0 ω))) μ :=
    (hsymm.comp hH).symm.integrable_snd hint
  have hpairInt : Integrable (fun ω ↦ antitheticPairPayoff H ρ (Z 0 ω)) μ := by
    have hEq : (fun ω ↦ antitheticPairPayoff H ρ (Z 0 ω))
        = fun ω ↦ (1 / 2 : ℝ) * (H (Z 0 ω) + H (ρ (Z 0 ω))) := by
      funext ω
      simp only [antitheticPairPayoff]
      ring
    rw [hEq]
    exact (hint.add hintρ).const_mul _
  rw [← antitheticPairPayoff_integral_eq hH hint hsymm]
  exact sampleMean_tendsto_ae hpairMeas hpairInt hid hindep

/-- **Variance of the pair-average payoff** (Owen §8.2, his eq. 8.3 at $n = 2$: one pair of
evaluations, averaged): for a payoff in `L²` and a symmetric draw law under `ρ`,
`Var[(H + H∘ρ)/2] = Var[H]/2 + cov[H, H∘ρ]/2` — half the crude variance plus half the
payoff-reflection covariance. -/
theorem antitheticPairPayoff_variance [IsProbabilityMeasure μ] (hH : Measurable H)
    (hL2 : MemLp (fun ω ↦ H (Z 0 ω)) 2 μ)
    (hsymm : IdentDistrib (fun ω ↦ ρ (Z 0 ω)) (fun ω ↦ Z 0 ω) μ μ) :
    Var[fun ω ↦ antitheticPairPayoff H ρ (Z 0 ω); μ]
      = Var[fun ω ↦ H (Z 0 ω); μ] / 2
        + cov[fun ω ↦ H (Z 0 ω), fun ω ↦ H (ρ (Z 0 ω)); μ] / 2 := by
  have hρZ : IdentDistrib (fun ω ↦ H (ρ (Z 0 ω))) (fun ω ↦ H (Z 0 ω)) μ μ :=
    hsymm.comp hH
  have hL2ρ : MemLp (fun ω ↦ H (ρ (Z 0 ω))) 2 μ := hρZ.symm.memLp_snd hL2
  have hEq : (fun ω ↦ antitheticPairPayoff H ρ (Z 0 ω))
      = fun ω ↦ (1 / 2 : ℝ) * (H (Z 0 ω) + H (ρ (Z 0 ω))) := by
    funext ω
    simp only [antitheticPairPayoff]
    ring
  rw [hEq, variance_const_mul (X := fun ω ↦ H (Z 0 ω) + H (ρ (Z 0 ω))) (1 / 2 : ℝ) μ,
    variance_fun_add hL2 hL2ρ, hρZ.variance_eq]
  ring

/-- **Antithetic variance reduction**: a negatively correlated reflection cannot increase the
variance — when `H` and its reflected copy anticorrelate, the pair-average payoff's variance is
at most half the crude one (Owen §8.2's monotone safe harbor, the inequality under eq. 8.3). -/
theorem antitheticPairPayoff_variance_le_half [IsProbabilityMeasure μ] (hH : Measurable H)
    (hL2 : MemLp (fun ω ↦ H (Z 0 ω)) 2 μ)
    (hsymm : IdentDistrib (fun ω ↦ ρ (Z 0 ω)) (fun ω ↦ Z 0 ω) μ μ)
    (hcov : cov[fun ω ↦ H (Z 0 ω), fun ω ↦ H (ρ (Z 0 ω)); μ] ≤ 0) :
    Var[fun ω ↦ antitheticPairPayoff H ρ (Z 0 ω); μ]
      ≤ Var[fun ω ↦ H (Z 0 ω); μ] / 2 := by
  rw [antitheticPairPayoff_variance hH hL2 hsymm]
  linarith

/-- **The monotone safe harbor** (Owen §8.2): a monotone payoff `g` of a symmetrically
reflected real draw anticorrelates with its reflection, `cov[g∘W, g∘(-·)∘W] ≤ 0`. The two-copy
argument: `(g(X) − g(Y))·(g(−X) − g(−Y)) ≤ 0` pointwise by monotonicity, and its mean is twice
the covariance — hence nonpositive. The reflection symmetry enters only through the draw-level
identifiability `hsymm`, so any reflected law qualifies. -/
theorem covariance_monotone_neg_nonpos [IsProbabilityMeasure μ] {W : Ω → ℝ} {g : ℝ → ℝ}
    (hmono : Monotone g) (hg : Measurable g)
    (hsymm : IdentDistrib (fun ω ↦ -W ω) (fun ω ↦ W ω) μ μ)
    (hL2 : MemLp (fun ω ↦ g (W ω)) 2 μ) :
    cov[fun ω ↦ g (W ω), fun ω ↦ g (-W ω); μ] ≤ 0 := by
  -- a genuinely measurable representative `W` of the draw carries the same law
  have hWmeas : Measurable (hsymm.aemeasurable_snd.mk W) :=
    hsymm.aemeasurable_snd.measurable_mk
  have hWae : hsymm.aemeasurable_snd.mk W =ᵐ[μ] (W) :=
    (hsymm.aemeasurable_snd.ae_eq_mk).symm
  have hWlaw : HasLaw (hsymm.aemeasurable_snd.mk W) (μ.map W) μ :=
    ⟨hWmeas.aemeasurable, Measure.map_congr hWae⟩
  have hnegWae : (fun ω : Ω ↦ -(hsymm.aemeasurable_snd.mk W ω))
      =ᵐ[μ] fun ω ↦ -W ω := by
    filter_upwards [hWae] with ω hω
    simp only [hω]
  have hWnegLaw : HasLaw (fun ω ↦ -(hsymm.aemeasurable_snd.mk W ω)) (μ.map W) μ := by
    refine ⟨(hWmeas.neg).aemeasurable, ?_⟩
    rw [Measure.map_congr hnegWae]
    exact hsymm.map_eq
  -- the two independent copies on the product space
  have hUlaw : HasLaw (fun p : Ω × Ω ↦ hsymm.aemeasurable_snd.mk W p.1)
      (μ.map W) (μ.prod μ) := by
    refine ⟨(hWmeas.comp measurable_fst).aemeasurable, ?_⟩
    have h1 : (μ.prod μ).map (fun p : Ω × Ω ↦ hsymm.aemeasurable_snd.mk W p.1)
        = ((μ.prod μ).map (Prod.fst : Ω × Ω → Ω)).map (hsymm.aemeasurable_snd.mk W) :=
      (Measure.map_map hWmeas measurable_fst).symm
    rw [h1, Measure.map_fst_prod, measure_univ, one_smul, hWlaw.map_eq]
  have hVlaw : HasLaw (fun p : Ω × Ω ↦ hsymm.aemeasurable_snd.mk W p.2)
      (μ.map W) (μ.prod μ) := by
    refine ⟨(hWmeas.comp measurable_snd).aemeasurable, ?_⟩
    have h2 : (μ.prod μ).map (fun p : Ω × Ω ↦ hsymm.aemeasurable_snd.mk W p.2)
        = ((μ.prod μ).map (Prod.snd : Ω × Ω → Ω)).map (hsymm.aemeasurable_snd.mk W) :=
      (Measure.map_map hWmeas measurable_snd).symm
    rw [h2, Measure.map_snd_prod, measure_univ, one_smul, hWlaw.map_eq]
  have hUnegLaw : HasLaw (fun p : Ω × Ω ↦ -(hsymm.aemeasurable_snd.mk W p.1))
      (μ.map W) (μ.prod μ) := by
    refine ⟨((hWmeas.neg).comp measurable_fst).aemeasurable, ?_⟩
    have h3 : (μ.prod μ).map (fun p : Ω × Ω ↦ -(hsymm.aemeasurable_snd.mk W p.1))
        = ((μ.prod μ).map (Prod.fst : Ω × Ω → Ω)).map
            (fun ω : Ω ↦ -(hsymm.aemeasurable_snd.mk W ω)) :=
      (Measure.map_map hWmeas.neg measurable_fst).symm
    rw [h3, Measure.map_fst_prod, measure_univ, one_smul, Measure.map_congr hnegWae,
      hsymm.map_eq]
  have hVnegLaw : HasLaw (fun p : Ω × Ω ↦ -(hsymm.aemeasurable_snd.mk W p.2))
      (μ.map W) (μ.prod μ) := by
    refine ⟨((hWmeas.neg).comp measurable_snd).aemeasurable, ?_⟩
    have h4 : (μ.prod μ).map (fun p : Ω × Ω ↦ -(hsymm.aemeasurable_snd.mk W p.2))
        = ((μ.prod μ).map (Prod.snd : Ω × Ω → Ω)).map
            (fun ω : Ω ↦ -(hsymm.aemeasurable_snd.mk W ω)) :=
      (Measure.map_map hWmeas.neg measurable_snd).symm
    rw [h4, Measure.map_snd_prod, measure_univ, one_smul, Measure.map_congr hnegWae,
      hsymm.map_eq]
  have hUind : IndepFun (fun p : Ω × Ω ↦ hsymm.aemeasurable_snd.mk W p.1)
      (fun p : Ω × Ω ↦ hsymm.aemeasurable_snd.mk W p.2) (μ.prod μ) :=
    indepFun_prod hWmeas hWmeas
  -- identifiability scaffolding
  have hidUV : IdentDistrib (fun p : Ω × Ω ↦ hsymm.aemeasurable_snd.mk W p.1)
      (fun p : Ω × Ω ↦ hsymm.aemeasurable_snd.mk W p.2) (μ.prod μ) (μ.prod μ) :=
    HasLaw.identDistrib hUlaw hVlaw
  have hidUnegX : IdentDistrib
      (fun p : Ω × Ω ↦ -(hsymm.aemeasurable_snd.mk W p.1))
      (fun p : Ω × Ω ↦ hsymm.aemeasurable_snd.mk W p.1) (μ.prod μ) (μ.prod μ) :=
    HasLaw.identDistrib hUnegLaw hUlaw
  have hidVnegY : IdentDistrib
      (fun p : Ω × Ω ↦ -(hsymm.aemeasurable_snd.mk W p.2))
      (fun p : Ω × Ω ↦ hsymm.aemeasurable_snd.mk W p.2) (μ.prod μ) (μ.prod μ) :=
    HasLaw.identDistrib hVnegLaw hVlaw
  have hidU0 : IdentDistrib (fun p : Ω × Ω ↦ hsymm.aemeasurable_snd.mk W p.1)
      (W) (μ.prod μ) μ := HasLaw.identDistrib hUlaw ⟨hsymm.aemeasurable_snd, rfl⟩
  have hidPay : IdentDistrib
      (fun p : Ω × Ω ↦ g (hsymm.aemeasurable_snd.mk W p.1))
      (fun ω ↦ g (W ω)) (μ.prod μ) μ := hidU0.comp hg
  have hmPay : MemLp
      (fun p : Ω × Ω ↦ g (hsymm.aemeasurable_snd.mk W p.1)) 2 (μ.prod μ) :=
    hidPay.symm.memLp_snd hL2
  -- the core two-copy argument
  have hcore : ∀ X Y : Ω × Ω → ℝ, IdentDistrib X Y (μ.prod μ) (μ.prod μ) →
      IdentDistrib (fun p ↦ -X p) X (μ.prod μ) (μ.prod μ) →
      IdentDistrib (fun p ↦ -Y p) Y (μ.prod μ) (μ.prod μ) →
      IndepFun X Y (μ.prod μ) →
      MemLp (fun p ↦ g (X p)) 2 (μ.prod μ) →
      cov[fun p ↦ g (X p), fun p ↦ g (-X p); μ.prod μ] ≤ 0 := by
    intro X Y hidXY hXsymm hYsymm hindepXY hmX
    have hid : IdentDistrib (fun p ↦ g (X p)) (fun p ↦ g (Y p)) (μ.prod μ) (μ.prod μ) :=
      hidXY.comp hg
    have hidneg : IdentDistrib (fun p ↦ g (-X p)) (fun p ↦ g (X p)) (μ.prod μ) (μ.prod μ) :=
      hXsymm.comp hg
    have hidneg' : IdentDistrib (fun p ↦ g (-Y p)) (fun p ↦ g (X p)) (μ.prod μ) (μ.prod μ) :=
      (hYsymm.comp hg).trans hid.symm
    have hmneg : MemLp (fun p ↦ g (-X p)) 2 (μ.prod μ) := hidneg.symm.memLp_snd hmX
    have hmneg' : MemLp (fun p ↦ g (-Y p)) 2 (μ.prod μ) := hidneg'.symm.memLp_snd hmX
    have hpr : Integrable (fun p ↦ g (X p) * g (-X p)) (μ.prod μ) :=
      hmX.integrable_mul hmneg
    have hc1 : Integrable (fun p ↦ g (Y p) * g (-Y p)) (μ.prod μ) :=
      (hid.memLp_snd hmX).integrable_mul hmneg'
    have hc2 : Integrable (fun p ↦ g (X p) * g (-Y p)) (μ.prod μ) :=
      hmX.integrable_mul hmneg'
    have hc3 : Integrable (fun p ↦ g (Y p) * g (-X p)) (μ.prod μ) :=
      (hid.memLp_snd hmX).integrable_mul hmneg
    have hindep1 : (fun p ↦ g (X p)) ⟂ᵢ[μ.prod μ] (fun p ↦ g (-Y p)) :=
      hindepXY.comp hg (hg.comp measurable_id.neg)
    have hindep2 : (fun p ↦ g (Y p)) ⟂ᵢ[μ.prod μ] (fun p ↦ g (-X p)) :=
      hindepXY.symm.comp hg (hg.comp measurable_id.neg)
    have hdiag : ∫ p, g (Y p) * g (-Y p) ∂(μ.prod μ)
        = ∫ p, g (X p) * g (-X p) ∂(μ.prod μ) := by
      have hdpair : IdentDistrib (fun p ↦ g (Y p) * g (-Y p))
          (fun p ↦ g (X p) * g (-X p)) (μ.prod μ) (μ.prod μ) :=
        hidXY.symm.comp (show Measurable (fun z : ℝ ↦ g z * g (-z)) by fun_prop)
      exact hdpair.integral_eq
    have hcross : ∫ p, g (X p) * g (-Y p) ∂(μ.prod μ)
        = (∫ p, g (X p) ∂(μ.prod μ)) * (∫ p, g (X p) ∂(μ.prod μ)) := by
      have h := ProbabilityTheory.IndepFun.integral_mul_eq_mul_integral
        (μ := μ.prod μ) hindep1 hmX.aestronglyMeasurable hmneg'.aestronglyMeasurable
      rw [hidneg'.integral_eq] at h
      exact h
    have hcross2 : ∫ p, g (Y p) * g (-X p) ∂(μ.prod μ)
        = (∫ p, g (X p) ∂(μ.prod μ)) * (∫ p, g (X p) ∂(μ.prod μ)) := by
      have h := ProbabilityTheory.IndepFun.integral_mul_eq_mul_integral
        (μ := μ.prod μ) hindep2 (hid.memLp_snd hmX).aestronglyMeasurable
          hmneg.aestronglyMeasurable
      rw [← hid.integral_eq, hidneg.integral_eq] at h
      exact h
    have hkey : cov[fun p ↦ g (X p), fun p ↦ g (-X p); μ.prod μ]
        = (1 / 2) * ∫ p, (g (X p) - g (Y p)) * (g (-X p) - g (-Y p)) ∂(μ.prod μ) := by
      rw [covariance_eq_sub hmX hmneg]
      change ∫ p, g (X p) * g (-X p) ∂(μ.prod μ)
          - (∫ p, g (X p) ∂(μ.prod μ)) * (∫ p, g (-X p) ∂(μ.prod μ))
        = (1 / 2) * ∫ p, (g (X p) - g (Y p)) * (g (-X p) - g (-Y p)) ∂(μ.prod μ)
      have hexpand : ∫ p, (g (X p) - g (Y p)) * (g (-X p) - g (-Y p)) ∂(μ.prod μ)
          = 2 * (∫ p, g (X p) * g (-X p) ∂(μ.prod μ)
            - (∫ p, g (X p) ∂(μ.prod μ)) * (∫ p, g (-X p) ∂(μ.prod μ))) := by
        have hI1 : Integrable
            (fun p ↦ g (X p) * g (-X p) + g (Y p) * g (-Y p)) (μ.prod μ) := hpr.add hc1
        have hI2 : Integrable
            (fun p ↦ g (X p) * g (-Y p) + g (Y p) * g (-X p)) (μ.prod μ) := hc2.add hc3
        have step1 : ∫ p, (g (X p) - g (Y p)) * (g (-X p) - g (-Y p)) ∂(μ.prod μ)
            = ∫ p, (g (X p) * g (-X p) + g (Y p) * g (-Y p)
                - (g (X p) * g (-Y p) + g (Y p) * g (-X p))) ∂(μ.prod μ) :=
          integral_congr_ae (Filter.Eventually.of_forall fun p ↦ by ring)
        have step2 : ∫ p, (g (X p) * g (-X p) + g (Y p) * g (-Y p)
                - (g (X p) * g (-Y p) + g (Y p) * g (-X p))) ∂(μ.prod μ)
            = ∫ p, g (X p) * g (-X p) ∂(μ.prod μ) + ∫ p, g (Y p) * g (-Y p) ∂(μ.prod μ)
              - (∫ p, g (X p) * g (-Y p) ∂(μ.prod μ)
                + ∫ p, g (Y p) * g (-X p) ∂(μ.prod μ)) := by
          rw [integral_sub hI1 hI2, integral_add hpr hc1, integral_add hc2 hc3]
        rw [step1, step2, hcross, hcross2, hdiag, hidneg.integral_eq]
        ring
      rw [hexpand]
      ring
    have hpt : ∀ p : Ω × Ω,
        (g (X p) - g (Y p)) * (g (-X p) - g (-Y p)) ≤ 0 := by
      intro p
      rcases le_total (Y p) (X p) with hle | hle
      · have e2 : -X p ≤ -Y p := by linarith
        exact mul_nonpos_of_nonneg_of_nonpos (by linarith [hmono hle])
          (by linarith [hmono e2])
      · have e2 : -Y p ≤ -X p := by linarith
        rw [mul_comm]
        exact mul_nonpos_of_nonneg_of_nonpos (by linarith [hmono e2])
          (by linarith [hmono hle])
    have hinteg_nonpos :
        ∫ p, (g (X p) - g (Y p)) * (g (-X p) - g (-Y p)) ∂(μ.prod μ) ≤ 0 := by
      have hneg : 0 ≤ ∫ p,
          -((g (X p) - g (Y p)) * (g (-X p) - g (-Y p))) ∂(μ.prod μ) :=
        integral_nonneg fun p ↦ neg_nonneg.2 (hpt p)
      rw [integral_neg] at hneg
      linarith
    rw [hkey]
    linarith
  have hcov := hcore (fun p ↦ hsymm.aemeasurable_snd.mk W p.1)
    (fun p ↦ hsymm.aemeasurable_snd.mk W p.2) hidUV hidUnegX hidVnegY hUind hmPay
  -- transfer the covariance from the product space back to μ
  have hintfst : ∀ k : ℝ → ℝ, AEStronglyMeasurable k (μ.map W) →
      ∫ p : Ω × Ω, k (hsymm.aemeasurable_snd.mk W p.1) ∂(μ.prod μ)
        = ∫ ω, k (hsymm.aemeasurable_snd.mk W ω) ∂μ := fun k hk ↦
    (hUlaw.integral_comp hk).trans (hWlaw.integral_comp hk).symm
  have hprod : ∫ p : Ω × Ω,
        (fun z : ℝ ↦ g z * g (-z)) (hsymm.aemeasurable_snd.mk W p.1) ∂(μ.prod μ)
      = ∫ ω, g (W ω) * g (-W ω) ∂μ := by
    rw [hintfst (fun z : ℝ ↦ g z * g (-z))
      ((hg.mul (hg.comp measurable_id.neg)).aestronglyMeasurable)]
    exact integral_congr_ae
      (hWae.mono fun ω hω ↦ congrArg (fun z : ℝ ↦ g z * g (-z)) hω)
  have hgsingle : ∫ p : Ω × Ω,
        (fun z : ℝ ↦ g z) (hsymm.aemeasurable_snd.mk W p.1) ∂(μ.prod μ)
      = ∫ ω, g (W ω) ∂μ := by
    rw [hintfst (fun z : ℝ ↦ g z) hg.aestronglyMeasurable]
    exact integral_congr_ae (hWae.mono fun ω hω ↦ congrArg g hω)
  have hgneg : ∫ p : Ω × Ω,
        (fun z : ℝ ↦ g (-z)) (hsymm.aemeasurable_snd.mk W p.1) ∂(μ.prod μ)
      = ∫ ω, g (-W ω) ∂μ := by
    rw [hintfst (fun z : ℝ ↦ g (-z))
      (hg.comp measurable_id.neg).aestronglyMeasurable]
    exact integral_congr_ae
      (hWae.mono fun ω hω ↦ congrArg (fun z : ℝ ↦ g (-z)) hω)
  have hmnegU : MemLp (fun p : Ω × Ω ↦ g (-(hsymm.aemeasurable_snd.mk W p.1)))
      2 (μ.prod μ) := (hidUnegX.comp hg).symm.memLp_snd hmPay
  have hmnegW : MemLp (fun ω ↦ g (-W ω)) 2 μ := (hsymm.comp hg).symm.memLp_snd hL2
  have hkey : cov[fun p : Ω × Ω ↦ g (hsymm.aemeasurable_snd.mk W p.1),
      fun p : Ω × Ω ↦ g (-(hsymm.aemeasurable_snd.mk W p.1)); μ.prod μ]
      = cov[fun ω ↦ g (W ω), fun ω ↦ g (-W ω); μ] := by
    rw [covariance_eq_sub hmPay hmnegU, covariance_eq_sub hL2 hmnegW]
    change ∫ (p : Ω × Ω),
        (fun z : ℝ ↦ g z * g (-z)) (hsymm.aemeasurable_snd.mk W p.1) ∂(μ.prod μ)
      - (∫ (p : Ω × Ω), (fun z : ℝ ↦ g z) (hsymm.aemeasurable_snd.mk W p.1)
            ∂(μ.prod μ))
        * (∫ (p : Ω × Ω), (fun z : ℝ ↦ g (-z)) (hsymm.aemeasurable_snd.mk W p.1)
            ∂(μ.prod μ))
      = (∫ (ω : Ω), (fun z : ℝ ↦ g z * g (-z)) (W ω) ∂μ)
        - (∫ (ω : Ω), (fun z : ℝ ↦ g z) (W ω) ∂μ)
          * (∫ (ω : Ω), (fun z : ℝ ↦ g (-z)) (W ω) ∂μ)
    rw [hprod, hgsingle, hgneg]
  rw [← hkey]
  exact hcov

/-- The antitone form of the safe harbor: an antitone payoff anticorrelates with its reflected
copy the same way, by applying the monotone theorem to the reflected payoff `g ∘ (-·)`. A
discounted put payoff is the standard antitone instance; the `_gaussian` corollaries below are
the concrete discharges. -/
theorem covariance_antitone_neg_nonpos [IsProbabilityMeasure μ] {W : Ω → ℝ} {g : ℝ → ℝ}
    (hanti : Antitone g) (hg : Measurable g)
    (hsymm : IdentDistrib (fun ω ↦ -W ω) (fun ω ↦ W ω) μ μ)
    (hL2 : MemLp (fun ω ↦ g (W ω)) 2 μ) :
    cov[fun ω ↦ g (W ω), fun ω ↦ g (-W ω); μ] ≤ 0 := by
  have hsymmg : IdentDistrib (fun ω ↦ g (-W ω)) (fun ω ↦ g (W ω)) μ μ := hsymm.comp hg
  have hmono' : Monotone (fun z : ℝ ↦ g (-z)) := fun a b hab =>
    hanti (show -b ≤ -a by linarith)
  have h := covariance_monotone_neg_nonpos (μ := μ) (W := W) (g := fun z : ℝ ↦ g (-z))
    hmono' (hg.comp measurable_id.neg) hsymm (hsymmg.symm.memLp_snd hL2)
  have hfix : (fun ω ↦ (fun z : ℝ ↦ g (-z)) (-W ω)) = fun ω ↦ g (W ω) := by
    funext ω
    simp
  rw [hfix, covariance_comm] at h
  exact h

/-- A standard Gaussian draw is symmetric under negation: the reflection symmetry instance the
safe harbor's `hsymm` hypothesis asks for, from the law's own `gaussianReal_neg` (a Gaussian
with nonzero mean is symmetric about its mean, not under negation). -/
theorem identDistrib_neg_of_gaussian {W : Ω → ℝ} (hlaw : HasLaw W (gaussianReal 0 1) μ) :
    IdentDistrib (fun ω ↦ -W ω) (fun ω ↦ W ω) μ μ := by
  have hneg := gaussianReal_neg hlaw
  rw [neg_zero] at hneg
  exact HasLaw.identDistrib hneg hlaw

/-- **The safe harbor at a Gaussian draw**: the reflection instance of
`covariance_monotone_neg_nonpos` — for a standard Gaussian draw the reflection symmetry is the
law's own, so a monotone payoff of the draw anticorrelates with its negative. -/
theorem covariance_monotone_neg_nonpos_gaussian [IsProbabilityMeasure μ] {W : Ω → ℝ}
    {g : ℝ → ℝ} (hmono : Monotone g) (hg : Measurable g)
    (hlaw : HasLaw W (gaussianReal 0 1) μ) (hL2 : MemLp (fun ω ↦ g (W ω)) 2 μ) :
    cov[fun ω ↦ g (W ω), fun ω ↦ g (-W ω); μ] ≤ 0 := by
  have hsymm := identDistrib_neg_of_gaussian hlaw
  exact covariance_monotone_neg_nonpos hmono hg hsymm hL2

/-- The antitone form at a standard Gaussian draw: the instance a discounted put payoff lives
in — the put's discounted payoff is antitone in its draw. -/
theorem covariance_antitone_neg_nonpos_gaussian [IsProbabilityMeasure μ] {W : Ω → ℝ}
    {g : ℝ → ℝ} (hanti : Antitone g) (hg : Measurable g)
    (hlaw : HasLaw W (gaussianReal 0 1) μ) (hL2 : MemLp (fun ω ↦ g (W ω)) 2 μ) :
    cov[fun ω ↦ g (W ω), fun ω ↦ g (-W ω); μ] ≤ 0 := by
  have hsymm := identDistrib_neg_of_gaussian hlaw
  have hmono' : Monotone (fun z : ℝ ↦ g (-z)) := fun a b hab =>
    hanti (show -b ≤ -a by linarith)
  have h := covariance_monotone_neg_nonpos (μ := μ) (W := W) (g := fun z : ℝ ↦ g (-z))
    hmono' (hg.comp measurable_id.neg) hsymm
    ((hsymm.comp hg).symm.memLp_snd hL2)
  have hfix : (fun ω ↦ (fun z : ℝ ↦ g (-z)) (-W ω)) = fun ω ↦ g (W ω) := by
    funext ω
    simp
  rw [hfix, covariance_comm] at h
  exact h

/-- **Antithetic error bars**: the CLT at the pair. The pair draws are independent and
identically distributed, so `√n · (pair-mean_n − 𝔼[H∘Z 0])` converges in distribution to the
centred normal of variance `Var[antitheticPairPayoff H ρ ∘ Z 0]` — the variance the two results
above bound. -/
theorem antitheticPairPayoff_clt [IsProbabilityMeasure μ] (hH : Measurable H)
    (hρ : Measurable ρ) (hL2 : MemLp (fun ω ↦ H (Z 0 ω)) 2 μ)
    (hid : ∀ i, IdentDistrib (Z i) (Z 0) μ μ) (hindep : iIndepFun Z μ)
    (hsymm : IdentDistrib (fun ω ↦ ρ (Z 0 ω)) (fun ω ↦ Z 0 ω) μ μ) :
    TendstoInDistribution
      (fun (n : ℕ) (ω : Ω) ↦ Real.sqrt (n : ℝ) *
        (sampleMean (antitheticPairPayoff H ρ) Z n ω - ∫ ω', H (Z 0 ω') ∂μ))
      atTop (id : ℝ → ℝ) (fun _ ↦ μ)
      (gaussianReal 0
        (Var[fun ω ↦ antitheticPairPayoff H ρ (Z 0 ω); μ]).toNNReal) := by
  have hpairMeas : Measurable (antitheticPairPayoff H ρ) :=
    measurable_antitheticPairPayoff hH hρ
  have hL2ρ : MemLp (fun ω ↦ H (ρ (Z 0 ω))) 2 μ := (hsymm.comp hH).symm.memLp_snd hL2
  have hL2pair : MemLp (fun ω ↦ antitheticPairPayoff H ρ (Z 0 ω)) 2 μ := by
    have hEq : (fun ω ↦ antitheticPairPayoff H ρ (Z 0 ω))
        = fun ω ↦ (1 / 2 : ℝ) * (H (Z 0 ω) + H (ρ (Z 0 ω))) := by
      funext ω
      simp only [antitheticPairPayoff]
      ring
    rw [hEq]
    exact (hL2.add hL2ρ).const_mul _
  have hint : Integrable (fun ω ↦ H (Z 0 ω)) μ := hL2.integrable one_le_two
  rw [← antitheticPairPayoff_integral_eq hH hint hsymm]
  exact sampleMean_clt hpairMeas hL2pair hid hindep

end MathFin.MonteCarlo
