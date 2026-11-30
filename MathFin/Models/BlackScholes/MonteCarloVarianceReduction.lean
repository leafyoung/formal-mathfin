/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFin.Models.BlackScholes.MonteCarloPricer
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.StrongLaw

/-!
# Monte Carlo variance reduction: control variates and antithetic payoffs

The two classical variance-reduction schemes, stated and proved against the same
standard-normal ensemble machinery as `MathFin/Models/BlackScholes/MonteCarloPricer.lean`.
Both exploit a payoff whose mean is known: a control variate subtracts a scaled centered
draw of it from the sampled payoff, an antithetic payoff averages it against its reflection
in the draw.

* **Control variates.** the adjusted payoff
  `cvAdjustedPayoff β θ f h z = f z − β·h z + β·θ`, with `θ` the known mean of the control
  `h`, has the same mean as `f`. Its sample mean over an i.i.d. (indeed pairwise
  independent) standard-normal ensemble converges almost surely to `𝔼[f ∘ Z 0]`
  (`cv_consistency`, `cv_consistency_iid`); the Black–Scholes put sampled with the
  discounted terminal as control therefore converges to `bsP` itself
  (`bs_cv_consistency`). Its per-draw variance is the quadratic
  `Var[f] − 2β·cov[f, h] + β²·Var[h]` (`cv_variance`), minimized at the regression
  coefficient `β* = cov[f, h]/Var[h]`, where it is `Var[f]·(1 − ρ²)` with
  `ρ² = cov[f, h]²/(Var[f]·Var[h])` (`cv_variance_min`, `cv_variance_optimal_one_minus_rho_sq`).
* **Antithetic payoffs.** the per-draw average
  `antitheticPayoff h z = (h z + h (−z))/2` uses one draw for both halves of a pair, so
  the two halves are dependent; consistency survives because the pair averages over
  distinct draws are i.i.d. (`antithetic_consistency`, with mean `𝔼[h ∘ Z 0]` by the
  symmetry of the standard normal, `antithetic_mean_eq`). Its variance is
  `Var[h∘Z]/2 + cov[h∘Z, h∘(−Z)]/2` (`antithetic_variance`), and the covariance is
  nonpositive whenever `h` is monotone (`covariance_monotone_nonpos`, by symmetrizing
  against a second independent draw), so a monotone payoff's antithetic variance is at
  most half the crude one (`antithetic_variance_le`). The discounted terminal is
  nonconstant (`variance_pos` for it) and the put payoff is antitone
  (`payoff_antitone`, private), which discharges the monotone hypothesis for the put:
  its antithetic variance is at most half the crude variance
  (`bs_antithetic_variance_le`), and its antithetic estimator converges to `bsP`
  (`bs_antithetic_consistency`, `bs_antithetic_consistency_canonical`).

Scope: statements are per-draw variances (the sample-mean scaling `1/n` is not taken);
the ensemble theorems hypothesize their draws exactly as
`MathFin/Models/BlackScholes/MonteCarloPricer.lean` does, with the canonical-ensemble
instances discharging them. Monotonicity, not convexity, is the hypothesis for the
antithetic reduction: convexity alone does not force `cov[f∘Z, f∘(−Z)] ≤ 0`.

## Main definitions

* `cvAdjustedPayoff`: the control-variate adjusted payoff
  `f z − β·h z + β·θ` as a function of the draw.
* `cvEstimator`: the sample mean of adjusted payoffs over `n` draws.
* `antitheticPayoff`: the antithetic pair average `(h z + h (−z))/2` as a function of
  the draw.
* `antitheticEstimator`: the sample mean of antithetic payoffs over `n` draws.

## Main results

* `cv_consistency`, `cv_consistency_iid` — the control-variate estimator converges a.s.
  to `𝔼[f ∘ Z 0]` under pairwise independence (Etemadi) and full independence;
* `bs_cv_consistency`, `bs_cv_consistency_canonical` — the put sampled with the
  discounted terminal as control converges to `bsP K r σ S₀ T`;
* `cv_variance` — the per-draw variance `Var[f] − 2β·cov[f, h] + β²·Var[h]`;
* `cv_variance_min`, `cv_variance_optimal_one_minus_rho_sq` — at the optimal regression
  coefficient the variance is `Var[f] − cov²/Var[h] = Var[f]·(1 − ρ²)`;
* `antithetic_mean_eq`, `antithetic_consistency` — the antithetic estimator has the same
  mean as the crude one and converges a.s. to it;
* `antithetic_variance` — the antithetic variance
  `Var[h∘Z]/2 + cov[h∘Z, h∘(−Z)]/2`;
* `covariance_monotone_nonpos` — `cov[h∘Z, h∘(−Z)] ≤ 0` for monotone `h`, by
  symmetrization against a second independent draw;
* `antithetic_variance_le` — for monotone `h`, at most half the crude variance;
* `bs_antithetic_consistency`, `bs_antithetic_consistency_canonical`,
  `bs_antithetic_variance_le` — the Black–Scholes put instances.

## References

* [A. B. Owen, *Monte Carlo theory, methods and examples*][OwenMC], §8.2, §8.9
* [P. Glasserman, *Monte Carlo Methods in Financial Engineering*][Glasserman2003], §4.1, §4.2
* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], ch. 21

## Tags

Monte Carlo, variance reduction, control variate, antithetic variates, estimator
consistency, MSC 65C05, MSC 91G60, JEL C63
-/

@[expose] public section

namespace MathFin.MonteCarlo

open MeasureTheory ProbabilityTheory Real MathFin Filter Function
open scoped NNReal ENNReal Topology

/-! ### The control-variate adjusted payoff and estimator -/

/-- The control-variate adjusted payoff as a function of the draw:
`f z − β·h z + β·θ`, where `θ` is the known mean of the control `h` (Owen's
regression-estimator integrand, eq. 8.29 in his §8.9). -/
noncomputable def cvAdjustedPayoff (β θ : ℝ) (f h : ℝ → ℝ) (z : ℝ) : ℝ :=
  f z - β * h z + β * θ

/-- The control-variate estimator: the sample mean of adjusted payoffs over `n`
draws. -/
noncomputable def cvEstimator (β θ : ℝ) (f h : ℝ → ℝ) {Ω : Type*} (Z : ℕ → Ω → ℝ) (n : ℕ)
    (ω : Ω) : ℝ :=
  (∑ i ∈ Finset.range n, cvAdjustedPayoff β θ f h (Z i ω)) / (n : ℝ)

section ControlVariate

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Z : ℕ → Ω → ℝ} {f h g : ℝ → ℝ} {β θ : ℝ}

/-- The adjusted payoff is measurable whenever both payoffs are. -/
private lemma measurable_cvAdjustedPayoff (hf : Measurable f) (hh : Measurable h) :
    Measurable (cvAdjustedPayoff β θ f h) := by
  unfold cvAdjustedPayoff
  fun_prop

omit [IsProbabilityMeasure μ] in
/-- Any measurable function of the draw is identically distributed across the
ensemble: same law per draw, same sampled function. -/
private lemma identDistrib_comp_gaussian (hg : Measurable g)
    (hlaw : ∀ i : ℕ, HasLaw (Z i) (gaussianReal 0 1) μ) (i : ℕ) :
    IdentDistrib (fun ω ↦ g (Z i ω)) (fun ω ↦ g (Z 0 ω)) μ μ :=
  HasLaw.identDistrib
    (HasLaw.comp (Y := g)
      (⟨hg.aemeasurable, rfl⟩ : HasLaw g ((gaussianReal 0 1).map g) (gaussianReal 0 1))
      (hlaw i))
    (HasLaw.comp (Y := g)
      (⟨hg.aemeasurable, rfl⟩ : HasLaw g ((gaussianReal 0 1).map g) (gaussianReal 0 1))
      (hlaw 0))

/-- Integrability transfers along the ensemble through the adjusted payoff. -/
private lemma integrable_cvAdjustedPayoff (hf : Integrable (fun ω ↦ f (Z 0 ω)) μ)
    (hh : Integrable (fun ω ↦ h (Z 0 ω)) μ) (i : ℕ)
    (hid : IdentDistrib (fun ω ↦ f (Z i ω)) (fun ω ↦ f (Z 0 ω)) μ μ)
    (hid' : IdentDistrib (fun ω ↦ h (Z i ω)) (fun ω ↦ h (Z 0 ω)) μ μ) :
    Integrable (fun ω ↦ cvAdjustedPayoff β θ f h (Z i ω)) μ := by
  have hfi := hid.symm.integrable_snd hf
  have hhi := (hid'.symm.integrable_snd hh).const_mul β
  have h1 : Integrable (fun ω ↦ f (Z i ω) - β * h (Z i ω)) μ := hfi.sub hhi
  exact h1.add (integrable_const (β * θ))

/-- The mean of the adjusted payoff is the mean of `f`: the known-mean control
contributes nothing. -/
theorem integral_cvAdjustedPayoff_eq (hf : Integrable (fun ω ↦ f (Z 0 ω)) μ)
    (hh : Integrable (fun ω ↦ h (Z 0 ω)) μ) (hθ : ∫ ω, h (Z 0 ω) ∂μ = θ) :
    ∫ ω, cvAdjustedPayoff β θ f h (Z 0 ω) ∂μ = ∫ ω, f (Z 0 ω) ∂μ := by
  unfold cvAdjustedPayoff
  have hsub : Integrable (fun ω ↦ f (Z 0 ω) - β * h (Z 0 ω)) μ := hf.sub (hh.const_mul β)
  rw [integral_add hsub (integrable_const (β * θ)), integral_sub hf (hh.const_mul β),
    integral_const_mul, hθ]
  simp

/-- **Monte Carlo consistency of the control-variate estimator.**

Under only pairwise independence of the standard-normal ensemble (Etemadi's strong
law), the sample mean of the adjusted payoffs converges almost surely to `𝔼[f ∘ Z 0]`:
the known-mean control subtracts out. -/
theorem cv_consistency (hf : Measurable f) (hh : Measurable h)
    (hlaw : ∀ i : ℕ, HasLaw (Z i) (gaussianReal 0 1) μ)
    (hindep : _root_.Pairwise ((· ⟂ᵢ[μ] ·) on Z))
    (hfint : Integrable (fun ω ↦ f (Z 0 ω)) μ)
    (hhint : Integrable (fun ω ↦ h (Z 0 ω)) μ)
    (hθ : ∫ ω, h (Z 0 ω) ∂μ = θ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ cvEstimator β θ f h Z n ω) atTop
      (𝓝 (∫ ω, f (Z 0 ω) ∂μ)) := by
  have hmeas : Measurable (cvAdjustedPayoff β θ f h) := measurable_cvAdjustedPayoff hf hh
  have htrans : ∀ i : ℕ,
      IdentDistrib (fun ω ↦ cvAdjustedPayoff β θ f h (Z i ω))
        (fun ω ↦ cvAdjustedPayoff β θ f h (Z 0 ω)) μ μ :=
    fun i ↦ identDistrib_comp_gaussian hmeas hlaw i
  have hint : Integrable (fun ω ↦ cvAdjustedPayoff β θ f h (Z 0 ω)) μ :=
    integrable_cvAdjustedPayoff hfint hhint 0
      (identDistrib_comp_gaussian hf hlaw 0) (identDistrib_comp_gaussian hh hlaw 0)
  have hslln := strong_law_ae_real
    (X := fun i ↦ fun ω ↦ cvAdjustedPayoff β θ f h (Z i ω))
    hint (fun i j hij ↦ (hindep hij).comp hmeas hmeas) (fun i ↦ htrans i)
  filter_upwards [hslln] with ω hω
  rw [← integral_cvAdjustedPayoff_eq hfint hhint hθ]
  exact hω.congr fun _ ↦ rfl

/-- The full-independence specialization. -/
theorem cv_consistency_iid (hf : Measurable f) (hh : Measurable h)
    (hlaw : ∀ i : ℕ, HasLaw (Z i) (gaussianReal 0 1) μ) (hindep : iIndepFun Z μ)
    (hfint : Integrable (fun ω ↦ f (Z 0 ω)) μ)
    (hhint : Integrable (fun ω ↦ h (Z 0 ω)) μ)
    (hθ : ∫ ω, h (Z 0 ω) ∂μ = θ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ cvEstimator β θ f h Z n ω) atTop
      (𝓝 (∫ ω, f (Z 0 ω) ∂μ)) := by
  refine cv_consistency hf hh hlaw ?_ hfint hhint hθ
  intro i j hij
  exact hindep.indepFun hij

/-! ### The variance of the adjusted payoff -/

/-- **Variance of the control-variate payoff** (Owen §8.9, his variance of the
regression estimator without the `1/n`): for payoffs in `L²`,

  `Var[f − β·h + βθ] = Var[f] − 2β·cov[f, h] + β²·Var[h]`. -/
theorem cv_variance (hf : MemLp (fun ω ↦ f (Z 0 ω)) 2 μ)
    (hh : MemLp (fun ω ↦ h (Z 0 ω)) 2 μ) :
    Var[fun ω ↦ cvAdjustedPayoff β θ f h (Z 0 ω); μ]
      = Var[fun ω ↦ f (Z 0 ω); μ]
        - 2 * β * cov[fun ω ↦ f (Z 0 ω), fun ω ↦ h (Z 0 ω); μ]
        + β ^ 2 * Var[fun ω ↦ h (Z 0 ω); μ] := by
  unfold cvAdjustedPayoff
  have hmeas : AEStronglyMeasurable
      (fun ω ↦ f (Z 0 ω) - β * h (Z 0 ω)) μ := (hf.sub (hh.const_mul β)).aestronglyMeasurable
  rw [variance_add_const hmeas (β * θ), variance_fun_sub hf (hh.const_mul β),
    covariance_const_mul_right, variance_const_mul]
  ring

/-- **The variance at the optimal coefficient** (Owen §8.9): at the regression
coefficient `β* = cov[f∘Z, h∘Z]/Var[h∘Z]` (defined wherever `Var[h∘Z] > 0`), the
variance drops to `Var[f] − cov[f∘Z, h∘Z]²/Var[h∘Z]`. -/
theorem cv_variance_min (hf : MemLp (fun ω ↦ f (Z 0 ω)) 2 μ)
    (hh : MemLp (fun ω ↦ h (Z 0 ω)) 2 μ)
    (hVh : 0 < Var[fun ω ↦ h (Z 0 ω); μ]) :
    Var[fun ω ↦
        cvAdjustedPayoff
          (cov[fun ω ↦ f (Z 0 ω), fun ω ↦ h (Z 0 ω); μ] / Var[fun ω ↦ h (Z 0 ω); μ])
          θ f h (Z 0 ω); μ]
      = Var[fun ω ↦ f (Z 0 ω); μ]
        - cov[fun ω ↦ f (Z 0 ω), fun ω ↦ h (Z 0 ω); μ] ^ 2
          / Var[fun ω ↦ h (Z 0 ω); μ] := by
  rw [cv_variance hf hh]
  field_simp
  ring

/-- **The variance at the optimal coefficient, correlation form** (Owen §8.9, his
`Var(µ̂_βopt) = σ²(1 − ρ²)` without the `1/n`): `Var[f∘Z]·(1 − ρ²)`, where the
squared correlation is spelled `ρ² = cov[f∘Z, h∘Z]²/(Var[f∘Z]·Var[h∘Z])` (Mathlib
has no correlation object; the ratio is the squared correlation). -/
theorem cv_variance_optimal_one_minus_rho_sq (hf : MemLp (fun ω ↦ f (Z 0 ω)) 2 μ)
    (hh : MemLp (fun ω ↦ h (Z 0 ω)) 2 μ)
    (hVf : 0 < Var[fun ω ↦ f (Z 0 ω); μ]) (hVh : 0 < Var[fun ω ↦ h (Z 0 ω); μ]) :
    Var[fun ω ↦
        cvAdjustedPayoff
          (cov[fun ω ↦ f (Z 0 ω), fun ω ↦ h (Z 0 ω); μ] / Var[fun ω ↦ h (Z 0 ω); μ])
          θ f h (Z 0 ω); μ]
      = Var[fun ω ↦ f (Z 0 ω); μ]
        * (1 - cov[fun ω ↦ f (Z 0 ω), fun ω ↦ h (Z 0 ω); μ] ^ 2
          / (Var[fun ω ↦ f (Z 0 ω); μ] * Var[fun ω ↦ h (Z 0 ω); μ])) := by
  rw [cv_variance_min hf hh hVh]
  field_simp

end ControlVariate

/-! ### Antithetic payoffs -/

/-- The antithetic pair average of a payoff: `(h z + h (−z))/2`, one draw serving
both halves of the pair. -/
noncomputable def antitheticPayoff (h : ℝ → ℝ) (z : ℝ) : ℝ :=
  (h z + h (-z)) / 2

/-- The antithetic estimator: the sample mean of antithetic payoffs over `n`
draws. -/
noncomputable def antitheticEstimator (h : ℝ → ℝ) {Ω : Type*} (Z : ℕ → Ω → ℝ) (n : ℕ)
    (ω : Ω) : ℝ :=
  (∑ i ∈ Finset.range n, antitheticPayoff h (Z i ω)) / (n : ℝ)

section Antithetic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Z Z' : Ω → ℝ} {g : ℝ → ℝ}

omit [IsProbabilityMeasure μ] in
/-- The standard normal is invariant under negation: `−Z` is standard normal
whenever `Z` is. -/
private lemma hasLaw_neg (hlaw : HasLaw Z (gaussianReal 0 1) μ) :
    HasLaw (fun ω ↦ -Z ω) (gaussianReal 0 1) μ := by
  have h := gaussianReal_neg hlaw
  rw [show (-0 : ℝ) = 0 from by norm_num] at h
  exact h

omit [IsProbabilityMeasure μ] in
/-- A measurable function of the reflected draw is distributed like the function
of the draw itself. -/
private lemma identDistrib_neg_comp (hg : Measurable g)
    (hlaw : HasLaw Z (gaussianReal 0 1) μ) :
    IdentDistrib (fun ω ↦ g (-Z ω)) (fun ω ↦ g (Z ω)) μ μ :=
  HasLaw.identDistrib
    (HasLaw.comp (Y := g)
      (⟨hg.aemeasurable, rfl⟩ : HasLaw g ((gaussianReal 0 1).map g) (gaussianReal 0 1))
      (hasLaw_neg hlaw))
    (HasLaw.comp (Y := g)
      (⟨hg.aemeasurable, rfl⟩ : HasLaw g ((gaussianReal 0 1).map g) (gaussianReal 0 1))
      hlaw)

omit [IsProbabilityMeasure μ] in
/-- **The antithetic pair has the crude mean**: the reflected draw has the same
law, so averaging a pair has the mean of one half alone. -/
theorem antithetic_mean_eq (hg : Measurable g)
    (hlaw : HasLaw Z (gaussianReal 0 1) μ)
    (hint : Integrable (fun ω ↦ g (Z ω)) μ) :
    ∫ ω, antitheticPayoff g (Z ω) ∂μ = ∫ ω, g (Z ω) ∂μ := by
  have hid := identDistrib_neg_comp hg hlaw
  have hintneg := hid.symm.integrable_snd hint
  unfold antitheticPayoff
  rw [show (fun ω ↦ (g (Z ω) + g (-Z ω)) / 2)
        = fun ω ↦ (1 / 2) * (g (Z ω) + g (-Z ω)) from by funext ω; ring,
    integral_const_mul, integral_add hint hintneg, hid.integral_eq]
  ring

/-- **Variance of the antithetic payoff** (Owen §8.2, his eq. 8.3 without the
`1/n` and with the covariance spelled out): half the crude variance plus half the
reflection covariance,

  `Var[(g∘Z + g∘(−Z))/2] = Var[g∘Z]/2 + cov[g∘Z, g∘(−Z)]/2`. -/
theorem antithetic_variance (hg : Measurable g) (hlaw : HasLaw Z (gaussianReal 0 1) μ)
    (hm : MemLp (fun ω ↦ g (Z ω)) 2 μ) :
    Var[fun ω ↦ antitheticPayoff g (Z ω); μ]
      = Var[fun ω ↦ g (Z ω); μ] / 2
        + cov[fun ω ↦ g (Z ω), fun ω ↦ g (-Z ω); μ] / 2 := by
  have hmneg : MemLp (fun ω ↦ g (-Z ω)) 2 μ :=
    (identDistrib_neg_comp hg hlaw).symm.memLp_snd hm
  unfold antitheticPayoff
  rw [show (fun ω ↦ (g (Z ω) + g (-Z ω)) / 2)
        = fun ω ↦ (1 / 2) * (g (Z ω) + g (-Z ω)) from by funext ω; ring,
    variance_const_mul (1 / 2), variance_fun_add hm hmneg,
    (identDistrib_neg_comp hg hlaw).variance_eq]
  field_simp
  ring

/-- **Monotone payoffs antithetically anti-correlate**: for monotone `g` and two
independent standard-normal draws `Z, Z'` on the same space, the reflection
covariance is nonpositive. Symmetrizing against the second draw gives
`cov = ½·𝔼[(g∘Z − g∘Z')·(g∘(−Z) − g∘(−Z'))]`, and the integrand is nonpositive
pointwise: the first factor moves with the draw and the second against it. -/
theorem covariance_monotone_nonpos (hmono : Monotone g) (hg : Measurable g)
    (hlaw : HasLaw Z (gaussianReal 0 1) μ) (hlaw' : HasLaw Z' (gaussianReal 0 1) μ)
    (hindep : IndepFun Z Z' μ)
    (hm : MemLp (fun ω ↦ g (Z ω)) 2 μ) :
    cov[fun ω ↦ g (Z ω), fun ω ↦ g (-Z ω); μ] ≤ 0 := by
  have hidZZ' : IdentDistrib Z Z' μ μ := HasLaw.identDistrib hlaw hlaw'
  have hid : IdentDistrib (fun ω ↦ g (Z ω)) (fun ω ↦ g (Z' ω)) μ μ := hidZZ'.comp hg
  have hidneg : IdentDistrib (fun ω ↦ g (-Z ω)) (fun ω ↦ g (Z ω)) μ μ :=
    identDistrib_neg_comp hg hlaw
  have hidneg' : IdentDistrib (fun ω ↦ g (-Z' ω)) (fun ω ↦ g (Z ω)) μ μ :=
    (identDistrib_neg_comp hg hlaw').trans hid.symm
  have hmneg : MemLp (fun ω ↦ g (-Z ω)) 2 μ := hidneg.symm.memLp_snd hm
  have hmneg' : MemLp (fun ω ↦ g (-Z' ω)) 2 μ := hidneg'.symm.memLp_snd hm
  have hprod : Integrable (fun ω ↦ g (Z ω) * g (-Z ω)) μ := hm.integrable_mul hmneg
  have hc1 : Integrable (fun ω ↦ g (Z' ω) * g (-Z' ω)) μ :=
    (hid.memLp_snd hm).integrable_mul hmneg'
  have hc2 : Integrable (fun ω ↦ g (Z ω) * g (-Z' ω)) μ := hm.integrable_mul hmneg'
  have hc3 : Integrable (fun ω ↦ g (Z' ω) * g (-Z ω)) μ :=
    (hid.memLp_snd hm).integrable_mul hmneg
  have hindep1 : (fun ω ↦ g (Z ω)) ⟂ᵢ[μ] (fun ω ↦ g (-Z' ω)) :=
    hindep.comp hg (hg.comp measurable_id.neg)
  have hindep2 : (fun ω ↦ g (Z' ω)) ⟂ᵢ[μ] (fun ω ↦ g (-Z ω)) :=
    hindep.symm.comp hg (hg.comp measurable_id.neg)
  have hdiag : ∫ ω, g (Z' ω) * g (-Z' ω) ∂μ = ∫ ω, g (Z ω) * g (-Z ω) ∂μ := by
    have hdpair : IdentDistrib (fun ω ↦ g (Z' ω) * g (-Z' ω))
        (fun ω ↦ g (Z ω) * g (-Z ω)) μ μ :=
      hidZZ'.symm.comp (show Measurable (fun z : ℝ ↦ g z * g (-z)) by fun_prop)
    exact hdpair.integral_eq
  have hcross : ∫ ω, g (Z ω) * g (-Z' ω) ∂μ
      = (∫ ω, g (Z ω) ∂μ) * (∫ ω, g (Z ω) ∂μ) := by
    have h := hindep1.integral_mul_eq_mul_integral hm.aestronglyMeasurable
      hmneg'.aestronglyMeasurable
    rw [hidneg'.integral_eq] at h
    exact h
  have hcross2 : ∫ ω, g (Z' ω) * g (-Z ω) ∂μ
      = (∫ ω, g (Z ω) ∂μ) * (∫ ω, g (Z ω) ∂μ) := by
    have h := hindep2.integral_mul_eq_mul_integral (hid.memLp_snd hm).aestronglyMeasurable
      hmneg.aestronglyMeasurable
    rw [← hid.integral_eq, hidneg.integral_eq] at h
    exact h
  have hsym : ∀ ω : Ω, (g (Z ω) - g (Z' ω)) * (g (-Z ω) - g (-Z' ω))
      = (g (Z ω) * g (-Z ω) + g (Z' ω) * g (-Z' ω))
        - (g (Z ω) * g (-Z' ω) + g (Z' ω) * g (-Z ω)) := fun ω ↦ by ring
  have hintpair : Integrable
      (fun ω ↦ (g (Z ω) - g (Z' ω)) * (g (-Z ω) - g (-Z' ω))) μ := by
    have hA : MemLp (fun ω ↦ g (Z ω) - g (Z' ω)) 2 μ := hm.sub (hid.memLp_snd hm)
    have hB : MemLp (fun ω ↦ g (-Z ω) - g (-Z' ω)) 2 μ := hmneg.sub hmneg'
    exact hA.integrable_mul hB
  have hkey : cov[fun ω ↦ g (Z ω), fun ω ↦ g (-Z ω); μ]
      = (1 / 2) * ∫ ω, (g (Z ω) - g (Z' ω)) * (g (-Z ω) - g (-Z' ω)) ∂μ := by
    rw [covariance_eq_sub hm hmneg]
    change ∫ ω, g (Z ω) * g (-Z ω) ∂μ - (∫ ω, g (Z ω) ∂μ) * (∫ ω, g (-Z ω) ∂μ)
      = (1 / 2) * ∫ ω, (g (Z ω) - g (Z' ω)) * (g (-Z ω) - g (-Z' ω)) ∂μ
    have hexpand : ∫ ω, (g (Z ω) - g (Z' ω)) * (g (-Z ω) - g (-Z' ω)) ∂μ
        = 2 * (∫ ω, g (Z ω) * g (-Z ω) ∂μ
          - (∫ ω, g (Z ω) ∂μ) * (∫ ω, g (-Z ω) ∂μ)) := by
      have hI1 : Integrable
          (fun ω ↦ g (Z ω) * g (-Z ω) + g (Z' ω) * g (-Z' ω)) μ := hprod.add hc1
      have hI2 : Integrable
          (fun ω ↦ g (Z ω) * g (-Z' ω) + g (Z' ω) * g (-Z ω)) μ := hc2.add hc3
      have step1 : ∫ ω, (g (Z ω) - g (Z' ω)) * (g (-Z ω) - g (-Z' ω)) ∂μ
          = ∫ ω, (g (Z ω) * g (-Z ω) + g (Z' ω) * g (-Z' ω)
              - (g (Z ω) * g (-Z' ω) + g (Z' ω) * g (-Z ω))) ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by ring)
      have step2 : ∫ ω, (g (Z ω) * g (-Z ω) + g (Z' ω) * g (-Z' ω)
              - (g (Z ω) * g (-Z' ω) + g (Z' ω) * g (-Z ω))) ∂μ
          = ∫ ω, g (Z ω) * g (-Z ω) ∂μ + ∫ ω, g (Z' ω) * g (-Z' ω) ∂μ
            - (∫ ω, g (Z ω) * g (-Z' ω) ∂μ + ∫ ω, g (Z' ω) * g (-Z ω) ∂μ) := by
        rw [integral_sub hI1 hI2, integral_add hprod hc1, integral_add hc2 hc3]
      rw [step1, step2, hcross, hcross2, hdiag, hidneg.integral_eq]
      ring
    rw [hexpand]
    ring
  have hpt : ∀ ω : Ω,
      (g (Z ω) - g (Z' ω)) * (g (-Z ω) - g (-Z' ω)) ≤ 0 := by
    intro ω
    rcases le_total (Z' ω) (Z ω) with hle | hle
    · have e2 : -Z ω ≤ -Z' ω := by linarith
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith [hmono hle])
        (by linarith [hmono e2])
    · have e2 : -Z' ω ≤ -Z ω := by linarith
      rw [mul_comm]
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith [hmono e2])
        (by linarith [hmono hle])
  have hinteg_nonpos : ∫ ω, (g (Z ω) - g (Z' ω)) * (g (-Z ω) - g (-Z' ω)) ∂μ ≤ 0 := by
    have hneg : 0 ≤ ∫ ω, -((g (Z ω) - g (Z' ω)) * (g (-Z ω) - g (-Z' ω))) ∂μ :=
      integral_nonneg fun ω ↦ neg_nonneg.2 (hpt ω)
    rw [integral_neg] at hneg
    linarith
  rw [hkey]
  linarith

/-- Antitone payoffs anti-correlate with their reflections: the antitone case of
`covariance_monotone_nonpos`, by negating the payoff. -/
theorem covariance_antitone_nonpos (hanti : Antitone g) (hg : Measurable g)
    (hlaw : HasLaw Z (gaussianReal 0 1) μ) (hlaw' : HasLaw Z' (gaussianReal 0 1) μ)
    (hindep : IndepFun Z Z' μ)
    (hm : MemLp (fun ω ↦ g (Z ω)) 2 μ) :
    cov[fun ω ↦ g (Z ω), fun ω ↦ g (-Z ω); μ] ≤ 0 := by
  have hmono : Monotone (fun z : ℝ ↦ -g z) := fun a b hab ↦ by linarith [hanti hab]
  have h := covariance_monotone_nonpos hmono (by fun_prop) hlaw hlaw' hindep hm.neg
  rw [covariance_fun_neg_left, covariance_fun_neg_right] at h
  linarith

end Antithetic

/-! ### The antithetic estimator over an ensemble -/

section AntitheticEnsemble

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {Z : ℕ → Ω → ℝ} {g : ℝ → ℝ}

omit [IsProbabilityMeasure μ] in
/-- **Antithetic consistency**: the sample mean of antithetic payoffs converges
almost surely to the crude mean. The two halves of each pair share their draw, so
the sampled values are not independent; the pair averages over distinct draws are,
and Etemadi's strong law applies to them. -/
theorem antithetic_consistency (hg : Measurable g)
    (hlaw : ∀ i : ℕ, HasLaw (Z i) (gaussianReal 0 1) μ)
    (hindep : _root_.Pairwise ((· ⟂ᵢ[μ] ·) on Z))
    (hint : Integrable (fun ω ↦ g (Z 0 ω)) μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ antitheticEstimator g Z n ω) atTop
      (𝓝 (∫ ω, g (Z 0 ω) ∂μ)) := by
  have hmeas : Measurable (antitheticPayoff g) := by
    unfold antitheticPayoff
    fun_prop
  have hintneg := (identDistrib_neg_comp hg (hlaw 0)).symm.integrable_snd hint
  have hintpair : Integrable (fun ω ↦ antitheticPayoff g (Z 0 ω)) μ := by
    unfold antitheticPayoff
    exact hint.add hintneg |>.div_const 2
  have hslln := strong_law_ae_real
    (X := fun i ↦ fun ω ↦ antitheticPayoff g (Z i ω))
    hintpair (fun i j hij ↦ (hindep hij).comp hmeas hmeas)
    (fun i ↦ identDistrib_comp_gaussian hmeas hlaw i)
  filter_upwards [hslln] with ω hω
  rw [← antithetic_mean_eq hg (hlaw 0) hint]
  exact hω.congr fun _ ↦ rfl

/-- **Variance reduction for monotone payoffs**: a monotone payoff's antithetic
variance is at most half the crude variance. -/
theorem antithetic_variance_le (hmono : Monotone g) (hg : Measurable g)
    (hlaw : ∀ i : ℕ, HasLaw (Z i) (gaussianReal 0 1) μ)
    (hindep : iIndepFun Z μ)
    (hm : MemLp (fun ω ↦ g (Z 0 ω)) 2 μ) :
    Var[fun ω ↦ antitheticPayoff g (Z 0 ω); μ]
      ≤ Var[fun ω ↦ g (Z 0 ω); μ] / 2 := by
  rw [antithetic_variance hg (hlaw 0) hm]
  have hcov := covariance_monotone_nonpos hmono hg (hlaw 0) (hlaw 1)
    (hindep.indepFun (by omega)) hm
  linarith

/-- **Variance reduction for antitone payoffs**: the antitone form. A European
put's discounted payoff is antitone in its standard-normal draw, so this is the
case the Black-Scholes put lives in. -/
theorem antithetic_variance_le_antitone (hanti : Antitone g) (hg : Measurable g)
    (hlaw : ∀ i : ℕ, HasLaw (Z i) (gaussianReal 0 1) μ)
    (hindep : iIndepFun Z μ)
    (hm : MemLp (fun ω ↦ g (Z 0 ω)) 2 μ) :
    Var[fun ω ↦ antitheticPayoff g (Z 0 ω); μ]
      ≤ Var[fun ω ↦ g (Z 0 ω); μ] / 2 := by
  rw [antithetic_variance hg (hlaw 0) hm]
  have hcov := covariance_antitone_nonpos hanti hg (hlaw 0) (hlaw 1)
    (hindep.indepFun (by omega)) hm
  linarith

end AntitheticEnsemble

/-! ### The Black-Scholes put: the payoffs the scheme is used on -/

section BlackScholes

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {Z : ℕ → Ω → ℝ} {S_0 K r σ T : ℝ}

omit [IsProbabilityMeasure μ] in
/-- The discounted terminal is measurable as a function of the draw. -/
private lemma measurable_discountedTerminal :
    Measurable (fun z : ℝ ↦ Real.exp (-r * T) * bsTerminal S_0 r σ T z) := by
  unfold bsTerminal
  fun_prop

omit [IsProbabilityMeasure μ] in
/-- The discounted put payoff is antitone in the draw: the terminal is increasing
in the draw (for `σ√T ≥ 0` on a nonnegative spot), so `K − S_T` and its positive
part decrease. -/
private lemma antitone_payoff (r : ℝ) {S_0 K σ T : ℝ} (hS_0 : 0 ≤ S_0) (hσ : 0 ≤ σ)
    (_hT : 0 ≤ T) : Antitone (payoff S_0 K r σ T) := by
  intro a b hab
  have hν : 0 ≤ σ * Real.sqrt T := mul_nonneg hσ (Real.sqrt_nonneg T)
  have hterm : bsTerminal S_0 r σ T a ≤ bsTerminal S_0 r σ T b := by
    unfold bsTerminal
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hS_0
    exact add_le_add_right (mul_le_mul_of_nonneg_left hab hν) ((r - σ ^ 2 / 2) * T)
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  exact max_le_max (by linarith) le_rfl

omit [IsProbabilityMeasure μ] in
/-- The discounted terminal is identically distributed across the ensemble. -/
private lemma identDistrib_discountedTerminal
    (hlaw : ∀ i : ℕ, HasLaw (Z i) (gaussianReal 0 1) μ) (i : ℕ) :
    IdentDistrib
      (fun ω ↦ Real.exp (-r * T) * bsTerminal S_0 r σ T (Z i ω))
      (fun ω ↦ Real.exp (-r * T) * bsTerminal S_0 r σ T (Z 0 ω)) μ μ :=
  identDistrib_comp_gaussian measurable_discountedTerminal hlaw i

/-- **The control-variate estimator for the put converges to the put price**: with
the discounted terminal as control (`𝔼[e^{−rT}·S_T] = S₀`, the discounted forward,
by `integral_discountedTerminal_eq`), the adjusted sample mean converges almost
surely to `bsP K r σ S₀ T`. The crude payoff part is `consistency_iid` itself; the
control contributes its known mean and subtracts out. -/
theorem bs_cv_consistency (h : BSCallHyp μ S_0 K r σ T (Z 0))
    (hlaw : ∀ i : ℕ, HasLaw (Z i) (gaussianReal 0 1) μ)
    (hindep : iIndepFun Z μ) (β : ℝ) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun n ↦ cvEstimator β S_0 (payoff S_0 K r σ T)
        (fun z ↦ Real.exp (-r * T) * bsTerminal S_0 r σ T z) Z n ω)
      atTop (𝓝 (bsP K r σ S_0 T)) := by
  have hint : Integrable
      (fun ω ↦ Real.exp (-r * T) * bsTerminal S_0 r σ T (Z 0 ω)) μ :=
    integrable_discountedTerminal h
  have hctrl := strong_law_ae_real
    (X := fun i ↦ fun ω ↦ Real.exp (-r * T) * bsTerminal S_0 r σ T (Z i ω))
    hint
    (fun i j hij ↦ (hindep.indepFun hij).comp measurable_discountedTerminal
      measurable_discountedTerminal)
    (fun i ↦ identDistrib_discountedTerminal hlaw i)
  have hpayoff := consistency_iid h hlaw hindep
  have hsplit : ∀ (n : ℕ), 0 < n → ∀ (ω : Ω),
      cvEstimator β S_0 (payoff S_0 K r σ T)
        (fun z ↦ Real.exp (-r * T) * bsTerminal S_0 r σ T z) Z n ω
      = estimator S_0 K r σ T Z n ω - β *
          ((∑ i ∈ Finset.range n,
              Real.exp (-r * T) * bsTerminal S_0 r σ T (Z i ω)) / (n : ℝ) - S_0) := by
    intro n hn ω
    simp only [cvEstimator, estimator, cvAdjustedPayoff]
    have hn0 : (n : ℝ) ≠ 0 := by
      simpa using hn.ne'
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul, Finset.card_range]
    field_simp
    ring
  filter_upwards [hpayoff, hctrl] with ω hpay hctr
  rw [integral_discountedTerminal_eq h] at hctr
  have htend := hpay.sub ((hctr.sub_const S_0).const_mul β)
  have hlim : K * Real.exp (-r * T) * Phi (-(bsd2 S_0 K r σ T))
        - S_0 * Phi (-(bsd1 S_0 K r σ T)) - β * (S_0 - S_0)
      = bsP K r σ S_0 T := by
    simp [bsP, sub_self, sub_zero]
  rw [hlim] at htend
  exact htend.congr'
    (Filter.eventually_atTop.2 ⟨1, fun m hm ↦ (hsplit m (by omega) ω).symm⟩)

/-- **The antithetic estimator for the put converges to the put price**: the pair
average has the crude mean (the reflected draw has the same law), and Etemadi's
strong law applies to the i.i.d. pair averages. -/
theorem bs_antithetic_consistency (h : BSCallHyp μ S_0 K r σ T (Z 0))
    (hlaw : ∀ i : ℕ, HasLaw (Z i) (gaussianReal 0 1) μ)
    (hindep : iIndepFun Z μ) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun n ↦ antitheticEstimator (payoff S_0 K r σ T) Z n ω) atTop
      (𝓝 (bsP K r σ S_0 T)) := by
  have hpayoffmeas : Measurable (payoff S_0 K r σ T) := by
    unfold payoff bsTerminal
    fun_prop
  have hcons := antithetic_consistency hpayoffmeas hlaw
    (fun i j hij ↦ hindep.indepFun hij) (integrable_payoff h)
  have hmean : ∫ ω, payoff S_0 K r σ T (Z 0 ω) ∂μ = bsP K r σ S_0 T := by
    simpa only [bsP, neg_mul] using mean_eq_bsPut (Z := Z 0) h
  filter_upwards [hcons] with ω hω
  rw [← hmean]
  exact hω

/-- **Antithetic variance reduction for the put**: the discounted put payoff is
antitone in the draw (`antitone_payoff`), so its antithetic variance is at most
half the crude variance. -/
theorem bs_antithetic_variance_le (h : BSCallHyp μ S_0 K r σ T (Z 0))
    (hlaw : ∀ i : ℕ, HasLaw (Z i) (gaussianReal 0 1) μ)
    (hindep : iIndepFun Z μ) :
    Var[fun ω ↦ antitheticPayoff (payoff S_0 K r σ T) (Z 0 ω); μ]
      ≤ Var[fun ω ↦ payoff S_0 K r σ T (Z 0 ω); μ] / 2 := by
  obtain ⟨hS_0, hK, hσ, hT, hZ⟩ := h
  exact antithetic_variance_le_antitone (antitone_payoff r hS_0.le hσ.le hT.le)
    (by unfold payoff bsTerminal; fun_prop) hlaw hindep
    (memLp2_payoff ⟨hS_0, hK, hσ, hT, hlaw 0⟩)

/-- **Control-variate consistency for the put, on the canonical ensemble**: no
ensemble hypotheses, `S₀, K, σ, T > 0` only. -/
theorem bs_cv_consistency_canonical (hS_0 : 0 < S_0) (hK : 0 < K) (hσ : 0 < σ)
    (hT : 0 < T) (β : ℝ) :
    ∀ᵐ ω ∂canonicalEnsemble, Tendsto
      (fun n ↦ cvEstimator β S_0 (payoff S_0 K r σ T)
        (fun z ↦ Real.exp (-r * T) * bsTerminal S_0 r σ T z) (fun i ω ↦ ω i) n ω)
      atTop (𝓝 (bsP K r σ S_0 T)) :=
  bs_cv_consistency ⟨hS_0, hK, hσ, hT, hasLaw_canonical 0⟩ hasLaw_canonical
    iIndepFun_canonical β

/-- **Antithetic consistency for the put, on the canonical ensemble.** -/
theorem bs_antithetic_consistency_canonical (hS_0 : 0 < S_0) (hK : 0 < K) (hσ : 0 < σ)
    (hT : 0 < T) :
    ∀ᵐ ω ∂canonicalEnsemble, Tendsto
      (fun n ↦ antitheticEstimator (payoff S_0 K r σ T) (fun i ω ↦ ω i) n ω) atTop
      (𝓝 (bsP K r σ S_0 T)) :=
  bs_antithetic_consistency ⟨hS_0, hK, hσ, hT, hasLaw_canonical 0⟩ hasLaw_canonical
    iIndepFun_canonical

end BlackScholes

end MathFin.MonteCarlo
