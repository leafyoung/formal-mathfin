/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFin.Models.BlackScholes.MonteCarloPricer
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

end Antithetic

/-! ### The antithetic estimator over an ensemble -/

section AntitheticEnsemble

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {Z : ℕ → Ω → ℝ}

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

end AntitheticEnsemble

end MathFin.MonteCarlo
