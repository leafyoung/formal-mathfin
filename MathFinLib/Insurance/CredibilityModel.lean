/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Kiezun, Raphael Coelho, Yang Ye
-/
module

public import MathFinLib.Choice.Portfolio.RegressionBeta
public import MathFinLib.Choice.Portfolio.SingleIndexModel
public import MathFinLib.Probability.Analysis.SnocEquiv
public import MathFinLib.Probability.Analysis.CondExpAgree
public import MathFinLib.Probability.Laws.FiniteWeights
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Kernel.Composition.Lemmas

/-!
# Bühlmann's credibility model on a general parameter space

A risk has a parameter `Θ` with prior law `π`. Given `Θ = θ`, its claims `X₁, …, Xₙ` are
independent with law `κ θ`, for a Markov kernel `κ`. The joint law is the kernel mixture
`π ⊗ₘ (θ ↦ Measure.pi fun _ ↦ κ θ)` (`claimsLaw`). The parameter space and the claim space are
arbitrary measurable spaces, and a claim has a size `v Xᵢ` with a second moment; the two identities
for the prediction of the next claim need only a mean. The formulas in this module write `Xᵢ` for
the size `v Xᵢ` where a number is meant.

Write `m(θ) = ∫ v dκ(θ)` for the hypothetical mean, `μ = E[m(Θ)]`, `a = Var m(Θ)` and
`s² = E[Var(v X | Θ)]`. The claim sizes are `m(Θ) + εᵢ`, where the shocks `εᵢ` are uncorrelated with
`m(Θ)` and with one another. This is Sharpe's single-index model with `m(Θ)` as the factor, so the
sample mean has variance `a + s²/n`, and the regression coefficient of `m(Θ)` on it is
`Z = n a / (n a + s²)`, which is `n / (n + s²/a)` when `a ≠ 0`.

Given the claims so far, the best prediction of the next one is `E[m(Θ) | X₁, …, Xₙ]`. For a
normal prior and normal claims it is affine in the sample mean `X̄`
(`Insurance/NormalNormalCredibility.lean`); in general it need not be. For `n ≥ 1` and `a ≠ 0`, the
credibility premium `μ + Z (X̄ - μ)` is its `L²` projection onto the affine functions of `X̄`: the
squared distance to any other affine function is the squared distance to the premium plus the
squared distance between the two.

## Main definitions

* `iidClaims`: the kernel `θ ↦ Measure.pi fun _ : Fin n ↦ κ θ`.
* `claimsLaw`: the joint law of the parameter and `n` claims.
* `hypotheticalMean`, `sampleMean`: `m(θ)` and `X̄`.
* `pastClaims`: the parameter and the first `n` of `n + 1` claims.
* `credibilityWeight`, `credibilityPremium`: `Z` and `μ + Z (X̄ - μ)`.

## Main results

* `claimsLaw_eq_ofWeights`: with finitely many parameters and claims, the joint law is the finite
  mixture with the weights `π {θ} ∏ᵢ κ θ {xᵢ}`.
* `integral_claim`, `integral_claim_mul_claim`: the means of one claim and of a product over two.
* `covariance_claim_claim`: two claims covary through the parameter only.
* `covariance_hypotheticalMean_shock`, `covariance_claim_shock_shock`, `variance_claim_shock`:
  the shocks are uncorrelated with `m(Θ)` and with one another, and have variance `s²`.
* `variance_sampleMean_claimsLaw`, `covariance_hypotheticalMean_sampleMean`: `Var X̄ = a + s²/n`
  and `Cov(m(Θ), X̄) = a`.
* `credibilityWeight_mem_Icc`, `tendsto_credibilityWeight`: `0 ≤ Z ≤ 1`, and `Z → 1` as `n → ∞`
  when `a ≠ 0`.
* `beta_hypotheticalMean_sampleMean`: `Cov(m(Θ), X̄) / Var X̄ = Z`.
* `credibilityPremium_mse_le`: the premium is the best affine predictor of `m(Θ)`.
* `condExp_nextClaim_of_parameter`: given the parameter and the past claims, the next claim has
  mean `m(Θ)`.
* `condExp_nextClaim`: `E[Xₙ₊₁ | X₁, …, Xₙ] = E[m(Θ) | X₁, …, Xₙ]`.
* `integral_sq_condExp_nextClaim_sub_affine`: the premium is the `L²` projection of
  `E[Xₙ₊₁ | X₁, …, Xₙ]` onto the affine functions of `X̄`.

## References

* [H. Bühlmann and A. Gisler, *A Course in Credibility Theory and its
  Applications*][BuhlmannGisler2005], §3.1
* [Sharpe, *A simplified model for portfolio analysis*][Sharpe1963]

## Tags

credibility, Bühlmann model, Markov kernel, conditional expectation, best affine predictor,
MSC 62P05, JEL G22
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

namespace MathFinLib

variable {Θ Ξ : Type*} {mΘ : MeasurableSpace Θ} {mΞ : MeasurableSpace Ξ} {n : ℕ}

/-- **The kernel of `n` claims**: the parameter `θ` goes to the law of `n` independent claims with
law `κ θ`. -/
noncomputable def iidClaims (n : ℕ) (κ : Kernel Θ Ξ) [IsMarkovKernel κ] :
    Kernel Θ (Fin n → Ξ) where
  toFun θ := Measure.pi fun _ ↦ κ θ
  measurable' := by
    refine .measure_of_isPiSystem_of_isProbabilityMeasure generateFrom_pi.symm isPiSystem_pi ?_
    rintro _ ⟨s, hs, rfl⟩
    simp_rw [Measure.pi_pi]
    exact Finset.measurable_prod _ fun i _ ↦ κ.measurable_coe (hs i (Set.mem_univ i))

lemma iidClaims_apply (κ : Kernel Θ Ξ) [IsMarkovKernel κ] (θ : Θ) :
    iidClaims n κ θ = Measure.pi fun _ ↦ κ θ := rfl

instance (κ : Kernel Θ Ξ) [IsMarkovKernel κ] : IsMarkovKernel (iidClaims n κ) :=
  ⟨fun θ ↦ by rw [iidClaims_apply]; infer_instance⟩

/-- **The credibility model**: the joint law of a parameter with prior `π` and of `n` claims that
are independent with law `κ θ` given the parameter `θ`. -/
noncomputable abbrev claimsLaw (n : ℕ) (π : Measure Θ) (κ : Kernel Θ Ξ) [IsMarkovKernel κ] :
    Measure (Θ × (Fin n → Ξ)) :=
  π ⊗ₘ iidClaims n κ

/-- **The finite mixture.** With finitely many parameters and claims, the joint law gives the point
`(θ, x)` the weight `π {θ} ∏ᵢ κ θ {xᵢ}`. -/
theorem claimsLaw_eq_ofWeights [Fintype Θ] [Fintype Ξ] [MeasurableSingletonClass Θ]
    [MeasurableSingletonClass Ξ] (π : Measure Θ) [IsFiniteMeasure π] (κ : Kernel Θ Ξ)
    [IsMarkovKernel κ] :
    claimsLaw n π κ
      = Measure.ofWeights Finset.univ fun ω ↦ π.real {ω.1} * ∏ i, (κ ω.1).real {ω.2 i} := by
  rw [← Measure.ofWeights_univ_real_singleton (claimsLaw n π κ)]
  congr with ⟨θ, x⟩
  rw [← Set.singleton_prod_singleton, measureReal_def,
    Measure.compProd_apply_prod (measurableSet_singleton _) (measurableSet_singleton _),
    lintegral_singleton, iidClaims_apply, Measure.pi_singleton, ENNReal.toReal_mul,
    ENNReal.toReal_prod, mul_comm]
  rfl

/-- The hypothetical mean `m(θ) = ∫ v dκ(θ)`: the mean claim size given the parameter. It is `0`,
without a meaning, at a `θ` where `v` is not integrable. -/
noncomputable def hypotheticalMean (κ : Kernel Θ Ξ) (v : Ξ → ℝ) (θ : Θ) : ℝ := ∫ ξ, v ξ ∂κ θ

/-- The sample mean `X̄ = n⁻¹ ∑ᵢ Xᵢ`. -/
noncomputable def sampleMean (n : ℕ) (v : Ξ → ℝ) (ω : Θ × (Fin n → Ξ)) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, v (ω.2 i)

/-- The credibility weight `Z = n a / (n a + s²)`, with `s² = E[Var(v X | Θ)]` and `a = Var m(Θ)`.
When the hypothetical means do not vary, `a = 0` and the weight is `0`. The value has a meaning only
when the claim size has a second moment, `MemLp v 2 (κ ∘ₘ π)`: Lean reads an infinite variance
as `0`. -/
noncomputable def credibilityWeight (n : ℕ) (π : Measure Θ) (κ : Kernel Θ Ξ) (v : Ξ → ℝ) : ℝ :=
  n * Var[hypotheticalMean κ v; π] / (n * Var[hypotheticalMean κ v; π] + ∫ θ, Var[v; κ θ] ∂π)

/-- When the hypothetical means vary, the credibility weight is `n / (n + s²/a)`. -/
lemma credibilityWeight_eq_div {π : Measure Θ} {κ : Kernel Θ Ξ} {v : Ξ → ℝ}
    (ha : Var[hypotheticalMean κ v; π] ≠ 0) :
    credibilityWeight n π κ v
      = n / (n + (∫ θ, Var[v; κ θ] ∂π) / Var[hypotheticalMean κ v; π]) := by
  rw [credibilityWeight, ← mul_div_mul_right (n : ℝ) _ ha, add_mul, div_mul_cancel₀ _ ha]

/-- The credibility weight lies in `[0, 1]`. -/
lemma credibilityWeight_mem_Icc (n : ℕ) (π : Measure Θ) (κ : Kernel Θ Ξ) (v : Ξ → ℝ) :
    credibilityWeight n π κ v ∈ Set.Icc 0 1 := by
  have ha := variance_nonneg (hypotheticalMean κ v) π
  have hs : 0 ≤ ∫ θ, Var[v; κ θ] ∂π := integral_nonneg fun _ ↦ variance_nonneg _ _
  exact ⟨by unfold credibilityWeight; positivity,
    div_le_one_of_le₀ (le_add_of_nonneg_right hs) (by positivity)⟩

/-- **As the claims accumulate the credibility weight tends to `1`**, when the hypothetical means
vary: the term `s²/n` in the variance of the sample mean diversifies away. -/
theorem tendsto_credibilityWeight {π : Measure Θ} {κ : Kernel Θ Ξ} {v : Ξ → ℝ}
    (ha : Var[hypotheticalMean κ v; π] ≠ 0) :
    Tendsto (fun n ↦ credibilityWeight n π κ v) atTop (𝓝 1) := by
  simpa only [credibilityWeight_eq_div ha] using tendsto_natCast_div_add_atTop _

/-- The credibility premium `μ + Z (X̄ - μ)`, with `μ = E[m(Θ)]`. -/
noncomputable def credibilityPremium (n : ℕ) (π : Measure Θ) (κ : Kernel Θ Ξ) (v : Ξ → ℝ)
    (ω : Θ × (Fin n → Ξ)) : ℝ :=
  π[hypotheticalMean κ v] + credibilityWeight n π κ v * (sampleMean n v ω - π[hypotheticalMean κ v])

variable {π : Measure Θ} [IsProbabilityMeasure π] {κ : Kernel Θ Ξ} [IsMarkovKernel κ] {v : Ξ → ℝ}

/-! ### One claim, two claims -/

/-- The parameter and one of the claims have the law `π ⊗ₘ κ`. -/
lemma measurePreserving_parameter_claim (i : Fin n) :
    MeasurePreserving (fun ω : Θ × (Fin n → Ξ) ↦ (ω.1, ω.2 i)) (claimsLaw n π κ) (π ⊗ₘ κ) := by
  refine ⟨by fun_prop, ?_⟩
  have h : (iidClaims n κ).map (Function.eval i) = κ := by
    ext1 θ
    rw [Kernel.map_apply _ (measurable_pi_apply i), iidClaims_apply]
    exact (measurePreserving_eval (fun _ : Fin n ↦ κ θ) i).map_eq
  conv_rhs => rw [← h, Measure.compProd_map (measurable_pi_apply i)]
  rfl

private lemma measurePreserving_claim (i : Fin n) :
    MeasurePreserving (fun ω : Θ × (Fin n → Ξ) ↦ ω.2 i) (claimsLaw n π κ) (κ ∘ₘ π) :=
  MeasurePreserving.comp ⟨measurable_snd, Measure.snd_compProd π κ⟩
    (measurePreserving_parameter_claim i)

/-- A claim of square-integrable size is square integrable under `claimsLaw`. -/
lemma memLp_claim (hv : MemLp v 2 (κ ∘ₘ π)) (i : Fin n) :
    MemLp (fun ω : Θ × (Fin n → Ξ) ↦ v (ω.2 i)) 2 (claimsLaw n π κ) :=
  hv.comp_measurePreserving (measurePreserving_claim i)

omit [IsMarkovKernel κ] in
private lemma measurable_hypotheticalMean (hvm : Measurable v) :
    Measurable (hypotheticalMean κ v) :=
  hvm.stronglyMeasurable.integral_kernel.measurable

/-- The hypothetical mean of a square-integrable claim is square integrable. -/
lemma memLp_hypotheticalMean (hvm : Measurable v) (hv : MemLp v 2 (κ ∘ₘ π)) :
    MemLp (hypotheticalMean κ v) 2 π := by
  have hm := measurable_hypotheticalMean (κ := κ) hvm
  have hsq := (hv.comp_measurePreserving ⟨measurable_snd, Measure.snd_compProd π κ⟩).integrable_sq
  refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 <|
    hsq.integral_compProd.mono' (hm.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [((Measure.integrable_compProd_iff hsq.aestronglyMeasurable).1 hsq).1] with θ hθ
  have h := variance_eq_sub ((memLp_two_iff_integrable_sq hvm.aestronglyMeasurable).2 hθ)
  have h0 := variance_nonneg v (κ θ)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  change (∫ ξ, v ξ ∂κ θ) ^ 2 ≤ ∫ ξ, v ξ ^ 2 ∂κ θ
  simp only [Pi.pow_apply] at h
  linarith

/-- The hypothetical mean of an integrable claim is integrable. -/
lemma integrable_hypotheticalMean (hv : Integrable v (κ ∘ₘ π)) :
    Integrable (hypotheticalMean κ v) π :=
  (MeasurePreserving.integrable_comp_of_integrable
    ⟨measurable_snd, Measure.snd_compProd π κ⟩ hv).integral_compProd

/-- A function of the parameter and one claim is integrated first over the claim. -/
private lemma integral_comp_parameter_claim {f : Θ × Ξ → ℝ} (hf : Integrable f (π ⊗ₘ κ))
    (i : Fin n) :
    ∫ ω, f (ω.1, ω.2 i) ∂claimsLaw n π κ = ∫ θ, ∫ ξ, f (θ, ξ) ∂κ θ ∂π :=
  ((measurePreserving_parameter_claim i).hasLaw.integral_comp hf.aestronglyMeasurable).trans
    (Measure.integral_compProd hf)

/-- Given the parameter, two claims are independent, so the mean of a product is the mean over the
parameter of the product of the conditional means. -/
lemma integral_claim_mul_claim {f g : Θ × Ξ → ℝ} (hfm : Measurable f) (hgm : Measurable g)
    (hf : MemLp f 2 (π ⊗ₘ κ)) (hg : MemLp g 2 (π ⊗ₘ κ)) {i j : Fin n} (hij : i ≠ j) :
    ∫ ω, f (ω.1, ω.2 i) * g (ω.1, ω.2 j) ∂claimsLaw n π κ
      = ∫ θ, (∫ ξ, f (θ, ξ) ∂κ θ) * ∫ ξ, g (θ, ξ) ∂κ θ ∂π := by
  have hi : Integrable (fun ω : Θ × (Fin n → Ξ) ↦ f (ω.1, ω.2 i) * g (ω.1, ω.2 j))
      (claimsLaw n π κ) :=
    (hf.comp_measurePreserving (measurePreserving_parameter_claim i)).integrable_mul
      (hg.comp_measurePreserving (measurePreserving_parameter_claim j))
  rw [Measure.integral_compProd hi]
  refine integral_congr_ae (.of_forall fun θ ↦ ?_)
  have hfθ : Measurable fun ξ ↦ f (θ, ξ) := hfm.comp measurable_prodMk_left
  have hgθ : Measurable fun ξ ↦ g (θ, ξ) := hgm.comp measurable_prodMk_left
  have hind := (iIndepFun_pi (μ := fun _ : Fin n ↦ κ θ) (X := fun _ ξ ↦ ξ)
    fun _ ↦ aemeasurable_id).indepFun hij
  simp only [iidClaims_apply]
  rw [hind.integral_fun_comp_mul_comp (measurable_pi_apply i).aemeasurable
    (measurable_pi_apply j).aemeasurable hfθ.aestronglyMeasurable hgθ.aestronglyMeasurable,
    integral_comp_eval (μ := fun _ : Fin n ↦ κ θ) (i := i) hfθ.aestronglyMeasurable,
    integral_comp_eval (μ := fun _ : Fin n ↦ κ θ) (i := j) hgθ.aestronglyMeasurable]

/-- The mean of a claim is the mean of its hypothetical mean. -/
lemma integral_claim (hv : Integrable v (κ ∘ₘ π)) (i : Fin n) :
    ∫ ω, v (ω.2 i) ∂claimsLaw n π κ = π[hypotheticalMean κ v] :=
  integral_comp_parameter_claim (MeasurePreserving.integrable_comp_of_integrable
    ⟨measurable_snd, Measure.snd_compProd π κ⟩ hv) i

/-- **Two claims covary through the parameter only**: the covariance of `f Xᵢ` and `g Xⱼ` is the
covariance of the conditional means `E[f X | Θ]` and `E[g X | Θ]`. -/
theorem covariance_claim_claim {f g : Ξ → ℝ} (hfm : Measurable f) (hgm : Measurable g)
    (hf : MemLp f 2 (κ ∘ₘ π)) (hg : MemLp g 2 (κ ∘ₘ π)) {i j : Fin n} (hij : i ≠ j) :
    cov[fun ω ↦ f (ω.2 i), fun ω ↦ g (ω.2 j); claimsLaw n π κ]
      = cov[hypotheticalMean κ f, hypotheticalMean κ g; π] := by
  rw [covariance_eq_sub (memLp_claim hf i) (memLp_claim hg j),
    covariance_eq_sub (memLp_hypotheticalMean hfm hf) (memLp_hypotheticalMean hgm hg),
    integral_claim (hf.integrable one_le_two), integral_claim (hg.integrable one_le_two)]
  congr 1
  exact integral_claim_mul_claim (hfm.comp measurable_snd) (hgm.comp measurable_snd)
    (hf.comp_measurePreserving ⟨measurable_snd, Measure.snd_compProd π κ⟩)
    (hg.comp_measurePreserving ⟨measurable_snd, Measure.snd_compProd π κ⟩) hij

/-! ### The single-index structure -/

private lemma measurePreserving_parameter :
    MeasurePreserving (Prod.fst : Θ × (Fin n → Ξ) → Θ) (claimsLaw n π κ) π :=
  ⟨measurable_fst, Measure.fst_compProd π _⟩

private lemma memLp_parameter (hvm : Measurable v) (hv : MemLp v 2 (κ ∘ₘ π)) :
    MemLp (fun ω : Θ × (Fin n → Ξ) ↦ hypotheticalMean κ v ω.1) 2 (claimsLaw n π κ) :=
  (memLp_hypotheticalMean hvm hv).comp_measurePreserving measurePreserving_parameter

/-- The hypothetical mean has the variance `a = Var m(Θ)` under the joint law. -/
lemma variance_hypotheticalMean_claimsLaw (hvm : Measurable v) :
    Var[fun ω ↦ hypotheticalMean κ v ω.1; claimsLaw n π κ] = Var[hypotheticalMean κ v; π] :=
  measurePreserving_parameter.variance_fun_comp (measurable_hypotheticalMean hvm).aemeasurable

/-- The shock of one claim, as a function of the parameter and the claim. -/
private noncomputable def claimShock (κ : Kernel Θ Ξ) (v : Ξ → ℝ) (q : Θ × Ξ) : ℝ :=
  v q.2 - hypotheticalMean κ v q.1

omit [IsMarkovKernel κ] in
private lemma measurable_claimShock (hvm : Measurable v) : Measurable (claimShock κ v) :=
  (hvm.comp measurable_snd).sub ((measurable_hypotheticalMean hvm).comp measurable_fst)

private lemma memLp_claimShock (hvm : Measurable v) (hv : MemLp v 2 (κ ∘ₘ π)) :
    MemLp (claimShock κ v) 2 (π ⊗ₘ κ) :=
  (hv.comp_measurePreserving ⟨measurable_snd, Measure.snd_compProd π κ⟩).sub <|
    (memLp_hypotheticalMean hvm hv).comp_measurePreserving
      ⟨measurable_fst, Measure.fst_compProd π κ⟩

private lemma integral_claimShock (θ : Θ) : ∫ ξ, claimShock κ v (θ, ξ) ∂κ θ = 0 := by
  by_cases h : Integrable v (κ θ)
  · simp [claimShock, integral_sub h (integrable_const _), hypotheticalMean]
  · simp [claimShock, hypotheticalMean, integral_undef h]

private lemma integral_claimShock_claimsLaw (hvm : Measurable v) (hv : MemLp v 2 (κ ∘ₘ π))
    (i : Fin n) : ∫ ω, claimShock κ v (ω.1, ω.2 i) ∂claimsLaw n π κ = 0 := by
  rw [integral_comp_parameter_claim ((memLp_claimShock hvm hv).integrable one_le_two)]
  simp [integral_claimShock]

private lemma memLp_shock (hvm : Measurable v) (hv : MemLp v 2 (κ ∘ₘ π)) (i : Fin n) :
    MemLp (fun ω : Θ × (Fin n → Ξ) ↦ v (ω.2 i) - hypotheticalMean κ v ω.1) 2 (claimsLaw n π κ) :=
  (memLp_claimShock hvm hv).comp_measurePreserving (measurePreserving_parameter_claim i)

/-- The shock `v Xᵢ - m(Θ)` is uncorrelated with the hypothetical mean `m(Θ)`. -/
theorem covariance_hypotheticalMean_shock (hvm : Measurable v) (hv : MemLp v 2 (κ ∘ₘ π))
    (i : Fin n) :
    cov[fun ω ↦ hypotheticalMean κ v ω.1, fun ω ↦ v (ω.2 i) - hypotheticalMean κ v ω.1;
      claimsLaw n π κ] = 0 := by
  have h : Integrable (fun q : Θ × Ξ ↦ hypotheticalMean κ v q.1 * claimShock κ v q) (π ⊗ₘ κ) :=
    ((memLp_hypotheticalMean hvm hv).comp_measurePreserving
      ⟨measurable_fst, Measure.fst_compProd π κ⟩).integrable_mul (memLp_claimShock hvm hv)
  rw [covariance_eq_sub (memLp_parameter hvm hv) (memLp_shock hvm hv i),
    show ∫ ω, v (ω.2 i) - hypotheticalMean κ v ω.1 ∂claimsLaw n π κ = 0 from
      integral_claimShock_claimsLaw hvm hv i, mul_zero, sub_zero]
  refine (integral_comp_parameter_claim h i).trans ?_
  simp [integral_const_mul, integral_claimShock]

/-- The shocks of two claims are uncorrelated. -/
theorem covariance_claim_shock_shock (hvm : Measurable v) (hv : MemLp v 2 (κ ∘ₘ π))
    {i j : Fin n} (hij : i ≠ j) :
    cov[fun ω ↦ v (ω.2 i) - hypotheticalMean κ v ω.1,
      fun ω ↦ v (ω.2 j) - hypotheticalMean κ v ω.1; claimsLaw n π κ] = 0 := by
  have hm := measurable_claimShock (κ := κ) hvm
  have h2 := memLp_claimShock hvm hv
  rw [covariance_eq_sub (memLp_shock hvm hv i) (memLp_shock hvm hv j),
    show ∫ ω, v (ω.2 i) - hypotheticalMean κ v ω.1 ∂claimsLaw n π κ = 0 from
      integral_claimShock_claimsLaw hvm hv i, zero_mul, sub_zero]
  refine (integral_claim_mul_claim hm hm h2 h2 hij).trans ?_
  simp [integral_claimShock]

/-- The variance of a shock is the expected process variance `s² = E[Var(v X | Θ)]`. -/
theorem variance_claim_shock (hvm : Measurable v) (hv : MemLp v 2 (κ ∘ₘ π)) (i : Fin n) :
    Var[fun ω ↦ v (ω.2 i) - hypotheticalMean κ v ω.1; claimsLaw n π κ] = ∫ θ, Var[v; κ θ] ∂π := by
  have h := (memLp_claimShock hvm hv).integrable_sq
  rw [variance_of_integral_eq_zero (memLp_shock hvm hv i).aemeasurable
    (integral_claimShock_claimsLaw hvm hv i)]
  refine (integral_comp_parameter_claim h i).trans ?_
  exact integral_congr_ae (.of_forall fun θ ↦ (variance_eq_integral hvm.aemeasurable).symm)

omit [IsMarkovKernel κ] in
private lemma sampleMean_eq_sum :
    sampleMean n v = ∑ i : Fin n, ((1 : ℝ) / n) • ((1 : ℝ) •
      (fun ω : Θ × (Fin n → Ξ) ↦ hypotheticalMean κ v ω.1)
        + fun ω ↦ v (ω.2 i) - hypotheticalMean κ v ω.1) := by
  funext ω
  simp [sampleMean, Finset.mul_sum, ← mul_add]

/-- The sample mean of square-integrable claims is square integrable. -/
lemma memLp_sampleMean (hv : MemLp v 2 (κ ∘ₘ π)) :
    MemLp (sampleMean n v) 2 (claimsLaw n π κ) :=
  (memLp_finsetSum _ fun i _ ↦ memLp_claim hv i).const_mul _

/-- The sample mean has the collective mean `μ = E[m(Θ)]`. -/
lemma integral_sampleMean_claimsLaw (hv : Integrable v (κ ∘ₘ π)) (hn : 0 < n) :
    ∫ ω, sampleMean n v ω ∂claimsLaw n π κ = π[hypotheticalMean κ v] := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  simp only [sampleMean]
  have hi (i : Fin n) : Integrable (fun ω : Θ × (Fin n → Ξ) ↦ v (ω.2 i)) (claimsLaw n π κ) :=
    (measurePreserving_claim i).integrable_comp_of_integrable hv
  rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hi i]
  simp only [integral_claim hv, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- **The variance of the sample mean** is `a + s²/n`: the variance of the equal-weight portfolio in
the single-index model with factor `m(Θ)`. -/
theorem variance_sampleMean_claimsLaw (hvm : Measurable v) (hv : MemLp v 2 (κ ∘ₘ π)) (hn : 0 < n) :
    Var[sampleMean n v; claimsLaw n π κ]
      = Var[hypotheticalMean κ v; π] + (∫ θ, Var[v; κ θ] ∂π) / n := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [sampleMean_eq_sum (κ := κ), variance_singleIndex_portfolio (fun _ : Fin n ↦ (1 : ℝ) / n)
    (fun _ ↦ 1) (√Var[hypotheticalMean κ v; π]) (memLp_parameter hvm hv) (memLp_shock hvm hv)
    (covariance_hypotheticalMean_shock hvm hv)
    (fun _ _ ↦ covariance_claim_shock_shock hvm hv)
    (by rw [variance_hypotheticalMean_claimsLaw hvm, Real.sq_sqrt (variance_nonneg _ _)])]
  simp only [variance_claim_shock hvm hv, Real.sq_sqrt (variance_nonneg _ _), Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  field_simp

/-- The covariance of the hypothetical mean with the sample mean is `a = Var m(Θ)`. -/
theorem covariance_hypotheticalMean_sampleMean (hvm : Measurable v) (hv : MemLp v 2 (κ ∘ₘ π))
    (hn : 0 < n) :
    cov[fun ω ↦ hypotheticalMean κ v ω.1, sampleMean n v; claimsLaw n π κ]
      = Var[hypotheticalMean κ v; π] := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hm := memLp_parameter (n := n) hvm hv
  rw [sampleMean_eq_sum (κ := κ),
    covariance_sum_right (fun i ↦ ((hm.const_smul _).add (memLp_shock hvm hv i)).const_smul _) hm]
  simp only [covariance_smul_right, one_smul, covariance_add_right hm hm (memLp_shock hvm hv _),
    covariance_hypotheticalMean_shock hvm hv, add_zero, covariance_self hm.aemeasurable,
    variance_hypotheticalMean_claimsLaw hvm,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-! ### The credibility premium -/

private lemma variance_sampleMean_claimsLaw_ne_zero (hvm : Measurable v) (hv : MemLp v 2 (κ ∘ₘ π))
    (hn : 0 < n) (ha : Var[hypotheticalMean κ v; π] ≠ 0) :
    Var[sampleMean n v; claimsLaw n π κ] ≠ 0 := by
  rw [variance_sampleMean_claimsLaw hvm hv hn]
  have ha' := (variance_nonneg (hypotheticalMean κ v) π).lt_of_ne' ha
  have hs : 0 ≤ ∫ θ, Var[v; κ θ] ∂π := integral_nonneg fun _ ↦ variance_nonneg _ _
  positivity

/-- **The credibility weight is a regression coefficient**: `Cov(m(Θ), X̄) / Var X̄ = Z`. -/
theorem beta_hypotheticalMean_sampleMean (hvm : Measurable v) (hv : MemLp v 2 (κ ∘ₘ π))
    (hn : 0 < n) (ha : Var[hypotheticalMean κ v; π] ≠ 0) :
    beta cov[fun ω ↦ hypotheticalMean κ v ω.1, sampleMean n v; claimsLaw n π κ]
      Var[sampleMean n v; claimsLaw n π κ] = credibilityWeight n π κ v := by
  have hpos := variance_sampleMean_claimsLaw_ne_zero hvm hv hn ha
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [variance_sampleMean_claimsLaw hvm hv hn] at hpos
  rw [beta, covariance_hypotheticalMean_sampleMean hvm hv hn,
    variance_sampleMean_claimsLaw hvm hv hn, credibilityWeight]
  field_simp

/-- **Bühlmann's credibility premium is the best affine predictor** of the hypothetical mean: no
affine function `c + b X̄` of the sample mean has a smaller mean squared error than
`μ + Z (X̄ - μ)`. -/
theorem credibilityPremium_mse_le (hvm : Measurable v) (hv : MemLp v 2 (κ ∘ₘ π)) (hn : 0 < n)
    (ha : Var[hypotheticalMean κ v; π] ≠ 0) (c b : ℝ) :
    ∫ ω, (hypotheticalMean κ v ω.1 - credibilityPremium n π κ v ω) ^ 2 ∂claimsLaw n π κ
      ≤ ∫ ω, (hypotheticalMean κ v ω.1 - (c + b * sampleMean n v ω)) ^ 2 ∂claimsLaw n π κ := by
  have h := integral_sq_affine_le (memLp_parameter hvm hv) (memLp_sampleMean hv)
    (variance_sampleMean_claimsLaw_ne_zero hvm hv hn ha) c b
  rwa [beta_hypotheticalMean_sampleMean hvm hv hn ha,
    integral_sampleMean_claimsLaw (hv.integrable one_le_two) hn,
    show ∫ ω, hypotheticalMean κ v ω.1 ∂claimsLaw n π κ = π[hypotheticalMean κ v] from
      measurePreserving_parameter.hasLaw.integral_comp
        (measurable_hypotheticalMean hvm).aestronglyMeasurable] at h

/-! ### The next claim -/

/-- The parameter and the first `n` of `n + 1` claims. -/
def pastClaims (ω : Θ × (Fin (n + 1) → Ξ)) : Θ × (Fin n → Ξ) := (ω.1, fun i ↦ ω.2 i.castSucc)

private lemma measurable_pastClaims :
    Measurable (pastClaims : Θ × (Fin (n + 1) → Ξ) → Θ × (Fin n → Ξ)) := by
  unfold pastClaims
  fun_prop

/-- Given the parameter, the last claim is independent of the others. -/
private lemma integral_past_mul_last (θ : Θ) (f : (Fin n → Ξ) → ℝ) (g : Ξ → ℝ) :
    ∫ x, f (fun i ↦ x i.castSucc) * g (x (Fin.last n)) ∂iidClaims (n + 1) κ θ
      = (∫ x, f x ∂iidClaims n κ θ) * ∫ ξ, g ξ ∂κ θ := by
  rw [iidClaims_apply, iidClaims_apply,
    ← (measurePreserving_snocEquiv n (κ θ)).integral_comp', ← integral_prod_mul]
  simp only [snocEquiv_apply, Fin.snoc_castSucc, Fin.snoc_last]

/-- Dropping the last claim of `n + 1` leaves the model with `n` claims. -/
lemma measurePreserving_pastClaims :
    MeasurePreserving pastClaims (claimsLaw (n + 1) π κ) (claimsLaw n π κ) := by
  refine ⟨measurable_pastClaims, ?_⟩
  have hinit : Measurable fun (x : Fin (n + 1) → Ξ) (i : Fin n) ↦ x i.castSucc := by fun_prop
  have h : (iidClaims (n + 1) κ).map (fun x (i : Fin n) ↦ x i.castSucc) = iidClaims n κ := by
    ext1 θ
    rw [Kernel.map_apply _ hinit, iidClaims_apply, iidClaims_apply,
      ← (measurePreserving_snocEquiv n (κ θ)).map_eq]
    exact (map_finInit_map_snocEquiv _).trans Measure.fst_prod
  conv_rhs => rw [claimsLaw, ← h, Measure.compProd_map hinit]
  rfl

/-- **Given the parameter and the past claims, the next claim has mean `m(Θ)`**, for a claim size
with a mean. -/
theorem condExp_nextClaim_of_parameter (hvm : Measurable v) (hv : Integrable v (κ ∘ₘ π)) :
    (claimsLaw (n + 1) π κ)[fun ω ↦ v (ω.2 (Fin.last n)) |
        MeasurableSpace.comap pastClaims inferInstance]
      =ᵐ[claimsLaw (n + 1) π κ] fun ω ↦ hypotheticalMean κ v ω.1 := by
  have hX : Integrable (fun ω : Θ × (Fin (n + 1) → Ξ) ↦ v (ω.2 (Fin.last n)))
      (claimsLaw (n + 1) π κ) :=
    (measurePreserving_claim (Fin.last n)).integrable_comp_of_integrable hv
  have hY : Integrable (fun ω : Θ × (Fin (n + 1) → Ξ) ↦ hypotheticalMean κ v ω.1)
      (claimsLaw (n + 1) π κ) :=
    measurePreserving_parameter.integrable_comp_of_integrable (integrable_hypotheticalMean hv)
  refine (ae_eq_condExp_of_forall_setIntegral_eq measurable_pastClaims.comap_le hX
    (fun _ _ _ ↦ hY.integrableOn) ?_ ?_).symm
  · rintro _ ⟨A, hA, rfl⟩ -
    have hS := measurable_pastClaims (n := n) hA
    have key (θ : Θ) (g : Ξ → ℝ) := integral_past_mul_last (κ := κ) (n := n) θ
      (fun y ↦ A.indicator 1 (θ, y)) g
    have e (F : Θ × (Fin (n + 1) → Ξ) → ℝ) : (pastClaims ⁻¹' A).indicator F
        = fun ω ↦ A.indicator 1 (ω.1, fun i : Fin n ↦ ω.2 i.castSucc) * F ω := by
      funext ω
      by_cases h : pastClaims ω ∈ A
      · rw [Set.indicator_of_mem (show ω ∈ pastClaims ⁻¹' A from h),
          Set.indicator_of_mem (show (ω.1, fun i ↦ ω.2 i.castSucc) ∈ A from h), Pi.one_apply,
          one_mul]
      · rw [Set.indicator_of_notMem (show ω ∉ pastClaims ⁻¹' A from h),
          Set.indicator_of_notMem (show (ω.1, fun i ↦ ω.2 i.castSucc) ∉ A from h), zero_mul]
    rw [← integral_indicator hS, ← integral_indicator hS,
      Measure.integral_compProd (hY.indicator hS), Measure.integral_compProd (hX.indicator hS)]
    refine integral_congr_ae (.of_forall fun θ ↦ ?_)
    simp only [e]
    rw [key θ v, key θ fun _ ↦ hypotheticalMean κ v θ]
    simp [hypotheticalMean]
  · exact ((measurable_hypotheticalMean hvm).comp
      (measurable_fst.comp (comap_measurable pastClaims))).stronglyMeasurable.aestronglyMeasurable

/-- **The prediction of the next claim is the prediction of the hypothetical mean**:
`E[Xₙ₊₁ | X₁, …, Xₙ] = E[m(Θ) | X₁, …, Xₙ]`, for a claim size with a mean. -/
theorem condExp_nextClaim (hvm : Measurable v) (hv : Integrable v (κ ∘ₘ π)) :
    (claimsLaw (n + 1) π κ)[fun ω ↦ v (ω.2 (Fin.last n)) |
        MeasurableSpace.comap (fun ω ↦ (pastClaims ω).2) inferInstance]
      =ᵐ[claimsLaw (n + 1) π κ] (claimsLaw (n + 1) π κ)[fun ω ↦ hypotheticalMean κ v ω.1 |
        MeasurableSpace.comap (fun ω ↦ (pastClaims ω).2) inferInstance] := by
  have hle : MeasurableSpace.comap (fun ω : Θ × (Fin (n + 1) → Ξ) ↦ (pastClaims ω).2) inferInstance
      ≤ MeasurableSpace.comap pastClaims inferInstance :=
    (measurable_snd.comp (comap_measurable pastClaims)).comap_le
  exact (condExp_condExp_of_le hle measurable_pastClaims.comap_le).symm.trans
    (condExp_congr_ae (condExp_nextClaim_of_parameter hvm hv))

/-- **The credibility premium is the `L²` projection of the prediction of the next claim** onto the
affine functions of the sample mean: the mean squared distance from `E[Xₙ₊₁ | X₁, …, Xₙ]` to
`c + b X̄` is its squared distance to the premium plus the squared distance of the premium to
`c + b X̄`. -/
theorem integral_sq_condExp_nextClaim_sub_affine (hvm : Measurable v) (hv : MemLp v 2 (κ ∘ₘ π))
    (hn : 0 < n) (ha : Var[hypotheticalMean κ v; π] ≠ 0) (c b : ℝ) :
    let P := claimsLaw (n + 1) π κ
    let next := P[fun ω ↦ v (ω.2 (Fin.last n)) |
      MeasurableSpace.comap (fun ω ↦ (pastClaims ω).2) inferInstance]
    ∫ ω, (next ω - (c + b * sampleMean n v (pastClaims ω))) ^ 2 ∂P
      = ∫ ω, (next ω - credibilityPremium n π κ v (pastClaims ω)) ^ 2 ∂P
        + ∫ ω, (credibilityPremium n π κ v (pastClaims ω)
            - (c + b * sampleMean n v (pastClaims ω))) ^ 2 ∂P := by
  intro P next
  have hpast := measurePreserving_pastClaims (n := n) (π := π) (κ := κ)
  have hpastm : Measurable fun ω : Θ × (Fin (n + 1) → Ξ) ↦ (pastClaims ω).2 :=
    measurable_snd.comp measurable_pastClaims
  have hle := hpastm.comap_le
  have hS := memLp_sampleMean (n := n) hv
  have hSm : Measurable fun x : Fin n → Ξ ↦ (n : ℝ)⁻¹ * ∑ i, v (x i) := by fun_prop
  have hX : MemLp (fun ω ↦ sampleMean n v (pastClaims ω)) 2 P := hS.comp_measurePreserving hpast
  have hθ : MemLp (fun ω ↦ hypotheticalMean κ v ω.1) 2 P := memLp_parameter hvm hv
  have hvar : Var[fun ω ↦ sampleMean n v (pastClaims ω); P]
      = Var[sampleMean n v; claimsLaw n π κ] :=
    hpast.variance_fun_comp hS.aemeasurable
  have hmean : P[next] = π[hypotheticalMean κ v] := by
    rw [integral_condExp hle, integral_claim (hv.integrable one_le_two)]
  have hXmean : ∫ ω, sampleMean n v (pastClaims ω) ∂P = π[hypotheticalMean κ v] := by
    rw [← integral_sampleMean_claimsLaw (hv.integrable one_le_two) hn]
    exact hpast.hasLaw.integral_comp hS.aestronglyMeasurable
  have hcov : cov[next, fun ω ↦ sampleMean n v (pastClaims ω); P]
      = cov[fun ω ↦ hypotheticalMean κ v ω.1, sampleMean n v; claimsLaw n π κ] := by
    have hnext := condExp_nextClaim (n := n) hvm (hv.integrable one_le_two)
    rw [show cov[next, fun ω ↦ sampleMean n v (pastClaims ω); P]
        = cov[P[fun ω ↦ hypotheticalMean κ v ω.1 |
            MeasurableSpace.comap (fun ω ↦ (pastClaims ω).2) inferInstance],
          fun ω ↦ sampleMean n v (pastClaims ω); P] from by
        rw [covariance, covariance, integral_congr_ae hnext]
        exact integral_congr_ae (hnext.mono fun ω h ↦ by simp only [next, P, h]),
      covariance_condExp_left hle hθ hX (hSm.comp (comap_measurable _)), ← hpast.map_eq,
      covariance_map_fun _ _ hpast.aemeasurable]
    · rfl
    · rw [hpast.map_eq]
      exact (memLp_parameter hvm hv).aestronglyMeasurable
    · rw [hpast.map_eq]
      exact hS.aestronglyMeasurable
  have h := integral_sq_affine_eq_add (Y := next)
    ((memLp_claim hv (Fin.last n)).condExp one_le_two) hX
    (hvar ▸ variance_sampleMean_claimsLaw_ne_zero hvm hv hn ha) c b
  rwa [hcov, hvar, beta_hypotheticalMean_sampleMean hvm hv hn ha, hmean, hXmean] at h

end MathFinLib
