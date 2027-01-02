/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye, Raphael Coelho
-/
module

public import MathFinLib.Choice.Portfolio.BlackLitterman
public import MathFinLib.Insurance.CredibilityModel
public import MathFinLib.Probability.Analysis.Pythagoras
public import MathFinLib.Probability.Gaussian.GaussianRegression

/-!
# Exact credibility in the normal-normal model

The claims of a risk are `Xᵢ = Θ + εᵢ`, where the risk parameter `Θ ~ N(m, a)` and the noises
`εᵢ ~ N(0, s)` are independent. Write `X̄` for the mean of `n` claims. The credibility premium is
`m + Z (X̄ - m)` with `Z = n a / (n a + s)`.

`credibilityPremium_mse_le` shows that the premium is the best affine predictor of the hypothetical
mean in any credibility model with `n ≥ 1` claims of finite second moment and `a ≠ 0`. In the
normal-normal model it is also the conditional expectation `E[Θ | X₁, …, Xₙ]`, and the conditional
expectation of the next claim. The model is the case of `claimsLaw` with the prior `N(m, a)` and a
kernel with `κ θ = N(θ, s)`. For `n ≥ 1` claims that are not constant, the premium is the
Black–Litterman update of a single view, the sample mean.

The claims follow the single-index model with factor `Θ` and unit loadings, so
`covariance_singleIndex` gives their covariances. The coefficient `a / (n a + s)` of every claim
then solves the normal equations, and Gaussian regression (`condExp_eq_of_normal_equations`) gives
the conditional expectation.

## Main definitions

None.

## Main results

* `condExp_latent_gaussian`: `E[Θ | X₁, …, Xₙ] = m + Z (X̄ - m)`.
* `condExp_nextClaim_gaussian`: `E[Θ + ε' | X₁, …, Xₙ] = m + Z (X̄ - m)` for a noise
  `ε' ~ N(0, s)` independent of the claims.
* `credibilityPremium_gaussian`: the library's `credibilityPremium` for this model is
  `m + Z (X̄ - m)`.
* `credibilityPremium_gaussian_eq_posteriorMean1d`: it is the posterior mean of Black and Litterman
  with the sample mean as the one view.
* `comp_gaussianReal_kernel`: a claim of this model has the law `N(m, a + s)`.
* `condExp_parameter_claimsLaw_gaussian`, `condExp_nextClaim_claimsLaw_gaussian`: under
  `claimsLaw`, the conditional expectations of the risk parameter and of the next claim given the
  claims are `credibilityPremium`.
* `integral_sq_nextClaim_sub_credibilityPremium_le`: under `claimsLaw`, the premium has the least
  mean squared error among the square-integrable functions of the past claims.

## References

* [H. Bühlmann and A. Gisler, *A Course in Credibility Theory and its
  Applications*][BuhlmannGisler2005]

## Tags

credibility, exact credibility, normal-normal model, conditional expectation, conjugate prior,
MSC 62P05, JEL G22
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace MathFinLib

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
  {Θ : Ω → ℝ} {ε : Fin n → Ω → ℝ} {m : ℝ} {a s : ℝ≥0}

/-- **Exact credibility.** In the normal-normal model the conditional expectation of the risk
parameter `Θ`, given the claims `Xᵢ = Θ + εᵢ`, is the credibility premium `m + Z (X̄ - m)` with
`Z = n a / (n a + s)`. Without claims, `n = 0`, or with a constant parameter, `a = 0`, the weight is
`0` and the premium is the prior mean `m`. -/
theorem condExp_latent_gaussian (hΘm : Measurable Θ) (hεm : ∀ i, Measurable (ε i))
    (hΘ : HasLaw Θ (gaussianReal m a) P) (hε : ∀ i, HasLaw (ε i) (gaussianReal 0 s) P)
    (hind : iIndepFun (fun o : Option (Fin n) ↦ o.elim Θ ε) P) :
    P[Θ | MeasurableSpace.comap (fun ω (i : Fin n) ↦ Θ ω + ε i ω) inferInstance]
      =ᵐ[P] fun ω ↦ m + (n * a / (n * a + s) : ℝ) * ((∑ i, (Θ ω + ε i ω)) / n - m) := by
  set w : ℝ := a / (n * a + s) with hw
  have hΘ2 : MemLp Θ 2 P := hΘ.hasGaussianLaw.memLp_two
  have hε2 (j : Fin n) : MemLp (ε j) 2 P := (hε j).hasGaussianLaw.memLp_two
  have hΘε (j : Fin n) : cov[Θ, ε j; P] = 0 :=
    (hind.indepFun (i := none) (j := some j) (by simp)).covariance_eq_zero hΘ2 (hε2 j)
  have hεε (j k : Fin n) (hjk : j ≠ k) : cov[ε j, ε k; P] = 0 :=
    (hind.indepFun (i := some j) (j := some k) (by simpa using hjk)).covariance_eq_zero
      (hε2 j) (hε2 k)
  have hΘV : Var[Θ; P] = a := by rw [hΘ.variance_eq, variance_id_gaussianReal]
  have hεV (j : Fin n) : Var[ε j; P] = s := by rw [(hε j).variance_eq, variance_id_gaussianReal]
  have hΘX (i : Fin n) : cov[Θ, fun ω ↦ Θ ω + ε i ω; P] = a := by
    change cov[Θ, Θ + ε i; P] = a
    rw [covariance_add_right hΘ2 hΘ2 (hε2 i), covariance_self hΘ2.aemeasurable, hΘV, hΘε, add_zero]
  have hXX (j i : Fin n) : cov[fun ω ↦ Θ ω + ε j ω, fun ω ↦ Θ ω + ε i ω; P]
      = a + if j = i then (s : ℝ) else 0 := by
    have h := covariance_singleIndex (fun _ : Fin n ↦ (1 : ℝ)) (√(a : ℝ)) hΘ2 hε2 hΘε hεε
      (by rw [hΘV, Real.sq_sqrt a.coe_nonneg]) j i
    simpa only [singleIndexKernel, one_smul, one_mul, Real.sq_sqrt a.coe_nonneg, hεV] using! h
  have hnormal (i : Fin n) : cov[Θ, fun ω ↦ Θ ω + ε i ω; P]
      = ∑ j, w * cov[fun ω ↦ Θ ω + ε j ω, fun ω ↦ Θ ω + ε i ω; P] := by
    rw [hΘX, ← Finset.mul_sum]
    simp only [hXX, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rcases eq_or_ne (n * a + s : ℝ) 0 with h | h
    · have hn : (1 : ℝ) ≤ n := by exact_mod_cast i.pos
      have ha : (a : ℝ) = 0 := by nlinarith [a.coe_nonneg, s.coe_nonneg]
      rw [h, mul_zero, ha]
    · rw [hw, div_mul_cancel₀ _ h]
  let pr (o : Option (Fin n)) : (Option (Fin n) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj o
  have hjoint : HasGaussianLaw (fun ω ↦ (Θ ω, fun i ↦ Θ ω + ε i ω)) P :=
    (hind.hasGaussianLaw fun o ↦ by
      cases o with
      | none => exact hΘ.hasGaussianLaw
      | some i => exact (hε i).hasGaussianLaw).map_fun
        ((pr none).prod (ContinuousLinearMap.pi fun i ↦ pr none + pr (some i)))
  have hXE (i : Fin n) : ∫ ω, Θ ω + ε i ω ∂P = m := by
    rw [integral_add hΘ.hasGaussianLaw.integrable (hε i).hasGaussianLaw.integrable, hΘ.integral_eq,
      (hε i).integral_eq, integral_id_gaussianReal, integral_id_gaussianReal, add_zero]
  filter_upwards [condExp_eq_of_normal_equations hjoint hΘm (fun i ↦ hΘm.add (hεm i)) hnormal]
    with ω hω
  rw [hω, hΘ.integral_eq, integral_id_gaussianReal]
  simp only [hXE, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, hw]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · field_simp

/-- **The credibility premium predicts the next claim.** For a noise `ε' ~ N(0, s)` independent of
the claims `Xᵢ = Θ + εᵢ`, the conditional expectation of the next claim `Θ + ε'` given them is the
credibility premium `m + Z (X̄ - m)`. -/
theorem condExp_nextClaim_gaussian {ε' : Ω → ℝ} (hΘm : Measurable Θ)
    (hεm : ∀ i, Measurable (ε i)) (hεm' : Measurable ε')
    (hΘ : HasLaw Θ (gaussianReal m a) P) (hε : ∀ i, HasLaw (ε i) (gaussianReal 0 s) P)
    (hε' : HasLaw ε' (gaussianReal 0 s) P)
    (hind : iIndepFun (fun o : Option (Fin n) ↦ o.elim Θ ε) P)
    (hind' : ε' ⟂ᵢ[P] fun ω (i : Fin n) ↦ Θ ω + ε i ω) :
    P[fun ω ↦ Θ ω + ε' ω |
        MeasurableSpace.comap (fun ω (i : Fin n) ↦ Θ ω + ε i ω) inferInstance]
      =ᵐ[P] fun ω ↦ m + (n * a / (n * a + s) : ℝ) * ((∑ i, (Θ ω + ε i ω)) / n - m) := by
  have hXm : Measurable fun ω (i : Fin n) ↦ Θ ω + ε i ω := by fun_prop
  have h := condExp_indep_eq hεm'.comap_le hXm.comap_le (comap_measurable ε').stronglyMeasurable
    hind'
  rw [hε'.integral_eq, integral_id_gaussianReal] at h
  refine (condExp_add hΘ.hasGaussianLaw.integrable hε'.hasGaussianLaw.integrable _).trans ?_
  filter_upwards [condExp_latent_gaussian hΘm hεm hΘ hε hind, h] with ω h1 h2
  rw [Pi.add_apply, h1, h2, add_zero]

/-! ### The model as a case of `claimsLaw` -/

section ClaimsLaw

variable {κ : Kernel ℝ ℝ} [IsMarkovKernel κ]

omit [IsMarkovKernel κ] in
/-- In the normal-normal model the library's credibility premium is `m + Z (X̄ - m)` with
`Z = n a / (n a + s)`. -/
theorem credibilityPremium_gaussian (hκ : ∀ θ, κ θ = gaussianReal θ s) (ω : ℝ × (Fin n → ℝ)) :
    credibilityPremium n (gaussianReal m a) κ id ω
      = m + (n * a / (n * a + s) : ℝ) * ((∑ i, ω.2 i) / n - m) := by
  have hm : hypotheticalMean κ id = id := by
    funext θ
    simp [hypotheticalMean, hκ]
  simp [credibilityPremium, credibilityWeight, sampleMean, hm, hκ, inv_mul_eq_div]

omit [IsMarkovKernel κ] in
/-- The premium of the normal-normal model is the posterior mean of Black and Litterman: the prior
is `N(m, a)` and the one view is the sample mean, whose noise has the variance `s / n`. There is at
least one claim, and a claim is not constant. -/
theorem credibilityPremium_gaussian_eq_posteriorMean1d (hκ : ∀ θ, κ θ = gaussianReal θ s)
    (hn : 0 < n) (h : a + s ≠ 0) (ω : ℝ × (Fin n → ℝ)) :
    credibilityPremium n (gaussianReal m a) κ id ω
      = posteriorMean1d m (sampleMean n id ω) a (s / n) := by
  have hn' : (0 : ℝ) < n := by positivity
  have h1 : (n * a + s : ℝ) ≠ 0 := by
    rcases pos_iff_ne_zero.2 h |> add_pos_iff.1 with ha | hs
    · have : (0 : ℝ) < a := ha
      positivity
    · have : (0 : ℝ) < s := hs
      positivity
  have h2 : (a + s / n : ℝ) ≠ 0 := by
    rw [show (a + s / n : ℝ) = (n * a + s) / n by field_simp]
    positivity
  rw [credibilityPremium_gaussian hκ, posteriorMean1d, sampleMean]
  simp only [id_eq]
  field_simp
  ring

omit [IsMarkovKernel κ] in
/-- A claim of the normal-normal model has the law `N(m, a + s)`. -/
theorem comp_gaussianReal_kernel (hκ : ∀ θ, κ θ = gaussianReal θ s) :
    κ ∘ₘ gaussianReal m a = gaussianReal m (a + s) := by
  have h : κ ∘ₘ gaussianReal m a = gaussianReal m a ∗ gaussianReal 0 s := by
    ext t ht
    rw [Measure.bind_apply ht κ.aemeasurable, Measure.conv,
      Measure.map_apply measurable_add ht, Measure.prod_apply (measurable_add ht)]
    refine lintegral_congr fun θ ↦ ?_
    rw [hκ, show gaussianReal θ s = (gaussianReal 0 s).map (θ + ·) by
      rw [gaussianReal_map_const_add, zero_add], Measure.map_apply (measurable_const_add θ) ht]
    rfl
  rw [h, gaussianReal_conv_gaussianReal, add_zero]

/-- The parameter and the noises `Xᵢ - Θ` have the product law: the parameter is independent of
the noises, and these are independent with law `N(0, s)`. -/
private lemma measurePreserving_parameter_noise (hκ : ∀ θ, κ θ = gaussianReal θ s) :
    MeasurePreserving (fun ω : ℝ × (Fin n → ℝ) ↦ (ω.1, fun i ↦ ω.2 i - ω.1))
      (claimsLaw n (gaussianReal m a) κ)
      ((gaussianReal m a).prod (Measure.pi fun _ ↦ gaussianReal 0 s)) := by
  let f (p : ℝ × (Fin n → ℝ)) : ℝ × (Fin n → ℝ) := (p.1, fun i ↦ p.1 + p.2 i)
  have hf : Measurable f := by fun_prop
  have hshift (θ : ℝ) : MeasurePreserving (fun (e : Fin n → ℝ) i ↦ θ + e i)
      (Measure.pi fun _ ↦ gaussianReal 0 s) (iidClaims n κ θ) := by
    rw [iidClaims_apply]
    exact measurePreserving_pi _ _ fun _ ↦ ⟨measurable_const_add θ,
      by rw [hκ, gaussianReal_map_const_add, zero_add]⟩
  have h : claimsLaw n (gaussianReal m a) κ
      = ((gaussianReal m a).prod (Measure.pi fun _ ↦ gaussianReal 0 s)).map f := by
    ext t ht
    rw [Measure.map_apply hf ht, Measure.compProd_apply ht, Measure.prod_apply (hf ht)]
    refine lintegral_congr fun θ ↦ ?_
    rw [← (hshift θ).measure_preimage (measurable_prodMk_left ht).nullMeasurableSet]
    rfl
  have hg : Measurable fun ω : ℝ × (Fin n → ℝ) ↦ (ω.1, fun i ↦ ω.2 i - ω.1) := by fun_prop
  refine ⟨hg, ?_⟩
  rw [h, Measure.map_map hg hf]
  convert Measure.map_id
  funext p
  simp [f]

/-- Exact credibility on any space that carries the model. -/
private lemma condExp_parameter_of_measurePreserving (hκ : ∀ θ, κ θ = gaussianReal θ s)
    {g : Ω → ℝ × (Fin n → ℝ)} (hg : MeasurePreserving g P (claimsLaw n (gaussianReal m a) κ)) :
    P[fun ω ↦ (g ω).1 | MeasurableSpace.comap (fun ω ↦ (g ω).2) inferInstance]
      =ᵐ[P] fun ω ↦ credibilityPremium n (gaussianReal m a) κ id (g ω) := by
  have hj := (measurePreserving_parameter_noise hκ).comp hg
  have hΘ : HasLaw (fun ω ↦ (g ω).1) (gaussianReal m a) P :=
    (measurePreserving_fst.comp hj).hasLaw
  have hε (i : Fin n) : HasLaw (fun ω ↦ (g ω).2 i - (g ω).1) (gaussianReal 0 s) P :=
    (((measurePreserving_eval _ i).comp measurePreserving_snd).comp hj).hasLaw
  have hopt : MeasurePreserving (fun p : ℝ × (Fin n → ℝ) ↦ fun o : Option (Fin n) ↦ o.elim p.1 p.2)
      ((gaussianReal m a).prod (Measure.pi fun _ ↦ gaussianReal 0 s))
      (Measure.pi fun o : Option (Fin n) ↦ o.elim (gaussianReal m a) fun _ ↦ gaussianReal 0 s) := by
    have : ∀ o : Option (Fin n), IsProbabilityMeasure
        (o.elim (gaussianReal m a) fun _ ↦ gaussianReal 0 s) := fun o ↦ by
      cases o <;> simp only [Option.elim] <;> infer_instance
    have h : MeasurePreserving (MeasurableEquiv.piOptionEquivProd fun _ : Option (Fin n) ↦ ℝ).symm
        ((Measure.pi fun _ ↦ gaussianReal 0 s).prod (gaussianReal m a))
        (Measure.pi fun o : Option (Fin n) ↦ o.elim (gaussianReal m a) fun _ ↦ gaussianReal 0 s) :=
      ⟨MeasurableEquiv.measurable _, Measure.pi_map_piOptionEquivProd
        fun o : Option (Fin n) ↦ o.elim (gaussianReal m a) fun _ ↦ gaussianReal 0 s⟩
    convert h.comp Measure.measurePreserving_swap using 1
    funext p o
    cases o <;> rfl
  have hind : iIndepFun (fun o : Option (Fin n) ↦
      o.elim (fun ω ↦ (g ω).1) fun i ω ↦ (g ω).2 i - (g ω).1) P := by
    refine (iIndepFun_iff_hasLaw_pi_pi
      (μ := fun o : Option (Fin n) ↦ o.elim (gaussianReal m a) fun _ ↦ gaussianReal 0 s)
      fun o ↦ ?_).2 ?_
    · cases o with
      | none => exact hΘ
      | some i => exact hε i
    · convert (hopt.comp hj).hasLaw using 1
      funext ω o
      cases o <;> rfl
  have h := condExp_latent_gaussian (Θ := fun ω ↦ (g ω).1)
    (ε := fun i ω ↦ (g ω).2 i - (g ω).1) (measurable_fst.comp hg.measurable)
    (fun i ↦ ((measurable_pi_apply i).comp (measurable_snd.comp hg.measurable)).sub
      (measurable_fst.comp hg.measurable)) hΘ hε hind
  simp only [add_sub_cancel] at h
  simpa only [credibilityPremium_gaussian hκ] using h

/-- **Exact credibility under `claimsLaw`.** With a normal prior and normal claims, the conditional
expectation of the risk parameter given the claims is `credibilityPremium`. -/
theorem condExp_parameter_claimsLaw_gaussian (hκ : ∀ θ, κ θ = gaussianReal θ s) :
    (claimsLaw n (gaussianReal m a) κ)[Prod.fst |
        MeasurableSpace.comap (Prod.snd : ℝ × (Fin n → ℝ) → (Fin n → ℝ)) inferInstance]
      =ᵐ[claimsLaw n (gaussianReal m a) κ] credibilityPremium n (gaussianReal m a) κ id :=
  condExp_parameter_of_measurePreserving hκ (.id _)

/-- **The credibility premium predicts the next claim under `claimsLaw`.** With a normal prior and
normal claims, the conditional expectation of the next claim given the past claims is
`credibilityPremium`. -/
theorem condExp_nextClaim_claimsLaw_gaussian (hκ : ∀ θ, κ θ = gaussianReal θ s) :
    (claimsLaw (n + 1) (gaussianReal m a) κ)[fun ω ↦ ω.2 (Fin.last n) |
        MeasurableSpace.comap (fun ω ↦ (pastClaims ω).2) inferInstance]
      =ᵐ[claimsLaw (n + 1) (gaussianReal m a) κ]
        fun ω ↦ credibilityPremium n (gaussianReal m a) κ id (pastClaims ω) := by
  have hv : Integrable id (κ ∘ₘ gaussianReal m a) := by
    rw [comp_gaussianReal_kernel hκ]
    exact (memLp_id_gaussianReal 1).integrable le_rfl
  have hm : (fun ω : ℝ × (Fin (n + 1) → ℝ) ↦ hypotheticalMean κ id ω.1)
      = fun ω ↦ (pastClaims ω).1 := by
    funext ω
    simp [hypotheticalMean, hκ, pastClaims]
  have h := condExp_nextClaim (n := n) (π := gaussianReal m a) (κ := κ) measurable_id hv
  rw [hm] at h
  exact h.trans (condExp_parameter_of_measurePreserving hκ measurePreserving_pastClaims)

/-- **The credibility premium is the best prediction of the next claim.** With a normal prior and
normal claims, no square-integrable function of the past claims has a smaller mean squared error.
`credibilityPremium_mse_le` compares the premium with the affine functions of the sample mean
only. -/
theorem integral_sq_nextClaim_sub_credibilityPremium_le (hκ : ∀ θ, κ θ = gaussianReal θ s)
    {g : (Fin n → ℝ) → ℝ} (hg : Measurable g)
    (hg2 : MemLp (fun ω ↦ g (pastClaims ω).2) 2 (claimsLaw (n + 1) (gaussianReal m a) κ)) :
    ∫ ω, (ω.2 (Fin.last n) - credibilityPremium n (gaussianReal m a) κ id (pastClaims ω)) ^ 2
        ∂claimsLaw (n + 1) (gaussianReal m a) κ
      ≤ ∫ ω, (ω.2 (Fin.last n) - g (pastClaims ω).2) ^ 2
        ∂claimsLaw (n + 1) (gaussianReal m a) κ := by
  have hpast : Measurable fun ω : ℝ × (Fin (n + 1) → ℝ) ↦ (pastClaims ω).2 := by
    unfold pastClaims
    fun_prop
  have hv : MemLp id 2 (κ ∘ₘ gaussianReal m a) := by
    rw [comp_gaussianReal_kernel hκ]
    exact memLp_id_gaussianReal 2
  have h := integral_sq_sub_eq_add_condExp hpast.comap_le (memLp_claim hv (Fin.last n))
    (hg.comp (comap_measurable _)).stronglyMeasurable hg2
  simp only [Function.comp_def, id_eq] at h
  rw [h, integral_congr_ae ((condExp_nextClaim_claimsLaw_gaussian hκ).mono fun ω hω ↦
    congrArg (fun x ↦ (ω.2 (Fin.last n) - x) ^ 2) hω.symm)]
  exact le_add_of_nonneg_right (integral_nonneg fun _ ↦ sq_nonneg _)

end ClaimsLaw

end MathFinLib
