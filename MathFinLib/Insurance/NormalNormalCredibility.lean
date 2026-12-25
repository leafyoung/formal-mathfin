/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Choice.Portfolio.RegressionBeta
public import MathFinLib.Choice.Portfolio.SingleIndexModel
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence

/-!
# Exact credibility in the normal-normal model

A latent risk parameter `Θ ~ N(m, a)` produces, conditionally on `Θ`, independent claims
`ε i ~ N(0, s)`, so the observed claims are `X i = Θ + ε i` and the sample mean is
`X̄ = (∑ i, X i)/n`. In this model the credibility premium `m + Z (X̄ - m)` with weight
`Z = n a / (n a + s)` is not only the best affine predictor of `Θ` (as the finite-mixture
theorem `buhlmann_mse_le` gives for general mixtures): it is the conditional expectation
`E[Θ | X₁, …, Xₙ]`, the best predictor of all (`condExp_latent_gaussian`). The premium also
predicts the next claim (`condExp_nextClaim_gaussian`), and the affine half of Bühlmann's
theorem holds in this model by the general least-squares property of the beta
(`mse_ge_credibilityPremium`, through `integral_sq_affine_le`).

## Main definitions

None; the module states its results directly.

## Main results

* `MathFinLib.condExp_latent_gaussian`: the credibility premium is `E[Θ | X₁, …, Xₙ]`.
* `MathFinLib.mse_ge_credibilityPremium`: no affine predictor of the sample mean beats the
  credibility premium.
* `MathFinLib.condExp_nextClaim_gaussian`: the premium is `E[Θ + ε' | X₁, …, Xₙ]` for a next
  claim `ε' ~ N(0, s)` independent of the observations.
* `MathFinLib.credibility_weight_eq_beta`: the weight is the least-squares beta of `Θ` on the
  observed average, the quantity that is `n/(n+κ)` in the discrete model of
  `MathFinLib.BuhlmannCredibility`.

## References

The statements are the specification of the normal-normal exact-credibility case (the
Gaussian case of exact credibility); the proofs stand on Mathlib's Gaussian and
conditional-expectation library and on the library's least-squares beta.
* [H. Bühlmann and A. Gisler, *A Course in Credibility Theory and its
  Applications*][BuhlmannGisler2005]; the statements follow issue [#966](https://github.com/
  formal-applied-math/mathfinlib/issues/966), which poses the exact strength of the discrete
  result in this model

## Tags

credibility, exact credibility, normal-normal model, conditional expectation, conjugate normal,
MSC 62P05, JEL G22
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

namespace MathFinLib

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- The `i`-th observation `Θ + ε i`. -/
private def obs {n : ℕ} (Θ : Ω → ℝ) (ε : Fin n → Ω → ℝ) (i : Fin n) : Ω → ℝ :=
  fun ω ↦ Θ ω + ε i ω

/-- The sum of the observations. -/
private def obsSum {n : ℕ} (Θ : Ω → ℝ) (ε : Fin n → Ω → ℝ) : Ω → ℝ :=
  fun ω ↦ ∑ i, (Θ ω + ε i ω)

/-- **Exact credibility: the premium is the conditional expectation.** In the normal-normal
model with latent parameter `Θ` of law `N(m, a)` and, given `Θ`, independent claims `ε i` of
law `N(0, s)`, the observations are `X i = Θ + ε i`. Given them as data, the conditional
expectation of `Θ` is the credibility premium `m + Z (X̄ - m)` with weight
`Z = n a / (n a + s)`. The edge cases fold in: `n = 0` gives the trivial σ-algebra and
`Z = 0`, and `a = 0` makes the premium constant. -/
theorem condExp_latent_gaussian {n : ℕ} {Θ : Ω → ℝ} {ε : Fin n → Ω → ℝ} {m : ℝ} {a s : ℝ≥0}
    (hs : s ≠ 0) (hΘm : Measurable Θ) (hεm : ∀ i, Measurable (ε i))
    (hΘ : HasLaw Θ (gaussianReal m a) P) (hε : ∀ i, HasLaw (ε i) (gaussianReal 0 s) P)
    (hind : iIndepFun (fun o : Option (Fin n) ↦ o.elim Θ ε) P) :
    P[Θ | MeasurableSpace.comap (fun ω (i : Fin n) ↦ Θ ω + ε i ω) inferInstance]
      =ᵐ[P] fun ω ↦ m + (n * a / (n * a + s) : ℝ) * ((∑ i, (Θ ω + ε i ω)) / n - m) := by
  classical
  set Gfam : Option (Fin n) → Ω → ℝ := fun o ↦ o.elim Θ ε with hGfamdef
  set Z : ℝ := (n * a / (n * a + s) : ℝ) with hZdef
  set G : Ω → ℝ := fun ω ↦ m + Z * ((∑ i, (Θ ω + ε i ω)) / (n : ℝ) - m) with hGdef
  set W : Ω → ℝ := fun ω ↦ (1 - Z) * Θ ω - (Z / (n : ℝ)) * (∑ j, ε j) ω with hWdef
  have hsp : 0 < (s : ℝ) := by
    have hne : (s : ℝ) ≠ 0 := fun hc ↦ hs (NNReal.coe_eq_zero.mp hc)
    exact lt_of_le_of_ne (NNReal.coe_nonneg s) (Ne.symm hne)
  have hden : ((n : ℝ) * (a : ℝ) + (s : ℝ)) ≠ 0 := by
    have h1 : 0 ≤ (n : ℝ) * (a : ℝ) := mul_nonneg (Nat.cast_nonneg n) (NNReal.coe_nonneg a)
    linarith
  -- measurability
  have hXvm : @Measurable Ω (Fin n → ℝ) mΩ inferInstance (fun (ω : Ω) (i : Fin n) ↦ Θ ω + ε i ω) :=
    measurable_pi_iff.mpr fun i ↦ hΘm.add (hεm i)
  have hleobs : MeasurableSpace.comap (fun (ω : Ω) (i : Fin n) ↦ Θ ω + ε i ω) inferInstance ≤ mΩ :=
    measurable_iff_comap_le.mp hXvm
  have hGm : Measurable G := by
    rw [hGdef]
    exact measurable_const.add (measurable_const.mul
      (((Finset.measurable_sum Finset.univ fun i _ ↦ hΘm.add (hεm i)).div_const (n : ℝ)).sub
        measurable_const))
  have hWm : Measurable W := by
    rw [hWdef]
    have h2 : Measurable fun ω ↦ (∑ j, ε j) ω := by
      simpa using Finset.measurable_sum Finset.univ (fun i _ ↦ hεm i)
    exact (measurable_const.mul hΘm).sub (h2.const_mul (Z / (n : ℝ)))
  -- Gaussian laws and moments
  have hΘg : HasGaussianLaw Θ P := hΘ.hasGaussianLaw
  have hεg : ∀ i, HasGaussianLaw (ε i) P := fun i ↦ (hε i).hasGaussianLaw
  have hΘmem2 : MemLp Θ 2 P := hΘg.memLp_two
  have hεmem2 : ∀ i, MemLp (ε i) 2 P := fun i ↦ (hεg i).memLp_two
  have hΘE : ∫ ω, Θ ω ∂P = m := by
    have h1 : ∫ y : ℝ, y ∂(P.map Θ) = ∫ ω, Θ ω ∂P :=
      integral_map hΘm.aemeasurable (by fun_prop)
    rw [hΘ.map_eq, integral_id_gaussianReal] at h1
    exact h1.symm
  have hεE : ∀ i, ∫ ω, ε i ω ∂P = 0 := fun i ↦ by
    have h1 : ∫ y : ℝ, y ∂(P.map (ε i)) = ∫ ω, ε i ω ∂P :=
      integral_map (hεm i).aemeasurable (by fun_prop)
    rw [(hε i).map_eq, integral_id_gaussianReal] at h1
    exact h1.symm
  have hΘVar : Var[Θ; P] = (a : ℝ) := by
    have hv : Var[id; P.map Θ] = Var[Θ; P] :=
      variance_map (X := id) (Y := Θ) (by fun_prop) hΘmem2.aemeasurable
    rw [← hv, hΘ.map_eq, variance_id_gaussianReal]
  have hεVar : ∀ i, Var[ε i; P] = (s : ℝ) := fun i ↦ by
    have hv : Var[id; P.map (ε i)] = Var[ε i; P] :=
      variance_map (X := id) (Y := ε i) (by fun_prop) (hεmem2 i).aemeasurable
    rw [← hv, (hε i).map_eq, variance_id_gaussianReal]
  -- pairwise independence and covariances inside the family `(Θ, ε i)`
  have hpair : ∀ o o' : Option (Fin n), o ≠ o' → Gfam o ⟂ᵢ[P] Gfam o' :=
    fun o o' hne ↦ hind.indepFun hne
  have hGfamg : ∀ o : Option (Fin n), HasGaussianLaw (Gfam o) P := by
    rintro (_ | i)
    · simpa [hGfamdef] using hΘg
    · simpa [hGfamdef] using hεg i
  have hGfammem2 : ∀ o : Option (Fin n), MemLp (Gfam o) 2 P := fun o ↦ (hGfamg o).memLp_two
  have hcovfam : ∀ o o' : Option (Fin n), o ≠ o' → cov[Gfam o, Gfam o'; P] = 0 :=
    fun o o' hne ↦ (hpair o o' hne).covariance_eq_zero (hGfammem2 o) (hGfammem2 o')
  -- the centred residual is jointly Gaussian with the observations
  have hfullG : HasGaussianLaw (fun ω ↦ (Gfam · ω)) P := hind.hasGaussianLaw hGfamg
  set Y : Unit ⊕ (Fin n) → Ω → ℝ :=
    Sum.elim (fun _ : Unit ↦ W) (fun i : Fin n ↦ (fun ω : Ω ↦ Θ ω + ε i ω)) with hYdef
  let M : (Option (Fin n) → ℝ) →L[ℝ] (Unit ⊕ (Fin n) → ℝ) :=
    ContinuousLinearMap.pi fun t ↦ Sum.elim
      (fun _ : Unit ↦ (1 - Z) • (ContinuousLinearMap.proj none : (Option (Fin n) → ℝ) →L[ℝ] ℝ) -
        (Z / (n : ℝ)) • (∑ j : Fin n, ContinuousLinearMap.proj (some j)))
      (fun i ↦ (ContinuousLinearMap.proj none : (Option (Fin n) → ℝ) →L[ℝ] ℝ) +
        ContinuousLinearMap.proj (some i)) t
  have hMfull : HasGaussianLaw (fun ω ↦ M (Gfam · ω)) P := hfullG.map_fun M
  have hMpt : (fun ω ↦ M (Gfam · ω)) = fun ω ↦ (Y · ω) := by
    funext ω t
    rcases t with (_ | i)
    · simp [M, hWdef, hGfamdef, hYdef]
    · simp [M, hWdef, hGfamdef, hYdef]
  have hfullW : HasGaussianLaw (fun ω ↦ (Y · ω)) P := by
    rw [← hMpt]
    exact hMfull
  have hproc : IsGaussianProcess Y P := by
    refine ⟨fun I ↦ ?_⟩
    let L : (Unit ⊕ Fin n → ℝ) →L[ℝ] ((i : I) → ℝ) :=
      .pi fun x : I ↦ .proj (x : Unit ⊕ Fin n)
    have heq : (fun ω ↦ I.restrict (Y · ω)) = fun ω ↦ L (Y · ω) := rfl
    rw [heq]
    exact hfullW.map_fun L
  have hWg : HasGaussianLaw W P := hproc.hasGaussianLaw_eval (Sum.inl ())
  have hWmem2 : MemLp W 2 P := hWg.memLp_two
  -- the residual is uncorrelated with every observation
  have hXi : ∀ i : Fin n, MemLp (Θ + ε i) 2 P := fun i ↦ hΘmem2.add (hεmem2 i)
  have hZsum : MemLp (fun x ↦ (Z / (n : ℝ)) * (∑ j, ε j) x) 2 P :=
    (memLp_finsetSum' Finset.univ (fun j _ ↦ hεmem2 j)).const_mul (Z / (n : ℝ))
  have hcovΘε : ∀ i, cov[Θ, ε i; P] = 0 := fun i ↦ hcovfam none (some i) (by simp)
  have hcovεΘ : ∀ i, cov[ε i, Θ; P] = 0 := fun i ↦ hcovfam (some i) none (by simp)
  have hcovεε : ∀ i j, i ≠ j → cov[ε i, ε j; P] = 0 := fun i j h ↦
    hcovfam (some i) (some j) (by intro hc; exact h (Option.some.inj hc))
  have hcovWX' : ∀ i : Fin n, cov[W, (fun (i : Fin n) (ω : Ω) ↦ Θ ω + ε i ω) i; P] = 0 := by
    intro i
    have := i.isLt
    have hn : 0 < n := by omega
    have hnz : ((n : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    change cov[W, (fun (ω : Ω) ↦ Θ ω + ε i ω); P] = 0
    rw [hWdef, show ((fun ω : Ω ↦ Θ ω + ε i ω) = Θ + ε i) from rfl,
      covariance_fun_sub_left (hΘmem2.const_mul (1 - Z)) hZsum (hXi i),
      covariance_const_mul_left, covariance_const_mul_left,
      covariance_add_right hΘmem2 hΘmem2 (hεmem2 i), covariance_self hΘmem2.aemeasurable,
      hcovΘε i, hΘVar, add_zero,
      covariance_sum_left (fun j ↦ hεmem2 j) (hXi i)]
    have hsum : ∑ j, cov[ε j, Θ + ε i; P] = (s : ℝ) := by
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
      · rw [covariance_add_right (hεmem2 i) hΘmem2 (hεmem2 i),
          hcovεΘ i, zero_add, covariance_self (hεmem2 i).aemeasurable, hεVar i]
      · intro j _ hj
        rw [covariance_add_right (hεmem2 j) hΘmem2 (hεmem2 i),
          hcovεΘ j, zero_add, hcovεε j i hj]
    rw [hsum, hZdef]
    field_simp
    ring
  -- the residual is independent of the data, and its mean is its value at the premium's anchor
  have hindW : IndepFun (fun (ω : Ω) (_ : Unit) ↦ W ω)
      (fun (ω : Ω) (i : Fin n) ↦ Θ ω + ε i ω) P :=
    hproc.indepFun_of_covariance_eq_zero (fun _ ↦ hWmem2.aemeasurable)
      (fun i ↦ (hΘm.add (hεm i)).aemeasurable) (fun _ i ↦ hcovWX' i)
  have hindW' : W ⟂ᵢ[P] fun (ω : Ω) (i : Fin n) ↦ Θ ω + ε i ω :=
    IndepFun.comp (β := Unit → ℝ) (γ := ℝ)
      (φ := fun q : Unit → ℝ ↦ q ()) (ψ := id) hindW
      (measurable_pi_apply ()) measurable_id
  have hIndep : Indep (MeasurableSpace.comap W inferInstance)
      (MeasurableSpace.comap (fun (ω : Ω) (i : Fin n) ↦ Θ ω + ε i ω) inferInstance) P :=
    (IndepFun_iff_Indep W (fun (ω : Ω) (i : Fin n) ↦ Θ ω + ε i ω) P).mp hindW'
  have hEw : ∫ ω, W ω ∂P = (1 - Z) * m := by
    have h1 : Integrable (fun ω ↦ (1 - Z) * Θ ω) P :=
      (hΘmem2.const_mul (1 - Z)).integrable one_le_two
    have h2 : Integrable (fun ω ↦ (Z / (n : ℝ)) * (∑ j, ε j) ω) P := hZsum.integrable one_le_two
    rw [hWdef, integral_sub h1 h2, integral_const_mul (1 - Z) Θ,
      integral_const_mul (Z / (n : ℝ)) (∑ j, ε j)]
    have h4 : ∫ ω, (∑ j, ε j) ω ∂P = ∫ a, ∑ j, ε j a ∂P := by simp [Finset.sum_apply]
    rw [h4, integral_finsetSum Finset.univ (fun j _ ↦ (hεmem2 j).integrable one_le_two)]
    simp [hεE, hΘE]
  have hWcond : P[W | MeasurableSpace.comap (fun (ω : Ω) (i : Fin n) ↦ Θ ω + ε i ω) inferInstance]
      =ᵐ[P] fun _ ↦ (1 - Z) * m := by
    have hcc := condExp_indep_eq (Measurable.comap_le hWm) hleobs
      (Measurable.of_comap_le le_rfl).stronglyMeasurable hIndep
    rw [hEw] at hcc
    exact hcc
  -- pointwise decomposition of `Θ` into residual plus premium
  have hThetaForm : (Θ : Ω → ℝ) = fun ω ↦ W ω + (G ω - (1 - Z) * m) := by
    funext ω
    by_cases hn : n = 0
    · subst hn
      have hZ0 : Z = 0 := by rw [hZdef]; simp
      simp [hGdef, hWdef, hZ0]
    · have hnz : ((n : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [hGdef, hWdef]
      simp only []
      rw [show ((∑ i, (Θ ω + ε i ω)) = (n : ℝ) * Θ ω + (∑ j, ε j) ω) from by
        rw [Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
        · simp [Finset.sum_apply]]
      field_simp
      ring
  have hintG : Integrable G P := by
    have h1 := (hΘmem2.integrable one_le_two).sub ((hWmem2.integrable one_le_two))
    have h2 := h1.add (integrable_const ((1 - Z) * m))
    have hGform : G = fun ω ↦ (Θ ω - W ω) + (1 - Z) * m := by
      funext ω
      rw [hGdef]
      simp only []
      linear_combination -(congrFun hThetaForm ω)
    rw [hGform]
    exact h2
  have hQ : Measurable (fun v : Fin n → ℝ ↦ m + Z * ((∑ i, v i) / (n : ℝ) - m)) := by
    apply Continuous.measurable
    fun_prop
  have hGsm : StronglyMeasurable[MeasurableSpace.comap
      (fun (ω : Ω) (i : Fin n) ↦ Θ ω + ε i ω) inferInstance] G := by
    have hcomap : MeasurableSpace.comap G inferInstance ≤
        MeasurableSpace.comap (fun (ω : Ω) (i : Fin n) ↦ Θ ω + ε i ω) inferInstance := by
      change MeasurableSpace.comap
        ((fun v : Fin n → ℝ ↦ m + Z * ((∑ i, v i) / (n : ℝ) - m)) ∘
          (fun (ω : Ω) (i : Fin n) ↦ Θ ω + ε i ω)) inferInstance ≤
        MeasurableSpace.comap (fun (ω : Ω) (i : Fin n) ↦ Θ ω + ε i ω) inferInstance
      rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_iff_comap_le.mp hQ)
    exact (Measurable.of_comap_le hcomap).stronglyMeasurable
  -- conclusion
  have hintk : Integrable (fun ω ↦ G ω - (1 - Z) * m) P := hintG.sub (integrable_const _)
  have hsplit : P[fun ω ↦ W ω + (G ω - (1 - Z) * m) |
      MeasurableSpace.comap (fun (ω : Ω) (i : Fin n) ↦ Θ ω + ε i ω) inferInstance]
      =ᵐ[P] P[W | MeasurableSpace.comap (fun (ω : Ω) (i : Fin n) ↦ Θ ω + ε i ω) inferInstance]
        + P[fun ω ↦ G ω - (1 - Z) * m |
          MeasurableSpace.comap (fun (ω : Ω) (i : Fin n) ↦ Θ ω + ε i ω) inferInstance] :=
    condExp_add (hWmem2.integrable one_le_two) hintk _
  have hksplit : P[fun ω ↦ G ω - (1 - Z) * m |
      MeasurableSpace.comap (fun (ω : Ω) (i : Fin n) ↦ Θ ω + ε i ω) inferInstance]
      =ᵐ[P] fun ω ↦ G ω - (1 - Z) * m := by
    have h1 : P[fun ω ↦ G ω - (1 - Z) * m |
        MeasurableSpace.comap (fun (ω : Ω) (i : Fin n) ↦ Θ ω + ε i ω) inferInstance]
        =ᵐ[P] P[G | MeasurableSpace.comap (fun (ω : Ω) (i : Fin n) ↦ Θ ω + ε i ω) inferInstance]
          - P[fun _ ↦ (1 - Z) * m |
            MeasurableSpace.comap (fun (ω : Ω) (i : Fin n) ↦ Θ ω + ε i ω) inferInstance] :=
      condExp_sub hintG (integrable_const ((1 - Z) * m)) _
    have h2 : P[G | MeasurableSpace.comap (fun (ω : Ω) (i : Fin n) ↦ Θ ω + ε i ω) inferInstance]
        = G := condExp_of_stronglyMeasurable hleobs hGsm hintG
    have h3 : P[fun _ : Ω ↦ (1 - Z) * m |
        MeasurableSpace.comap (fun (ω : Ω) (i : Fin n) ↦ Θ ω + ε i ω) inferInstance]
        = fun _ ↦ (1 - Z) * m := condExp_const hleobs ((1 - Z) * m)
    filter_upwards [h1] with ω hω1
    rw [hω1, Pi.sub_apply, h2, h3]
  have hThetaAE : (fun ω : Ω ↦ Θ ω) =ᵐ[P]
      fun ω ↦ W ω + (G ω - (1 - Z) * m) := by
    rw [hThetaForm]
  refine (condExp_congr_ae hThetaAE).trans (hsplit.trans ?_)
  filter_upwards [hWcond, hksplit] with ω hωW hωk
  simp only [Pi.add_apply, hωW, hωk]
  ring

/-- The observations are pairwise independent, so the covariance of two of them is the prior
variance `a`, plus the noise variance `s` on the diagonal. -/
private lemma cov_obsPair {n : ℕ} {Θ : Ω → ℝ} {ε : Fin n → Ω → ℝ} {m : ℝ} {a s : ℝ≥0}
    {P : Measure Ω} [IsFiniteMeasure P] (hΘ : HasLaw Θ (gaussianReal m a) P)
    (hε : ∀ i, HasLaw (ε i) (gaussianReal 0 s) P)
    (hind : iIndepFun (fun o : Option (Fin n) ↦ o.elim Θ ε) P) (i j : Fin n) :
    cov[obs Θ ε i, obs Θ ε j; P] = (a : ℝ) + if i = j then (s : ℝ) else 0 := by
  unfold obs
  have hΘmem2 : MemLp Θ 2 P := hΘ.hasGaussianLaw.memLp_two
  have hεmem2 : ∀ i, MemLp (ε i) 2 P := fun i ↦ (hε i).hasGaussianLaw.memLp_two
  have hΘVar : Var[Θ; P] = (a : ℝ) := by
    have hv : Var[id; P.map Θ] = Var[Θ; P] :=
      variance_map (X := id) (Y := Θ) (by fun_prop) hΘmem2.aemeasurable
    rw [← hv, hΘ.map_eq, variance_id_gaussianReal]
  have hXmem2 : ∀ i, MemLp (fun ω ↦ Θ ω + ε i ω) 2 P := fun i ↦ hΘmem2.add (hεmem2 i)
  have hpair : ∀ o o' : Option (Fin n), o ≠ o' →
      (fun o : Option (Fin n) ↦ o.elim Θ ε) o ⟂ᵢ[P] (fun o : Option (Fin n) ↦ o.elim Θ ε) o' :=
    fun o o' hne ↦ hind.indepFun hne
  have hcovΘε : ∀ i, cov[Θ, ε i; P] = 0 := fun i ↦
    (hpair none (some i) (by simp)).covariance_eq_zero hΘmem2 (hεmem2 i)
  have hcovεΘ : ∀ i, cov[ε i, Θ; P] = 0 := fun i ↦
    (hpair (some i) none (by simp)).covariance_eq_zero (hεmem2 i) hΘmem2
  have hcovεε : ∀ i j, i ≠ j → cov[ε i, ε j; P] = 0 := fun i j hij ↦
    (hpair (some i) (some j) (by intro hc; exact hij (Option.some.inj hc))).covariance_eq_zero
      (hεmem2 i) (hεmem2 j)
  change cov[(fun ω ↦ Θ ω + ε i ω), Θ + ε j; P] = (a : ℝ) + if i = j then (s : ℝ) else 0
  rw [covariance_add_right (hXmem2 i) hΘmem2 (hεmem2 j)]
  change cov[Θ + ε i, Θ; P] + cov[Θ + ε i, ε j; P] = (a : ℝ) + if i = j then (s : ℝ) else 0
  rw [covariance_add_left hΘmem2 (hεmem2 i) hΘmem2,
    covariance_self hΘmem2.aemeasurable, hΘVar, hcovεΘ i,
    covariance_add_left hΘmem2 (hεmem2 i) (hεmem2 j), hcovΘε j]
  by_cases hij : i = j
  · subst hij
    rw [covariance_self (hεmem2 i).aemeasurable]
    have hv : Var[id; P.map (ε i)] = Var[ε i; P] :=
      variance_map (X := id) (Y := ε i) (by fun_prop) (hεmem2 i).aemeasurable
    rw [← hv, (hε i).map_eq, variance_id_gaussianReal]
    simp
  · rw [hcovεε i j hij]
    simp [hij]

/-- The summed observation is square integrable. -/
private lemma memLp_obsSum {n : ℕ} {Θ : Ω → ℝ} {ε : Fin n → Ω → ℝ} {m : ℝ} {a s : ℝ≥0}
    {P : Measure Ω} (hΘ : HasLaw Θ (gaussianReal m a) P)
    (hε : ∀ i, HasLaw (ε i) (gaussianReal 0 s) P) :
    MemLp (obsSum Θ ε) 2 P :=
  memLp_finsetSum Finset.univ (fun i (_ : i ∈ Finset.univ) ↦
    (hΘ.hasGaussianLaw.memLp_two).add (hε i).hasGaussianLaw.memLp_two)

/-- The latent mean and the summed observation have covariance `n·a`: the prior variance
repeats once per observation, the independent noises contribute nothing. -/
private lemma cov_latent_obsSum {n : ℕ} {Θ : Ω → ℝ} {ε : Fin n → Ω → ℝ} {m : ℝ} {a s : ℝ≥0}
    {P : Measure Ω} [IsFiniteMeasure P] (hΘ : HasLaw Θ (gaussianReal m a) P)
    (hε : ∀ i, HasLaw (ε i) (gaussianReal 0 s) P)
    (hind : iIndepFun (fun o : Option (Fin n) ↦ o.elim Θ ε) P) :
    cov[Θ, obsSum Θ ε; P] = (n : ℝ) * a := by
  unfold obsSum
  have hΘmem2 : MemLp Θ 2 P := hΘ.hasGaussianLaw.memLp_two
  have hΘVar : Var[Θ; P] = (a : ℝ) := by
    have hv : Var[id; P.map Θ] = Var[Θ; P] :=
      variance_map (X := id) (Y := Θ) (by fun_prop) hΘmem2.aemeasurable
    rw [← hv, hΘ.map_eq, variance_id_gaussianReal]
  have hpair : ∀ o o' : Option (Fin n), o ≠ o' →
      (fun o : Option (Fin n) ↦ o.elim Θ ε) o ⟂ᵢ[P] (fun o : Option (Fin n) ↦ o.elim Θ ε) o' :=
    fun o o' hne ↦ hind.indepFun hne
  have hXmem2 : ∀ i, MemLp (fun ω ↦ Θ ω + ε i ω) 2 P :=
    fun i ↦ (hΘ.hasGaussianLaw.memLp_two).add (hε i).hasGaussianLaw.memLp_two
  have hcovΘε : ∀ i, cov[Θ, ε i; P] = 0 := fun i ↦
    (hpair none (some i) (by simp)).covariance_eq_zero hΘmem2
      ((hε i).hasGaussianLaw.memLp_two)
  rw [covariance_fun_sum_right' (fun i (_ : i ∈ Finset.univ) ↦ hXmem2 i) hΘmem2]
  have hi : ∀ i : Fin n, cov[Θ, fun ω ↦ Θ ω + ε i ω; P] = (a : ℝ) := fun i ↦ by
    change cov[Θ, Θ + ε i; P] = (a : ℝ)
    rw [covariance_add_right hΘmem2 hΘmem2 ((hε i).hasGaussianLaw.memLp_two),
      covariance_self hΘmem2.aemeasurable, hΘVar, hcovΘε i, add_zero]
  rw [Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦ hi i]
  simp [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]

/-- The covariance of the summed observation with itself is `n (n·a + s)`: the prior variance
repeats in every cell, the noise variance only on the diagonal. -/
private lemma cov_obsSum {n : ℕ} {Θ : Ω → ℝ} {ε : Fin n → Ω → ℝ} {m : ℝ} {a s : ℝ≥0}
    {P : Measure Ω} [IsFiniteMeasure P] (hΘ : HasLaw Θ (gaussianReal m a) P)
    (hε : ∀ i, HasLaw (ε i) (gaussianReal 0 s) P)
    (hind : iIndepFun (fun o : Option (Fin n) ↦ o.elim Θ ε) P) :
    cov[obsSum Θ ε, obsSum Θ ε; P] = (n : ℝ) * ((n : ℝ) * (a : ℝ) + (s : ℝ)) := by
  by_cases ha : (a : ℝ) = 0
  · -- Degenerate prior: the pairwise table alone gives n·s.
    unfold obsSum
    have hXmem2 : ∀ i, MemLp (fun ω ↦ Θ ω + ε i ω) 2 P :=
      fun i ↦ (hΘ.hasGaussianLaw.memLp_two).add (hε i).hasGaussianLaw.memLp_two
    rw [covariance_fun_sum_fun_sum'
      (fun i (_ : i ∈ Finset.univ) ↦ hXmem2 i) (fun i (_ : i ∈ Finset.univ) ↦ hXmem2 i)]
    rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      (show cov[(fun ω ↦ Θ ω + ε i ω), (fun ω ↦ Θ ω + ε j ω); P]
          = (a : ℝ) + if i = j then (s : ℝ) else 0 from
        cov_obsPair hΘ hε hind i j)]
    have hinner : ∀ i : Fin n,
        ∑ j, ((a : ℝ) + if i = j then (s : ℝ) else 0) = (n : ℝ) * a + s := by
      intro i
      rw [Finset.sum_add_distrib]
      simp [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
        Finset.sum_ite_eq]
    rw [Finset.sum_congr rfl fun i _ ↦ hinner i]
    simp [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
    ring
  · -- Single-index route: every observation loads the latent mean with weight 1, so the sum's
    -- variance is the market variance n²a plus the idiosyncratic n·s.
    have hΘmem2 : MemLp Θ 2 P := hΘ.hasGaussianLaw.memLp_two
    have hεmem2 : ∀ i, MemLp (ε i) 2 P := fun i ↦ (hε i).hasGaussianLaw.memLp_two
    have hΘVar : Var[Θ; P] = (a : ℝ) := by
      have hv : Var[id; P.map Θ] = Var[Θ; P] :=
        variance_map (X := id) (Y := Θ) (by fun_prop) hΘmem2.aemeasurable
      rw [← hv, hΘ.map_eq, variance_id_gaussianReal]
    have hΘVar' : Var[Θ; P] ≠ 0 := by rw [hΘVar]; exact ha
    have hpair : ∀ o o' : Option (Fin n), o ≠ o' →
        (fun o : Option (Fin n) ↦ o.elim Θ ε) o ⟂ᵢ[P] (fun o : Option (Fin n) ↦ o.elim Θ ε) o' :=
      fun o o' hne ↦ hind.indepFun hne
    have hcovΘε : ∀ i, cov[Θ, ε i; P] = 0 := fun i ↦
      (hpair none (some i) (by simp)).covariance_eq_zero hΘmem2 (hεmem2 i)
    have hcovεε : ∀ i j, i ≠ j → cov[ε i, ε j; P] = 0 := fun i j hij ↦
      (hpair (some i) (some j) (by intro hc; exact hij (Option.some.inj hc))).covariance_eq_zero
        (hεmem2 i) (hεmem2 j)
    have hεVar : ∀ i, Var[ε i; P] = (s : ℝ) := fun i ↦ by
      have hv : Var[id; P.map (ε i)] = Var[ε i; P] :=
        variance_map (X := id) (Y := ε i) (by fun_prop) (hεmem2 i).aemeasurable
      rw [← hv, (hε i).map_eq, variance_id_gaussianReal]
    have hsi := variance_singleIndex_portfolio_eq_beta (w := fun _ ↦ (1 : ℝ))
      (β := fun _ ↦ (1 : ℝ)) (RM := Θ) (ε := ε) hΘmem2 hεmem2 hcovΘε hcovεε hΘVar'
    simp only [one_smul] at hsi
    have hconv : obsSum Θ ε = ∑ i, (Θ + ε i) := by
      funext ω
      simp [obsSum, Finset.sum_apply]
    have hmemLp := memLp_obsSum hΘ hε
    rw [covariance_self hmemLp.aemeasurable, hconv, hsi]
    have hcl := cov_latent_obsSum hΘ hε hind
    rw [hconv, covariance_comm] at hcl
    rw [beta, hcl, hΘVar]
    have hsumε : ∑ i, 1 ^ 2 * Var[ε i; P] = (n : ℝ) * (s : ℝ) := by
      simp only [one_pow, one_mul]
      rw [Finset.sum_congr rfl fun i _ ↦ hεVar i]
      simp [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
    rw [hsumε]
    field_simp


/-- **The credibility weight is the regression beta.** The least-squares slope of the latent
mean on the sample mean, `beta cov[Θ, X̄] Var[X̄]`, is the credibility weight `n·a/(n·a+s)`:
in the distribution-free model this is the `n/(n+κ)` of `buhlmann_mse_le`. -/
theorem credibility_weight_eq_beta {n : ℕ} {Θ : Ω → ℝ} {ε : Fin n → Ω → ℝ} {m : ℝ} {a s : ℝ≥0}
    (hn : 0 < n) (hs : s ≠ 0)
    (hΘ : HasLaw Θ (gaussianReal m a) P) (hε : ∀ i, HasLaw (ε i) (gaussianReal 0 s) P)
    (hind : iIndepFun (fun o : Option (Fin n) ↦ o.elim Θ ε) P) :
    beta cov[Θ, fun ω ↦ 1 / (n : ℝ) * ∑ i, (Θ ω + ε i ω); P]
        Var[fun ω ↦ 1 / (n : ℝ) * ∑ i, (Θ ω + ε i ω); P]
      = (n * a / (n * a + s) : ℝ) := by
  have hn' : ((n : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hn)
  have hsp : 0 < (s : ℝ) := by
    have hne : (s : ℝ) ≠ 0 := fun hc ↦ hs (NNReal.coe_eq_zero.mp hc)
    exact lt_of_le_of_ne (NNReal.coe_nonneg s) (Ne.symm hne)
  have hden : ((n : ℝ) * (a : ℝ) + (s : ℝ)) ≠ 0 := by
    have h1 : 0 ≤ (n : ℝ) * (a : ℝ) := mul_nonneg (Nat.cast_nonneg n) (NNReal.coe_nonneg a)
    linarith
  rw [beta, covariance_const_mul_right (1 / (n : ℝ)), variance_const_mul,
    show ((fun ω ↦ ∑ i, (Θ ω + ε i ω)) = obsSum Θ ε) from rfl,
    cov_latent_obsSum hΘ hε hind, ← covariance_self (memLp_obsSum hΘ hε).aemeasurable,
    cov_obsSum hΘ hε hind]
  field_simp


/-- **The premium predicts the next claim.** For a next claim `ε'` of law `N(0, s)`
independent of the observations, the conditional expectation of `Θ + ε'` given the data is the
credibility premium itself: the credibility premium is the best prediction of the next claim. -/
theorem condExp_nextClaim_gaussian {n : ℕ} {Θ : Ω → ℝ} {ε : Fin n → Ω → ℝ} {ε' : Ω → ℝ}
    {m : ℝ} {a s : ℝ≥0}
    (hn : 0 < n) (hs : s ≠ 0) (hΘm : Measurable Θ) (hεm : ∀ i, Measurable (ε i))
    (hm' : Measurable ε')
    (hΘ : HasLaw Θ (gaussianReal m a) P) (hε : ∀ i, HasLaw (ε i) (gaussianReal 0 s) P)
    (hε' : HasLaw ε' (gaussianReal 0 s) P)
    (hind : iIndepFun (fun o : Option (Fin n) ↦ o.elim Θ ε) P)
    (hind' : ε' ⟂ᵢ[P] fun (ω : Ω) (i : Fin n) ↦ Θ ω + ε i ω) :
    P[fun ω ↦ Θ ω + ε' ω |
        MeasurableSpace.comap (fun ω (i : Fin n) ↦ Θ ω + ε i ω) inferInstance]
      =ᵐ[P] fun ω ↦ m + MathFinLib.beta cov[Θ, fun ω ↦ 1 / (n : ℝ) * ∑ i, (Θ ω + ε i ω); P]
          Var[fun ω ↦ 1 / (n : ℝ) * ∑ i, (Θ ω + ε i ω); P]
            * ((∑ i, (Θ ω + ε i ω)) / n - m) := by
  classical
  rw [credibility_weight_eq_beta hn hs hΘ hε hind]
  have hmain := condExp_latent_gaussian hs hΘm hεm hΘ hε hind
  have hε'mem2 : MemLp ε' 2 P := (hε'.hasGaussianLaw).memLp_two
  have hleobs : MeasurableSpace.comap (fun (ω : Ω) (i : Fin n) ↦ Θ ω + ε i ω) inferInstance ≤ mΩ :=
    (measurable_pi_iff.mpr fun i ↦ hΘm.add (hεm i)).comap_le
  have hInd : Indep (MeasurableSpace.comap ε' inferInstance)
      (MeasurableSpace.comap (fun (ω : Ω) (i : Fin n) ↦ Θ ω + ε i ω) inferInstance) P :=
    (IndepFun_iff_Indep ε' (fun (ω : Ω) (i : Fin n) ↦ Θ ω + ε i ω) P).mp hind'
  have hE' : ∫ ω, ε' ω ∂P = 0 := by
    have h1 : ∫ y : ℝ, y ∂(P.map ε') = ∫ ω, ε' ω ∂P :=
      integral_map hm'.aemeasurable (by fun_prop)
    rw [hε'.map_eq, integral_id_gaussianReal] at h1
    exact h1.symm
  have hcond' : P[ε' | MeasurableSpace.comap (fun (ω : Ω) (i : Fin n) ↦ Θ ω + ε i ω) inferInstance]
      =ᵐ[P] fun _ ↦ (0 : ℝ) := by
    have hcc := condExp_indep_eq (hm'.comap_le) hleobs
      (Measurable.of_comap_le le_rfl).stronglyMeasurable hInd
    rw [hE'] at hcc
    exact hcc
  refine (condExp_add ((hΘ.hasGaussianLaw.memLp_two).integrable one_le_two)
    (hε'mem2.integrable one_le_two) _).trans ?_
  filter_upwards [hmain, hcond'] with ω hωm hωc
  simp only [Pi.add_apply]
  rw [hωm, hωc]
  simp


/-- **No affine predictor of the sample mean beats the credibility premium.** In the
normal-normal model with at least one observation, the credibility premium
`m + Z (X̄ - m)` has mean squared error, as a predictor of `Θ`, at most that of every affine
predictor `c + b X̄`: the affine half of Bühlmann's theorem, by the general least-squares
property of the beta. -/
theorem mse_ge_credibilityPremium {n : ℕ} {Θ : Ω → ℝ} {ε : Fin n → Ω → ℝ} {m : ℝ} {a s : ℝ≥0}
    (hn : 0 < n) (hs : s ≠ 0) (hΘm : Measurable Θ) (hεm : ∀ i, Measurable (ε i))
    (hΘ : HasLaw Θ (gaussianReal m a) P) (hε : ∀ i, HasLaw (ε i) (gaussianReal 0 s) P)
    (hind : iIndepFun (fun o : Option (Fin n) ↦ o.elim Θ ε) P)
    (c b : ℝ) :
    ∫ ω, (Θ ω - (m + MathFinLib.beta cov[Θ, fun ω ↦ 1 / (n : ℝ) * ∑ i, (Θ ω + ε i ω); P]
        Var[fun ω ↦ 1 / (n : ℝ) * ∑ i, (Θ ω + ε i ω); P]
          * ((∑ i, (Θ ω + ε i ω)) / n - m))) ^ 2 ∂P
      ≤ ∫ ω, (Θ ω - (c + b * ((∑ i, (Θ ω + ε i ω)) / n))) ^ 2 ∂P := by
  classical
  rw [credibility_weight_eq_beta hn hs hΘ hε hind]
  set Z : ℝ := (n * a / (n * a + s) : ℝ) with hZdef
  have hnz : ((n : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsp : 0 < (s : ℝ) := by
    have hne : (s : ℝ) ≠ 0 := fun hc ↦ hs (NNReal.coe_eq_zero.mp hc)
    exact lt_of_le_of_ne (NNReal.coe_nonneg s) (Ne.symm hne)
  have hden : ((n : ℝ) * (a : ℝ) + (s : ℝ)) ≠ 0 := by
    have h1 : 0 ≤ (n : ℝ) * (a : ℝ) := mul_nonneg (Nat.cast_nonneg n) (NNReal.coe_nonneg a)
    linarith
  set X : Ω → ℝ := fun ω ↦ ∑ i ∈ Finset.univ, (Θ ω + ε i ω) with hXdef
  have hΘg : HasGaussianLaw Θ P := hΘ.hasGaussianLaw
  have hΘmem2 : MemLp Θ 2 P := hΘg.memLp_two
  have hεmem2 : ∀ i, MemLp (ε i) 2 P := fun i ↦ (hε i).hasGaussianLaw.memLp_two
  have hΘE : ∫ ω, Θ ω ∂P = m := by
    have h1 : ∫ y : ℝ, y ∂(P.map Θ) = ∫ ω, Θ ω ∂P :=
      integral_map hΘm.aemeasurable (by fun_prop)
    rw [hΘ.map_eq, integral_id_gaussianReal] at h1
    exact h1.symm
  have hεE : ∀ i, ∫ ω, ε i ω ∂P = 0 := fun i ↦ by
    have h1 : ∫ y : ℝ, y ∂(P.map (ε i)) = ∫ ω, ε i ω ∂P :=
      integral_map (hεm i).aemeasurable (by fun_prop)
    rw [(hε i).map_eq, integral_id_gaussianReal] at h1
    exact h1.symm
  have hXmem2 : ∀ i, MemLp (fun ω ↦ Θ ω + ε i ω) 2 P := fun i ↦ hΘmem2.add (hεmem2 i)
  have hmemLpX : MemLp X 2 P := memLp_obsSum hΘ hε
  have hvarX : Var[X; P] ≠ 0 := by
    rw [show X = obsSum Θ ε from rfl, ← covariance_self (memLp_obsSum hΘ hε).aemeasurable,
      cov_obsSum hΘ hε hind]
    exact mul_ne_zero hnz hden
  have hEX : ∫ ω, X ω ∂P = (n : ℝ) * m := by
    rw [hXdef]
    simp only []
    have hintX : ∀ i : Fin n, Integrable (fun ω ↦ Θ ω + ε i ω) P :=
      fun i ↦ (hXmem2 i).integrable one_le_two
    rw [integral_finsetSum Finset.univ fun i (_ : i ∈ Finset.univ) ↦ hintX i]
    have hi : ∀ i : Fin n, ∫ a, (fun ω ↦ Θ ω + ε i ω) a ∂P = m := fun i ↦ by
      simp only []
      rw [integral_add ((hΘg.memLp_two).integrable one_le_two)
        ((hεmem2 i).integrable one_le_two), hΘE, hεE i]
      simp
    rw [Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦ hi i]
    simp [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
  have haffL : ∀ t : ℝ, m + Z * (t / (n : ℝ) - m)
      = m + ((n : ℝ) * (a : ℝ) / ((n : ℝ) * ((n : ℝ) * (a : ℝ) + (s : ℝ)))) *
        (t - (n : ℝ) * m) := by
    intro t
    rw [hZdef]
    field_simp
  have haffR : ∀ t : ℝ, c + b * (t / (n : ℝ)) = c + (b / (n : ℝ)) * t := by
    intro t
    field_simp
  have h' := integral_sq_affine_le hΘmem2 hmemLpX hvarX c (b / (n : ℝ))
  rw [hΘE, hEX] at h'
  rw [show X = obsSum Θ ε from rfl] at h'
  rw [beta, cov_latent_obsSum hΘ hε hind,
    ← covariance_self (memLp_obsSum hΘ hε).aemeasurable, cov_obsSum hΘ hε hind] at h'
  refine le_trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun ω ↦
    congrArg (fun u : ℝ ↦ (Θ ω - u) ^ 2) (haffL (∑ i, (Θ ω + ε i ω))))))
    (le_trans h' (le_of_eq (integral_congr_ae (Eventually.of_forall fun ω ↦
    congrArg (fun u : ℝ ↦ (Θ ω - u) ^ 2)
      (haffR (∑ i, (Θ ω + ε i ω))).symm))))


end MathFinLib
