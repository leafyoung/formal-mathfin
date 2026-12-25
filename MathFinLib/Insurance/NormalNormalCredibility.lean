/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Choice.Portfolio.RegressionBeta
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

## References

The statements are the specification of the normal-normal exact-credibility case (the
Gaussian case of exact credibility); the proofs stand on Mathlib's Gaussian and
conditional-expectation library and on the library's least-squares beta.
* [H. Bühlmann and A. Gisler, *A Course in Credibility Theory and its
  Applications*][BuhlmannGisler2005]

## Tags

credibility, exact credibility, normal-normal model, conditional expectation, conjugate normal,
MSC 62P05, JEL G22
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

namespace MathFinLib

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- A family whose full vector has a Gaussian law is a Gaussian process. -/
private lemma isGaussianProcess_of_hasGaussianLaw {ι : Type*} [Fintype ι] {X : ι → Ω → ℝ}
    (h : HasGaussianLaw (fun ω ↦ (X · ω)) P) : IsGaussianProcess X P := by
  refine ⟨fun I ↦ ?_⟩
  let L : (ι → ℝ) →L[ℝ] ((i : I) → ℝ) := .pi fun x : I ↦ .proj (x : ι)
  have heq : (fun ω ↦ I.restrict (X · ω)) = fun ω ↦ L (X · ω) := rfl
  rw [heq]
  exact h.map_fun L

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
    have h1 : ∫ y : ℝ, y ∂(P.map Θ) = ∫ ω, Θ ω ∂P := integral_map hΘm.aemeasurable (by fun_prop)
    rw [hΘ.map_eq, integral_id_gaussianReal] at h1
    exact h1.symm
  have hεE : ∀ i, ∫ ω, ε i ω ∂P = 0 := fun i ↦ by
    have h1 : ∫ y : ℝ, y ∂(P.map (ε i)) = ∫ ω, ε i ω ∂P :=
      integral_map (hεm i).aemeasurable (by fun_prop)
    rw [(hε i).map_eq, integral_id_gaussianReal] at h1
    exact h1.symm
  have hΘVar : Var[Θ; P] = (a : ℝ) := by
    have hvm : Var[id; P.map Θ] = Var[Θ; P] :=
      variance_map (X := id) (Y := Θ) (by fun_prop) hΘmem2.aemeasurable
    rw [← hvm, hΘ.map_eq, variance_id_gaussianReal]
  have hεVar : ∀ i, Var[ε i; P] = (s : ℝ) := fun i ↦ by
    have hvm : Var[id; P.map (ε i)] = Var[ε i; P] :=
      variance_map (X := id) (Y := ε i) (by fun_prop) ((hεmem2 i).aemeasurable)
    rw [← hvm, (hε i).map_eq, variance_id_gaussianReal]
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
  have hproc : IsGaussianProcess Y P := isGaussianProcess_of_hasGaussianLaw hfullW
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
    show cov[W, (fun (ω : Ω) ↦ Θ ω + ε i ω); P] = 0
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
      (φ := fun q : Unit → ℝ ↦ q ()) (ψ := id)
      (hproc.indepFun_of_covariance_eq_zero (fun _ ↦ hWmem2.aemeasurable)
        (fun i ↦ (hΘm.add (hεm i)).aemeasurable) (fun _ i ↦ hcovWX' i))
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
      show MeasurableSpace.comap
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

end MathFinLib
