/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye, Raphael Coelho
-/
module

public import MathFinLib.Models.BlackScholes.AsianArithmeticAverageStrike

/-!
# The conditional variance of a weighted lognormal basket

For a pre-Brownian `W`, fixing dates `tₖ` and weights `uₖ` with `uᵀCu > 0`
(`Cᵢⱼ = σ² min(tᵢ, tⱼ)`), the standardized contrast `Z` of `brownian_regression` and the basket
`X = ∑ₖ uₖ S_{tₖ}` with `S_t = S exp((r − σ²/2)t + σW_t)`: the conditional variance of `X` given
`σ(Z)` and its expectation are finite double sums. With `Fₖ = S e^{r tₖ}` and
`cₖ = condRate σ t u k`,

  `E[Var(X | Z)] = ∑ᵢ∑ⱼ uᵢuⱼ FᵢFⱼ (exp(σ² min(tᵢ, tⱼ)) − exp(cᵢcⱼ))`.

## Main definitions

* `condVarExpSum`: the conditional variance `Var(X | Z = z)`.

## Main results

* `condVar_ae_eq_condVarExpSum`: given `σ(Z)`, the conditional variance of the basket is almost
  surely `condVarExpSum … (Z ω)`.
* `integral_condVarExpSum_eq`: the expectation of `condVarExpSum … (Z ω)` as a double sum.
* `integral_sq_residual_eq_condVarExpSum`: `E[(X − g(Z))²] = E[condVarExpSum … (Z ω)]`, where
  `g(Z)` is the conditional mean `expSum u d c (Z)`.
* `memLp_residual_of_preBrownian`: the residual `X − g(Z)` is square-integrable.

## References

* [G. W. P. Thompson, *Fast narrow bounds on the value of Asian options*][ThompsonAsianBounds], §3
* [L. C. G. Rogers and Z. Shi, *The value of an Asian option*][RogersShi1995]

## Tags

arithmetic Asian option, conditional variance, lognormal basket, Gaussian regression,
MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib

namespace AsianAverageStrike

open MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω}

/-- The conditional variance `Var(X | Z = z)` of the weighted lognormal basket
`X = ∑ₖ uₖ S_{tₖ}` given the standardized contrast `Z` (`condVar_ae_eq_condVarExpSum`):
`∑ᵢ∑ⱼ uᵢuⱼ mᵢ(z) mⱼ(z) (exp(σ² min(tᵢ, tⱼ) − cᵢcⱼ) − 1)`, where `cₖ = condRate σ t u k` and
`mₖ(z) = S exp(r tₖ) exp(cₖ z − cₖ²/2)` is the conditional mean of `S_{tₖ}`. -/
noncomputable def condVarExpSum (S r σ : ℝ) {m : ℕ} (ts u : Fin m → ℝ) (z : ℝ) : ℝ :=
  let c := condRate σ ts u
  let g := fun k ↦ u k * (S * Real.exp (r * ts k) * Real.exp (c k * z - c k ^ 2 / 2))
  ∑ i, ∑ j, g i * g j * (Real.exp (σ ^ 2 * min (ts i) (ts j) - c i * c j) - 1)

/-- `cov[σ W_s, σ W_t] = σ² min(s, t)`. -/
private lemma covariance_const_mul_eval {W : ℝ≥0 → Ω → ℝ} (hW : IsMeasurablePathPreBrownian W P)
    (σ : ℝ) (s t : ℝ≥0) :
    cov[fun ω ↦ σ * W s ω, fun ω ↦ σ * W t ω; P] = σ ^ 2 * min (s : ℝ) t := by
  rw [covariance_const_mul_left, covariance_const_mul_right]
  have h := hW.covariance_eval s t
  simp only [NNReal.coe_min] at h ⊢
  rw [h]
  ring

/-- **The conditional variance in closed form.** Under the regression data of
`brownian_regression`, the conditional variance of the weighted basket `X = ∑ₖ uₖ S_{tₖ}` given
`σ(Z)` is almost surely `condVarExpSum … (Z ω)`. -/
theorem condVar_ae_eq_condVarExpSum {W : ℝ≥0 → Ω → ℝ} (hW : IsMeasurablePathPreBrownian W P)
    [IsProbabilityMeasure P] {m : ℕ} (S r σ : ℝ) (ts : Fin m → ℝ≥0) (u : Fin m → ℝ)
    (hvar : 0 < ∑ i, ∑ j, u i * u j * (σ ^ 2 * min (ts i : ℝ) (ts j))) :
    let sd := Real.sqrt (∑ i, ∑ j, u i * u j * (σ ^ 2 * min (ts i : ℝ) (ts j)))
    let Z := fun ω ↦ σ / sd * ∑ j, u j * W (ts j) ω
    let X := fun ω ↦ ∑ k, u k * (S * Real.exp ((r - σ ^ 2 / 2) * (ts k : ℝ)
        + σ * W (ts k) ω))
    Var[X; P | MeasurableSpace.comap Z inferInstance]
      =ᵐ[P] fun ω ↦ condVarExpSum S r σ (fun j ↦ (ts j : ℝ)) u (Z ω) := by
  intro sd Z X
  obtain ⟨hlaw, hZm, hk⟩ := brownian_regression hW ts u σ hvar
  set a := fun k ↦ u k * (S * Real.exp ((r - σ ^ 2 / 2) * (ts k : ℝ))) with ha
  have hX : X = fun ω ↦ ∑ k, a k * Real.exp (σ * W (ts k) ω) :=
    funext fun ω ↦ Finset.sum_congr rfl fun k _ ↦ by rw [Real.exp_add]; ring
  rw [hX]
  refine (condVar_sum_mul_exp_of_gaussianPairs hlaw hZm (fun k ω ↦ σ * W (ts k) ω) a
    (fun k ↦ (hk k).1) fun i j ↦ brownian_add_pair_gaussian hW.toIsPreBrownianReal ts u σ
      (σ / sd) i j).trans (.of_forall fun ω ↦ ?_)
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hg (k) : a k * Real.exp (0 + condRate σ (fun j ↦ (ts j : ℝ)) u k * Z ω
        + (σ ^ 2 * ts k - condRate σ (fun j ↦ (ts j : ℝ)) u k ^ 2) / 2)
      = u k * (S * Real.exp (r * ts k) * Real.exp (condRate σ (fun j ↦ (ts j : ℝ)) u k * Z ω
          - condRate σ (fun j ↦ (ts j : ℝ)) u k ^ 2 / 2)) := by
    simp only [ha, mul_assoc, ← Real.exp_add]
    ring_nf
  dsimp only
  rw [(hk i).2.1, (hk j).2.1, (hk i).2.2.1, (hk j).2.2.1, (hk i).2.2.2, (hk j).2.2.2,
    covariance_const_mul_eval hW, hg, hg]

/-- **The expected conditional variance of the basket.** Under the regression data of
`brownian_regression`, with `Fₖ = S e^{r tₖ}` and `cₖ = condRate σ t u k`,
`E[condVarExpSum … (Z ω)] = ∑ᵢ∑ⱼ uᵢuⱼ FᵢFⱼ (exp(σ² min(tᵢ, tⱼ)) − exp(cᵢcⱼ))`. -/
theorem integral_condVarExpSum_eq {W : ℝ≥0 → Ω → ℝ} (hW : IsMeasurablePathPreBrownian W P)
    [IsProbabilityMeasure P] {m : ℕ} (S r σ : ℝ) (ts : Fin m → ℝ≥0) (u : Fin m → ℝ)
    (hvar : 0 < ∑ i, ∑ j, u i * u j * (σ ^ 2 * min (ts i : ℝ) (ts j))) :
    let sd := Real.sqrt (∑ i, ∑ j, u i * u j * (σ ^ 2 * min (ts i : ℝ) (ts j)))
    let Z := fun ω ↦ σ / sd * ∑ j, u j * W (ts j) ω
    let F := fun k ↦ S * Real.exp (r * (ts k : ℝ))
    let c := condRate σ (fun j ↦ (ts j : ℝ)) u
    ∫ ω, condVarExpSum S r σ (fun j ↦ (ts j : ℝ)) u (Z ω) ∂P
      = ∑ i, ∑ j, u i * u j * F i * F j
        * (Real.exp (σ ^ 2 * min (ts i : ℝ) (ts j)) - Real.exp (c i * c j)) := by
  intro sd Z F c
  obtain ⟨hlaw, hZm, hk⟩ := brownian_regression hW ts u σ hvar
  set a := fun k ↦ u k * (S * Real.exp ((r - σ ^ 2 / 2) * (ts k : ℝ))) with ha
  have hX : (fun ω ↦ ∑ k, u k * (S * Real.exp ((r - σ ^ 2 / 2) * (ts k : ℝ) + σ * W (ts k) ω)))
      = fun ω ↦ ∑ k, a k * Real.exp (σ * W (ts k) ω) :=
    funext fun ω ↦ Finset.sum_congr rfl fun k _ ↦ by rw [Real.exp_add]; ring
  rw [← integral_congr_ae (condVar_ae_eq_condVarExpSum hW S r σ ts u hvar), hX]
  refine (integral_condVar_sum_mul_exp_of_gaussianPairs hlaw hZm (fun k ω ↦ σ * W (ts k) ω) a
    (fun k ↦ (hk k).1) fun i j ↦ brownian_add_pair_gaussian hW.toIsPreBrownianReal ts u σ
      (σ / sd) i j).trans ?_
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hF (k) : a k * Real.exp (0 + σ ^ 2 * ts k / 2) = u k * F k := by
    simp only [ha, F, mul_assoc, ← Real.exp_add]
    ring_nf
  dsimp only
  rw [(hk i).2.1, (hk j).2.1, (hk i).2.2.1, (hk j).2.2.1, (hk i).2.2.2, (hk j).2.2.2,
    covariance_const_mul_eval hW, hF, hF]
  ring

/-- Under the regression data of `brownian_regression`, each fixing, the basket and its
conditional mean are square-integrable: all are built from exponentials of Gaussian variables. -/
private lemma memLp_fixing_basket_condMean {W : ℝ≥0 → Ω → ℝ} (hW : IsMeasurablePathPreBrownian W P)
    [IsProbabilityMeasure P] {m : ℕ} (S r σ : ℝ)
    (ts : Fin m → ℝ≥0) (u : Fin m → ℝ)
    (hvar : 0 < ∑ i, ∑ j, u i * u j * (σ ^ 2 * min (ts i : ℝ) (ts j))) :
    let sd := Real.sqrt (∑ i, ∑ j, u i * u j * (σ ^ 2 * min (ts i : ℝ) (ts j)))
    let Z := fun ω ↦ σ / sd * ∑ j, u j * W (ts j) ω
    let G := fun ω ↦ expSum u (condShift (fun k ↦ S * Real.exp (r * (ts k : ℝ)))
        (condRate σ (fun j ↦ (ts j : ℝ)) u)) (condRate σ (fun j ↦ (ts j : ℝ)) u) (Z ω)
    (∀ k, MemLp (fun ω ↦ S * Real.exp ((r - σ ^ 2 / 2) * (ts k : ℝ) + σ * W (ts k) ω)) 2 P)
      ∧ MemLp (fun ω ↦ ∑ k, u k * (S * Real.exp ((r - σ ^ 2 / 2) * (ts k : ℝ)
        + σ * W (ts k) ω))) 2 P
      ∧ MemLp G 2 P := by
  intro sd Z G
  obtain ⟨hlaw, -, -⟩ := brownian_regression hW ts u σ hvar
  have hS (k) : MemLp (fun ω ↦ S * Real.exp ((r - σ ^ 2 / 2) * (ts k : ℝ) + σ * W (ts k) ω)) 2 P :=
    ((memLp_exp_mul_eval hW.toIsPreBrownianReal (ts k) σ).const_mul
      (S * Real.exp ((r - σ ^ 2 / 2) * (ts k : ℝ)))).ae_eq (.of_forall fun ω ↦ by
        simp only [Real.exp_add]; ring)
  refine ⟨hS, memLp_finsetSum _ fun k _ ↦ (hS k).const_mul (u k), ?_⟩
  simp only [G, expSum, Real.exp_add]
  exact memLp_finsetSum _ fun k _ ↦
    ((memLp_exp_of_hasGaussianLaw (hlaw.hasGaussianLaw.fun_smul _)).const_mul _).const_mul _

/-- The exponential sum at the contrast is the conditional mean of the basket given `σ(Z)`. -/
private lemma expSum_ae_eq_condExp {W : ℝ≥0 → Ω → ℝ} (hW : IsMeasurablePathPreBrownian W P)
    [IsProbabilityMeasure P] {m : ℕ} (S r σ : ℝ) (hS : 0 < S)
    (ts : Fin m → ℝ≥0) (u : Fin m → ℝ)
    (hvar : 0 < ∑ i, ∑ j, u i * u j * (σ ^ 2 * min (ts i : ℝ) (ts j))) :
    let sd := Real.sqrt (∑ i, ∑ j, u i * u j * (σ ^ 2 * min (ts i : ℝ) (ts j)))
    let Z := fun ω ↦ σ / sd * ∑ j, u j * W (ts j) ω
    let X := fun ω ↦ ∑ k, u k * (S * Real.exp ((r - σ ^ 2 / 2) * (ts k : ℝ)
        + σ * W (ts k) ω))
    let G := fun ω ↦ expSum u (condShift (fun k ↦ S * Real.exp (r * (ts k : ℝ)))
        (condRate σ (fun j ↦ (ts j : ℝ)) u)) (condRate σ (fun j ↦ (ts j : ℝ)) u) (Z ω)
    G =ᵐ[P] P[X | MeasurableSpace.comap Z inferInstance] := by
  intro sd Z X G
  obtain ⟨-, hZm, -⟩ := brownian_regression hW ts u σ hvar
  obtain ⟨-, hX, hG⟩ := memLp_fixing_basket_condMean hW S r σ ts u hvar
  exact ae_eq_condExp_of_forall_setIntegral_eq hZm.comap_le (hX.integrable one_le_two)
    (fun _ _ _ ↦ (hG.integrable one_le_two).integrableOn)
    (fun s hs _ ↦ setIntegral_expSum_eq_of_preBrownian hW S r σ hS ts u hvar s hs)
    (((continuous_expSum _ _ _).measurable.comp (comap_measurable Z)).aestronglyMeasurable)

/-- **The mean squared residual is the expected conditional variance.** Under the regression data
of `brownian_regression`, the squared distance of the weighted basket `X = ∑ₖ uₖ S_{tₖ}` from its
conditional mean `expSum u d c (Z ω)` has expectation `E[condVarExpSum … (Z ω)]`, the
`E[Var(X | Z)]` of the conditioning bound. -/
theorem integral_sq_residual_eq_condVarExpSum {W : ℝ≥0 → Ω → ℝ}
    (hW : IsMeasurablePathPreBrownian W P) [IsProbabilityMeasure P] {m : ℕ} (S r σ : ℝ) (hS : 0 < S)
    (ts : Fin m → ℝ≥0) (u : Fin m → ℝ)
    (hvar : 0 < ∑ i, ∑ j, u i * u j * (σ ^ 2 * min (ts i : ℝ) (ts j))) :
    let sd := Real.sqrt (∑ i, ∑ j, u i * u j * (σ ^ 2 * min (ts i : ℝ) (ts j)))
    let Z := fun ω ↦ σ / sd * ∑ j, u j * W (ts j) ω
    let X := fun ω ↦ ∑ k, u k * (S * Real.exp ((r - σ ^ 2 / 2) * (ts k : ℝ)
        + σ * W (ts k) ω))
    let G := fun ω ↦ expSum u (condShift (fun k ↦ S * Real.exp (r * (ts k : ℝ)))
        (condRate σ (fun j ↦ (ts j : ℝ)) u)) (condRate σ (fun j ↦ (ts j : ℝ)) u) (Z ω)
    ∫ ω, (X ω - G ω) ^ 2 ∂P
      = ∫ ω, condVarExpSum S r σ (fun j ↦ (ts j : ℝ)) u (Z ω) ∂P := by
  intro sd Z X G
  obtain ⟨-, hZm, -⟩ := brownian_regression hW ts u σ hvar
  calc ∫ ω, (X ω - G ω) ^ 2 ∂P
      = ∫ ω, ((X - P[X | MeasurableSpace.comap Z inferInstance]) ^ 2) ω ∂P :=
        integral_congr_ae ((expSum_ae_eq_condExp hW S r σ hS ts u hvar).mono
          fun ω h ↦ congrArg (fun y ↦ (X ω - y) ^ 2) h)
    _ = ∫ ω, (Var[X; P | MeasurableSpace.comap Z inferInstance]) ω ∂P :=
        (integral_condExp hZm.comap_le).symm
    _ = _ := integral_congr_ae (condVar_ae_eq_condVarExpSum hW S r σ ts u hvar)

/-- **The conditional residual is square-integrable.** Under the regression data of
`brownian_regression`, the weighted lognormal basket minus its conditional mean given the
standardized contrast is in `L²`: each fixing is a Gaussian-affine exponential, and so is the
conditional mean. This is the square-integrability the conditioning bound's Cauchy-Schwarz
step consumes. -/
theorem memLp_residual_of_preBrownian {W : ℝ≥0 → Ω → ℝ} (hW : IsMeasurablePathPreBrownian W P)
    [IsProbabilityMeasure P] {m : ℕ} (S r σ : ℝ)
    (ts : Fin m → ℝ≥0) (u : Fin m → ℝ)
    (hvar : 0 < ∑ i, ∑ j, u i * u j * (σ ^ 2 * min (ts i : ℝ) (ts j))) :
    let sd := Real.sqrt (∑ i, ∑ j, u i * u j * (σ ^ 2 * min (ts i : ℝ) (ts j)))
    let Z := fun ω ↦ σ / sd * ∑ j, u j * W (ts j) ω
    let X := fun ω ↦ ∑ k, u k * (S * Real.exp ((r - σ ^ 2 / 2) * (ts k : ℝ)
        + σ * W (ts k) ω))
    let G := fun ω ↦ expSum u (condShift (fun k ↦ S * Real.exp (r * (ts k : ℝ)))
        (condRate σ (fun j ↦ (ts j : ℝ)) u)) (condRate σ (fun j ↦ (ts j : ℝ)) u) (Z ω)
    MemLp (fun ω ↦ X ω - G ω) 2 P := by
  intro sd Z X G
  obtain ⟨-, hX, hG⟩ := memLp_fixing_basket_condMean hW S r σ ts u hvar
  exact hX.sub hG

end AsianAverageStrike

end MathFinLib
