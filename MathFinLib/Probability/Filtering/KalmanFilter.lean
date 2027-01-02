/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Probability.Analysis.SnocEquiv
public import MathFinLib.Probability.Gaussian.LinearGaussianKernel
public import MathFinLib.Probability.Gaussian.MultivariateDensity
public import Mathlib.Probability.Kernel.Composition.WithDensity

/-!
# The Kalman filter as a conditional law, and the likelihood it delivers

The linear Gaussian state-space model is

  `x_{t+1} = c + Φ x_t + w_t`,  `y_t = a + B x_{t+1} + v_t`,

with `x_0 ~ N(m₀, P₀)`, `w_t ~ N(0, Q)`, `v_t ~ N(0, R)` independent, and `R` positive definite.
The state `x` is not observed, the vectors `y` are. The observation `y_t` is made at the time
`t + 1`, so `y_0, …, y_{t-1}` are the observations up to the time `t`.

The Kalman filter is a recursion for a mean and a covariance. This file proves that they are those
of a conditional law: given `y_0, …, y_{t-1}` the state `x_t` is normal with the mean `filterMean t`
and the covariance `filterCov t`. The covariance does not depend on the observations. The next
observation is normal too, given the same past, and the product of these one-step densities is the
density of the whole sample. So the filter computes the likelihood of the parameters.

The proof is an induction on `t` with the two steps of `LinearGaussianKernel`. It uses the noise one
variable at a time: `w_t`, then `v_t`, is independent of everything before it. The covariances
`P₀` and `Q` may be singular. The parameters do not depend on `t`. For uncorrelated
noises with these means and covariances, normal or not, the recursion still gives the best linear
estimate, which is a different theorem and is not proved here.

## Main definitions

* `StateSpaceModel`: the parameters, and `StateSpaceModel.IsAdmissible`, the conditions on the
  covariances.
* `StateSpaceModel.filterMean`, `StateSpaceModel.filterCov`: the recursion, through
  `StateSpaceModel.predictMean`, `StateSpaceModel.predictCov` and `StateSpaceModel.gain`.
* `StateSpaceModel.observationMean`, `StateSpaceModel.innovationCov`: the mean and the covariance of
  the next observation.
* `StateSpaceModel.filterKernel`, `StateSpaceModel.observationKernel`: the normal laws with these
  means and covariances, as kernels from the past observations.
* `StateSpaceModel.IsSolution`: random variables that follow the model.
* `StateSpaceModel.logLikelihood`: the sum of the one-step log densities.

## Main results

* `StateSpaceModel.IsSolution.hasCondDistrib_state`: the law of the state given the observations.
* `StateSpaceModel.IsSolution.hasCondDistrib_obs`: the law of the next observation given the
  earlier ones.
* `StateSpaceModel.IsSolution.hasLaw_obs`: the joint law of the observations has the
  density `exp (logLikelihood T)`.

## References

* [S. Särkkä, *Bayesian Filtering and Smoothing*][Sarkka2013], Theorem 4.2 (the filter), Theorem
  12.3 (the likelihood)

## Tags

Kalman filter, state-space model, conditional distribution, likelihood, MSC 60G35, MSC 93E11
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The parameters of a linear Gaussian state-space model
`x_{t+1} = c + Φ x_t + w_t`, `y_t = a + B x_{t+1} + v_t`, with `w_t ~ N(0, Q)`, `v_t ~ N(0, R)` and
`x_0 ~ N(m₀, P₀)`. The matrices `Q`, `R`, `P₀` are arbitrary here; `IsAdmissible` makes them
covariances. -/
structure StateSpaceModel (ι κ : Type*) where
  /-- The constant `c` of the state equation. -/
  c : EuclideanSpace ℝ ι
  /-- The transition matrix `Φ`. -/
  Φ : Matrix ι ι ℝ
  /-- The covariance `Q` of the state noise. -/
  Q : Matrix ι ι ℝ
  /-- The constant `a` of the observation equation. -/
  a : EuclideanSpace ℝ κ
  /-- The loadings `B` of the observations on the state. -/
  B : Matrix κ ι ℝ
  /-- The covariance `R` of the observation noise. -/
  R : Matrix κ κ ℝ
  /-- The mean `m₀` of the initial state. -/
  m₀ : EuclideanSpace ℝ ι
  /-- The covariance `P₀` of the initial state. -/
  P₀ : Matrix ι ι ℝ

namespace StateSpaceModel

variable (M : StateSpaceModel ι κ)

/-- The covariance of the state after `t` observations, by the recursion
`P⁻ = Φ P Φᵀ + Q`, `P = P⁻ - K S Kᵀ`. No observation enters it. -/
noncomputable def filterCov : ℕ → Matrix ι ι ℝ
  | 0 => M.P₀
  | t + 1 => gaussianUpdateCov M.B (M.Φ * filterCov t * M.Φᵀ + M.Q) M.R

/-- The covariance of `x_{t+1}` given `t` observations, `P⁻ = Φ P Φᵀ + Q`. -/
noncomputable def predictCov (t : ℕ) : Matrix ι ι ℝ := M.Φ * M.filterCov t * M.Φᵀ + M.Q

/-- The covariance of the next observation given `t` observations, `S = B P⁻ Bᵀ + R`. -/
noncomputable def innovationCov (t : ℕ) : Matrix κ κ ℝ := M.B * M.predictCov t * M.Bᵀ + M.R

/-- The Kalman gain `K = P⁻ Bᵀ S⁻¹`. -/
noncomputable def gain (t : ℕ) : Matrix ι κ ℝ := gaussianGain M.B (M.predictCov t) M.R

/-- The mean of the state given the observations `h 0, …, h (t - 1)`, by the recursion
`m⁻ = c + Φ m`, `m = m⁻ + K (y - (a + B m⁻))`. -/
noncomputable def filterMean : (t : ℕ) → (Fin t → EuclideanSpace ℝ κ) → EuclideanSpace ℝ ι
  | 0, _ => M.m₀
  | t + 1, h =>
    let p := M.c + toEuclideanLin M.Φ (filterMean t (Fin.init h))
    p + toEuclideanLin (M.gain t) (h (Fin.last t) - (M.a + toEuclideanLin M.B p))

/-- The mean of `x_{t+1}` given `t` observations, `m⁻ = c + Φ m`. -/
noncomputable def predictMean (t : ℕ) (h : Fin t → EuclideanSpace ℝ κ) : EuclideanSpace ℝ ι :=
  M.c + toEuclideanLin M.Φ (M.filterMean t h)

/-- The mean of the next observation given `t` observations, `a + B m⁻`. -/
noncomputable def observationMean (t : ℕ) (h : Fin t → EuclideanSpace ℝ κ) :
    EuclideanSpace ℝ κ :=
  M.a + toEuclideanLin M.B (M.predictMean t h)

theorem filterMean_succ (t : ℕ) (h : Fin (t + 1) → EuclideanSpace ℝ κ) :
    M.filterMean (t + 1) h = M.predictMean t (Fin.init h)
      + toEuclideanLin (M.gain t) (h (Fin.last t) - M.observationMean t (Fin.init h)) := rfl

omit [DecidableEq ι] in
/-- The covariance update `P = P⁻ - K S Kᵀ`. -/
theorem filterCov_succ (t : ℕ) :
    M.filterCov (t + 1) = M.predictCov t - M.gain t * M.innovationCov t * (M.gain t)ᵀ := rfl

@[fun_prop]
theorem measurable_filterMean : (t : ℕ) → Measurable (M.filterMean t)
  | 0 => measurable_const
  | t + 1 => by
    have h : Measurable fun h : Fin (t + 1) → EuclideanSpace ℝ κ ↦ M.filterMean t (Fin.init h) :=
      (measurable_filterMean t).comp (.of_eval fun j ↦ measurable_pi_apply _)
    simp only [funext (M.filterMean_succ t), predictMean, observationMean]
    fun_prop

@[fun_prop]
theorem measurable_predictMean (t : ℕ) : Measurable (M.predictMean t) := by
  unfold predictMean
  fun_prop

@[fun_prop]
theorem measurable_observationMean (t : ℕ) : Measurable (M.observationMean t) := by
  unfold observationMean
  fun_prop

/-- The covariances of a state-space model are admissible: `P₀` and `Q` are positive semidefinite
and `R` is positive definite. -/
structure IsAdmissible : Prop where
  posSemidef_P₀ : M.P₀.PosSemidef
  posSemidef_Q : M.Q.PosSemidef
  posDef_R : M.R.PosDef

variable {M}

omit [DecidableEq ι] in
theorem IsAdmissible.posSemidef_filterCov (hM : M.IsAdmissible) :
    (t : ℕ) → (M.filterCov t).PosSemidef
  | 0 => hM.posSemidef_P₀
  | t + 1 => posSemidef_gaussianUpdateCov
      ((hM.posSemidef_filterCov t).mul_mul_transpose_add hM.posSemidef_Q M.Φ) hM.posDef_R M.B

omit [DecidableEq ι] in
theorem IsAdmissible.posSemidef_predictCov (hM : M.IsAdmissible) (t : ℕ) :
    (M.predictCov t).PosSemidef :=
  (hM.posSemidef_filterCov t).mul_mul_transpose_add hM.posSemidef_Q M.Φ

omit [DecidableEq ι] in
theorem IsAdmissible.posDef_innovationCov (hM : M.IsAdmissible) (t : ℕ) :
    (M.innovationCov t).PosDef :=
  MathFinLib.posDef_innovationCov (hM.posSemidef_predictCov t) hM.posDef_R M.B

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- The processes `x` and `y` follow the model `M` with the noises `w` and `v`:

* `x (t + 1) = c + Φ x_t + w_t` and `y t = a + B x_{t+1} + v_t` at every point of `Ω`;
* `x 0 ~ N(m₀, P₀)`, `w t ~ N(0, Q)` and `v t ~ N(0, R)`;
* `x 0, w 0, v 0, w 1, v 1, …` are independent, stated one variable at a time: each is
  independent of those before it. -/
structure IsSolution (M : StateSpaceModel ι κ) (x : ℕ → Ω → EuclideanSpace ℝ ι)
    (y : ℕ → Ω → EuclideanSpace ℝ κ) (w : ℕ → Ω → EuclideanSpace ℝ ι)
    (v : ℕ → Ω → EuclideanSpace ℝ κ) (μ : Measure Ω) : Prop where
  state_eq : ∀ t ω, x (t + 1) ω = M.c + toEuclideanLin M.Φ (x t ω) + w t ω
  obs_eq : ∀ t ω, y t ω = M.a + toEuclideanLin M.B (x (t + 1) ω) + v t ω
  hasLaw_init : HasLaw (x 0) (multivariateGaussian M.m₀ M.P₀) μ
  hasLaw_w : ∀ t, HasLaw (w t) (multivariateGaussian 0 M.Q) μ
  hasLaw_v : ∀ t, HasLaw (v t) (multivariateGaussian 0 M.R) μ
  indep_w : ∀ t, IndepFun (fun ω ↦ (x 0 ω, fun j : Fin t ↦ (w j ω, v j ω))) (w t) μ
  indep_v : ∀ t, IndepFun (fun ω ↦ ((x 0 ω, fun j : Fin t ↦ (w j ω, v j ω)), w t ω)) (v t) μ

variable {x : ℕ → Ω → EuclideanSpace ℝ ι} {y : ℕ → Ω → EuclideanSpace ℝ κ}
  {w : ℕ → Ω → EuclideanSpace ℝ ι} {v : ℕ → Ω → EuclideanSpace ℝ κ}

/-- The state and the observations up to `t` are a measurable function of the initial state and the
noises before `t`. -/
private lemma IsSolution.exists_eq_comp (h : M.IsSolution x y w v μ) (t : ℕ) :
    ∃ F : EuclideanSpace ℝ ι × (Fin t → EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) →
        (Fin t → EuclideanSpace ℝ κ) × EuclideanSpace ℝ ι, Measurable F ∧
      (fun ω ↦ ((fun j : Fin t ↦ y j ω), x t ω))
        = F ∘ fun ω ↦ (x 0 ω, fun j : Fin t ↦ (w j ω, v j ω)) := by
  induction t with
  | zero => exact ⟨fun p ↦ (fun j ↦ j.elim0, p.1), by fun_prop,
      funext fun ω ↦ Prod.ext (funext fun j ↦ j.elim0) rfl⟩
  | succ t ih =>
    obtain ⟨F, hF, hFe⟩ := ih
    let X (p : EuclideanSpace ℝ ι × (Fin (t + 1) → EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)) :=
      M.c + toEuclideanLin M.Φ (F (p.1, Fin.init p.2)).2 + (p.2 (Fin.last t)).1
    have hF' : Measurable fun p : EuclideanSpace ℝ ι ×
        (Fin (t + 1) → EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) ↦ F (p.1, Fin.init p.2) :=
      hF.comp (measurable_fst.prodMk (.of_eval fun j ↦
        (measurable_pi_apply _).comp measurable_snd))
    have hX : Measurable X := by fun_prop
    refine ⟨fun p ↦ (snocEquiv _ t ((F (p.1, Fin.init p.2)).1,
      M.a + toEuclideanLin M.B (X p) + (p.2 (Fin.last t)).2), X p),
      ((snocEquiv _ t).measurable.comp ((measurable_fst.comp hF').prodMk (by fun_prop))).prodMk
        hX,
      funext fun ω ↦ ?_⟩
    have hω : ((fun j : Fin t ↦ y j ω), x t ω) = F (x 0 ω, fun j : Fin t ↦ (w j ω, v j ω)) :=
      congrFun hFe ω
    have hi : Fin.init (fun j : Fin (t + 1) ↦ (w j ω, v j ω)) = fun j : Fin t ↦ (w j ω, v j ω) :=
      rfl
    have hXω : X (x 0 ω, fun j : Fin (t + 1) ↦ (w j ω, v j ω)) = x (t + 1) ω := by
      simp only [X, hi, ← hω, h.state_eq]
      rfl
    refine Prod.ext (funext (Fin.lastCases ?_ fun j ↦ ?_)) hXω.symm
    · simp only [Function.comp_apply, snocEquiv_apply, Fin.snoc_last, hXω]
      exact h.obs_eq t ω
    · simp only [Function.comp_apply, snocEquiv_apply, Fin.snoc_castSucc, hi, ← hω]
      rfl

/-- The normal law with mean `filterMean` and covariance `filterCov`, as a kernel from the
observations before `t`. It is the law of the state given those observations when the model is
admissible and has a solution (`IsSolution.hasCondDistrib_state`). -/
noncomputable def filterKernel (M : StateSpaceModel ι κ) (t : ℕ) :
    Kernel (Fin t → EuclideanSpace ℝ κ) (EuclideanSpace ℝ ι) :=
  gaussianKernel (M.filterMean t) (M.measurable_filterMean t) (M.filterCov t)

instance (t : ℕ) : IsMarkovKernel (M.filterKernel t) := by
  unfold filterKernel
  infer_instance

/-- The normal law with mean `observationMean` and covariance `innovationCov`, as a kernel from the
observations before `t`. It is the law of the next observation given those when the model is
admissible and has a solution (`IsSolution.hasCondDistrib_obs`). -/
noncomputable def observationKernel (M : StateSpaceModel ι κ) (t : ℕ) :
    Kernel (Fin t → EuclideanSpace ℝ κ) (EuclideanSpace ℝ κ) :=
  gaussianKernel (M.observationMean t) (M.measurable_observationMean t) (M.innovationCov t)

instance (t : ℕ) : IsMarkovKernel (M.observationKernel t) := by
  unfold observationKernel
  infer_instance

/-- One step of the recursion, from the law of the state at `t` to the joint law of the next
observation and the next state. -/
private lemma IsSolution.hasCondDistrib_step [IsProbabilityMeasure μ] (hM : M.IsAdmissible)
    (h : M.IsSolution x y w v μ) (t : ℕ)
    (ht : HasCondDistrib (x t) (fun ω (j : Fin t) ↦ y j ω) (M.filterKernel t) μ) :
    HasCondDistrib (fun ω ↦ (y t ω, x (t + 1) ω)) (fun ω (j : Fin t) ↦ y j ω)
      (M.observationKernel t ⊗ₖ (M.filterKernel (t + 1)).comap
        (snocEquiv _ t) (snocEquiv _ t).measurable) μ := by
  obtain ⟨F, hF, hFe⟩ := h.exists_eq_comp t
  have hw : IndepFun (fun ω ↦ ((fun j : Fin t ↦ y j ω), x t ω)) (w t) μ := by
    rw [hFe]
    exact (h.indep_w t).comp hF measurable_id
  have h1 := HasCondDistrib.gaussian_predict ht (hM.posSemidef_filterCov t) hM.posSemidef_Q
    (h.hasLaw_w t) hw M.c M.Φ
  simp only [← h.state_eq] at h1
  have hv : IndepFun (fun ω ↦ ((fun j : Fin t ↦ y j ω), x (t + 1) ω)) (v t) μ := by
    have he : (fun ω ↦ ((fun j : Fin t ↦ y j ω), x (t + 1) ω))
        = (fun p ↦ ((F p.1).1, M.c + toEuclideanLin M.Φ (F p.1).2 + p.2))
          ∘ fun ω ↦ ((x 0 ω, fun j : Fin t ↦ (w j ω, v j ω)), w t ω) := by
      funext ω
      have hω := congrFun hFe ω
      simp only [Function.comp_apply] at hω ⊢
      rw [← hω, h.state_eq]
    rw [he]
    exact (h.indep_v t).comp (by fun_prop) measurable_id
  have h2 := HasCondDistrib.gaussian_update h1 (hM.posSemidef_predictCov t) hM.posDef_R
    (h.hasLaw_v t) hv M.a M.B
  simp only [← h.obs_eq] at h2
  refine Eq.subst (motive := fun η ↦ HasCondDistrib _ _ (M.observationKernel t ⊗ₖ η) μ)
    (Kernel.ext fun p ↦ ?_) h2
  rw [Kernel.comap_apply, snocEquiv_apply, filterKernel, gaussianKernel_apply,
    gaussianKernel_apply, filterMean_succ, Fin.init_snoc, Fin.snoc_last]
  rfl

/-- **The Kalman filter is a conditional law.** Let `x`, `y` follow the model `M` with admissible
covariances. The law of the state `x_t` given the observations
`y_0, …, y_{t-1}` is normal, with mean `filterMean t` at the observed values and with covariance
`filterCov t`, which does not depend on them. -/
theorem IsSolution.hasCondDistrib_state [IsProbabilityMeasure μ] (hM : M.IsAdmissible)
    (h : M.IsSolution x y w v μ) (t : ℕ) :
    HasCondDistrib (x t) (fun ω (j : Fin t) ↦ y j ω) (M.filterKernel t) μ := by
  induction t with
  | zero =>
    have hx := h.hasLaw_init.aemeasurable
    have hY : (fun ω (j : Fin 0) ↦ y j ω) = fun _ ↦ Fin.elim0 :=
      funext fun _ ↦ Subsingleton.elim _ _
    have hk : M.filterKernel 0 = Kernel.const _ (multivariateGaussian M.m₀ M.P₀) := rfl
    refine ⟨by rw [hY]; fun_prop, ?_⟩
    rw [hk, Measure.compProd_const, hY, Measure.map_const, measure_univ, one_smul,
      Measure.dirac_prod, ← h.hasLaw_init.map_eq,
      AEMeasurable.map_map_of_aemeasurable (by fun_prop) hx]
    rfl
  | succ t ih =>
    have h1 := (h.hasCondDistrib_step hM t ih).of_compProd.comp_right
    refine Eq.subst (motive := fun Y ↦ HasCondDistrib _ Y _ μ) (funext fun ω ↦ funext ?_) h1
    exact Fin.lastCases (by simp [snocEquiv_apply]) fun j ↦ by simp [snocEquiv_apply]

/-- **The law of the next observation.** Let `x`, `y` follow the model `M` with admissible
covariances. Given `y_0, …, y_{t-1}`, the observation `y_t` is normal
with mean `observationMean t` at the observed values and covariance `innovationCov t`. -/
theorem IsSolution.hasCondDistrib_obs [IsProbabilityMeasure μ] (hM : M.IsAdmissible)
    (h : M.IsSolution x y w v μ) (t : ℕ) :
    HasCondDistrib (y t) (fun ω (j : Fin t) ↦ y j ω) (M.observationKernel t) μ := by
  simpa only [Kernel.fst_compProd] using
    (h.hasCondDistrib_step hM t (h.hasCondDistrib_state hM t)).fst

/-- The logarithm of the likelihood of the observations `h 0, …, h (T - 1)`: the sum over `t` of the
log density of the `t`-th one given those before it. It is a log density only for an admissible
model (`IsSolution.hasLaw_obs`); otherwise `innovationCov` can be singular. -/
noncomputable def logLikelihood (M : StateSpaceModel ι κ) :
    (T : ℕ) → (Fin T → EuclideanSpace ℝ κ) → ℝ :=
  fun T h ↦ ∑ t : Fin T, gaussianLogDensity
    (M.observationMean t fun j ↦ h (Fin.castLE t.2.le j)) (M.innovationCov t) (h t)

theorem logLikelihood_succ (M : StateSpaceModel ι κ) (T : ℕ)
    (h : Fin (T + 1) → EuclideanSpace ℝ κ) :
    M.logLikelihood (T + 1) h = M.logLikelihood T (Fin.init h)
      + gaussianLogDensity (M.observationMean T (Fin.init h)) (M.innovationCov T)
        (h (Fin.last T)) := by
  rw [logLikelihood, Fin.sum_univ_castSucc]
  rfl

@[fun_prop]
theorem measurable_logLikelihood (M : StateSpaceModel ι κ) (T : ℕ) :
    Measurable (M.logLikelihood T) :=
  Finset.measurable_sum _ fun t _ ↦ measurable_gaussianLogDensity
    ((M.measurable_observationMean t).comp (by fun_prop)) (measurable_pi_apply t) _

/-- **The filter delivers the likelihood.** Let `x`, `y` follow the model `M` with admissible
covariances. The joint law of the observations `y_0, …, y_{T-1}` has
the density `exp (logLikelihood T)` with respect to the Lebesgue measure: the joint log density is
the sum of the predictive log densities. -/
theorem IsSolution.hasLaw_obs [IsProbabilityMeasure μ] (hM : M.IsAdmissible)
    (h : M.IsSolution x y w v μ) (T : ℕ) :
    HasLaw (fun ω (j : Fin T) ↦ y j ω)
      (volume.withDensity fun h ↦ ENNReal.ofReal (Real.exp (M.logLikelihood T h))) μ := by
  refine ⟨(h.hasCondDistrib_state hM T).aemeasurable_fst, ?_⟩
  induction T with
  | zero =>
    have hY : (fun ω (j : Fin 0) ↦ y j ω) = fun _ ↦ Fin.elim0 :=
      funext fun _ ↦ Subsingleton.elim _ _
    rw [hY, Measure.map_const, measure_univ, one_smul]
    simp only [logLikelihood, Finset.univ_eq_empty, Finset.sum_empty, Real.exp_zero,
      ENNReal.ofReal_one]
    rw [withDensity_const, one_smul, volume_pi, Measure.pi_of_empty (x := Fin.elim0)]
  | succ T ih =>
    have hd := h.hasCondDistrib_obs hM T
    let g (h : Fin T → EuclideanSpace ℝ κ) (z : EuclideanSpace ℝ κ) : ℝ≥0∞ :=
      ENNReal.ofReal (Real.exp (gaussianLogDensity (M.observationMean T h) (M.innovationCov T) z))
    have hg : Measurable (Function.uncurry g) :=
      (measurable_gaussianLogDensity (by fun_prop) measurable_snd _).exp.ennreal_ofReal
    have hk : M.observationKernel T = (Kernel.const _ volume).withDensity g := by
      ext1 h
      rw [Kernel.withDensity_apply _ hg, Kernel.const_apply]
      exact multivariateGaussian_eq_withDensity _ (hM.posDef_innovationCov T)
    have : IsSFiniteKernel ((Kernel.const (Fin T → EuclideanSpace ℝ κ)
        (volume : Measure (EuclideanSpace ℝ κ))).withDensity g) := hk ▸ inferInstance
    have hY : (fun ω (j : Fin (T + 1)) ↦ y j ω) = snocEquiv _ T
        ∘ fun ω ↦ ((fun j : Fin T ↦ y j ω), y T ω) :=
      funext fun ω ↦ funext (Fin.lastCases (by simp [snocEquiv_apply])
        fun j ↦ by simp [snocEquiv_apply])
    have hφ : MeasurePreserving (snocEquiv (EuclideanSpace ℝ κ) T) (volume.prod volume) volume :=
      measurePreserving_snocEquiv T volume
    rw [hY, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hd.aemeasurable, hd.map_eq, ih, hk,
      Measure.withDensity_compProd_withDensity (by fun_prop) hg, Measure.compProd_const]
    ext s hs
    rw [Measure.map_apply hφ.measurable hs, withDensity_apply _ (hφ.measurable hs),
      withDensity_apply _ hs, ← hφ.setLIntegral_comp_preimage hs (by fun_prop)]
    refine lintegral_congr fun p ↦ ?_
    rw [snocEquiv_apply, logLikelihood_succ, Fin.init_snoc, Fin.snoc_last, Real.exp_add,
      ENNReal.ofReal_mul (Real.exp_nonneg _)]

end StateSpaceModel

end MathFinLib
