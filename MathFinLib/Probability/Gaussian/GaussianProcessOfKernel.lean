/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Init
public import Mathlib.MeasureTheory.Constructions.KolmogorovExtension
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# A Gaussian process with a given covariance

A kernel `K : T → T → ℝ` on any index set is positive semidefinite if every finite matrix
`(K s t)` is. Such a kernel is the covariance of a centred Gaussian process indexed by `T`: the
centred Gaussian laws with these matrices form a projective family, and Kolmogorov's extension
theorem gives a measure on the space of all functions `T → ℝ`.

## Main results

* `exists_isGaussianProcess_of_posSemidef`: a positive semidefinite kernel is the covariance of a
  centred Gaussian process.

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  §2.2, Kolmogorov's consistency theorem

## Tags

Gaussian process, covariance kernel, positive semidefinite kernel, Kolmogorov extension theorem,
MSC 60G15
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory

/-- The centred Gaussian law on `ℝᴵ` with the covariance matrix of the kernel `K`. -/
private noncomputable def kernelLaw {T : Type*} [DecidableEq T] (K : T → T → ℝ) (I : Finset T) :
    Measure (I → ℝ) :=
  (multivariateGaussian 0 (Matrix.of fun i j : I ↦ K i j)).map WithLp.ofLp

/-- **A positive semidefinite kernel is the covariance of a centred Gaussian process**, realised as
the coordinates on the space of all real functions. Nothing is said about the paths. -/
theorem exists_isGaussianProcess_of_posSemidef {T : Type*} (K : T → T → ℝ)
    (hK : ∀ I : Finset T, (Matrix.of fun i j : I ↦ K i j).PosSemidef) :
    ∃ μ : Measure (T → ℝ), IsGaussianProcess (fun t ω ↦ ω t) μ ∧ (∀ t, ∫ ω, ω t ∂μ = 0) ∧
      ∀ s t, cov[fun ω ↦ ω s, fun ω ↦ ω t; μ] = K s t := by
  classical
  have hFg (I : Finset T) : IsGaussian (kernelLaw K I) := by
    change IsGaussian ((multivariateGaussian 0 _).map (EuclideanSpace.equiv I ℝ))
    infer_instance
  have hP : IsProjectiveMeasureFamily (α := fun _ : T ↦ ℝ) (kernelLaw K) := by
    intro I J hJI
    have h := (measurePreserving_restrict₂_multivariateGaussian (μ := 0) (hK I) hJI).map_eq
    have e : (Finset.restrict₂ (π := fun _ ↦ ℝ) hJI) ∘ WithLp.ofLp
        = WithLp.ofLp ∘ EuclideanSpace.restrict₂ hJI := by ext; simp
    refine Eq.trans ?_ (Measure.map_map (f := (WithLp.ofLp : EuclideanSpace ℝ I → I → ℝ))
      (Finset.measurable_restrict₂ hJI) (by fun_prop)).symm
    rw [e, ← Measure.map_map (by fun_prop) (by fun_prop), h, map_zero]
    rfl
  obtain ⟨μ, hμ⟩ : ∃ μ, IsProjectiveLimit μ (kernelLaw K) :=
    ⟨projectiveLimit _ hP, isProjectiveLimit_projectiveLimit hP⟩
  have hI (I : Finset T) : HasLaw I.restrict (kernelLaw K I) μ :=
    ⟨(Finset.measurable_restrict I).aemeasurable, hμ I⟩
  refine ⟨μ, ⟨fun I ↦ ⟨(hI I).aemeasurable, by
      have := hFg I; rw [← (hI I).map_eq] at this; exact this⟩⟩, fun t ↦ ?_,
    fun s t ↦ ?_⟩
  · have h := (hI {t}).integral_comp (f := fun x ↦ x ⟨t, by simp⟩)
      (Measurable.aestronglyMeasurable (by fun_prop))
    refine h.trans ?_
    rw [kernelLaw, integral_map (by fun_prop) (Measurable.aestronglyMeasurable (by fun_prop))]
    have h0 := measurePreserving_eval_multivariateGaussian (μ := 0) (hK {t}) (i := ⟨t, by simp⟩)
    have h1 := integral_map (μ := multivariateGaussian 0 (Matrix.of fun i j : ({t} : Finset T) ↦
      K i j)) (φ := fun x ↦ x ⟨t, by simp⟩) (f := id) (by fun_prop) (by fun_prop)
    rw [h0.map_eq] at h1
    refine h1.symm.trans ?_
    simp
  · have h := (hI {s, t}).covariance_fun_comp (f := fun x ↦ x ⟨s, by simp⟩)
      (g := fun x ↦ x ⟨t, by simp⟩) (Measurable.aemeasurable (by fun_prop))
      (Measurable.aemeasurable (by fun_prop))
    refine h.trans ?_
    rw [kernelLaw, covariance_map (Measurable.aestronglyMeasurable (by fun_prop))
      (Measurable.aestronglyMeasurable (by fun_prop)) (by fun_prop)]
    exact covariance_eval_multivariateGaussian (hK _) _ _

end MathFinLib
