/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Probability.Brownian.Ito.Filtered.ItoDifferential

/-!
# The drift of an Itô process is predictable

If the time integral `∫₀ᵗ a ds` is known at each time `t`, then its rate `a` is, up to a null set
of paths and times, the limit of the averages `(n + 1) ∫ a ds` over `(t - 1/(n + 1), t]`, which are
known at `t`. So `a` has a predictable version, although nothing about the measurability of `a`
itself was assumed. For an equation `X_t = X_0 + ∫₀ᵗ a ds + ∫₀ᵗ σ dW` this means that the drift
need not be shown predictable: `X` is adapted and the stochastic integral is adapted, hence so is
the integral of the drift.

## Main results

* `PredictableMemLp.of_driftPath`: a rate whose time integral is adapted has a predictable version.
* `HasItoDifferential.of_forall_ae_eq`: the equation at each date gives the differential, for a
  drift that is only integrable in time along almost every path.

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  §3.2

## Tags

Itô process, predictable version, drift, Lebesgue differentiation theorem, MSC 60H05
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.AdaptedDrift (driftPath)
open MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto
open MathFinLib.ItoLocalMartingale (nullsAlg exists_nullsAlg_of_ae)
open scoped NNReal

namespace MathFinLib

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0}
  {a : ℝ≥0 → Ω → ℝ}

/-- **A rate whose time integral is adapted has a predictable version.** If `D` is adapted and
`D_t = ∫₀ᵗ a ds` for all `t ≤ T`, almost surely, for a rate `a` that is integrable on `(0, T]` along
almost every path, then `a` agrees with a predictable process at almost every time of almost every
path. The filtration contains the null sets. -/
theorem PredictableMemLp.of_driftPath (h0 : nullsAlg mΩ μ ≤ ℱ 0) {D : ℝ≥0 → Ω → ℝ}
    (hD : StronglyAdapted ℱ D) (ha : ∀ᵐ ω ∂μ, Integrable (fun s ↦ a s ω) (timeMeasureT T))
    (h : ∀ᵐ ω ∂μ, ∀ t ≤ T, D t ω = driftPath a t ω) : PredictableMemLp ℱ μ T 1 a := by
  obtain ⟨G, hG, hGc, hGood⟩ := exists_nullsAlg_of_ae (μ := μ) (ha.and h)
  have hGae : ∀ᵐ ω ∂μ, ω ∈ G := by rw [ae_iff]; exact hGc
  let E : ℝ≥0 → Ω → ℝ := fun t ↦ G.indicator (D (min t T))
  have hE : StronglyAdapted ℱ E := fun t ↦
    ((hD _).mono (ℱ.mono (min_le_left t T))).indicator (ℱ.mono zero_le _ (h0 _ hG))
  have hEc (ω : Ω) : Continuous fun t ↦ E t ω :=
    ItoLocalMartingale.continuous_indicator_min (fun ω hω ↦
      (AdaptedDrift.continuousOn_setIntegral_Ioc (hGood ω hω).1).congr
        fun t ht ↦ (hGood ω hω).2 t ht.2) ω
  let b : ℕ → ℝ≥0 → Ω → ℝ := fun n t ω ↦
    ((n : ℝ) + 1) * (E t ω - E (t - 1 / ((n : ℝ≥0) + 1)) ω)
  have hb (n : ℕ) : IsStronglyPredictable ℱ (b n) :=
    StronglyAdapted.isStronglyPredictable_of_leftContinuous
      (fun t ↦ ((hE t).sub ((hE _).mono (ℱ.mono tsub_le_self))).const_mul _)
      fun ω _ ↦ (continuous_const.mul ((hEc ω).sub
        ((hEc ω).comp (continuous_id.sub continuous_const)))).continuousWithinAt
  let v : ℝ≥0 → Ω → ℝ := fun t ω ↦ limUnder atTop fun n ↦ b n t ω
  have hv : IsStronglyPredictable ℱ v := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact StronglyMeasurable.limUnder (l := atTop) hb
  have hva : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, v s ω = a s ω := by
    filter_upwards [hGae] with ω hω
    filter_upwards [ae_tendsto_average_past_of_integrable (hGood ω hω).1,
      ae_restrict_mem measurableSet_Ioc] with t ht htT
    refine (ht.congr fun n ↦ ?_).limUnder_eq
    have e (s : ℝ≥0) (hs : s ≤ T) : E s ω = ∫ r in Ioc 0 s, a r ω ∂timeMeasure := by
      simp only [E, indicator_of_mem hω, min_eq_left hs]
      exact (hGood ω hω).2 s hs
    simp only [b]
    rw [e t htT.2, e _ (tsub_le_self.trans htT.2)]
  refine (of_ae h0 hv ?_).congr hva
  filter_upwards [ha, hva] with ω h1 h2
  exact memLp_one_iff_integrable.2 (h1.congr (h2.mono fun _ h ↦ h.symm))

/-- **From the equation at each date to the differential, for a drift that is only integrable.** Let
`W` be a Brownian motion of the filtration with continuous paths. Let `X` be adapted, with almost
every path continuous on `[0, T]`, and let `σ` be in `L²(dt ⊗ μ)` over `(0, T]`. If at each date
`t ≤ T`, almost surely, `X_t = X_0 + ∫₀ᵗ a ds + (σ ● W)_t`, with the `L²` Itô integral, and almost
every path of `a` is integrable on `(0, T]`, then `dX = a dt + σ dW` on `[0, T]`, in the filtration
completed by the null sets. In `HasItoDifferential.of_ae_eq_add_itoProcessCLM` the drift is assumed
predictable. -/
theorem HasItoDifferential.of_forall_ae_eq [IsProbabilityMeasure μ] {W X σ : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownian W ℱ μ) (hWc : ∀ ω, Continuous fun t ↦ W t ω)
    (hX : StronglyAdapted ℱ X)
    (ha : ∀ᵐ ω ∂μ, IntegrableOn (fun s ↦ a s ω) (Ioc 0 T) timeMeasure)
    (hσ : MemLp (Function.uncurry σ) 2 (trimMeasureT (μ := μ) T ℱ))
    (hXc : ∀ᵐ ω ∂μ, ContinuousOn (fun t ↦ X t ω) (Icc 0 T))
    (h : ∀ t ≤ T, X t =ᵐ[μ] fun ω ↦ X 0 ω + ∫ s in Ioc 0 t, a s ω ∂timeMeasure
      + (itoProcessCLM hW T t (hσ.toLp _) : Ω → ℝ) ω) :
    HasItoDifferential (IsBrownianFamily.singleton hW).nullAugmentation T X a fun _ ↦ σ := by
  let N := itoContinuousMod T W (hσ.toLp _)
  have hN {t : ℝ≥0} (ht : t ≤ T) := itoContinuousMod_modification hW T hWc (hσ.toLp _) ht
  have hNc := itoContinuousMod_continuousOn hW T hWc (hσ.toLp _)
  have hN0 : N 0 =ᵐ[μ] 0 := by
    have h1 := hN zero_le
    rw [itoProcessCLM_zero_time] at h1
    exact h1.trans (Lp.coeFn_zero ℝ 2 μ)
  -- the stochastic integral alone, started exactly at zero
  have hY : HasItoDifferential (IsBrownianFamily.singleton hW).nullAugmentation T
      (fun t ω ↦ N t ω - N 0 ω) (fun _ _ ↦ 0) fun _ ↦ σ := by
    refine .of_ae_eq_add_itoProcessCLM hW hWc le_rfl ?_ IsStronglyPredictable.const
      (ae_of_all _ fun _ ↦ integrableOn_zero) hσ
      (hNc.mono fun _ h ↦ h.sub continuousOn_const) fun t ht ↦ ?_
    · simp only [sub_self]
      exact measurable_const
    · filter_upwards [hN ht, hN0] with ω h1 h2
      simp only [sub_self, integral_zero, zero_add, h2, Pi.zero_apply, sub_zero]
      exact h1
  have h0 : nullsAlg mΩ μ ≤ ItoLocalMartingale.nullAugmentation ℱ μ 0 := le_sup_right
  obtain ⟨Z, hZ, -, hZe⟩ := hY.exists_version (fun _ ↦ hWc) h0
  have he : ∀ᵐ ω ∂μ, ∀ t ≤ T, X t ω = X 0 ω + driftPath a t ω + (N t ω - N 0 ω) := by
    refine ae_forall_eq_of_continuousOn T hXc ?_ fun t ht ↦ ?_
    · filter_upwards [ha, hNc] with ω h1 h2
      exact (continuousOn_const.add (AdaptedDrift.continuousOn_setIntegral_Ioc h1)).add
        (h2.sub continuousOn_const)
    · filter_upwards [h t ht, hN ht, hN0] with ω h1 h2 h3
      rw [h1, h3, Pi.zero_apply, sub_zero]
      exact congrArg (X 0 ω + ∫ s in Ioc 0 t, a s ω ∂timeMeasure + ·) h2.symm
  have hX' (t : ℝ≥0) : StronglyMeasurable[ItoLocalMartingale.nullAugmentation ℱ μ t] (X t) :=
    (hX t).mono le_sup_left
  have haP : PredictableMemLp (ItoLocalMartingale.nullAugmentation ℱ μ) μ T 1 a := by
    refine .of_driftPath h0 (D := fun t ω ↦ X t ω - X 0 ω - Z t ω)
      (fun t ↦ ((hX' t).sub ((hX' 0).mono
        ((ItoLocalMartingale.nullAugmentation ℱ μ).mono zero_le))).sub (hZ t)) ha ?_
    filter_upwards [he, hZe] with ω h1 h2 t ht
    rw [h1 t ht, h2 t ht]
    ring
  refine ((HasItoDifferential.of_driftPath _ (fun _ ↦ hWc) (hX' 0).measurable haP
    (ae_of_all _ fun _ _ _ ↦ rfl)).add hY fun _ ↦ hWc).congr ?_
    (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ add_zero _)
    fun _ ↦ ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ zero_add _
  exact he.mono fun ω h1 t ht ↦ (h1 t ht).symm

end MathFinLib
