/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Brownian.SDE.SquareRootVolterraPath

/-!
# The martingale problem of the square-root Volterra equation

A law on `C([0, T], ℝ)` solves the martingale problem of the square-root Volterra equation of order
`α` when its paths start at `v₀` and stay nonnegative, their fourth moments are bounded, and the
resolved process `L * (w - w 0) - ∫ κ (θ - w)` is a local martingale with bracket `∫ ξ² w`. Here `L`
is the resolvent of the first kind of the fractional kernel of order `α`. For `1/2 < α < 1` each
such law gives a weak solution of the equation: Doob's representation gives the Brownian motion on
an enlarged space, and the converse resolvent identity gives back the equation. The rough Heston
variance of Hurst index `H` is the case `α = H + 1/2`.

## Main definitions

* `Volterra.IsSquareRootLaw`: the martingale problem.

## Main results

* `Volterra.IsSquareRootLaw.exists_isVolterraSolution`: for `1/2 < α < 1`, a solution of the
  martingale problem gives a weak solution of the equation on `[0, T]`.

## References

* [E. Abi Jaber, M. Larsson and S. Pulido, *Affine Volterra processes*][AbiJaberLarssonPulido2019],
  Theorem 3.4.

## Tags

stochastic Volterra equation, square-root process, martingale problem, weak solution, MSC 60H10,
MSC 45D05
-/

@[expose] public section

noncomputable section

namespace MathFinLib.Volterra

open MeasureTheory ProbabilityTheory Filter Set
open MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto
open MathFinLib.ItoIntegralL2 (timeMeasure timeMeasure_Ioc measurePreserving_sub_left_timeMeasure)
open scoped NNReal ENNReal Topology

variable {T : ℝ≥0} {α κ θ ξ v₀ : ℝ}

/-! ### Solving the equation -/

/-- A law `P` on `C([0, T], ℝ)` solves the martingale problem of the square-root Volterra equation
with the fractional kernel of order `α`: its paths are nonnegative and start at `v₀`, their fourth
moments are bounded, and the resolved process is a continuous local martingale with bracket
`∫ ξ² w`. -/
structure IsSquareRootLaw (α κ θ ξ v₀ : ℝ) (T : ℝ≥0)
    (P : Measure (HorizonPath T)) : Prop where
  /-- Almost every path is nonnegative and starts at `v₀`. -/
  ae_nonneg_start : ∀ᵐ w ∂P, (∀ r, 0 ≤ w r) ∧ horizonProcess T 0 w = v₀
  /-- The fourth moments of the coordinates are bounded. -/
  moment : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ r, ∫⁻ w, ‖w r‖ₑ ^ (4 : ℝ) ∂P ≤ C
  /-- The resolved process is a continuous local martingale with bracket `∫ ξ² w`. -/
  bracket : HasMatrixBracket (horizonPathFiltration T) P
    (fun _ : Unit ↦ resolvedPath α κ θ) (fun _ _ : Unit ↦ sqrtLoading ξ)

/-- The fourth moment of `V t - V 0` minus the convolution of the fractional kernel with the drift
`κ (θ - V)` is bounded on `[0, T]` when the fourth moments of `V` are. -/
private theorem exists_lintegral_defect_rpow_four_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hα0 : 0 < α) (κ θ : ℝ) (T : ℝ≥0)
    {V : ℝ≥0 → Ω → ℝ} (hVc : ∀ ω, Continuous fun t ↦ V t ω) (hVm : ∀ t, Measurable (V t))
    {M4 : ℝ≥0∞} (hM4 : M4 ≠ ∞) (hVM : ∀ t, ∫⁻ ω, ‖V t ω‖ₑ ^ (4 : ℝ) ∂μ ≤ M4) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ t ≤ T, ∫⁻ ω, ‖V t ω - V 0 ω - ∫ s in Ioc 0 t,
      fractionalKernel α (t - s) * (κ * (θ - V s ω)) ∂timeMeasure‖ₑ ^ (4 : ℝ) ∂μ ≤ C := by
  have hKm := measurable_fractionalKernel α
  have h8 : (8 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
  have hr4 {a : ℝ≥0∞} (ha : a ≠ ∞) : a ^ (4 : ℝ) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) ha
  set CG : ℝ≥0∞ := ‖κ‖ₑ ^ (4 : ℝ) * (8 * (‖θ‖ₑ ^ (4 : ℝ) + M4))
  have hCGtop : CG ≠ ∞ := ENNReal.mul_ne_top (hr4 eNorm_ne_top)
    (ENNReal.mul_ne_top h8 (ENNReal.add_ne_top.2 ⟨hr4 eNorm_ne_top, hM4⟩))
  set κK : ℝ≥0∞ := ∫⁻ r in Ioc 0 T, ‖fractionalKernel α r‖ₑ ∂timeMeasure
  have hκKtop : κK ≠ ∞ := (integrableOn_fractionalKernel hα0 T).2.ne
  set CD : ℝ≥0∞ := κK ^ (4 : ℝ) * CG
  set CZ : ℝ≥0∞ := 8 * (8 * (M4 + M4) + CD)
  have hCDtop : CD ≠ ∞ := ENNReal.mul_ne_top (hr4 hκKtop) hCGtop
  have hCZtop : CZ ≠ ∞ := ENNReal.mul_ne_top h8 (ENNReal.add_ne_top.2
    ⟨ENNReal.mul_ne_top h8 (ENNReal.add_ne_top.2 ⟨hM4, hM4⟩), hCDtop⟩)
  refine ⟨CZ, hCZtop, fun t ht ↦ ?_⟩
  let G (s : ℝ≥0) (z : Ω) : ℝ≥0∞ := ‖κ‖ₑ * (‖θ‖ₑ + ‖V s z‖ₑ)
  have hw : Measurable fun s ↦ ‖fractionalKernel α (t - s)‖ₑ :=
    (hKm.comp (measurable_const.sub measurable_id)).eNorm
  have hD4 : ∫⁻ z, (∫⁻ s in Ioc 0 t, ‖fractionalKernel α (t - s)‖ₑ * G s z ∂timeMeasure)
      ^ (4 : ℝ) ∂μ ≤ CD := by
    refine (lintegral_rpow_four_drift_le κ θ
      (measurable_uncurry_of_continuous_of_measurable hVc hVm) hVM hw t).trans ?_
    refine mul_le_mul' (ENNReal.rpow_le_rpow ?_ (by norm_num)) le_rfl
    rw [(measurePreserving_sub_left_timeMeasure t).lintegral_comp hKm.eNorm]
    exact lintegral_mono_set (Ioc_subset_Ioc_right ht)
  have hpt (z : Ω) : ‖V t z - V 0 z - ∫ s in Ioc 0 t,
      fractionalKernel α (t - s) * (κ * (θ - V s z)) ∂timeMeasure‖ₑ ≤ (‖V t z‖ₑ + ‖V 0 z‖ₑ) +
      ∫⁻ s in Ioc 0 t, ‖fractionalKernel α (t - s)‖ₑ * G s z ∂timeMeasure := by
    refine eNorm_sub_le.trans (add_le_add eNorm_sub_le ?_)
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun s ↦ ?_)
    simp only [G, eNorm_mul]
    exact mul_le_mul' le_rfl (mul_le_mul' le_rfl eNorm_sub_le)
  refine (lintegral_mono fun z ↦ (ENNReal.rpow_le_rpow (hpt z) (by norm_num)).trans
    (rpow_four_add_le _ _)).trans ?_
  have hm1 : Measurable fun z ↦ (‖V t z‖ₑ + ‖V 0 z‖ₑ) ^ (4 : ℝ) :=
    ((hVm t).eNorm.add (hVm 0).eNorm).pow_const _
  rw [lintegral_const_mul' _ _ h8, lintegral_add_left hm1]
  refine mul_le_mul' le_rfl (add_le_add ?_ hD4)
  refine (lintegral_mono fun z ↦ rpow_four_add_le _ _).trans ?_
  have hm2 : Measurable fun z ↦ ‖V t z‖ₑ ^ (4 : ℝ) := (hVm t).eNorm.pow_const _
  rw [lintegral_const_mul' _ _ h8, lintegral_add_left hm2]
  exact mul_le_mul' le_rfl (add_le_add (hVM t) (hVM 0))

/-- **From the martingale problem to the equation.** For `1/2 < α < 1`, a solution of the martingale
problem gives a probability space, a Brownian motion `B` and a solution on `[0, T]` of the Volterra
equation with the fractional kernel of order `α`, drift `κ (θ - v)` and diffusion `ξ √v`. Almost
surely the solution is nonnegative and starts at `v₀`, and its fourth moments are bounded. -/
theorem IsSquareRootLaw.exists_isVolterraSolution {P : Measure (HorizonPath T)}
    [IsProbabilityMeasure P] (hP : IsSquareRootLaw α κ θ ξ v₀ T P) (hα : 1 / 2 < α)
    (hα₁ : α < 1) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (Q : Measure Ω) (_ : IsProbabilityMeasure Q)
      (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (B : Unit → ℝ≥0 → Ω → ℝ)
      (hB : IsBrownianFamily B ℱ Q) (V : ℝ≥0 → Ω → Unit → ℝ),
      (∀ j ω, Continuous fun t ↦ B j t ω) ∧
      IsVolterraSolution hB
        (convCoeff (fractionalKernel α) (fun _ v _ ↦ κ * (θ - v ())))
        (convCoeff (fractionalKernel α) (fun _ v _ _ ↦ ξ * Real.sqrt (v ())))
        T (fun _ _ _ ↦ v₀) V ∧
      (∀ᵐ ω ∂Q, (∀ t, 0 ≤ V t ω ()) ∧ V 0 ω () = v₀) ∧
      ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ t, ∫⁻ ω, ‖V t ω ()‖ₑ ^ (4 : ℝ) ∂Q ≤ C := by
  have hα0 : 0 < α := one_half_pos.trans hα
  obtain ⟨M4, hM4, h4⟩ := hP.moment
  obtain ⟨Ω₁, _, P₁, _, 𝓕₁, π, hπ, -, hmeas, -, B₁, hB₁, hσ₁, hB₁c, -, hrep⟩ :=
    hP.bracket.exists_extension
  -- the solution on the extended space
  let V (t : ℝ≥0) (z : Ω₁) : ℝ := horizonProcess T t (π z)
  have hVc (z : Ω₁) : Continuous fun t ↦ V t z := continuous_horizonProcess.comp (.prodMk_right _)
  have hVad : StronglyAdapted 𝓕₁ V := fun t ↦
    (stronglyAdapted_horizonProcess t).comp_measurable (hmeas t)
  have hVm (t : ℝ≥0) : Measurable (V t) :=
    (measurable_horizonProcess t).comp hπ.measurable
  have hV0 : ∀ᵐ z ∂P₁, (∀ t, 0 ≤ V t z) ∧ V 0 z = v₀ :=
    (hπ.quasiMeasurePreserving.ae hP.ae_nonneg_start).mono fun z h ↦ ⟨fun t ↦ h.1 _, h.2⟩
  have hVM (t : ℝ≥0) : ∫⁻ z, ‖V t z‖ₑ ^ (4 : ℝ) ∂P₁ ≤ M4 := by
    have hm : Measurable fun w : HorizonPath T ↦
        ‖horizonProcess T t w‖ₑ ^ (4 : ℝ) :=
      ((measurable_horizonProcess t).eNorm).pow_const _
    rw [hπ.lintegral_comp hm]
    exact h4 _
  -- the stochastic convolution equation
  set L := fractionalResolventMeasure α
  have hKm := measurable_fractionalKernel α
  let Y (t : ℝ≥0) (w : HorizonPath T) : ℝ := ξ * Real.sqrt (horizonProcess T t w)
  have hYc (w : HorizonPath T) : Continuous fun t ↦ Y t w :=
    continuous_const.mul (continuous_horizonProcess.comp (.prodMk_right w)).sqrt
  have hYp : StronglyMeasurable[𝓕₁.predictable] (Function.uncurry fun s z ↦ Y s (π z)) := by
    have had : StronglyAdapted 𝓕₁ fun s z ↦ Y s (π z) := fun t ↦
      (continuous_const.mul continuous_id.sqrt).comp_stronglyMeasurable (hVad t)
    exact had.isStronglyPredictable_of_leftContinuous fun z _ ↦
      (hYc (π z)).continuousWithinAt
  let gm (p : ℝ≥0 × Ω₁) : ℝ := sqrtLoading ξ p.1 (π p.2)
  have hg'p : PathwiseSquareIntegrable 𝓕₁ T fun s z ↦ gm (s, z) := hσ₁ () () T
  have hgm : Measurable[𝓕₁.predictable] gm := hg'p.predictable.measurable
  have hgb (z : Ω₁) (s : ℝ≥0) : |gm (s, z)| ≤ |Y s (π z)| := by
    by_cases hs : s ∈ Iic T
    · simp only [gm, sqrtLoading, indicator_of_mem hs, Y, le_refl]
    · simp only [gm, sqrtLoading, indicator_of_notMem hs, abs_zero, abs_nonneg]
  have hP₁ (t : ℝ≥0) : PathwiseSquareIntegrable 𝓕₁ t
      fun s z ↦ fractionalKernel α (t - s) * gm (s, z) :=
    pathwiseSquareIntegrable_fractionalKernel_mul hα t hg'p.predictable
      (fun z ↦ hYc (π z)) fun z s ↦ hgb z s
  have hdiff (t : ℝ≥0) : PathwiseSquareIntegrable 𝓕₁ t
      fun s z ↦ fractionalKernel α (t - s) * Y s (π z) :=
    pathwiseSquareIntegrable_fractionalKernel_mul hα t hYp (fun z ↦ hYc (π z)) fun _ _ ↦ le_rfl
  have hMσ : ‖ξ‖ₑ ^ 2 * (1 + M4) ≠ ∞ := ENNReal.mul_ne_top (ENNReal.pow_ne_top eNorm_ne_top)
    (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hM4⟩)
  have hgM : ∀ s ∈ Ioc 0 T, ∫⁻ z, ‖gm (s, z)‖ₑ ^ 2 ∂P₁ ≤
      ((‖ξ‖ₑ ^ 2 * (1 + M4)).toNNReal : ℝ≥0∞) := by
    intro s _
    rw [ENNReal.coe_toNNReal hMσ]
    have h1 (z : Ω₁) : ‖gm (s, z)‖ₑ ^ 2 ≤ ‖ξ‖ₑ ^ 2 * (1 + ‖V s z‖ₑ ^ (4 : ℝ)) := by
      have h2 : ‖gm (s, z)‖ₑ ≤ ‖ξ‖ₑ * ‖Real.sqrt (V s z)‖ₑ := by
        rw [← eNorm_mul]
        exact eNorm_le_iff_norm_le.2 (hgb z s)
      refine (pow_le_pow_left' h2 2).trans ?_
      rw [mul_pow]
      refine mul_le_mul' le_rfl ?_
      have h3 : ‖Real.sqrt (V s z)‖ₑ ^ 2 ≤ ‖V s z‖ₑ := by
        rw [Real.eNorm_eq_ofReal (Real.sqrt_nonneg _), ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
          Real.sq_sqrt', Real.eNorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal (max_le (le_abs_self _) (abs_nonneg _))
      refine h3.trans ?_
      simpa only [pow_one] using pow_le_one_add_rpow (m := 1) (by norm_num) ‖V s z‖ₑ
    refine (lintegral_mono h1).trans ?_
    rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top eNorm_ne_top),
      lintegral_add_left measurable_const, lintegral_one, measure_univ]
    exact mul_le_mul' le_rfl (add_le_add le_rfl (hVM s))
  let b (s : ℝ≥0) (z : Ω₁) : ℝ := κ * (θ - V s z)
  have hbc (z : Ω₁) : Continuous fun s ↦ b s z :=
    continuous_const.mul (continuous_const.sub (hVc z))
  let D (t : ℝ≥0) (z : Ω₁) : ℝ :=
    ∫ s in Ioc 0 t, fractionalKernel α (t - s) * b s z ∂timeMeasure
  have hDc (z : Ω₁) : Continuous fun t ↦ D t z :=
    Volterra.continuous_kernel_integral hKm (integrableOn_fractionalKernel hα0) (hbc z)
  have hD0 (z : Ω₁) : D 0 z = 0 := by
    simp only [D, Ioc_self, Measure.restrict_empty, integral_zero_measure]
  have hbj : Measurable (Function.uncurry b) :=
    (measurable_const.sub (measurable_uncurry_of_continuous_of_measurable hVc hVm)).const_mul _
  have hDm (t : ℝ≥0) : Measurable (D t) :=
    (measurable_volterra_convolution hKm hbj).comp (measurable_const.prodMk measurable_id)
  let Z (t : ℝ≥0) (z : Ω₁) : ℝ := V t z - V 0 z - D t z
  have hZm (t : ℝ≥0) : Measurable (Z t) := ((hVm t).sub (hVm 0)).sub (hDm t)
  have hZc (z : Ω₁) : Continuous fun t ↦ Z t z := ((hVc z).sub continuous_const).sub (hDc z)
  have hZ0 : Z 0 =ᵐ[P₁] 0 := Eventually.of_forall fun z ↦ by
    simp only [Z, hD0, sub_self, Pi.zero_apply]
  obtain ⟨CZ, hCZtop, hZ4⟩ :=
    exists_lintegral_defect_rpow_four_le hα0 κ θ T hVc hVm hM4 hVM
  have hres (t : ℝ≥0) (ht : t ≤ T) :
      (fun z ↦ ∫ u in Ioc 0 t, Z (t - u) z ∂L) =ᵐ[P₁]
        localItoMod (hB₁.filtered ()) hg'p t := by
    filter_upwards [hrep T ()] with z h
    have := isFiniteMeasure_fractionalResolventMeasure_Ioc hα₁ t
    have hint {f : ℝ≥0 → ℝ} (hf : Continuous f) :
        Integrable (fun u ↦ f (t - u)) (L.restrict (Ioc 0 t)) := by
      obtain ⟨N', hN'⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_bound_of_continuousOn
        hf.continuousOn
      exact .of_bound (hf.comp (continuous_const.sub continuous_id)).aestronglyMeasurable N'
        (ae_of_all _ fun u ↦ hN' _ ⟨zero_le, tsub_le_self⟩)
    have hbi : IntegrableOn (fun s ↦ b s z) (Ioc 0 t) timeMeasure :=
      ((hbc z).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hdrift : (∫ u in Ioc 0 t, D (t - u) z ∂L) = ∫ s in Ioc 0 t, b s z ∂timeMeasure :=
      integral_fractionalResolvent_drift_convolution hα0 hα₁
        (hbc z).measurable hbi
    have hsum := h t ht
    rw [Fintype.sum_unique] at hsum
    refine Eq.trans ?_ hsum
    change (∫ u, (V (t - u) z - V 0 z) - D (t - u) z ∂L.restrict (Ioc 0 t)) =
      resolvedPath α κ θ t (π z)
    have h1 : Integrable (fun u ↦ V (t - u) z - V 0 z) (L.restrict (Ioc 0 t)) :=
      hint (f := fun s ↦ V s z - V 0 z) ((hVc z).sub continuous_const)
    have h2 : Integrable (fun u ↦ D (t - u) z) (L.restrict (Ioc 0 t)) := hint (hDc z)
    rw [integral_sub h1 h2, hdrift]
    simp only [resolvedPath, min_eq_left ht]
    rfl
  have hconv := ae_eq_localItoMod_of_integral_fractionalResolvent (hB₁.filtered ())
    (hB₁c ()) hα hα₁ hgm hgM hZm hZc hZ0 hCZtop hZ4 hg'p (fun t _ ↦ hP₁ t) hres
  refine ⟨Ω₁, _, P₁, inferInstance, 𝓕₁, B₁, hB₁, fun t z _ ↦ V t z, hB₁c, ?_, ?_, M4, hM4,
    hVM⟩
  swap
  · exact hV0
  refine
    { adapted := fun t ↦
        (continuous_pi fun _ : Unit ↦ continuous_id).comp_stronglyMeasurable (hVad t)
      continuous := fun z ↦ continuous_pi fun _ ↦ hVc z
      drift := fun t _ i z ↦ ?_
      diffusion := fun t _ _ _ ↦ hdiff t
      equation := fun t ht ↦ ?_ }
  · change IntegrableOn (fun s ↦ fractionalKernel α (t - s) * b s z) (Ioc 0 t) timeMeasure
    have hk : Integrable (fun s ↦ fractionalKernel α (t - s)) (timeMeasure.restrict (Ioc 0 t)) :=
      (measurePreserving_sub_left_timeMeasure t).integrable_comp_of_integrable
        (integrableOn_fractionalKernel hα0 t)
    obtain ⟨N', hN'⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_bound_of_continuousOn
      (hbc z).continuousOn
    refine hk.mul_bdd (c := N') (hbc z).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact hN' s (Ioc_subset_Icc_self hs)
  · filter_upwards [hconv t ht, hV0, localItoMod_congr (hB₁.filtered ()) (hB₁c ())
      (hP₁ t) (hdiff t) (ae_of_all _ fun z ↦ by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        have hsT : s ∈ Iic T := hs.2.trans ht
        simp only [gm, sqrtLoading, indicator_of_mem hsT, Y])] with z h1 hz h2 i
    rw [Fintype.sum_unique]
    have h3 := h1.trans (h2 t le_rfl).symm
    have h0 : V 0 z = v₀ := hz.2
    change V t z = v₀ + D t z + localItoMod (hB₁.filtered ()) (hdiff t) t z
    rw [← h3, ← h0]
    simp only [Z]
    ring

end MathFinLib.Volterra
