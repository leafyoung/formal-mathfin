/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Brownian.SDE.BackwardComparison
public import MathFinLib.Probability.Brownian.Ito.Filtered.MatrixBracket
public import MathFinLib.Probability.Martingales.Semimartingale.BrownianIntegral
public import MathFinLib.Probability.Martingales.Semimartingale.VectorIntegralCriteria
public import MathFinLib.Probability.Martingales.DensityConditionalExpectation

/-!
# Föllmer–Schweizer hedging with two Brownian drivers

One Brownian risk is traded at unit volatility and the second is untraded. The drift may be a
bounded predictable function of both risks. The linear backward equation splits into the gain
against the **drifted** price and a martingale driven by the second Brownian motion. The product
of this residual with the stopped traded Brownian motion is a local martingale.

## Main results

* `exists_brownianDriftedGain`: integration against a Brownian price with bounded predictable
  drift.
* `exists_brownianFollmerSchweizer`: the decomposition, with the trading gain represented by
  `IsVectorIntegral`.
* `FilteredIto.IsScalarBSDESolution.ae_eq_condExp_of_brownianHedge_density`: valuation when
  supplied with the positive density and its second-moment bound.

## References

* [H. Föllmer and M. Schweizer, *Hedging of Contingent Claims*][FollmerSchweizer1991].

## Tags

Föllmer–Schweizer decomposition, quadratic hedging, Brownian motion, BSDE, MSC 91G20, MSC 60H05
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set
open ItoIntegralL2 (timeMeasure)
open FilteredIto FilteredIto.LocalIto AdaptedDrift
open scoped NNReal ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsComplete P] {T K : ℝ≥0}
  {B : Fin 2 → ℝ≥0 → Ω → ℝ} {θ : ℝ≥0 → Ω → ℝ}

omit [𝓕.IsComplete P] in
/-- The linear driver for a price `dS = θ dt + dB⁰`. The minus sign comes from the backward
convention `dV = -f dt + Z dB`. -/
theorem isLipschitzDriver_brownianHedge (hθ : IsStronglyPredictable 𝓕 θ)
    (hθb : ∀ t ω, |θ t ω| ≤ K) :
    IsLipschitzDriver 𝓕 P T K (fun t ω (_ : ℝ) (z : Fin 2 → ℝ) ↦ -(θ t ω * z 0)) where
  predictable _ z := (hθ.mul IsStronglyPredictable.const).neg
  lipschitz t _ ω := LipschitzWith.of_dist_le_mul fun p q ↦ by
    rw [Real.dist_eq, neg_sub_neg, abs_sub_comm, ← mul_sub, abs_mul]
    refine (mul_le_mul_of_nonneg_right (hθb t ω) (abs_nonneg _)).trans ?_
    apply mul_le_mul_of_nonneg_left _ K.coe_nonneg
    rw [dist_eq_norm]
    exact (norm_le_pi_norm (p.2 - q.2) 0).trans (le_max_right _ _)
  lintegral_zero_ne_top := by simp

/-- Pathwise Lebesgue integrability on every bounded interval suffices for trading against time. -/
private theorem exists_calendar_integral {H : ℝ≥0 × Ω → ℝ}
    (hH : StronglyMeasurable[𝓕.predictable] H)
    (hi : ∀ t ω, Integrable (fun s ↦ H (s, ω)) (timeMeasureT t)) :
    ∃ Y, IsVectorIntegral 𝓕 P (fun (_ : Unit) t _ ↦ (t : ℝ)) (fun _ ↦ H) Y ∧
      ∀ᵐ ω ∂P, ∀ t, Y t ω = driftPath (Function.curry H) t ω := by
  let hA := isCadlagIncreasing_time (𝓕 := 𝓕)
  have hv (s : ℝ≥0) (ω : Ω) :
      variationProcess (fun (t : ℝ≥0) (_ : Ω) ↦ (t : ℝ)) 0 s ω = (s : ℝ) := by
    rw [variationProcess_eq_toReal_eVariationOn_Icc _ zero_le, ← univ_inter (Icc 0 s),
      ((hA.mono ω).monotoneOn univ).eVariationOn_eq (mem_univ _) (mem_univ _)]
    simp
  obtain ⟨Y, hY, he⟩ := hA.isCadlagFiniteVariation.exists_isVectorIntegral (P := P) hH
    (ae_of_all _ fun ω t ↦ by
      rw [hA.isCadlagFiniteVariation.variation.pathMeasure_congr t hA (fun s _ ↦ hv s ω),
        hA.pathMeasure_eq_timeMeasureT t (fun _ ↦ rfl)]
      exact (hi t ω).2.ne)
  refine ⟨Y, hY, ?_⟩
  filter_upwards [he] with ω h t
  rw [h t, hA.integral_eq_pathIntegral, IsCadlagIncreasing.pathIntegral,
    hA.pathMeasure_eq_timeMeasureT t (fun _ ↦ rfl)]
  rfl

/-- Integration of an arbitrary square-integrable exposure against the price with predictable
bounded drift. Associativity reduces the drift gain to a calendar-time integral, so no local
boundedness of the exposure is required. -/
theorem exists_brownianDriftedGain {W β : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownian W 𝓕 P) (hWc : ∀ ω, Continuous (W · ω))
    (hθ : IsStronglyPredictable 𝓕 θ) (hθb : ∀ t ω, |θ t ω| ≤ K)
    (hβ : ∀ t, PathwiseSquareIntegrable 𝓕 t β) :
    ∃ G, IsVectorIntegral 𝓕 P (fun _ : Unit ↦ W + driftPath θ)
      (fun _ ↦ Function.uncurry β) G ∧
      ∀ᵐ ω ∂P, ∀ t ≤ T, G t ω =
        localItoMod hW (hβ T) t ω + driftPath (fun s ω ↦ θ s ω * β s ω) t ω := by
  let C : ℝ≥0 → Ω → ℝ := fun t _ ↦ t
  let I := (isIntegrator_time (𝓕 := 𝓕) (P := P)).isIntegralOperator_stochInt
  let F := stochInt 𝓕 P C (Function.uncurry θ)
  have hFb : IsLocallyBounded 𝓕 P (Function.uncurry θ) :=
    isLocallyBounded_of_bounded (c := K) fun z ↦ hθb z.1 z.2
  have hF : IsVectorIntegral 𝓕 P (fun _ : Unit ↦ C) (fun _ ↦ Function.uncurry θ) F :=
    isVectorIntegral_stochInt isIntegrator_time hθ hFb
  have heF : ∀ᵐ ω ∂P, ∀ t, F t ω = driftPath θ t ω :=
    I.time_ae_eq (ae_of_all _ fun _ _ ↦ rfl) hθ hFb
  have hprod : ∀ t ω, Integrable (fun s ↦ β s ω * θ s ω) (timeMeasureT t) := by
    intro t ω
    have hβi := ((hβ t).memLp ω).integrable one_le_two
    refine (hβi.norm.const_mul (K : ℝ)).mono' ?_ (ae_of_all _ fun s ↦ ?_)
    · exact ((((hβ t).predictable.mul hθ).mono 𝓕.predictable_le_prod).measurable.comp
        measurable_prodMk_right).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm (K : ℝ)]
      exact mul_le_mul_of_nonneg_left (hθb s ω) (abs_nonneg _)
  obtain ⟨D, hD, heD⟩ := exists_calendar_integral (P := P) ((hβ 0).predictable.mul hθ) hprod
  have hDF := (hF.assoc (hβ 0).predictable).2 hD
  obtain ⟨N, hN, heN⟩ := exists_isVectorIntegral_localItoMod_ae_eq hW hWc hβ
  have hsum := hN.add_integrator hDF
  have hθi (t : ℝ≥0) (ω : Ω) : IntegrableOn (fun s ↦ θ s ω) (Ioc 0 t) timeMeasure :=
    ((PathwiseSquareIntegrable.of_bounded (T := t) hθ hθb).memLp ω).integrable one_le_two
  have hA : IsFiniteVariationProcess 𝓕 (driftPath θ) :=
    { adapted := stronglyAdapted_driftPath_of_isStronglyPredictable hθ
      continuous := fun ω ↦ continuous_driftPath_of_integrableOn (fun t ↦ hθi t ω)
      zero := driftPath_zero θ
      boundedVariation := fun ω ↦ DriftUniqueness.locallyBoundedVariationOn_driftPath_comp
        (τ := id) monotone_id (fun t ↦ hθi t ω) }
  have hG : IsVectorIntegral 𝓕 P (fun _ : Unit ↦ W + driftPath θ)
      (fun _ ↦ Function.uncurry β) (N + D) :=
    (isVectorIntegral_congr_integrator hsum.integrator
      (fun _ ↦ (isIntegrator_brownian hW hWc).add
        (hA.toIsCadlagFiniteVariation.isIntegrator (P := P)))
      (fun _ ↦ heF.mono fun ω h t ↦ by simp only [Pi.add_apply, h])).1 hsum
  refine ⟨N + D, hG, ?_⟩
  filter_upwards [heN T, heD] with ω hn hd t ht
  have he : Function.curry (Function.uncurry (β * θ)) =
      (fun s ω ↦ θ s ω * β s ω) := by
    funext s x
    exact mul_comm _ _
  simp only [Pi.add_apply, ← hn t ht, hd t, he]

omit [𝓕.IsComplete P] in
/-- A unit exposure to the first driver has its indicated Itô differential. -/
private theorem traded_hasItoDifferential (hB : IsBrownianFamily B 𝓕 P)
    (hBc : ∀ j ω, Continuous (B j · ω)) :
    HasItoDifferential hB T (B 0) (fun _ _ ↦ 0) (fun j _ _ ↦ (![1, 0] : Fin 2 → ℝ) j) := by
  refine (HasItoDifferential.drift_add_brownian hB hBc T 0 ![1, 0]).congr
    (ae_of_all _ fun _ _ _ ↦ ?_) (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl)
    (fun _ ↦ ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl)
  simp [Fin.sum_univ_two]

/-- A backward solution gives an actual vector integral against the drifted asset. The residual
is square integrable and strongly orthogonal to the stopped first Brownian motion, in the
product-local-martingale form used by `IsKunitaWatanabeDecomposition`. -/
theorem FilteredIto.IsScalarBSDESolution.brownianHedge
    {hB : IsBrownianFamily B 𝓕 P} (hBc : ∀ j ω, Continuous (B j · ω))
    (hθ : IsStronglyPredictable 𝓕 θ) (hθb : ∀ t ω, |θ t ω| ≤ K)
    {ξ : Ω → ℝ} {V : ℝ≥0 → Ω → ℝ} {Z : ℝ≥0 → Ω → Fin 2 → ℝ}
    (h : IsScalarBSDESolution hB T (fun t ω _ z ↦ -(θ t ω * z 0)) ξ V Z) :
    ∃ G L, IsVectorIntegral 𝓕 P (fun _ : Unit ↦ B 0 + driftPath θ)
        (fun _ ↦ cutIoc (fun _ : Ω ↦ (T : WithTop ℝ≥0))
          (fun z ↦ Z z.1 z.2 0)) G ∧
      Martingale L 𝓕 P ∧ (∀ ω, Continuous (L · ω)) ∧ (∀ t, MemLp (L t) 2 P) ∧
      L 0 =ᵐ[P] 0 ∧
      HasItoDifferential hB T L (fun _ _ ↦ 0) ![0, fun t ω ↦ Z t ω 1] ∧
      IsLocalMartingale (fun t ω ↦ L (min t T) ω * B 0 (min t T) ω) 𝓕 P ∧
      (∀ᵐ ω ∂P, ∀ t ≤ T, V t ω = V 0 ω + G t ω + L t ω) ∧ V T =ᵐ[P] ξ := by
  obtain ⟨-, -, -, hZ₂, -, hZ, hterminal⟩ := isScalarBSDESolution_iff.1 h
  have henergy (j : Fin 2) :
      ∫⁻ ω, ∫⁻ s in Ioc 0 T, ‖Z s ω j‖ₑ ^ 2 ∂timeMeasure ∂P ≠ ∞ :=
    ne_top_of_le_ne_top hZ₂ (lintegral_mono fun ω ↦ lintegral_mono fun s ↦
      pow_le_pow_left' (eNorm_le_iff_norm_le.2 (norm_le_pi_norm (Z s ω) j)) 2)
  let β : ℝ≥0 → Ω → ℝ := fun t ω ↦
    cutIoc (fun _ : Ω ↦ (T : WithTop ℝ≥0)) (fun z ↦ Z z.1 z.2 0) (t, ω)
  have hβ (S : ℝ≥0) : PathwiseSquareIntegrable 𝓕 S β :=
    (hZ 0).cut (isStop_const T) (fun _ ↦ min_le_right S T)
  have hβe : ∀ᵐ ω ∂P, ∀ᵐ s ∂timeMeasureT T, β s ω = Z s ω 0 := by
    refine ae_of_all _ fun ω ↦ ?_
    filter_upwards [ae_restrict_mem (μ := timeMeasure) (s := Ioc 0 T) measurableSet_Ioc]
      with s hs
    exact cutIoc_of_le hs.1 (WithTop.coe_le_coe.2 hs.2)
  obtain ⟨G, hG, heG⟩ := exists_brownianDriftedGain (T := T) (hB.filtered 0) (hBc 0) hθ hθb hβ
  let σ : Fin 2 → ℝ≥0 → Ω → ℝ := ![0, fun t ω ↦ Z t ω 1]
  have hσ0 : PathwiseSquareIntegrable 𝓕 T (fun _ _ ↦ 0) :=
    ⟨IsStronglyPredictable.const, fun _ ↦ by simp⟩
  have hσ (j : Fin 2) : PathwiseSquareIntegrable 𝓕 T (σ j) := by
    fin_cases j
    · exact hσ0
    · exact hZ 1
  have hσ₂ (j : Fin 2) :
      ∫⁻ ω, ∫⁻ s in Ioc 0 T, ‖σ j s ω‖ₑ ^ 2 ∂timeMeasure ∂P ≠ ∞ := by
    fin_cases j
    · simp [σ]
    · exact henergy 1
  have h0 := ItoLocalMartingale.nullsAlg_le_of_isComplete (𝓕 := 𝓕) (μ := P) 0
  obtain ⟨L, hLc, hLm, heL⟩ := exists_martingale_sum_localItoMod h0 hB hBc hσ hσ₂
  have heL' : ∀ᵐ ω ∂P, ∀ t,
      L t ω = localItoMod (hB.filtered 1) (hZ 1) (min t T) ω := by
    filter_upwards [heL, localItoMod_eq_zero (hB.filtered 0) (hBc 0) (hσ 0)] with ω he hz t
    rw [he t, Fin.sum_univ_two]
    change localItoMod (hB.filtered 0) (hσ 0) (min t T) ω +
        localItoMod (hB.filtered 1) (hZ 1) (min t T) ω =
      localItoMod (hB.filtered 1) (hZ 1) (min t T) ω
    have hz' : localItoMod (hB.filtered 0) (hσ 0) (min t T) ω = 0 :=
      hz _ (min_le_right t T)
    exact (congrArg (· + localItoMod (hB.filtered 1) (hZ 1) (min t T) ω) hz').trans (zero_add _)
  have hL0 : L 0 =ᵐ[P] 0 := by
    filter_upwards [heL', localItoMod_zero_ae (hB.filtered 1) (hBc 1) (hZ 1)] with ω he hz
    simpa only [Pi.zero_apply, min_eq_left (zero_le : 0 ≤ T), hz] using he 0
  have hLs (t : ℝ≥0) : MemLp (L t) 2 P := by
    refine (memLp_two_iff_lintegral ((hLm.stronglyAdapted t).mono
      (𝓕.le t)).aestronglyMeasurable).2 ?_
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (a := 4) (by simp) (henergy 1))
      ((lintegral_mono_ae ?_).trans
        (lintegral_iSup_localItoMod_sq_le (hB.filtered 1) (hBc 1) (hZ 1) le_rfl))
    filter_upwards [heL'] with ω he
    rw [he t]
    exact pow_le_pow_left' (enorm_le_runningSup
      (fun s ↦ localItoMod (hB.filtered 1) (hZ 1) s ω) (min_le_right t T)) 2
  have hLd : HasItoDifferential hB T L (fun _ _ ↦ 0) σ := by
    refine HasItoDifferential.of_eq (x := fun _ ↦ 0) measurable_const
      (PredictableMemLp.const 0) hσ (fun _ ↦ ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl) ?_
    filter_upwards [heL] with ω he t ht
    simp [he t, min_eq_left ht, driftPath]
  have hprod := hLd.mul hBc h0 (traded_hasItoDifferential (T := T) hB hBc)
  have hm := (hprod.isLocalMartingale_iff h0 hBc
    (hLm.stronglyAdapted.mul (hB.filtered 0).stronglyAdapted) (fun ω ↦ (hLc ω).mul (hBc 0 ω))).2
      (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ by simp [σ, Fin.sum_univ_two])
  have horth : IsLocalMartingale (fun t ω ↦ L (min t T) ω * B 0 (min t T) ω) 𝓕 P :=
    isLocalMartingale_congr_ae hm
      (fun t ↦ ((hLm.stronglyAdapted _).mul ((hB.filtered 0).stronglyAdapted _)).mono
        (𝓕.mono (min_le_left t T)))
      (fun ω ↦ (((hLc ω).mul (hBc 0 ω)).comp (continuous_id.min continuous_const)).isCadlag)
      (hL0.mono fun ω hz t ↦ by simp [hz])
  have hVd : HasItoDifferential hB T V (fun s ω ↦ θ s ω * Z s ω 0)
      (fun j s ω ↦ Z s ω j) := by
    simpa only [neg_neg] using IsBSDESolution.hasItoDifferential h hBc ()
  have heV := hVd.ae_forall_eq hBc hZ (fun _ ↦ ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl)
  have heD : ∀ᵐ ω ∂P, ∀ t ≤ T, driftPath (fun s ω ↦ θ s ω * β s ω) t ω =
      driftPath (fun s ω ↦ θ s ω * Z s ω 0) t ω := by
    filter_upwards [hβe] with ω he t ht
    exact driftPath_congr_ae (he.mono fun s hs ↦ by rw [hs]) ht
  refine ⟨G, L, hG, hLm, hLc, hLs, hL0, hLd, horth, ?_, ?_⟩
  · filter_upwards [heV, heG, heL', heD,
      localItoMod_congr (hB.filtered 0) (hBc 0) (hZ 0) (hβ T) hβe]
      with ω hv hg hl hd hb t ht
    simp only [hv t ht, hg t ht, hl t, min_eq_left ht, hd t ht, hb t ht, Fin.sum_univ_two]
    ring
  · filter_upwards [hterminal] with ω he
    simpa using he T le_rfl

/-- A square-integrable European payoff has a Föllmer–Schweizer hedge in the model
`dS = θ dt + dB⁰`, with an untraded second Brownian risk. The predictable representation
hypothesis is for the *two* drivers in the given filtration. The hedge and residual are
obtained by splitting the uniquely determined Brownian exposure of the linear backward
equation. Value, gains, and residual are unique among decompositions of solutions of that
equation with the indicated second-driver residual. -/
theorem exists_brownianFollmerSchweizer (hB : IsBrownianFamily B 𝓕 P)
    (hBc : ∀ j ω, Continuous (B j · ω)) (hrep : HasPredictableRepresentation hB T)
    (hθ : IsStronglyPredictable 𝓕 θ) (hθb : ∀ t ω, |θ t ω| ≤ K)
    {ξ : Ω → ℝ} (hξ : AEStronglyMeasurable[𝓕 T] ξ P) (hξ₂ : MemLp ξ 2 P) :
    ∃ V Z G L, IsScalarBSDESolution hB T (fun t ω _ z ↦ -(θ t ω * z 0)) ξ V Z ∧
      IsVectorIntegral 𝓕 P (fun _ : Unit ↦ B 0 + driftPath θ)
        (fun _ ↦ cutIoc (fun _ : Ω ↦ (T : WithTop ℝ≥0))
          (fun z ↦ Z z.1 z.2 0)) G ∧
      MemLp (V 0) 2 P ∧
      Martingale L 𝓕 P ∧ (∀ ω, Continuous (L · ω)) ∧ (∀ t, MemLp (L t) 2 P) ∧
      L 0 =ᵐ[P] 0 ∧
      HasItoDifferential hB T L (fun _ _ ↦ 0) ![0, fun t ω ↦ Z t ω 1] ∧
      IsLocalMartingale (fun t ω ↦ L (min t T) ω * B 0 (min t T) ω) 𝓕 P ∧
      (∀ᵐ ω ∂P, ∀ t ≤ T, V t ω = V 0 ω + G t ω + L t ω) ∧ V T =ᵐ[P] ξ ∧
      (∀ V' Z' (G' : ℝ≥0 → Ω → ℝ) L',
        IsScalarBSDESolution hB T (fun t ω _ z ↦ -(θ t ω * z 0)) ξ V' Z' →
        HasItoDifferential hB T L' (fun _ _ ↦ 0) ![0, fun t ω ↦ Z' t ω 1] →
        L' 0 =ᵐ[P] 0 →
        (∀ᵐ ω ∂P, ∀ t ≤ T, V' t ω = V' 0 ω + G' t ω + L' t ω) →
        ∀ᵐ ω ∂P, ∀ t ≤ T, V' t ω = V t ω ∧ G' t ω = G t ω ∧ L' t ω = L t ω) := by
  have hf := isLipschitzDriver_brownianHedge (P := P) (T := T) hθ hθb
  obtain ⟨V, Z, h, hu⟩ := hf.exists_unique_isScalarBSDESolution hrep
    (ItoLocalMartingale.nullsAlg_le_of_isComplete 0) hBc hξ hξ₂
  obtain ⟨G, L, hG, hL, hLc, hLs, hL0, hLd, horth, hev, heT⟩ := h.brownianHedge hBc hθ hθb
  have hVa := (isScalarBSDESolution_iff.1 h).1
  have hV0 : MemLp (V 0) 2 P :=
    (memLp_two_iff_lintegral ((hVa 0).mono (𝓕.le 0)).aestronglyMeasurable).2
      (ne_top_of_le_ne_top (h.lintegral_iSup_sq_ne_top hBc hf hξ₂) (lintegral_mono fun ω ↦
        pow_le_pow_left' (enorm_le_runningSup (fun t ↦ V t ω) zero_le) 2))
  refine ⟨V, Z, G, L, h, hG, hV0, hL, hLc, hLs, hL0, hLd, horth, hev, heT, ?_⟩
  intro V' Z' G' L' h' hLd' hL0' hev'
  obtain ⟨hVV', hZZ'⟩ := hu V' Z' h'
  have hsub : HasItoDifferential hB T L' (fun _ _ ↦ 0) ![0, fun t ω ↦ Z t ω 1] :=
    hLd'.congr (ae_of_all _ fun _ _ _ ↦ rfl)
      (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl) fun j ↦ by
        filter_upwards [hZZ'] with ω hω
        filter_upwards [hω] with t ht
        fin_cases j
        · rfl
        · exact congrFun ht 1
  filter_upwards [hsub.ae_forall_sub_eq hBc hLd, hVV', hL0, hL0', hev, hev']
    with ω hLL hVV hzero hzero' hval hval' t ht
  have heL : L' t ω = L t ω := by
    have he := hLL t ht
    change L 0 ω = 0 at hzero
    change L' 0 ω = 0 at hzero'
    rw [hzero, hzero', sub_self] at he
    exact sub_eq_zero.mp he
  refine ⟨hVV t ht, ?_, heL⟩
  have h₁ := hval t ht
  have h₂ := hval' t ht
  rw [hVV t ht, hVV 0 zero_le, heL] at h₂
  linarith

omit [𝓕.IsComplete P] in
/-- Valuation of the Brownian hedge by Bayes' formula. The density process is supplied with its
first-driver exponential differential, positivity and square-integrable running supremum.
No martingale assumption under the tilted law is made on the value process. -/
theorem FilteredIto.IsScalarBSDESolution.ae_eq_condExp_of_brownianHedge_density
    {hB : IsBrownianFamily B 𝓕 P} (hBc : ∀ j ω, Continuous (B j · ω))
    (hθ : IsStronglyPredictable 𝓕 θ) (hθb : ∀ t ω, |θ t ω| ≤ K)
    {ξ : Ω → ℝ} {V : ℝ≥0 → Ω → ℝ} {Z : ℝ≥0 → Ω → Fin 2 → ℝ}
    (h : IsScalarBSDESolution hB T (fun t ω _ z ↦ -(θ t ω * z 0)) ξ V Z)
    (hξ : MemLp ξ 2 P) {Γ : ℝ≥0 → Ω → ℝ} (hΓm : Martingale Γ 𝓕 P)
    (hΓ : HasItoDifferential hB T Γ (fun _ _ ↦ 0)
      (fun j t ω ↦ (![(-θ t ω), 0] : Fin 2 → ℝ) j * Γ t ω))
    (hΓpos : ∀ t ω, 0 < Γ t ω)
    (hΓ₂ : ∫⁻ ω, (⨆ t ≤ T, ‖Γ t ω‖ₑ) ^ 2 ∂P ≠ ∞)
    {Q : Measure Ω} [IsProbabilityMeasure Q]
    (hQ : Q = P.withDensity (fun ω ↦ ENNReal.ofReal (Γ T ω))) {t : ℝ≥0} (ht : t ≤ T) :
    V t =ᵐ[P] Q[ξ | 𝓕 t] := by
  let γ (s : ℝ≥0) (ω : Ω) : Fin 2 → ℝ := ![-θ s ω, 0]
  have hdriver (s : ℝ≥0) (ω : Ω) (y : ℝ) (z : Fin 2 → ℝ) :
      0 * y + ∑ j, γ s ω j * z j + 0 = -(θ s ω * z 0) := by
    simp [γ, Fin.sum_univ_two]
  have hf : IsLipschitzDriver 𝓕 P T K (fun s ω y (z : Fin 2 → ℝ) ↦
      0 * y + ∑ j, γ s ω j * z j + 0) := by
    simpa only [hdriver] using (isLipschitzDriver_brownianHedge (P := P) (T := T) hθ hθb)
  have h' : IsScalarBSDESolution hB T (fun s ω y z ↦
      0 * y + ∑ j, γ s ω j * z j + 0) ξ V Z := by simpa only [hdriver] using h
  have hvalue : (fun ω ↦ Γ t ω * V t ω) =ᵐ[P]
      P[(fun ω ↦ Γ T ω * ξ ω) | 𝓕 t] := by
    simpa only [zero_mul, mul_zero, integral_zero, add_zero] using
      h'.mul_ae_eq_condExp hBc hf hξ (by simpa only [zero_mul] using hΓ)
        hΓm.stronglyAdapted hΓ₂ ht
  have hΓT : MemLp (Γ T) 2 P :=
    (memLp_two_iff_lintegral ((hΓm.stronglyAdapted T).mono (𝓕.le T)).aestronglyMeasurable).2
      (ne_top_of_le_ne_top hΓ₂ (lintegral_mono fun ω ↦
        pow_le_pow_left' (enorm_le_runningSup (fun s ↦ Γ s ω) le_rfl) 2))
  have hΓmeas := ((hΓm.stronglyAdapted T).mono (𝓕.le T)).measurable
  have hξQ : Integrable ξ Q := by
    rw [hQ, integrable_withDensity_iff_integrable_smul₀' hΓmeas.aemeasurable.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have he : (fun ω ↦ (ENNReal.ofReal (Γ T ω)).toReal • ξ ω) =
        (fun ω ↦ Γ T ω * ξ ω) := by
      funext ω
      rw [ENNReal.toReal_ofReal (hΓpos T ω).le, smul_eq_mul]
    exact he ▸ hΓT.integrable_mul hξ
  have hbayes := condExp_mul_density_ae_eq (𝓕.le t) hΓmeas
    (fun ω ↦ (hΓpos T ω).le) (hΓm.integrable T) hQ hξQ
  filter_upwards [hvalue.trans hbayes, hΓm.condExp_ae_eq ht] with ω hv hΓt
  rw [hΓt] at hv
  exact mul_left_cancel₀ (hΓpos t ω).ne' hv

end MathFinLib
