/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.FTAP.Continuous.FollmerSchweizer
public import MathFinLib.Probability.Brownian.Girsanov.NovikovGirsanov
public import MathFinLib.Probability.Brownian.SDE.ItoSubmartingale
public import MathFinLib.Probability.Brownian.LocalMartingaleRepresentation
public import MathFinLib.Probability.Martingales.Semimartingale.DensityProcess
public import MathFinLib.Probability.Martingales.Semimartingale.KunitaWatanabe

/-!
# The pricing density for the two-driver Brownian hedge

The first Brownian motion is traded with unit volatility and bounded predictable drift `θ`.
Its exponential tilt has log density `−∫ θ dB⁰ − ½∫ θ² ds`, with both integrals stopped at
maturity. Under the resulting equivalent law the stopped drifted price is a martingale.

## Main results

* `exists_brownianHedgeDensity`: construction and second-moment bound of the density process,
  with the traded-price martingale under the new law.
* `FilteredIto.IsScalarBSDESolution.exists_brownianHedge_condExp`: valuation of the backward hedge
  under this law without a density-process hypothesis.
* `exists_brownianMinimalMartingaleLaw`: the law preserves continuous square-integrable
  martingales orthogonal to the traded Brownian motion.

## References

* [H. Föllmer and M. Schweizer, *Hedging of Contingent Claims*][FollmerSchweizer1991].

## Tags

Föllmer–Schweizer decomposition, equivalent martingale measure, Girsanov, MSC 91G20, MSC 60H05
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set
open ItoIntegralL2 (timeMeasure timeMeasure_Ioc)
open AdaptedDrift FilteredIto FilteredIto.LocalIto
open scoped NNReal ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsComplete P] {T K : ℝ≥0}
  {B : Fin 2 → ℝ≥0 → Ω → ℝ} {θ : ℝ≥0 → Ω → ℝ}

omit [𝓕.IsComplete P] in
private theorem bounded_brownianDrift_novikov (hθ : IsStronglyPredictable 𝓕 θ)
    (hθb : ∀ t ω, |θ t ω| ≤ K) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (2⁻¹ *
      ∫ s in Ioc (0 : ℝ≥0) T, θ s ω ^ 2 ∂timeMeasure)) ∂P ≠ ∞ := by
  have hθT : PathwiseSquareIntegrable 𝓕 T θ := .of_bounded hθ hθb
  have hclock (ω : Ω) : ∫ s in Ioc (0 : ℝ≥0) T, θ s ω ^ 2 ∂timeMeasure ≤ (K : ℝ) ^ 2 * T := by
    calc
      _ ≤ ∫ _ in Ioc (0 : ℝ≥0) T, (K : ℝ) ^ 2 ∂timeMeasure :=
        setIntegral_mono_on (hθT.integrable_sq ω)
          (integrableOn_const (by rw [timeMeasure_Ioc]; exact ENNReal.ofReal_ne_top))
          measurableSet_Ioc fun s _ ↦ sq_le_sq.mpr ((hθb s ω).trans (le_abs_self _))
      _ = _ := by
        rw [setIntegral_const, measureReal_def, timeMeasure_Ioc, NNReal.coe_zero, sub_zero,
          ENNReal.toReal_ofReal T.coe_nonneg, smul_eq_mul, mul_comm]
  refine ne_top_of_le_ne_top (b := ENNReal.ofReal (Real.exp (2⁻¹ * ((K : ℝ) ^ 2 * T))))
    ENNReal.ofReal_ne_top ?_
  calc
    _ ≤ ∫⁻ _ : Ω, ENNReal.ofReal (Real.exp (2⁻¹ * ((K : ℝ) ^ 2 * T))) ∂P :=
      lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (hclock ω) (by positivity)))
    _ = _ := by simp

/-- For the price `B⁰ + ∫ θ ds` with bounded predictable drift, the normalized exponential of
`−∫ θ dB⁰` gives an equivalent law under which the price stopped at `T` is a martingale. The
positive continuous density process has square-integrable running supremum on `[0,T]`. -/
theorem exists_brownianHedgeDensity (hB : IsBrownianFamily B 𝓕 P)
    (hBc : ∀ j ω, Continuous (B j · ω))
    (hθ : IsStronglyPredictable 𝓕 θ) (hθb : ∀ t ω, |θ t ω| ≤ K) :
    ∃ (Γ : ℝ≥0 → Ω → ℝ) (Q : Measure Ω),
      Q = P.withDensity (fun ω ↦ ENNReal.ofReal (Γ T ω)) ∧ IsEquivProbMeasure P Q ∧
      IsDensityProcess 𝓕 P Q Γ ∧ Martingale Γ 𝓕 P ∧ (∀ ω, Continuous (Γ · ω)) ∧
      (∀ ω, Γ 0 ω = 1) ∧ (∀ t ω, 0 < Γ t ω) ∧
      HasItoDifferential hB T Γ (fun _ _ ↦ 0)
        (fun j t ω ↦ (![-θ t ω, 0] : Fin 2 → ℝ) j * Γ t ω) ∧
      (∫⁻ ω, (⨆ t ≤ T, ‖Γ t ω‖ₑ) ^ 2 ∂P ≠ ∞) ∧
      (∃ hθT : PathwiseSquareIntegrable 𝓕 T θ, ∀ᵐ ω ∂P, ∀ t ≤ T,
        Γ t ω = contDoleansExp (localItoMod (hB.filtered 0) hθT t) θ t ω) ∧
      Martingale (fun t ↦ (B 0 + driftPath θ) (min t T)) 𝓕 Q := by
  have h0 := ItoLocalMartingale.nullsAlg_le_of_isComplete (𝓕 := 𝓕) (μ := P) 0
  have hθT : PathwiseSquareIntegrable 𝓕 T θ := .of_bounded hθ hθb
  let γ : Fin 2 → ℝ≥0 → Ω → ℝ := ![fun t ω ↦ -1 * θ t ω, 0]
  have hγ (j : Fin 2) : PathwiseSquareIntegrable 𝓕 T (γ j) := by
    fin_cases j
    · exact hθT.bdd_mul (w := fun _ _ ↦ -1) IsStronglyPredictable.const (C := 1) (by simp)
    · change PathwiseSquareIntegrable 𝓕 T (fun _ _ ↦ 0)
      exact ⟨IsStronglyPredictable.const, fun _ ↦ by simp⟩
  let a (t : ℝ≥0) (ω : Ω) := -(1 / 2 * ∑ j, γ j t ω ^ 2)
  have hae (t : ℝ≥0) (ω : Ω) : a t ω = -(1 / 2 : ℝ) * θ t ω ^ 2 := by
    simp [a, γ, Fin.sum_univ_two, neg_mul]
  have ha : IsStronglyPredictable 𝓕 a := by
    rw [show a = (fun t ω ↦ -(1 / 2 : ℝ) * θ t ω ^ 2) from funext₂ hae]
    exact (IsStronglyPredictable.const (𝓕 := 𝓕)).mul (hθ.pow 2)
  have hai (ω : Ω) : Integrable (fun s ↦ a s ω) (timeMeasureT T) :=
    ((hθT.integrable_sq ω).const_mul (-(1 / 2 : ℝ))).congr
      (ae_of_all _ fun t ↦ (hae t ω).symm)
  obtain ⟨X, hXc, hXa, -, heX⟩ := exists_isLocalMartingale_sum_localItoMod h0
    (fun j ↦ hB.filtered j) hBc hγ
  have hX0 : ∀ᵐ ω ∂P, X 0 ω = 0 := by
    filter_upwards [heX, ae_all_iff.2 fun j ↦
      localItoMod_zero_ae (hB.filtered j) (hBc j) (hγ j)] with ω hx hz
    simp [hx 0, hz]
  let U (t : ℝ≥0) (ω : Ω) := X (min t T) ω - X 0 ω + driftPath a (min t T) ω
  let Γ (t : ℝ≥0) (ω : Ω) := Real.exp (U t ω)
  have hF := isFiniteVariationProcess_driftPath_min (T := T) ha hai
  have hUa : StronglyAdapted 𝓕 U := fun t ↦
    (((hXa (min t T)).mono (𝓕.mono (min_le_left t T))).sub
      ((hXa 0).mono (𝓕.mono zero_le))).add (hF.adapted t)
  have hUc (ω : Ω) : Continuous (U · ω) :=
    (((hXc ω).comp (continuous_id.min continuous_const)).sub continuous_const).add (hF.continuous ω)
  have hU0 (ω : Ω) : U 0 ω = 0 := by simp [U, driftPath_zero]
  have hUs (t : ℝ≥0) (ω : Ω) : U (min t T) ω = U t ω := by
    simp only [U, min_assoc, min_self]
  have heU : ∀ᵐ ω ∂P, ∀ t ≤ T, U t ω = driftPath a t ω +
      ∑ j, localItoMod (hB.filtered j) (hγ j) t ω := by
    filter_upwards [heX, hX0] with ω hx hzero t ht
    rw [show U t ω = X t ω - X 0 ω + driftPath a t ω by simp only [U, min_eq_left ht],
      hx t, min_eq_left ht, hzero, sub_zero, add_comm]
  have hUd : HasItoDifferential hB T U a γ := by
    refine HasItoDifferential.of_eq (x := fun _ ↦ 0) measurable_const
      ⟨a, ha, fun ω ↦ memLp_one_iff_integrable.2 (hai ω),
        ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl⟩
      hγ (fun _ ↦ ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl) ?_
    simpa only [zero_add] using heU
  have hKb : CondIntegralLE 𝓕 P T (fun t ω ↦ ∑ j, γ j t ω ^ 2) ((K : ℝ) ^ 2 * T) := by
    refine CondIntegralLE.of_le_const (sq_nonneg _) (ae_of_all _ fun ω ↦ ae_of_all _ fun t ↦ ?_)
    simpa [γ, Fin.sum_univ_two] using sq_le_sq.mpr ((hθb t ω).trans (le_abs_self (K : ℝ)))
  obtain ⟨N, hNm, -, -, heN⟩ := hUd.exists_martingale_exp h0 hBc hKb
  have hΓm : Martingale Γ 𝓕 P := by
    refine hNm.congr (fun t ↦ Real.continuous_exp.comp_stronglyMeasurable (hUa t)) fun t ↦ ?_
    filter_upwards [heN] with ω hn
    rw [hn t, hUs, hU0, sub_zero]
  have hΓc (ω : Ω) : Continuous (Γ · ω) := Real.continuous_exp.comp (hUc ω)
  have hΓp (t : ℝ≥0) (ω : Ω) : 0 < Γ t ω := Real.exp_pos _
  have hΓd : HasItoDifferential hB T Γ (fun _ _ ↦ 0)
      (fun j t ω ↦ (![-θ t ω, 0] : Fin 2 → ℝ) j * Γ t ω) :=
    (hUd.rexp hBc h0).congr (ae_of_all _ fun _ _ _ ↦ rfl)
      (ae_of_all _ fun ω ↦ ae_of_all _ fun t ↦ by simp [a]) fun j ↦
        ae_of_all _ fun ω ↦ ae_of_all _ fun t ↦ by fin_cases j <;> simp [Γ, γ]
  have hformula : ∀ᵐ ω ∂P, ∀ t ≤ T,
      Γ t ω = contDoleansExp (localItoMod (hB.filtered 0) hθT t) θ t ω := by
    filter_upwards [heU, localItoMod_const_mul (hB.filtered 0) (hBc 0) (-1) hθT (hγ 0),
      localItoMod_eq_zero (hB.filtered 1) (hBc 1) (hγ 1)] with ω hU hneg hz t ht
    have hdrift : driftPath a t ω = -(1 / 2 : ℝ) * ∫ s in Ioc 0 t, θ s ω ^ 2 ∂timeMeasure := by
      simp only [driftPath, hae, integral_const_mul]
    have hsum : ∑ j, localItoMod (hB.filtered j) (hγ j) t ω =
        -localItoMod (hB.filtered 0) hθT t ω := by
      rw [Fin.sum_univ_two]
      change localItoMod (hB.filtered 0) (hγ 0) t ω +
        localItoMod (hB.filtered 1) (hγ 1) t ω = _
      have e₀ : localItoMod (hB.filtered 0) (hγ 0) t ω =
          -1 * localItoMod (hB.filtered 0) hθT t ω := hneg t ht
      have e₁ : localItoMod (hB.filtered 1) (hγ 1) t ω = 0 := hz t ht
      rw [e₀, e₁, add_zero, neg_one_mul]
    change Real.exp (U t ω) = _
    rw [contDoleansExp, hU t ht, hsum, hdrift]
    congr 1 <;> ring
  let φ := processToLpPredictable (μ := P) T hθ hθb
  have hφ : φ =ᵐ[trimMeasureT (μ := P) T 𝓕] Function.uncurry θ :=
    processToLpPredictable_coeFn T hθ hθb
  have hφT : localItoMod (hB.filtered 0) hθT T =ᵐ[P] itoIntegralCLM (hB.filtered 0) T φ := by
    simpa only [φ, processToLpPredictable, itoProcessCLM_terminal_eq] using
      localItoMod_ae_eq_itoProcessCLM (hB.filtered 0) (hBc 0) hθT
        (memLp_uncurry_of_bdd_predictable T hθ hθb) (t := T) le_rfl
  have hΓT : Γ T =ᵐ[P] contDoleansExp (⇑(itoIntegralCLM (hB.filtered 0) T φ)) θ T := by
    filter_upwards [hformula, hφT] with ω hg hi
    rw [hg T le_rfl, contDoleansExp, contDoleansExp, hi]
  have hΓZ : Γ T =ᵐ[P] ZTpred (hB.filtered 0) T hθ hθb :=
    hΓT.trans (ZTpred_ae_eq_contDoleansExp_itoIntPred (hB.filtered 0) T hθ hθb).symm
  obtain ⟨V, hV⟩ := exists_approxSeq (μ := P) T hθ hθb
  have hΓT₂ : MemLp (Γ T) 2 P :=
    (memLp_congr_ae hΓZ).2 (memLp_ZTpred_two (hB.filtered 0) T hθ hθb V hV)
  have hsup : ∫⁻ ω, (⨆ t ≤ T, ‖Γ t ω‖ₑ) ^ 2 ∂P ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (a := 4) (by simp)
      ((memLp_two_iff_lintegral hΓT₂.aestronglyMeasurable).1 hΓT₂)) ?_
    refine (lintegral_mono fun ω ↦ pow_le_pow_left' ?_ 2).trans
      (lintegral_supUpTo_sq_le_of_martingale hΓm (fun ω ↦ (hΓc ω).isCadlag.isRightContinuous) T)
    exact runningSup_le fun _ ht ↦ enorm_le_supUpTo Γ ht ω
  let Q := P.withDensity (fun ω ↦ ENNReal.ofReal (Γ T ω))
  have hQ : Q = P.withDensity (fun ω ↦ ENNReal.ofReal
      (contDoleansExp (⇑(itoIntegralCLM (hB.filtered 0) T φ)) θ T ω)) :=
    withDensity_congr_ae (hΓT.mono fun _ h ↦ congrArg ENNReal.ofReal h)
  have hNov := bounded_brownianDrift_novikov (P := P) (T := T) hθ hθb
  have hQp : IsProbabilityMeasure Q := by
    rw [hQ]
    exact isProbabilityMeasure_withDensity_of_novikov (hB.filtered 0) T hθ φ hφ hNov
  let _ : IsProbabilityMeasure Q := hQp
  have hQe : IsEquivProbMeasure P Q := ⟨hQp, withDensity_absolutelyContinuous _ _,
    absolutelyContinuous_withDensity_ofReal P
      (((hΓm.stronglyAdapted T).mono (𝓕.le T)).measurable.aemeasurable)
      (ae_of_all _ (hΓp T))⟩
  have hdensity : IsDensityProcess 𝓕 P Q Γ := by
    have hfrozen : (fun t ↦ Γ (min t T)) = Γ := funext₂ fun t ω ↦ congrArg Real.exp (hUs t ω)
    simpa only [hfrozen] using isDensityProcess_min hΓm (fun ω ↦ (hΓc ω).isCadlag)
      (fun t ω ↦ (hΓp t ω).le) T
  have hBrown : IsFilteredPreBrownian (BthetaPred (B 0) θ T) 𝓕 Q := by
    rw [hQ]
    exact isFilteredPreBrownian_of_novikov (hB.filtered 0) T hθ φ hφ hNov
  refine ⟨Γ, Q, rfl, hQe, hdensity, hΓm, hΓc, fun ω ↦ by simp [Γ, hU0], hΓp, hΓd, hsup,
    ⟨hθT, hformula⟩, ?_⟩
  have he : (fun t ↦ BthetaPred (B 0) θ T (min t T)) =
      (fun t ↦ (B 0 + driftPath θ) (min t T)) := by
    funext t ω
    change B 0 (min t T) ω + driftPath θ (min (min t T) T) ω =
      B 0 (min t T) ω + driftPath θ (min t T) ω
    rw [min_assoc, min_self]
  exact he ▸ martingale_min_of_martingale hBrown.isMarkovMartingale.martingale T

/-- The linear backward hedge is valued under its normalized first-driver exponential law.
The same law makes the stopped traded price a martingale. -/
theorem FilteredIto.IsScalarBSDESolution.exists_brownianHedge_condExp
    {hB : IsBrownianFamily B 𝓕 P} (hBc : ∀ j ω, Continuous (B j · ω))
    (hθ : IsStronglyPredictable 𝓕 θ) (hθb : ∀ t ω, |θ t ω| ≤ K)
    {ξ : Ω → ℝ} {V : ℝ≥0 → Ω → ℝ} {Z : ℝ≥0 → Ω → Fin 2 → ℝ}
    (h : IsScalarBSDESolution hB T (fun t ω _ z ↦ -(θ t ω * z 0)) ξ V Z)
    (hξ : MemLp ξ 2 P) :
    ∃ (Q : Measure Ω) (hθT : PathwiseSquareIntegrable 𝓕 T θ),
      Q = P.withDensity (fun ω ↦ ENNReal.ofReal
        (contDoleansExp (localItoMod (hB.filtered 0) hθT T) θ T ω)) ∧
      IsEquivProbMeasure P Q ∧ Martingale (fun t ↦ (B 0 + driftPath θ) (min t T)) 𝓕 Q ∧
      ∀ t ≤ T, V t =ᵐ[P] Q[ξ | 𝓕 t] := by
  obtain ⟨Γ, Q, hQ, hEquiv, -, hΓm, -, -, hΓp, hΓd, hΓ₂, ⟨hθT, hf⟩, hprice⟩ :=
    exists_brownianHedgeDensity (T := T) hB hBc hθ hθb
  let _ : IsProbabilityMeasure Q := hEquiv.isProb
  refine ⟨Q, hθT, hQ.trans (withDensity_congr_ae
    (hf.mono fun _ hw ↦ congrArg ENNReal.ofReal (hw T le_rfl))), hEquiv, hprice, ?_⟩
  exact fun _ ht ↦ h.ae_eq_condExp_of_brownianHedge_density hBc hθ hθb hξ hΓm
    hΓd hΓp hΓ₂ hQ ht

omit [𝓕.IsComplete P] in
/-- In the Brownian filtration with predictable representation, a continuous martingale
orthogonal to the first driver has no first-driver exposure. Tilting only the first driver
preserves its stopped martingale property. -/
private theorem martingale_min_of_orthogonal_brownian_hedge {hB : IsBrownianFamily B 𝓕 P}
    (hBc : ∀ j ω, Continuous (B j · ω)) (hrep : HasPredictableRepresentation hB T)
    {Γ : ℝ≥0 → Ω → ℝ} (hΓm : Martingale Γ 𝓕 P) (hΓc : ∀ ω, Continuous (Γ · ω))
    (hΓp : ∀ t ω, 0 < Γ t ω) (hΓ₂ : MemLp (Γ T) 2 P)
    (hΓd : HasItoDifferential hB T Γ (fun _ _ ↦ 0)
      (fun j t ω ↦ (![-θ t ω, 0] : Fin 2 → ℝ) j * Γ t ω))
    {Q : Measure Ω} [IsProbabilityMeasure Q]
    (hQ : Q = P.withDensity (fun ω ↦ ENNReal.ofReal (Γ T ω)))
    {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M 𝓕 P)
    (hMc : ∀ ω, Continuous (M · ω)) (hMT : MemLp (M T) 2 P)
    (horth : IsLocalMartingale (fun t ω ↦ M (min t T) ω * B 0 (min t T) ω) 𝓕 P) :
    Martingale (fun t ↦ M (min t T)) 𝓕 Q := by
  let 𝓖 := ItoLocalMartingale.nullAugmentation 𝓕 P
  obtain ⟨N, σ, -, hNc, heN, -, hNd⟩ := hrep.exists_martingale_hasItoDifferential_condExp hBc (M T)
  have heNM : ∀ᵐ ω ∂P, ∀ t ≤ T, N t ω = M t ω :=
    (LocalisationInMeasure.ae_forall_eq_of_continuousOn (T := T)
      (ae_of_all _ fun ω ↦ (hNc ω).continuousOn) (ae_of_all _ fun ω ↦ (hMc ω).continuousOn)
      (fun t ht ↦ (heN t ht.2).trans (hM.condExp_ae_eq ht.2))).mono fun ω he t ht ↦
        he t ⟨zero_le, ht⟩
  have hMd := hNd.congr heNM (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl)
    (fun _ ↦ ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl)
  have hW : HasItoDifferential hB.nullAugmentation T (B 0) (fun _ _ ↦ 0)
      (fun j _ _ ↦ (![1, 0] : Fin 2 → ℝ) j) := by
    refine (HasItoDifferential.drift_add_brownian hB.nullAugmentation hBc T 0 ![1, 0]).congr
      (ae_of_all _ fun _ _ _ ↦ ?_) (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl)
      (fun _ ↦ ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl)
    simp [Fin.sum_univ_two]
  have hMa : StronglyAdapted 𝓖 M := fun t ↦ (hM.stronglyAdapted t).mono le_sup_left
  have hWa : StronglyAdapted 𝓖 (B 0) :=
    fun t ↦ ((hB.filtered 0).stronglyAdapted t).mono le_sup_left
  have hΓa : StronglyAdapted 𝓖 Γ := fun t ↦ (hΓm.stronglyAdapted t).mono le_sup_left
  have horth' : IsLocalMartingale (fun t ω ↦
      M (min t T) ω * B 0 (min t T) ω - M 0 ω * B 0 0 ω) 𝓖 P :=
    isLocalMartingale_sub (ItoLocalMartingale.isLocalMartingale_nullAugmentation_of_ac .rfl horth)
      (isLocalMartingale_const ((hMa 0).mul (hWa 0)))
  have hcross := ((hMd.mul hBc le_sup_right hW).isLocalMartingale_iff le_sup_right hBc
    (hMa.mul hWa) (fun ω ↦ (hMc ω).mul (hBc 0 ω))).1 horth'
  have hσ : ∀ᵐ ω ∂P, ∀ᵐ s ∂timeMeasureT T, σ 0 s ω = 0 := by
    filter_upwards [hcross] with ω he
    filter_upwards [he] with s hs
    simpa [Fin.sum_univ_two] using hs
  have hproduct := hMd.mul hBc le_sup_right (hΓd.nullAugmentation hBc)
  have hzero : IsLocalMartingale
      (fun t ω ↦ M (min t T) ω * Γ (min t T) ω - M 0 ω * Γ 0 ω) 𝓖 P := by
    refine (hproduct.isLocalMartingale_iff le_sup_right hBc (hMa.mul hΓa)
      (fun ω ↦ (hMc ω).mul (hΓc ω))).2 ?_
    filter_upwards [hσ] with ω he
    filter_upwards [he] with s hs
    simp [Fin.sum_univ_two, hs]
  have hlocal : IsLocalMartingale (fun t ω ↦ M (min t T) ω * Γ (min t T) ω) 𝓖 P := by
    convert isLocalMartingale_add hzero (isLocalMartingale_const ((hMa 0).mul (hΓa 0))) using 1
    exact funext₂ fun t ω ↦ by simp
  have squareIntegrable_min {N : ℝ≥0 → Ω → ℝ} (hN : Martingale N 𝓕 P)
      (hNc : ∀ ω, Continuous (N · ω)) (hNT : MemLp (N T) 2 P) :
      IsSquareIntegrable (fun t ↦ N (min t T)) 𝓕 P := by
    refine isSquareIntegrable_of_ae_eq_condExp hNT
      (fun t ↦ (hN.stronglyAdapted _).mono (𝓕.mono (min_le_left t T)))
      (fun ω ↦ ((hNc ω).comp (continuous_id.min continuous_const)).isCadlag) fun t ↦ ?_
    rcases le_total t T with ht | ht
    · simpa only [min_eq_left ht] using (hN.condExp_ae_eq ht).symm
    · rw [min_eq_right ht, condExp_of_stronglyMeasurable (𝓕.le t)
        ((hN.stronglyAdapted T).mono (𝓕.mono ht)) (hN.integrable T)]
  have hMs := squareIntegrable_min hM hMc hMT
  have hΓs := squareIntegrable_min hΓm hΓc hΓ₂
  have hp := martingale_mul_of_isLocalMartingale hMs hΓs
    (isLocalMartingale_smaller_filtration (fun _ ↦ le_sup_left) hlocal
      (hMs.martingale.stronglyAdapted.mul hΓs.martingale.stronglyAdapted)
      (fun ω ↦ ((hMc ω).comp (continuous_id.min continuous_const)).mul
        ((hΓc ω).comp (continuous_id.min continuous_const))))
  have hD : IsDensityProcess 𝓕 P Q (fun t ↦ Γ (min t T)) :=
    hQ.symm ▸ isDensityProcess_min hΓm (fun ω ↦ (hΓc ω).isCadlag)
      (fun t ω ↦ (hΓp t ω).le) T
  exact (hD.martingale_iff hMs.martingale.stronglyAdapted).2 hp

/-- The first-driver exponential law is minimal in the two-driver model with predictable
representation: it makes the stopped price a martingale and preserves each continuous
square-integrable martingale strongly orthogonal to the stopped first driver. -/
theorem exists_brownianMinimalMartingaleLaw (hB : IsBrownianFamily B 𝓕 P)
    (hBc : ∀ j ω, Continuous (B j · ω)) (hrep : HasPredictableRepresentation hB T)
    (hθ : IsStronglyPredictable 𝓕 θ) (hθb : ∀ t ω, |θ t ω| ≤ K) :
    ∃ (Q : Measure Ω) (hθT : PathwiseSquareIntegrable 𝓕 T θ),
      Q = P.withDensity (fun ω ↦ ENNReal.ofReal
        (contDoleansExp (localItoMod (hB.filtered 0) hθT T) θ T ω)) ∧
      IsEquivProbMeasure P Q ∧ Martingale (fun t ↦ (B 0 + driftPath θ) (min t T)) 𝓕 Q ∧
      ∀ M : ℝ≥0 → Ω → ℝ, Martingale M 𝓕 P → (∀ ω, Continuous (M · ω)) → MemLp (M T) 2 P →
        IsLocalMartingale (fun t ω ↦ M (min t T) ω * B 0 (min t T) ω) 𝓕 P →
        Martingale (fun t ↦ M (min t T)) 𝓕 Q := by
  obtain ⟨Γ, Q, hQ, hEquiv, -, hΓm, hΓc, -, hΓp, hΓd, hΓsup, ⟨hθT, hf⟩, hprice⟩ :=
    exists_brownianHedgeDensity (T := T) hB hBc hθ hθb
  let _ : IsProbabilityMeasure Q := hEquiv.isProb
  have hΓ₂ : MemLp (Γ T) 2 P :=
    (memLp_two_iff_lintegral ((hΓm.stronglyAdapted T).mono (𝓕.le T)).aestronglyMeasurable).2
      (ne_top_of_le_ne_top hΓsup (lintegral_mono fun ω ↦
        pow_le_pow_left' (enorm_le_runningSup (fun s ↦ Γ s ω) le_rfl) 2))
  refine ⟨Q, hθT, hQ.trans (withDensity_congr_ae
    (hf.mono fun _ hw ↦ congrArg ENNReal.ofReal (hw T le_rfl))), hEquiv, hprice, ?_⟩
  exact fun _ hM hMc hMT horth ↦
    martingale_min_of_orthogonal_brownian_hedge hBc hrep hΓm hΓc hΓp hΓ₂ hΓd hQ hM hMc hMT horth

end MathFinLib
