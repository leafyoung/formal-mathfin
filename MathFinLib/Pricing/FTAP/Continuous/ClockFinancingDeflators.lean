/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.FTAP.Continuous.ClockDensityTransport
public import MathFinLib.Pricing.FTAP.Continuous.SigmaMartingaleLaw
public import MathFinLib.Probability.Martingales.PositiveLocalization
import MathFinLib.Probability.Martingales.Semimartingale.CadlagGrid
import MathFinLib.Probability.Martingales.Semimartingale.FrozenDensity

/-!
# Stopped pricing laws and withdrawal budgets

A pricing law for a stopped market can replace a local martingale deflator up to the
stopping time. After the stop, use the old deflator multiplied by the ratio of the
new and old densities at the stop. The ratio need not be bounded. All withdrawals
at the stopping time itself are valued at the new density.

## Main results

* `IsClockDeflator.exists_splice`: extend a stopped sigma-martingale pricing density to a
  deflator of the original market.
* `IsClockDeflator.exists_sigmaMartingaleLaw_stoppedProcess`: localizing a deflator supplies
  an equivalent sigma-martingale law for the stopped prices.
* `IsClockDeflator.financesConsumption_stoppedProcess`: finance payments through the stop
  from the full-horizon deflator budget.
* `IsClockDeflator.exists_localizing_financesConsumption`: reach the horizon using positive
  stops with true martingale densities and financed stopped payments.
* `IsClockDeflator.ae_isCadlag_reciprocal_frozen_of_localizers`: the reciprocal stays càdlàg.

## References

* [H. N. Chau, A. Cosso, C. Fontana and O. Mostovyi, *Optimal investment with intermediate
  consumption under no unbounded profit with bounded risk*][ChauCossoFontanaMostovyi2017],
  Lemma 3.1.

## Tags

consumption, stochastic clock, local martingale deflator, stopping time, MSC 60G44, MSC 91G10
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped NNReal ENNReal

namespace MathFinLib

variable {Ω ι : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}
  {P Q : Measure Ω} {M X Z : ℝ≥0 → Ω → ℝ} {σ : Ω → WithTop ℝ≥0} {T : ℝ≥0}
  {η : Ω → ℝ}

/-- A finite atom contributes its entire Dirac mass exactly when the prefix includes its date. -/
theorem clockAtom_pathMeasure (hσ : IsStoppingTime 𝓕 σ)
    (hσ₀ : ∀ ω, 0 < σ ω) (hη : StronglyMeasurable[hσ.measurableSpace] η)
    (hη₀ : ∀ ω, 0 ≤ η ω) {ω : Ω} {u : ℝ≥0} (hu : σ ω = u) (t : ℝ≥0) :
    (isCadlagIncreasing_clockAtom hσ hσ₀ hη hη₀).pathMeasure t ω =
      if u ≤ t then ENNReal.ofReal (η ω) • Measure.dirac u else 0 := by
  classical
  refine Measure.ext_of_Iic _ _ fun s ↦ ?_
  simp only [IsCadlagIncreasing.pathMeasure_Iic, clockAtom, hu, WithTop.coe_le_coe, le_min_iff]
  by_cases ht : u ≤ t
  · by_cases hs : u ≤ s <;> simp [ht, hs, Measure.dirac_apply' _ measurableSet_Iic]
  · simp [ht]

/-- A nonnegative factor known at a bounded positive stopping time can multiply the later
increments of a local martingale without changing their local martingale property. The
increment at the stopping time is excluded, even when the martingale jumps there. -/
theorem isLocalMartingale_clockAtom_mul_sub_stoppedProcess [IsFiniteMeasure P] [𝓕.IsComplete P]
    (hX : IsLocalMartingale X 𝓕 P) (ha : StronglyAdapted 𝓕 X) (hc : ∀ ω, IsCadlag (X · ω))
    (hσ : IsStoppingTime 𝓕 σ) (hσ₀ : ∀ ω, 0 < σ ω) (hσT : ∀ ω, σ ω ≤ T)
    (hη : StronglyMeasurable[hσ.measurableSpace] η) (hη₀ : ∀ ω, 0 ≤ η ω) :
    IsLocalMartingale (clockAtom σ η * (X - stoppedProcess X σ)) 𝓕 P := by
  let D := X - stoppedProcess X σ
  have hDa : StronglyAdapted 𝓕 D := ha.sub
    (stronglyAdapted_stoppedProcess ha (fun ω ↦ (hc ω).isRightContinuous) hσ)
  have hDc (ω : Ω) : IsCadlag (D · ω) := (hc ω).sub ((hc ω).stoppedProcess σ)
  have hDM : IsLocalMartingale D 𝓕 P :=
    isLocalMartingale_sub hX (isLocalMartingale_stoppedProcess hX (ha 0) hσ)
  let hC := isCadlagIncreasing_clockAtom hσ hσ₀ hη hη₀
  obtain ⟨J, hJ⟩ := (isIntegrator_of_isLocalMartingale hDM hDa hDc).exists_isIntegralOperator
  refine isLocalMartingale_congr_ae
    (hJ.isLocalMartingale hDM (stronglyMeasurable_leftProcess hC.adapted hC.cadlag)
      (isLocallyBounded_leftProcess hC.adapted hC.cadlag))
    (hC.adapted.mul hDa) (fun ω ↦ (hC.cadlag ω).mul (hDc ω)) ?_
  filter_upwards [hC.ae_mul_sub_pathIntegral hDa hDc hJ] with ω hω t
  obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top (hσT ω))
  have hDu : D u ω = 0 := by
    change X u ω - stoppedProcess X σ u ω = _
    rw [stoppedProcess_eq_of_le hu.le, sub_self]
  have he : hC.pathIntegral (uncurry D) t ω = 0 := by
    rw [IsCadlagIncreasing.pathIntegral, clockAtom_pathMeasure hσ hσ₀ hη hη₀ hu.symm]
    split_ifs
    · rw [integral_smul_measure, integral_dirac, uncurry_apply_pair, hDu, smul_zero]
    · exact integral_zero_measure _
  simpa only [he, sub_zero, Pi.mul_apply] using (hω t).symm

variable [Fintype ι] {S : ι → ℝ≥0 → Ω → ℝ}

/-- A stopped-market pricing density extends to a deflator of the original market. Before and
at `σ`, the extension agrees with the new density; afterwards it uses the old deflator scaled
by the ratio at `σ`. The stopped prices can be sigma-martingales, not necessarily local
martingales, under the new law. -/
theorem IsClockDeflator.exists_splice [IsProbabilityMeasure P] [𝓕.IsComplete P]
    (hZ : IsClockDeflator 𝓕 P S T Z) (hσ : IsStoppingTime 𝓕 σ)
    (hσ₀ : ∀ ω, 0 < σ ω) (hσT : ∀ ω, σ ω ≤ T) (hQ : IsEquivProbMeasure P Q)
    (hM : IsDensityProcess 𝓕 P Q M) (hM₀ : M 0 =ᵐ[P] fun _ ↦ 1)
    (hS : ∀ i, IsSigmaMartingale 𝓕 Q (stoppedProcess (S i) σ)) :
    ∃ V, IsClockDeflator 𝓕 P S T V ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ σ ω → V t ω = M t ω := by
  have := hQ.isProb
  have : 𝓕.IsComplete Q := .of_absolutelyContinuous hQ.ac'
  let η : Ω → ℝ := fun ω ↦ max 0 (stoppedValue M σ ω / stoppedValue Z σ ω)
  have hη₀ (ω : Ω) : 0 ≤ η ω := le_max_left _ _
  have hηm {L : ℝ≥0 → Ω → ℝ} (ha : StronglyAdapted 𝓕 L) (hc : ∀ ω, IsCadlag (L · ω)) :
      StronglyMeasurable[hσ.measurableSpace] (stoppedValue L σ) :=
    stronglyMeasurable_stoppedValue
      (ha.isStronglyProgressive_of_rightContinuous fun ω ↦ (hc ω).isRightContinuous)
      (fun ω ↦ (hc ω).isRightContinuous) hσ
  have hη : StronglyMeasurable[hσ.measurableSpace] η :=
    (measurable_const.max ((hηm hM.adapted hM.cadlag).measurable.div
      (hηm hZ.adapted hZ.cadlag).measurable)).stronglyMeasurable
  let C := clockAtom σ η
  let hC := isCadlagIncreasing_clockAtom hσ hσ₀ hη hη₀
  let V := stoppedProcess M σ + C * (Z - stoppedProcess Z σ)
  have hMa := stronglyAdapted_stoppedProcess hM.adapted
    (fun ω ↦ (hM.cadlag ω).isRightContinuous) hσ
  have hVa : StronglyAdapted 𝓕 V := hMa.add (hC.adapted.mul (hZ.adapted.sub
    (stronglyAdapted_stoppedProcess hZ.adapted (fun ω ↦ (hZ.cadlag ω).isRightContinuous) hσ)))
  have hVc (ω : Ω) : IsCadlag (V · ω) := ((hM.cadlag ω).stoppedProcess σ).add
    ((hC.cadlag ω).mul ((hZ.cadlag ω).sub ((hZ.cadlag ω).stoppedProcess σ)))
  have hVM := isLocalMartingale_add
    (isLocalMartingale_stoppedProcess hM.isLocalMartingale (hM.adapted 0) hσ)
    (isLocalMartingale_clockAtom_mul_sub_stoppedProcess hZ.localMartingale hZ.adapted hZ.cadlag
      hσ hσ₀ hσT hη hη₀)
  have hbefore (ω : Ω) (t : ℝ≥0) (ht : (t : WithTop ℝ≥0) ≤ σ ω) : V t ω = M t ω := by
    simp only [V, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, stoppedProcess_eq_of_le ht, sub_self,
      mul_zero, add_zero]
  have hafter : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, σ ω ≤ t → V t ω = η ω * Z t ω := by
    filter_upwards [hQ.ac'.ae_le hM.ae_forall_pos, hZ.pos] with ω hmp hzp t ht
    have hm : 0 < stoppedValue M σ ω := (hmp _).1
    have hz : 0 < stoppedValue Z σ ω := hzp _
    simp only [V, C, clockAtom, ite_eq_left ht, Pi.add_apply, Pi.mul_apply, Pi.sub_apply,
      stoppedProcess_eq_of_ge ht]
    have h := div_mul_cancel₀ (stoppedValue M σ ω) hz.ne'
    change stoppedValue M σ ω + η ω * (Z t ω - stoppedValue Z σ ω) = _
    dsimp only [η]
    rw [max_eq_right (div_pos hm hz).le]
    linarith only [h]
  have hpos : ∀ᵐ ω ∂P, ∀ t, 0 < V t ω := by
    filter_upwards [hQ.ac'.ae_le hM.ae_forall_pos, hZ.pos, hafter] with ω hmp hzp hae t
    rcases le_total (t : WithTop ℝ≥0) (σ ω) with ht | ht
    · rw [hbefore ω t ht]
      exact (hmp t).1
    · rw [hae t ht]
      exact mul_pos ((div_pos (hmp _).1 (hzp _)).trans_le (le_max_right 0 _)) (hzp t)
  refine ⟨V, ⟨hVa, hVc, hpos, hM₀.mono (fun ω h ↦ (hbefore ω 0 zero_le).trans h), hVM, ?_⟩,
    .of_forall hbefore⟩
  intro x Y hY
  obtain ⟨H, hH⟩ := hY.exists_integrand
  let W : ℝ≥0 → Ω → ℝ := fun t ω ↦ x + Y (min t T) ω
  have hWa : StronglyAdapted 𝓕 W := fun t ↦ stronglyMeasurable_const.add
    ((hH.adapted _).mono (𝓕.mono (min_le_left t T)))
  have hWc (ω : Ω) : IsCadlag (W · ω) := IsCadlag.const.add
    ((hH.cadlag ω).comp_of_monotone_of_continuous (fun _ _ h ↦ min_le_min_right T h)
      (continuous_id.min continuous_const))
  have hWY : IsLocalMartingale (W * fun t ↦ Z (min t T)) 𝓕 P := hZ.wealth x Y hY
  have hWQ : IsLocalMartingale (stoppedProcess W σ) 𝓕 Q := by
    have hJ := (isVectorIntegral_stoppedProcess_iff hH.integrator hH.predictable hσ).2
      (hH.stoppedProcess hσ)
    have hJQ := (isVectorIntegral_iff_of_absolutelyContinuous hQ.ac hQ.ac').2 hJ
    have hle : ∀ᵐ ω ∂Q, ∀ t, -x ≤ stoppedProcess Y σ t ω := by
      filter_upwards [hQ.ac.ae_le hY.le] with ω hω t
      exact hω _ (WithTop.untopA_le ((min_le_right _ _).trans (hσT ω)))
    have hL := hJQ.isLocalMartingale_of_le hS fun _ ↦
      ⟨fun _ ↦ -x, integrable_const _, hle.mono fun _ h t _ ↦ h t⟩
    convert isLocalMartingale_add
      (isLocalMartingale_const (ξ := fun _ ↦ x) stronglyMeasurable_const) hL using 1
    ext t ω
    simp only [stoppedProcess, W, min_eq_left
      (WithTop.untopA_le ((min_le_right _ _).trans (hσT ω)))]
  have hWs := stronglyAdapted_stoppedProcess hWa (fun ω ↦ (hWc ω).isRightContinuous) hσ
  have hpre := (hM.isLocalMartingale_iff hQ.ac hQ.ac' hWs
    (fun ω ↦ (hWc ω).stoppedProcess σ)).1 hWQ
  have hpre' := isLocalMartingale_stoppedProcess hpre ((hWs 0).mul (hM.adapted 0)) hσ
  have hZa : StronglyAdapted 𝓕 (fun t ↦ Z (min t T)) := fun t ↦
    (hZ.adapted _).mono (𝓕.mono (min_le_left t T))
  have hZc (ω : Ω) : IsCadlag (fun t ↦ Z (min t T) ω) :=
    (hZ.cadlag ω).comp_of_monotone_of_continuous (fun _ _ h ↦ min_le_min_right T h)
      (continuous_id.min continuous_const)
  have hpost := isLocalMartingale_clockAtom_mul_sub_stoppedProcess hWY (hWa.mul hZa)
    (fun ω ↦ (hWc ω).mul (hZc ω)) hσ hσ₀ hσT hη hη₀
  refine isLocalMartingale_congr_ae (isLocalMartingale_add hpre' hpost)
    (fun t ↦ (hWa t).mul ((hVa _).mono (𝓕.mono (min_le_left t T))))
    (fun ω ↦ (hWc ω).mul ((hVc ω).comp_of_monotone_of_continuous
      (fun _ _ h ↦ min_le_min_right T h) (continuous_id.min continuous_const))) ?_
  filter_upwards [hafter] with ω hv t
  let u : ℝ≥0 := (min (t : WithTop ℝ≥0) (σ ω)).untopA
  have huσ : (u : WithTop ℝ≥0) ≤ σ ω := by
    rw [show (u : WithTop ℝ≥0) = min (t : WithTop ℝ≥0) (σ ω) from coe_untopA_min _ _]
    exact min_le_right _ _
  have huT : u ≤ T := WithTop.coe_le_coe.1 (huσ.trans (hσT ω))
  have hratio (ht : σ ω ≤ t) : M u ω = η ω * Z u ω := by
    have hu : (u : WithTop ℝ≥0) = σ ω := (coe_untopA_min _ _).trans (min_eq_right ht)
    exact (hbefore ω u hu.le).symm.trans (hv u hu.ge)
  change stoppedProcess W σ u ω * M u ω + C t ω *
    (W t ω * Z (min t T) ω - W u ω * Z (min u T) ω) = W t ω * V (min t T) ω
  rw [stoppedProcess_eq_of_le huσ, min_eq_left huT]
  rcases le_total (t : WithTop ℝ≥0) (σ ω) with ht | ht
  · have htT : t ≤ T := WithTop.coe_le_coe.1 (ht.trans (hσT ω))
    simp only [min_eq_left htT, hbefore ω t ht, u, min_eq_left ht, WithTop.untopA_coe, sub_self,
      mul_zero, add_zero]
  · rw [hv _ (by rw [WithTop.coe_min]; exact le_min ht (hσT ω)),
      show C t ω = η ω from ite_eq_left ht, hratio ht]
    ring

/-- Stopping an increasing withdrawal process keeps the payment at the stop and cancels only
later payments. -/
theorem IsCadlagIncreasing.stoppedProcess {A : ℝ≥0 → Ω → ℝ}
    (hA : IsCadlagIncreasing 𝓕 A) (hσ : IsStoppingTime 𝓕 σ) :
    IsCadlagIncreasing 𝓕 (MeasureTheory.stoppedProcess A σ) := by
  have h := hA.isCadlagFiniteVariation.stoppedProcess hσ
  exact ⟨h.adapted, fun ω ↦ (h.cadlag ω).isRightContinuous, h.zero,
    fun ω ↦ (hA.mono ω).comp (monotone_untopA_min _)⟩

/-- A stopped clock has precisely the original path measure up to the smaller of the observation
time and the stop. In particular, a jump at the stop is included. -/
theorem IsCadlagIncreasing.pathMeasure_stoppedProcess {A : ℝ≥0 → Ω → ℝ}
    (hA : IsCadlagIncreasing 𝓕 A) (hσ : IsStoppingTime 𝓕 σ) (t : ℝ≥0) (ω : Ω) :
    (hA.stoppedProcess hσ).pathMeasure t ω =
      hA.pathMeasure (min (t : WithTop ℝ≥0) (σ ω)).untopA ω := by
  refine Measure.ext_of_Iic _ _ fun s ↦ ?_
  rw [IsCadlagIncreasing.pathMeasure_Iic, hA.pathMeasure_Iic]
  have he : (min ((min s t : ℝ≥0) : WithTop ℝ≥0) (σ ω)).untopA =
      min s (min (t : WithTop ℝ≥0) (σ ω)).untopA := by
    apply WithTop.coe_injective
    simp only [coe_untopA_min, WithTop.coe_min, min_assoc]
  rw [MeasureTheory.stoppedProcess, he]

/-- A bounded stop at which the reference is a true martingale yields an equivalent law
with the stopped reference as its density process. -/
theorem IsClockDeflator.exists_isDensityProcess_stopped [IsProbabilityMeasure P]
    (hZ : IsClockDeflator 𝓕 P S T Z) (hσT : ∀ ω, σ ω ≤ T)
    (hL : Martingale (stoppedProcess Z σ) 𝓕 P) :
    ∃ Q, IsEquivProbMeasure P Q ∧ IsDensityProcess 𝓕 P Q (stoppedProcess Z σ) := by
  refine exists_isDensityProcess_of_martingale_frozen hL
    (fun ω ↦ (hZ.cadlag ω).stoppedProcess σ)
    (hZ.pos.mono fun ω hw t ↦ hw _)
    (hZ.one.mono fun ω hw ↦
      (stoppedProcess_eq_of_le (show (0 : WithTop ℝ≥0) ≤ σ ω from zero_le)).trans hw)
    (T := T) ?_
  intro t ht
  funext ω
  have hσt := (hσT ω).trans (WithTop.coe_le_coe.2 ht)
  simp only [stoppedProcess, min_eq_right (hσT ω), min_eq_right hσt]

/-- Stopping a deflator at a bounded time at which it is a true martingale yields an equivalent
separating law for the stopped market. The original market need not admit a separating law, and
the prices need not have continuous paths. -/
theorem IsClockDeflator.exists_separatingLaw_stoppedProcess [IsProbabilityMeasure P]
    [𝓕.IsComplete P] (hZ : IsClockDeflator 𝓕 P S T Z) (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (hσ : IsStoppingTime 𝓕 σ) (hσT : ∀ ω, σ ω ≤ T)
    (hL : Martingale (stoppedProcess Z σ) 𝓕 P) :
    (Payoff.separatingLaws P
      (admissibleGains 𝓕 P (fun i ↦ stoppedProcess (S i) σ) T)).Nonempty := by
  let L := stoppedProcess Z σ
  obtain ⟨Q, hQ, hD⟩ := hZ.exists_isDensityProcess_stopped hσT hL
  have := hQ.isProb
  refine ⟨Q, hQ, ?_⟩
  rintro _ ⟨a, Y, ⟨⟨H, hY⟩, hYle⟩, rfl⟩
  have hY' := (isVectorIntegral_stoppedProcess_iff hS hY.predictable hσ).1 hY
  have hYY : ∀ᵐ ω ∂P, ∀ t, stoppedProcess Y σ t ω = Y t ω := by
    have e : (fun i ↦ cutIoc σ (cutIoc σ (H i))) = fun i ↦ cutIoc σ (H i) :=
      funext fun i ↦ cutIoc_congr fun ω t ht hs ↦ cutIoc_of_le ht hs
    exact (e ▸ hY'.stoppedProcess hσ).ae_eq hY'
  let W : ℝ≥0 → Ω → ℝ := fun t ω ↦ a + Y (min t T) ω
  have hWa : StronglyAdapted 𝓕 W := fun t ↦ stronglyMeasurable_const.add
    ((hY.adapted _).mono (𝓕.mono (min_le_left t T)))
  have hWc (ω : Ω) : IsCadlag (W · ω) := IsCadlag.const.add
    ((hY.cadlag ω).comp_of_monotone_of_continuous (fun _ _ h ↦ min_le_min_right T h)
      (continuous_id.min continuous_const))
  have hWs := stronglyAdapted_stoppedProcess hWa (fun ω ↦ (hWc ω).isRightContinuous) hσ
  have hWM : IsLocalMartingale (stoppedProcess W σ * L) 𝓕 P := by
    let U : ℝ≥0 → Ω → ℝ := W * fun t ↦ Z (min t T)
    have hU : IsLocalMartingale U 𝓕 P := hZ.wealth a Y ⟨⟨_, hY'⟩, hYle⟩
    convert isLocalMartingale_stoppedProcess hU
      ((hWa 0).mul (by simpa only [zero_min] using hZ.adapted 0)) hσ using 1
    ext t ω
    have ht : (min (t : WithTop ℝ≥0) (σ ω)).untopA ≤ T :=
      WithTop.untopA_le ((min_le_right _ _).trans (hσT ω))
    simp only [stoppedProcess, U, L, Pi.mul_apply, min_eq_left ht]
  have hWMQ := hD.isLocalMartingale_of_mul hQ.ac hWs (fun ω ↦ (hWc ω).stoppedProcess σ) hWM
  have hYQ : IsLocalMartingale Y 𝓕 Q := by
    refine isLocalMartingale_congr_ae
      (isLocalMartingale_sub hWMQ
        (isLocalMartingale_const (ξ := fun _ ↦ a) stronglyMeasurable_const))
      hY.adapted hY.cadlag ?_
    filter_upwards [hQ.ac.ae_le hYY] with ω he t
    have ht : (min (t : WithTop ℝ≥0) (σ ω)).untopA ≤ T :=
      WithTop.untopA_le ((min_le_right _ _).trans (hσT ω))
    simpa only [Pi.sub_apply, stoppedProcess, W, min_eq_left ht, add_sub_cancel_left] using he t
  have hV := supermartingale_of_isLocalMartingale_of_le hYQ hY.adapted
    (hQ.ac.ae_le hY.zero_ae_eq) (b := -a) (by
      filter_upwards [hQ.ac.ae_le hYY, hQ.ac.ae_le hYle] with ω he hb t
      rw [← he t]
      exact hb _ (WithTop.untopA_le ((min_le_right _ _).trans (hσT ω))))
  have hmean := hV.setIntegral_le (zero_le : 0 ≤ T) MeasurableSet.univ
  rw [setIntegral_univ, setIntegral_univ, integral_congr_ae (hQ.ac.ae_le hY.zero_ae_eq)] at hmean
  exact ⟨hV.integrable T, by simpa using hmean⟩

private theorem density_initial_eq_one [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hM : IsDensityProcess 𝓕 P Q M)
    (h₀ : ∀ f : Ω → ℝ, StronglyMeasurable[𝓕 0] f → ∃ a : ℝ, f =ᵐ[P] fun _ ↦ a) :
    M 0 =ᵐ[P] fun _ ↦ 1 := by
  obtain ⟨a, ha⟩ := h₀ (M 0) (hM.adapted 0)
  have h := hM.setIntegral_eq (t := 0) (f := fun _ ↦ 1) stronglyMeasurable_const
    MeasurableSet.univ
  rw [setIntegral_univ, setIntegral_univ] at h
  simp only [one_mul, integral_congr_ae ha, integral_const, probReal_univ, one_smul] at h
  exact ha.trans (.of_forall fun _ ↦ h.symm)

/-- A finite expected density-weighted withdrawal budget implies integrability of the cumulative
withdrawals under the new law. Truncation caps the cumulative amount, including at a jump. -/
theorem IsDensityProcess.integrable_of_lintegral_pathMeasure_lt_top [IsFiniteMeasure P]
    [IsFiniteMeasure Q] [𝓕.IsComplete P] {A : ℝ≥0 → Ω → ℝ}
    (hM : IsDensityProcess 𝓕 P Q M) (hA : IsCadlagIncreasing 𝓕 A)
    (hb : (∫⁻ ω, ∫⁻ s, ENNReal.ofReal (M s ω) ∂hA.pathMeasure T ω ∂P) < ∞) :
    Integrable (A T) Q := by
  let C (n : ℕ) (t : ℝ≥0) (ω : Ω) := min (A t ω) (n : ℝ)
  let R (n : ℕ) (t : ℝ≥0) (ω : Ω) := max 0 (A t ω - (n : ℝ))
  have hC (n : ℕ) : IsCadlagIncreasing 𝓕 (C n) :=
    ⟨fun t ↦ ((hA.adapted t).measurable.min measurable_const).stronglyMeasurable,
      fun ω t ↦ (hA.rightContinuous ω t).min continuousWithinAt_const,
      fun ω ↦ (min_eq_left ((hA.zero ω).trans_le n.cast_nonneg)).trans (hA.zero ω),
      fun ω _ _ h ↦ min_le_min_right _ (hA.mono ω h)⟩
  have hR (n : ℕ) : IsCadlagIncreasing 𝓕 (R n) :=
    ⟨fun t ↦ (measurable_const.max ((hA.adapted t).measurable.sub
      measurable_const)).stronglyMeasurable,
      fun ω t ↦ continuousWithinAt_const.max ((hA.rightContinuous ω t).sub
        continuousWithinAt_const),
      fun ω ↦ max_eq_left (sub_nonpos.2 ((hA.zero ω).trans_le n.cast_nonneg)),
      fun ω _ _ h ↦ max_le_max_left _ (sub_le_sub_right (hA.mono ω h) _)⟩
  have hμ (n : ℕ) (ω : Ω) : (hC n).pathMeasure T ω ≤ hA.pathMeasure T ω := by
    have he : hA.pathMeasure T ω = ((hC n).add (hR n)).pathMeasure T ω :=
      hA.pathMeasure_congr T _ fun s _ ↦ by
        change A s ω = min (A s ω) (n : ℝ) + max 0 (A s ω - n)
        rcases le_total (A s ω) (n : ℝ) with h | h
        · rw [min_eq_left h, max_eq_left (sub_nonpos.2 h), add_zero]
        · rw [min_eq_right h, max_eq_right (sub_nonneg.2 h)]
          ring
    rw [he, (hC n).pathMeasure_add (hR n)]
    exact Measure.le_add_right le_rfl
  have hCn (n : ℕ) : Integrable (C n T) Q :=
    (hC n).integrable_of_le (.of_forall fun _ ↦ min_le_right _ (n : ℝ))
  let F (n : ℕ) (ω : Ω) := ENNReal.ofReal (C n T ω)
  have hF : Monotone F := fun _ _ h ω ↦
    ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.2 h))
  have hsup (ω : Ω) : (⨆ n, F n ω) = ENNReal.ofReal (A T ω) := by
    obtain ⟨n, hn⟩ := exists_nat_ge (A T ω)
    have he : F n ω = ENNReal.ofReal (A T ω) := congrArg ENNReal.ofReal (min_eq_left hn)
    exact le_antisymm (iSup_le fun _ ↦ ENNReal.ofReal_le_ofReal (min_le_left _ _))
      (he.symm.le.trans (le_iSup (fun n ↦ F n ω) n))
  have hf : (∫⁻ ω, ENNReal.ofReal (A T ω) ∂Q) < ∞ := calc
    _ = ∫⁻ ω, ⨆ n, F n ω ∂Q := lintegral_congr fun ω ↦ (hsup ω).symm
    _ = ⨆ n, ∫⁻ ω, F n ω ∂Q :=
      lintegral_iSup (fun n ↦ ((hC n).measurable T).ennreal_ofReal) hF
    _ ≤ ∫⁻ ω, ∫⁻ s, ENNReal.ofReal (M s ω) ∂hA.pathMeasure T ω ∂P :=
      iSup_le fun n ↦ calc
        _ = ∫⁻ ω, ∫⁻ s, ENNReal.ofReal (M s ω) ∂(hC n).pathMeasure T ω ∂P :=
          (hM.lintegral_pathMeasure_eq (hC n) (hCn n)).symm
        _ ≤ _ := lintegral_mono fun ω ↦ lintegral_mono' (hμ n ω) le_rfl
    _ < ∞ := hb
  exact (integrable_toReal_of_lintegral_ne_top (hA.measurable T).aemeasurable.ennreal_ofReal
    hf.ne).congr (.of_forall fun ω ↦ ENNReal.toReal_ofReal (hA.nonneg T ω))

private theorem isLocallyBounded_stoppedProcess_of_zero (hX₀ : ∀ ω, X 0 ω = 0)
    (hX : IsLocallyBounded 𝓕 P (uncurry X)) :
    IsLocallyBounded 𝓕 P (uncurry (stoppedProcess X σ)) := by
  obtain ⟨ρ, c, hρ, hc⟩ := hX
  refine ⟨ρ, fun n ↦ max 0 (c n), hρ, fun n ω t _ ht ↦ ?_⟩
  let u := (min (t : WithTop ℝ≥0) (σ ω)).untopA
  change |X u ω| ≤ max 0 (c n)
  rcases eq_zero_or_pos u with h | h
  · rw [h, hX₀, abs_zero]
    exact le_max_left _ _
  · exact (hc n ω u h ((coe_untopA_min _ _).trans_le ((min_le_left _ _).trans ht))).trans
      (le_max_right _ _)

/-- In a locally bounded market, every separating law of the stopped prices has a density
which extends to a deflator of the original market and agrees through the stop. -/
theorem IsClockDeflator.exists_splice_for_separatingLaw [IsProbabilityMeasure P]
    [𝓕.IsComplete P] [𝓕.IsRightContinuous]
    (hZ : IsClockDeflator 𝓕 P S T Z) (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (hb : ∀ i, IsLocallyBounded 𝓕 P (uncurry fun t ω ↦ S i t ω - S i 0 ω))
    (hσ : IsStoppingTime 𝓕 σ) (hσ₀ : ∀ ω, 0 < σ ω) (hσT : ∀ ω, σ ω ≤ T)
    (h₀ : ∀ f : Ω → ℝ, StronglyMeasurable[𝓕 0] f → ∃ a : ℝ, f =ᵐ[P] fun _ ↦ a)
    (hQ : Q ∈ Payoff.separatingLaws P (admissibleGains 𝓕 P (fun i ↦ stoppedProcess (S i) σ) T)) :
    ∃ M V, IsDensityProcess 𝓕 P Q M ∧ IsClockDeflator 𝓕 P S T V ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ σ ω → V t ω = M t ω := by
  let U (i : ι) := stoppedProcess (S i) σ
  let hU (i : ι) := (hS i).stoppedProcess hσ
  have hUb (i : ι) : IsLocallyBounded 𝓕 P (uncurry fun t ω ↦ U i t ω - U i 0 ω) := by
    have he : (fun t ω ↦ U i t ω - U i 0 ω) =
        stoppedProcess (fun t ω ↦ S i t ω - S i 0 ω) σ := by
      funext t ω
      simp only [U, stoppedProcess_eq_of_le (show (0 : WithTop ℝ≥0) ≤ σ ω from zero_le)]
      rfl
    rw [he]
    exact isLocallyBounded_stoppedProcess_of_zero (fun ω ↦ sub_self _) (hb i)
  have := hQ.1.isProb
  have : 𝓕.IsComplete Q := .of_absolutelyContinuous hQ.1.ac'
  have hQi := (separatingLaws_admissibleGains hU hUb) ▸ hQ
  have hQm (i : ι) : IsLocalMartingale (U i) 𝓕 Q := by
    have e (t : ℝ≥0) (ω : Ω) : U i (min t T) ω = U i t ω := by
      simp only [U, stoppedProcess, WithTop.coe_min, min_assoc, min_eq_right (hσT ω)]
    have hm : IsLocalMartingale (fun t ω ↦ U i (min t T) ω - U i 0 ω) 𝓕 Q := hQi.2 i
    simpa only [e, sub_add_cancel] using isLocalMartingale_add hm
      (isLocalMartingale_const (ξ := U i 0) ((hU i).adapted 0))
  obtain ⟨M, hM⟩ := exists_isDensityProcess (𝓕 := 𝓕) hQ.1.ac
  obtain ⟨V, hV, he⟩ := hZ.exists_splice hσ hσ₀ hσT hQ.1 hM
    (density_initial_eq_one hM h₀) fun i ↦
      isSigmaMartingale_of_isLocalMartingale (hQm i) (hU i).adapted (hU i).cadlag
  exact ⟨M, V, hM, hV, he⟩

/-- Localizing a true density supplies an equivalent sigma-martingale law for the stopped prices,
including when their gains are not locally bounded. -/
theorem IsClockDeflator.exists_sigmaMartingaleLaw_stoppedProcess [IsProbabilityMeasure P]
    [𝓕.IsComplete P] [𝓕.IsRightContinuous]
    (hZ : IsClockDeflator 𝓕 P S T Z) (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (hσ : IsStoppingTime 𝓕 σ) (hσT : ∀ ω, σ ω ≤ T)
    (hL : Martingale (stoppedProcess Z σ) 𝓕 P) :
    (sigmaMartingaleLaws 𝓕 P fun i t ↦ stoppedProcess (S i) σ (min t T)).Nonempty := by
  obtain ⟨Q, hQ⟩ := hZ.exists_separatingLaw_stoppedProcess hS hσ hσT hL
  obtain ⟨_, _, _, _, hR⟩ := exists_mem_sigmaMartingaleLaws_near
    (fun i ↦ (hS i).stoppedProcess hσ) hQ (zero_lt_one : (0 : ℝ) < 1)
  exact ⟨_, hR⟩

/-- Every equivalent sigma-martingale law of the market stopped at a bounded time has a density
that extends to an original-market local martingale deflator. -/
theorem IsClockDeflator.exists_splice_for_sigmaMartingaleLaw [IsProbabilityMeasure P]
    [𝓕.IsComplete P] [𝓕.IsRightContinuous]
    (hZ : IsClockDeflator 𝓕 P S T Z) (hσ : IsStoppingTime 𝓕 σ) (hσ₀ : ∀ ω, 0 < σ ω)
    (hσT : ∀ ω, σ ω ≤ T)
    (h₀ : ∀ f : Ω → ℝ, StronglyMeasurable[𝓕 0] f → ∃ a : ℝ, f =ᵐ[P] fun _ ↦ a)
    (hQ : Q ∈ sigmaMartingaleLaws 𝓕 P fun i t ↦ stoppedProcess (S i) σ (min t T)) :
    ∃ M V, IsDensityProcess 𝓕 P Q M ∧ IsClockDeflator 𝓕 P S T V ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ σ ω → V t ω = M t ω := by
  have := hQ.1.isProb
  obtain ⟨M, hM⟩ := exists_isDensityProcess (𝓕 := 𝓕) hQ.1.ac
  obtain ⟨V, hV, he⟩ := hZ.exists_splice hσ hσ₀ hσT hQ.1 hM
    (density_initial_eq_one hM h₀) fun i ↦ by
      have e : (fun t ↦ stoppedProcess (S i) σ (min t T)) = stoppedProcess (S i) σ := by
        funext t ω
        simp only [stoppedProcess, WithTop.coe_min, min_assoc, min_eq_right (hσT ω)]
      exact e ▸ hQ.2 i
  exact ⟨M, V, hM, hV, he⟩

/-- A terminal sigma-martingale-law budget is sufficient to finance the increasing stream.
The existing sigma superhedge at the horizon also covers the cumulative payments at every date. -/
theorem financesConsumption_iff_sigmaMartingaleLaws [IsProbabilityMeasure P] [𝓕.IsComplete P]
    {A : ℝ≥0 → Ω → ℝ} {x : ℝ} (hA : IsCadlagIncreasing 𝓕 A)
    (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (hne : (sigmaMartingaleLaws 𝓕 P fun i t ↦ S i (min t T)).Nonempty) :
    FinancesConsumption 𝓕 P S T x A ↔
      ∀ Q ∈ sigmaMartingaleLaws 𝓕 P (fun i t ↦ S i (min t T)),
        Integrable (A T) Q ∧ ∫ ω, A T ω ∂Q ≤ x := by
  have hsep := hne.mono (sigmaMartingaleLaws_subset_separatingLaws (T := T) hS)
  rw [financesConsumption_iff_separatingLaws hA hS hsep,
    ← exists_le_add_admissibleGain_iff_separatingLaws hS hsep
      (hA.measurable T).aestronglyMeasurable (.of_forall (hA.nonneg T)) x]
  exact exists_le_add_admissibleGain_iff_sigmaMartingaleLaws hS hne
    (hA.measurable T).aestronglyMeasurable (.of_forall (hA.nonneg T)) x

/-- A full-horizon budget against all local martingale deflators finances cumulative withdrawals
through `σ`, where the given deflator stops to a true martingale. The resulting strategy is a
canonical vector integral against the original assets. -/
theorem IsClockDeflator.financesConsumption_stoppedProcess [IsProbabilityMeasure P]
    [𝓕.IsComplete P] [𝓕.IsRightContinuous] {A : ℝ≥0 → Ω → ℝ} {x : ℝ}
    (hZ : IsClockDeflator 𝓕 P S T Z) (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (hσ : IsStoppingTime 𝓕 σ) (hσ₀ : ∀ ω, 0 < σ ω) (hσT : ∀ ω, σ ω ≤ T)
    (hL : Martingale (stoppedProcess Z σ) 𝓕 P)
    (h₀ : ∀ f : Ω → ℝ, StronglyMeasurable[𝓕 0] f → ∃ a : ℝ, f =ᵐ[P] fun _ ↦ a)
    (hA : IsCadlagIncreasing 𝓕 A) (hx : 0 ≤ x)
    (hbudget : ∀ V, IsClockDeflator 𝓕 P S T V →
      ∫⁻ ω, ∫⁻ s, ENNReal.ofReal (V s ω) ∂hA.pathMeasure T ω ∂P ≤ ENNReal.ofReal x) :
    FinancesConsumption 𝓕 P S T x (stoppedProcess A σ) := by
  let hU (i : ι) := (hS i).stoppedProcess hσ
  let hB := hA.stoppedProcess hσ
  have hne := hZ.exists_sigmaMartingaleLaw_stoppedProcess hS hσ hσT hL
  obtain ⟨H, Y, hY, hYle⟩ := (financesConsumption_iff_sigmaMartingaleLaws hB hU hne).2 (by
    intro Q hQ
    have := hQ.1.isProb
    obtain ⟨M, V, hM, hV, he⟩ := hZ.exists_splice_for_sigmaMartingaleLaw hσ hσ₀ hσT h₀ hQ
    have hle : (∫⁻ ω, ∫⁻ s, ENNReal.ofReal (M s ω) ∂hB.pathMeasure T ω ∂P) ≤
        ENNReal.ofReal x := calc
      _ = ∫⁻ ω, ∫⁻ s, ENNReal.ofReal (V s ω) ∂hB.pathMeasure T ω ∂P := by
        refine lintegral_congr_ae (he.mono fun ω hω ↦ ?_)
        change (∫⁻ s, ENNReal.ofReal (M s ω) ∂(hA.stoppedProcess hσ).pathMeasure T ω)
          = ∫⁻ s, ENNReal.ofReal (V s ω) ∂(hA.stoppedProcess hσ).pathMeasure T ω
        rw [hA.pathMeasure_stoppedProcess hσ]
        refine lintegral_congr_ae ((hA.ae_mem_Ioc_pathMeasure _ ω).mono fun s hs ↦ ?_)
        exact congrArg ENNReal.ofReal (hω s ((WithTop.coe_le_coe.2 hs.2).trans
          ((coe_untopA_min _ _).trans_le (min_le_right _ _)))).symm
      _ ≤ ∫⁻ ω, ∫⁻ s, ENNReal.ofReal (V s ω) ∂hA.pathMeasure T ω ∂P := by
        refine lintegral_mono fun ω ↦ ?_
        change (∫⁻ s, ENNReal.ofReal (V s ω) ∂(hA.stoppedProcess hσ).pathMeasure T ω)
          ≤ ∫⁻ s, ENNReal.ofReal (V s ω) ∂hA.pathMeasure T ω
        rw [hA.pathMeasure_stoppedProcess hσ]
        exact lintegral_mono' (hA.pathMeasure_mono (WithTop.untopA_le (min_le_left _ _)) ω) le_rfl
      _ ≤ _ := hbudget V hV
    have hi := hM.integrable_of_lintegral_pathMeasure_lt_top hB
      (hle.trans_lt ENNReal.ofReal_lt_top)
    rw [hM.lintegral_pathMeasure_eq hB hi,
      ← ofReal_integral_eq_lintegral_ofReal hi (.of_forall (hB.nonneg T))] at hle
    exact ⟨hi, (ENNReal.ofReal_le_ofReal_iff hx).1 hle⟩)
  exact ⟨_, Y, (isVectorIntegral_stoppedProcess_iff hS hY.predictable hσ).1 hY, hYle⟩

/-- A càdlàg deflator admits positive bounded localization times, each with a canonical
strategy financing the stopped withdrawals and a true stopped martingale density. The times
reach `T` on each path eventually. -/
theorem IsClockDeflator.exists_localizing_financesConsumption [IsProbabilityMeasure P]
    [𝓕.IsComplete P] [𝓕.IsRightContinuous] {A : ℝ≥0 → Ω → ℝ} {x : ℝ}
    (hZ : IsClockDeflator 𝓕 P S T Z) (hT : 0 < T) (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (h₀ : ∀ f : Ω → ℝ, StronglyMeasurable[𝓕 0] f → ∃ a : ℝ, f =ᵐ[P] fun _ ↦ a)
    (hA : IsCadlagIncreasing 𝓕 A) (hx : 0 ≤ x)
    (hbudget : ∀ V, IsClockDeflator 𝓕 P S T V →
      ∫⁻ ω, ∫⁻ s, ENNReal.ofReal (V s ω) ∂hA.pathMeasure T ω ∂P ≤ ENNReal.ofReal x) :
    ∃ τ : ℕ → Ω → WithTop ℝ≥0, (∀ n, IsStoppingTime 𝓕 (τ n)) ∧
      (∀ n ω, 0 < τ n ω ∧ τ n ω ≤ T) ∧ (∀ ω, Monotone (τ · ω)) ∧
      (∀ ω, ∀ᶠ n in atTop, τ n ω = T) ∧
      (∀ n, Martingale (stoppedProcess Z (τ n)) 𝓕 P) ∧
      ∀ n, FinancesConsumption 𝓕 P S T x (stoppedProcess A (τ n)) := by
  obtain ⟨τ, hτ, hb, hm, hreach, hM⟩ :=
    hZ.localMartingale.exists_positive_stops_reaching_horizon hZ.adapted hZ.cadlag hT h₀
  exact ⟨τ, hτ, hb, hm, hreach, hM, fun n ↦ hZ.financesConsumption_stoppedProcess hS (hτ n)
    (fun ω ↦ (hb n ω).1) (fun ω ↦ (hb n ω).2) (hM n) h₀ hA hx hbudget⟩

/-- An almost-sure positive lower bound on the reference path up to the horizon follows
from lower bounds for the stopped true densities. In particular the left limits cannot hit zero. -/
theorem IsClockDeflator.ae_exists_pos_le_frozen_of_localizers [IsProbabilityMeasure P]
    (hZ : IsClockDeflator 𝓕 P S T Z) {τ : ℕ → Ω → WithTop ℝ≥0} (hb : ∀ n ω, τ n ω ≤ T)
    (hreach : ∀ ω, ∀ᶠ n in atTop, τ n ω = T)
    (hL : ∀ n, Martingale (stoppedProcess Z (τ n)) 𝓕 P) :
    ∀ᵐ ω ∂P, ∃ c > 0, ∀ t : ℝ≥0, c ≤ Z (min t T) ω := by
  have hbound (n : ℕ) : ∀ᵐ ω ∂P, ∃ c > 0, ∀ t, c ≤ stoppedProcess Z (τ n) t ω := by
    obtain ⟨Q, hQ, hD⟩ := hZ.exists_isDensityProcess_stopped (hb n) (hL n)
    have := hQ.isProb
    exact hQ.ac'.ae_le hD.ae_exists_pos_forall_le
  filter_upwards [ae_all_iff.2 hbound] with ω hω
  obtain ⟨n, hn⟩ := (hreach ω).exists
  obtain ⟨c, hc, hcl⟩ := hω n
  exact ⟨c, hc, fun t ↦ by
    simpa only [stoppedProcess, hn, ← WithTop.coe_min, WithTop.untopA_coe] using hcl t⟩

/-- The frozen reciprocal of a reference deflator is càdlàg without a continuous-path hypothesis,
provided the stopped densities reach the horizon. -/
theorem IsClockDeflator.ae_isCadlag_reciprocal_frozen_of_localizers [IsProbabilityMeasure P]
    (hZ : IsClockDeflator 𝓕 P S T Z) {τ : ℕ → Ω → WithTop ℝ≥0} (hb : ∀ n ω, τ n ω ≤ T)
    (hreach : ∀ ω, ∀ᶠ n in atTop, τ n ω = T)
    (hL : ∀ n, Martingale (stoppedProcess Z (τ n)) 𝓕 P) :
    ∀ᵐ ω ∂P, IsCadlag (fun t ↦ (Z (min t T) ω)⁻¹) := by
  filter_upwards [hZ.ae_exists_pos_le_frozen_of_localizers hb hreach hL] with ω hω
  obtain ⟨c, hc, hz⟩ := hω
  have hpath := (hZ.cadlag ω).comp_of_monotone_of_continuous
    (fun _ _ h ↦ min_le_min_right T h) (continuous_id.min continuous_const)
  have hφ : Continuous (fun p : ℝ≥0 × ℝ ↦ (max p.2 c)⁻¹) :=
    (continuous_snd.max continuous_const).inv₀ fun p ↦ (hc.trans_le (le_max_right p.2 c)).ne'
  exact (show (fun t ↦ (max (Z (min t T) ω) c)⁻¹) = fun t ↦ (Z (min t T) ω)⁻¹ from
    funext fun t ↦ congrArg Inv.inv (max_eq_left (hz t))) ▸
      (isCadlag_comp_prodMk hpath hφ).1

end MathFinLib
