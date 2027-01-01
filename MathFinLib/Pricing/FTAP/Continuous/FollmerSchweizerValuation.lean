/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.FTAP.Continuous.FollmerSchweizerBoundedEnergy
public import MathFinLib.Pricing.FTAP.Continuous.FollmerSchweizerPricingLaw
public import MathFinLib.Pricing.FTAP.Continuous.FollmerSchweizerUniqueness

/-!
# Valuing the bounded-energy Föllmer–Schweizer hedge

The exponential tilt makes the hedge a local martingale. To conclude valuation, control the
whole path: Doob's inequality bounds the martingale gains and residual, and the predictable
bracket inequality bounds the drift by the geometric mean of two self-brackets. The resulting
`L²(P)` bound and the `L²(P)` terminal density give an integrable bound under the tilted law.
The hedge stopped at maturity is then a true martingale under that law.

## Main results

* `IsPredictableBracket.exists_memLp_abs_le_of_terminal_cap`: an `L²` bound on all drift values.
* `IsFollmerSchweizerHedge.condExp_of_boundedEnergy`: any hedge has conditional-expectation value
  under the law with terminal density `exp (−L_T − ⟨L⟩_T / 2)`.
* `exists_follmerSchweizer_condExp_of_boundedEnergy`: existence with that value.
* `IsFollmerSchweizerHedge.ae_eq_of_boundedEnergy`: uniqueness of the capital, gains and residual.

## References

* [H. Föllmer and M. Schweizer, *Hedging of Contingent Claims*][FollmerSchweizer1991].

## Tags

Föllmer–Schweizer decomposition, minimal martingale measure, conditional valuation, MSC 91G20
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace MathFinLib

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous] {T K : ℝ≥0}
  {Y L B D : ℝ≥0 → Ω → ℝ}

/-- A cap on the risk bracket at maturity bounds the entire drift path by one maturity-measurable
square-integrable random variable. Only the martingale giving the other side of the bracket needs
to be square integrable. -/
theorem IsPredictableBracket.exists_memLp_abs_le_of_terminal_cap
    (hB : IsPredictableBracket F P Y L B) (hY : IsSquareIntegrable Y F P)
    (hY₀ : ∀ᵐ ω ∂P, Y 0 ω = 0) (hL : IsLocalMartingale L F P) (hLa : StronglyAdapted F L)
    (hLc : ∀ ω, IsCadlag (L · ω)) (hD : IsPredictableBracket F P L L D)
    (hcap : ∀ᵐ ω ∂P, D T ω ≤ K) :
    ∃ b : Ω → ℝ, StronglyMeasurable[F T] b ∧ MemLp b 2 P ∧
      ∀ᵐ ω ∂P, ∀ t ≤ T, |B t ω| ≤ b ω := by
  obtain ⟨A, hA⟩ := exists_isPredictableBracket hY.isLocallySquareIntegrable
    hY.martingale.stronglyAdapted hY.cadlag hY.isLocallySquareIntegrable
    hY.martingale.stronglyAdapted hY.cadlag
  have hYl : IsLocalMartingale Y F P := .of_prop ⟨hY.martingale, hY.cadlag⟩
  have hmono := hA.ae_monotone hYl hY.martingale.stronglyAdapted hY.cadlag
  have hDmono := hD.ae_monotone hL hLa hLc
  let b : Ω → ℝ := fun ω ↦ Real.sqrt ((K : ℝ) * A T ω)
  have hb : StronglyMeasurable[F T] b := Real.continuous_sqrt.comp_stronglyMeasurable
    ((hA.finiteVariation.adapted T).const_mul (K : ℝ))
  have hAT := hA.integrable_self_of_isSquareIntegrable hY hY₀ T
  have hb₂ : MemLp b 2 P := by
    refine (memLp_two_iff_integrable_sq (hb.mono (F.le T)).aestronglyMeasurable).2 ?_
    refine (hAT.const_mul (K : ℝ)).congr ?_
    filter_upwards [hmono] with ω hw
    have hnon : 0 ≤ A T ω := hA.finiteVariation.zero ω ▸ hw zero_le
    exact (Real.sq_sqrt (mul_nonneg K.coe_nonneg hnon)).symm
  refine ⟨b, hb, hb₂, ?_⟩
  filter_upwards [hB.ae_sq_increment_le hA hD hYl hY.martingale.stronglyAdapted hY.cadlag
    hL hLa hLc, hmono, hDmono, hcap] with ω hi ha hd hK t ht
  have hAt : 0 ≤ A t ω := hA.finiteVariation.zero ω ▸ ha zero_le
  have hDt : 0 ≤ D t ω := hD.finiteVariation.zero ω ▸ hd zero_le
  have h := hi 0 t
  simp only [hB.finiteVariation.zero, hA.finiteVariation.zero, hD.finiteVariation.zero,
    sub_zero] at h
  apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).1
  rw [sq_abs, Real.sq_sqrt (mul_nonneg K.coe_nonneg (hAt.trans (ha ht)))]
  exact h.trans ((mul_le_mul (ha ht) ((hd ht).trans hK) hDt (hAt.trans (ha ht))).trans_eq
    (mul_comm _ _))

variable {ι : Type*} [Fintype ι] {S C : ι → ℝ≥0 → Ω → ℝ} {ϑ : ι → ℝ≥0 × Ω → ℝ}

/-- A bounded-energy hedge has the conditional-expectation value under the exponential law of
the negative risk-price integral. The conclusion identifies the value at every date through
maturity, not just the initial capital. -/
theorem IsFollmerSchweizerHedge.condExp_of_boundedEnergy [IsProbabilityMeasure P]
    {ξ a : Ω → ℝ} {H : ι → ℝ≥0 × Ω → ℝ} {Y B N : ℝ≥0 → Ω → ℝ}
    (h : IsFollmerSchweizerHedge F P S C T ξ a H Y B N)
    (hRisk : IsVectorIntegral F P S ϑ L) (hS : ∀ i, IsLocallySquareIntegrable (S i) F P)
    (hL : IsLocallySquareIntegrable L F P) (hLc : ∀ ω, Continuous (L · ω)) (hL₀ : ∀ ω, L 0 ω = 0)
    (hD : IsLocalBracket F P L D) (hC : ∀ i, IsPredictableBracket F P (S i) L (C i))
    (hK : ∀ᵐ ω ∂P, D T ω ≤ K) :
    let Q := P.withDensity (fun ω ↦ ENNReal.ofReal (Real.exp (-L T ω - D T ω / 2)))
    IsEquivProbMeasure P Q ∧
      ∀ t ≤ T, (fun ω ↦ a ω + Y t ω + B t ω + N t ω) =ᵐ[Q] Q[ξ | F t] := by
  have hLl : IsLocalMartingale L F P := hL.mono fun _ hw ↦ ⟨hw.martingale, hw.cadlag⟩
  have hSl (i : ι) : IsLocalMartingale (S i) F P :=
    (hS i).mono fun _ hw ↦ ⟨hw.martingale, hw.cadlag⟩
  obtain ⟨Q, Z, hzt, hqz, hq, hz, hz₂, hchange⟩ := exists_boundedEnergyRiskLaw
    hLl hRisk.adapted hLc hL₀ hD hK
  let _ : IsProbabilityMeasure Q := hq.isProb
  have hd := ((isLocalBracket_iff_isPredictableBracket (hRisk.adapted 0)).1 hD).2
  have hy := h.squareIntegrable_gain
  have hn := h.squareIntegrable_residual
  have hyL : IsLocalMartingale Y F P := .of_prop ⟨hy.martingale, hy.cadlag⟩
  obtain ⟨B', hb⟩ := exists_isPredictableBracket hy.isLocallySquareIntegrable
    hy.martingale.stronglyAdapted hy.cadlag hL hRisk.adapted (fun ω ↦ (hLc ω).isCadlag)
  have hb' := IsPredictableBracket.isVectorIntegral hC hb hSl (fun i ↦ (hRisk.integrator i).adapted)
    (fun i ↦ (hRisk.integrator i).cadlag) hLl hRisk.adapted (fun ω ↦ (hLc ω).isCadlag)
    h.martingaleIntegral hyL
  have hbb := hb'.ae_eq h.driftIntegral
  have hgQ : IsLocalMartingale (fun t ↦ (Y + B) (min t T)) F Q := isLocalMartingale_congr_ae
    (hchange _ _ hyL hy.martingale.stronglyAdapted hy.cadlag hb)
    (fun t ↦ ((hy.martingale.stronglyAdapted.add h.driftIntegral.adapted) (min t T)).mono
      (F.mono (min_le_left t T)))
    (fun ω ↦ ((hy.cadlag ω).add (h.driftIntegral.cadlag ω)).comp_of_monotone_of_continuous
      (fun _ _ hst ↦ min_le_min_right T hst) (continuous_id.min continuous_const))
    (hq.ac.ae_le (hbb.mono fun ω hw t ↦ by simp only [Pi.add_apply, hw (min t T)]))
  have hnprod := hRisk.isLocalMartingale_mul hL hSl
    (fun i ↦ (hRisk.integrator i).adapted) (fun i ↦ (hRisk.integrator i).cadlag)
    hn.isLocallySquareIntegrable hn.martingale.stronglyAdapted hn.cadlag h.orthogonal
  have hnQ : IsLocalMartingale (fun t ↦ N (min t T)) F Q := by
    simpa only [add_zero] using hchange N 0 (.of_prop ⟨hn.martingale, hn.cadlag⟩)
      hn.martingale.stronglyAdapted hn.cadlag
      ((isPredictableBracket_zero_iff
        ((hn.martingale.stronglyAdapted 0).mul (hRisk.adapted 0))).2 hnprod)
  let V (t : ℝ≥0) (ω : Ω) := a ω + Y t ω + B t ω + N t ω
  have hva : StronglyAdapted F V := fun t ↦ (((h.adapted_capital.mono (F.mono zero_le)).add
    (hy.martingale.stronglyAdapted t)).add (h.driftIntegral.adapted t)).add
    (hn.martingale.stronglyAdapted t)
  obtain ⟨b, hbm, hb₂, hbpath⟩ := hb.exists_memLp_abs_le_of_terminal_cap hy
    h.martingaleIntegral.zero_ae_eq hLl hRisk.adapted (fun ω ↦ (hLc ω).isCadlag) hd hK
  let g : Ω → ℝ := fun ω ↦ |a ω| + (supUpTo T Y ω).toReal + b ω + (supUpTo T N ω).toReal
  have haAbs : StronglyMeasurable[F T] (fun ω ↦ |a ω|) := by
    simpa only [Real.norm_eq_abs] using (h.adapted_capital.mono (F.mono zero_le)).norm
  have hgm : StronglyMeasurable[F T] g := ((haAbs.add
    (measurable_supUpTo hy.martingale.stronglyAdapted (fun ω ↦ (hy.cadlag ω).isRightContinuous)
      T).ennreal_toReal.stronglyMeasurable).add hbm).add
    (measurable_supUpTo hn.martingale.stronglyAdapted (fun ω ↦ (hn.cadlag ω).isRightContinuous)
      T).ennreal_toReal.stronglyMeasurable
  have hg₂ : MemLp g 2 P := ((h.squareIntegrable_capital.abs.add
    (memLp_toReal_supUpTo_of_martingale hy.martingale hy.cadlag (hy.memLp_two T))).add hb₂).add
    (memLp_toReal_supUpTo_of_martingale hn.martingale hn.cadlag (hn.memLp_two T))
  have hgi : Integrable g Q := (hz.integrable_iff hgm).2 (hg₂.integrable_mul hz₂)
  have habs {X : ℝ≥0 → Ω → ℝ} (hc : ∀ ω, IsCadlag (X · ω)) (ω : Ω) (t : ℝ≥0) (ht : t ≤ T) :
      |X t ω| ≤ (supUpTo T X ω).toReal := by
    simpa only [Real.norm_eq_abs] using norm_le_toReal_supUpTo (hc ω) ht
  have hgv : ∀ᵐ ω ∂Q, ∀ t ≤ T, |V t ω| ≤ g ω := hq.ac.ae_le (by
    filter_upwards [hbpath, hbb] with ω hw he t ht
    calc
      _ ≤ |a ω| + |Y t ω| + |B t ω| + |N t ω| := by
        exact (abs_add_le _ _).trans (add_le_add
          ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
      _ ≤ _ := by
        rw [← he t]
        exact add_le_add (add_le_add (add_le_add le_rfl (habs hy.cadlag ω t ht)) (hw t ht))
          (habs hn.cadlag ω t ht))
  let U : ℝ≥0 → Ω → ℝ := fun t ↦ V (min t T)
  have hUa : StronglyAdapted F U := fun t ↦ (hva (min t T)).mono (F.mono (min_le_left t T))
  have hUQ : IsLocalMartingale U F Q := by
    simpa only [U, V, Pi.add_apply, add_assoc] using
      isLocalMartingale_add
        (isLocalMartingale_add (isLocalMartingale_const h.adapted_capital) hgQ) hnQ
  have heart : Martingale U F Q := Locally.martingale_of_dominated hUQ.left hUa fun _ ↦
    ⟨g, hgi, hgv.mono fun ω hw t _ ↦ by
      simpa only [U, Real.norm_eq_abs] using hw _ (min_le_right t T)⟩
  have hterminal : U T =ᵐ[Q] ξ := hq.ac.ae_le
    (h.terminal.mono fun ω hw ↦ by simpa only [U, V, min_self] using hw.symm)
  have heq : Q = P.withDensity (fun ω ↦ ENNReal.ofReal (Real.exp (-L T ω - D T ω / 2))) := by
    simpa only [hzt, min_self] using hqz
  dsimp only
  rw [← heq]
  refine ⟨hq, fun t ht ↦ ?_⟩
  simpa only [U, min_eq_left ht, V] using
    (heart.2 t T ht).symm.trans (condExp_congr_ae hterminal)

/-- There exists a bounded-energy hedge with the conditional-expectation value under the
normalized exponential law of the negative traded risk integral. -/
theorem exists_follmerSchweizer_condExp_of_boundedEnergy [IsProbabilityMeasure P]
    (hRisk : IsVectorIntegral F P S ϑ L) (hS : ∀ i, IsLocalMartingale (S i) F P)
    (hSc : ∀ i ω, Continuous (S i · ω))
    (hL : IsLocalMartingale L F P) (hLc : ∀ ω, Continuous (L · ω)) (hL₀ : ∀ ω, L 0 ω = 0)
    (hD : IsLocalBracket F P L D) (hC : ∀ i, IsPredictableBracket F P (S i) L (C i))
    (hK : ∀ᵐ ω ∂P, D T ω ≤ K) (ξ : Lp ℝ 2 P)
    (hξ : AEStronglyMeasurable[F T] (ξ : Ω → ℝ) P) :
    let Q := P.withDensity (fun ω ↦ ENNReal.ofReal (Real.exp (-L T ω - D T ω / 2)))
    IsEquivProbMeasure P Q ∧
      ∃ (a : Ω → ℝ) (H : ι → ℝ≥0 × Ω → ℝ) (Y B N : ℝ≥0 → Ω → ℝ),
        IsFollmerSchweizerHedge F P S C T (ξ : Ω → ℝ) a H Y B N ∧
          ∀ t ≤ T, (fun ω ↦ a ω + Y t ω + B t ω + N t ω) =ᵐ[Q] Q[⇑ξ | F t] := by
  have hd := ((isLocalBracket_iff_isPredictableBracket (hRisk.adapted 0)).1 hD).2
  have hSa (i : ι) := (hRisk.integrator i).adapted
  have hSs (i : ι) := isLocallySquareIntegrable_of_continuous (hS i) (hSa i) (hSc i)
  have hLs := isLocallySquareIntegrable_of_continuous hL hRisk.adapted hLc
  obtain ⟨a, H, Y, B, N, h⟩ := exists_follmerSchweizer_of_boundedEnergy
    hSs hSa (fun i ω ↦ (hSc i ω).isCadlag) hLs hRisk.adapted (fun ω ↦ (hLc ω).isCadlag)
    hd hD.toIsIncreasingProcess hC hK ξ hξ
  obtain ⟨he, hv⟩ := h.condExp_of_boundedEnergy hRisk hSs hLs hLc hL₀ hD hC hK
  exact ⟨he, a, H, Y, B, N, h, hv⟩

/-- Equality of the conditional-expectation value forces any two hedges for the same claim to
agree in their capital, traded gain and residual on the horizon. -/
theorem IsFollmerSchweizerHedge.ae_eq_of_boundedEnergy [IsProbabilityMeasure P]
    {ξ a a' : Ω → ℝ} {H H' : ι → ℝ≥0 × Ω → ℝ} {Y B N Y' B' N' : ℝ≥0 → Ω → ℝ}
    (h : IsFollmerSchweizerHedge F P S C T ξ a H Y B N)
    (h' : IsFollmerSchweizerHedge F P S C T ξ a' H' Y' B' N')
    (hRisk : IsVectorIntegral F P S ϑ L) (hS : ∀ i, IsLocallySquareIntegrable (S i) F P)
    (hL : IsLocallySquareIntegrable L F P) (hLc : ∀ ω, Continuous (L · ω)) (hL₀ : ∀ ω, L 0 ω = 0)
    (hD : IsLocalBracket F P L D) (hC : ∀ i, IsPredictableBracket F P (S i) L (C i))
    (hK : ∀ᵐ ω ∂P, D T ω ≤ K) :
    a =ᵐ[P] a' ∧ ∀ᵐ ω ∂P, ∀ t ≤ T,
      (Y + B) t ω = (Y' + B') t ω ∧ Y t ω = Y' t ω ∧ B t ω = B' t ω ∧ N t ω = N' t ω := by
  obtain ⟨he, hv⟩ := h.condExp_of_boundedEnergy hRisk hS hL hLc hL₀ hD hC hK
  obtain ⟨_, hv'⟩ := h'.condExp_of_boundedEnergy hRisk hS hL hLc hL₀ hD hC hK
  refine h.ae_eq_on_of_value_ae_eq_on h' hS
    (fun i ↦ (hC i).finiteVariation) (fun i ↦ (hC i).predictable) ?_
  refine ae_forall_mem_eq_of_isRightContinuousOn (s := Set.Iic T) ?_ ?_ ?_
  · refine .of_forall fun ω ↦ IsCadlag.isRightContinuous ?_ |>.isRightContinuousOn
    exact (((IsCadlag.const.add (h.squareIntegrable_gain.cadlag ω)).add
      (h.driftIntegral.cadlag ω)).add (h.squareIntegrable_residual.cadlag ω))
  · refine .of_forall fun ω ↦ IsCadlag.isRightContinuous ?_ |>.isRightContinuousOn
    exact (((IsCadlag.const.add (h'.squareIntegrable_gain.cadlag ω)).add
      (h'.driftIntegral.cadlag ω)).add (h'.squareIntegrable_residual.cadlag ω))
  · exact fun t ht ↦ he.ac'.ae_le ((hv t ht).trans (hv' t ht).symm)

end MathFinLib
