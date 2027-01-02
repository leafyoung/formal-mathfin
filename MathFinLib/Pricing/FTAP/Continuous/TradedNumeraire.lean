/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Martingales.Semimartingale.VectorIntegralProduct
public import MathFinLib.Pricing.FTAP.Continuous.TightWealthDeflator
public import MathFinLib.Pricing.FTAP.Continuous.SigmaMartingaleLaw
import MathFinLib.Probability.Martingales.Semimartingale.ItoFormulaComplete

/-!
# Trading in units of maximal wealth

A strictly positive self-financing wealth can serve as numéraire. The original cash
account is a traded asset among the quoted prices. A maximal wealth dominating cash at
the horizon rules out arbitrage in those units; tightness gives a sigma-martingale law.

## Main results

* `IsVectorIntegral.exists_mul_tradedNumeraire`: convert quoted wealth back into cash units.
* `IsVectorIntegral.exists_div_wealth_withCash`: convert wealth into the new numéraire.
* `sigmaMartingaleLaws_nonempty_of_tradedMaximalNumeraire`: equivalent law in those units.

## References

* [H. N. Chau, A. Cosso, C. Fontana and O. Mostovyi, *Optimal investment with intermediate
  consumption under no unbounded profit with bounded risk*][ChauCossoFontanaMostovyi2017],
  Lemma 3.1.

## Tags

traded numéraire, NUPBR, sigma-martingale law, MSC 91G10
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped NNReal Topology

namespace MathFinLib

variable {Ω ι : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m} {P : Measure Ω}
  [IsFiniteMeasure P] [𝓕.IsComplete P] {X N : ℝ≥0 → Ω → ℝ}

/-- Quoting a semimartingale in positive units preserves the semimartingale property. -/
theorem IsSemimartingale.div_of_pos (hX : IsSemimartingale 𝓕 P X)
    (hN : IsSemimartingale 𝓕 P N) (hpos : ∀ t ω, 0 < N t ω ∧ 0 < leftProcess N (t, ω)) :
    IsSemimartingale 𝓕 P (X / N) := by
  have ho : IsOpen {x : Fin 2 → ℝ | 0 < x 1} := isOpen_lt continuous_const (continuous_apply 1)
  have hf : ContDiffOn ℝ 2 (fun x : Fin 2 → ℝ ↦ x 0 / x 1) {x | 0 < x 1} :=
    ContDiffOn.div (by fun_prop) (by fun_prop) fun x (hx : 0 < x 1) ↦ hx.ne'
  exact isSemimartingale_comp (X := ![X, N]) (Fin.forall_fin_two.2 ⟨hX, hN⟩) ho hf hpos

variable [Fintype ι] {S : ι → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}

/-- A wealth with an almost-sure positive floor on the horizon has a normalized, strictly
positive frozen representative, including at all its left limits. -/
theorem exists_positive_frozen_wealth (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (hX : X ∈ admissibleWealth 𝓕 P S T)
    (hpos : ∀ᵐ ω ∂P, ∃ d > (0 : ℝ), ∀ t ≤ T, d ≤ X t ω) :
    ∃ N, IsIntegrator 𝓕 P N ∧ (∀ t ω, 0 < N t ω ∧ 0 < leftProcess N (t, ω)) ∧
      (∀ ω, N 0 ω = 1) ∧ (∀ t ω, N (min t T) ω = N t ω) ∧
      ∀ᵐ ω ∂P, ∀ t, X (min t T) ω = N t ω := by
  obtain ⟨H, hH⟩ := hX.exists_integrand
  have hone : IsIntegrator 𝓕 P (1 : ℝ≥0 → Ω → ℝ) :=
    isIntegrator_const stronglyMeasurable_const
  have hXi : IsIntegrator 𝓕 P X := by
    simpa only [sub_add_cancel] using hH.isIntegrator.add hone
  let F (t : ℝ≥0) (ω : Ω) := X (min t T) ω
  have hFi : IsIntegrator 𝓕 P F := by
    have e : stoppedProcess X (fun _ : Ω ↦ (T : WithTop ℝ≥0)) = F := by
      funext t ω
      simp only [F, stoppedProcess, ← WithTop.coe_min, coe_untopA]
    exact e ▸ hXi.stoppedProcess (isStoppingTime_const 𝓕 T)
  let p (f : ℝ≥0 → ℝ) := IsCadlag f ∧ f 0 = 1 ∧ (∀ t, f (min t T) = f t) ∧
    ∃ d > (0 : ℝ), ∀ t, d ≤ f t
  obtain ⟨N, hNa, hNp, he⟩ := exists_stronglyAdapted_forall_of_ae hFi.adapted
    (p := p) (c := fun _ ↦ 1) ⟨.const, rfl, fun _ ↦ rfl, 1, one_pos, fun _ ↦ le_rfl⟩ (by
      filter_upwards [(isWealthProcessSet_admissibleWealth hS T).zero X hX, hpos]
        with ω h₀ ⟨d, hd, h₁⟩
      exact ⟨hFi.cadlag ω, by simpa only [F, min_eq_left zero_le] using h₀,
        fun _ ↦ by simp only [F, min_assoc, min_self], d, hd,
        fun t ↦ h₁ (min t T) (min_le_right _ _)⟩)
  refine ⟨N, hFi.congr hNa (fun ω ↦ (hNp ω).1) he, ?_,
    fun ω ↦ (hNp ω).2.1, fun t ω ↦ (hNp ω).2.2.1 t, he⟩
  intro t ω
  obtain ⟨d, hd, hN⟩ := (hNp ω).2.2.2
  refine ⟨hd.trans_le (hN t), hd.trans_le ?_⟩
  rcases eq_or_neBot (𝓝[<] t) with h | h
  · rw [leftProcess, leftLim_eq_of_eq_bot _ h]
    exact hN t
  · exact ge_of_tendsto' ((hNp ω).1.tendsto_nhdsLT_leftLim t) hN

variable [IsProbabilityMeasure P] [𝓕.IsRightContinuous]

/-- Under tight terminal wealth, both cash and all original stocks are integrators in
units of an attained maximal wealth. This does not yet assert self-financing invariance. -/
theorem exists_maximal_wealth_quoted_integrators (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (hb : BoundedInMeasure P ((· T) '' admissibleWealth 𝓕 P S T)) :
    ∃ X ∈ admissibleWealth 𝓕 P S T, (∀ᵐ ω ∂P, 1 ≤ X T ω) ∧
      IsAsymptoticallyMaximal P ((· T) '' admissibleWealth 𝓕 P S T) (X T) ∧
      ∃ N, IsIntegrator 𝓕 P N ∧ (∀ t ω, 0 < N t ω ∧ 0 < leftProcess N (t, ω)) ∧
        (∀ ω, N 0 ω = 1) ∧ (∀ t ω, N (min t T) ω = N t ω) ∧
        (∀ᵐ ω ∂P, ∀ t, X (min t T) ω = N t ω) ∧
        ∀ i : Option ι, IsIntegrator 𝓕 P (i.elim 1 S / N) := by
  obtain ⟨X, hX, hXT, hpos, hmax⟩ := exists_maximal_admissibleWealth_of_boundedInMeasure hS hb
  obtain ⟨N, hN, hNpos, h0, hT, he⟩ := exists_positive_frozen_wealth hS hX hpos
  refine ⟨X, hX, hXT, hmax, N, hN, hNpos, h0, hT, he, fun i ↦ ?_⟩
  have hi : IsIntegrator 𝓕 P (i.elim 1 S) := by
    cases i with
    | none => exact isIntegrator_const stronglyMeasurable_const
    | some j => exact hS j
  exact (hi.isSemimartingale.div_of_pos hN.isSemimartingale hNpos).isIntegrator

end MathFinLib

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal

namespace MathFinLib

variable {Ω ι : Type*} [Fintype ι] {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsFiniteMeasure P] [𝓕.IsComplete P] [𝓕.IsRightContinuous]
  {S : ι → ℝ≥0 → Ω → ℝ} {N G : ℝ≥0 → Ω → ℝ}
  {J : ι → ℝ≥0 × Ω → ℝ} {K : Option ι → ℝ≥0 × Ω → ℝ}

/-- A wealth quoted in units of a positive normalized trading wealth can be converted back
by trading the numéraire for its cash component and the original stocks for the others.
Vector-integral associativity handles positions whose individual integrals need not exist. -/
theorem IsVectorIntegral.exists_mul_tradedNumeraire
    (hG : IsVectorIntegral 𝓕 P (fun i : Option ι ↦ i.elim 1 S / N) K G)
    (hN : IsVectorIntegral 𝓕 P S J (N - 1))
    (hpos : ∀ t ω, 0 < N t ω) (hinit : ∀ ω, N 0 ω = 1) (x : ℝ) :
    ∃ H, IsVectorIntegral 𝓕 P S H (fun t ω ↦ (x + G t ω) * N t ω - x) := by
  classical
  have hS := hN.integrator
  have hOne : IsIntegrator 𝓕 P (1 : ℝ≥0 → Ω → ℝ) :=
    isIntegrator_const stronglyMeasurable_const
  have hNi : IsIntegrator 𝓕 P N := by
    simpa only [sub_add_cancel] using hN.isIntegrator.add hOne
  have hzero := (isAdmissibleIntegral_zero hS 0).exists_integrand
  obtain ⟨L, hL⟩ := hG.exists_mul_wealth_withCash hNi x
  let A (i : Option (Option ι)) : ℝ≥0 → Ω → ℝ :=
    i.elim (N - 1) (fun j ↦ j.elim 0 (fun k t ω ↦ S k t ω - S k 0 ω))
  let H (i : Option (Option ι)) : ι → ℝ≥0 × Ω → ℝ :=
    i.elim J (fun j ↦ j.elim hzero.choose (fun k ↦ Pi.single k 1))
  have hA (i : Option (Option ι)) : IsVectorIntegral 𝓕 P S (H i) (A i) := by
    rcases i with _ | (_ | i)
    · exact hN
    · exact hzero.choose_spec
    · exact isVectorIntegral_single hS i
  have hchange (i : Option (Option ι)) : ∀ᵐ ω ∂P, ∀ t,
      (i.elim N (fun j ↦ (j.elim 1 S / N) * N)) t ω -
        (i.elim N (fun j ↦ (j.elim 1 S / N) * N)) 0 ω = A i t ω - A i 0 ω := by
    refine .of_forall fun ω t ↦ ?_
    rcases i with _ | (_ | i)
    · simp only [A, Option.elim_none, Pi.sub_apply, Pi.one_apply]
      ring
    · simp only [A, Option.elim_some, Option.elim_none, Pi.mul_apply, Pi.div_apply,
        Pi.one_apply, Pi.zero_apply, div_mul_cancel₀ _ (hpos _ _).ne', sub_self]
    · simp only [A, Option.elim_some, Pi.mul_apply, Pi.div_apply,
        div_mul_cancel₀ _ (hpos _ _).ne', sub_self, sub_zero]
  have hLA := (isVectorIntegral_congr_integrator hL.integrator (fun i ↦ (hA i).isIntegrator)
    hchange).1 hL
  have h := (isVectorIntegral_iff_sum_mul hS hA hL.predictable).1 hLA
  exact ⟨fun i ↦ ∑ j, L j * H j i, by simpa only [hinit, mul_one] using h⟩

/-- Dividing trading wealth by any normalized positive numéraire with positive left limits
produces a gain in the market of converted cash and converted stocks. -/
theorem IsVectorIntegral.exists_div_wealth_withCash (hG : IsVectorIntegral 𝓕 P S J G)
    (hN : IsIntegrator 𝓕 P N) (hpos : ∀ t ω, 0 < N t ω ∧ 0 < leftProcess N (t, ω))
    (hinit : ∀ ω, N 0 ω = 1) (x : ℝ) :
    ∃ K, IsVectorIntegral 𝓕 P (fun i : Option ι ↦ i.elim 1 S / N) K
      (fun t ω ↦ (x + G t ω) / N t ω - x) := by
  have hi : IsIntegrator 𝓕 P (1 : ℝ≥0 → Ω → ℝ) :=
    isIntegrator_const stronglyMeasurable_const
  have hR := (hi.isSemimartingale.div_of_pos hN.isSemimartingale hpos).isIntegrator
  obtain ⟨K, hK⟩ := hG.exists_mul_wealth_withCash hR x
  have e : (fun i : Option ι ↦ i.elim ((1 : ℝ≥0 → Ω → ℝ) / N)
      (fun j ↦ S j * (1 / N))) = fun i : Option ι ↦ i.elim 1 S / N := by
    funext i t ω
    cases i with
    | none => rfl
    | some j => simp [div_eq_mul_inv]
  rw [e] at hK
  exact ⟨K, by
    simpa only [Pi.div_apply, Pi.one_apply, hinit, div_one, mul_one_div, mul_one] using hK⟩

end MathFinLib

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MathFinLib

variable {Ω ι : Type*} [Fintype ι] {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] [𝓕.IsComplete P] [𝓕.IsRightContinuous]
  {S : ι → ℝ≥0 → Ω → ℝ} {N : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}

/-- Maximality of the chosen trading numéraire rules out arbitrage in its units. Unit-capital
wealth remains tight there because the numéraire's terminal value dominates cash. -/
theorem sigmaMartingaleLaws_nonempty_of_tradedMaximalNumeraire
    (hN : N ∈ admissibleWealth 𝓕 P S T) (hpos : ∀ t ω, 0 < N t ω ∧ 0 < leftProcess N (t, ω))
    (hinit : ∀ ω, N 0 ω = 1) (hNT : ∀ᵐ ω ∂P, 1 ≤ N T ω)
    (hmax : IsAsymptoticallyMaximal P ((· T) '' admissibleWealth 𝓕 P S T) (N T))
    (hb : BoundedInMeasure P ((· T) '' admissibleWealth 𝓕 P S T)) :
    (sigmaMartingaleLaws 𝓕 P fun (i : Option ι) t ↦ (i.elim 1 S / N) (min t T)).Nonempty := by
  obtain ⟨J, hJ⟩ := hN.exists_integrand
  let B (i : Option ι) := i.elim 1 S / N
  have hOne : IsIntegrator 𝓕 P (1 : ℝ≥0 → Ω → ℝ) :=
    isIntegrator_const stronglyMeasurable_const
  have hNi : IsIntegrator 𝓕 P N := by
    simpa only [sub_add_cancel] using hJ.isIntegrator.add hOne
  have hB (i : Option ι) : IsIntegrator 𝓕 P (B i) := by
    have hi : IsIntegrator 𝓕 P (i.elim 1 S) := by
      cases i with
      | none => exact hOne
      | some j => exact hJ.integrator j
    exact (hi.isSemimartingale.div_of_pos hNi.isSemimartingale hpos).isIntegrator
  have hback (Y : ℝ≥0 → Ω → ℝ) (hY : IsAdmissibleIntegral 𝓕 P B T 1 Y) :
      (fun t ω ↦ (1 + Y t ω) * N t ω) ∈ admissibleWealth 𝓕 P S T := by
    obtain ⟨_, hG⟩ := hY.exists_integrand
    refine ⟨hG.exists_mul_tradedNumeraire hJ (fun t ω ↦ (hpos t ω).1) hinit 1, ?_⟩
    filter_upwards [hY.le] with ω hw t ht
    change -(1 : ℝ) ≤ (1 + Y t ω) * N t ω - 1
    linarith only [mul_nonneg (show 0 ≤ 1 + Y t ω by linarith only [hw t ht]) (hpos t ω).1.le]
  refine (sigmaMartingaleLaws_nonempty_iff_noFreeLunchVanishingRisk hB).2
    ((noFreeLunchVanishingRisk_admissibleGains_iff hB).2 ⟨?_, ?_⟩)
  · intro g hg hg₀
    obtain ⟨a, Y, hY, rfl⟩ := hg
    let d : ℝ := max a 1
    have hd : 0 < d := zero_lt_one.trans_le (le_max_right a 1)
    have hdY : IsAdmissibleIntegral 𝓕 P B T 1 (d⁻¹ • Y) := by
      have h := (hY.mono (le_max_left a 1)).smul (inv_nonneg.2 hd.le)
      rwa [inv_mul_cancel₀ hd.ne'] at h
    let X : ℝ≥0 → Ω → ℝ := fun t ω ↦ (1 + d⁻¹ * Y t ω) * N t ω
    have hX : X ∈ admissibleWealth 𝓕 P S T := hback _ hdY
    have hle : N T ≤ᵐ[P] X T := hg₀.mono fun ω hgω ↦ by
      have h₀ := mul_nonneg (inv_nonneg.2 hd.le) hgω
      have hstep : (1 : ℝ) ≤ 1 + d⁻¹ * Y T ω := le_add_of_nonneg_right h₀
      simpa only [X, one_mul] using mul_le_mul_of_nonneg_right hstep (hpos T ω).1.le
    have hlim : TendstoInMeasure P (fun _ : ℕ ↦ X T) atTop (X T) :=
      tendstoInMeasure_iff_dist.2 fun ε hε ↦ by
        simp only [dist_self, not_le_of_gt hε, Set.ofPred_false, measure_empty]
        exact tendsto_const_nhds
    have hExe : X T =ᵐ[P] N T :=
      hmax.ae_eq_of_le (g := fun _ ↦ X T) (fun _ ↦ ⟨X, hX, rfl⟩) hlim hle
    filter_upwards [hExe] with ω hω
    have he : d⁻¹ * Y T ω * N T ω = 0 := by
      change (1 + d⁻¹ * Y T ω) * N T ω = N T ω at hω
      linear_combination hω
    exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (hpos T ω).1.ne')).resolve_left
      (inv_ne_zero hd.ne')
  · intro δ hδ
    obtain ⟨R, hR⟩ := hb (ENNReal.ofReal (δ / 2)) (ENNReal.ofReal_pos.2 (half_pos hδ))
    refine ⟨(R : ℝ) + 1, by positivity, fun Y hY ↦ ?_⟩
    let X : ℝ≥0 → Ω → ℝ := fun t ω ↦ (1 + Y t ω) * N t ω
    have hX : X ∈ admissibleWealth 𝓕 P S T := hback Y hY
    have htail : P {ω | (R : ℝ) + 1 ≤ Y T ω} ≤ P {ω | (R : ℝ) ≤ |X T ω|} := by
      refine measure_mono_ae ?_
      filter_upwards [hNT] with ω hNω hYω
      change R + 1 ≤ Y T ω at hYω
      have hY₀ : 0 ≤ 1 + Y T ω := by linarith only [hYω, R.coe_nonneg]
      calc (R : ℝ) ≤ 1 + Y T ω := by linarith only [hYω]
        _ ≤ X T ω := by simpa only [X, mul_one] using mul_le_mul_of_nonneg_left hNω hY₀
        _ ≤ |X T ω| := le_abs_self _
    have hf := htail.trans (hR (X T) ⟨X, hX, rfl⟩)
    rw [measureReal_def]
    have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hf
    rw [ENNReal.toReal_ofReal (half_pos hδ).le] at hle
    exact hle.trans_lt (half_lt_self hδ)

end MathFinLib
