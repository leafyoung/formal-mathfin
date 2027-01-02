/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.FTAP.Continuous.ClockDeflatorHorizon
public import MathFinLib.Pricing.FTAP.Continuous.TradedNumeraire

/-!
# Local martingale deflators from boundedness in probability

Boundedness in probability of nonnegative unit-capital terminal wealth is sufficient to
construct a normalized strictly positive local martingale deflator. The proof only invokes
an equivalent sigma-martingale law in units of a maximal attained wealth. The deflator
can be chosen once to work at every finite date if the bound holds on each horizon.

## Main results

* `exists_isClockDeflator_of_boundedInMeasure`: the finite-horizon result under NUPBR.
* `exists_isClockDeflator_forall_horizon_of_boundedInMeasure`: one global deflator.

## References

* [H. N. Chau, A. Cosso, C. Fontana and O. Mostovyi, *Optimal investment with intermediate
  consumption under no unbounded profit with bounded risk*][ChauCossoFontanaMostovyi2017],
  Lemma 3.1.

## Tags

NUPBR, martingale deflator, stochastic clock, MSC 91G10, MSC 60G44
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MathFinLib

variable {Ω ι : Type*} [Fintype ι] {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] [𝓕.IsComplete P] [𝓕.IsRightContinuous]
  {S : ι → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}

/-- On a finite horizon and with trivial initial information, boundedness in probability of
nonnegative unit-capital terminal wealth supplies a positive local martingale deflator. The
equivalent sigma-martingale law is used only in units of an attained maximal wealth, not in units of
the original cash account. -/
theorem exists_isClockDeflator_of_boundedInMeasure (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (h₀ : ∀ f : Ω → ℝ, StronglyMeasurable[𝓕 0] f → ∃ a : ℝ, f =ᵐ[P] fun _ ↦ a)
    (hb : BoundedInMeasure P ((· T) '' admissibleWealth 𝓕 P S T)) :
    ∃ Z, IsClockDeflator 𝓕 P S T Z := by
  obtain ⟨X, hX, hXT, hMax, N, hNi, hPos, hInit, _, hXN, hQint⟩ :=
    exists_maximal_wealth_quoted_integrators hS hb
  have hT := isStoppingTime_const 𝓕 T
  obtain ⟨J, hJ⟩ := hX.exists_integrand
  have hN : N ∈ admissibleWealth 𝓕 P S T := by
    refine ⟨⟨_, (hJ.stoppedProcess hT).congr_ae
      (hNi.adapted.sub fun _ ↦ stronglyMeasurable_const)
      (fun ω ↦ (hNi.cadlag ω).sub .const) ?_⟩, .of_forall fun ω t _ ↦ ?_⟩
    · filter_upwards [hXN] with ω hw t
      simp only [stoppedProcess_coe_const, Pi.sub_apply, Pi.one_apply, hw t]
    · change -(1 : ℝ) ≤ N t ω - 1
      linarith only [(hPos t ω).1]
  have hXNT : X T =ᵐ[P] N T := hXN.mono fun ω hw ↦ by simpa only [min_self] using hw T
  have hNT : ∀ᵐ ω ∂P, 1 ≤ N T ω := by
    filter_upwards [hXT, hXNT] with ω hw he
    rwa [← he]
  have transfer {F : ℕ → Ω → ℝ} {a b : Ω → ℝ} (h : a =ᵐ[P] b)
      (lim : TendstoInMeasure P F atTop a) : TendstoInMeasure P F atTop b := by
    refine tendstoInMeasure_iff_dist.2 fun ε hε ↦
      (tendstoInMeasure_iff_dist.1 lim ε hε).congr fun n ↦ measure_congr ?_
    filter_upwards [h] with ω hw
    simp only [hw]
  have hMaxN : IsAsymptoticallyMaximal P ((· T) '' admissibleWealth 𝓕 P S T) (N T) :=
    fun g q hg hq hqN ↦ transfer hXNT (hMax g q hg hq (transfer hXNT.symm hqN))
  obtain ⟨Q, hQ⟩ := sigmaMartingaleLaws_nonempty_of_tradedMaximalNumeraire
    hN hPos hInit hNT hMaxN hb
  have := hQ.1.isProb
  have : 𝓕.IsComplete Q := .of_absolutelyContinuous hQ.1.ac'
  obtain ⟨M, hM⟩ := exists_isDensityProcess (𝓕 := 𝓕) hQ.1.ac
  obtain ⟨a, ha⟩ := h₀ (M 0) (hM.adapted 0)
  have ha' := hM.setIntegral_eq (t := 0) (f := fun _ ↦ 1) stronglyMeasurable_const
    MeasurableSet.univ
  rw [setIntegral_univ, setIntegral_univ] at ha'
  simp only [one_mul, integral_congr_ae ha, integral_const, probReal_univ, one_smul] at ha'
  have hM₀ : M 0 =ᵐ[P] fun _ ↦ 1 := ha.trans (.of_forall fun _ ↦ ha'.symm)
  let Z : ℝ≥0 → Ω → ℝ := fun t ω ↦ M (min t T) ω / N (min t T) ω
  have hMi := isIntegrator_of_isLocalMartingale hM.isLocalMartingale hM.adapted hM.cadlag
  have hZi : IsIntegrator 𝓕 P Z := by
    have hR := (hMi.isSemimartingale.div_of_pos hNi.isSemimartingale hPos).isIntegrator
    have e : stoppedProcess (M / N) (fun _ ↦ (T : WithTop ℝ≥0)) = Z := by
      rw [stoppedProcess_coe_const]
      funext t ω
      simp only [Z, Pi.div_apply]
    exact e ▸ hR.stoppedProcess hT
  have hMp : ∀ᵐ ω ∂P, ∀ t, 0 < M t ω ∧ 0 < leftProcess M (t, ω) :=
    hQ.1.ac'.ae_le hM.ae_forall_pos
  have hZpos : ∀ᵐ ω ∂P, ∀ t, 0 < Z t ω := hMp.mono fun ω hm t ↦
    div_pos (hm _).1 (hPos _ _).1
  have hZ₀ : Z 0 =ᵐ[P] fun _ ↦ 1 := by
    filter_upwards [hM₀] with ω hω
    simp only [Z, zero_min, hω, hInit, div_one]
  have hwealth (x : ℝ) (Y : ℝ≥0 → Ω → ℝ)
      (hY : IsAdmissibleIntegral 𝓕 P S T x Y) :
      IsLocalMartingale (fun t ω ↦ (x + Y (min t T) ω) * Z (min t T) ω) 𝓕 P := by
    obtain ⟨_, hG⟩ := hY.exists_integrand
    obtain ⟨_, hK⟩ := hG.exists_div_wealth_withCash hNi hPos hInit x
    have hC := (isVectorIntegral_stoppedProcess_iff hQint hK.predictable hT).2
      (hK.stoppedProcess hT)
    simp only [stoppedProcess_coe_const] at hC
    have hCQ := (isVectorIntegral_iff_of_absolutelyContinuous hQ.1.ac hQ.1.ac').2 hC
    have hbound : ∀ᵐ ω ∂Q, ∀ t ≤ T, -x ≤ Y t ω := hQ.1.ac.ae_le hY.le
    have hL := hCQ.isLocalMartingale_of_le hQ.2 fun _ ↦
      ⟨fun _ ↦ -x, integrable_const _, hbound.mono fun ω hp t _ ↦ by
        have hp' := hp (min t T) (min_le_right t T)
        have hnonneg : 0 ≤ x + Y (min t T) ω := by linarith only [hp']
        change -x ≤ (x + Y (min t T) ω) / N (min t T) ω - x
        simpa only [zero_sub] using sub_le_sub_right
          (div_nonneg hnonneg (hPos (min t T) ω).1.le) x⟩
    let W : ℝ≥0 → Ω → ℝ := fun t ω ↦ (x + Y (min t T) ω) / N (min t T) ω
    have hW : W = (fun t ω ↦ (x + Y (min t T) ω) / N (min t T) ω - x) + fun _ _ ↦ x := by
      funext t ω
      simp only [W, Pi.add_apply, sub_add_cancel]
    have hcA : StronglyAdapted 𝓕 (fun _ _ ↦ x) := fun _ ↦ stronglyMeasurable_const
    have hWa : StronglyAdapted 𝓕 W := hW.symm ▸ hCQ.adapted.add hcA
    have hWc (ω : Ω) : IsCadlag (W · ω) := by
      rw [hW]
      exact (hCQ.cadlag ω).add .const
    have hWL : IsLocalMartingale W 𝓕 Q := by
      rw [hW]
      exact isLocalMartingale_add hL (isLocalMartingale_const (hcA 0))
    have hP := (hM.isLocalMartingale_iff hQ.1.ac hQ.1.ac' hWa hWc).1 hWL
    have hStop := isLocalMartingale_stoppedProcess hP ((hWa 0).mul (hM.adapted 0)) hT
    rw [stoppedProcess_coe_const] at hStop
    convert hStop using 1
    funext t ω
    simp only [W, Z, Pi.mul_apply, min_assoc, min_self, div_eq_mul_inv]
    ring
  refine ⟨Z, hZi.adapted, hZi.cadlag, hZpos, hZ₀, ?_, hwealth⟩
  have hcash := hwealth 1 0 ((isAdmissibleIntegral_zero hS T).mono zero_le_one)
  simpa only [Pi.zero_apply, add_zero, one_mul, Z, min_assoc, min_self] using hcash

/-- With trivial initial information, if nonnegative terminal wealth is bounded in probability at
every finite date, one local martingale deflator works on all dates, regardless of jumps or
unbounded prices. -/
theorem exists_isClockDeflator_forall_horizon_of_boundedInMeasure
    (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (h₀ : ∀ f : Ω → ℝ, StronglyMeasurable[𝓕 0] f → ∃ a : ℝ, f =ᵐ[P] fun _ ↦ a)
    (hb : ∀ T : ℝ≥0, BoundedInMeasure P ((· T) '' admissibleWealth 𝓕 P S T)) :
    ∃ Z, ∀ T : ℝ≥0, IsClockDeflator 𝓕 P S T Z :=
  exists_isClockDeflator_forall_horizon fun n ↦
    exists_isClockDeflator_of_boundedInMeasure hS h₀ (hb ((n + 1 : ℕ) : ℝ≥0))

end MathFinLib
