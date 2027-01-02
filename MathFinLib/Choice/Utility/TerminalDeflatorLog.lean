/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Choice.Utility.StochasticClockRandomOptimisers
public import MathFinLib.Choice.Utility.InadaUtility

/-!
# Log utility under a terminal deflator discount

The only stock has price `1 / Z`, where `Z` is a positive clock deflator with `Z₀ = 1`
and `Z_T = z ∈ (0, 1)` almost surely. Holding `x` shares with capital `x` pays the entire
withdrawal at the single clock atom of mass `c`: the optimal rate there is `x / (c * z)`.
Cash alone can pay at most `x / c` at that atom. The stock raises log utility by a constant in
capital, so the marginal utility of capital is still `c / x`. The dual rate is `Z` on the clock.

The result takes the market's integrator and clock deflator as inputs, with a trivial
`𝓕 0` and `c ≤ 1`. No pricing law,
continuous deflator or uniform lower bound on the deflator is required.

## Main definitions

* `reciprocalStock`: the one-stock market quoted at the reciprocal of the deflator.

## Main results

* `logUtility_of_terminalDeflator`: the financed log optimum and its dual certificate.

## References

* [H. N. Chau, A. Cosso, C. Fontana and O. Mostovyi, *Optimal investment with intermediate
  consumption under no unbounded profit with bounded risk*][ChauCossoFontanaMostovyi2017],
  Theorem 2.4.

## Tags

stochastic clock, logarithmic utility, local martingale deflator, MSC 91G10, MSC 91B16
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Function Set
open scoped NNReal ENNReal Topology

namespace MathFinLib.TerminalDeflatorLog

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 m} {Z : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {c z : ℝ}

/-- The market with one stock quoted as the reciprocal of the reference deflator. -/
noncomputable def reciprocalStock (Z : ℝ≥0 → Ω → ℝ) : Unit → ℝ≥0 → Ω → ℝ :=
  fun _ t ω ↦ (Z t ω)⁻¹

/-- The clock paying its entire mass at the deterministic terminal date. -/
theorem terminalClock (𝓕 : Filtration ℝ≥0 m) (hT : 0 < T) (hc : 0 ≤ c) :
    IsCadlagIncreasing 𝓕 (clockAtom (fun _ ↦ (T : WithTop ℝ≥0)) (fun _ ↦ c)) :=
  isCadlagIncreasing_clockAtom (isStoppingTime_const 𝓕 T)
    (fun _ ↦ WithTop.coe_lt_coe.mpr hT) stronglyMeasurable_const (fun _ ↦ hc)

private theorem terminalClock_mass (ω : Ω) :
    clockAtom (fun _ : Ω ↦ (T : WithTop ℝ≥0)) (fun _ ↦ c) T ω = c := by
  exact ite_eq_left le_rfl

private theorem terminalClock_pathMeasure (hT : 0 < T) (hc : 0 ≤ c) (ω : Ω) :
    (terminalClock 𝓕 hT hc).pathMeasure T ω = ENNReal.ofReal c • Measure.dirac T := by
  refine Measure.ext_of_Iic _ _ fun s ↦ ?_
  rw [IsCadlagIncreasing.pathMeasure_Iic, clockAtom]
  by_cases hs : T ≤ s
  · rw [ite_eq_left (WithTop.coe_le_coe.mpr (le_min hs le_rfl))]
    simp [hs, Measure.dirac_apply' _ measurableSet_Iic]
  · rw [ite_eq_right (fun h ↦ hs ((WithTop.coe_le_coe.mp h).trans (min_le_left s T)))]
    simp [hs, Measure.dirac_apply' _ measurableSet_Iic]

variable [IsProbabilityMeasure P] [𝓕.IsComplete P]

private theorem hold_finances (hT : 0 < T) (hc : 0 < c) (hz : 0 < z)
    (hS : IsIntegrator 𝓕 P (reciprocalStock Z ()))
    (hZ : IsClockDeflator 𝓕 P (reciprocalStock Z) T Z) (hterminal : Z T =ᵐ[P] fun _ ↦ z)
    {a : ℝ} (ha : 0 < a) :
    (terminalClock 𝓕 hT hc.le).FinancesRate P (reciprocalStock Z) T a
      (fun _ ↦ a / (c * z)) := by
  let hκ := terminalClock 𝓕 hT hc.le
  let r := a / (c * z)
  have hr : 0 ≤ r := (div_pos ha (mul_pos hc hz)).le
  let hA := hκ.const_smul hr
  refine ⟨r • _, hA, .of_forall fun ω t _ ↦ ?_, ?_⟩
  · rw [withDensity_const]
    refine Measure.ext_of_Iic _ _ fun s ↦ ?_
    rw [smul_apply, hA.pathMeasure_Iic, hκ.pathMeasure_Iic, smul_eq_mul, ← ENNReal.ofReal_mul hr]
    rfl
  · let Y : ℝ≥0 → Ω → ℝ := fun t ω ↦ a * ((Z t ω)⁻¹ - (Z 0 ω)⁻¹)
    have hshare := isVectorIntegral_single (S := reciprocalStock Z) (fun _ ↦ hS) ()
    have hshares : IsVectorIntegral 𝓕 P (reciprocalStock Z) (fun _ _ ↦ a) Y := by
      convert hshare.add_smul hshare (a - 1) using 1
      · funext i w
        cases i
        simp [Pi.add_apply, Pi.smul_apply]
      · funext t ω
        simp only [Y, reciprocalStock, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
    refine ⟨_, Y, hshares, ?_⟩
    filter_upwards [hZ.one, hZ.pos, hterminal] with ω h₀ hpos hTω t ht
    change r * clockAtom (fun _ : Ω ↦ (T : WithTop ℝ≥0)) (fun _ ↦ c) t ω ≤ a + Y t ω
    have hwealth : a + Y t ω = a * (Z t ω)⁻¹ := by simp [Y, h₀]; ring
    rw [hwealth]
    rcases lt_or_eq_of_le ht with hlt | rfl
    · have hnt : ¬ (T : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) :=
        fun he ↦ hlt.not_ge (WithTop.coe_le_coe.mp he)
      rw [clockAtom, ite_eq_right hnt, mul_zero]
      exact mul_nonneg ha.le (inv_pos.mpr (hpos t)).le
    · rw [terminalClock_mass, hTω]
      dsimp [r]
      exact le_of_eq (by field_simp [hc.ne', hz.ne'])

omit [𝓕.IsComplete P] in
private theorem ae_terminalDeflator (hT : 0 < T) (hc : 0 ≤ c)
    (hZm : Measurable[optionalSigmaAlgebra 𝓕] (uncurry Z)) (hterminal : Z T =ᵐ[P] fun _ ↦ z) :
    letI : MeasurableSpace (ℝ≥0 × Ω) := optionalSigmaAlgebra 𝓕
    uncurry Z =ᵐ[(terminalClock 𝓕 hT hc).optionalClockMeasure T P] fun _ ↦ z := by
  let : MeasurableSpace (ℝ≥0 × Ω) := optionalSigmaAlgebra 𝓕
  let hκ := terminalClock 𝓕 hT hc
  let μ := hκ.optionalClockMeasure T P
  let B := {w | uncurry Z w ≠ z}
  have hB : MeasurableSet B := (measurableSet_eq_fun hZm measurable_const).compl
  let f : ℝ≥0 × Ω → ℝ≥0∞ := B.indicator (fun _ ↦ 1)
  have hf : Measurable f := measurable_const.indicator hB
  apply ae_iff.mpr
  change μ B = 0
  calc
    μ B = ∫⁻ w, f w ∂μ := by simp [f, lintegral_indicator_const hB]
    _ = ∫⁻ ω, ∫⁻ t, f (t, ω) ∂hκ.pathMeasure T ω ∂P := hκ.lintegral_optionalClockMeasure hf
    _ = 0 := by
      rw [← lintegral_zero]
      refine lintegral_congr_ae ?_
      filter_upwards [hterminal] with ω hω
      have hm : Measurable fun t ↦ f (t, ω) :=
        (hf.mono (optionalSigmaAlgebra_le_product 𝓕) le_rfl).comp measurable_prodMk_right
      have hnot : (T, ω) ∉ B := by simpa [B] using hω
      rw [terminalClock_pathMeasure hT hc, lintegral_smul_measure, lintegral_dirac' _ hm]
      simp [f, hnot]

variable [𝓕.IsRightContinuous]

/-- At a deterministic terminal atom, the buy-and-hold rate `x / (c * z)` and the reference
`Z` attain the primal and dual values. The actual financed optimum and uniqueness on the clock
come from local-deflator utility duality, not an equivalent pricing law. -/
theorem logUtility_of_terminalDeflator (hT : 0 < T) (hc : 0 < c) (hc₁ : c ≤ 1)
    (hz : 0 < z) (hz₁ : z < 1) (hS : IsIntegrator 𝓕 P (reciprocalStock Z ()))
    (hZ : IsClockDeflator 𝓕 P (reciprocalStock Z) T Z)
    (hterminal : Z T =ᵐ[P] fun _ ↦ z)
    (h₀ : ∀ f : Ω → ℝ, StronglyMeasurable[𝓕 0] f → ∃ a : ℝ, f =ᵐ[P] fun _ ↦ a)
    {x : ℝ} (hx : 0 < x) :
    letI : MeasurableSpace (ℝ≥0 × Ω) := optionalSigmaAlgebra 𝓕
    let hκ := terminalClock 𝓕 hT hc.le
    let μ := hκ.optionalClockMeasure T P
    let U : (ℝ≥0 × Ω) → ℝ → ℝ := fun _ ↦ Real.log
    let G := clockDeflatorRates 𝓕 P (reciprocalStock Z) T
    let C := polarL0 μ G
    let D := polarL0 μ C
    let u := randomPrimalUtilityValue μ U C
    let v := randomDualUtilityValue μ U D
    let r := x / (c * z)
    let y := c / x
    u x = ((c * Real.log r : ℝ) : EReal) ∧
      hκ.FinancesRate P (reciprocalStock Z) T x (fun _ ↦ r) ∧
      erealIntegral μ (fun _ ↦ extendedUtility Real.log r) = u x ∧
      (∫ w, r * uncurry Z w ∂μ) = x ∧
      HasDerivAt (fun a ↦ (u a).toReal) y x ∧
      uncurry Z ∈ D ∧ IsOptionalProcess 𝓕 Z ∧
      (∀ᵐ w ∂μ, deriv Real.log r = y * uncurry Z w) ∧
      erealIntegral μ (fun w ↦ utilityConjugate Real.log (y * uncurry Z w)) = v y ∧
      v y = randomDualUtilityValue μ U G y ∧
      (∀ R ∈ D, erealIntegral μ (fun w ↦ utilityConjugate Real.log (y * R w)) = v y →
        R =ᵐ[μ] uncurry Z) ∧
      c * Real.log (x / c) < (u x).toReal ∧
      hκ.HasRandomClockUtilityOptimum P (reciprocalStock Z) T x U C := by
  let : MeasurableSpace (ℝ≥0 × Ω) := optionalSigmaAlgebra 𝓕
  intro hκ μ U G C D u v r y
  have hS' (i : Unit) : IsIntegrator 𝓕 P (reciprocalStock Z i) := hS
  have hκT : ∀ᵐ ω ∂P, clockAtom (fun _ ↦ (T : WithTop ℝ≥0)) (fun _ ↦ c) T ω ≤ 1 :=
    .of_forall fun ω ↦ (terminalClock_mass ω).trans_le hc₁
  have hm : μ univ = ENNReal.ofReal c := by
    rw [hκ.optionalClockMeasure_univ]
    simp only [terminalClock_mass, lintegral_const, measure_univ, mul_one]
  have hμ : μ ≠ 0 := by
    intro he
    exact (ENNReal.ofReal_pos.mpr hc).ne' (hm.symm.trans (by simp [he]))
  let : IsFiniteMeasure μ := hκ.isFiniteMeasure_optionalClockMeasure (hκ.integrable_of_le hκT)
  have hmass : μ.real univ = c := by rw [measureReal_def, hm, ENNReal.toReal_ofReal hc.le]
  have hconst (b : ℝ) : erealIntegral μ (fun _ ↦ (b : EReal)) = ((c * b : ℝ) : EReal) := by
    rw [erealIntegral_coe (integrable_const b), integral_const, hmass, smul_eq_mul]
  have hU : IsRandomInadaUtility U := ⟨fun _ ↦ isInadaUtility_log, fun _ _ ↦ measurable_const⟩
  have hZo : IsOptionalProcess 𝓕 Z :=
    isOptionalProcess_of_isCadlag (fun t ↦ (hZ.adapted t).measurable) hZ.cadlag
  have hZe : uncurry Z =ᵐ[μ] fun _ ↦ z := ae_terminalDeflator hT hc.le hZo hterminal
  have hZD : uncurry Z ∈ D := by
    refine ⟨⟨(show Measurable (uncurry Z) from hZo).aemeasurable, hZe.mono fun w he ↦ ?_⟩,
      fun g hg ↦ ?_⟩
    · change 0 ≤ uncurry Z w
      rw [he]
      exact hz.le
    · simpa only [mul_comm] using hg.2 _ ⟨Z, hZ, rfl⟩
  have hg : (fun _ ↦ (c * z)⁻¹) ∈ C := by
    have hf := hold_finances hT hc hz hS hZ hterminal (a := 1) one_pos
    simp only [one_div] at hf
    exact hf.mem_polar_clockDeflatorRates hκ measurable_const (fun _ ↦ by positivity)
  have hlog (a : ℝ) (ha : 0 < a) :
      erealIntegral μ (fun _ ↦ extendedUtility Real.log (a / (c * z))) =
        ((c * Real.log (a / (c * z)) : ℝ) : EReal) := by
    simp only [extendedUtility_of_pos _ (div_pos ha (mul_pos hc hz)), hconst]
  have hlower (a : ℝ) (ha : 0 < a) : ((c * Real.log (a / (c * z)) : ℝ) : EReal) ≤ u a := by
    rw [← hlog a ha]
    exact le_iSup₂_of_le _ hg (by rw [div_eq_mul_inv])
  have conj (b : ℝ) (hb' : 0 < b) :
      utilityConjugate Real.log b = ((Real.log b⁻¹ - 1 : ℝ) : EReal) := by
    rw [isInadaUtility_log.utilityConjugate_eq hb', inverseMarginal_log hb',
      inv_mul_cancel₀ hb'.ne']
  have hconj (b : ℝ) (hb' : 0 < b) :
      erealIntegral μ (fun w ↦ utilityConjugate Real.log (b * uncurry Z w)) =
        ((c * (Real.log (b * z)⁻¹ - 1) : ℝ) : EReal) := by
    exact (erealIntegral_congr (hZe.mono fun _ he ↦ by rw [he, conj _ (mul_pos hb' hz)])).trans
      (hconst _)
  have hu (a : ℝ) (ha : 0 < a) : ⊥ < u a := (EReal.bot_lt_coe _).trans_le (hlower a ha)
  have hv (b : ℝ) (hb' : 0 < b) : v b < ⊤ := by
    refine (iInf₂_le _ hZD).trans_lt ?_
    exact (hconj b hb').trans_lt (EReal.coe_lt_top _)
  have hdual := hκ.randomUtilityDuality_of_localDeflators hZ hT hκT hμ hS' h₀ hU hu hv
  have hCD : IsUtilityDualPair μ C D := hκ.isUtilityDualPair_of_bounded_clock hZ hS' hκT
  have hbudget (a b : ℝ) : (∫ w, (a / (c * z)) * (b * uncurry Z w) ∂μ) = a * b := by
    rw [integral_congr_ae (hZe.mono fun _ he ↦ by rw [he]), integral_const, hmass, smul_eq_mul]
    field_simp [hc.ne', hz.ne']
  have hsaddle (a : ℝ) (ha : 0 < a) :
      erealIntegral μ (fun _ ↦ extendedUtility Real.log (a / (c * z))) = u a ∧
      erealIntegral μ (fun w ↦ utilityConjugate Real.log (c / a * uncurry Z w)) = v (c / a) := by
    have hy := div_pos hc ha
    have hcost : a / (c * z) * (c / a * z) = 1 := by field_simp [hc.ne', hz.ne', ha.ne']
    have hinv : (c / a * z)⁻¹ = a / (c * z) := by field_simp [hc.ne', hz.ne', ha.ne']
    have hfinite := (hconj _ hy).trans_lt (EReal.coe_lt_top _)
    have he : ∀ᵐ w ∂μ, extendedUtility Real.log (a / (c * z)) =
        utilityConjugate Real.log (c / a * uncurry Z w) +
          ((a / (c * z) * (c / a * uncurry Z w) : ℝ) : EReal) := by
      filter_upwards [hZe] with w hw
      rw [hw, conj _ (mul_pos hy hz), hinv, hcost,
        extendedUtility_of_pos _ (div_pos ha (mul_pos hc hz)), ← EReal.coe_add, sub_add_cancel]
    have H := (hCD.randomUtilityValues_eq_iff_budget_saturated hU ha hy hg hZD (hu a ha)
      hfinite (by simpa only [U, ← div_eq_mul_inv] using he)).mp
        (by simpa only [← div_eq_mul_inv] using hbudget a (c / a))
    exact ⟨by simpa only [U, ← div_eq_mul_inv] using H.2.1, H.2.2⟩
  have hvalue (a : ℝ) (ha : 0 < a) : u a = ((c * Real.log (a / (c * z)) : ℝ) : EReal) :=
    (hsaddle a ha).1.symm.trans (hlog a ha)
  have hder : HasDerivAt (fun a ↦ (u a).toReal) y x := by
    have hd' := ((Real.hasDerivAt_log hx.ne').sub_const (Real.log (c * z))).const_mul c
    change HasDerivAt _ (c / x) x
    rw [div_eq_mul_inv]
    refine hd'.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hx] with a ha
    rw [hvalue a ha, EReal.toReal_coe, Real.log_div (ne_of_gt ha) (mul_pos hc hz).ne']
  have hopt := (hdual.1 x hx).2
  have hs := hsaddle x hx
  refine ⟨hvalue x hx, hold_finances hT hc hz hS hZ hterminal hx, hs.1,
    by simpa only [one_mul, mul_one] using hbudget x 1, hder, hZD, hZo, ?_, hs.2,
    (hdual.2.1 y (div_pos hc hx)).2.2, ?_, ?_, hopt⟩
  · filter_upwards [hZe] with w hw
    rw [hw, Real.deriv_log]
    change (x / (c * z))⁻¹ = c / x * z
    field_simp
  · obtain ⟨_, _, _, R₀, hR₀, _, _, hR₀v, huniq, _⟩ := hopt
    have hprice : deriv (fun a ↦ (u a).toReal) x = y := hder.deriv
    rw [hprice] at huniq
    exact fun R hR hRv ↦ (huniq R hR hRv).trans (huniq _ hZD hs.2).symm
  · rw [hvalue x hx, EReal.toReal_coe]
    apply mul_lt_mul_of_pos_left _ hc
    exact Real.log_lt_log (div_pos hx hc)
      (div_lt_div_of_pos_left hx (mul_pos hc hz) (by nlinarith [mul_pos hc (sub_pos.mpr hz₁)]))

end MathFinLib.TerminalDeflatorLog
