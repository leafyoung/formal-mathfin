/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.FTAP.Continuous.ClockFinancing
public import MathFinLib.Probability.Martingales.Semimartingale.DensityProcess

/-!
# A deflator budget at a random clock atom

An amount known at a bounded stopping time is withdrawn then, not necessarily at a deterministic
calendar date. Financing the withdrawal is equivalent to the deflated mean being at most the
initial capital for every local martingale deflator. The converse here uses the existence of an
equivalent local martingale law and the law-based superhedging theorem. The forward direction
uses the local martingale property, not a martingale density assumption.

## Main definitions

* `IsClockDeflator`: a positive normalized local martingale deflator on a finite trading horizon.
* `clockAtom`: cumulative withdrawals concentrated at a stopping time.

## Main results

* `isCadlagIncreasing_clockAtom`: an adapted nonnegative withdrawal at a positive stopping time
  defines an increasing càdlàg cumulative process.
* `financesConsumption_clockAtom_iff_deflators`: the exact budget in the finite-horizon locally
  bounded market, with a nonempty set of equivalent local martingale laws.

## References

* [O. Mostovyi, *Necessary and sufficient conditions in the problem of optimal investment with
  intermediate consumption*][Mostovyi2015IntermediateConsumption], Proposition 4.4.

## Tags

consumption, martingale deflator, stopping time, stochastic clock, MSC 91G10, MSC 91G20
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped NNReal

namespace MathFinLib

variable {Ω ι : Type*} [Fintype ι] {m : MeasurableSpace Ω}
  {𝓕 : Filtration ℝ≥0 m} {P Q : Measure Ω} {S : ι → ℝ≥0 → Ω → ℝ}
  {T : ℝ≥0} {x : ℝ} {Z : ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0} {ξ : Ω → ℝ}

/-- A positive càdlàg local martingale, normalized to `1`, which makes the product with every
nonnegative wealth process a local martingale up to `T`. Wealths may have any constant capital. -/
structure IsClockDeflator (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (S : ι → ℝ≥0 → Ω → ℝ)
    (T : ℝ≥0) (Z : ℝ≥0 → Ω → ℝ) : Prop where
  adapted : StronglyAdapted 𝓕 Z
  cadlag : ∀ ω, IsCadlag (Z · ω)
  pos : ∀ᵐ ω ∂P, ∀ t, 0 < Z t ω
  one : ∀ᵐ ω ∂P, Z 0 ω = 1
  localMartingale : IsLocalMartingale Z 𝓕 P
  wealth : ∀ (x : ℝ) (Y : ℝ≥0 → Ω → ℝ), IsAdmissibleIntegral 𝓕 P S T x Y →
    IsLocalMartingale (fun t ω ↦ (x + Y (min t T) ω) * Z (min t T) ω) 𝓕 P

/-- A cumulative withdrawal which is zero before `τ` and pays `ξ` once at `τ`. A clock with one
atom of mass `a` and consumption rate `c` at that atom has `ξ = a * c`. -/
noncomputable def clockAtom (τ : Ω → WithTop ℝ≥0) (ξ : Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  if τ ω ≤ t then ξ ω else 0

/-- A nonnegative amount observed at a positive stopping time defines an increasing process. -/
theorem isCadlagIncreasing_clockAtom (hτ : IsStoppingTime 𝓕 τ) (hτ₀ : ∀ ω, 0 < τ ω)
    (hξ : StronglyMeasurable[hτ.measurableSpace] ξ) (hξ₀ : ∀ ω, 0 ≤ ξ ω) :
    IsCadlagIncreasing 𝓕 (clockAtom τ ξ) where
  adapted t := by
    have hm : Measurable[𝓕 t] (clockAtom τ ξ t) := by
      intro B hB
      have hmeas : MeasurableSet[𝓕 t] (ξ ⁻¹' B ∩ {ω | τ ω ≤ t}) :=
        (hξ.measurable hB).2 t
      by_cases h0 : (0 : ℝ) ∈ B
      · have e : clockAtom τ ξ t ⁻¹' B =
            (ξ ⁻¹' B ∩ {ω | τ ω ≤ t}) ∪ {ω | τ ω ≤ t}ᶜ := by
          ext ω
          change clockAtom τ ξ t ω ∈ B ↔ (ξ ω ∈ B ∧ τ ω ≤ t) ∨ ¬τ ω ≤ t
          by_cases hω : τ ω ≤ t
          · rw [clockAtom, ite_eq_left hω]
            exact ⟨fun h ↦ Or.inl ⟨h, hω⟩, fun h ↦ h.elim And.left (fun hn ↦ (hn hω).elim)⟩
          · rw [clockAtom, ite_eq_right hω]
            exact iff_of_true h0 (Or.inr hω)
        rw [e]
        exact hmeas.union (hτ t).compl
      · have e : clockAtom τ ξ t ⁻¹' B = ξ ⁻¹' B ∩ {ω | τ ω ≤ t} := by
          ext ω
          change clockAtom τ ξ t ω ∈ B ↔ ξ ω ∈ B ∧ τ ω ≤ t
          by_cases hω : τ ω ≤ t
          · rw [clockAtom, ite_eq_left hω]
            exact ⟨fun h ↦ ⟨h, hω⟩, And.left⟩
          · rw [clockAtom, ite_eq_right hω]
            exact iff_of_false h0 (fun h ↦ hω h.2)
        rw [e]
        exact hmeas
    exact hm.stronglyMeasurable
  rightContinuous ω t := by
    refine (continuousWithinAt_const (b := clockAtom τ ξ t ω)).congr_of_eventuallyEq ?_ rfl
    rcases le_or_gt (τ ω) (t : WithTop ℝ≥0) with h | h
    · filter_upwards [self_mem_nhdsWithin] with s (hs : t < s)
      simp only [clockAtom, ite_eq_left h, ite_eq_left (h.trans (WithTop.coe_le_coe.mpr hs.le))]
    · by_cases htop : τ ω = ⊤
      · have hn (r : ℝ≥0) : ¬ τ ω ≤ r := by
          rw [htop]
          exact (WithTop.coe_lt_top r).not_ge
        refine .of_forall fun s ↦ ?_
        simp only [clockAtom, ite_eq_right (hn s), ite_eq_right (hn t)]
      · obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.mp htop
        have htu : t < u := WithTop.coe_lt_coe.mp (by simpa only [← hu] using h)
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds htu)] with s (hs : s < u)
        simp only [clockAtom, ← hu, WithTop.coe_le_coe, ite_eq_right htu.not_ge,
          ite_eq_right hs.not_ge]
  zero ω := ite_eq_right (hτ₀ ω).not_ge
  mono ω s t hst := by
    by_cases hs : τ ω ≤ s
    · simp only [clockAtom, ite_eq_left hs, ite_eq_left (hs.trans (WithTop.coe_le_coe.mpr hst)),
        le_refl]
    · by_cases ht : τ ω ≤ t
      · simpa only [clockAtom, ite_eq_right hs, ite_eq_left ht] using hξ₀ ω
      · simp only [clockAtom, ite_eq_right hs, ite_eq_right ht, le_refl]

variable [IsProbabilityMeasure P] [𝓕.IsComplete P]

/-- A finite-horizon pricing law gives a deflator, provided the initial information is
`P`-trivial (in the form that every initially known real variable is almost surely constant). -/
theorem IsDensityProcess.isClockDeflator [IsProbabilityMeasure Q]
    (hZ : IsDensityProcess 𝓕 P Q Z)
    (h₀ : ∀ f : Ω → ℝ, StronglyMeasurable[𝓕 0] f → ∃ a : ℝ, f =ᵐ[P] fun _ ↦ a)
    (hQ : Q ∈ localMartingaleLaws 𝓕 P fun i t ω ↦ S i (min t T) ω - S i 0 ω) :
    IsClockDeflator 𝓕 P S T Z := by
  have : 𝓕.IsComplete Q := .of_absolutelyContinuous hQ.1.ac'
  obtain ⟨a, ha⟩ := h₀ (Z 0) (hZ.adapted 0)
  have ha' := hZ.setIntegral_eq (t := 0) (f := fun _ ↦ 1) stronglyMeasurable_const
    MeasurableSet.univ
  rw [setIntegral_univ, setIntegral_univ] at ha'
  simp only [one_mul, integral_congr_ae ha, integral_const, probReal_univ, one_smul] at ha'
  have hpos : ∀ᵐ ω ∂P, ∀ t, 0 < Z t ω ∧ 0 < leftProcess Z (t, ω) :=
    hQ.1.ac'.ae_le hZ.ae_forall_pos
  refine ⟨hZ.adapted, hZ.cadlag, hpos.mono fun ω h t ↦ (h t).1,
    ha.trans (.of_forall fun _ ↦ ha'.symm), hZ.isLocalMartingale, ?_⟩
  intro x Y hY
  obtain ⟨H, hH⟩ := hY.exists_integrand
  have hT := isStoppingTime_const 𝓕 T
  have hJ := (isVectorIntegral_stoppedProcess_iff hH.integrator hH.predictable hT).2
    (hH.stoppedProcess hT)
  simp only [stoppedProcess_coe_const] at hJ
  have hJQ := (isVectorIntegral_iff_of_absolutelyContinuous hQ.1.ac hQ.1.ac').2 hJ
  have hL (i : ι) : IsLocalMartingale (fun t ↦ S i (min t T)) 𝓕 Q := by
    have hSi := hJQ.integrator i
    have hi : StronglyMeasurable[𝓕 0] (S i 0) := by
      simpa only [zero_min] using hSi.adapted 0
    simpa only [sub_add_cancel] using isLocalMartingale_add (hQ.2 i) (isLocalMartingale_const hi)
  have hYQ : ∀ᵐ ω ∂Q, ∀ t ≤ T, -x ≤ Y t ω := hQ.1.ac.ae_le hY.le
  have hM := hJQ.isLocalMartingale_of_le
    (fun i ↦ isSigmaMartingale_of_isLocalMartingale (hL i) (hJQ.integrator i).adapted
      (hJQ.integrator i).cadlag) fun _ ↦
    ⟨fun _ ↦ -x, integrable_const _, hYQ.mono fun ω h t _ ↦ h _ (min_le_right t T)⟩
  let W : ℝ≥0 → Ω → ℝ := fun t ω ↦ x + Y (min t T) ω
  have hWa : StronglyAdapted 𝓕 W := fun t ↦ stronglyMeasurable_const.add (hJQ.adapted t)
  have hWc (ω : Ω) : IsCadlag (W · ω) := IsCadlag.const.add (hJQ.cadlag ω)
  have hWM : IsLocalMartingale W 𝓕 Q :=
    isLocalMartingale_add (isLocalMartingale_const (ξ := fun _ ↦ x) stronglyMeasurable_const) hM
  have hmul := (hZ.isLocalMartingale_iff hQ.1.ac hQ.1.ac' hWa hWc).mp hWM
  have hstop := isLocalMartingale_stoppedProcess hmul ((hWa 0).mul (hZ.adapted 0)) hT
  have e : stoppedProcess (W * Z) (fun _ ↦ (T : WithTop ℝ≥0)) =
      fun t ω ↦ (x + Y (min t T) ω) * Z (min t T) ω := by
    rw [stoppedProcess_coe_const]
    funext t ω
    simp only [Pi.mul_apply, W, min_assoc, min_self]
  rwa [e] at hstop

omit [𝓕.IsComplete P] in
/-- A nonnegative càdlàg local martingale has integrable value at a bounded stopping time,
with mean no greater than its deterministic initial value. -/
theorem IsLocalMartingale.integrable_stoppedValue_and_integral_le (hM : IsLocalMartingale Z 𝓕 P)
    (ha : StronglyAdapted 𝓕 Z) (hc : ∀ ω, IsCadlag (Z · ω)) (hz : Z 0 =ᵐ[P] fun _ ↦ x)
    (hpos : ∀ᵐ ω ∂P, ∀ t, 0 ≤ Z t ω) (hτ : IsStoppingTime 𝓕 τ) (hτT : ∀ ω, τ ω ≤ T) :
    Integrable (stoppedValue Z τ) P ∧ ∫ ω, stoppedValue Z τ ω ∂P ≤ x := by
  have hR := isLocalMartingale_stoppedProcess hM (ha 0) hτ
  have hRa := stronglyAdapted_stoppedProcess ha (fun ω ↦ (hc ω).isRightContinuous) hτ
  have e₀ : stoppedProcess Z τ 0 = Z 0 :=
    funext fun ω ↦ stoppedProcess_eq_of_le (show (0 : WithTop ℝ≥0) ≤ τ ω from zero_le)
  have hR₀ : stoppedProcess Z τ 0 =ᵐ[P] fun _ ↦ x := e₀.symm ▸ hz
  have hRpos : ∀ᵐ ω ∂P, ∀ t, 0 ≤ stoppedProcess Z τ t ω :=
    hpos.mono fun ω h t ↦ h _
  have hV := supermartingale_of_isLocalMartingale_of_integrable_le hR hRa
    ((integrable_congr hR₀).2 (integrable_const x)) fun _ ↦
      ⟨fun _ ↦ 0, integrable_zero _ _ _, hRpos.mono fun ω h t _ ↦ h t⟩
  have he : stoppedProcess Z τ T = stoppedValue Z τ :=
    funext fun ω ↦ stoppedProcess_eq_of_ge (hτT ω)
  have hle := hV.setIntegral_le (zero_le : (0 : ℝ≥0) ≤ T) MeasurableSet.univ
  rw [setIntegral_univ, setIntegral_univ, he, integral_congr_ae hR₀, integral_const,
    probReal_univ, one_smul] at hle
  exact ⟨he ▸ hV.integrable T, hle⟩

/-- Financing a single random withdrawal implies its budget bound against any finite-horizon
local martingale deflator, whether or not the market admits an equivalent martingale law. -/
theorem FinancesConsumption.integrable_and_integral_le_clockAtom
    (h : FinancesConsumption 𝓕 P S T x (clockAtom τ ξ)) (hZ : IsClockDeflator 𝓕 P S T Z)
    (hτ : IsStoppingTime 𝓕 τ) (hτT : ∀ ω, τ ω ≤ T) (hξ : StronglyMeasurable[hτ.measurableSpace] ξ)
    (hξ₀ : ∀ ω, 0 ≤ ξ ω) :
    Integrable (fun ω ↦ ξ ω * stoppedValue Z τ ω) P ∧
      ∫ ω, ξ ω * stoppedValue Z τ ω ∂P ≤ x := by
  obtain ⟨H, Y, hY, hle⟩ := h
  have hA₀ (t : ℝ≥0) (ω : Ω) : 0 ≤ clockAtom τ ξ t ω := by
    unfold clockAtom
    split_ifs
    · exact hξ₀ ω
    · exact le_rfl
  have hYa : IsAdmissibleIntegral 𝓕 P S T x Y :=
    ⟨⟨H, hY⟩, hle.mono fun ω hω t ht ↦ by linarith [hω t ht, hA₀ t ω]⟩
  let U : ℝ≥0 → Ω → ℝ := fun t ω ↦ (x + Y (min t T) ω) * Z (min t T) ω
  have hUa : StronglyAdapted 𝓕 U := fun t ↦ (stronglyMeasurable_const.add
    ((hY.adapted _).mono (𝓕.mono (min_le_left t T)))).mul
    ((hZ.adapted _).mono (𝓕.mono (min_le_left t T)))
  have hm : Monotone (min · T) := fun _ _ h ↦ min_le_min_right T h
  have hmc : Continuous (min · T) := continuous_id.min continuous_const
  have hUc (ω : Ω) : IsCadlag (U · ω) :=
    (IsCadlag.const.add ((hY.cadlag ω).comp_of_monotone_of_continuous hm hmc)).mul
      ((hZ.cadlag ω).comp_of_monotone_of_continuous hm hmc)
  have hU₀ : U 0 =ᵐ[P] fun _ ↦ x := by
    filter_upwards [hY.zero_ae_eq, hZ.one] with ω h₁ h₂
    simp [U, h₁, h₂]
  have hUpos : ∀ᵐ ω ∂P, ∀ t, 0 ≤ U t ω := by
    filter_upwards [hYa.le, hZ.pos] with ω h₁ h₂ t
    exact mul_nonneg (by linarith [h₁ _ (min_le_right t T)]) (h₂ _).le
  obtain ⟨hUi, hUle⟩ := IsLocalMartingale.integrable_stoppedValue_and_integral_le
    (hZ.wealth x Y hYa) hUa hUc hU₀ hUpos hτ hτT
  have hZm : StronglyMeasurable[hτ.measurableSpace] (stoppedValue Z τ) :=
    stronglyMeasurable_stoppedValue
      (hZ.adapted.isStronglyProgressive_of_rightContinuous fun ω ↦ (hZ.cadlag ω).isRightContinuous)
      (fun ω ↦ (hZ.cadlag ω).isRightContinuous) hτ
  have h₀ : ∀ᵐ ω ∂P, 0 ≤ ξ ω * stoppedValue Z τ ω :=
    hZ.pos.mono fun ω hp ↦ mul_nonneg (hξ₀ ω) (hp _).le
  have h₁ : ∀ᵐ ω ∂P, ξ ω * stoppedValue Z τ ω ≤ stoppedValue U τ ω := by
    filter_upwards [hle, hZ.pos] with ω hω hp
    have hn : τ ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (hτT ω)
    obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp hn
    have hsT : s ≤ T := WithTop.coe_le_coe.mp (by simpa only [← hs] using hτT ω)
    have hsle := hω s hsT
    have he : clockAtom τ ξ s ω = ξ ω := ite_eq_left hs.ge
    rw [he] at hsle
    simpa only [stoppedValue, ← hs, WithTop.untopA_coe, U, min_eq_left hsT] using
      mul_le_mul_of_nonneg_right hsle (hp s).le
  have hi := hUi.mono_nonneg ((hξ.mul hZm).mono hτ.measurableSpace_le).aestronglyMeasurable h₀ h₁
  exact ⟨hi, (integral_mono_ae hi hUi h₁).trans hUle⟩

/-- The finite-horizon budget for a withdrawal at a genuinely random date. The market needs an
ELMM for the converse; the tests themselves range over local martingale deflators. -/
theorem financesConsumption_clockAtom_iff_deflators [𝓕.IsRightContinuous]
    (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (hb : ∀ i, IsLocallyBounded 𝓕 P (uncurry fun t ω ↦ S i t ω - S i 0 ω))
    (hne : (localMartingaleLaws 𝓕 P fun i t ω ↦ S i (min t T) ω - S i 0 ω).Nonempty)
    (h₀ : ∀ f : Ω → ℝ, StronglyMeasurable[𝓕 0] f → ∃ a : ℝ, f =ᵐ[P] fun _ ↦ a)
    (hτ : IsStoppingTime 𝓕 τ) (hτ₀ : ∀ ω, 0 < τ ω) (hτT : ∀ ω, τ ω ≤ T)
    (hξ : StronglyMeasurable[hτ.measurableSpace] ξ) (hξ₀ : ∀ ω, 0 ≤ ξ ω) :
    FinancesConsumption 𝓕 P S T x (clockAtom τ ξ) ↔
      ∀ Z, IsClockDeflator 𝓕 P S T Z →
        Integrable (fun ω ↦ ξ ω * stoppedValue Z τ ω) P ∧
          ∫ ω, ξ ω * stoppedValue Z τ ω ∂P ≤ x := by
  refine ⟨fun h _ hZ ↦ h.integrable_and_integral_le_clockAtom hZ hτ hτT hξ hξ₀, ?_⟩
  intro h
  have hL := separatingLaws_admissibleGains (T := T) hS hb
  refine (financesConsumption_iff_separatingLaws (isCadlagIncreasing_clockAtom hτ hτ₀ hξ hξ₀)
    hS (by rwa [hL])).mpr ?_
  intro Q hQ
  rw [hL] at hQ
  have := hQ.1.isProb
  obtain ⟨Z, hZ⟩ := exists_isDensityProcess (𝓕 := 𝓕) hQ.1.ac
  obtain ⟨hi, hle⟩ := h Z (hZ.isClockDeflator h₀ hQ)
  have hτm := hτ.min_const T
  have hξ' : StronglyMeasurable[hτm.measurableSpace] ξ :=
    hξ.mono (hτ.measurableSpace_mono hτm fun ω ↦ (min_eq_left (hτT ω)).ge)
  have he : stoppedProcess Z τ T = stoppedValue Z τ :=
    funext fun ω ↦ stoppedProcess_eq_of_ge (hτT ω)
  have hm : Measurable (stoppedProcess Z τ T) :=
    ((stronglyAdapted_stoppedProcess hZ.adapted (fun ω ↦ (hZ.cadlag ω).isRightContinuous) hτ T
      ).mono (𝓕.le T)).measurable
  have hz : ∀ᵐ ω ∂P, 0 ≤ stoppedProcess Z τ T ω := hZ.ae_nonneg.mono fun ω h ↦ h _
  have ha : clockAtom τ ξ T = ξ := funext fun ω ↦ ite_eq_left (hτT ω)
  rw [ha]
  refine ⟨(integrable_iff_of_trim_eq_withDensity hτm.measurableSpace_le hm hz
    (hZ.trim_min_eq hτ T) hξ').mpr (he.symm ▸ hi), ?_⟩
  have e := setIntegral_eq_of_trim_eq_withDensity hτm.measurableSpace_le hm hz
    (hZ.trim_min_eq hτ T) hξ' MeasurableSet.univ
  rw [setIntegral_univ, setIntegral_univ, he] at e
  exact e.trans_le hle

end MathFinLib
