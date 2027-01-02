/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Choice.Utility.OptionalUtilityCapitalUnits
public import MathFinLib.Choice.Utility.StochasticClockDeflatorInfimum
public import MathFinLib.Pricing.FTAP.Continuous.ClockDeflatorNUPBR

/-!
# Random utility of whole-clock consumption under NUPBR

Boundedness in probability of nonnegative terminal wealth on every finite horizon produces
one global deflator. The half-line budget supplies an actual strategy for each feasible rate.
Holding cash finances a strictly positive constant rate for any deterministic bound on the
clock mass. The proof normalizes this rate in the polar and returns all values and optimizers in
their original units. Countable mixtures identify the dual value with the infimum over global
deflators, not just their bipolar. The optional dual optimizer itself lives in the bipolar.

## Main results

* `IsCadlagIncreasing.randomPrimalUtilityValue_eq_financed_allDates`: the primal polar value
  uses exactly the rates financed by actual strategies.
* `IsCadlagIncreasing.mem_smul_bipolar_allDates_iff_dominated_limit`: the scaled bipolar is
  the closure in clock measure of the optional rates dominated by scaled global deflators.
* `IsCadlagIncreasing.randomUtilityDuality_allDates_of_boundedInMeasure`: financed primal
  attainment, duality over global deflators and regularity of the whole-clock utility values, for a
  bounded clock, trivial `𝓕 0`, primal values above `-∞` and finite dual values.

## References

* [H. N. Chau, A. Cosso, C. Fontana and O. Mostovyi, *Optimal investment with intermediate
  consumption under no unbounded profit with bounded risk*][ChauCossoFontanaMostovyi2017],
  Theorem 2.4.

## Tags

stochastic clock, NUPBR, optional consumption, utility duality, MSC 91G10, MSC 91B16
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped ENNReal NNReal Pointwise Topology

namespace MathFinLib.IsCadlagIncreasing

variable {Ω ι : Type*} [Fintype ι] {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] [𝓕.IsComplete P] [𝓕.IsRightContinuous]
  {S : ι → ℝ≥0 → Ω → ℝ} {κ : ℝ≥0 → Ω → ℝ} {U : (ℝ≥0 × Ω) → ℝ → ℝ} {B : ℝ}
  (hκ : IsCadlagIncreasing 𝓕 κ)

omit [𝓕.IsRightContinuous] in
private theorem financesRateAllDates_const (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    {r : ℝ} (hr : 0 ≤ r) (hb : ∀ n : ℕ, (fun ω ↦ r * κ n ω) ≤ᵐ[P] fun _ ↦ 1) :
    hκ.FinancesRateAllDates P S 1 (fun _ ↦ r) := by
  let hA := hκ.const_smul hr
  refine ⟨r • κ, hA, .of_forall (fun ω t ↦ ?_), ?_⟩
  · rw [withDensity_const]
    refine Measure.ext_of_Iic _ _ fun s ↦ ?_
    rw [smul_apply, hA.pathMeasure_Iic, hκ.pathMeasure_Iic, smul_eq_mul, ← ENNReal.ofReal_mul hr]
    rfl
  · obtain ⟨H, hH⟩ := (isAdmissibleIntegral_zero hS 0).exists_integrand
    refine ⟨H, 0, hH, (ae_all_iff.2 hb).mono fun ω hω t ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_ge t
    simpa only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul, add_zero] using
      (mul_le_mul_of_nonneg_left (hκ.mono ω hn) hr).trans (hω n)

/-- The primal value of the polar is the supremum over actually financed optional rates.
This equality does not require finiteness or attainment of either supremum. -/
theorem randomPrimalUtilityValue_eq_financed_allDates
    {Z : ℝ≥0 → Ω → ℝ} {x : ℝ} (hx : 0 < x)
    (hZ : ∀ T : ℝ≥0, IsClockDeflator 𝓕 P S T Z)
    (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (h₀ : ∀ f : Ω → ℝ, StronglyMeasurable[𝓕 0] f → ∃ a : ℝ, f =ᵐ[P] fun _ ↦ a) :
    letI : MeasurableSpace (ℝ≥0 × Ω) := optionalSigmaAlgebra 𝓕
    let μ := hκ.optionalClockMeasureHalfLine P
    let C := polarL0 μ (clockDeflatorRatesAllDates 𝓕 P S)
    randomPrimalUtilityValue μ U C x =
      ⨆ c : ℝ≥0 × Ω → ℝ, ⨆ _ : IsOptionalProcess 𝓕 (curry c) ∧
        (∀ z, 0 ≤ c z) ∧ hκ.FinancesRateAllDates P S x c,
        erealIntegral μ (fun z ↦ extendedUtility (U z) (c z)) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := optionalSigmaAlgebra 𝓕
  intro μ C
  let G := clockDeflatorRatesAllDates 𝓕 P S
  have hGn : G ⊆ nonnegL0 μ := fun g hg ↦
    let h := hκ.clockDeflatorRatesAllDates_pos hg
    ⟨h.1.aemeasurable, h.2.mono fun _ hg₀ ↦ hg₀.le⟩
  unfold randomPrimalUtilityValue
  refine le_antisymm (iSup₂_le fun g hg ↦ ?_) (iSup₂_le fun c hc ↦ ?_)
  · obtain ⟨f, hf, hf₀, he⟩ := exists_optional_nonneg_rep hg.1.1 hg.1.2
    have hfm : Measurable f := hf
    have hfC : f ∈ C := (isConvexSolidClosed_polarL0 hGn).congr_ae hg he
    exact le_iSup₂_of_le (fun z ↦ x * f z)
      ⟨hfm.const_mul x, fun z ↦ mul_nonneg hx.le (hf₀ z),
        (hκ.financesRateAllDates_mul_iff_mem_polar hf hf₀ hZ hS h₀ hx).2 hfC⟩
      (erealIntegral_congr (he.mono fun z hz ↦ congrArg
        (fun a ↦ extendedUtility (U z) (x * a)) hz.symm)).le
  · obtain ⟨hcopt, hc₀, hfc⟩ := hc
    let j : ℝ≥0 × Ω → ℝ := fun z ↦ c z / x
    have hcm : Measurable c := hcopt
    have hjopt : IsOptionalProcess 𝓕 (curry j) := hcm.div_const x
    have hjx (z : ℝ≥0 × Ω) : x * j z = c z := mul_div_cancel₀ _ hx.ne'
    have hj : j ∈ C := (hκ.financesRateAllDates_mul_iff_mem_polar hjopt
      (fun z ↦ div_nonneg (hc₀ z) hx.le) hZ hS h₀ hx).1 (by simpa only [hjx] using hfc)
    exact le_iSup₂_of_le j hj (by simp only [hjx, le_rfl])

omit [𝓕.IsRightContinuous] in
/-- A nonnegative optional rate belongs to the scaled bipolar exactly when it is a limit in
clock measure of optional nonnegative rates, each dominated by an individual scaled deflator.
The order is almost everywhere for the whole clock measure. -/
theorem mem_smul_bipolar_allDates_iff_dominated_limit
    (hclock : ∀ n : ℕ, κ n ≤ᵐ[P] fun _ ↦ B)
    (hne : (clockDeflatorRatesAllDates 𝓕 P S).Nonempty)
    {y : ℝ} (hy : 0 < y) {g : ℝ≥0 × Ω → ℝ}
    (hg : IsOptionalProcess 𝓕 (curry g)) (hg₀ : ∀ z, 0 ≤ g z) :
    letI : MeasurableSpace (ℝ≥0 × Ω) := optionalSigmaAlgebra 𝓕
    let μ := hκ.optionalClockMeasureHalfLine P
    let G := clockDeflatorRatesAllDates 𝓕 P S
    g ∈ y • polarL0 μ (polarL0 μ G) ↔
      ∃ f : ℕ → ℝ≥0 × Ω → ℝ,
        (∀ n, IsOptionalProcess 𝓕 (curry (f n)) ∧ (∀ z, 0 ≤ f n z) ∧
          ∃ Z, (∀ T : ℝ≥0, IsClockDeflator 𝓕 P S T Z) ∧
            f n ≤ᵐ[μ] fun z ↦ y * uncurry Z z) ∧
        TendstoInMeasure μ f atTop g := by
  let : MeasurableSpace (ℝ≥0 × Ω) := optionalSigmaAlgebra 𝓕
  intro μ G
  let H := y • G
  let D := polarL0 μ (polarL0 μ H)
  let : IsFiniteMeasure μ := hκ.isFiniteMeasure_optionalClockMeasureHalfLine hclock
  have hGp (v : ℝ≥0 × Ω → ℝ) (hv : v ∈ H) : Measurable v ∧ ∀ᵐ z ∂μ, 0 < v z := by
    obtain ⟨w, hw, rfl⟩ := hv
    have h := hκ.clockDeflatorRatesAllDates_pos hw
    exact ⟨h.1.const_smul y, h.2.mono fun _ hpos ↦ mul_pos hy hpos⟩
  have hHn : H ⊆ nonnegL0 μ := fun w hw ↦ ⟨(hGp w hw).1.aemeasurable,
    (hGp w hw).2.mono fun _ h ↦ h.le⟩
  have hHne : H.Nonempty := by
    obtain ⟨w, hw⟩ := hne
    exact ⟨y • w, ⟨w, hw, rfl⟩⟩
  have hD : D = y • polarL0 μ (polarL0 μ G) := by
    dsimp only [D, H]
    rw [polarL0_smul_set hy, polarL0_smul_set (inv_pos.mpr hy), inv_inv]
  rw [← hD]
  constructor
  · intro hgD
    have hmix : HasCountableUtilityMixtures μ H :=
      (hκ.hasCountableUtilityMixtures_clockDeflatorRatesAllDates (P := P) (S := S)).smul y
    obtain ⟨s, hs, hlim⟩ := hmix.exists_clipped_tendsto_ae hHn hHne hgD
    let f (n : ℕ) (z : ℝ≥0 × Ω) := max 0 (min (g z) (s n z))
    have hgm : Measurable g := hg
    have hfm (n : ℕ) : Measurable (f n) :=
      measurable_const.max (hgm.min (hGp _ (hs n)).1)
    refine ⟨f, fun n ↦ ?_, tendstoInMeasure_of_tendsto_ae (fun n ↦
      (hfm n).aestronglyMeasurable) (hlim.mono fun z hz ↦ ?_)⟩
    · obtain ⟨w, hw, he⟩ := hs n
      obtain ⟨Z, hZ, rfl⟩ := hw
      refine ⟨hfm n, fun _ ↦ le_max_left _ _, Z, hZ, ?_⟩
      change f n ≤ᵐ[μ] y • uncurry Z
      change y • uncurry Z = s n at he
      rw [he]
      exact (hGp _ (hs n)).2.mono fun _ hp ↦ max_le hp.le (min_le_right _ _)
    · have hz₀ : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
      simpa only [f, max_eq_right (hg₀ z)] using hz₀.max hz
  · rintro ⟨f, hf, hlim⟩
    have hclosed : IsConvexSolidClosed μ D := isConvexSolidClosed_polarL0 polarL0_subset
    refine (forall_tendsto_ae_iff_forall_tendstoInMeasure hclosed.subset).1 hclosed.closed
      f g (fun n ↦ ?_) hlim
    obtain ⟨hm, hn, Z, hZ, hle⟩ := hf n
    have hm' : Measurable (f n) := hm
    have hZ' : y • uncurry Z ∈ H := ⟨uncurry Z, ⟨Z, hZ, rfl⟩, rfl⟩
    exact hclosed.solid _ (subset_polarL0_polarL0 hHn hZ') _
      ⟨hm'.aemeasurable, .of_forall hn⟩ hle

/-- For a nonzero bounded half-line clock, usual information with trivial initial
information, integrable trading, NUPBR on each finite horizon, and the stated one-sided
value-finiteness hypotheses, there is one actually financed optimal optional rate at each
positive capital. The dual value uses the bare global deflators. The dual optimum is in their
bipolar, and both optimizers are unique up to equality on the optional measure. -/
theorem randomUtilityDuality_allDates_of_boundedInMeasure
    (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (h₀ : ∀ f : Ω → ℝ, StronglyMeasurable[𝓕 0] f → ∃ a : ℝ, f =ᵐ[P] fun _ ↦ a)
    (hb : ∀ T : ℝ≥0, BoundedInMeasure P ((· T) '' admissibleWealth 𝓕 P S T))
    (hclock : ∀ n : ℕ, κ n ≤ᵐ[P] fun _ ↦ B) (hμ : hκ.optionalClockMeasureHalfLine P ≠ 0)
    (hU : @IsRandomInadaUtility _ (optionalSigmaAlgebra 𝓕) U)
    (hu : letI : MeasurableSpace (ℝ≥0 × Ω) := optionalSigmaAlgebra 𝓕
      let μ := hκ.optionalClockMeasureHalfLine P
      ∀ x > 0, ⊥ < randomPrimalUtilityValue μ U (polarL0 μ (clockDeflatorRatesAllDates 𝓕 P S)) x)
    (hv : letI : MeasurableSpace (ℝ≥0 × Ω) := optionalSigmaAlgebra 𝓕
      let μ := hκ.optionalClockMeasureHalfLine P
      let C := polarL0 μ (clockDeflatorRatesAllDates 𝓕 P S)
      ∀ y > 0, randomDualUtilityValue μ U (polarL0 μ C) y < ⊤) :
    letI : MeasurableSpace (ℝ≥0 × Ω) := optionalSigmaAlgebra 𝓕
    let μ := hκ.optionalClockMeasureHalfLine P
    let G := clockDeflatorRatesAllDates 𝓕 P S
    let C := polarL0 μ G
    let u := randomPrimalUtilityValue μ U C
    let v := randomDualUtilityValue μ U (polarL0 μ C)
    (∀ x > 0, u x ∈ Ioo ⊥ ⊤ ∧ HasOptionalUtilityOptimum μ (hκ.FinancesRateAllDates P S x) x U C) ∧
      (∀ y > 0, v y ∈ Ioo ⊥ ⊤ ∧ v y = (⨆ x ∈ Ioi (0 : ℝ), u x - ((x * y : ℝ) : EReal)) ∧
        v y = randomDualUtilityValue μ U G y) ∧
      IsInadaUtility (fun x ↦ (u x).toReal) ∧ ContDiffOn ℝ 1 (fun y ↦ (v y).toReal) (Ioi 0) ∧
      Tendsto (deriv fun y ↦ (v y).toReal) (𝓝[>] 0) atBot ∧
      Tendsto (deriv fun y ↦ (v y).toReal) atTop (𝓝 0) ∧
      StrictAntiOn (fun y ↦ (v y).toReal) (Ioi 0) ∧
      StrictConvexOn ℝ (Ioi 0) (fun y ↦ (v y).toReal) ∧
      ∀ y > 0, ∀ R ∈ polarL0 μ C,
        (∫⁻ z, (-utilityConjugate (U z) (y * R z)).toENNReal ∂μ) < ∞ := by
  let : MeasurableSpace (ℝ≥0 × Ω) := optionalSigmaAlgebra 𝓕
  let μ := hκ.optionalClockMeasureHalfLine P
  let G := clockDeflatorRatesAllDates 𝓕 P S
  let C := polarL0 μ G
  let D := polarL0 μ C
  let u := randomPrimalUtilityValue μ U C
  let v := randomDualUtilityValue μ U D
  let r := (max 1 B)⁻¹
  have hr₀ : 0 < max 1 B := one_pos.trans_le (le_max_left _ _)
  have hr : 0 < r := inv_pos.mpr hr₀
  have hri : 0 < r⁻¹ := inv_pos.mpr hr
  let G' := r • G
  let C' := polarL0 μ G'
  let D' := polarL0 μ C'
  let u' := randomPrimalUtilityValue μ U C'
  let v' := randomDualUtilityValue μ U D'
  let : NeZero μ := ⟨hμ⟩
  let : IsFiniteMeasure μ := hκ.isFiniteMeasure_optionalClockMeasureHalfLine hclock
  obtain ⟨Z, hZ⟩ := exists_isClockDeflator_forall_horizon_of_boundedInMeasure hS h₀ hb
  have hZG : uncurry Z ∈ G := ⟨Z, hZ, rfl⟩
  have hG (g : ℝ≥0 × Ω → ℝ) (hg : g ∈ G) : AEMeasurable g μ ∧ ∀ᵐ z ∂μ, 0 < g z :=
    let h := hκ.clockDeflatorRatesAllDates_pos hg
    ⟨h.1.aemeasurable, h.2⟩
  have hG' (g : ℝ≥0 × Ω → ℝ) (hg : g ∈ G') : AEMeasurable g μ ∧ ∀ᵐ z ∂μ, 0 < g z := by
    obtain ⟨f, hf, rfl⟩ := hg
    exact ⟨(hG f hf).1.const_smul r, (hG f hf).2.mono fun _ h ↦ mul_pos hr h⟩
  have hGn : G' ⊆ nonnegL0 μ := fun g hg ↦ ⟨(hG' g hg).1, (hG' g hg).2.mono fun _ h ↦ h.le⟩
  have hZG' : r • uncurry Z ∈ G' := ⟨uncurry Z, hZG, rfl⟩
  have hC' : C' = r⁻¹ • C := polarL0_smul_set hr
  have hD' : D' = r • D := by
    dsimp only [D', D]
    rw [hC', polarL0_smul_set hri, inv_inv]
  have hC : r • C' = C := by rw [hC', smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have hmem (f : ℝ≥0 × Ω → ℝ) : f ∈ C' ↔ r • f ∈ C := by
    rw [hC']
    refine ⟨?_, fun hf ↦ ⟨r • f, hf, by
      simp only [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]⟩⟩
    rintro ⟨g, hg, rfl⟩
    simpa only [smul_smul, mul_inv_cancel₀ hr.ne', one_smul] using hg
  have hC₁ : (fun _ ↦ 1) ∈ C' := by
    have hf : (fun _ ↦ r) ∈ C := by
      refine (hκ.financesRateAllDates_mul_iff_mem_polar (c := fun _ ↦ r) measurable_const
        (fun _ ↦ hr.le) hZ hS h₀ one_pos).1 ?_
      simpa only [one_mul] using hκ.financesRateAllDates_const hS hr.le (fun n ↦
        (hclock n).mono fun ω hω ↦ calc
          r * κ n ω ≤ r * B := mul_le_mul_of_nonneg_left hω hr.le
          _ ≤ r * max 1 B := mul_le_mul_of_nonneg_left (le_max_right _ _) hr.le
          _ = 1 := inv_mul_cancel₀ hr₀.ne')
    apply (hmem _).2
    rw [show r • (fun _ : ℝ≥0 × Ω ↦ (1 : ℝ)) = (fun _ ↦ r) from funext fun _ ↦ mul_one r]
    exact hf
  have hCD : IsUtilityDualPair μ C' D' :=
    ⟨(polarL0_polarL0_polarL0 hGn).symm, rfl, hC₁, r • uncurry Z,
      subset_polarL0_polarL0 hGn hZG', (hG' _ hZG').2⟩
  have hUp (x : ℝ) : u' x = u (x * r⁻¹) := by
    dsimp only [u', u]
    rw [hC', randomPrimalUtilityValue_smul_set]
  have hVp (y : ℝ) : v' y = v (y * r) := by
    dsimp only [v', v]
    rw [hD', randomDualUtilityValue_smul_set]
  have hUe (x : ℝ) : u x = u' (x * r) := by rw [hUp, mul_assoc, mul_inv_cancel₀ hr.ne', mul_one]
  have hVe (y : ℝ) : v y = v' (y * r⁻¹) := by rw [hVp, mul_assoc, inv_mul_cancel₀ hr.ne', mul_one]
  have hu' (x : ℝ) (hx : 0 < x) : ⊥ < u' x := by rw [hUp]; exact hu _ (mul_pos hx hri)
  have hv' (y : ℝ) (hy : 0 < y) : v' y < ⊤ := by rw [hVp]; exact hv _ (mul_pos hy hr)
  have hInada := hCD.isInadaUtility_randomPrimalUtilityValue hU hu' hv'
  have hDiff := hCD.contDiffOn_randomDualUtilityValue hU hu' hv'
  have hm : MapsTo (fun y : ℝ ↦ y * r⁻¹) (Ioi 0) (Ioi 0) :=
    fun _ hy ↦ mul_pos hy hri
  have hvDiff (y : ℝ) (hy : 0 < y) :
      DifferentiableAt ℝ (fun z ↦ (v' z).toReal) (y * r⁻¹) :=
    (hDiff.differentiableOn one_ne_zero _ (hm hy)).differentiableAt
      (Ioi_mem_nhds (mul_pos hy hri))
  have hvr : (fun y ↦ (v y).toReal) =
      (fun y ↦ (v' y).toReal) ∘ (· * r⁻¹) := funext (fun y ↦ congrArg EReal.toReal (hVe y))
  have hd (y : ℝ) (hy : 0 < y) :
      deriv (fun z ↦ (v z).toReal) y = r⁻¹ * deriv (fun z ↦ (v' z).toReal) (y * r⁻¹) := by
    rw [hvr]
    simpa only [mul_comm, id_eq, one_mul] using ((hvDiff y hy).hasDerivAt.comp y
      ((hasDerivAt_id y).mul_const r⁻¹)).deriv
  have hmix : HasCountableUtilityMixtures μ G' :=
    (hκ.hasCountableUtilityMixtures_clockDeflatorRatesAllDates (P := P) (S := S)).smul r
  refine ⟨fun x hx ↦ ⟨⟨hu x hx, ?_⟩, ?_⟩, fun y hy ↦ ⟨?_, ?_, ?_⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change u x < ⊤
    rw [hUe]
    change randomPrimalUtilityValue μ U C' (x * r) < ⊤
    rw [← hCD.coe_toReal_randomPrimalUtilityValue hU (mul_pos hx hr)
      (hu' _ (mul_pos hx hr)) (hv' 1 one_pos)]
    exact EReal.coe_lt_top _
  · have hx' : 0 < x * r := mul_pos hx hr
    have ho : HasOptionalUtilityOptimum μ (hκ.FinancesRateAllDates P S x) (x * r) U C' := by
      refine hasOptionalUtilityOptimum_of_budget inferInstance hμ hU hx' hCD hu' hv'
        fun f hf hf₀ ↦ ?_
      have hfm : Measurable f := hf
      have he := hκ.financesRateAllDates_mul_iff_mem_polar (c := r • f) (hfm.const_smul r)
        (fun z ↦ mul_nonneg hr.le (hf₀ z)) hZ hS h₀ hx
      simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc] using he.trans (hmem f).symm
    change HasOptionalUtilityOptimum μ (hκ.FinancesRateAllDates P S x) x U C
    rw [← hC]
    exact ho.smul_capital hr (hInada.differentiableAt _ hx')
  · change v y ∈ Ioo ⊥ ⊤
    refine ⟨?_, hv y hy⟩
    rw [hVe]
    exact hCD.bot_lt_randomDualUtilityValue hU one_pos (mul_pos hy hri) (hu' 1 one_pos)
  · change v y = ⨆ x ∈ Ioi (0 : ℝ), u x - ((x * y : ℝ) : EReal)
    rw [hVe]
    change randomDualUtilityValue μ U D' (y * r⁻¹) = _
    rw [hCD.randomDualUtilityValue_eq_iSup hU hu' hv' (mul_pos hy hri)]
    have he (x : ℝ) : u' (x * r) - (((x * r) * (y * r⁻¹) : ℝ) : EReal) =
        u x - ((x * y : ℝ) : EReal) := by
      rw [← hUe, show x * r * (y * r⁻¹) = x * y by field_simp [hr.ne']]
    refine le_antisymm (iSup₂_le fun x hx ↦ ?_) (iSup₂_le fun x hx ↦ ?_)
    · exact le_iSup₂_of_le (x * r⁻¹) (mul_pos hx hri) (by
        rw [← he, mul_assoc x, inv_mul_cancel₀ hr.ne', mul_one])
    · exact le_iSup₂_of_le (x * r) (mul_pos hx hr) (he x).ge
  · change v y = randomDualUtilityValue μ U G y
    rw [hVe]
    change randomDualUtilityValue μ U (polarL0 μ (polarL0 μ G')) (y * r⁻¹) = _
    rw [hCD.randomDualUtilityValue_eq_of_countableMixtures hU hmix hG'
      ⟨r • uncurry Z, hZG'⟩ hu' hv' (mul_pos hy hri)]
    dsimp only [G']
    rw [randomDualUtilityValue_smul_set, mul_assoc, inv_mul_cancel₀ hr.ne', mul_one]
  · change IsInadaUtility (fun x ↦ (u x).toReal)
    rw [show (fun x ↦ (u x).toReal) = (fun x ↦ (u' (r * x)).toReal) from
      funext fun x ↦ by rw [mul_comm r, ← hUe]]
    exact hInada.comp_pos_mul hr
  · rw [hvr]
    exact hDiff.comp (contDiff_id.mul contDiff_const).contDiffOn hm
  · refine ((tendsto_const_mul_atBot_of_pos hri).2
      ((hCD.tendsto_deriv_randomDualUtilityValue_zero hU hu' hv').comp
        (by simpa only [mul_comm r⁻¹] using tendsto_pos_mul_nhdsGT_zero hri))).congr' ?_
    exact Filter.Eventually.mono (@self_mem_nhdsWithin ℝ _ 0 (Ioi 0)) fun y hy ↦ (hd y hy).symm
  · have ht : Tendsto (fun y ↦ r⁻¹ * deriv (fun z ↦ (v' z).toReal) (y * r⁻¹)) atTop
        (𝓝 (r⁻¹ * 0)) := tendsto_const_nhds.mul
      ((hCD.tendsto_deriv_randomDualUtilityValue_atTop hU hu' hv').comp
        ((tendsto_mul_const_atTop_of_pos hri).2 tendsto_id))
    simpa only [mul_zero] using ht.congr'
      ((eventually_gt_atTop (0 : ℝ)).mono fun y hy ↦ (hd y hy).symm)
  · rw [hvr]
    intro p hp q hq hpq
    exact hCD.strictAntiOn_randomDualUtilityValue hU hu' hv' (hm hp) (hm hq)
      (mul_lt_mul_of_pos_right hpq hri)
  · rw [hvr]
    refine ⟨convex_Ioi _, ?_⟩
    intro p hp q hq hpq a b ha hb hab
    have hstrict := hCD.strictConvexOn_randomDualUtilityValue hU hu' hv'
    exact (by
      simpa only [Function.comp_apply, smul_eq_mul, add_mul, mul_assoc] using
        hstrict.2 (hm hp) (hm hq) (fun he ↦ hpq (mul_right_cancel₀ hri.ne' he)) ha hb hab)
  · intro y hy R hR
    have hR' : r • R ∈ D' := hD'.symm ▸ ⟨R, hR, rfl⟩
    have he (z : ℝ≥0 × Ω) : (y * r⁻¹) * (r • R) z = y * R z := by
      simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, inv_mul_cancel_left₀ hr.ne']
    simpa only [he] using hCD.lintegral_negativePart_randomUtilityConjugate_lt_top hU
      one_pos (mul_pos hy hri) (hu' 1 one_pos) hR'

end MathFinLib.IsCadlagIncreasing
