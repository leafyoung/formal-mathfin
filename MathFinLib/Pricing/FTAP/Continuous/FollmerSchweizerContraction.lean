/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.FTAP.Continuous.FollmerSchweizerBracket
public import MathFinLib.Probability.Martingales.Semimartingale.KunitaWatanabe
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# The small-energy Föllmer–Schweizer terminal gain

At maturity `T`, use the closed subspace of stochastic integral payoffs measurable at `T`.
The measurability restriction is essential: on a larger ambient probability space a variable
invisible to the entire filtration can belong to `integralSpace` without being a terminal gain.
The bracket with the trade-risk martingale gives a well-defined drift on this subspace. When
`⟨L⟩_T ≤ c < 1`, projection of the claim minus this drift has a unique fixed gain.

## Main definitions

* `terminalIntegralSpace`: the maturity-measurable part of `integralSpace`.
* `follmerSchweizerTerminalDrift`: the terminal bracket drift as a function of the gain payoff.

## Main results

* `follmerSchweizerTerminalDrift_eq`: any square-integrable martingale realization of an input gain
  from zero gives the same drift.
* `lipschitzWith_follmerSchweizerTerminalDrift`: the Lipschitz constant is `√c`.
* `existsUnique_follmerSchweizerTerminalGain`: existence and uniqueness with orthogonal terminal
  residual in the closed maturity gain space.
* `exists_follmerSchweizer_of_smallEnergy`: terminal decomposition for stopped traded
  martingales and bracket-form drift, with a martingale residual orthogonal to the trades.

## References

* [H. Föllmer and M. Schweizer, *Hedging of Contingent Claims*][FollmerSchweizer1991].

## Tags

Föllmer–Schweizer decomposition, terminal gain, fixed point, MSC 91G20, MSC 60G05
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal InnerProductSpace

variable {Ω ι : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsComplete P] [𝓕.IsRightContinuous]
  {S : ι → ℝ≥0 → Ω → ℝ} {L D : ℝ≥0 → Ω → ℝ} {T c : ℝ≥0}

omit [𝓕.IsComplete P] [𝓕.IsRightContinuous] in
variable (P) in
/-- The payoffs of square-integrable stochastic integrals in the maturity σ-algebra. -/
noncomputable def terminalIntegralSpace (hS : ∀ i, IsIntegrator 𝓕 P (S i)) (T : ℝ≥0) :
    Submodule ℝ (Lp ℝ 2 P) := integralSpace P hS ⊓ lpMeas ℝ ℝ (𝓕 T) 2 P

omit [𝓕.IsRightContinuous] in
/-- The terminal gain space is closed in `L²`. -/
theorem isClosed_terminalIntegralSpace (hS : ∀ i, IsIntegrator 𝓕 P (S i)) (T : ℝ≥0) :
    IsClosed (terminalIntegralSpace P hS T : Set (Lp ℝ 2 P)) :=
  (isClosed_integralSpace hS).inter (isClosed_aestronglyMeasurable (𝓕.le T))

variable (hS : ∀ i, IsIntegrator 𝓕 P (S i))

/-- An integral martingale and its scalar bracket drift representing a maturity gain. -/
structure DriftRepresentative (y : terminalIntegralSpace P hS T) where
  /-- Predictable holdings in the traded martingales. -/
  integrand : ι → ℝ≥0 × Ω → ℝ
  /-- The square-integrable stochastic integral of those holdings. -/
  gain : ℝ≥0 → Ω → ℝ
  /-- The predictable cross-bracket of the gain with the trade-risk martingale. -/
  drift : ℝ≥0 → Ω → ℝ
  integral : IsVectorIntegral 𝓕 P S integrand gain
  squareIntegrable : IsSquareIntegrable gain 𝓕 P
  terminal : gain T =ᵐ[P] (y.val : Ω → ℝ)
  bracket : IsPredictableBracket 𝓕 P gain L drift
  memLp : MemLp (drift T) 2 P

variable (hL : IsLocallySquareIntegrable L 𝓕 P) (hLa : StronglyAdapted 𝓕 L)
  (hLc : ∀ ω, IsCadlag (L · ω)) (hD : IsPredictableBracket 𝓕 P L L D)
  (hcap : ∀ᵐ ω ∂P, D T ω ≤ c)

include hL hLa hLc hD hcap in
/-- The terminal difference bound for two martingale gains against the same trade-risk bracket. -/
theorem memLp_terminal_bracket_sub_and_integral_sq_le {Y Z B C : ℝ≥0 → Ω → ℝ}
    (hY : IsSquareIntegrable Y 𝓕 P) (hZ : IsSquareIntegrable Z 𝓕 P)
    (hY0 : ∀ᵐ ω ∂P, Y 0 ω = 0) (hZ0 : ∀ᵐ ω ∂P, Z 0 ω = 0)
    (hB : IsPredictableBracket 𝓕 P Y L B) (hC : IsPredictableBracket 𝓕 P Z L C) :
    MemLp (fun ω ↦ B T ω - C T ω) 2 P ∧
      (∫ ω, (B T ω - C T ω) ^ 2 ∂P) ≤ (c : ℝ) * ∫ ω, (Y T ω - Z T ω) ^ 2 ∂P := by
  have hW := hY.add (hZ.smul (-1))
  obtain ⟨A, -, hA⟩ := exists_isCadlagIncreasing_isPredictableBracket
    hW.isLocallySquareIntegrable hW.martingale.stronglyAdapted hW.cadlag
  have hw0 : ∀ᵐ ω ∂P, (Y + (-1 : ℝ) • Z) 0 ω = 0 := by
    filter_upwards [hY0, hZ0] with ω hw hz
    simp [hw, hz]
  have h := (hB.add_smul_left hC (-1)).memLp_driftIncrement_and_integral_sq_le hA hD hW hw0
    (hL.mono fun _ hz ↦ ⟨hz.martingale, hz.cadlag⟩) hLa hLc
    (isStoppingTime_const 𝓕 (0 : ℝ≥0)) (isStoppingTime_const 𝓕 T)
    (.of_forall fun _ ↦ zero_le) (.of_forall fun _ ↦ le_rfl)
    (hcap.mono fun ω hw ↦ by
      simpa only [stoppedValue_const, hD.finiteVariation.zero, sub_zero] using hw)
  simp only [stoppedValue_const, Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_one_mul,
    ← sub_eq_add_neg, hB.finiteVariation.zero, hC.finiteVariation.zero, sub_self, sub_zero] at h
  refine ⟨h.1, h.2.trans_eq (congrArg ((c : ℝ) * ·) (integral_congr_ae (hw0.mono fun ω hw ↦ ?_)))⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_one_mul, ← sub_eq_add_neg] at hw
  simp only [hw, sub_zero]

include hL hLa hLc hD hcap in
/-- The terminal drift bracket of a square-integrable integral martingale belongs to `L²`
under the cap on trade-risk energy. -/
theorem memLp_terminal_driftBracket {Y B : ℝ≥0 → Ω → ℝ} (hY : IsSquareIntegrable Y 𝓕 P)
    (hY0 : ∀ᵐ ω ∂P, Y 0 ω = 0) (hB : IsPredictableBracket 𝓕 P Y L B) : MemLp (B T) 2 P := by
  have hzero : IsSquareIntegrable (0 : ℝ≥0 → Ω → ℝ) 𝓕 P :=
    isSquareIntegrable_of_ae_eq_condExp (memLp_const (0 : ℝ)) (fun _ ↦ stronglyMeasurable_zero)
      (fun _ ↦ .const) fun t ↦ by
        change (0 : Ω → ℝ) =ᵐ[P] P[0 | 𝓕 t]
        rw [condExp_zero]
  have h0b : IsPredictableBracket 𝓕 P (0 : ℝ≥0 → Ω → ℝ) L 0 :=
    (isPredictableBracket_zero_iff (stronglyMeasurable_zero.mul (hLa 0))).2 (by
      simpa using (isLocalMartingale_const (𝓕 := 𝓕) (P := P)
        (ξ := fun _ ↦ 0) stronglyMeasurable_zero))
  simpa using (memLp_terminal_bracket_sub_and_integral_sq_le hL hLa hLc hD hcap hY hzero hY0
    (.of_forall fun _ ↦ rfl) hB h0b).1

include hL hLa hLc hD hcap in
/-- Choose an integral martingale and bracket drift for a gain in the maturity subspace. -/
noncomputable def driftRepresentative (y : terminalIntegralSpace P hS T) :
    DriftRepresentative (L := L) hS y := by
  classical
  have h : Nonempty (DriftRepresentative (L := L) hS y) := by
    obtain ⟨H, Y, hI, he⟩ := (Submodule.mem_inf.mp y.2).1
    have hY := isSquareIntegrable_of_ae_eq_condExp (Lp.memLp y.val) hI.adapted hI.cadlag he
    have hYT := (he T).trans (condExp_of_aestronglyMeasurable' (𝓕.le T)
      (mem_lpMeas_iff_aestronglyMeasurable.mp (Submodule.mem_inf.mp y.2).2)
      ((Lp.memLp y.val).integrable one_le_two))
    obtain ⟨B, hB⟩ := exists_isPredictableBracket hY.isLocallySquareIntegrable hI.adapted hI.cadlag
      hL hLa hLc
    exact ⟨⟨H, Y, B, hI, hY, hYT, hB,
      memLp_terminal_driftBracket hL hLa hLc hD hcap hY hI.zero_ae_eq hB⟩⟩
  exact Classical.choice h

include hL hLa hLc hD hcap in
/-- On the maturity gain space, take the maturity value of the bracket of the gain martingale
with the trade-risk martingale. The representative-independence theorem below removes the choice
of stochastic integral and of bracket version from the resulting `L²` element. -/
noncomputable def follmerSchweizerTerminalDrift (y : terminalIntegralSpace P hS T) : Lp ℝ 2 P :=
  let r := driftRepresentative hS hL hLa hLc hD hcap y
  r.memLp.toLp (r.drift T)

include hL hLa hLc hD hcap in
/-- The terminal drift is measurable at maturity up to a null set. -/
theorem follmerSchweizerTerminalDrift_aestronglyMeasurable (y : terminalIntegralSpace P hS T) :
    AEStronglyMeasurable[𝓕 T] (follmerSchweizerTerminalDrift hS hL hLa hLc hD hcap y : Ω → ℝ) P :=
  let r := driftRepresentative hS hL hLa hLc hD hcap y
  (r.bracket.finiteVariation.adapted T).aestronglyMeasurable.congr r.memLp.coeFn_toLp.symm

include hL hLa hLc hD hcap in
/-- The terminal drift does not depend on the representative of the gain or on the bracket
version, as long as the gain is a square-integrable martingale from zero with that payoff. -/
theorem follmerSchweizerTerminalDrift_eq (y : terminalIntegralSpace P hS T)
    {Y B : ℝ≥0 → Ω → ℝ} (hY : IsSquareIntegrable Y 𝓕 P) (h0 : ∀ᵐ ω ∂P, Y 0 ω = 0)
    (hYT : Y T =ᵐ[P] (y.val : Ω → ℝ)) (hB : IsPredictableBracket 𝓕 P Y L B)
    (hBT : MemLp (B T) 2 P) :
    follmerSchweizerTerminalDrift hS hL hLa hLc hD hcap y = hBT.toLp (B T) := by
  let r := driftRepresentative hS hL hLa hLc hD hcap y
  obtain ⟨hm, hle⟩ := memLp_terminal_bracket_sub_and_integral_sq_le hL hLa hLc hD hcap
    r.squareIntegrable hY
    r.integral.zero_ae_eq h0 r.bracket hB
  have hz : (∫ ω, (r.gain T ω - Y T ω) ^ 2 ∂P) = 0 := by
    rw [← integral_zero Ω ℝ]
    exact integral_congr_ae ((r.terminal.trans hYT.symm).mono fun ω hw ↦ by simp [hw])
  have hn := norm_sq_toLp hm
  rw [hz, mul_zero, ← hn] at hle
  have hzero : hm.toLp (fun ω ↦ r.drift T ω - B T ω) = 0 :=
    norm_eq_zero.mp (by nlinarith only [hle])
  change r.memLp.toLp _ = hBT.toLp _
  exact sub_eq_zero.mp ((MemLp.toLp_sub r.memLp hBT).symm.trans hzero)

include hL hLa hLc hD hcap in
/-- The terminal drift is `√c`-Lipschitz on the actual maturity gain subspace. -/
theorem lipschitzWith_follmerSchweizerTerminalDrift :
    LipschitzWith (NNReal.sqrt c) (follmerSchweizerTerminalDrift hS hL hLa hLc hD hcap) := by
  refine LipschitzWith.of_dist_le_mul fun y z ↦ ?_
  let r := driftRepresentative hS hL hLa hLc hD hcap y
  let s := driftRepresentative hS hL hLa hLc hD hcap z
  obtain ⟨hm, hle⟩ := memLp_terminal_bracket_sub_and_integral_sq_le hL hLa hLc hD hcap
    r.squareIntegrable
    s.squareIntegrable r.integral.zero_ae_eq s.integral.zero_ae_eq r.bracket s.bracket
  rw [dist_eq_norm, Real.coe_sqrt]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt c.coe_nonneg, dist_eq_norm]
  change ‖r.memLp.toLp _ - s.memLp.toLp _‖ ^ 2 ≤ (c : ℝ) * ‖y.val - z.val‖ ^ 2
  rw [← MemLp.toLp_sub r.memLp s.memLp, norm_sq_toLp (r.memLp.sub s.memLp)]
  simp only [Pi.sub_apply]
  apply hle.trans_eq
  congr 1
  rw [lp_two_norm_sq]
  refine integral_congr_ae ?_
  filter_upwards [r.terminal, s.terminal, Lp.coeFn_sub y.val z.val] with ω hy hz he
  rw [he, Pi.sub_apply, hy, hz]

include hL hLa hLc hD hcap in
/-- For a cap `c < 1` on the trade-risk bracket, exactly one terminal gain has an orthogonal
terminal residual after subtracting its own drift. Projection acts on the closed subspace of
maturity-measurable integral gains, and the map subtracting the drift has Lipschitz constant
`√c` before projection. -/
theorem existsUnique_follmerSchweizerTerminalGain (hc : c < 1) (ξ : Lp ℝ 2 P) :
    ∃! y : terminalIntegralSpace P hS T,
      ξ - follmerSchweizerTerminalDrift hS hL hLa hLc hD hcap y - y.val ∈
        (terminalIntegralSpace P hS T)ᗮ := by
  let G := terminalIntegralSpace P hS T
  let : CompleteSpace G := (isClosed_terminalIntegralSpace hS T).completeSpace_coe
  let F : G → G := fun y ↦ G.orthogonalProjectionOnto
    (ξ - follmerSchweizerTerminalDrift hS hL hLa hLc hD hcap y)
  have hF : ContractingWith (NNReal.sqrt c) F := by
    refine ⟨?_, LipschitzWith.of_dist_le_mul fun y z ↦ ?_⟩
    · rw [← NNReal.coe_lt_coe, Real.coe_sqrt, NNReal.coe_one]
      exact (Real.sqrt_lt' zero_lt_one).2 (by simpa using (NNReal.coe_lt_coe.2 hc))
    · refine ((G.lipschitzWith_orthogonalProjectionOnto.dist_le_mul _ _).trans ?_)
      rw [NNReal.coe_one, one_mul, dist_sub_left]
      exact (lipschitzWith_follmerSchweizerTerminalDrift hS hL hLa hLc hD hcap).dist_le_mul y z
  have hiff (y : G) : Function.IsFixedPt F y ↔
      ξ - follmerSchweizerTerminalDrift hS hL hLa hLc hD hcap y - y.val ∈ Gᗮ := by
    constructor
    · intro hy
      have e : G.starProjection (ξ - follmerSchweizerTerminalDrift hS hL hLa hLc hD hcap y) =
          y.val := congrArg Subtype.val hy
      rw [← e]
      exact G.sub_starProjection_mem_orthogonal _
    · intro hy
      apply Subtype.ext
      exact G.eq_starProjection_of_mem_orthogonal y.property hy
  exact ⟨ContractingWith.fixedPoint F hF, (hiff _).1 hF.fixedPoint_isFixedPt,
    fun _ hy ↦ hF.fixedPoint_unique ((hiff _).2 hy)⟩

omit [𝓕.IsRightContinuous] in
private theorem terminal_gain_mem {H : ι → ℝ≥0 × Ω → ℝ} {Y : ℝ≥0 → Ω → ℝ}
    (hY : IsVectorIntegral 𝓕 P S H Y) (hm : IsSquareIntegrable Y 𝓕 P)
    (hstop : ∀ i, stoppedProcess (S i) (fun _ ↦ (T : WithTop ℝ≥0)) = S i) :
    (hm.memLp_two T).toLp (Y T) ∈ terminalIntegralSpace P hS T := by
  let τ : Ω → WithTop ℝ≥0 := fun _ ↦ T
  have hτ : IsStoppingTime 𝓕 τ := isStoppingTime_const 𝓕 T
  have hs : (fun i ↦ stoppedProcess (S i) τ) = S := funext hstop
  have hcut := (isVectorIntegral_stoppedProcess_iff hS hY.predictable hτ).1
    (by simpa only [hs] using hY)
  have hYstop := hcut.ae_eq (hY.stoppedProcess hτ)
  have he := (hm.memLp_two T).coeFn_toLp
  refine Submodule.mem_inf.mpr ⟨⟨H, Y, hY, fun t ↦ ?_⟩,
    mem_lpMeas_iff_aestronglyMeasurable.mpr
      ((hm.martingale.stronglyAdapted T).aestronglyMeasurable.congr he.symm)⟩
  rcases le_total t T with ht | ht
  · exact (hm.martingale.2 t T ht).symm.trans (condExp_congr_ae he.symm)
  · have hfrozen : Y t =ᵐ[P] Y T := hYstop.mono fun ω hw ↦ by
      simpa only [τ, stoppedProcess_coe_const, min_eq_right ht] using hw t
    exact hfrozen.trans ((condExp_of_stronglyMeasurable (𝓕.le t)
      ((hm.martingale.stronglyAdapted T).mono (𝓕.mono ht))
      (hm.martingale.integrable T)).symm.eventuallyEq.trans (condExp_congr_ae he.symm))

include hS hL hLa hLc hD hcap in
/-- For traded martingales stopped at maturity and satisfying the bracket form of the structure
condition, small trade-risk energy yields a Föllmer–Schweizer decomposition of a maturity-measurable
`L²` claim. The initial value is known at time zero, and the residual is a square-integrable
martingale from zero whose products with the traded martingales are local martingales. -/
theorem exists_follmerSchweizer_of_smallEnergy {C : ι → ℝ≥0 → Ω → ℝ}
    (hC : ∀ i, IsPredictableBracket 𝓕 P (S i) L (C i))
    (hSs : ∀ i, IsLocallySquareIntegrable (S i) 𝓕 P)
    (hstop : ∀ i, stoppedProcess (S i) (fun _ ↦ (T : WithTop ℝ≥0)) = S i)
    (hc : c < 1) (ξ : Lp ℝ 2 P) (hξ : AEStronglyMeasurable[𝓕 T] (ξ : Ω → ℝ) P) :
    ∃ (a : Ω → ℝ) (H : ι → ℝ≥0 × Ω → ℝ) (Y B N : ℝ≥0 → Ω → ℝ),
      StronglyMeasurable[𝓕 0] a ∧ MemLp a 2 P ∧
      IsVectorIntegral 𝓕 P S H Y ∧ IsSquareIntegrable Y 𝓕 P ∧
      IsVectorIntegral 𝓕 P C H B ∧ IsVectorIntegral 𝓕 P (S + C) H (Y + B) ∧
      IsPredictableBracket 𝓕 P Y L B ∧ MemLp (B T) 2 P ∧
      IsSquareIntegrable N 𝓕 P ∧ (∀ᵐ ω ∂P, N 0 ω = 0) ∧
      (∀ i, IsLocalMartingale (fun t ω ↦ N t ω * S i t ω) 𝓕 P) ∧
      ∀ᵐ ω ∂P, ξ ω = a ω + Y T ω + B T ω + N T ω := by
  let G := terminalIntegralSpace P hS T
  let : CompleteSpace G := (isClosed_terminalIntegralSpace hS T).completeSpace_coe
  obtain ⟨y, hy, -⟩ := existsUnique_follmerSchweizerTerminalGain hS hL hLa hLc hD hcap hc ξ
  let η := ξ - follmerSchweizerTerminalDrift hS hL hLa hLc hD hcap y
  have hη : AEStronglyMeasurable[𝓕 T] (η : Ω → ℝ) P :=
    (hξ.sub (follmerSchweizerTerminalDrift_aestronglyMeasurable hS hL hLa hLc hD hcap y)).congr
      (Lp.coeFn_sub _ _).symm
  obtain ⟨V, hV, heV⟩ := exists_isSquareIntegrable_ae_eq_condExp (Lp.memLp η)
    (𝓕 := 𝓕)
  have hVT := (heV T).trans (condExp_of_aestronglyMeasurable' (𝓕.le T) hη
    ((Lp.memLp η).integrable one_le_two))
  have hSa (i : ι) := (hS i).adapted
  have hSc (i : ι) := (hS i).cadlag
  have hSl (i : ι) : IsLocalMartingale (S i) 𝓕 P :=
    (hSs i).mono fun _ h ↦ ⟨h.martingale, h.cadlag⟩
  obtain ⟨H, Y, N, hKW⟩ := exists_isKunitaWatanabeDecomposition hSs hSa hSc hV
  have hY := hKW.isSquareIntegrable_integral
  have hN := hKW.isSquareIntegrable_orthogonal
  let z := (hY.memLp_two T).toLp (Y T)
  have hz : z ∈ G := terminal_gain_mem hS hKW.isVectorIntegral hY hstop
  have hza : ((η - z : Lp ℝ 2 P) : Ω → ℝ) =ᵐ[P] fun ω ↦ V 0 ω + N T ω := by
    filter_upwards [Lp.coeFn_sub η z, (hY.memLp_two T).coeFn_toLp, hVT, hKW.ae_eq]
      with ω hd hz hVt hdec
    rw [hd, Pi.sub_apply, hz, ← hVt, hdec T]
    ring
  have horth : η - z ∈ Gᗮ := by
    refine (Submodule.mem_orthogonal _ _).2 fun w hw ↦ ?_
    let u := driftRepresentative hS hL hLa hLc hD hcap (⟨w, hw⟩ : G)
    have hU := u.squareIntegrable
    have hU0 : P[u.gain T | 𝓕 0] =ᵐ[P] (0 : Ω → ℝ) :=
      (hU.martingale.2 0 T zero_le).trans u.integral.zero_ae_eq
    have hi0 := (hV.memLp_two 0).integrable_mul (hU.memLp_two T)
    have hiN := (hN.memLp_two T).integrable_mul (hU.memLp_two T)
    have hmean : (∫ ω, V 0 ω * u.gain T ω ∂P) = 0 := by
      rw [← integral_mul_condExp_of_integrable (𝓕.le 0) (hU.martingale.integrable T)
        (hV.martingale.stronglyAdapted 0).measurable hi0]
      exact integral_eq_zero_of_ae (hU0.mono fun ω hw' ↦ by simp [hw'])
    rw [inner_eq_integral_mul]
    calc
      _ = ∫ ω, (V 0 * u.gain T) ω + (N T * u.gain T) ω ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [hza, u.terminal] with ω h1 h2
        change w ω * (η - z : Lp ℝ 2 P) ω = V 0 ω * u.gain T ω + N T ω * u.gain T ω
        rw [← h2, h1]
        ring
      _ = 0 := by
        rw [integral_add hi0 hiN]
        simp only [Pi.mul_apply, hmean, hKW.integral_mul_eq_zero hSl hSa hSc u.integral hU T,
          add_zero]
  have hyz : y.val = z :=
    (G.eq_starProjection_of_mem_orthogonal y.property hy).symm.trans
      (G.eq_starProjection_of_mem_orthogonal hz horth)
  have hYT : Y T =ᵐ[P] (y.val : Ω → ℝ) := by
    rw [hyz]
    exact (hY.memLp_two T).coeFn_toLp.symm
  obtain ⟨B, hB⟩ := exists_isPredictableBracket hY.isLocallySquareIntegrable
    hKW.isVectorIntegral.adapted hKW.isVectorIntegral.cadlag hL hLa hLc
  have hBT := memLp_terminal_driftBracket hL hLa hLc hD hcap hY hKW.isVectorIntegral.zero_ae_eq hB
  have hBy := follmerSchweizerTerminalDrift_eq hS hL hLa hLc hD hcap y hY
    hKW.isVectorIntegral.zero_ae_eq hYT hB hBT
  have hI := IsPredictableBracket.isVectorIntegral hC hB hSl hSa hSc
    (hL.mono fun _ h ↦ ⟨h.martingale, h.cadlag⟩) hLa hLc hKW.isVectorIntegral
    (.of_prop ⟨hY.martingale, hY.cadlag⟩)
  refine ⟨V 0, H, Y, B, N, hV.martingale.stronglyAdapted 0, hV.memLp_two 0,
    hKW.isVectorIntegral, hY, hI, hKW.isVectorIntegral.add_integrator hI, hB, hBT, hN,
    hKW.zero_ae_eq, hKW.isLocalMartingale_mul, ?_⟩
  have hηe : (η : Ω → ℝ) =ᵐ[P] fun ω ↦ ξ ω - B T ω := by
    dsimp only [η]
    rw [hBy]
    filter_upwards [Lp.coeFn_sub ξ (hBT.toLp (B T)), hBT.coeFn_toLp] with ω hw hb
    simp only [hw, Pi.sub_apply, hb]
  filter_upwards [hηe, hVT, hKW.ae_eq] with ω he ht hdec
  linarith only [he, ht, hdec T]

end MathFinLib
