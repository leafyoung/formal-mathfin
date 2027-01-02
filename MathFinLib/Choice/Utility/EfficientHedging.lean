/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.AttainableClaims
public import MathFinLib.Pricing.FTAP.SuperhedgingPolar
public import Mathlib.Analysis.Convex.Deriv

/-!
# Efficient hedging under a capital constraint

A trader with discounted capital below the price of a nonnegative claim can replicate a smaller
terminal payment in a complete market. For a convex shortfall loss whose derivative is an increasing
bijection of `[0, ∞)` onto itself, the best payment subtracts the inverse marginal loss at the
scaled pricing density and takes the positive part.

The finite state space gives continuity of the cost as a function of the multiplier and bounds
the multiplier needed to reach zero expenditure. Completeness recovers a trading strategy and
its wealth stays nonnegative at every date because it is a martingale under the pricing law.

## Main definitions

* `efficientShortfallPayoff` is the candidate partial hedge for a given multiplier.

## Main results

* `exists_efficientShortfallPayoff` finds a positive multiplier and minimizes loss at the budget.
* `IsCompleteMarket.exists_efficientShortfallHedge` funds that payoff with a predictable strategy.

## References

* [H. Föllmer and P. Leukert, *Efficient hedging: cost versus shortfall risk*][FollmerLeukert2000],
  section 3.

## Tags

efficient hedging, shortfall risk, complete markets, replication, capital constraint,
MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The claim less the inverse marginal shortfall loss, floored at zero. The multiplier is
applied to the positive pricing density. -/
noncomputable def efficientShortfallPayoff (d : ℝ≥0 ≃o ℝ≥0) (H Z : Ω → ℝ) (y : ℝ≥0) : Ω → ℝ :=
  fun ω ↦ max (H ω - (d.symm (y * (Z ω).toNNReal) : ℝ)) 0

section Payoff

variable [Finite Ω] [MeasurableSingletonClass Ω]
  {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  {H Z : Ω → ℝ} {L : ℝ → ℝ} {d : ℝ≥0 ≃o ℝ≥0} {x : ℝ}

private theorem exists_efficientShortfallPayoff_cost
    (hH : ∀ ω, 0 ≤ H ω) (hZ : ∀ ω, 0 < Z ω)
    (hx : 0 < x) (hunder : x < ∫ ω, H ω ∂Q) (d : ℝ≥0 ≃o ℝ≥0) :
    ∃ y : ℝ≥0, 0 < y ∧ (∫ ω, efficientShortfallPayoff d H Z y ω ∂Q) = x := by
  classical
  let _ := Fintype.ofFinite Ω
  let cost (y : ℝ≥0) := ∫ ω, efficientShortfallPayoff d H Z y ω ∂Q
  have hcont : Continuous cost := by
    have hsum (y : ℝ≥0) :
        cost y = ∑ ω, Q.real {ω} * efficientShortfallPayoff d H Z y ω := by
      change (∫ ω, efficientShortfallPayoff d H Z y ω ∂Q) = _
      rw [integral_fintype Integrable.of_finite]
      simp only [smul_eq_mul]
    rw [show cost = _ from funext hsum]
    exact continuous_finsetSum _ fun ω _ ↦ continuous_const.mul <|
      (continuous_const.sub (NNReal.continuous_coe.comp
        (d.symm.continuous.comp (continuous_id.mul continuous_const)))).max continuous_const
  have h0 : cost 0 = ∫ ω, H ω ∂Q := by
    have hd0 : d.symm 0 = 0 := d.symm.map_bot
    simp [cost, efficientShortfallPayoff, hd0, max_eq_left (hH _)]
  let b : ℝ≥0 := ∑ ω, d (H ω).toNNReal / (Z ω).toNNReal
  have hb : cost b = 0 := by
    have hzero (ω : Ω) : efficientShortfallPayoff d H Z b ω = 0 := by
      have hzz : (Z ω).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr (hZ ω)).ne'
      have hsum : d (H ω).toNNReal / (Z ω).toNNReal ≤ b := by
        unfold b
        exact Finset.single_le_sum (f := fun a ↦ d (H a).toNNReal / (Z a).toNNReal)
          (fun _ _ ↦ bot_le) (Finset.mem_univ ω)
      have hle : d (H ω).toNNReal ≤ b * (Z ω).toNNReal :=
        (div_le_iff₀ (pos_iff_ne_zero.mpr hzz)).mp hsum
      have hHle := d.symm.monotone hle
      rw [OrderIso.symm_apply_apply] at hHle
      have hcoe := NNReal.coe_le_coe.mpr hHle
      rw [Real.coe_toNNReal _ (hH ω)] at hcoe
      exact max_eq_right (sub_nonpos.mpr hcoe)
    simp [cost, hzero]
  obtain ⟨y, -, hy⟩ := intermediate_value_Icc' (show 0 ≤ b from bot_le) hcont.continuousOn
    (show x ∈ Icc (cost b) (cost 0) from ⟨by rw [hb]; exact hx.le, by rw [h0]; exact hunder.le⟩)
  refine ⟨y, pos_iff_ne_zero.mpr ?_, hy⟩
  intro hy0
  rw [hy0, h0] at hy
  linarith

/-- The efficient payoff spends the capital and minimizes expected convex loss of positive
shortfall over all nonnegative payoffs within the same pricing budget. The order isomorphism
`d` describes the marginal loss on nonnegative shortfalls. -/
theorem exists_efficientShortfallPayoff (hH : ∀ ω, 0 ≤ H ω) (hZ : ∀ ω, 0 < Z ω)
    (hQ : P.withDensity (fun ω ↦ ENNReal.ofReal (Z ω)) = Q)
    (hL : ConvexOn ℝ (Ici 0) L) (hd : ∀ a : ℝ≥0, HasDerivAt L (d a : ℝ) a)
    (hx : 0 < x) (hunder : x < ∫ ω, H ω ∂Q) :
    ∃ y : ℝ≥0, 0 < y ∧
      let V := efficientShortfallPayoff d H Z y
      (∫ ω, V ω ∂Q) = x ∧
        ∀ W : Ω → ℝ, (∀ ω, 0 ≤ W ω) → (∫ ω, W ω ∂Q) ≤ x →
          (∫ ω, L (max (H ω - V ω) 0) ∂P) ≤ ∫ ω, L (max (H ω - W ω) 0) ∂P := by
  obtain ⟨y, hy, hVcost⟩ := exists_efficientShortfallPayoff_cost hH hZ hx hunder d
  let V := efficientShortfallPayoff d H Z y
  have htangent (a b : ℝ≥0) : L a + (d a : ℝ) * ((b : ℝ) - a) ≤ L b := by
    rcases lt_trichotomy a b with hab | rfl | hba
    · have hab' : (a : ℝ) < b := hab
      have h := hL.le_slope_of_hasDerivAt a.coe_nonneg b.coe_nonneg hab' (hd a)
      rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hab')] at h
      linarith
    · simp
    · have hba' : (b : ℝ) < a := hba
      have h := hL.slope_le_of_hasDerivAt b.coe_nonneg a.coe_nonneg hba' (hd a)
      rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hba')] at h
      linarith
  have hWeighted (f : Ω → ℝ) : (∫ ω, f ω * Z ω ∂P) = ∫ ω, f ω ∂Q := by
    have h := setIntegral_withDensity_ofReal (μ := P)
      (measurable_of_finite Z).aestronglyMeasurable (fun ω ↦ (hZ ω).le) f MeasurableSet.univ
    simpa only [Measure.restrict_univ, hQ] using h.symm
  refine ⟨y, hy, hVcost, fun W hW hWcost ↦ ?_⟩
  have hpoint (ω : Ω) :
      L (max (H ω - V ω) 0) + ((y : ℝ) * (V ω - W ω)) * Z ω ≤
        L (max (H ω - W ω) 0) := by
    let u := d.symm (y * (Z ω).toNNReal)
    let a := (max (H ω - V ω) 0).toNNReal
    let b := (max (H ω - W ω) 0).toNNReal
    have hu : (d u : ℝ) = (y : ℝ) * Z ω := by
      simp [u, Real.coe_toNNReal _ (hZ ω).le]
    have ha : (a : ℝ) = max (H ω - V ω) 0 := Real.coe_toNNReal _ (le_max_right _ _)
    have hb : (b : ℝ) = max (H ω - W ω) 0 := Real.coe_toNNReal _ (le_max_right _ _)
    have hva : V ω = max (H ω - (u : ℝ)) 0 := rfl
    have htan := htangent a b
    rw [ha, hb] at htan
    refine le_trans ?_ htan
    apply add_le_add_right
    by_cases h : (u : ℝ) ≤ H ω
    · have hv : V ω = H ω - u := by rw [hva, max_eq_left (sub_nonneg.mpr h)]
      have ha' : max (H ω - V ω) 0 = (u : ℝ) := by
        rw [hv, sub_sub_cancel, max_eq_left u.coe_nonneg]
      have hau : a = u := NNReal.eq (ha.trans ha')
      rw [hau, hu, ha', hv]
      rw [mul_assoc, mul_comm _ (Z ω), ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith [le_max_left (H ω - W ω) 0])
        (mul_nonneg y.coe_nonneg (hZ ω).le)
    · have hv : V ω = 0 := by rw [hva, max_eq_right (by linarith)]
      have haH : (a : ℝ) = H ω := by rw [ha, hv, sub_zero, max_eq_left (hH ω)]
      have had : (d a : ℝ) ≤ (y : ℝ) * Z ω := by
        rw [← hu]
        have hau : (a : ℝ) ≤ u := by rw [haH]; exact le_of_not_ge h
        exact NNReal.coe_le_coe.mpr (d.monotone (NNReal.coe_le_coe.mp hau))
      have hlow : -W ω ≤ (b : ℝ) - a := by
        rw [hb, haH]
        linarith [le_max_left (H ω - W ω) 0]
      rw [hv, zero_sub]
      calc
        (y : ℝ) * -W ω * Z ω ≤ (d a : ℝ) * -W ω := by
          nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr had) (neg_nonpos.mpr (hW ω))]
        _ ≤ (d a : ℝ) * ((b : ℝ) - a) := mul_le_mul_of_nonneg_left hlow (d a).coe_nonneg
        _ = _ := by rw [ha, hb, hv]
  have hi := integral_mono (μ := P) Integrable.of_finite Integrable.of_finite hpoint
  rw [integral_add Integrable.of_finite Integrable.of_finite, hWeighted, integral_const_mul,
    integral_sub Integrable.of_finite Integrable.of_finite, hVcost] at hi
  linarith [mul_nonneg y.coe_nonneg (sub_nonneg.mpr hWcost)]

end Payoff

section Trading

variable [Finite Ω] [MeasurableSingletonClass Ω]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {P Q : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℕ mΩ}
  {S : ℕ → Ω → F} {T : ℕ} {H : Ω → ℝ} {L : ℝ → ℝ} {d : ℝ≥0 ≃o ℝ≥0} {x : ℝ}

omit [IsProbabilityMeasure P] in
private theorem IsCompleteMarket.exists_funded_payoff
    (hC : IsCompleteMarket 𝓕 P S T) (hQ : IsEMM 𝓕 P S T Q) (hT : 𝓕 T = mΩ)
    {V : Ω → ℝ} (hV : ∀ ω, 0 ≤ V ω) (hVcost : (∫ ω, V ω ∂Q) = x) :
    ∃ φ : ℕ → Ω → F, (∀ i < T, StronglyMeasurable[𝓕 i] (φ (i + 1))) ∧
      (∃ K : ℝ, ∀ n ≤ T, ∀ ω, ‖φ n ω‖ ≤ K) ∧
      (∀ n ≤ T, 0 ≤ᵐ[P] fun ω ↦ x + martingaleTransform φ S n ω) ∧
      V =ᵐ[P] fun ω ↦ x + martingaleTransform φ S T ω := by
  have := hQ.isProb
  have hm : StronglyMeasurable[𝓕 T] V := by
    rw [hT]
    exact (measurable_of_finite V).stronglyMeasurable
  obtain ⟨K, hK⟩ := (Set.finite_range fun ω ↦ |V ω|).bddAbove
  obtain ⟨c, φ, hφ, hφbdd, hrep⟩ := hC V hm ⟨K, fun ω ↦ hK (Set.mem_range_self ω)⟩
  have hc := integral_eq_of_replicates hQ.ac Integrable.of_finite
    (hQ.integral_martingaleTransform hφ hφbdd) hrep
  rw [hVcost] at hc
  subst c
  obtain ⟨G, hG, he⟩ := hQ.exists_martingale_gains_eq_through_horizon hφ hφbdd
  let W (n : ℕ) (ω : Ω) := x + G n ω
  have hW : Martingale W 𝓕 Q := (martingale_const 𝓕 Q x).add hG
  have hterminal : V =ᵐ[Q] W T := by
    simpa only [W, he T le_rfl] using hQ.ac.ae_eq hrep
  have hWpos : 0 ≤ᵐ[Q] W T := by
    filter_upwards [hterminal] with ω hω
    change (0 : ℝ) ≤ W T ω
    rw [← hω]
    exact hV ω
  refine ⟨φ, hφ, hφbdd, fun n hn ↦ ?_, hrep⟩
  have hp : 0 ≤ᵐ[Q] W n :=
    (condExp_nonneg (m := 𝓕 n) hWpos).trans_eq (hW.condExp_ae_eq hn)
  filter_upwards [hQ.ac'.ae_le hp] with ω hω
  change (0 : ℝ) ≤ W n ω at hω
  change (0 : ℝ) ≤ x + martingaleTransform φ S n ω
  simpa only [W, he n hn] using hω

/-- A finite complete market attains the efficient shortfall hedge at the specified discounted
capital. The trading strategy stays solvent at all dates and delivers the explicit optimizer. -/
theorem IsCompleteMarket.exists_efficientShortfallHedge
    (hC : IsCompleteMarket 𝓕 P S T) (hQ : IsEMM 𝓕 P S T Q)
    (hT : 𝓕 T = mΩ) (hP : ∀ ω, 0 < P {ω}) (hH : ∀ ω, 0 ≤ H ω)
    (hL : ConvexOn ℝ (Ici 0) L) (hd : ∀ a : ℝ≥0, HasDerivAt L (d a : ℝ) a)
    (hx : 0 < x) (hunder : x < ∫ ω, H ω ∂Q) :
    ∃ (Z : Ω → ℝ) (y : ℝ≥0), (∀ ω, 0 < Z ω) ∧ 0 < y ∧
      P.withDensity (fun ω ↦ ENNReal.ofReal (Z ω)) = Q ∧
      let V := efficientShortfallPayoff d H Z y
      (∫ ω, V ω ∂Q) = x ∧
      (∃ φ : ℕ → Ω → F, (∀ i < T, StronglyMeasurable[𝓕 i] (φ (i + 1))) ∧
        (∃ K : ℝ, ∀ n ≤ T, ∀ ω, ‖φ n ω‖ ≤ K) ∧
        (∀ n ≤ T, 0 ≤ᵐ[P] fun ω ↦ x + martingaleTransform φ S n ω) ∧
        V =ᵐ[P] fun ω ↦ x + martingaleTransform φ S T ω) ∧
      ∀ W : Ω → ℝ, (∀ ω, 0 ≤ W ω) → (∫ ω, W ω ∂Q) ≤ x →
          (∫ ω, L (max (H ω - V ω) 0) ∂P) ≤ ∫ ω, L (max (H ω - W ω) 0) ∂P := by
  have := hQ.isProb
  obtain ⟨Z, hZ, hZpos⟩ := exists_mem_lawDensities_pos
    (𝒬 := {Q}) (mem_singleton Q) hQ.toIsEquivProbMeasure
  have hZeq : P.withDensity (fun ω ↦ ENNReal.ofReal (Z ω)) = Q := mem_singleton_iff.mp hZ.2
  have hZpos' := (ae_iff_forall_of_singleton_ne_zero (fun ω ↦ (hP ω).ne')).mp hZpos
  obtain ⟨y, hy, hVcost, hOpt⟩ :=
    exists_efficientShortfallPayoff hH hZpos' hZeq hL hd hx hunder
  exact ⟨Z, y, hZpos', hy, hZeq, hVcost,
    hC.exists_funded_payoff hQ hT (fun _ ↦ le_max_right _ _) hVcost, hOpt⟩

end Trading

end MathFinLib
