/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib
public import MathFinLibExamples.Applications.FairCoin

/-!
# An unbounded American straddle and a robust coin hedge

The discounted asset is Brownian motion and exercise pays its absolute value. The reward has a
positive upper tail at every finite threshold but an `L²` running norm supremum. The price is
`√(2 T / π)` and the attained martingale dual has that pathwise surplus.

In the second market prices do not move and a coin is revealed at time `1`. Exercise pays the
revealed bit and nothing before reveal. The fair-law value is `1 / 2`, but equivalent pricing
laws can assign probability arbitrarily close to `1` to heads, so the least hedge capital is `1`.

## Main results

* `exercise_unbounded`: the terminal exercise payoff has positive upper tails.
* `americanPrice_eq_and_dual`: the price and the pathwise attainment for the American straddle.
* `coin_exercise_prices_and_hedge`: the fair and robust prices and the attained least coin hedge.

## References

* [Bachelier (1900)][Bachelier1900]
* [L. C. G. Rogers, *Monte Carlo valuation of American options*][Rogers2002]
* [D. O. Kramkov, *Optional decomposition of supermartingales*][Kramkov1996], Theorem 3.3

## Tags

arithmetic Brownian motion, American straddle, martingale duality, MSC 60G40, MSC 91G20
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set MathFinLib.Contracts
open scoped NNReal ENNReal MeasureTheory.Filtration

namespace MathFinLib.Examples.UnboundedExercise

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 m} {B : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}

/-- An arithmetic Brownian asset and a constant numéraire, with the given Brownian filtration. -/
def market (hB : IsFilteredPreBrownian B 𝓕 P) : Market Unit Ω where
  P := P
  𝓕 := 𝓕
  asset _ := B
  numeraire _ _ := 1
  numeraire_pos _ _ := one_pos
  asset_adapted _ := hB.stronglyAdapted
  numeraire_adapted _ := stronglyMeasurable_const

/-- Exercise of the straddle pays the absolute value of the current asset. -/
noncomputable def payoff (t : ℝ≥0) : Payoff Unit :=
  .max (.obs () t) (.sub (.const 0) (.obs () t))

@[simp] theorem exerciseValue (hB : IsFilteredPreBrownian B 𝓕 P) (t : ℝ≥0) (ω : Ω) :
    (market hB).exerciseValue payoff t ω = |B t ω| := by
  simp [market, Market.exerciseValue, Market.deflator, payoff, Payoff.eval, scenarioAt,
    abs_eq_max_neg]

/-- For `T > 0`, no deterministic bound holds even almost surely for the terminal payoff. -/
theorem exercise_unbounded (hB : IsFilteredPreBrownian B 𝓕 P) (hT : 0 < T) (c : ℝ) :
    0 < P {ω | c < (market hB).exerciseValue payoff T ω} := by
  have hL := hB.toIsPreBrownianReal.hasLaw_eval T
  have hm := ((hB.stronglyAdapted T).mono (𝓕.le T)).measurable
  have htail : P (B T ⁻¹' Ioi c) = gaussianReal 0 T (Ioi c) := by
    rw [← hL.map_eq, Measure.map_apply hm measurableSet_Ioi]
  have hpos : 0 < P (B T ⁻¹' Ioi c) := by
    rw [htail, gaussianReal_Ioi_eq_ofReal_Phi hT.ne']
    exact ENNReal.ofReal_pos.2 (Phi_pos _)
  refine hpos.trans_le (measure_mono fun ω hω ↦ ?_)
  rw [mem_ofPred_eq, exerciseValue]
  exact (show c < B T ω from hω).trans_le (le_abs_self _)

variable [IsProbabilityMeasure P]

/-- The unbounded straddle has its terminal Gaussian price. The one-law continuous exercise dual
is attained by a square-integrable martingale with constant pathwise surplus. -/
theorem americanPrice_eq_and_dual [𝓕.IsComplete P] [𝓕.IsRightContinuous]
    (hB : IsFilteredPreBrownian B 𝓕 P) (hBc : ∀ ω, Continuous (B · ω))
    (hinit : ∀ f : Ω → ℝ, StronglyMeasurable[𝓕 0] f → ∃ x, f =ᵐ[P] fun _ ↦ x) :
    (market hB).americanPrice P payoff T = Real.sqrt (2 * T / Real.pi) ∧
    ∃ N : ℝ≥0 → Ω → ℝ, Martingale N 𝓕 P ∧ (∀ ω, IsCadlag (N · ω)) ∧ N 0 = 0 ∧
      MemLp (fun ω ↦ (supUpTo T N ω).toReal) 2 P ∧
      exerciseSurplusSup T ((market hB).exerciseValue payoff) N =ᵐ[P]
        fun _ ↦ Real.sqrt (2 * T / Real.pi) := by
  have : IsFilteredPreBrownian B 𝓕 P := hB
  have hM : Martingale B 𝓕 P := IsPreBrownianReal.isMartingale B 𝓕 P
  let Z : ℝ≥0 → Ω → ℝ := fun t ω ↦ |B t ω|
  have hZ : (market hB).exerciseValue payoff = Z := funext₂ (exerciseValue hB)
  have hZa : StronglyAdapted 𝓕 Z := fun t ↦ (hM.stronglyAdapted t).norm
  have hZc (ω : Ω) : IsCadlag (Z · ω) := (continuous_abs.comp (hBc ω)).isCadlag
  have hB₂ : MemLp (B T) (ENNReal.ofReal 2) P := by
    rw [show ENNReal.ofReal (2 : ℝ) = 2 by norm_num]
    exact (hB.toIsPreBrownianReal.hasLaw_eval T).memLp (memLp_id_gaussianReal 2)
  have hZp : MemLp (fun ω ↦ (supUpTo T Z ω).toReal) (ENNReal.ofReal 2) P := by
    have he : supUpTo T Z = supUpTo T B := by
      funext ω
      simp [supUpTo, Z, ← Real.norm_eq_abs]
    rw [he]
    exact memLp_supUpTo_of_martingale (by norm_num) hM (fun ω ↦ (hBc ω).isCadlag) hB₂
  have hstop (θ : StoppingRule 𝓕 T) : (∫ ω, Z (θ.time ω) ω ∂P) ≤ ∫ ω, Z T ω ∂P := by
    have h := hM.stoppedValue_ae_eq_condExp_of_le_const' (fun ω ↦ (hBc ω).isRightContinuous)
      θ.stopping (fun ω ↦ WithTop.coe_le_coe.2 (θ.le_horizon ω))
    have he := integral_congr_ae (h.mono fun ω hω ↦ congrArg abs hω)
    simp only [stoppedValue, coe_untopA] at he
    change (∫ ω, |B (θ.time ω) ω| ∂P) ≤ ∫ ω, |B T ω| ∂P
    rw [he]
    exact integral_abs_condExp_le (B T)
  have hprice : stoppingValue P 𝓕 Z T = Real.sqrt (2 * T / Real.pi) := by
    have hterm : (∫ ω, Z T ω ∂P) = Real.sqrt (2 * T / Real.pi) := by
      rw [← integral_abs_gaussianReal T]
      exact (hB.toIsPreBrownianReal.hasLaw_eval T).integral_comp (f := fun x ↦ |x|)
        continuous_abs.aestronglyMeasurable
    rw [← hterm]
    exact le_antisymm (stoppingValue_le univ_nonempty fun θ _ ↦ hstop θ)
      (integral_le_stoppingValue (θ := .constant 𝓕 T T le_rfl) (fun θ _ ↦ hstop θ) (mem_univ _))
  obtain ⟨-, V, N, A, -, -, -, hN, hNc, hN0, hNp, -, -, -, -, hS⟩ :=
    stoppingValue_isLeast_exerciseSurplusSup_of_memLp (by norm_num : (1 : ℝ) < 2) hZa hZc hZp hinit
  rw [Market.americanPrice_eq_stoppingValue, hZ]
  refine ⟨hprice, N, hN, hNc, hN0, ?_, hprice ▸ hS⟩
  simpa only [show ENNReal.ofReal (2 : ℝ) = 2 by norm_num] using hNp

/-! ### The fair-law price need not be the robust price -/

/-- The coin is unknown until date `1`, when the entire state is revealed. -/
def coinInformation : Filtration ℝ≥0 (inferInstance : MeasurableSpace Bool) :=
  Market.dateFiltration Bool 1

/-- The listed price is a zero constant: the coin is an untraded source of risk. -/
def coinPrices : Unit → ℝ≥0 → Bool → ℝ := 0

/-- The exercise reward is zero before reveal and one exactly on heads from reveal onward. -/
noncomputable def coinReward (t : ℝ≥0) (b : Bool) : ℝ := if 1 ≤ t ∧ b = true then 1 else 0

/-- Pricing laws for trading through date `1`. -/
noncomputable def coinPricingLaws : Set (Measure Bool) :=
  localMartingaleLaws coinInformation FairCoin.law
    (fun i t ω ↦ coinPrices i (min t 1) ω - coinPrices i 0 ω)

private theorem fair_singleton_ne_zero (b : Bool) : FairCoin.law {b} ≠ 0 := by
  intro h
  have hm := FairCoin.real_singleton b
  rw [measureReal_def, h] at hm
  norm_num at hm

private instance : coinInformation.IsComplete FairCoin.law where
  measurableSet_of_null A hA t := by
    have e : A = ∅ := eq_empty_of_forall_notMem fun b hb ↦ fair_singleton_ne_zero b
      (measure_mono_null (singleton_subset_iff.2 hb) hA)
    rw [e]
    exact @MeasurableSet.empty Bool (coinInformation t)

private theorem coin_information_before {t : ℝ≥0} (ht : t < 1) : coinInformation t = ⊥ :=
  Market.dateFiltration_of_lt ht

private theorem coin_information_after {t : ℝ≥0} (ht : 1 ≤ t) :
    coinInformation t = (inferInstance : MeasurableSpace Bool) :=
  Market.dateFiltration_of_not_lt (not_lt.mpr ht)

private instance : coinInformation.IsRightContinuous where
  RC t := by
    rcases lt_or_ge t 1 with ht | ht
    · obtain ⟨u, htu, hu⟩ := exists_between ht
      rw [Filtration.rightCont_eq_of_neBot_nhdsGT, coin_information_before ht]
      calc
        (⨅ j > t, coinInformation j) ≤ coinInformation u :=
          (iInf_le (fun j : ℝ≥0 ↦ ⨅ _ : j > t, coinInformation j) u).trans
            (iInf_le (fun _ : u > t ↦ coinInformation u) htu)
        _ = ⊥ := coin_information_before hu
    · rw [coin_information_after ht]
      exact coinInformation.rightCont.le t

private theorem coin_initial (f : Bool → ℝ) (hf : StronglyMeasurable[coinInformation 0] f) :
    ∃ x, f =ᵐ[FairCoin.law] fun _ ↦ x := by
  refine ⟨f false, .of_forall fun b ↦ ?_⟩
  have h : MeasurableSet[coinInformation 0] (f ⁻¹' {f false}) :=
    hf.measurable (measurableSet_singleton _)
  rw [coin_information_before zero_lt_one, MeasurableSpace.measurableSet_bot_iff] at h
  rcases h with he | hu
  · have hm : false ∈ f ⁻¹' {f false} := rfl
    rw [he] at hm
    exact (notMem_empty _ hm).elim
  · have hm : b ∈ f ⁻¹' {f false} := hu ▸ mem_univ b
    exact hm

private theorem coin_reward_adapted : StronglyAdapted coinInformation coinReward := fun t ↦ by
  by_cases ht : t < 1
  · have he : coinReward t = fun _ ↦ 0 := funext fun b ↦ by simp [coinReward, not_le.mpr ht]
    rw [he]
    exact stronglyMeasurable_const
  · rw [coin_information_after (le_of_not_gt ht)]
    exact .of_discrete

private theorem coin_reward_cadlag (b : Bool) : IsCadlag (coinReward · b) := by
  cases b
  · simp [coinReward]
  · have h := isCadlag_ite_le ((1 : ℝ≥0) : WithTop ℝ≥0)
    simp only [WithTop.coe_le_coe] at h
    simpa [coinReward] using h

private theorem coin_reward_bounds (t : ℝ≥0) (b : Bool) :
    0 ≤ coinReward t b ∧ coinReward t b ≤ 1 := by
  unfold coinReward
  split_ifs <;> norm_num

/-- With no moving price, every equivalent probability measure is a pricing law. -/
theorem mem_coinPricingLaws_iff (Q : Measure Bool) :
    Q ∈ coinPricingLaws ↔ IsEquivProbMeasure FairCoin.law Q := by
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun _ ↦ ?_⟩⟩
  have := h.isProb
  change IsLocalMartingale (fun (_ : ℝ≥0) (_ : Bool) ↦ (0 : ℝ) - 0) coinInformation Q
  simpa only [sub_zero] using
    isLocalMartingale_const (𝓕 := coinInformation) (P := Q) (ξ := fun _ ↦ 0)
      stronglyMeasurable_const

private theorem coin_pricing_laws_nonempty : coinPricingLaws.Nonempty :=
  ⟨FairCoin.law, (mem_coinPricingLaws_iff _).2 ⟨inferInstance, .rfl, .rfl⟩⟩

private theorem coin_stoppingValue_eq (Q : Measure Bool) [IsProbabilityMeasure Q] :
    stoppingValue Q coinInformation coinReward 1 = Q.real {true} := by
  have hterm : (∫ b, coinReward 1 b ∂Q) = Q.real {true} := by
    rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
    simp [coinReward, smul_eq_mul]
  have hle (θ : StoppingRule coinInformation 1) :
      (∫ b, coinReward (θ.time b) b ∂Q) ≤ ∫ b, coinReward 1 b ∂Q :=
    integral_mono Integrable.of_finite Integrable.of_finite fun b ↦ by
      cases b
      · simp [coinReward]
      · simpa [coinReward] using (coin_reward_bounds (θ.time true) true).2
  rw [← hterm]
  exact le_antisymm (stoppingValue_le univ_nonempty fun θ _ ↦ hle θ)
    (integral_le_stoppingValue (θ := .constant coinInformation 1 1 le_rfl)
      (fun θ _ ↦ hle θ) (mem_univ _))

/-- Every strictly interior heads probability occurs under an equivalent pricing law. -/
theorem exists_coin_price_of_bias {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    ∃ Q ∈ coinPricingLaws, stoppingValue Q coinInformation coinReward 1 = r := by
  let p (b : Bool) : ℝ := if b then r else 1 - r
  have hp (b : Bool) : 0 < p b := by
    cases b
    · exact sub_pos.2 hr'
    · exact hr
  have hsum : ∑ b, p b = 1 := by
    rw [Fintype.sum_bool]
    simp [p]
  obtain ⟨Q, hprob, hQ⟩ := exists_isProbabilityMeasure_real_singleton hp hsum
  have hq (b : Bool) : Q {b} ≠ 0 := fun h ↦ (hp b).ne' <| by
    rw [← hQ b, measureReal_def, h, ENNReal.toReal_zero]
  refine ⟨Q, (mem_coinPricingLaws_iff Q).2 ⟨hprob, ?_, ?_⟩, ?_⟩
  · exact Measure.ae_le_iff_absolutelyContinuous.mp fun s hs ↦
      (ae_iff_forall_of_singleton_ne_zero hq).mpr
        ((ae_iff_forall_of_singleton_ne_zero fair_singleton_ne_zero).mp hs)
  · exact Measure.ae_le_iff_absolutelyContinuous.mp fun s hs ↦
      (ae_iff_forall_of_singleton_ne_zero fair_singleton_ne_zero).mpr
        ((ae_iff_forall_of_singleton_ne_zero hq).mp hs)
  · rw [coin_stoppingValue_eq Q, hQ true]
    rfl

private theorem coin_robust_price :
    sSup ((fun Q ↦ stoppingValue Q coinInformation coinReward 1) '' coinPricingLaws) = 1 := by
  let values := (fun Q ↦ stoppingValue Q coinInformation coinReward 1) '' coinPricingLaws
  have hu : ∀ y ∈ values, y ≤ 1 := by
    rintro _ ⟨Q, hQ, rfl⟩
    have := ((mem_coinPricingLaws_iff Q).1 hQ).isProb
    change stoppingValue Q coinInformation coinReward 1 ≤ 1
    rw [coin_stoppingValue_eq Q, ← probReal_univ (μ := Q)]
    exact measureReal_mono (subset_univ _)
  change sSup values = 1
  refine le_antisymm (csSup_le (coin_pricing_laws_nonempty.image _) hu) ?_
  by_contra h
  have hv : sSup values < 1 := lt_of_not_ge h
  have hm : max 0 (sSup values) < 1 := max_lt zero_lt_one hv
  let r : ℝ := (max 0 (sSup values) + 1) / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hr' : r < 1 := by dsimp [r]; linarith
  obtain ⟨Q, hQ, hval⟩ := exists_coin_price_of_bias hr hr'
  have hle : r ≤ sSup values := le_csSup ⟨1, hu⟩ ⟨Q, hQ, hval⟩
  dsimp only [r] at hle
  linarith [le_max_right (0 : ℝ) (sSup values)]

/-- The fair-law exercise price is one half, but the robust price and the attained least
capital of a predictable integrable hedge are both one. -/
theorem coin_exercise_prices_and_hedge :
    stoppingValue FairCoin.law coinInformation coinReward 1 = 1 / 2 ∧
      sSup ((fun Q ↦ stoppingValue Q coinInformation coinReward 1) '' coinPricingLaws) = 1 ∧
      IsLeast {x : ℝ | ∃ H Y, IsVectorIntegral coinInformation FairCoin.law coinPrices H Y ∧
        ∀ᵐ b ∂FairCoin.law, ∀ t ≤ 1, coinReward t b ≤ x + Y t b} 1 := by
  refine ⟨(coin_stoppingValue_eq _).trans (FairCoin.real_singleton true), coin_robust_price, ?_⟩
  have hS (i : Unit) : IsIntegrator coinInformation FairCoin.law (coinPrices i) :=
    isIntegrator_const (ξ := 0) stronglyMeasurable_zero
  have hSb (i : Unit) : IsLocallyBounded coinInformation FairCoin.law
      (Function.uncurry fun t b ↦ coinPrices i t b - coinPrices i 0 b) :=
    isLocallyBounded_of_bounded (c := 0) fun z ↦ by
      change |(0 : ℝ) - 0| ≤ 0
      simp
  have hb (Q : Measure Bool) (hQ : Q ∈ coinPricingLaws) (θ : StoppingRule coinInformation 1) :
      (∫⁻ b, ENNReal.ofReal (coinReward (θ.time b) b) ∂Q) ≤ ENNReal.ofReal 1 := by
    have := ((mem_coinPricingLaws_iff Q).1 hQ).isProb
    calc
      _ ≤ ∫⁻ _ : Bool, (1 : ℝ≥0∞) ∂Q := lintegral_mono fun b ↦ by
        simpa only [ENNReal.ofReal_one] using
          ENNReal.ofReal_le_ofReal (coin_reward_bounds (θ.time b) b).2
      _ = _ := by rw [lintegral_const, measure_univ, mul_one, ENNReal.ofReal_one]
  have h := stoppingValue_isLeast_integral_hedge_of_lintegral_le hS hSb
    coin_pricing_laws_nonempty coin_initial coin_reward_adapted
    (fun b ↦ (coin_reward_cadlag b).isRightContinuous) (fun t _ b ↦ (coin_reward_bounds t b).1)
    zero_le_one hb
  change IsLeast _ (sSup ((fun Q ↦ stoppingValue Q coinInformation coinReward 1) ''
    coinPricingLaws)) at h
  rwa [coin_robust_price] at h

end MathFinLib.Examples.UnboundedExercise
