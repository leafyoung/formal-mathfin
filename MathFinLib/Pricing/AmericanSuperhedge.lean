/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.AmericanPrice
public import MathFinLib.Pricing.FTAP.Continuous.OptionalDecomposition
public import BrownianMotion.StochasticIntegral.OptionalSampling

/-!
# Continuous-time American superhedges and martingale dual bounds

A trader can stop an admissible strategy on exercise. Its stopped gain therefore has nonpositive
mean under every separating law, which bounds the American price by the capital of the hedge.
Conversely an adapted right-continuous majorant that is a supermartingale under all local pricing
laws, of which there is at least one, has a trading superhedge when the deflated prices are
continuous and the majorant is bounded below. We also give the martingale dual bound and its
equality condition at a contact time.

## Main results

* `stoppingValue_le_martingale_bound`, `stoppingValue_eq_of_martingale_contact`: an integrable
  pathwise bound on reward less martingale gain bounds the value, with equality at contact.
* `IsAdmissibleIntegral.stoppingRule_mem`: exercising preserves admissibility of the stopped gain.
* `Market.americanPrice_le_hedge`: the cost bound for a trading hedge.
* `Market.exists_american_hedge_of_supermartingale_majorant`: a predictable trading strategy
  covers every exercise date from the initial value of the majorant.

## References

* [L. C. G. Rogers, *Monte Carlo valuation of American options*][Rogers2002]
* [Kramkov, *Optional decomposition of supermartingales and hedging contingent claims*][Kramkov1996]

## Tags

American option, optional stopping, superhedging, martingale duality, MSC 60G40, MSC 91G20
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Set Contracts
open scoped NNReal

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}
  {T : ℝ≥0} {Z N : ℝ≥0 → Ω → ℝ}

private theorem stopped_mean [IsProbabilityMeasure P] (hN : Martingale N 𝓕 P)
    (hr : ∀ ω, IsRightContinuous (N · ω)) (h0 : N 0 =ᵐ[P] 0) (θ : StoppingRule 𝓕 T) :
    Integrable (fun ω ↦ N (θ.time ω) ω) P ∧ (∫ ω, N (θ.time ω) ω ∂P) = 0 := by
  have hτ (ω : Ω) : (θ.time ω : WithTop ℝ≥0) ≤ T := WithTop.coe_le_coe.mpr (θ.le_horizon ω)
  have he := hN.stoppedValue_ae_eq_condExp_of_le_const' hr θ.stopping hτ
  change (fun ω ↦ N (θ.time ω) ω) =ᵐ[P] P[N T | θ.stopping.measurableSpace] at he
  refine ⟨integrable_condExp.congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_condExp θ.stopping.measurableSpace_le]
  have hmean := hN.setIntegral_eq (zero_le (a := T)) MeasurableSet.univ
  rw [setIntegral_univ, setIntegral_univ, integral_congr_ae h0] at hmean
  simpa using hmean.symm

private theorem mean_le_bound [IsProbabilityMeasure P] (hN : Martingale N 𝓕 P)
    (hr : ∀ ω, IsRightContinuous (N · ω)) (h0 : N 0 =ᵐ[P] 0)
    {U : Ω → ℝ} (hU : Integrable U P) (h : ∀ᵐ ω ∂P, ∀ t ≤ T, Z t ω - N t ω ≤ U ω)
    (θ : StoppingRule 𝓕 T) (hi : Integrable (fun ω ↦ Z (θ.time ω) ω) P) :
    (∫ ω, Z (θ.time ω) ω ∂P) ≤ ∫ ω, U ω ∂P := by
  obtain ⟨hiN, hz⟩ := stopped_mean hN hr h0 θ
  have hb := integral_mono_ae (hi.sub hiN) hU (h.mono fun ω hw ↦ hw _ (θ.le_horizon ω))
  simpa only [Pi.sub_apply, integral_sub hi hiN, hz, sub_zero] using hb

/-- A right-continuous martingale starting at zero can be subtracted from the rewards before
taking a pathwise upper bound. The stopped rewards and the bound are integrable. -/
theorem stoppingValue_le_martingale_bound [IsProbabilityMeasure P] (hN : Martingale N 𝓕 P)
    (hr : ∀ ω, IsRightContinuous (N · ω)) (h0 : N 0 =ᵐ[P] 0)
    (hi : ∀ θ : StoppingRule 𝓕 T, Integrable (fun ω ↦ Z (θ.time ω) ω) P)
    {U : Ω → ℝ} (hU : Integrable U P) (h : ∀ᵐ ω ∂P, ∀ t ≤ T, Z t ω - N t ω ≤ U ω) :
    stoppingValue P 𝓕 Z T ≤ ∫ ω, U ω ∂P :=
  stoppingValue_le univ_nonempty fun θ _ ↦ mean_le_bound hN hr h0 hU h θ (hi θ)

/-- When the bound is met at a stopping rule, the martingale certificate attains the stopping
value. A constant certificate then equals the American stopping value. -/
theorem stoppingValue_eq_of_martingale_contact [IsProbabilityMeasure P] (hN : Martingale N 𝓕 P)
    (hr : ∀ ω, IsRightContinuous (N · ω)) (h0 : N 0 =ᵐ[P] 0)
    (hi : ∀ θ : StoppingRule 𝓕 T, Integrable (fun ω ↦ Z (θ.time ω) ω) P)
    {U : Ω → ℝ} (hU : Integrable U P) (h : ∀ᵐ ω ∂P, ∀ t ≤ T, Z t ω - N t ω ≤ U ω)
    (θ : StoppingRule 𝓕 T) (he : ∀ᵐ ω ∂P, Z (θ.time ω) ω - N (θ.time ω) ω = U ω) :
    stoppingValue P 𝓕 Z T = ∫ ω, U ω ∂P := by
  refine le_antisymm (stoppingValue_le_martingale_bound hN hr h0 hi hU h) ?_
  obtain ⟨hiN, hz⟩ := stopped_mean hN hr h0 θ
  rw [← integral_congr_ae he, integral_sub (hi θ) hiN, hz, sub_zero]
  exact integral_le_stoppingValue (fun η _ ↦ mean_le_bound hN hr h0 hU h η (hi η)) (mem_univ θ)

/-- If the stopping value is the initial value of a dominating envelope with a true martingale
gain and nonnegative consumption, it is the least expected pathwise upper bound over all
martingale gains. Optimal exercise need not be attained. -/
theorem stoppingValue_isLeast_dual_of_decomposition [IsProbabilityMeasure P]
    (hi : ∀ θ : StoppingRule 𝓕 T, Integrable (fun ω ↦ Z (θ.time ω) ω) P)
    {V A : ℝ≥0 → Ω → ℝ} {v : ℝ} (hv : stoppingValue P 𝓕 Z T = v)
    (hN : Martingale N 𝓕 P) (hr : ∀ ω, IsRightContinuous (N · ω)) (h0 : N 0 =ᵐ[P] 0)
    (hd : ∀ᵐ ω ∂P, ∀ t ≤ T, Z t ω ≤ V t ω)
    (hdec : ∀ᵐ ω ∂P, ∀ t ≤ T, V t ω = v + N t ω - A t ω ∧ 0 ≤ A t ω) :
    IsLeast {v' : ℝ | ∃ (L : ℝ≥0 → Ω → ℝ) (U : Ω → ℝ), Martingale L 𝓕 P ∧
      (∀ ω, IsRightContinuous (L · ω)) ∧ L 0 =ᵐ[P] 0 ∧ Integrable U P ∧
      (∀ᵐ ω ∂P, ∀ t ≤ T, Z t ω - L t ω ≤ U ω) ∧ (∫ ω, U ω ∂P) = v'}
      (stoppingValue P 𝓕 Z T) := by
  constructor
  · refine ⟨N, fun _ ↦ v, hN, hr, h0, integrable_const _, ?_, by simp [hv]⟩
    filter_upwards [hd, hdec] with ω h1 h2 t ht
    obtain ⟨he, ha⟩ := h2 t ht
    linarith [h1 t ht]
  · rintro _ ⟨L, U, hL, hLc, hL0, hU, h, rfl⟩
    exact stoppingValue_le_martingale_bound hL hLc hL0 hi hU h

variable {ι : Type*} [Fintype ι]

/-- Stopping an admissible integral at exercise produces a terminal gain in the original market. -/
theorem IsAdmissibleIntegral.stoppingRule_mem [IsFiniteMeasure P] [𝓕.IsComplete P]
    {S : ι → ℝ≥0 → Ω → ℝ} {a : ℝ} {Y : ℝ≥0 → Ω → ℝ}
    (hY : IsAdmissibleIntegral 𝓕 P S T a Y) (θ : StoppingRule 𝓕 T) :
    (fun ω ↦ Y (θ.time ω) ω) ∈ admissibleGains 𝓕 P S T := by
  obtain ⟨H, hH⟩ := hY.exists_integrand
  refine ⟨a, _, ⟨⟨_, hH.stoppedProcess θ.stopping⟩, ?_⟩, ?_⟩
  · filter_upwards [hY.le] with ω hw t ht
    rw [stoppedProcess_coe]
    exact hw _ ((min_le_left _ _).trans ht)
  · funext ω
    rw [stoppedProcess_coe, min_eq_right (θ.le_horizon ω)]

namespace Market

variable {M : Market ι Ω} [IsProbabilityMeasure M.P] [M.𝓕.IsComplete M.P]
  {g : ℝ≥0 → Payoff ι} {x a : ℝ}

/-- Under a separating law the price is at most the initial capital of any admissible hedge
covering the deflated exercise stream in the same units. The normalized market interpretation
sets initial numéraire to one. -/
theorem americanPrice_le_hedge {Q : Measure Ω}
    (hQ : Q ∈ Payoff.separatingLaws M.P (M.admissibleGains T))
    {Y : ℝ≥0 → Ω → ℝ} (hY : IsAdmissibleIntegral M.𝓕 M.P (M.priceGain T) T a Y)
    (hi : ∀ θ : StoppingRule M.𝓕 T, Integrable (fun ω ↦ M.exerciseValue g (θ.time ω) ω) Q)
    (hh : ∀ᵐ ω ∂M.P, ∀ t ≤ T, M.exerciseValue g t ω ≤ x + Y t ω) :
    M.americanPrice Q g T ≤ x := by
  have := hQ.1.isProb
  apply americanPrice_le
  intro θ
  obtain ⟨hI, hmean⟩ := hQ.2 _ (hY.stoppingRule_mem θ)
  have hb := integral_mono_ae (hi θ) ((integrable_const x).add hI)
    (hQ.1.ac.ae_le (hh.mono fun ω hw ↦ hw _ (θ.le_horizon ω)))
  simp only [Pi.add_apply, integral_add (integrable_const x) hI, integral_const, probReal_univ,
    one_smul] at hb
  linarith

/-- An optional decomposition of a majorant gives an admissible hedge. Its deterministic
loss bound is initial capital less the floor of the majorant. -/
theorem exists_american_hedge_of_supermartingale_majorant
    (hc : ∀ i ω, ContinuousOn (fun t ↦ M.deflated i t ω) (Icc 0 T))
    (hQ : (M.localPricingLaws T).Nonempty) {V : ℝ≥0 → Ω → ℝ} (ha : StronglyAdapted M.𝓕 V)
    (hr : ∀ ω, IsRightContinuous (V · ω)) {b : ℝ}
    (hb : ∀ᵐ ω ∂M.P, ∀ t ≤ T, b ≤ V t ω) (h0 : V 0 =ᵐ[M.P] fun _ ↦ x)
    (hs : ∀ Q ∈ M.localPricingLaws T, Supermartingale (fun t ↦ V (min t T)) M.𝓕 Q)
    (hd : ∀ᵐ ω ∂M.P, ∀ t ≤ T, M.exerciseValue g t ω ≤ V t ω) :
    ∃ Y, IsAdmissibleIntegral M.𝓕 M.P (M.priceGain T) T (x - b) Y ∧
      ∀ᵐ ω ∂M.P, ∀ t ≤ T, M.exerciseValue g t ω ≤ x + Y t ω := by
  obtain ⟨_, H, Y, C, hY, hC, he⟩ := (forall_supermartingale_iff_exists_optionalDecomposition
    hc hQ ha hr (fun t ht ↦ hb.mono fun _ hw ↦ hw t ht)).1 hs
  have hle : ∀ᵐ ω ∂M.P, ∀ t ≤ T, V t ω ≤ x + Y t ω := by
    filter_upwards [he, h0] with ω hw hz t ht
    have hn : C 0 ω ≤ C t ω := hC.mono ω (zero_le (a := t))
    rw [hC.zero] at hn
    rw [hw t ht, hz]
    linarith
  refine ⟨Y, ⟨⟨H, hY⟩, ?_⟩, ?_⟩
  · filter_upwards [hb, hle] with ω hw hv t ht
    linarith [hw t ht, hv t ht]
  · filter_upwards [hd, hle] with ω hw hv t ht
    exact (hw t ht).trans (hv t ht)

end Market

end MathFinLib
