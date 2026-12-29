/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# Pricing and funding in a three-state market

A discounted stock trades at 1 today and ends at 0, 1, or 2. For any full-support reference law,
the possible martingale prices of the strike-1 call form the interval (0, 1/2). The lower and
upper endpoints differ, so stock and cash cannot replicate the call. The range is exact because
the equivalent martingale measures have masses (p, 1 - 2p, p), and the call pays 1 only in the
last state. With the strike-1 straddle trading at 1/2, buy half a share and half a straddle
and borrow 1/2 in cash. The two purchases cost 3/4, so this hedge requires 1/4 of initial
capital. Every equivalent martingale measure then prices the call at 1/4.

Cash and stock fail the local spanning test at the initial node. The straddle adds an
independent payoff, and the three successor vectors of the stock and straddle are affinely
independent. The local completeness theorem then gives a predictable hedge for every terminal
payoff, financed at its expectation under the law with masses `(1/4, 1/2, 1/4)`.

With stock and cash alone, consider consuming one now and the strike-one call payoff at
date one, at zero interest, and leaving at least one as bequest. The budget theorem gives
`5/2` as the least initial capital. Every equivalent martingale measure values the plan
strictly below that amount.

The prices are illustrative. The market has one trading period and frictionless trading in cash
and the quoted instruments. The example imports the public library umbrella.
-/

@[expose] public section

namespace MathFinLib.Examples.Attainability

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

/-- The discounted stock price, with the terminal price frozen after date 1. -/
noncomputable def stock (t : ℕ) (ω : Fin 3) : ℝ :=
  if t = 0 then 1 else ![0, 1, 2] ω

/-- Discounted payoff of the European call with strike 1. -/
noncomputable def callPayoff (ω : Fin 3) : ℝ :=
  max (stock 1 ω - 1) 0

private theorem stock_adapted : StronglyAdapted (Filtration.twoStep (Fin 3)) stock := by
  intro t
  by_cases ht : t = 0
  · subst t
    change StronglyMeasurable[Filtration.twoStep (Fin 3) 0] (fun _ : Fin 3 ↦ (1 : ℝ))
    exact stronglyMeasurable_const
  · rw [Filtration.twoStep_of_ne_zero ht]
    exact (measurable_of_finite _).stronglyMeasurable

private theorem call_integral (Q : Measure (Fin 3)) [IsProbabilityMeasure Q] :
    ∫ ω, callPayoff ω ∂Q = Q.real {2} := by
  rw [integral_fintype Integrable.of_finite, Fin.sum_univ_three]
  norm_num [callPayoff, stock]

private theorem exists_call_emm {P : Measure (Fin 3)} (hP : ∀ ω, 0 < P {ω})
    {p : ℝ} (hp : p ∈ Set.Ioo 0 (1 / 2)) :
    ∃ Q, IsEMM (Filtration.twoStep (Fin 3)) P stock 1 Q ∧ ∫ ω, callPayoff ω ∂Q = p := by
  let q : Fin 3 → ℝ := ![p, 1 - 2 * p, p]
  have hq (i : Fin 3) : 0 < q i := by
    fin_cases i
    · exact hp.1
    · change 0 < 1 - 2 * p
      linarith [hp.2]
    · exact hp.1
  have hsum : ∑ i, q i = 1 := by
    rw [Fin.sum_univ_three]
    change p + (1 - 2 * p) + p = 1
    ring
  have hfair (g : Fin 3 → ℝ) (hg : g ∈ tradedGainsSubmodule (Filtration.twoStep (Fin 3)) stock 1) :
      ∑ i, q i * g i = 0 := by
    obtain ⟨φ, hφ, _, rfl⟩ := mem_tradedGainsSubmodule.mp hg
    have hφ₁ := hφ 0 zero_lt_one
    rw [Filtration.twoStep_zero] at hφ₁
    obtain ⟨a, ha⟩ := stronglyMeasurable_bot_iff.mp hφ₁
    rw [Fin.sum_univ_three]
    simp [martingaleTransform_real, stock, q, ha]
    ring
  obtain ⟨Q, hQ, hmass⟩ := exists_isEMM_real_singleton_tradedGainsSubmodule
    (fun t _ ↦ stock_adapted t) hP hq hsum hfair
  have := hQ.isProb
  exact ⟨Q, hQ, (call_integral Q).trans (hmass 2)⟩

/-- The exact equivalent-martingale-measure price range of the strike-1 call in the three-state
stock market. -/
theorem threeState_call_priceRange {P : Measure (Fin 3)} (hP : ∀ ω, 0 < P {ω}) :
    emmPriceRange (Filtration.twoStep (Fin 3)) P stock 1 callPayoff = Set.Ioo 0 (1 / 2) := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨Q, hQ, rfl⟩
    have := hQ.isProb
    have hpos (i : Fin 3) : 0 < Q.real {i} :=
      ENNReal.toReal_pos (fun h ↦ (hP i).ne' (hQ.ac' h)) (measure_ne_top _ _)
    have hfair := ((isEMM_one_iff_onePeriod (Filtration.twoStep (Fin 3)) P stock
      stock_adapted (Filtration.twoStep_zero (Fin 3))).mp hQ).fair
    rw [integral_fintype Integrable.of_finite, Fin.sum_univ_three] at hfair
    norm_num [stock] at hfair
    have hsum : Q.real {0} + Q.real {1} + Q.real {2} = 1 := by
      have htotal : ∑ i : Fin 3, Q.real {i} = 1 := by simp
      simpa only [Fin.sum_univ_three] using htotal
    change (∫ ω, callPayoff ω ∂Q) ∈ Set.Ioo 0 (1 / 2)
    rw [call_integral Q]
    exact ⟨hpos 2, by linarith [hpos 1]⟩
  · intro p hp
    exact exists_call_emm hP hp

/-- The stock market is arbitrage-free, but the strike-1 call is unreplicable and has lower and
upper martingale prices 0 and 1/2, respectively. -/
theorem threeState_call_checked {P : Measure (Fin 3)} (hP : ∀ ω, 0 < P {ω}) :
    NoArbitrage (Filtration.twoStep (Fin 3)) P stock 1 ∧
      ¬ IsAttainableClaim (Filtration.twoStep (Fin 3)) stock 1 callPayoff ∧
      sInf (emmPriceRange (Filtration.twoStep (Fin 3)) P stock 1 callPayoff) = 0 ∧
      sSup (emmPriceRange (Filtration.twoStep (Fin 3)) P stock 1 callPayoff) = 1 / 2 := by
  obtain ⟨Q, hQ, _⟩ := exists_call_emm hP (p := 1 / 4) (by norm_num)
  have hgap :
      sInf (emmPriceRange (Filtration.twoStep (Fin 3)) P stock 1 callPayoff) = 0 ∧
        sSup (emmPriceRange (Filtration.twoStep (Fin 3)) P stock 1 callPayoff) = 1 / 2 := by
    rw [threeState_call_priceRange hP, csInf_Ioo (by norm_num), csSup_Ioo (by norm_num)]
    exact ⟨rfl, rfl⟩
  refine ⟨(ftap_discrete _ _ _ _ stock_adapted hP).2 ⟨Q, hQ⟩, fun h ↦ ?_, hgap⟩
  have hc := (isAttainableClaim_iff_sInf_emmPriceRange_eq_sSup hP hQ).1 h
  rw [hgap.1, hgap.2] at hc
  norm_num at hc

/-- The one-period increments of the discounted stock and straddle prices in the three states. -/
noncomputable def stockAndStraddleReturns : Fin 2 → Fin 3 → ℝ :=
  ![fun ω ↦ stock 1 ω - 1, fun ω ↦ |stock 1 ω - 1| - 1 / 2]

/-- Initial discounted quotes for the stock and the straddle. -/
noncomputable def stockAndStraddleQuotes : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, 1 / 2]

/-- The stock and the strike-1 straddle, traded at 1 and 1/2 respectively at date 0. -/
noncomputable def stockAndStraddle (t : ℕ) (ω : Fin 3) : EuclideanSpace ℝ (Fin 2) :=
  if t = 0 then stockAndStraddleQuotes
  else stockAndStraddleQuotes + multiStateReturn stockAndStraddleReturns ω

private theorem stockAndStraddle_increment :
    stockAndStraddle 1 - stockAndStraddle 0 = multiStateReturn stockAndStraddleReturns := by
  funext ω
  simp [stockAndStraddle]

private theorem stockAndStraddle_adapted :
    StronglyAdapted (Filtration.twoStep (Fin 3)) stockAndStraddle := by
  intro t
  by_cases ht : t = 0
  · subst t
    change StronglyMeasurable[Filtration.twoStep (Fin 3) 0]
      (fun _ : Fin 3 ↦ stockAndStraddleQuotes)
    exact stronglyMeasurable_const
  · rw [Filtration.twoStep_of_ne_zero ht]
    exact (measurable_of_finite _).stronglyMeasurable

private theorem exists_straddle_emm {P : Measure (Fin 3)} (hP : ∀ ω, 0 < P {ω}) :
    ∃ Q, IsEMM (Filtration.twoStep (Fin 3)) P stockAndStraddle 1 Q := by
  let q : Fin 3 → ℝ := ![1 / 4, 1 / 2, 1 / 4]
  have hq (i : Fin 3) : 0 < q i := by fin_cases i <;> norm_num [q]
  have hsum : ∑ i, q i = 1 := by norm_num [Fin.sum_univ_three, q]
  have hfair (k : Fin 2) : ∑ i, q i * stockAndStraddleReturns k i = 0 := by
    fin_cases k <;> norm_num [Fin.sum_univ_three, q, stockAndStraddleReturns, stock]
  obtain ⟨Q, hQ, _⟩ := exists_isCentringMeasure_real_singleton stockAndStraddleReturns P
    (fun ω ↦ (hP ω).ne') hq hsum hfair
  refine ⟨Q, (OnePeriodVector.isEMM_one_iff_isCentringMeasure P stockAndStraddle_adapted
    (Filtration.twoStep_zero (Fin 3))).2 ?_⟩
  rwa [stockAndStraddle_increment]

private theorem straddle_emm_masses {P Q : Measure (Fin 3)}
    (hQ : IsEMM (Filtration.twoStep (Fin 3)) P stockAndStraddle 1 Q) (i : Fin 3) :
    Q.real {i} = (![1 / 4, 1 / 2, 1 / 4] : Fin 3 → ℝ) i := by
  have := hQ.isProb
  have hcenter := (OnePeriodVector.isEMM_one_iff_isCentringMeasure P stockAndStraddle_adapted
    (Filtration.twoStep_zero (Fin 3))).1 hQ
  rw [stockAndStraddle_increment] at hcenter
  have hfair (k : Fin 2) : ∑ j, Q.real {j} * stockAndStraddleReturns k j = 0 := by
    have h := hcenter.fair
    rw [integral_fintype hcenter.int] at h
    simpa only [multiStateReturn, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, WithLp.ofLp_zero, Pi.zero_apply] using
      congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ WithLp.ofLp v k) h
  have hstock := hfair 0
  have hstraddle := hfair 1
  norm_num [Fin.sum_univ_three, stockAndStraddleReturns, stock] at hstock hstraddle
  have hsum : Q.real {0} + Q.real {1} + Q.real {2} = 1 := by
    have htotal : ∑ j : Fin 3, Q.real {j} = 1 := by simp
    simpa only [Fin.sum_univ_three] using htotal
  fin_cases i <;> norm_num <;> linarith

/-- Buy half a share and half a straddle priced at 1/2, financing 1/2 of the purchase
by borrowing. This replicates the call from initial wealth 1/4. An equivalent martingale
measure exists, and every such measure prices the call at the hedge cost. -/
theorem threeState_straddle_fixes_call_price {P : Measure (Fin 3)} (hP : ∀ ω, 0 < P {ω}) :
    IsAttainableClaim (Filtration.twoStep (Fin 3)) stockAndStraddle 1 callPayoff ∧
      emmPriceRange (Filtration.twoStep (Fin 3)) P stockAndStraddle 1 callPayoff = {1 / 4} := by
  let θ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ ↦ 1 / 2
  let g := martingaleTransform (fun _ _ ↦ θ) stockAndStraddle 1
  have hg : g ∈ tradedGainsSubmodule (Filtration.twoStep (Fin 3)) stockAndStraddle 1 :=
    martingaleTransform_mem_tradedGains (fun _ _ ↦ stronglyMeasurable_const)
      ⟨‖θ‖, fun _ _ _ ↦ le_rfl⟩
  have hrep : callPayoff = fun ω ↦ 1 / 4 + g ω := by
    funext ω
    have hgain : g ω = ∑ k, θ k * stockAndStraddleReturns k ω := by
      change martingaleTransform (fun _ _ ↦ θ) stockAndStraddle 1 ω = _
      rw [martingaleTransform, Finset.sum_range_one, ← Pi.sub_apply, stockAndStraddle_increment,
        inner_multiStateReturn]
    rw [hgain, Fin.sum_univ_two]
    fin_cases ω <;> norm_num [θ, callPayoff, stock, stockAndStraddleReturns]
  refine ⟨(mem_sup_span_one_iff _ _).2 ⟨1 / 4, g, hg, hrep⟩, ?_⟩
  obtain ⟨Q, hQ⟩ := exists_straddle_emm hP
  refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.2
    ⟨Q, hQ, hQ.integral_eq_of_traded_replication hg hrep⟩)
  rintro _ ⟨Q', hQ', rfl⟩
  exact Set.mem_singleton_iff.2 (hQ'.integral_eq_of_traded_replication hg hrep)

private theorem stockAndStraddle_affineIndependent :
    AffineIndependent ℝ (stockAndStraddle 1) := by
  refine (affineIndependent_iff_exists_cash_holdings _).2 fun y ↦ ?_
  let φ : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 ![(y 2 - y 0) / 2, (y 0 + y 2) / 2 - y 1]
  refine ⟨y 1 - φ 0, φ, fun i ↦ ?_⟩
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  fin_cases i <;>
    norm_num [φ, stockAndStraddle, stockAndStraddleQuotes, multiStateReturn,
      stockAndStraddleReturns, stock, Real.inner_apply] <;> ring

/-- The three successor prices of the stock and straddle are affinely independent.
With cash this gives a complete market without arbitrage for any full-support reference law. -/
theorem threeState_straddle_spans_market {P : Measure (Fin 3)} [IsProbabilityMeasure P]
    (hP : ∀ i, 0 < P {i}) :
    NoArbitrage (Filtration.twoStep (Fin 3)) P stockAndStraddle 1 ∧
      IsCompleteMarket (Filtration.twoStep (Fin 3)) P stockAndStraddle 1 := by
  obtain ⟨Q, hQ⟩ := exists_straddle_emm hP
  refine ⟨hQ.noArbitrage,
    (hQ.isCompleteMarket_iff_affineIndependent_successors
      (fun a ↦ a.measure_pos_of_pos_singletons hP) (Filtration.twoStep_zero _)).2 ?_⟩
  intro t ht a
  have ht0 : t = 0 := by omega
  subst t
  exact AffineIndependent.comp_embedding
    ⟨fun b : a.Child ↦ b.1.rep, fun _ _ h ↦ Subtype.ext (FiltrationAtom.rep_injective h)⟩
    stockAndStraddle_affineIndependent

/-- Local spanning in the stock-and-straddle market gives a unique pricing law.
All three states are observable at maturity, so uniqueness holds on the whole space. -/
theorem threeState_straddle_unique_pricing_law {P : Measure (Fin 3)} [IsProbabilityMeasure P]
    (hP : ∀ i, 0 < P {i}) :
    ∃! Q, IsEMM (Filtration.twoStep (Fin 3)) P stockAndStraddle 1 Q := by
  obtain ⟨ν, _, hν⟩ := (noArbitrage_and_isCompleteMarket_iff_existsUnique_trim_isEMM
    (fun t _ ↦ stockAndStraddle_adapted t)).1 (threeState_straddle_spans_market hP)
  obtain ⟨Q, hQ⟩ := exists_straddle_emm hP
  refine ⟨Q, hQ, fun R hR ↦ Measure.ext fun A hA ↦ ?_⟩
  have hA' : MeasurableSet[Filtration.twoStep (Fin 3) 1] A := by
    rwa [Filtration.twoStep_of_ne_zero one_ne_zero]
  have htrim := (hν _ ⟨R, hR, rfl⟩).trans (hν _ ⟨Q, hQ, rfl⟩).symm
  simpa only [trim_measurableSet_eq _ hA'] using congrArg (fun μ ↦ μ A) htrim

/-- The same three-state market loses local spanning if only the stock and cash can be traded.
The call that separates the constraints is the strike-1 call. -/
theorem threeState_stock_fails_successor_test {P : Measure (Fin 3)}
    (hP : ∀ i, 0 < P {i}) :
    ¬ HasAffinelyIndependentSuccessors (Filtration.twoStep (Fin 3)) stock 1 := by
  intro hspan
  obtain ⟨Q, hQ, _⟩ := exists_call_emm hP (p := 1 / 4) (by norm_num)
  have hc := (hQ.isCompleteMarket_iff_affineIndependent_successors
    (fun a ↦ a.measure_pos_of_pos_singletons hP)
    (Filtration.twoStep_zero _)).2 hspan
  have hmeas : StronglyMeasurable[Filtration.twoStep (Fin 3) 1] callPayoff := by
    rw [Filtration.twoStep_of_ne_zero one_ne_zero]
    exact (measurable_of_finite _).stronglyMeasurable
  obtain ⟨c, φ, hφ, hb, he⟩ := hc callPayoff hmeas
    ⟨1, fun i ↦ by fin_cases i <;> norm_num [callPayoff, stock]⟩
  apply (threeState_call_checked hP).2.1
  exact (mem_sup_span_one_iff _ _).2 ⟨c, _, martingaleTransform_mem_tradedGains hφ hb,
    funext ((ae_iff_forall_of_singleton_ne_zero fun i ↦ (hP i).ne').mp he)⟩

/-- The hedge for an arbitrary terminal payoff is financed at its state-weighted price
and delivers the payoff in every state. -/
theorem threeState_straddle_replication {P : Measure (Fin 3)} [IsProbabilityMeasure P]
    (hP : ∀ i, 0 < P {i}) (H : Fin 3 → ℝ) :
    ∃ g ∈ tradedGains (Filtration.twoStep (Fin 3)) stockAndStraddle 1,
      ∀ i, H i = H 0 / 4 + H 1 / 2 + H 2 / 4 + g i := by
  obtain ⟨Q, hQ⟩ := exists_straddle_emm hP
  have hmeas : Measurable[Filtration.twoStep (Fin 3) 1] H := by
    rw [Filtration.twoStep_of_ne_zero one_ne_zero]
    exact measurable_of_finite _
  obtain ⟨_, g, hg, he⟩ :=
    hQ.exists_gain_of_isCompleteMarket (threeState_straddle_spans_market hP).2 hmeas
  have hprice : (∫ i, H i ∂Q) = H 0 / 4 + H 1 / 2 + H 2 / 4 := by
    have := hQ.isProb
    rw [integral_fintype Integrable.of_finite, Fin.sum_univ_three]
    norm_num [straddle_emm_masses hQ]
    ring
  rw [hprice] at he
  exact ⟨g, hg, (ae_iff_forall_of_singleton_ne_zero fun i ↦ (hP i).ne').mp he⟩

section Consumption

open DCF

local notation "𝓕" => Filtration.twoStep (Fin 3)

/-- One unit today and the strike-one call payoff at the end of the trading period. -/
noncomputable def withdrawal (t : ℕ) (ω : Fin 3) : ℝ :=
  if t = 0 then 1 else callPayoff ω

private theorem total_liability (ω : Fin 3) :
    discountedPayments (fun _ ↦ 0) withdrawal 1 ω + 1 = 2 + callPayoff ω := by
  have hd (n : ℕ) : discountDenom (fun _ ↦ 0) 0 n = 1 := by
    rw [discountDenom_zero_eq_pow (fun _ _ ↦ rfl)]
    norm_num
  calc
    _ = 1 + callPayoff ω + 1 := by
      norm_num [discountedPayments, Finset.sum_range_succ, withdrawal, hd]
    _ = _ := by ring

/-- Five halves is necessary and sufficient to consume the two withdrawals without
negative wealth and leave a bequest of at least one. -/
theorem withdrawal_and_bequest_financeable_iff {P : Measure (Fin 3)} [IsProbabilityMeasure P]
    (hP : ∀ ω, 0 < P {ω}) (x : ℝ) :
    (∃ φ : ℕ → Fin 3 → ℝ, (∀ t < 1, StronglyMeasurable[𝓕 t] (φ (t + 1))) ∧
      (∀ n ≤ 1, 0 ≤ᵐ[P] fun ω ↦ x + martingaleTransform φ stock n ω -
        discountedPayments (fun _ ↦ 0) withdrawal n ω) ∧
      (fun _ ↦ (1 : ℝ)) ≤ᵐ[P] fun ω ↦ x + martingaleTransform φ stock 1 ω -
        discountedPayments (fun _ ↦ 0) withdrawal 1 ω) ↔ 5 / 2 ≤ x := by
  have hrange := threeState_call_priceRange hP
  obtain ⟨Q₀, hQ₀, -⟩ := exists_call_emm hP (p := 1 / 4) (by norm_num [Set.mem_Ioo])
  have hc (i : ℕ) : Measurable[𝓕 i] (withdrawal i) := by
    by_cases hi : i = 0
    · subst i
      change Measurable[𝓕 0] (fun _ : Fin 3 ↦ (1 : ℝ))
      exact measurable_const
    · rw [Filtration.twoStep_of_ne_zero hi]
      exact measurable_of_finite _
  have hc₀ : ∀ᵐ ω ∂P, ∀ i ≤ (1 : ℕ), 0 ≤ withdrawal i ω :=
    ae_of_all P fun ω i _ ↦ by
      by_cases hi : i = 0 <;> simp [withdrawal, hi, callPayoff]
  have hprice (Q : Measure (Fin 3)) (hQ : IsEMM 𝓕 P stock 1 Q) :
      (∫ ω, (discountedPayments (fun _ ↦ 0) withdrawal 1 + (fun _ : Fin 3 ↦ (1 : ℝ))) ω ∂Q) =
        2 + ∫ ω, callPayoff ω ∂Q := by
    have := hQ.isProb
    change (∫ ω, discountedPayments (fun _ ↦ 0) withdrawal 1 ω + 1 ∂Q) = _
    rw [integral_congr_ae (ae_of_all Q total_liability),
      integral_add (integrable_const _) Integrable.of_finite]
    simp
  refine (exists_solvent_consumption_iff_forall_integral_le (x := x)
    (fun _ hj ↦ hQ₀.adapted hj) hQ₀.noArbitrage (fun _ _ ↦ by norm_num)
    (fun i _ ↦ hc i) hc₀ measurable_const
    (ae_of_all _ fun _ ↦ zero_le_one)).trans ?_
  constructor
  · intro h
    have hne : (emmPriceRange 𝓕 P stock 1 callPayoff).Nonempty :=
      ⟨_, ⟨Q₀, hQ₀, rfl⟩⟩
    have hsup : sSup (emmPriceRange 𝓕 P stock 1 callPayoff)
        ≤ x - 2 := by
      refine csSup_le hne ?_
      rintro _ ⟨Q, hQ, rfl⟩
      have := hQ.isProb
      have hle := h Q hQ Integrable.of_finite
      rw [hprice Q hQ] at hle
      linarith
    rw [(threeState_call_checked hP).2.2.2] at hsup
    linarith
  · intro hx Q hQ _
    rw [hprice Q hQ]
    have hp : (∫ ω, callPayoff ω ∂Q) ∈
        emmPriceRange 𝓕 P stock 1 callPayoff := ⟨Q, hQ, rfl⟩
    rw [hrange] at hp
    linarith [hp.2]

end Consumption

end MathFinLib.Examples.Attainability
