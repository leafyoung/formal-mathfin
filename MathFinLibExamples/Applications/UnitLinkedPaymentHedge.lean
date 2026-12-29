/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib
public import MathFinLibExamples.Applications.FairCoin

/-!
# Hedging a two-payment unit-linked policy

The policy pays one half-way through the year and the stock value at year-end
if the insured survives. The stock moves from five to eight or two at year-end.
Survival and the stock move are independent fair coin flips. The survival
indicator enters the contract scenario as an observation and the stock is the
traded asset. The rate is zero.

Holding half a share hedges the conditional mean of the linked benefit.
The remaining risk is the stock value times the centered survival indicator.
Its mean square at issue is `17 / 2`; no predictable square-integrable hedge
with zero final value has smaller conditional squared cost.

## Main definitions

* `policy`: the guaranteed payment and the unit-linked endowment.
* `payments`: the policy's cumulative discounted payments.

## Main results

* `afterPaymentReserve_half`: the reserve immediately after the first payment is `5 / 2`.
* `unitLinked_hedgeOptimal`: the conditional cost risk is minimal at every date,
  and its value at issue is `17 / 2`.
* `unitLinked_withDrift`: on the start-and-end date grid, a quote of four instead
  of five leaves the same holding and residual but lowers the initial value to three.

## References

* [T. Møller, *Risk-minimizing hedging strategies for insurance payment processes*][Moller2001]

## Tags

unit-linked insurance, quadratic hedging, survival benefit, incomplete market, MSC 91G20
-/

@[expose] public section

namespace MathFinLib.Examples.UnitLinkedPaymentHedge

open MeasureTheory ProbabilityTheory Filter Set Contracts
open scoped NNReal Topology

abbrev Ω := Bool × Bool

/-- Independent stock news and survival. -/
noncomputable def law : Measure Ω := FairCoin.law.prod FairCoin.law

instance : IsProbabilityMeasure law := by
  unfold law
  infer_instance

private theorem integral_four (f : Ω → ℝ) :
    ∫ ω, f ω ∂law =
      (f (true, true) + f (true, false) + f (false, true) + f (false, false)) / 4 := by
  rw [law, integral_prod _ Integrable.of_finite, FairCoin.integral_eq,
    FairCoin.integral_eq (fun b ↦ f (true, b)),
    FairCoin.integral_eq (fun b ↦ f (false, b))]
  ring

private theorem singleton_ne_zero (ω : Ω) : law {ω} ≠ 0 := by
  have h (b : Bool) : FairCoin.law {b} ≠ 0 := by
    intro hz
    have hreal := FairCoin.real_singleton b
    rw [measureReal_def, hz] at hreal
    norm_num at hreal
  rcases ω with ⟨a, b⟩
  rw [law, ← singleton_prod_singleton, Measure.prod_prod]
  exact mul_ne_zero (h a) (h b)

/-- The total stock value observed at year-end. -/
def stockAtMaturity (ω : Ω) : ℝ := FairCoin.stockValue ω.1

/-- The insured dies at the end of year one or the end of year two. -/
def lifetime (ω : Ω) : ℝ := if ω.2 then 2 else 1

/-- The unsold life-contingent observation is one on survival. -/
def survivalAtMaturity (ω : Ω) : ℝ := if ω.2 then 1 else 0

/-- The observation is the actuarial survival indicator at the policy maturity. -/
theorem survivalAtMaturity_eq_indicator : survivalAtMaturity =
    (SurvivalModel.alive lifetime 1).indicator (fun _ ↦ 1) := by
  funext ω
  rcases ω with ⟨_, b⟩
  cases b <;> norm_num [survivalAtMaturity, lifetime, SurvivalModel.alive, Set.indicator]

/-- The final benefit is one unit of stock on survival. -/
def benefit (ω : Ω) : ℝ := stockAtMaturity ω * survivalAtMaturity ω

/-- A process equal to its issue value before year-end and its observed value thereafter. -/
noncomputable def reveal (a : ℝ) (X : Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  if 1 ≤ t then X ω else a

/-- The scenario feeds the observed stock and the separate survival indicator into the contract. -/
noncomputable def observations (ω : Ω) : Scenario Bool :=
  fun i t ↦ if i then reveal 1 survivalAtMaturity t ω else reveal 5 stockAtMaturity t ω

/-- The policy pays one at midyear and the unit-linked benefit at year-end. -/
noncomputable def policy : Contract Bool :=
  .both (.pay (1 / 2) (.const 1)) (.pay 1 (.mul (.obs false 1) (.obs true 1)))

/-- Cumulative discounted policy payments at the date. -/
noncomputable def payments (t : ℝ≥0) (ω : Ω) : ℝ :=
  HasCashflows.paidPV (fun _ ↦ 1) (observations ω) policy t

theorem payments_eq (t : ℝ≥0) (ω : Ω) :
    payments t ω = (if 1 / 2 ≤ t then 1 else 0) + if 1 ≤ t then benefit ω else 0 := by
  simp only [payments, HasCashflows.paidPV, HasCashflows.pathPV_contract, policy,
    Contract.pathPV_both, Contract.pathPV_pay, Payoff.eval, observations, Bool.false_eq_true,
    reveal, le_refl, ↓reduceIte, benefit]
  split_ifs <;> simp

/-- The listed stock in a zero-rate market with both observations revealed at year-end. -/
noncomputable def market : Market Unit Ω :=
  Market.revealed law (D := stockAtMaturity) (θ := fun _ ↦ 1) Measurable.of_discrete
    measurable_const 5 0

local notation "𝓕" => market.𝓕

private theorem filtrationBefore {t : ℝ≥0} (ht : t < 1) : 𝓕 t = ⊥ :=
  Market.dateFiltration_of_lt ht

private theorem filtrationAfter {t : ℝ≥0} (ht : 1 ≤ t) :
    𝓕 t = (inferInstance : MeasurableSpace Ω) :=
  Market.dateFiltration_of_not_lt (not_lt.mpr ht)

private instance : market.𝓕.IsComplete law where
  measurableSet_of_null A hA t := by
    have e : A = ∅ := eq_empty_of_forall_notMem fun ω hω ↦ singleton_ne_zero ω
      (measure_mono_null (singleton_subset_iff.2 hω) hA)
    rw [e]
    exact @MeasurableSet.empty Ω (𝓕 t)

private instance : market.𝓕.IsRightContinuous where
  RC t := by
    rcases lt_or_ge t 1 with ht | ht
    · obtain ⟨u, htu, hu⟩ := exists_between ht
      rw [Filtration.rightCont_eq_of_neBot_nhdsGT, filtrationBefore ht]
      calc
        (⨅ j > t, 𝓕 j) ≤ 𝓕 u :=
          (iInf_le (fun j : ℝ≥0 ↦ ⨅ _ : j > t, 𝓕 j) u).trans
            (iInf_le (fun _ : u > t ↦ 𝓕 u) htu)
        _ = ⊥ := filtrationBefore hu
    · rw [filtrationAfter ht]
      exact market.𝓕.rightCont.le t

private theorem reveal_cadlag (a : ℝ) (X : Ω → ℝ) (ω : Ω) :
    IsCadlag (reveal a X · ω) := by
  have h := ((isCadlag_ite_le (1 : WithTop ℝ≥0)).const_smul (X ω - a)).add (.const (c := a))
  convert h using 1
  funext t
  have he : (1 : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) ↔ 1 ≤ t := WithTop.coe_le_coe
  simp only [reveal, Pi.add_apply, Pi.smul_def, smul_eq_mul, he]
  split_ifs <;> ring

private theorem reveal_martingale (a : ℝ) (X : Ω → ℝ) (hX : ∫ ω, X ω ∂law = a) :
    Martingale (reveal a X) 𝓕 law := by
  have h := Market.martingale_deflated_revealed (P := law) (Q := law)
    (D := X) (θ := fun _ ↦ 1) (s₀ := a) (r := 0) (hD := Measurable.of_discrete)
    (hθ := measurable_const) Integrable.of_finite (fun t ↦ ?_) ()
  · convert h using 1
    · funext t ω
      simp [Market.deflated, Market.revealed, reveal]
    · rfl
  · by_cases ht : (t : ℝ) < 1
    · simp [ht, hX, probReal_univ]
    · simp [ht]

private theorem reveal_squareIntegrable (a : ℝ) (X : Ω → ℝ) (hX : ∫ ω, X ω ∂law = a) :
    IsSquareIntegrable (reveal a X) 𝓕 law := by
  let C := max (eLpNorm (fun _ : Ω ↦ a) 2 law) (eLpNorm X 2 law)
  have hconst : MemLp (fun _ : Ω ↦ a) 2 law := memLp_const a
  have hL₂ : MemLp X 2 law := .of_discrete
  refine ⟨reveal_martingale a X hX, reveal_cadlag a X, ?_⟩
  refine lt_of_le_of_lt (b := C) (iSup_le fun t ↦ ?_)
    (max_lt hconst.eLpNorm_lt_top hL₂.eLpNorm_lt_top)
  change eLpNorm (reveal a X t) 2 law ≤ C
  by_cases ht : 1 ≤ t
  · have he : reveal a X t = X := funext fun ω ↦ by simp [reveal, ht]
    rw [he]
    exact le_max_right _ _
  · have he : reveal a X t = fun _ ↦ a := funext fun ω ↦ by simp [reveal, ht]
    rw [he]
    exact le_max_left _ _

/-! ### The payment martingale, stock hedge, and residual -/

/-- The discounted total of both policy payments. -/
def totalBenefit (ω : Ω) : ℝ := 1 + benefit ω

/-- The gain of holding half a share from the issue date through year-end. -/
noncomputable def stockExposure (ω : Ω) : ℝ := (stockAtMaturity ω - 5) / 2

/-- The stock value times the centered survival indicator. -/
noncomputable def mortalityResidual (ω : Ω) : ℝ :=
  stockAtMaturity ω * (survivalAtMaturity ω - 1 / 2)

/-- The martingale of the total discounted policy payments. -/
noncomputable def value : ℝ≥0 → Ω → ℝ := reveal (7 / 2) totalBenefit

/-- Half the gain of owning one share. -/
noncomputable def equityGain : ℝ≥0 → Ω → ℝ := reveal 0 stockExposure

/-- The orthogonal cost martingale after hedging the equity component. -/
noncomputable def residual : ℝ≥0 → Ω → ℝ := reveal 0 mortalityResidual

/-- Immediately after the guaranteed payment, the reserve is the mean
of the remaining unit-linked benefit. -/
theorem afterPaymentReserve_half (ω : Ω) : (value - payments) (1 / 2) ω = 5 / 2 := by
  have ht : ¬ (1 : ℝ≥0) ≤ 1 / 2 := by
    intro h
    have h' : ((1 : ℝ≥0) : ℝ) ≤ ((1 / 2 : ℝ≥0) : ℝ) := NNReal.coe_le_coe.mpr h
    norm_num [NNReal.coe_div] at h'
  norm_num [Pi.sub_apply, value, reveal, payments_eq, ht]

private theorem value_square : IsSquareIntegrable value 𝓕 law := by
  apply reveal_squareIntegrable
  rw [integral_four]
  norm_num [totalBenefit, benefit, stockAtMaturity, survivalAtMaturity, FairCoin.stockValue]

private theorem equityGain_square : IsSquareIntegrable equityGain 𝓕 law := by
  apply reveal_squareIntegrable
  rw [integral_four]
  norm_num [stockExposure, stockAtMaturity, FairCoin.stockValue]

private theorem residual_square : IsSquareIntegrable residual 𝓕 law := by
  apply reveal_squareIntegrable
  rw [integral_four]
  norm_num [mortalityResidual, stockAtMaturity, survivalAtMaturity, FairCoin.stockValue]

private theorem stock_gain (t : ℝ≥0) (ω : Ω) :
    market.priceGain 1 () t ω = reveal 0 (fun x ↦ stockAtMaturity x - 5) t ω := by
  have he : (0 : ℝ) < 1 ∧ (1 : ℝ) ≤ (min t 1 : ℝ≥0) ↔ 1 ≤ t := by
    rw [and_iff_right one_pos, NNReal.one_le_coe, le_min_iff, and_iff_left le_rfl]
  simp only [market, Market.priceGain_revealed, he, reveal]

private theorem stock_integrator (i : Unit) : IsIntegrator 𝓕 law (market.priceGain 1 i) := by
  cases i
  have h : IsCadlagFiniteVariation 𝓕 (market.priceGain 1 ()) :=
    Market.isCadlagFiniteVariation_priceGain_revealed
  exact h.isIntegrator

private theorem equityIntegral :
    IsVectorIntegral 𝓕 law (market.priceGain 1) (fun _ _ ↦ 1 / 2) equityGain := by
  have hI := stock_integrator ()
  have hPred : StronglyMeasurable[market.𝓕.predictable] (fun _ : ℝ≥0 × Ω ↦ (1 / 2 : ℝ)) :=
    stronglyMeasurable_const
  have hBound : IsLocallyBounded 𝓕 law (fun _ : ℝ≥0 × Ω ↦ (1 / 2 : ℝ)) :=
    isLocallyBounded_of_bounded (c := 1) fun _ ↦ by norm_num
  have hvec := isVectorIntegral_stochInt hI hPred hBound
  have he : (fun _ : Unit ↦ market.priceGain 1 ()) = market.priceGain 1 := by
    funext i
    cases i
    rfl
  rw [he] at hvec
  refine hvec.congr_ae equityGain_square.martingale.stronglyAdapted equityGain_square.cadlag ?_
  have hg := Market.holdingGain_revealed (P := law) (D := stockAtMaturity) (θ := fun _ ↦ 1)
    (s₀ := 5) (r := 0) (T := 1) (hD := Measurable.of_discrete) (hθ := measurable_const) hPred hBound
  filter_upwards [hg] with ω hω t
  change market.holdingGain 1 () (fun _ ↦ 1 / 2) t ω = equityGain t ω
  refine (hω t).trans ?_
  have hWindow : ((0 : ℝ) < 1 ∧ (1 : ℝ) ≤ (min t 1 : ℝ≥0)) ↔ 1 ≤ t := by
    rw [and_iff_right one_pos, NNReal.one_le_coe, le_min_iff, and_iff_left le_rfl]
  by_cases ht : 1 ≤ t
  · rw [ite_eq_left (hWindow.2 ht)]
    simp only [ht, ↓reduceIte, equityGain, reveal, stockExposure]
    ring
  · rw [ite_eq_right (fun h ↦ ht (hWindow.1 h))]
    simp [equityGain, reveal, ht]

private theorem residual_orthogonal (i : Unit) :
    IsLocalMartingale (fun t ω ↦ residual t ω * market.priceGain 1 i t ω) 𝓕 law := by
  cases i
  let U (ω : Ω) := mortalityResidual ω * (stockAtMaturity ω - 5)
  have hmean : ∫ ω, U ω ∂law = 0 := by
    rw [integral_four]
    norm_num [U, mortalityResidual, stockAtMaturity, survivalAtMaturity, FairCoin.stockValue]
  have he : (fun t ω ↦ residual t ω * market.priceGain 1 () t ω) = reveal 0 U := by
    funext t ω
    rw [stock_gain]
    by_cases ht : 1 ≤ t <;> simp [residual, reveal, ht, U]
  rw [he]
  exact ProbabilityTheory.Martingale.IsLocalMartingale (reveal_martingale 0 U hmean)
    (reveal_cadlag 0 U)

private theorem decomposition :
    IsKunitaWatanabeDecomposition 𝓕 law (market.priceGain 1) value
      (fun _ _ ↦ 1 / 2) equityGain residual := by
  refine ⟨equityIntegral, equityGain_square, residual_square, residual_orthogonal, .of_forall ?_⟩
  intro ω t
  by_cases ht : 1 ≤ t
  · simp only [value, reveal, ht, ↓reduceIte, not_le.mpr (zero_lt_one : (0 : ℝ≥0) < 1), equityGain,
      residual, totalBenefit, benefit, stockExposure, mortalityResidual]
    ring
  · simp [value, reveal, ht, equityGain, residual]

private theorem payments_adapted : StronglyAdapted 𝓕 payments := by
  intro t
  rcases lt_or_ge t 1 with ht | ht
  · have he : payments t = fun _ ↦ if 1 / 2 ≤ t then 1 else 0 := by
      funext ω
      simp [payments_eq, ht.not_ge]
    rw [he]
    exact stronglyMeasurable_const
  · rw [filtrationAfter ht]
    exact Measurable.of_discrete.stronglyMeasurable

private theorem payment_final (ω : Ω) : value 1 ω = payments 1 ω := by
  norm_num [payments_eq, value, reveal, totalBenefit]

private theorem stock_martingale (i : Unit) :
    IsLocalMartingale (market.priceGain 1 i) 𝓕 law := by
  cases i
  have he : market.priceGain 1 () = reveal 0 (fun ω ↦ stockAtMaturity ω - 5) :=
    funext fun t ↦ funext (stock_gain t)
  have hm : ∫ ω, (stockAtMaturity ω - 5) ∂law = 0 := by
    rw [integral_four]
    norm_num [stockAtMaturity, FairCoin.stockValue]
  rw [he]
  exact ProbabilityTheory.Martingale.IsLocalMartingale (reveal_martingale _ _ hm)
    (reveal_cadlag _ _)

private theorem conditionalRisk_eq (t : ℝ≥0) (ht : t ≤ 1)
    {W Z : ℝ≥0 → Ω → ℝ} {G : Unit → ℝ≥0 × Ω → ℝ}
    (hW : StronglyMeasurable[𝓕 t] (W t)) (hWT : W 1 =ᵐ[law] 0)
    (hZ : IsVectorIntegral 𝓕 law (market.priceGain 1) G Z)
    (hZ₂ : IsSquareIntegrable Z 𝓕 law) :
    paymentHedgeRisk law 𝓕 payments W Z t 1 =ᵐ[law]
      (value t - (W t + payments t)) ^ 2 +
        law[((equityGain - Z) 1 - (equityGain - Z) t) ^ 2 | 𝓕 t] +
        law[(residual 1 - residual t) ^ 2 | 𝓕 t] :=
  decomposition.paymentHedgeRisk_ae_eq value_square stock_martingale
    (fun i ↦ (stock_integrator i).adapted) (fun i ↦ (stock_integrator i).cadlag)
    hZ hZ₂ ht (.of_forall payment_final) hWT (payments_adapted t) hW .of_discrete .of_discrete

private theorem risk_eq (t : ℝ≥0) (ht : t ≤ 1) :
    paymentHedgeRisk law 𝓕 payments (value - payments) equityGain t 1 =ᵐ[law]
      law[(residual 1 - residual t) ^ 2 | 𝓕 t] := by
  have hzero : (value - payments) 1 =ᵐ[law] 0 :=
    .of_forall fun ω ↦ by simp [payment_final ω]
  simpa using conditionalRisk_eq t ht
    ((value_square.martingale.stronglyAdapted t).sub (payments_adapted t))
    hzero equityIntegral equityGain_square

/-- Half a share and the reserve `value - payments` minimize conditional cost
risk against all square-integrable trading gains with zero final portfolio
value. At issue the residual risk is exactly `17 / 2`. -/
theorem unitLinked_hedgeOptimal :
    paymentHedgeRisk law 𝓕 payments (value - payments) equityGain 0 1 =ᵐ[law]
      (fun _ ↦ 17 / 2) ∧
    ∀ t ≤ 1, ∀ (W Z : ℝ≥0 → Ω → ℝ) (G : Unit → ℝ≥0 × Ω → ℝ),
      StronglyMeasurable[𝓕 t] (W t) → W 1 =ᵐ[law] 0 →
      IsVectorIntegral 𝓕 law (market.priceGain 1) G Z → IsSquareIntegrable Z 𝓕 law →
        paymentHedgeRisk law 𝓕 payments (value - payments) equityGain t 1 ≤ᵐ[law]
          paymentHedgeRisk law 𝓕 payments W Z t 1 := by
  constructor
  · refine (risk_eq 0 zero_le).trans (.of_eq ?_)
    rw [filtrationBefore zero_lt_one, condExp_bot]
    rw [integral_four]
    norm_num [residual, reveal, mortalityResidual, Pi.pow_apply, Pi.sub_apply,
      stockAtMaturity, survivalAtMaturity, FairCoin.stockValue]
  · intro t ht W Z G hW hWT hZ hZ₂
    have hnn : 0 ≤ᵐ[law] law[((equityGain - Z) 1 - (equityGain - Z) t) ^ 2 | 𝓕 t] :=
      condExp_nonneg (.of_forall fun _ ↦ sq_nonneg _)
    filter_upwards [risk_eq t ht, conditionalRisk_eq t ht hW hWT hZ hZ₂, hnn]
      with ω h₁ h₂ h₃
    rw [h₁, h₂]
    simp only [Pi.add_apply, Pi.pow_apply, Pi.zero_apply] at h₃ ⊢
    linarith [sq_nonneg ((value t - (W t + payments t)) ω)]

/-! ### The same risk with a quoted price below the physical mean -/

/-- The sampled start-and-end date information on the four scenarios. -/
def information := Filtration.twoStep Ω

/-- The stock quoted at four initially and with the same year-end outcomes. -/
def driftedStock (n : ℕ) (ω : Ω) : ℝ :=
  if n = 0 then 4 else stockAtMaturity ω

private theorem driftedStock_adapted : StronglyAdapted information driftedStock := by
  intro n
  cases n with
  | zero =>
      change StronglyMeasurable[information 0] (fun _ : Ω ↦ (4 : ℝ))
      exact stronglyMeasurable_const
  | succ n =>
      rw [show information (n + 1) = (inferInstance : MeasurableSpace Ω)
        from Filtration.twoStep_of_ne_zero (Nat.succ_ne_zero n)]
      exact Measurable.of_discrete.stronglyMeasurable

private theorem drift_mean :
    law[driftedStock 1 - driftedStock 0 | information 0] = fun _ ↦ 1 := by
  rw [show information 0 = ⊥ from rfl, condExp_bot]
  rw [integral_four]
  norm_num [driftedStock, stockAtMaturity, FairCoin.stockValue, Pi.sub_apply]

private theorem drift_innovation :
    FiniteFollmerSchweizer.innovation information law driftedStock 0 =
      fun ω ↦ stockAtMaturity ω - 5 := by
  rw [FiniteFollmerSchweizer.innovation, drift_mean]
  funext ω
  norm_num [Pi.sub_apply, driftedStock]
  ring

private theorem drift_variance :
    law[(FiniteFollmerSchweizer.innovation information law driftedStock 0) ^ 2 |
      information 0] = fun _ ↦ 9 := by
  rw [drift_innovation, show information 0 = ⊥ from rfl, condExp_bot]
  rw [integral_four]
  norm_num [stockAtMaturity, FairCoin.stockValue, Pi.pow_apply]

private theorem drift_holding :
    FiniteFollmerSchweizer.holding information law driftedStock 0 totalBenefit =
      fun _ ↦ 1 / 2 := by
  rw [FiniteFollmerSchweizer.holding, drift_variance, drift_innovation,
    show information 0 = ⊥ from rfl, condExp_bot]
  have hmean : ∫ ω, (totalBenefit * fun x ↦ stockAtMaturity x - 5) ω ∂law = 9 / 2 := by
    rw [integral_four]
    norm_num [totalBenefit, benefit, stockAtMaturity, survivalAtMaturity,
      FairCoin.stockValue, Pi.mul_apply]
  rw [hmean]
  funext ω
  norm_num [Pi.div_apply]

private theorem drift_value_zero :
    FiniteFollmerSchweizer.value information law driftedStock 1 totalBenefit 0 =
      fun _ ↦ 3 := by
  rw [FiniteFollmerSchweizer.value_eq_previousValue (by decide : (0 : ℕ) < 1),
    zero_add, FiniteFollmerSchweizer.value_at_maturity,
    FiniteFollmerSchweizer.previousValue, drift_holding, drift_mean,
    show information 0 = ⊥ from rfl, condExp_bot]
  have hmean : ∫ ω, totalBenefit ω ∂law = 7 / 2 := by
    rw [integral_four]
    norm_num [totalBenefit, benefit, stockAtMaturity, survivalAtMaturity, FairCoin.stockValue]
  rw [hmean]
  funext ω
  norm_num [Pi.sub_apply, Pi.mul_apply]

/-- Quoting the stock at four gives physical drift one. The finite-date
Föllmer–Schweizer hedge still holds half a share and leaves the same mortality
residual. Its initial reserve is three. -/
theorem unitLinked_withDrift :
    ∃ φ L : ℕ → Ω → ℝ, φ 1 = (fun _ ↦ 1 / 2) ∧ L 1 = mortalityResidual ∧
      Martingale (fun n ↦ L (min n 1)) information law ∧
      totalBenefit = (fun _ ↦ 3) + martingaleTransform φ driftedStock 1 + L 1 := by
  have hX : StronglyMeasurable[information 1] totalBenefit := by
    rw [show information 1 = (inferInstance : MeasurableSpace Ω)
      from Filtration.twoStep_of_ne_zero one_ne_zero]
    exact Measurable.of_discrete.stronglyMeasurable
  have hvar : ∀ n < 1, ∀ᵐ ω ∂law,
      0 < law[(FiniteFollmerSchweizer.innovation information law driftedStock n) ^ 2 |
        information n] ω := by
    intro n hn
    interval_cases n
    rw [drift_variance]
    exact .of_forall fun _ ↦ by norm_num
  obtain ⟨φ, L, -, -, hm, hφ, hV, -, -⟩ :=
    FiniteFollmerSchweizer.exists_decomposition driftedStock_adapted hX hvar
  have hφ₁ : φ 1 = fun _ ↦ 1 / 2 := by
    simpa only [zero_add, FiniteFollmerSchweizer.value_at_maturity, drift_holding] using
      hφ 0 Nat.zero_lt_one
  have hv₁ := hV 1 le_rfl
  rw [FiniteFollmerSchweizer.value_at_maturity, drift_value_zero] at hv₁
  refine ⟨φ, L, hφ₁, funext fun ω ↦ ?_, hm, hv₁⟩
  have hω := congrFun hv₁ ω
  simp only [Pi.add_apply, martingaleTransform_real, Finset.sum_range_one,
    zero_add, hφ₁, driftedStock, Nat.one_ne_zero, ↓reduceIte] at hω
  unfold totalBenefit benefit at hω
  unfold mortalityResidual
  linarith

end MathFinLib.Examples.UnitLinkedPaymentHedge
