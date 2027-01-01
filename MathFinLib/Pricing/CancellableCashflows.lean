/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.BermudanCashflows
public import MathFinLib.Pricing.PhysicalCashflowOption
public import MathFinLib.Probability.Discrete.SnellDuality

/-!
# Finite-notice cancellation of a payment stream

A party that owes a stream of payments can cancel at a scheduled notice date for a fee. It still
owes the payments dated strictly before notice. It owes the fee, not the ordinary payments, on
the notice date, and it does not owe later payments. This convention is distinct from calling a
bond after paying its current coupon. The underlying can be a swap with signed cashflows.

## Main definitions

* `Contracts.CashflowCancellation`: a stream stopped before the notice date, with a notice fee.
* `Contracts.cancelScheduledSwap`: the fixed-notice term sheet for a dated net settlement schedule.
* `Market.cancellationCostOf`: the expected actual payments and fee under a sampled notice rule.

## Main results

* `Contracts.CashflowCancellation.pathPV_add_savings`: the notice liability plus payments saved
  net of the fee equal the original stream, in every scenario.
* `Market.price_cancelScheduledSwap`: consistency of the term sheet and the realized payments.
* `Market.isLeast_cancellationCost`: the cheapest notice policy costs the original stream less
  the Snell value of the right to cancel. An extra date after the last ordinary payment with a
  zero fee represents no cancellation.

## References

* [D. Brigo and F. Mercurio, *Interest Rate Models --- Theory and Practice*][BrigoMercurio2006],
  section 3.3.

## Tags

Bermudan exercise, cancellable swap, notice fee, physical settlement, MSC 91G20
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal

namespace MathFinLib.Contracts

/-- The actual payments of a liability which is stopped before `notice`, with a fee at `notice`. -/
structure CashflowCancellation (ι : Type*) where
  /-- Ordinary cashflows of the unmodified liability. -/
  underlying : Contract ι
  /-- The date on which ordinary payments cease. -/
  notice : ℝ≥0
  /-- The amount paid in place of ordinary payments on the notice date. -/
  fee : ℝ

noncomputable instance {ι : Type*} : HasCashflows ι (CashflowCancellation ι) where
  cashflows c s := (c.underlying.cashflows s).filter (fun p ↦ decide (p.1 < c.notice)) ++
    [(c.notice, c.fee)]

/-- The actual cancellation preserves every strictly earlier payment. Its value plus that of
forgone current and future payments, net of the fee, equals the uncancelled value pathwise. -/
theorem CashflowCancellation.pathPV_add_savings {ι : Type*} (c : CashflowCancellation ι)
    (D : ℝ≥0 → ℝ) (s : Scenario ι) :
    HasCashflows.pathPV D s c +
      HasCashflows.pathPV (fun u ↦ if c.notice ≤ u then D u else 0) s
        (buyCashflowsAt c.notice c.fee c.underlying) = c.underlying.pathPV D s := by
  have hsplit (l : List (ℝ≥0 × ℝ)) :
      ((l.filter (fun p ↦ decide (p.1 < c.notice))).map (fun p ↦ D p.1 * p.2)).sum +
        (l.map (fun p ↦ (if c.notice ≤ p.1 then D p.1 else 0) * p.2)).sum =
        (l.map (fun p ↦ D p.1 * p.2)).sum := by
    induction l with
    | nil => simp
    | cons x l ih =>
      by_cases h : x.1 < c.notice
      · simp only [List.filter_cons, decide_eq_true_eq, h, ↓reduceIte, not_le.mpr h,
          List.map_cons, List.sum_cons, zero_mul, zero_add]
        rw [add_assoc, ih]
      · simp only [List.filter_cons, decide_eq_true_eq, h, ↓reduceIte, le_of_not_gt h,
          List.map_cons, List.sum_cons]
        rw [add_left_comm, ih]
  simp only [HasCashflows.pathPV, HasCashflows.cashflows, List.map_append, List.sum_append,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  change _ + D c.notice * c.fee +
    (buyCashflowsAt c.notice c.fee c.underlying).pathPV
      (fun u ↦ if c.notice ≤ u then D u else 0) s = _
  simp only [buyCashflowsAt, Contract.pathPV_both, Contract.pathPV_pay, Payoff.eval, le_refl,
    ↓reduceIte, mul_neg]
  rw [show (c.underlying.pathPV (fun u ↦ if c.notice ≤ u then D u else 0) s) =
    ((c.underlying.cashflows s).map (fun p ↦ (if c.notice ≤ p.1 then D p.1 else 0) * p.2)).sum from
      rfl, Contract.pathPV]
  linarith only [hsplit (c.underlying.cashflows s)]

/-- After a swap cancellation notice, keep all scheduled net settlements strictly before notice.
Replace the rest, including any settlement at notice, with the notice fee. -/
noncomputable def cancelScheduledSwap {ι : Type*} (settle : ℕ → ℝ≥0) (net : ℕ → Payoff ι)
    (n : ℕ) (notice : ℝ≥0) (fee : ℝ) : Contract ι :=
  (payFlows settle (fun j ↦ if settle j < notice then net j else .const 0) n).both
    (.pay notice (.const fee))

/-- The fixed notice term sheet on a finite schedule and the realized cancellation interpreter
give the same discounted payments. Zeroed scheduled settlements contribute nothing. -/
theorem pathPV_cancelScheduledSwap {ι : Type*} (settle : ℕ → ℝ≥0) (net : ℕ → Payoff ι)
    (n : ℕ) (notice : ℝ≥0) (fee : ℝ) (D : ℝ≥0 → ℝ) (s : Scenario ι) :
    (cancelScheduledSwap settle net n notice fee).pathPV D s =
      HasCashflows.pathPV D s (⟨payFlows settle net n, notice, fee⟩ : CashflowCancellation ι) := by
  have h (k : ℕ) :
      (payFlows settle (fun j ↦ if settle j < notice then net j else .const 0) k).pathPV D s =
      ((((payFlows settle net k).cashflows s).filter
        (fun p ↦ decide (p.1 < notice))).map (fun p ↦ D p.1 * p.2)).sum := by
    induction k with
    | zero => simp [payFlows, Contract.pathPV, Contract.cashflows]
    | succ k ih =>
      rw [payFlows, Contract.pathPV_both, ih]
      simp only [payFlows, Contract.cashflows, List.filter_append, List.map_append, List.sum_append]
      by_cases hk : settle k < notice <;> simp [Contract.pathPV_pay, Payoff.eval, hk]
  rw [cancelScheduledSwap, Contract.pathPV_both, h]
  simp [HasCashflows.pathPV, HasCashflows.cashflows, Contract.pathPV_pay, Payoff.eval]

end MathFinLib.Contracts

namespace MathFinLib.Market

open Contracts

variable {ι Ω : Type*} {m : MeasurableSpace Ω} (M : Market ι Ω) (Q : Measure Ω)
  {N : ℕ} {date : Fin (N + 1) → ℝ≥0}

/-- The value of the actual preserved payments and notice fee, for a sampled notice rule. -/
noncomputable def cancellationCostOf (hdate : Monotone date) (fee : Fin (N + 1) → ℝ)
    (c : Contract ι)
    (η : StoppingRule (ContinuousMarket.sampledFiltration M.𝓕 (monotone_sampleTimes hdate)) N) :
    ℝ :=
  HasCashflows.valueOf Q M.deflator M.asset
    (fun ω ↦ (⟨c, sampleTimes date (η.time ω), fee (Fin.clamp (η.time ω) N)⟩ :
      CashflowCancellation ι))

/-- Precommitting to a notice values the kept payments and the fee via the same discounted
expectation as any fixed schedule. This is a price when the law prices the market and the
discounted payments are integrable. -/
theorem price_cancelScheduledSwap (settle : ℕ → ℝ≥0) (net : ℕ → Payoff ι) (n : ℕ)
    (notice : ℝ≥0) (fee : ℝ) :
    M.price Q (cancelScheduledSwap settle net n notice fee) =
      M.price Q (⟨payFlows settle net n, notice, fee⟩ : CashflowCancellation ι) := by
  exact integral_congr_ae (.of_forall fun ω ↦ pathPV_cancelScheduledSwap
    settle net n notice fee (fun t ↦ M.deflator t ω) (scenarioAt M.asset ω))

/-- Valuing an adapted notice rule selects the canonical fixed-notice contract in each
scenario. This connects the per-notice term sheets to the stopping problem. -/
theorem cancellationCostOf_eq_valueOf_cancelScheduledSwap (hdate : Monotone date)
    (fee : Fin (N + 1) → ℝ) (settle : ℕ → ℝ≥0) (net : ℕ → Payoff ι) (n : ℕ)
    (η : StoppingRule (ContinuousMarket.sampledFiltration M.𝓕 (monotone_sampleTimes hdate)) N) :
    M.cancellationCostOf Q hdate fee (payFlows settle net n) η =
      HasCashflows.valueOf Q M.deflator M.asset (fun ω ↦
        cancelScheduledSwap settle net n (sampleTimes date (η.time ω))
          (fee (Fin.clamp (η.time ω) N))) :=
  integral_congr_ae (.of_forall fun ω ↦ (pathPV_cancelScheduledSwap settle net n
    (sampleTimes date (η.time ω)) (fee (Fin.clamp (η.time ω) N))
    (fun t ↦ M.deflator t ω) (scenarioAt M.asset ω)).symm)

/-- For each admissible notice rule, paying the cancelled liability is equivalent in value to
paying the uncancelled liability and receiving the forgone payments net of the notice fee. -/
theorem cancellationCostOf_add_exerciseValue (hdate : Monotone date) (fee : Fin (N + 1) → ℝ)
    (c : Contract ι)
    (hc : Integrable (M.cashflowPV c) Q)
    (hi : ∀ k, Integrable (M.cumDividendPV (date k) (buyCashflowsAt (date k) (fee k) c)) Q)
    (η : StoppingRule (ContinuousMarket.sampledFiltration M.𝓕 (monotone_sampleTimes hdate)) N) :
    M.cancellationCostOf Q hdate fee c η +
      M.cashflowExerciseValueOf Q hdate (fun k ↦ buyCashflowsAt (date k) (fee k) c) η =
        M.price Q c := by
  let U (n : ℕ) := M.cumDividendPV (sampleTimes date n)
    (buyCashflowsAt (sampleTimes date n) (fee (Fin.clamp n N)) c)
  have hU : Integrable (fun ω ↦ U (η.time ω) ω) Q := by
    rw [← stoppedValue_natCast U η.time]
    exact integrable_stoppedValue ℕ η.stopping
      (fun n ↦ hi (Fin.clamp n N)) (N := N) (fun ω ↦ WithTop.coe_le_coe.mpr (η.le_horizon ω))
  have hpath (ω : Ω) := (CashflowCancellation.mk c (sampleTimes date (η.time ω))
    (fee (Fin.clamp (η.time ω) N))).pathPV_add_savings
      (fun t ↦ M.deflator t ω) (scenarioAt M.asset ω)
  have hsave : M.cashflowExerciseValueOf Q hdate (fun k ↦ buyCashflowsAt (date k) (fee k) c) η =
      ∫ ω, U (η.time ω) ω ∂Q := by
    apply integral_congr_ae
    exact .of_forall fun ω ↦ (M.cumDividendPV_eq_pathPV _ _ ω).symm
  have hcost : M.cancellationCostOf Q hdate fee c η =
      ∫ ω, M.cashflowPV c ω - U (η.time ω) ω ∂Q := by
    apply integral_congr_ae
    refine .of_forall fun ω ↦ ?_
    change HasCashflows.pathPV (fun t ↦ M.deflator t ω) (scenarioAt M.asset ω)
      (⟨c, sampleTimes date (η.time ω), fee (Fin.clamp (η.time ω) N)⟩ : CashflowCancellation ι) =
        M.cashflowPV c ω - U (η.time ω) ω
    rw [show U (η.time ω) ω = HasCashflows.pathPV
      (fun t ↦ if sampleTimes date (η.time ω) ≤ t then M.deflator t ω else 0)
      (scenarioAt M.asset ω) (buyCashflowsAt (sampleTimes date (η.time ω))
        (fee (Fin.clamp (η.time ω) N)) c) from M.cumDividendPV_eq_pathPV _ _ _]
    exact eq_sub_of_add_eq (hpath ω)
  rw [hcost, hsave, M.price_eq_integral_cashflowPV, integral_sub hc hU, sub_add_cancel]

/-- Issuer-side finite-notice cancellation costs the straight liability less the value of
its cancellation right. There is a notice rule attaining this cost. -/
theorem isLeast_cancellationCost [IsProbabilityMeasure Q] (hdate : StrictMono date)
    (fee : Fin (N + 1) → ℝ) (c : Contract ι) (hc : Integrable (M.cashflowPV c) Q)
    (hi : ∀ k, Integrable (M.cumDividendPV (date k) (buyCashflowsAt (date k) (fee k) c)) Q) :
    IsLeast (range (M.cancellationCostOf Q hdate.monotone fee c))
      (M.price Q c - ∫ ω, snellEnvelope Q
        (ContinuousMarket.sampledFiltration M.𝓕 (monotone_sampleTimes hdate.monotone)) univ
        (M.cashflowExerciseReward Q date
          (fun k ↦ buyCashflowsAt (date k) (fee k) c)) N 0 ω ∂Q) := by
  obtain ⟨⟨η, hη⟩, hmax⟩ := M.isGreatest_cashflowExercise Q hdate _ hi
  refine ⟨⟨η, ?_⟩, ?_⟩
  · rw [← hη]
    exact eq_sub_of_add_eq (M.cancellationCostOf_add_exerciseValue Q hdate.monotone fee c hc hi η)
  · rintro _ ⟨θ, rfl⟩
    exact (sub_le_sub_left (hmax (mem_range_self θ)) _).trans_eq
      (eq_sub_of_add_eq
        (M.cancellationCostOf_add_exerciseValue Q hdate.monotone fee c hc hi θ)).symm

end MathFinLib.Market
