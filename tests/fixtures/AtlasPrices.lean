/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

import MathFinLib.Pricing.CreditLinkedDebt
import MathFinLib.Pricing.DynamicValue
import MathFinLib.Pricing.RefractionCashflows
meta import MathFinLibTools.Index

/-!
# Price subjects in the compiled contract atlas

A typed cashflow price in a premise is not evidence for a contract. A conditional price in the
conclusion is evidence even when the claim has no syntactic `Contract` representation.
-/

open Lean Elab Command
open MathFinLib MathFinLib.Contracts MeasureTheory
open scoped NNReal

namespace AtlasPriceSubjects

private theorem interpreted {Ω : Type*} [MeasurableSpace Ω] (M : Market Unit Ω)
    (Q : Measure Ω) (c : CreditLinkedNote) :
    M.price Q c = ∫ ω, M.cashflowPV c ω ∂Q := Market.price_eq_integral_cashflowPV

private theorem hypothesisOnly {Ω : Type*} [MeasurableSpace Ω] (M : Market Unit Ω)
    (Q : Measure Ω) (c : CreditLinkedNote) {p : ℝ}
    (h : M.price Q c - M.price Q c ≤ p) : 0 ≤ p := by
  simpa only [sub_self] using h

private theorem conditional {Ω : Type*} [MeasurableSpace Ω] (M : Market Unit Ω)
    (Q : Measure Ω) (t : ℝ≥0) (c : CreditLinkedNote) (ω : Ω) :
    M.exDividendPriceAt Q t c ω = Q[M.remainingPV t c | M.𝓕 t] ω / M.deflator t ω := rfl

private theorem namedPayoff {Ω : Type*} [MeasurableSpace Ω] (M : Market Unit Ω)
    (Q : Measure Ω) (K : ℝ) (T : ℝ≥0) :
    (europeanCall K T).value Q M.deflator M.asset ≤ M.price Q (europeanCall K T) := le_rfl

private theorem selected {Ω : Type*} [MeasurableSpace Ω] (M : Market Unit Ω)
    (Q : Measure Ω) (pick : Ω → Bool) (K : ℝ) (T : ℝ≥0) :
    HasCashflows.valueOf Q M.deflator M.asset
      (fun ω ↦ if pick ω then europeanCall K T else europeanPut K T) =
    ∫ ω, (if pick ω then europeanCall K T else europeanPut K T).pathPV
      (fun t ↦ M.deflator t ω) (scenarioAt M.asset ω) ∂Q := rfl

private def Model.valueOf (_ : Contract Unit) : ℝ := 0

private theorem homonym (K : ℝ) (T : ℝ≥0) :
    Model.valueOf (europeanCall K T) = 0 := rfl

run_cmd do
  let check (decl subject : Name) (expected : Bool) : CommandElabM Unit := do
    let info ← getConstInfo decl
    let names := MathFinLibTools.Index.priceSubjects info.type (fun _ ↦ true)
    unless names.contains subject == expected do
      throwError "unexpected pricing subject {subject} in {decl}"
  let instanceName := `MathFinLib.Contracts.CreditLinkedNote.instHasCashflows
  check ``interpreted instanceName true
  check ``hypothesisOnly instanceName false
  check ``conditional instanceName true
  check ``namedPayoff `MathFinLib.Contracts.europeanCall true
  check ``selected `MathFinLib.Contracts.europeanCall true
  check ``selected `MathFinLib.Contracts.europeanPut true
  check ``MathFinLib.Market.isGreatest_swingCashflows `MathFinLib.Contracts.swingCashflows true
  check ``homonym `MathFinLib.Contracts.europeanCall false

end AtlasPriceSubjects
