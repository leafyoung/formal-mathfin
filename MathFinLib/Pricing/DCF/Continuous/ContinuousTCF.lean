/-
Copyright (c) 2026 Andreas Löffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andreas Löffler
-/
module

public import MathFinLib.Init
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic

/-!
# Total cash flow in continuous time

Conditional-mean calculus at a fixed valuation date and state, not an Itô model.

## Main definitions

`tcf`, `unleveredCost` and `uplift` describe cash-flow rates and discounting.

## Main results

* Difference between the TCF rate and WACC at a nonzero levered price.
* Limit of the annualized discrete TCF adjustment.
* Finite and infinite valuation from the discounted conditional gains equation.

## References

* [A. Löffler, *Zwei Anmerkungen zu WACC*][Loeffler2004], §C, Satz 2.
* [J. A. Miles and J. R. Ezzell, *The Weighted Average Cost of Capital*][MilesEzzell1980].

## Tags

continuous time, discounted cash flow, JEL G32
-/

@[expose] public section


open Filter MeasureTheory
open scoped Topology
noncomputable section
namespace MathFinLib.DCF.ContinuousTCF

/-- Expected capital gain plus total cash paid per unit of levered value. -/
def tcf (μ x v τ r l : ℝ) : ℝ := μ + (x + τ * r * l * v) / v

/-- Unlevered cost of capital: relative drift of the ex-dividend value plus
the payout yield. -/
def unleveredCost (μ d : ℝ → ℝ) : ℝ → ℝ := fun s => μ s + d s

/-- Same levered price, but unlevered payment. -/
def wacc (μ x v : ℝ) : ℝ := μ + x / v

/-- No proportionality or growth assumption is needed for the gap. -/
theorem tcf_gap (μ x v τ r l : ℝ) (hv : v ≠ 0) :
    tcf μ x v τ r l = wacc μ x v + τ * r * l := by
  unfold tcf wacc
  field_simp
  ring

/-- Simplified annualized right hand side of milesEzzell_tcf_adjustment. -/
def stepTCF (k r τ l h : ℝ) : ℝ := k - τ * r * l * (k - r) * h / (1 + r * h)

/-- Period rates k*h and r*h in the discrete adjustment, divided by h. -/
theorem annualize (k r τ l h : ℝ) (hh : 0 < h) :
    (k * h - τ * (r * h) * l * (k * h - r * h) / (1 + r * h)) / h =
      stepTCF k r τ l h := by
  unfold stepTCF
  field_simp

/-- Limit of rates, not convergence of stochastic price processes. -/
theorem tcf_limit (k r τ l : ℝ) :
    Tendsto (stepTCF k r τ l) (𝓝[>] (0 : ℝ)) (𝓝 k) := by
  have hc : ContinuousAt (stepTCF k r τ l) 0 := by
    unfold stepTCF
    fun_prop (disch := norm_num)
  have he : stepTCF k r τ l 0 = k := by simp [stepTCF]
  have h := hc.tendsto
  rw [he] at h
  exact h.mono_left nhdsWithin_le_nhds

/-- Factor accounting for tax savings per unit of levered value. -/
def uplift (a : ℝ → ℝ) (t s : ℝ) : ℝ := Real.exp (∫ u in t..s, a u)

/-- Integrating factor for feedback from value to debt. -/
theorem uplift_deriv {a : ℝ → ℝ} (ha : Continuous a) (t s : ℝ) :
    HasDerivAt (uplift a t) (uplift a t s * a s) s := by
  have h : HasDerivAt (fun z => ∫ u in t..z, a u) (a s) s :=
    intervalIntegral.integral_hasDerivAt_right (ha.intervalIntegrable t s)
      (ha.stronglyMeasurableAtFilter _ _) ha.continuousAt
  exact h.exp

/-- y and q are the risk-free discounted Q-means of the future levered
value and unlevered cash-flow rate. Keep the value at the cutoff T. -/
theorem tcf_cutoff {a q y : ℝ → ℝ} {t T : ℝ}
    (ha : Continuous a) (hq : Continuous q)
    (hy : ∀ s ∈ Set.uIcc t T, HasDerivAt y (-(q s + a s * y s)) s) :
    y t = (∫ s in t..T, uplift a t s * q s) + uplift a t T * y T := by
  have hc : Continuous (uplift a t) := continuous_iff_continuousAt.mpr
    fun s => (uplift_deriv ha t s).continuousAt
  have hd : ∀ s ∈ Set.uIcc t T, HasDerivAt (fun z => -(uplift a t z * y z))
      (uplift a t s * q s) s := by
    intro s hs
    have h := ((uplift_deriv ha t s).mul (hy s hs)).neg
    rw [show uplift a t s * q s =
        -(uplift a t s * a s * y s + uplift a t s * -(q s + a s * y s)) by ring]
    exact h
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((hc.mul hq).intervalIntegrable t T)
  have h0 : uplift a t t = 1 := by simp [uplift]
  rw [he, h0]
  ring

/-- Direct TCF valuation. z is the P-mean of the levered price discounted
at the TCF rate. b is the P-mean of total payments with the same discount.
This step requires neither a Q-law nor a growth assumption. -/
theorem tcf_valuation {b z : ℝ → ℝ} {t T : ℝ}
    (hb : Continuous b)
    (hz : ∀ s ∈ Set.uIcc t T, HasDerivAt z (-b s) s)
    (hend : z T = 0) :
    z t = ∫ s in t..T, b s := by
  have he := tcf_cutoff (a := fun _ => 0) (y := z) (t := t) (T := T)
    continuous_const hb (by
      intro s hs
      simpa only [zero_mul, add_zero] using hz s hs)
  simpa [uplift, hend] using he

/-- Termwise equivalence is an input. K and R are cumulative unlevered and
risk-free rates, p and m conditional means of unlevered payments under P and Q. -/
theorem wacc_valuation {a y K R p m : ℝ → ℝ} {t T : ℝ}
    (ha : Continuous a) (hq : Continuous (fun s => Real.exp (-R s) * m s))
    (hy : ∀ s ∈ Set.uIcc t T,
      HasDerivAt y (-(Real.exp (-R s) * m s + a s * y s)) s)
    (hend : y T = 0)
    (heq : ∀ s ∈ Set.uIcc t T, Real.exp (-R s) * m s = Real.exp (-K s) * p s) :
    y t = ∫ s in t..T, Real.exp ((∫ u in t..s, a u) - K s) * p s := by
  rw [tcf_cutoff ha hq hy, hend, mul_zero, add_zero]
  apply intervalIntegral.integral_congr
  intro s hs
  change uplift a t s * (Real.exp (-R s) * m s) =
    Real.exp ((∫ u in t..s, a u) - K s) * p s
  unfold uplift
  rw [heq s hs, sub_eq_add_neg, Real.exp_add, mul_assoc]

/-- At infinite life require the adjusted discounted value to vanish. -/
theorem tcf_perpetual {a q y : ℝ → ℝ} {t : ℝ}
    (ha : Continuous a) (hq : Continuous q)
    (hy : ∀ s, t ≤ s → HasDerivAt y (-(q s + a s * y s)) s)
    (htv : Tendsto (fun s => uplift a t s * y s) atTop (𝓝 0)) :
    Tendsto (fun T => ∫ s in t..T, uplift a t s * q s) atTop (𝓝 (y t)) := by
  have h : Tendsto (fun s => y t - uplift a t s * y s) atTop (𝓝 (y t - 0)) :=
    tendsto_const_nhds.sub htv
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop t] with T hT
  have he := tcf_cutoff (y := y) (t := t) (T := T) ha hq (by
    intro s hs
    rw [Set.uIcc_of_le hT] at hs
    exact hy s hs.1)
  exact sub_eq_of_eq_add he

end MathFinLib.DCF.ContinuousTCF

#print axioms MathFinLib.DCF.ContinuousTCF.tcf_gap
#print axioms MathFinLib.DCF.ContinuousTCF.annualize
#print axioms MathFinLib.DCF.ContinuousTCF.tcf_limit
#print axioms MathFinLib.DCF.ContinuousTCF.uplift_deriv
#print axioms MathFinLib.DCF.ContinuousTCF.tcf_cutoff
#print axioms MathFinLib.DCF.ContinuousTCF.tcf_valuation
#print axioms MathFinLib.DCF.ContinuousTCF.wacc_valuation
#print axioms MathFinLib.DCF.ContinuousTCF.tcf_perpetual
