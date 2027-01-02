/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Probability.Analysis.IndepFreezing
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.LebesgueBochner
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.Probability.CondVar

/-!
# Known factors and independent information in a conditional expectation

A factor known to the σ-algebra `m` leaves a conditional expectation given `m`. For the Bochner
conditional expectation the product must be integrable. The conditional expectation of a
nonnegative variable has no such condition: `P⁻[h · g | m] = h · P⁻[g | m]` for `h` measurable for
`m` (`condLExp_mul_left`). Two consequences:

* `h · g` is integrable as soon as `h · E[g | m]` is, for nonnegative `h` and `g`
  (`integrable_mul_of_integrable_mul_condExp`);
* the conditional mean squared distance of `Y` to a variable `Z` known to `m` is the conditional
  variance of `Y` plus `(E[Y | m] - Z)²`, also when `Z` is not square integrable
  (`condLExp_ofReal_sq_sub`). For `Z` in `L²` and in expectation this is
  `integral_sq_sub_eq_add_condExp`.

Independent information leaves a conditional expectation too: `E[X | m₁ ⊔ m₂] = E[X | m₁]` when
`m₂` is independent of a σ-algebra that contains `m₁` and for which `X` is measurable
(`condExp_sup_eq_condExp_of_indep`). It is the dual of `condExp_eq_condExp_of_indep`, where the
independent information enters `X` and not the condition.

## Main results

* `condLExp_mul_left`: `P⁻[h · g | m] = h · P⁻[g | m]`.
* `integrable_mul_of_integrable_mul_condExp`: integrability of a product from that of its
  conditional expectation.
* `condLExp_ofReal_sq_sub`: `P⁻[(Y - Z)² | m] = Var[Y | m] + (E[Y | m] - Z)²`.
* `condExp_sup_eq_condExp_of_indep`: `E[X | m₁ ⊔ m₂] = E[X | m₁]`.
* `condExp_ae_eq_of_condLExp_ofReal`: a real conditional expectation from its value in `ℝ≥0∞`.

## References

* [D. Williams, *Probability with Martingales*][Williams1991], §9.7

## Tags

conditional expectation, pull-out property, independence, bias-variance decomposition, MSC 60A10
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

variable {Ω : Type*} {m₁ m₂ m mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **A known factor leaves the conditional expectation of a nonnegative variable**:
`P⁻[h · g | m] = h · P⁻[g | m]` for `h` measurable for `m`. No integrability is needed. -/
theorem condLExp_mul_left [IsFiniteMeasure P] (hm : m ≤ mΩ) {h g : Ω → ℝ≥0∞}
    (hh : Measurable[m] h) (hg : AEMeasurable g P) :
    P⁻[h * g | m] =ᵐ[P] h * P⁻[g | m] := by
  have hae : P.withDensity g = P.withDensity (hg.mk g) := withDensity_congr_ae hg.ae_eq_mk
  refine (ae_eq_condLExp hm P _ (hh.mul (measurable_condLExp m P g)) fun s hs ↦ ?_).symm
  have htrim : (P.withDensity P⁻[g | m]).trim hm = (P.withDensity g).trim hm := by
    refine @Measure.ext _ m _ _ fun t ht ↦ ?_
    rw [trim_measurableSet_eq hm ht, trim_measurableSet_eq hm ht, withDensity_apply _ (hm t ht),
      withDensity_apply _ (hm t ht), setLIntegral_condLExp hm P g ht]
  have key (k : Ω → ℝ≥0∞) (hk : AEMeasurable k P) :
      ∫⁻ ω in s, (h * k) ω ∂P = ∫⁻ ω, s.indicator h ω ∂(P.withDensity k).trim hm := by
    rw [lintegral_trim hm (hh.indicator hs), lintegral_indicator (hm s hs),
      restrict_withDensity (hm s hs),
      lintegral_withDensity_eq_lintegral_mul₀ hk.restrict (hh.mono hm le_rfl).aemeasurable]
    simp only [mul_comm]
  rw [key _ (measurable_condLExp' m P g).aemeasurable, key g hg, htrim]

/-- **Integrability from the conditional expectation**: for nonnegative `h` known to `m` and
nonnegative integrable `g`, the product `h · g` is integrable if `h · E[g | m]` is. -/
theorem integrable_mul_of_integrable_mul_condExp [IsFiniteMeasure P] (hm : m ≤ mΩ) {h g : Ω → ℝ}
    (hh : StronglyMeasurable[m] h) (hh0 : 0 ≤ᵐ[P] h) (hg : Integrable g P) (hg0 : 0 ≤ᵐ[P] g)
    (hi : Integrable (h * P[g | m]) P) : Integrable (h * g) P := by
  refine ⟨(hh.mono hm).aestronglyMeasurable.mul hg.aestronglyMeasurable, ?_⟩
  have h1 : ∫⁻ ω, ‖(h * g) ω‖ₑ ∂P = ∫⁻ ω, ‖(h * P[g | m]) ω‖ₑ ∂P := by
    rw [← lintegral_condLExp hm]
    refine lintegral_congr_ae ?_
    have hc : Measurable[m] fun ω ↦ ENNReal.ofReal (h ω) := hh.measurable.ennreal_ofReal
    have e1 : (fun ω ↦ ‖(h * g) ω‖ₑ) =ᵐ[P]
        (fun ω ↦ ENNReal.ofReal (h ω)) * fun ω ↦ ENNReal.ofReal (g ω) := by
      filter_upwards [hh0, hg0] with ω h2 h3
      simp only [Pi.mul_apply, Real.eNorm_eq_ofReal (mul_nonneg h2 h3), ENNReal.ofReal_mul h2]
    have e2 : (fun ω ↦ ‖(h * P[g | m]) ω‖ₑ) =ᵐ[P]
        (fun ω ↦ ENNReal.ofReal (h ω)) * fun ω ↦ ENNReal.ofReal (P[g | m] ω) := by
      filter_upwards [hh0, condExp_nonneg (m := m) hg0] with ω h2 h3
      simp only [Pi.mul_apply, Real.eNorm_eq_ofReal (mul_nonneg h2 h3), ENNReal.ofReal_mul h2]
    refine (condLExp_congr_ae e1).trans ((condLExp_mul_left hm hc
      hg.aemeasurable.ennreal_ofReal).trans (.trans ?_ e2.symm))
    filter_upwards [condLExp_ofReal m hg hg0] with ω h2
    simp only [Pi.mul_apply, h2]
  rw [HasFiniteIntegral, h1]
  exact hi.2

/-- **The conditional bias-variance decomposition**: for `Y ∈ L²` and `Z` measurable for `m`, the
conditional mean squared distance of `Y` to `Z` is `Var[Y | m] + (E[Y | m] - Z)²`. The left side is
the conditional expectation of a nonnegative variable, so `Z` need not be square integrable. -/
theorem condLExp_ofReal_sq_sub [IsFiniteMeasure P] (hm : m ≤ mΩ) {Y Z : Ω → ℝ}
    (hY : MemLp Y 2 P) (hZ : StronglyMeasurable[m] Z) :
    P⁻[fun ω ↦ ENNReal.ofReal ((Y ω - Z ω) ^ 2) | m]
      =ᵐ[P] fun ω ↦ ENNReal.ofReal (Var[Y; P | m] ω + (P[Y | m] ω - Z ω) ^ 2) := by
  set U : Ω → ℝ := Y - P[Y | m] with hU
  set W : Ω → ℝ := P[Y | m] - Z with hW
  have hUL : MemLp U 2 P := hY.sub (hY.condExp one_le_two)
  have hU1 : Integrable U P := hUL.integrable one_le_two
  have hU2 : Integrable (U ^ 2) P := hUL.integrable_sq
  have hWm : StronglyMeasurable[m] W := stronglyMeasurable_condExp.sub hZ
  have hU0 : P[U | m] =ᵐ[P] 0 := by
    filter_upwards [condExp_sub (hY.integrable one_le_two) integrable_condExp m] with ω h1
    rw [hU, h1, Pi.sub_apply,
      condExp_of_stronglyMeasurable hm stronglyMeasurable_condExp integrable_condExp, sub_self,
      Pi.zero_apply]
  -- divide by the known factor `1 + W²`, so that the three terms of the square are integrable
  set a : Ω → ℝ := fun ω ↦ (1 + W ω ^ 2)⁻¹ with ha
  have hp (ω : Ω) : 0 < 1 + W ω ^ 2 := by positivity
  have hWc : Continuous fun x : ℝ ↦ (1 + x ^ 2)⁻¹ :=
    (by fun_prop : Continuous fun x : ℝ ↦ 1 + x ^ 2).inv₀ fun x ↦ by positivity
  have ham : StronglyMeasurable[m] a := hWc.comp_stronglyMeasurable hWm
  have hbm : StronglyMeasurable[m] fun ω ↦ 2 * W ω * a ω := (hWm.const_mul 2).mul ham
  have hcm : StronglyMeasurable[m] fun ω ↦ W ω ^ 2 * a ω := (hWm.pow 2).mul ham
  have hab : ∀ᵐ ω ∂P, ‖a ω‖ ≤ 1 := ae_of_all _ fun ω ↦ by
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 (hp ω))]
    exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg (W ω)])
  have hbb : ∀ᵐ ω ∂P, ‖2 * W ω * a ω‖ ≤ 1 := ae_of_all _ fun ω ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 (hp ω)), ← div_eq_mul_inv,
      div_le_one (hp ω), abs_le]
    constructor <;> nlinarith [sq_nonneg (W ω + 1), sq_nonneg (W ω - 1)]
  have hcb : ∀ᵐ ω ∂P, ‖W ω ^ 2 * a ω‖ ≤ 1 := ae_of_all _ fun ω ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (inv_pos.2 (hp ω)).le),
      ← div_eq_mul_inv, div_le_one (hp ω)]
    linarith
  have i1 : Integrable (a * U ^ 2) P := hU2.bdd_mul (ham.mono hm).aestronglyMeasurable hab
  have i2 : Integrable ((fun ω ↦ 2 * W ω * a ω) * U) P :=
    hU1.bdd_mul (hbm.mono hm).aestronglyMeasurable hbb
  have i3 : Integrable (fun ω ↦ W ω ^ 2 * a ω) P :=
    .of_bound (hcm.mono hm).aestronglyMeasurable 1 hcb
  have hG0 : 0 ≤ᵐ[P] (a * U ^ 2 + (fun ω ↦ 2 * W ω * a ω) * U + fun ω ↦ W ω ^ 2 * a ω) :=
    ae_of_all _ fun ω ↦ by
      have : (0 : ℝ) ≤ a ω * (U ω + W ω) ^ 2 := mul_nonneg (inv_pos.2 (hp ω)).le (sq_nonneg _)
      simp only [Pi.zero_apply, Pi.add_apply, Pi.mul_apply, Pi.pow_apply]
      linarith
  have hf : (fun ω ↦ ENNReal.ofReal ((Y ω - Z ω) ^ 2))
      = (fun ω ↦ ENNReal.ofReal (1 + W ω ^ 2)) * fun ω ↦ ENNReal.ofReal
        ((a * U ^ 2 + (fun ω ↦ 2 * W ω * a ω) * U + fun ω ↦ W ω ^ 2 * a ω) ω) := by
    funext ω
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (hp ω).le]
    congr 1
    have h1 : (1 + W ω ^ 2) * a ω = 1 := mul_inv_cancel₀ (hp ω).ne'
    have h2 : Y ω - Z ω = U ω + W ω := by simp [hU, hW]
    simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply]
    rw [h2]
    linear_combination -(U ω + W ω) ^ 2 * h1
  rw [hf]
  have hi := (i1.add i2).add i3
  have hqm : StronglyMeasurable[m] fun ω ↦ 1 + W ω ^ 2 := stronglyMeasurable_const.add (hWm.pow 2)
  filter_upwards [condLExp_mul_left hm hqm.measurable.ennreal_ofReal
      hi.aemeasurable.ennreal_ofReal,
    condLExp_ofReal m hi hG0, condExp_add (i1.add i2) i3 m, condExp_add i1 i2 m,
    condExp_mul_of_stronglyMeasurable_left ham i1 hU2,
    condExp_mul_of_stronglyMeasurable_left hbm i2 hU1, hU0] with ω h1 h2 h3 h4 h5 h6 h7
  refine h1.trans ?_
  rw [Pi.mul_apply, h2, ← ENNReal.ofReal_mul (hp ω).le, h3, Pi.add_apply, h4, Pi.add_apply, h5, h6,
    condExp_of_stronglyMeasurable hm hcm i3]
  congr 1
  have h8 : (1 + W ω ^ 2) * a ω = 1 := mul_inv_cancel₀ (hp ω).ne'
  have h9 : P[Y | m] ω - Z ω = W ω := rfl
  simp only [Pi.mul_apply, h7, Pi.zero_apply, h9]
  change _ = P[U ^ 2 | m] ω + _
  linear_combination (P[U ^ 2 | m] ω + W ω ^ 2) * h8

/-- **Independent information leaves the condition**: if `X` is integrable and measurable for `m`,
`m₁ ≤ m` and `m₂` is independent of `m`, then `E[X | m₁ ⊔ m₂] = E[X | m₁]`. -/
theorem condExp_sup_eq_condExp_of_indep [IsProbabilityMeasure P] (h₁ : m₁ ≤ m) (hm : m ≤ mΩ)
    (h₂ : m₂ ≤ mΩ) (hind : Indep m m₂ P) {X : Ω → ℝ}
    (hX : StronglyMeasurable[m] X) (hi : Integrable X P) :
    P[X | m₁ ⊔ m₂] =ᵐ[P] P[X | m₁] := by
  have h₁' := h₁.trans hm
  refine (ae_eq_condExp_of_forall_setIntegral_eq (sup_le h₁' h₂) hi
    (fun _ _ _ ↦ integrable_condExp.integrableOn) (fun A hA _ ↦ ?_)
    (stronglyMeasurable_condExp.mono
      (le_sup_left : m₁ ≤ m₁ ⊔ m₂)).aestronglyMeasurable).symm
  have hA' := sup_le h₁' h₂ A hA
  let I : Ω → ℝ := A.indicator fun _ ↦ 1
  have hI : Integrable I P := (integrable_const 1).indicator hA'
  have hIb : ∀ᵐ ω ∂P, ‖I ω‖ ≤ 1 := ae_of_all _ fun ω ↦ by
    by_cases hω : ω ∈ A <;> simp [I, hω]
  have hEb : ∀ᵐ ω ∂P, ‖(P[I | m₁]) ω‖ ≤ 1 := by
    simpa only [Real.norm_eq_abs] using ae_bdd_abs_condExp_of_ae_bdd_abs (m := m₁)
      (by simpa only [Real.norm_eq_abs] using hIb)
  have hIE := condExp_eq_condExp_of_indep h₁ hm h₂ hind
    (stronglyMeasurable_const.indicator hA).aestronglyMeasurable hI
  -- `∫_A V = E[V · E[1_A | m₁]]` for every integrable `V` known to `m`
  have key {V : Ω → ℝ} (hV : StronglyMeasurable[m] V) (hVi : Integrable V P) :
      ∫ ω in A, V ω ∂P = ∫ ω, (P[V | m₁] * P[I | m₁]) ω ∂P := by
    have hVI : Integrable (V * I) P := hVi.mul_bdd hI.aestronglyMeasurable hIb
    have hVE : Integrable (V * P[I | m₁]) P :=
      hVi.mul_bdd integrable_condExp.aestronglyMeasurable hEb
    calc ∫ ω in A, V ω ∂P = ∫ ω, (V * I) ω ∂P := by
          rw [← integral_indicator hA']
          refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
          by_cases hω : ω ∈ A <;> simp [I, hω]
      _ = ∫ ω, (V * P[I | m₁]) ω ∂P := by
          rw [← integral_condExp hm]
          refine integral_congr_ae ?_
          filter_upwards [condExp_mul_of_stronglyMeasurable_left hV hVI hI, hIE] with ω h1 h2
          rw [h1, Pi.mul_apply, Pi.mul_apply, h2]
      _ = ∫ ω, (P[V | m₁] * P[I | m₁]) ω ∂P := by
          rw [← integral_condExp h₁']
          exact integral_congr_ae (condExp_mul_of_stronglyMeasurable_right
            stronglyMeasurable_condExp hVE hVi)
  rw [key hX hi, key (stronglyMeasurable_condExp.mono h₁) integrable_condExp,
    condExp_of_stronglyMeasurable h₁' stronglyMeasurable_condExp integrable_condExp]

/-- **A conditional expectation read from its extended form**: for an integrable `f ≥ 0` and a
`g ≥ 0`, `P⁻[f | m] = g` in `ℝ≥0∞` gives `P[f | m] = g`. -/
theorem condExp_ae_eq_of_condLExp_ofReal {f g : Ω → ℝ} (hf : Integrable f P) (hf0 : 0 ≤ᵐ[P] f)
    (hg0 : 0 ≤ᵐ[P] g)
    (h : P⁻[fun ω ↦ ENNReal.ofReal (f ω) | m] =ᵐ[P] fun ω ↦ ENNReal.ofReal (g ω)) :
    P[f | m] =ᵐ[P] g := by
  filter_upwards [h, condLExp_ofReal m hf hf0, condExp_nonneg hf0, hg0] with ω h1 h2 h3 h4
  exact (ENNReal.ofReal_eq_ofReal_iff h3 h4).1 (h2.symm.trans h1)

end MathFinLib
