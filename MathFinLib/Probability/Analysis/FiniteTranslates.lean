/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Probability.Analysis.FiniteRank
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Functions whose translates span finitely many dimensions

Let `g` be continuous on `[0,∞)`. The kernel `(x, b) ↦ g (x + b)` is a sum of `n` products
`e i x * c i b` exactly when `g` solves a linear differential equation of order `n` with constant
coefficients, and it is enough to ask for the sum of products for shifts `b` in a short interval
`[0,t]`, `t > 0`. The proof does not assume that `g` is differentiable. The span of the translates
is finite dimensional and invariant under shifts, so it contains the averages of its members over
intervals of shifts. It is therefore closed under differentiation, and Cayley–Hamilton applied to
the derivative gives the equation. The converse is the flow of the companion matrix.

## Main definitions

* `FiniteTranslates.translate`, `FiniteTranslates.translateSpan`: the translates of `g` as
  functions on `[0,∞)`, and the span of those with shift in `[0,t]`.
* `FiniteTranslates.SolvesLinearODE`: `g` solves a linear differential equation of order `n` with
  constant coefficients on `[0,∞)`.

## Main results

* `FiniteTranslates.translate_mem_translateSpan`: if the translates by `b ∈ [0,t]`, `t > 0`, span
  finitely many dimensions, all translates lie in that span.
* `FiniteTranslates.exists_eq_sum_iff_solvesLinearODE`: a sum of `n` products is a differential
  equation of order `n`. The two directions are `FiniteTranslates.solvesLinearODE_of_finrank_le`
  and `FiniteTranslates.SolvesLinearODE.exists_eq_sum`.
* `FiniteTranslates.solvesLinearODE_one_iff`: for order one and `g 0 = 1`, the exponentials.
* `FiniteTranslates.linearIndependent_translate_inv_one_add`,
  `FiniteTranslates.not_solvesLinearODE_inv_one_add`: the translates of `1/(1+x)` are linearly
  independent, and `1/(1+x)` solves no such equation.

## References

* [S. Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], §12.2

## Tags

translates, finite-dimensional function space, linear differential equation, constant coefficients,
Cayley–Hamilton, exponential polynomial, MSC 26A24
-/

@[expose] public section

open Set MeasureTheory Polynomial
open scoped NNReal

namespace MathFinLib
namespace FiniteTranslates

/-- The translate `x ↦ g (x + b)` of `g`, as a function on `[0,∞)`. -/
def translate (g : ℝ → ℝ) (b : ℝ≥0) : ℝ≥0 → ℝ := fun x ↦ g (x + b)

/-- The span of the translates of `g` by the shifts `b ∈ [0,t]`, as functions on `[0,∞)`. -/
def translateSpan (g : ℝ → ℝ) (t : ℝ≥0) : Submodule ℝ (ℝ≥0 → ℝ) :=
  Submodule.span ℝ (translate g '' Iic t)

/-- `g` is `n` times continuously differentiable on `[0,∞)` and solves there a linear equation
`g⁽ⁿ⁾ + a_{n-1} g⁽ⁿ⁻¹⁾ + ⋯ + a₀ g = 0` with constant coefficients. Derivatives at `0` are
one-sided. -/
def SolvesLinearODE (n : ℕ) (g : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ n g (Ici 0) ∧ ∃ a : Fin n → ℝ, ∀ x ∈ Ici (0 : ℝ),
    iteratedDerivWithin n g (Ici 0) x + ∑ i, a i * iteratedDerivWithin i g (Ici 0) x = 0

/-- The shift by `b`, as a linear map on functions on `[0,∞)`. -/
private def shift (b : ℝ≥0) : (ℝ≥0 → ℝ) →ₗ[ℝ] (ℝ≥0 → ℝ) := LinearMap.funLeft ℝ ℝ (· + b)

@[simp] private lemma shift_apply (b : ℝ≥0) (h : ℝ≥0 → ℝ) (x : ℝ≥0) : shift b h x = h (x + b) := rfl

private lemma shift_translate (g : ℝ → ℝ) (b c : ℝ≥0) :
    shift b (translate g c) = translate g (c + b) := by
  ext x
  simp only [shift_apply, translate, NNReal.coe_add]
  ring_nf

variable {g : ℝ → ℝ}

private lemma translateSpan_mono {s t : ℝ≥0} (h : s ≤ t) : translateSpan g s ≤ translateSpan g t :=
  Submodule.span_mono (image_mono (Iic_subset_Iic.2 h))

/-- The shift by `b` carries the translates by at most `t` to translates by at most `t + b`. -/
private lemma shift_mem_translateSpan_add {t : ℝ≥0} {h : ℝ≥0 → ℝ} (hh : h ∈ translateSpan g t)
    (b : ℝ≥0) : shift b h ∈ translateSpan g (t + b) := by
  refine (Submodule.map_span_le (shift b) _ _).2 ?_ (Submodule.mem_map_of_mem hh)
  rintro _ ⟨c, hc, rfl⟩
  rw [shift_translate]
  exact Submodule.subset_span ⟨_, add_le_add_left (mem_Iic.1 hc) b, rfl⟩

/-- **Finitely many dimensions of short translates contain all translates.** If the translates by
`b ∈ [0,t]`, `t > 0`, span a finite-dimensional space, every translate lies in that space. -/
theorem translate_mem_translateSpan {t : ℝ≥0} (ht : 0 < t)
    [FiniteDimensional ℝ (translateSpan g t)] (b : ℝ≥0) : translate g b ∈ translateSpan g t := by
  obtain ⟨ε, ⟨hε, hεt⟩, hmin⟩ := exists_minimalFor_of_wellFoundedLT (· ∈ Ioc 0 t)
    (fun ε ↦ Module.finrank ℝ (translateSpan g ε)) ⟨t, ht, le_rfl⟩
  have : FiniteDimensional ℝ (translateSpan g ε) :=
    Submodule.finiteDimensional_of_le (translateSpan_mono hεt)
  have hδ : 0 < ε / 2 := by positivity
  have hδε : ε / 2 ≤ ε := half_le_self zero_le
  have heq : translateSpan g (ε / 2) = translateSpan g ε :=
    Submodule.eq_of_le_of_finrank_le (translateSpan_mono hδε)
      (hmin ⟨hδ, hδε.trans hεt⟩ (Submodule.finrank_mono (translateSpan_mono hδε)))
  have hshift {h : ℝ≥0 → ℝ} (hh : h ∈ translateSpan g ε) :
      shift (ε / 2) h ∈ translateSpan g ε := by
    simpa only [add_halves] using shift_mem_translateSpan_add (heq.ge hh) (ε / 2)
  have hall (n : ℕ) : ∀ b ≤ n * (ε / 2), translate g b ∈ translateSpan g ε := by
    induction n with
    | zero =>
      intro b hb
      exact Submodule.subset_span ⟨b, hb.trans (by simp), rfl⟩
    | succ n ih =>
      intro b hb
      rcases le_total b (ε / 2) with h | h
      · exact Submodule.subset_span ⟨b, h.trans hδε, rfl⟩
      · rw [← tsub_add_cancel_of_le h, ← shift_translate]
        refine hshift (ih _ (tsub_le_iff_right.2 (hb.trans_eq ?_)))
        push_cast
        ring
  obtain ⟨n, hn⟩ := exists_nat_ge (b / (ε / 2))
  exact translateSpan_mono hεt (hall n b ((div_le_iff₀ hδ).1 hn))

section Invariant

variable {t : ℝ≥0} (ht : 0 < t) [FiniteDimensional ℝ (translateSpan g t)]

include ht in
/-- If the translates by `b ∈ [0,t]`, `t > 0`, span finitely many dimensions, their span is
invariant under every shift. -/
private lemma shift_mem {h : ℝ≥0 → ℝ} (hh : h ∈ translateSpan g t) (b : ℝ≥0) :
    shift b h ∈ translateSpan g t := by
  refine (Submodule.span_le.2 ?_ : translateSpan g (t + b) ≤ translateSpan g t)
    (shift_mem_translateSpan_add hh b)
  rintro _ ⟨c, -, rfl⟩
  exact translate_mem_translateSpan ht c

omit [FiniteDimensional ℝ (translateSpan g t)] in
/-- If `g` is continuous on `[0,∞)`, every member of the span of its translates is continuous. -/
private lemma continuous_of_mem (hg : ContinuousOn g (Ici 0)) {h : ℝ≥0 → ℝ}
    (hh : h ∈ translateSpan g t) : Continuous h := by
  refine Submodule.span_induction (p := fun h _ ↦ Continuous h) ?_ continuous_const
    (fun _ _ _ _ h1 h2 ↦ h1.add h2) (fun c _ _ h1 ↦ h1.const_smul c) hh
  rintro _ ⟨c, -, rfl⟩
  exact hg.comp_continuous (by fun_prop) fun x ↦ by simpa using add_nonneg x.2 c.2

include ht

/-- For `g` continuous on `[0,∞)` whose translates by `b ∈ [0,t]`, `t > 0`, span finitely many
dimensions, every linear functional of the shift `S_b h` of a member `h` of the span is continuous
in `b`. -/
private lemma continuous_dual_shift (hg : ContinuousOn g (Ici 0)) (h : translateSpan g t)
    (φ : translateSpan g t →ₗ[ℝ] ℝ) :
    Continuous fun b ↦ φ ⟨shift b h, shift_mem ht h.2 b⟩ := by
  refine φ.continuous_of_finiteDimensional.comp (Continuous.subtype_mk ?_ _)
  exact continuous_pi fun x ↦ (continuous_of_mem hg h.2).comp (continuous_const.add continuous_id)

/-- The average `∫₀ᵈ S_b h db` stays in the span, and linear functionals pass inside it. -/
private lemma exists_average (hg : ContinuousOn g (Ici 0)) (h : translateSpan g t) (d : ℝ) :
    ∃ A : translateSpan g t, ∀ φ : translateSpan g t →ₗ[ℝ] ℝ,
      φ A = ∫ b in (0 : ℝ)..d, φ ⟨shift b.toNNReal h, shift_mem ht h.2 _⟩ := by
  let e := Module.finBasis ℝ (translateSpan g t)
  refine ⟨∑ i, (∫ b in (0 : ℝ)..d, e.coord i ⟨shift b.toNNReal h, shift_mem ht h.2 _⟩) • e i,
    fun φ ↦ ?_⟩
  have hc (i) : Continuous fun b : ℝ ↦ e.coord i ⟨shift b.toNNReal h, shift_mem ht h.2 _⟩ :=
    (continuous_dual_shift ht hg h (e.coord i)).comp continuous_real_toNNReal
  simp_rw [map_sum, map_smul, smul_eq_mul, ← intervalIntegral.integral_mul_const]
  refine (intervalIntegral.integral_finsetSum fun i _ ↦
    ((hc i).mul (continuous_const (y := φ (e i)))).intervalIntegrable _ _).symm.trans ?_
  refine intervalIntegral.integral_congr fun b _ ↦ ?_
  have hb := congrArg φ (e.sum_repr ⟨shift b.toNNReal h, shift_mem ht h.2 _⟩)
  simp only [map_sum, map_smul, smul_eq_mul] at hb
  exact hb

/-- **The span of the translates is closed under differentiation**, for `g` continuous on `[0,∞)`
whose translates by `b ∈ [0,t]`, `t > 0`, span finitely many dimensions. Derivatives at `0` are
one-sided. -/
private lemma exists_hasDerivWithinAt (hg : ContinuousOn g (Ici 0)) (h : translateSpan g t) :
    ∃ h' : translateSpan g t, ∀ x : ℝ≥0,
      HasDerivWithinAt (fun y : ℝ ↦ h.1 y.toNNReal) (h'.1 x) (Ici 0) x := by
  let W : Submodule ℝ (translateSpan g t) :=
    { carrier := {h | ∃ h' : translateSpan g t, ∀ x : ℝ≥0,
        HasDerivWithinAt (fun y : ℝ ↦ h.1 y.toNNReal) (h'.1 x) (Ici 0) x}
      zero_mem' := ⟨0, fun x ↦ hasDerivWithinAt_const _ _ _⟩
      add_mem' := fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ⟨a + b, fun x ↦ (ha x).add (hb x)⟩
      smul_mem' := fun c _ ⟨a, ha⟩ ↦ ⟨c • a, fun x ↦ (ha x).const_smul c⟩ }
  suffices hW : W = ⊤ by
    have : h ∈ W := hW ▸ Submodule.mem_top
    exact this
  by_contra hW
  obtain ⟨φ, hφ, hker⟩ := Submodule.exists_le_ker_of_lt_top W (lt_top_iff_ne_top.2 hW)
  refine hφ (LinearMap.ext fun h ↦ ?_)
  let F : ℝ → ℝ := fun b ↦ φ ⟨shift b.toNNReal h, shift_mem ht h.2 _⟩
  have hF : Continuous F := (continuous_dual_shift ht hg h φ).comp continuous_real_toNNReal
  have hzero : ∀ d ∈ Ici (0 : ℝ), ∫ b in (0 : ℝ)..d, F b = 0 := by
    intro d hd
    obtain ⟨A, hA⟩ := exists_average ht hg h d
    rw [← hA φ]
    refine hker ⟨⟨shift d.toNNReal h, shift_mem ht h.2 _⟩ - h, fun x ↦ ?_⟩
    have hHc : Continuous fun y : ℝ ↦ h.1 y.toNNReal :=
      (continuous_of_mem hg h.2).comp continuous_real_toNNReal
    have hval : ∀ y ∈ Ici (0 : ℝ), A.1 y.toNNReal
        = (∫ z in (0 : ℝ)..(y + d), h.1 z.toNNReal) - ∫ z in (0 : ℝ)..y, h.1 z.toNNReal := by
      intro y hy
      rw [intervalIntegral.integral_interval_sub_left (hHc.intervalIntegrable _ _)
        (hHc.intervalIntegrable _ _)]
      refine (hA ((LinearMap.proj y.toNNReal).comp (Submodule.subtype _))).trans ?_
      rw [← add_zero y, add_assoc, zero_add,
        ← intervalIntegral.integral_comp_add_left (fun z ↦ h.1 z.toNNReal) y]
      refine intervalIntegral.integral_congr fun b hb ↦ ?_
      rw [uIcc_of_le hd] at hb
      simp [Real.toNNReal_add hy hb.1]
    have hprim (z : ℝ) := intervalIntegral.integral_hasDerivAt_right
      (hHc.intervalIntegrable 0 z) (hHc.stronglyMeasurableAtFilter _ _) hHc.continuousAt
    have hd' := (((hprim (x + d)).comp_add_const (x : ℝ) d).sub (hprim x)).hasDerivWithinAt
      (s := Ici 0)
    refine (hd'.congr hval (hval _ x.2)).congr_deriv ?_
    rw [Real.toNNReal_add x.coe_nonneg hd, Real.toNNReal_coe]
    rfl
  have h1 := (intervalIntegral.integral_hasDerivAt_right (hF.intervalIntegrable 0 0)
    (hF.stronglyMeasurableAtFilter _ _) hF.continuousAt).hasDerivWithinAt (s := Ici 0)
  have h2 : HasDerivWithinAt (fun d ↦ ∫ b in (0 : ℝ)..d, F b) 0 (Ici 0) 0 :=
    (hasDerivWithinAt_const _ _ 0).congr hzero (hzero 0 self_mem_Ici)
  have h3 := (uniqueDiffOn_Ici (0 : ℝ) 0 self_mem_Ici).eq_deriv _ h1 h2
  have h0 : (⟨shift (0 : ℝ).toNNReal h, shift_mem ht h.2 _⟩ : translateSpan g t) = h :=
    Subtype.ext (funext fun x ↦ by simp)
  rw [← h0]
  exact h3

/-- The derivatives of an element of the span are the iterates of one linear map of the span. -/
private lemma exists_derivative_map (hg : ContinuousOn g (Ici 0)) :
    ∃ D : Module.End ℝ (translateSpan g t), ∀ (h : translateSpan g t) (x : ℝ≥0),
      HasDerivWithinAt (fun y : ℝ ↦ h.1 y.toNNReal) ((D h).1 x) (Ici 0) x := by
  let e := Module.finBasis ℝ (translateSpan g t)
  choose f hf using fun i ↦ exists_hasDerivWithinAt ht hg (e i)
  refine ⟨e.constr ℝ f, fun h x ↦ ?_⟩
  have hrepr (y : ℝ≥0) : h.1 y = ∑ i, e.repr h i * (e i).1 y := by
    have hy := congrArg (fun v : translateSpan g t ↦ v.1 y) (e.sum_repr h)
    simpa only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply,
      smul_eq_mul] using hy.symm
  have hsum := HasDerivWithinAt.fun_sum (u := Finset.univ)
    fun i _ ↦ (hf i x).const_mul (e.repr h i)
  refine (hsum.congr (fun y _ ↦ hrepr _) (hrepr _)).congr_deriv ?_
  simp [Module.Basis.constr_apply_fintype]

/-- **A finite-dimensional span of translates gives a differential equation.** If `g` is continuous
on `[0,∞)` and its translates by `b ∈ [0,t]`, `t > 0`, span a space of dimension at most `n`, then
`g` is `n` times continuously differentiable and solves a linear differential equation of order `n`
with constant coefficients on `[0,∞)`. -/
theorem solvesLinearODE_of_finrank_le (hg : ContinuousOn g (Ici 0)) {n : ℕ}
    (hn : Module.finrank ℝ (translateSpan g t) ≤ n) : SolvesLinearODE n g := by
  obtain ⟨D, hD⟩ := exists_derivative_map ht hg
  have hiter (k : ℕ) (h : translateSpan g t) : ∀ x ∈ Ici (0 : ℝ),
      iteratedDerivWithin k (fun y : ℝ ↦ h.1 y.toNNReal) (Ici 0) x
        = ((D ^ k) h).1 x.toNNReal := by
    induction k with
    | zero => simp
    | succ k ih =>
      intro x hx
      rw [iteratedDerivWithin_succ, derivWithin_congr ih (ih x hx), pow_succ']
      have := (hD ((D ^ k) h) x.toNNReal).derivWithin
        (uniqueDiffOn_Ici (0 : ℝ) _ x.toNNReal.2)
      rwa [Real.coe_toNNReal x hx] at this
  have hcont (k : ℕ) (h : translateSpan g t) :
      ContDiffOn ℝ k (fun y : ℝ ↦ h.1 y.toNNReal) (Ici 0) := by
    induction k generalizing h with
    | zero =>
      exact contDiffOn_zero.2 ((continuous_of_mem hg h.2).comp
        continuous_real_toNNReal).continuousOn
    | succ k ih =>
      push_cast
      refine (contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ici 0)).2
        ⟨fun x hx ↦ ?_, by simp, (ih (D h)).congr fun x hx ↦ ?_⟩
      · simpa [Real.coe_toNNReal x hx] using (hD h x.toNNReal).differentiableWithinAt
      · simpa using hiter 1 h x hx
  let γ : translateSpan g t := ⟨translate g 0, translate_mem_translateSpan ht 0⟩
  have hγ : EqOn g (fun y : ℝ ↦ γ.1 y.toNNReal) (Ici 0) := fun y hy ↦ by
    simp [γ, translate, Real.coe_toNNReal y hy]
  let p : ℝ[X] := D.charpoly * X ^ (n - Module.finrank ℝ (translateSpan g t))
  have hpm : p.Monic := D.charpoly_monic.mul (monic_X_pow _)
  have hpd : p.natDegree = n := by
    rw [D.charpoly_monic.natDegree_mul (monic_X_pow _), D.charpoly_natDegree, natDegree_X_pow,
      Nat.add_sub_of_le hn]
  have hp : aeval D p = 0 := by rw [map_mul, D.aeval_self_charpoly, zero_mul]
  refine ⟨(hcont n γ).congr hγ, fun i ↦ p.coeff i, fun x hx ↦ ?_⟩
  simp_rw [fun k ↦ iteratedDerivWithin_congr (n := k) hγ hx, fun k ↦ hiter k γ x hx]
  have h0 := congrArg (fun T : Module.End ℝ (translateSpan g t) ↦ (T γ).1 x.toNNReal) hp
  rw [aeval_eq_sum_range, hpd, Finset.sum_range_succ, ← hpd, hpm.coeff_natDegree, hpd] at h0
  simpa [Finset.sum_range, add_comm] using h0

end Invariant

/-- **A solution of a linear differential equation of order `n` with constant coefficients has
translates in one space of dimension at most `n`**: `g (x + b) = ∑ i, e i x * c i b`, with `c i`
continuous. -/
theorem SolvesLinearODE.exists_eq_sum {n : ℕ} (h : SolvesLinearODE n g) :
    ∃ e c : Fin n → ℝ≥0 → ℝ, (∀ i, Continuous (c i)) ∧
      ∀ x b : ℝ≥0, g (x + b) = ∑ i, e i x * c i b := by
  obtain ⟨hgc, a, ha⟩ := h
  rcases n.eq_zero_or_pos with rfl | hn
  · refine ⟨fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ ↦ continuous_const, fun x b ↦ ?_⟩
    simpa using ha (x + b) (add_nonneg x.2 b.2)
  let Γ : ℝ → Fin n → ℝ := fun x i ↦ iteratedDerivWithin i g (Ici 0) x
  let C : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := LinearMap.toContinuousLinearMap <|
    LinearMap.pi fun i ↦ if hi : (i : ℕ) + 1 < n then LinearMap.proj ⟨i + 1, hi⟩
      else -∑ j, a j • LinearMap.proj j
  have hdiff (i : Fin n) (x : ℝ) (hx : x ∈ Ici (0 : ℝ)) :
      HasDerivWithinAt (iteratedDerivWithin i g (Ici 0))
        (iteratedDerivWithin (i + 1) g (Ici 0) x) (Ici 0) x := by
    rw [iteratedDerivWithin_succ]
    exact (hgc.differentiableOn_iteratedDerivWithin (mod_cast i.2) (uniqueDiffOn_Ici 0) x
      hx).hasDerivWithinAt
  have hΓ (x : ℝ) (hx : x ∈ Ici (0 : ℝ)) : HasDerivWithinAt Γ (C (Γ x)) (Ici 0) x := by
    refine hasDerivWithinAt_pi.2 fun i ↦ (hdiff i x hx).congr_deriv ?_
    by_cases hi : (i : ℕ) + 1 < n
    · simp [C, Γ, hi]
    · have hin : (i : ℕ) + 1 = n := by omega
      rw [hin, eq_neg_of_add_eq_zero_left (ha x hx)]
      simp [C, Γ, hi]
  have hflow (b x : ℝ≥0) : Γ (x + b) = NormedSpace.exp ((x : ℝ) • C) (Γ b) := by
    have hmaps : MapsTo (fun z : ℝ ↦ z + b) (Ici 0) (Ici 0) :=
      fun z (hz : 0 ≤ z) ↦ add_nonneg hz b.coe_nonneg
    have hf (y : ℝ) (hy : 0 ≤ y) :
        HasDerivWithinAt (fun y ↦ Γ (y + b)) (C (Γ (y + b))) (Ici 0) y :=
      (HasDerivWithinAt.scomp (g₁ := Γ) y (hΓ (y + b) (hmaps hy))
        ((hasDerivAt_id' y).add_const (b : ℝ)).hasDerivWithinAt hmaps).congr_deriv (one_smul ℝ _)
    have he (y : ℝ) : HasDerivAt (fun y ↦ NormedSpace.exp (y • C) (Γ b))
        (C (NormedSpace.exp (y • C) (Γ b))) y :=
      (hasDerivAt_exp_smul_const' C y).clm_apply (hasDerivAt_const y (Γ b)) |>.congr_deriv
        (by simp)
    refine ODE_solution_unique (v := fun _ ↦ C) (K := ‖C‖₊) (a := 0) (b := x)
      (f := fun y ↦ Γ (y + b)) (g := fun y ↦ NormedSpace.exp (y • C) (Γ b))
      (fun _ ↦ C.lipschitzWith) (fun y hy ↦ (hf y hy.1).continuousWithinAt.mono Icc_subset_Ici_self)
      (fun y hy ↦ (hf y hy.1).mono (Ici_subset_Ici.2 hy.1))
      (fun y _ ↦ (he y).continuousAt.continuousWithinAt) (fun y _ ↦ (he y).hasDerivWithinAt)
      (by simp) (right_mem_Icc.2 x.2)
  refine ⟨fun i x ↦ NormedSpace.exp ((x : ℝ) • C) (fun j ↦ if i = j then 1 else 0) ⟨0, hn⟩,
    fun i b ↦ Γ b i, fun i ↦ ?_, fun x b ↦ ?_⟩
  · exact (hgc.continuousOn_iteratedDerivWithin (mod_cast i.2.le)
      (uniqueDiffOn_Ici 0)).comp_continuous (by fun_prop) fun b ↦ b.2
  · have h1 : g (x + b) = Γ (x + b) ⟨0, hn⟩ := by simp [Γ]
    rw [h1, hflow]
    have h2 := congrFun (((NormedSpace.exp ((x : ℝ) • C)).toLinearMap).pi_apply_eq_sum_univ (Γ b))
      ⟨0, hn⟩
    simpa [mul_comm] using h2

/-- **Finite rank of `g (x + b)` is a linear differential equation for `g`.** Let `g` be continuous
on `[0,∞)` and `t > 0`. The kernel `(x,b) ↦ g (x + b)` on `[0,∞) × [0,t]` is a sum of `n` products
exactly when `g` solves a linear differential equation of order `n` with constant coefficients on
`[0,∞)`. -/
theorem exists_eq_sum_iff_solvesLinearODE (hg : ContinuousOn g (Ici 0)) {t : ℝ≥0} (ht : 0 < t)
    (n : ℕ) :
    (∃ e c : Fin n → ℝ≥0 → ℝ, ∀ x : ℝ≥0, ∀ b ≤ t, g (x + b) = ∑ i, e i x * c i b) ↔
      SolvesLinearODE n g := by
  constructor
  · rintro ⟨e, c, h⟩
    have hle : translateSpan g t ≤ Submodule.span ℝ (range e) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨b, hb, rfl⟩
      refine (Submodule.mem_span_range_iff_exists_fun ℝ).2 ⟨fun i ↦ c i b, funext fun x ↦ ?_⟩
      simp [translate, h x b hb, mul_comm, Finset.sum_apply]
    have : FiniteDimensional ℝ (Submodule.span ℝ (range e)) :=
      FiniteDimensional.span_of_finite ℝ (finite_range e)
    have : FiniteDimensional ℝ (translateSpan g t) := Submodule.finiteDimensional_of_le hle
    exact solvesLinearODE_of_finrank_le ht hg
      ((Submodule.finrank_mono hle).trans ((finrank_range_le_card e).trans_eq (by simp)))
  · intro h
    obtain ⟨e, c, -, hec⟩ := h.exists_eq_sum
    exact ⟨e, c, fun x b _ ↦ hec x b⟩

/-- **Order one is the exponential**: a function `g` on `[0,∞)` with `g 0 = 1` solves a linear
equation of order one with constant coefficients exactly when `g x = e^{-κx}` for some real `κ`. -/
theorem solvesLinearODE_one_iff (h0 : g 0 = 1) :
    SolvesLinearODE 1 g ↔ ∃ κ : ℝ, ∀ x ∈ Ici (0 : ℝ), g x = Real.exp (-(κ * x)) := by
  constructor
  · rintro ⟨hd, a, ha⟩
    refine ⟨a 0, fun x hx ↦ ?_⟩
    have hg' (y : ℝ) (hy : y ∈ Ici (0 : ℝ)) : HasDerivWithinAt g (-a 0 * g y) (Ici 0) y := by
      refine (hd.differentiableOn (by simp) y hy).hasDerivWithinAt.congr_deriv ?_
      have := ha y hy
      simp only [iteratedDerivWithin_one, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, Fin.val_zero, iteratedDerivWithin_zero] at this
      linarith
    have he (y : ℝ) : HasDerivAt (fun y ↦ Real.exp (-(a 0 * y)))
        (-a 0 * Real.exp (-(a 0 * y))) y :=
      (((hasDerivAt_id' y).const_mul (a 0)).fun_neg.exp).congr_deriv (by ring)
    refine ODE_solution_unique (v := fun _ y ↦ -a 0 * y) (K := ‖-a 0‖₊) (a := 0) (b := x)
      (fun _ ↦ lipschitzWith_smul (-a 0)) (hd.continuousOn.mono Icc_subset_Ici_self)
      (fun y hy ↦ (hg' y hy.1).mono (Ici_subset_Ici.2 hy.1))
      (fun y _ ↦ (he y).continuousAt.continuousWithinAt) (fun y _ ↦ (he y).hasDerivWithinAt)
      (by simp [h0]) (right_mem_Icc.2 hx)
  · rintro ⟨κ, h⟩
    have hg : ContinuousOn g (Ici 0) :=
      (by fun_prop : Continuous fun x ↦ Real.exp (-(κ * x))).continuousOn.congr h
    refine (exists_eq_sum_iff_solvesLinearODE hg one_pos 1).1
      ⟨fun _ x ↦ Real.exp (-(κ * x)), fun _ b ↦ Real.exp (-(κ * b)), fun x b _ ↦ ?_⟩
    rw [h (x + b) (add_nonneg x.coe_nonneg b.coe_nonneg), Fin.sum_univ_one, ← Real.exp_add]
    ring_nf

/-- **The translates of `1/(1+x)` are linearly independent** as functions on `[0,∞)`. -/
theorem linearIndependent_translate_inv_one_add :
    LinearIndependent ℝ (translate fun x ↦ (1 + x)⁻¹) := by
  classical
  refine linearIndependent_iff'.2 fun s c hc i hi ↦ ?_
  let P : ℝ[X] := ∑ i ∈ s, C (c i) * ∏ j ∈ s.erase i, (X + C (1 + (j : ℝ)))
  have hP : P = 0 := by
    refine eq_zero_of_infinite_isRoot P ((Ici_infinite (0 : ℝ)).mono fun x hx ↦ ?_)
    have hx0 : (0 : ℝ) ≤ x := hx
    have hne (j : ℝ≥0) : x + (1 + (j : ℝ)) ≠ 0 := by positivity
    have h := congrArg (fun f : ℝ≥0 → ℝ ↦ (∏ j ∈ s, (x + (1 + (j : ℝ)))) * f x.toNNReal) hc
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, translate, Real.coe_toNNReal x hx0,
      Pi.zero_apply, mul_zero, Finset.mul_sum] at h
    rw [mem_ofPred_eq, IsRoot.def, eval_finsetSum, ← h]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [eval_mul, eval_C, eval_prod, eval_add, eval_X]
    rw [← Finset.mul_prod_erase s _ hj]
    have := hne j
    field_simp
    ring_nf
  have h := congrArg (eval (-(1 + (i : ℝ)))) hP
  simp only [P, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_add, eval_X, eval_zero] at h
  rw [Finset.sum_eq_single_of_mem i hi fun j hj hji ↦ ?_] at h
  · refine (mul_eq_zero.1 h).resolve_right (Finset.prod_ne_zero_iff.2 fun j hj ↦ ?_)
    have hji : (j : ℝ) ≠ i := NNReal.coe_injective.ne (Finset.ne_of_mem_erase hj)
    exact fun h ↦ hji (by linarith)
  · rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hji.symm, hi⟩) (by ring), mul_zero]

/-- **`1/(1+x)` solves no linear differential equation with constant coefficients on `[0,∞)`**,
of any order. -/
theorem not_solvesLinearODE_inv_one_add (n : ℕ) : ¬ SolvesLinearODE n fun x ↦ (1 + x)⁻¹ := by
  intro h
  obtain ⟨e, c, -, hec⟩ := h.exists_eq_sum
  have hrank := (Module.rank_span_range_le_of_eq_sum (v := translate fun x ↦ (1 + x)⁻¹)
    (e := e) (c := c) fun b ↦ funext fun x ↦ by simpa [translate, mul_comm] using hec x b).trans_lt
      Cardinal.natCast_lt_aleph0
  rw [rank_span linearIndependent_translate_inv_one_add,
    Cardinal.mk_range_eq _ linearIndependent_translate_inv_one_add.injective] at hrank
  exact hrank.not_ge (Cardinal.aleph0_le_mk _)

end FiniteTranslates
end MathFinLib
