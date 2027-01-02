/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.LinearAlgebra.Matrix.Gershgorin
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import MathFinLib.Models.ModelFree.Knots
public import MathFinLib.Models.ModelFree.SVI.Parametrisation.Reduction
public import MathFinLib.Probability.Analysis.GluedFunctions

/-!
# The natural cubic spline over pillars: the moment system and its unique solution

A natural cubic spline interpolating values `y 0, …, y n` at strictly increasing pillars
`x 0 < ⋯ < x n` (e.g. an FX/equity vol smile sampled at pillar deltas) reduces, by the
textbook derivation (matching first derivatives at the interior pillars and imposing the
natural boundary conditions `M 0 = M n = 0`), to a linear system in the unknown interior
second derivatives (*moments*) `M 1, …, M (n-1)`. The system is defined here as the textbook
states it, and then proved to be that condition: it holds exactly when adjacent cubic pieces
have the same slope at the shared pillar (`momentMatrix_mulVec_eq_iff`). It is the normalized
moment form of
J. Stoer & R. Bulirsch, *Introduction to Numerical Analysis*, 3rd ed. (Springer, 2002),
§2.4.2: dividing each row of the standard natural-
spline system (stated on the same unknowns `M i`, with diagonal `2(h (i-1) + h i)`) by
`h (i-1) + h i` turns that diagonal into a constant `2` with off-diagonal weights
`μ i, λ i ≥ 0` summing to `1`. Existence and uniqueness of the natural cubic spline is
R. L. Burden & J. D. Faires, *Numerical Analysis*, 9th ed. (2011), Theorem 3.11; the
strict-diagonal-dominance step formalized here is the same nonsingularity argument that
theorem's proof uses, run on the normalized system.
The knots themselves — nodes, values, count, strict monotonicity — are carried by the
shared structure `MathFinLib.Knots` (`Knots.lean`), which the call-price interpolant
(`CallPriceInterpolation.lean`) and its quote predicate consume as well; the
knot-consuming theorems below are stated over it. Distinct from the parametric SVI smile
already in the repository (`MathFinLib.SVI`): this is a pillar-interpolation scheme, not a
functional form.

## Main definitions

* `gap`, `mu`, `lam` — the pillar gaps and the two tridiagonal weights of the normalized
  moment system (`μ i + λ i = 1` at every interior pillar).
* `rhs` — the moment system's right-hand side at an interior pillar.
* `momentMatrix` — the normalized moment-system matrix: constant diagonal `2`, off-diagonal
  entries `μ`, `λ` (the row reads `2 M j + μ j · M (j-1) + λ j · M (j+1)`).
* `interpSpline` — the standard piecewise-cubic formula built from the pillars, the data
  and a candidate moment sequence.
* `gluedSpline` — one function on the line: the cubics between the nodes, and the tangent lines
  at the two end nodes beyond them, joined by `glue`.

## Main results

* `momentMatrix_invertible` — the moment system's coefficient matrix is a unit, because it
  is strictly row diagonally dominant: Mathlib's `det_ne_zero_of_sum_row_lt_diag`
  (a corollary of Gershgorin's circle theorem) applied to the fact that every row has
  diagonal entry `2` and off-diagonal entries `μ, λ ≥ 0` with `μ + λ = 1 < 2`.
* `exists_unique_moments` — consequently the moment system has exactly one solution
  (`Matrix.mulVec_injective_iff_isUnit` for uniqueness, `A⁻¹ *ᵥ d` for existence): this is
  the textbook's "the matrix is nonsingular" step of natural-cubic-spline uniqueness.
* `hasDerivAt_interpSpline`, `hasDerivAt_deriv_interpSpline`, `deriv_interpSpline_left`,
  `deriv_interpSpline_right`, `deriv_deriv_interpSpline_left`, `deriv_deriv_interpSpline_right`
  — the slopes of a piece at its two ends, and its second derivative `M i`, `M (i+1)` there.
* `deriv_interpSpline_match_iff`, `momentMatrix_mulVec_eq_iff` — the moment equation at a pillar
  is exactly the slope matching of the two adjacent pieces, so the moment system (with natural
  ends) is exactly the `C¹` gluing condition.
* `exists_unique_natural_spline_moments` — there is exactly one moment sequence `M` with natural
  ends `M 0 = M n = 0` whose moment-form pieces have equal slopes (`C¹` matching) at every
  interior pillar.
* `gluedSpline_eq_interpSpline`, `gluedSpline_of_le`, `gluedSpline_of_ge`, `gluedSpline_node` —
  the glued function is the cubic on each interval, a straight line beyond the end nodes, and
  passes through every knot.
* `contDiff_gluedSpline`, `momentMatrix_mulVec_eq_iff_contDiff` — with natural ends the glued
  function is `C²` on the whole line when adjacent slopes match, and the moment system holds
  exactly when it is `C²`.
* `exists_contDiff_gluedSpline` — for at least three knots there are natural moments whose glued
  function is `C²` and interpolates the knots, and those moments are unique on `0, …, n`.
* `interpSpline_left_eq`, `interpSpline_right_eq` — the piecewise cubic `interpSpline`
  matches the pillar values `y i`, `y (i+1)` exactly at both ends of each piece
  `[x i, x (i+1)]`, for *any* moment sequence (the interpolation property does not depend
  on which system the moments solve).
* `svi_pillar_interpSpline_eq`, `svi_pillar_moments_unique` — the connection to the
  parametric SVI smile already in the repository: if the pillar values are samples of an
  SVI slice's total variance at the pillar log-strikes, the spline reproduces that sampled
  value exactly at both pillars of each piece, and the natural-spline moment system for
  those SVI-sampled pillars has exactly one solution.

## Scope

Beyond the end nodes `gluedSpline` continues by the tangent lines. That is a convention: the source
defines the spline on `[x 0, x n]` only. Uniqueness is of the moments, that is, among functions of
the form `gluedSpline q M`; that every `C²` piecewise-cubic interpolant with natural ends has this
form is not proved.
The derivation of the moment system from the spline conditions is replaced by the equivalence
`momentMatrix_mulVec_eq_iff`. The pillar values are arbitrary: nothing here says a spline through
a vol smile or call price smile is free of arbitrage.

## References

* [J. Stoer and R. Bulirsch, *Introduction to Numerical Analysis*][StoerBulirsch2002], §2.4.2
* [R. L. Burden and J. D. Faires, *Numerical Analysis*][BurdenFaires2011], Theorem 3.11

## Tags

natural cubic spline, moment system, twice continuously differentiable interpolation,
strict diagonal dominance, pillar interpolation, vol smile, MSC 91G60, JEL G13
-/

@[expose] public section

namespace MathFinLib
namespace CubicSpline

/-- The gap `h i = x (i+1) - x i` between consecutive pillars. -/
noncomputable def gap (x : ℕ → ℝ) (i : ℕ) : ℝ := x (i + 1) - x i

/-- The left tridiagonal weight `μ i = h (i-1) / (h (i-1) + h i)` of the natural-cubic-spline
moment system, at interior pillar index `i`. -/
noncomputable def mu (x : ℕ → ℝ) (i : ℕ) : ℝ :=
  gap x (i - 1) / (gap x (i - 1) + gap x i)

/-- The right tridiagonal weight `λ i = h i / (h (i-1) + h i) = 1 - μ i`. -/
noncomputable def lam (x : ℕ → ℝ) (i : ℕ) : ℝ :=
  gap x i / (gap x (i - 1) + gap x i)

/-- The moment system's right-hand side at interior pillar index `i`:
`d i = 6/(h (i-1) + h i) · ((y (i+1) - y i)/h i - (y i - y (i-1))/h (i-1))`. -/
noncomputable def rhs (x y : ℕ → ℝ) (i : ℕ) : ℝ :=
  6 / (gap x (i - 1) + gap x i) *
    ((y (i + 1) - y i) / gap x i - (y i - y (i - 1)) / gap x (i - 1))

theorem gap_pos {n : ℕ} (q : Knots n) {i : ℕ} (hi : i < n) :
    0 < gap q.node i :=
  sub_pos.mpr (q.node_mono (Set.mem_Iic.2 hi.le) (Set.mem_Iic.2 hi) (Nat.lt_succ_self _))

theorem mu_nonneg (x : ℕ → ℝ) {i : ℕ} (h1 : 0 < gap x (i - 1)) (h2 : 0 < gap x i) :
    0 ≤ mu x i :=
  div_nonneg h1.le (by positivity)

theorem lam_nonneg (x : ℕ → ℝ) {i : ℕ} (h1 : 0 < gap x (i - 1)) (h2 : 0 < gap x i) :
    0 ≤ lam x i :=
  div_nonneg h2.le (by positivity)

theorem mu_add_lam_eq_one (x : ℕ → ℝ) {i : ℕ} (h1 : 0 < gap x (i - 1)) (h2 : 0 < gap x i) :
    mu x i + lam x i = 1 := by
  unfold mu lam
  have hne : gap x (i - 1) + gap x i ≠ 0 := by positivity
  field_simp

/-- The tridiagonal moment-system matrix for the natural cubic spline on `n + 1` pillars
`x 0 < ⋯ < x n`, acting on the interior moments `M 1, …, M (n-1)` after the natural
boundary conditions `M 0 = M n = 0` have been substituted in. Row/column `j : Fin (n - 1)`
corresponds to pillar index `j.val + 1`. -/
noncomputable def momentMatrix (x : ℕ → ℝ) (n : ℕ) : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ :=
  Matrix.of fun j k : Fin (n - 1) ↦
    if k = j then (2 : ℝ)
    else if (k : ℕ) + 1 = (j : ℕ) then mu x ((j : ℕ) + 1)
    else if (j : ℕ) + 1 = (k : ℕ) then lam x ((j : ℕ) + 1)
    else 0

theorem momentMatrix_apply_self (x : ℕ → ℝ) (n : ℕ) (j : Fin (n - 1)) :
    momentMatrix x n j j = 2 := by
  simp [momentMatrix]

/-- A sum over `Fin m` that takes the value `c ≥ 0` where `P` holds and `0` elsewhere is at
most `c` when at most one index satisfies `P`. -/
theorem sum_fin_ite_const_le {m : ℕ} (P : Fin m → Prop) [DecidablePred P]
    (hP : ∀ a b, P a → P b → a = b) {c : ℝ} (hc : 0 ≤ c) :
    ∑ k : Fin m, (if P k then c else 0) ≤ c := by
  have hcard : (Finset.univ.filter P).card ≤ 1 :=
    Finset.card_le_one.mpr fun a ha b hb ↦ hP a b (by simpa using ha) (by simpa using hb)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  calc ((Finset.univ.filter P).card : ℝ) * c ≤ (1 : ℝ) * c := by gcongr; exact_mod_cast hcard
    _ = c := one_mul c

/-- **Strict row diagonal dominance of the moment-system matrix.** Every row has diagonal
entry `2` and off-diagonal entries `μ, λ ≥ 0` summing to at most `μ + λ = 1 < 2`, since a row
has at most two nonzero off-diagonal entries (the left and right tridiagonal neighbours). -/
theorem momentMatrix_dominant {n : ℕ} (q : Knots n) (hn : 2 ≤ n) (j : Fin (n - 1)) :
    ∑ k ∈ Finset.univ.erase j, ‖momentMatrix q.node n j k‖ < ‖momentMatrix q.node n j j‖ := by
  have hjn : (j : ℕ) < n := by omega
  have hjn' : (j : ℕ) + 1 < n := by omega
  have h1 : 0 < gap q.node (j : ℕ) := gap_pos q hjn
  have h2 : 0 < gap q.node ((j : ℕ) + 1) := gap_pos q hjn'
  have h1' : 0 < gap q.node (((j : ℕ) + 1) - 1) := by
    have heq : ((j : ℕ) + 1) - 1 = (j : ℕ) := by omega
    rwa [heq]
  have hmunn : 0 ≤ mu q.node ((j : ℕ) + 1) := mu_nonneg q.node h1' h2
  have hlamnn : 0 ≤ lam q.node ((j : ℕ) + 1) := lam_nonneg q.node h1' h2
  have hsum1 : mu q.node ((j : ℕ) + 1) + lam q.node ((j : ℕ) + 1) = 1 :=
    mu_add_lam_eq_one q.node h1' h2
  have hdiag : momentMatrix q.node n j j = 2 := momentMatrix_apply_self q.node n j
  rw [hdiag, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hpt (k : Fin (n - 1)) (hk : k ∈ Finset.univ.erase j) : ‖momentMatrix q.node n j k‖ ≤
      (if (k : ℕ) + 1 = (j : ℕ) then mu q.node ((j : ℕ) + 1) else 0) +
        (if (j : ℕ) + 1 = (k : ℕ) then lam q.node ((j : ℕ) + 1) else 0) := by
    have hkj : k ≠ j := Finset.ne_of_mem_erase hk
    by_cases ha : (k : ℕ) + 1 = (j : ℕ)
    · have hb : ¬ (j : ℕ) + 1 = (k : ℕ) := by omega
      simp only [momentMatrix, Matrix.of_apply, ite_eq_right hkj, ite_eq_left ha, ite_eq_right hb]
      rw [Real.norm_eq_abs, abs_of_nonneg hmunn]
      simp
    · by_cases hb : (j : ℕ) + 1 = (k : ℕ)
      · simp only [momentMatrix, Matrix.of_apply, ite_eq_right hkj, ite_eq_right ha, ite_eq_left hb]
        rw [Real.norm_eq_abs, abs_of_nonneg hlamnn]
        simp
      · simp only [momentMatrix, Matrix.of_apply, ite_eq_right hkj, ite_eq_right ha,
          ite_eq_right hb]
        simp
  calc ∑ k ∈ Finset.univ.erase j, ‖momentMatrix q.node n j k‖
      ≤ ∑ k ∈ Finset.univ.erase j,
          ((if (k : ℕ) + 1 = (j : ℕ) then mu q.node ((j : ℕ) + 1) else 0) +
            (if (j : ℕ) + 1 = (k : ℕ) then lam q.node ((j : ℕ) + 1) else 0)) :=
        Finset.sum_le_sum hpt
    _ ≤ ∑ k : Fin (n - 1),
          ((if (k : ℕ) + 1 = (j : ℕ) then mu q.node ((j : ℕ) + 1) else 0) +
            (if (j : ℕ) + 1 = (k : ℕ) then lam q.node ((j : ℕ) + 1) else 0)) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun k _ _ ↦ ?_
        positivity
    _ = (∑ k : Fin (n - 1), (if (k : ℕ) + 1 = (j : ℕ) then mu q.node ((j : ℕ) + 1) else 0)) +
          ∑ k : Fin (n - 1), (if (j : ℕ) + 1 = (k : ℕ) then lam q.node ((j : ℕ) + 1) else 0) :=
        Finset.sum_add_distrib
    _ ≤ mu q.node ((j : ℕ) + 1) + lam q.node ((j : ℕ) + 1) := by
        gcongr
        · exact sum_fin_ite_const_le (fun k : Fin (n - 1) ↦ (k : ℕ) + 1 = (j : ℕ))
            (fun a b ha hb ↦ Fin.ext (by omega)) hmunn
        · exact sum_fin_ite_const_le (fun k : Fin (n - 1) ↦ (j : ℕ) + 1 = (k : ℕ))
            (fun a b ha hb ↦ Fin.ext (by omega)) hlamnn
    _ = 1 := hsum1
    _ < 2 := by norm_num

/-- **Uniqueness of the natural cubic spline's interior moments** (the nonsingularity step
behind Burden & Faires, *Numerical Analysis*, 9th ed. (2011), Theorem 3.11, run on the
normalized moment system of Stoer & Bulirsch, *Introduction to Numerical Analysis*, 3rd
ed. (2002), §2.4.2): the moment system's coefficient matrix is a unit. A strictly row
diagonally dominant real matrix has nonzero determinant (`det_ne_zero_of_sum_row_lt_diag`,
Mathlib's `Gershgorin.lean`), hence is a unit (`Matrix.isUnit_iff_isUnit_det`). -/
theorem momentMatrix_invertible {n : ℕ} (q : Knots n) (hn : 2 ≤ n) :
    IsUnit (momentMatrix q.node n) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  exact det_ne_zero_of_sum_row_lt_diag (momentMatrix_dominant q hn)

/-- **Existence and uniqueness of the natural cubic spline's interior moments.** The linear
system `momentMatrix q.node n *ᵥ M = d` of the knots `q` — the natural-boundary moment
system, with `d` the right-hand side `rhs` at each interior pillar — has exactly one
solution `M`. -/
theorem exists_unique_moments {n : ℕ} (q : Knots n) (hn : 2 ≤ n) :
    ∃! M : Fin (n - 1) → ℝ,
      (momentMatrix q.node n).mulVec M =
        fun j : Fin (n - 1) ↦ rhs q.node q.value ((j : ℕ) + 1) := by
  have hU : IsUnit (momentMatrix q.node n) := momentMatrix_invertible q hn
  have hdet : IsUnit (momentMatrix q.node n).det := (Matrix.isUnit_iff_isUnit_det _).mp hU
  refine ⟨(momentMatrix q.node n)⁻¹.mulVec
    (fun j : Fin (n - 1) ↦ rhs q.node q.value ((j : ℕ) + 1)), ?_, fun M' hM' ↦ ?_⟩
  · dsimp only
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  · apply Matrix.mulVec_injective_iff_isUnit.mpr hU
    rw [hM', Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-! ## Exact interpolation at the pillars -/

/-- The standard piecewise-cubic formula on the piece `[x i, x (i+1)]`, built from the gap,
the two pillar values and the two candidate moments `Mi = M i`, `Mi1 = M (i+1)`: the moment
form of the natural cubic spline piece, equivalent to the one in J. Stoer & R. Bulirsch,
*Introduction to Numerical Analysis*, 3rd ed. (2002), §2.4.2 (regrouped here into two
linear-in-`t` terms rather than kept in their own `A j, B j` grouping). Defined for any
moment sequence `M`, independent of which linear system (if any) it solves. -/
noncomputable def interpSpline (x y : ℕ → ℝ) (M : ℕ → ℝ) (i : ℕ) (t : ℝ) : ℝ :=
  M i * (x (i + 1) - t) ^ 3 / (6 * gap x i) + M (i + 1) * (t - x i) ^ 3 / (6 * gap x i) +
    (y i / gap x i - M i * gap x i / 6) * (x (i + 1) - t) +
    (y (i + 1) / gap x i - M (i + 1) * gap x i / 6) * (t - x i)

/-- The piecewise cubic matches the left pillar value exactly:
`interpSpline x y M i (x i) = y i`. -/
theorem interpSpline_left_eq (x y M : ℕ → ℝ) {i : ℕ} (hgap : gap x i ≠ 0) :
    interpSpline x y M i (x i) = y i := by
  unfold interpSpline gap at *
  have hgap' : x (i + 1) - x i ≠ 0 := hgap
  field_simp
  ring

/-- The piecewise cubic matches the right pillar value exactly:
`interpSpline x y M i (x (i+1)) = y (i+1)`. -/
theorem interpSpline_right_eq (x y M : ℕ → ℝ) {i : ℕ} (hgap : gap x i ≠ 0) :
    interpSpline x y M i (x (i + 1)) = y (i + 1) := by
  unfold interpSpline gap at *
  have hgap' : x (i + 1) - x i ≠ 0 := hgap
  field_simp
  ring

/-! ## Derivatives: the moment system is the `C¹` gluing condition -/

/-- The first derivative of the piecewise cubic on `[x i, x (i+1)]`, in moment form. -/
theorem hasDerivAt_interpSpline (x y M : ℕ → ℝ) (i : ℕ) (t : ℝ) :
    HasDerivAt (interpSpline x y M i)
      (-(M i * (x (i + 1) - t) ^ 2 / (2 * gap x i)) + M (i + 1) * (t - x i) ^ 2 / (2 * gap x i)
        - (y i / gap x i - M i * gap x i / 6) + (y (i + 1) / gap x i - M (i + 1) * gap x i / 6))
      t := by
  have h1 : HasDerivAt (fun u : ℝ ↦ x (i + 1) - u) (-1) t :=
    ((hasDerivAt_id' t).neg).const_add (x (i + 1))
  have h2 : HasDerivAt (fun u : ℝ ↦ u - x i) 1 t := (hasDerivAt_id' t).sub_const (x i)
  have h3 := (h1.mul (h1.mul h1)).const_mul (M i)
  have h4 := (h2.mul (h2.mul h2)).const_mul (M (i + 1))
  have h := (((h3.div_const (6 * gap x i)).add (h4.div_const (6 * gap x i))).add
    (h1.const_mul (y i / gap x i - M i * gap x i / 6))).add
    (h2.const_mul (y (i + 1) / gap x i - M (i + 1) * gap x i / 6))
  convert h using 1
  · funext u
    simp only [interpSpline, Pi.add_apply, Pi.mul_apply]
    ring
  · simp only [Pi.mul_apply]
    ring

/-- The second derivative of the piecewise cubic on `[x i, x (i+1)]`: linear interpolation of the
two moments. -/
theorem hasDerivAt_deriv_interpSpline (x y M : ℕ → ℝ) (i : ℕ) (t : ℝ) :
    HasDerivAt (deriv (interpSpline x y M i))
      (M i * (x (i + 1) - t) / gap x i + M (i + 1) * (t - x i) / gap x i) t := by
  have hfun : deriv (interpSpline x y M i) = fun t ↦
      -(M i * (x (i + 1) - t) ^ 2 / (2 * gap x i)) + M (i + 1) * (t - x i) ^ 2 / (2 * gap x i)
        - (y i / gap x i - M i * gap x i / 6) + (y (i + 1) / gap x i - M (i + 1) * gap x i / 6) :=
    funext fun t ↦ (hasDerivAt_interpSpline x y M i t).deriv
  rw [hfun]
  have h1 : HasDerivAt (fun u : ℝ ↦ x (i + 1) - u) (-1) t :=
    ((hasDerivAt_id' t).neg).const_add (x (i + 1))
  have h2 : HasDerivAt (fun u : ℝ ↦ u - x i) 1 t := (hasDerivAt_id' t).sub_const (x i)
  have h3 := (h1.mul h1).const_mul (M i)
  have h4 := (h2.mul h2).const_mul (M (i + 1))
  have h := (((h3.div_const (2 * gap x i)).neg.add (h4.div_const (2 * gap x i))).sub_const
    (y i / gap x i - M i * gap x i / 6)).add_const
    (y (i + 1) / gap x i - M (i + 1) * gap x i / 6)
  convert h using 1
  · funext u
    simp only [Pi.add_apply, Pi.mul_apply, Pi.neg_apply]
    ring
  · ring

/-- The slope of the piece `[x i, x (i+1)]` at its right end. -/
theorem deriv_interpSpline_right (x y M : ℕ → ℝ) {i : ℕ} (hgap : gap x i ≠ 0) :
    deriv (interpSpline x y M i) (x (i + 1)) =
      (y (i + 1) - y i) / gap x i + gap x i * M i / 6 + gap x i * M (i + 1) / 3 := by
  rw [(hasDerivAt_interpSpline x y M i _).deriv]
  unfold gap at *
  field_simp
  ring

/-- The slope of the piece `[x i, x (i+1)]` at its left end. -/
theorem deriv_interpSpline_left (x y M : ℕ → ℝ) {i : ℕ} (hgap : gap x i ≠ 0) :
    deriv (interpSpline x y M i) (x i) =
      (y (i + 1) - y i) / gap x i - gap x i * M i / 3 - gap x i * M (i + 1) / 6 := by
  rw [(hasDerivAt_interpSpline x y M i _).deriv]
  unfold gap at *
  field_simp
  ring

/-- The curvature of the piece `[x i, x (i+1)]` at its left end is the moment `M i`. -/
theorem deriv_deriv_interpSpline_left (x y M : ℕ → ℝ) {i : ℕ} (hgap : gap x i ≠ 0) :
    deriv (deriv (interpSpline x y M i)) (x i) = M i := by
  rw [(hasDerivAt_deriv_interpSpline x y M i _).deriv]
  unfold gap at *
  field_simp
  ring

/-- The curvature of the piece `[x i, x (i+1)]` at its right end is the moment `M (i+1)`. -/
theorem deriv_deriv_interpSpline_right (x y M : ℕ → ℝ) {i : ℕ} (hgap : gap x i ≠ 0) :
    deriv (deriv (interpSpline x y M i)) (x (i + 1)) = M (i + 1) := by
  rw [(hasDerivAt_deriv_interpSpline x y M i _).deriv]
  unfold gap at *
  field_simp
  ring

/-- **The moment equation at an interior pillar is the first-derivative matching of the two
adjacent pieces.** For consecutive gaps `h i, h (i+1) ≠ 0` with positive sum, the pieces on
`[x i, x (i+1)]` and `[x (i+1), x (i+2)]` have the same slope at `x (i+1)` exactly when row `i`
of the moment system holds: `μ M i + 2 M (i+1) + λ M (i+2) = rhs`. -/
theorem deriv_interpSpline_match_iff (x y M : ℕ → ℝ) {i : ℕ} (h0 : 0 < gap x i)
    (h1 : 0 < gap x (i + 1)) :
    deriv (interpSpline x y M i) (x (i + 1)) = deriv (interpSpline x y M (i + 1)) (x (i + 1)) ↔
      mu x (i + 1) * M i + 2 * M (i + 1) + lam x (i + 1) * M (i + 2) = rhs x y (i + 1) := by
  rw [deriv_interpSpline_right x y M h0.ne', deriv_interpSpline_left x y M h1.ne']
  have hs : gap x i + gap x (i + 1) ≠ 0 := by positivity
  have key : mu x (i + 1) * M i + 2 * M (i + 1) + lam x (i + 1) * M (i + 2) - rhs x y (i + 1) =
      6 / (gap x i + gap x (i + 1)) *
        (((y (i + 1) - y i) / gap x i + gap x i * M i / 6 + gap x i * M (i + 1) / 3) -
          ((y (i + 1 + 1) - y (i + 1)) / gap x (i + 1) - gap x (i + 1) * M (i + 1) / 3 -
            gap x (i + 1) * M (i + 1 + 1) / 6)) := by
    simp only [mu, lam, rhs, Nat.add_sub_cancel]
    field_simp
    ring
  rw [← sub_eq_zero, ← sub_eq_zero (a := mu x (i + 1) * M i + 2 * M (i + 1) +
    lam x (i + 1) * M (i + 2)), key, mul_eq_zero]
  simp [hs]

/-- A sum over `Fin m` that takes the value `c` at the index whose value is `a : ℕ` and `0`
elsewhere is `c` when `a < m` and `0` otherwise. -/
theorem sum_fin_ite_val_eq {m : ℕ} (a : ℕ) (c : ℝ) :
    ∑ k : Fin m, (if (k : ℕ) = a then c else 0) = if a < m then c else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨a, h⟩ : Fin m)]
    · simp
    · exact fun k _ hk ↦ ite_eq_right fun hka ↦ hk (Fin.ext hka)
    · simp
  · exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right fun hk ↦ h (by have := k.2; omega)

/-- **A row of the moment system.** Applied to the interior moments `M 1, …, M (n-1)` of a
sequence with natural ends `M 0 = M n = 0`, row `j` of `momentMatrix` reads
`μ M j + 2 M (j+1) + λ M (j+2)`: the missing neighbours at the two ends are the zero moments. -/
theorem momentMatrix_mulVec_apply {n : ℕ} (x M : ℕ → ℝ) (hM0 : M 0 = 0) (hMn : M n = 0)
    (j : Fin (n - 1)) :
    (momentMatrix x n).mulVec (fun k : Fin (n - 1) ↦ M ((k : ℕ) + 1)) j =
      mu x ((j : ℕ) + 1) * M j + 2 * M ((j : ℕ) + 1) +
        lam x ((j : ℕ) + 1) * M ((j : ℕ) + 2) := by
  have hj := j.2
  have hpt (k : Fin (n - 1)) : momentMatrix x n j k * M ((k : ℕ) + 1) =
      (if (k : ℕ) = j then 2 * M ((j : ℕ) + 1) else 0) +
        (if (k : ℕ) + 1 = j then mu x ((j : ℕ) + 1) * M j else 0) +
        (if (k : ℕ) = j + 1 then lam x ((j : ℕ) + 1) * M ((j : ℕ) + 2) else 0) := by
    simp only [momentMatrix, Matrix.of_apply, Fin.ext_iff]
    split_ifs <;> try (exfalso; omega)
    all_goals (simp only [add_zero, zero_add, zero_mul]; try (congr 1; try (congr 1; try omega)))
  have s1 : ∑ k : Fin (n - 1), (if (k : ℕ) = j then 2 * M ((j : ℕ) + 1) else 0) =
      2 * M ((j : ℕ) + 1) := by
    rw [sum_fin_ite_val_eq]; exact ite_eq_left hj
  have s2 : ∑ k : Fin (n - 1),
      (if (k : ℕ) + 1 = j then mu x ((j : ℕ) + 1) * M j else 0) =
        mu x ((j : ℕ) + 1) * M j := by
    rcases Nat.eq_zero_or_pos (j : ℕ) with h0 | hpos
    · have h : M (j : ℕ) = 0 := by rw [h0, hM0]
      rw [h, mul_zero]
      exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right (by omega)
    · obtain ⟨j', hj'⟩ : ∃ j', (j : ℕ) = j' + 1 := ⟨j - 1, by omega⟩
      simp_rw [hj', Nat.add_right_cancel_iff]
      rw [sum_fin_ite_val_eq]
      exact ite_eq_left (by omega)
  have s3 : ∑ k : Fin (n - 1),
      (if (k : ℕ) = j + 1 then lam x ((j : ℕ) + 1) * M ((j : ℕ) + 2) else 0) =
        lam x ((j : ℕ) + 1) * M ((j : ℕ) + 2) := by
    rw [sum_fin_ite_val_eq]
    by_cases hlt : (j : ℕ) + 1 < n - 1
    · exact ite_eq_left hlt
    · rw [ite_eq_right hlt, show (j : ℕ) + 2 = n by omega, hMn, mul_zero]
  simp only [Matrix.mulVec, dotProduct, hpt, Finset.sum_add_distrib, s1, s2, s3]
  ring

/-- **The moment system is exactly the `C¹` gluing condition.** For moments with natural ends
`M 0 = M n = 0`, the interior moments solve the moment system if and only if every pair of
adjacent pieces `interpSpline q.node q.value M i`, `interpSpline q.node q.value M (i+1)` has
the same slope at the shared node `q.node (i+1)`. -/
theorem momentMatrix_mulVec_eq_iff {n : ℕ} (q : Knots n) (M : ℕ → ℝ)
    (hM0 : M 0 = 0) (hMn : M n = 0) :
    (momentMatrix q.node n).mulVec (fun k : Fin (n - 1) ↦ M ((k : ℕ) + 1)) =
        (fun j : Fin (n - 1) ↦ rhs q.node q.value ((j : ℕ) + 1)) ↔
      ∀ i, i + 2 ≤ n →
        deriv (interpSpline q.node q.value M i) (q.node (i + 1)) =
          deriv (interpSpline q.node q.value M (i + 1)) (q.node (i + 1)) := by
  constructor
  · intro h i hi
    have := congrFun h ⟨i, by omega⟩
    rw [momentMatrix_mulVec_apply q.node M hM0 hMn] at this
    exact (deriv_interpSpline_match_iff q.node q.value M (gap_pos q (by omega))
      (gap_pos q (by omega))).2 this
  · refine fun h ↦ funext fun j ↦ ?_
    rw [momentMatrix_mulVec_apply q.node M hM0 hMn]
    exact (deriv_interpSpline_match_iff q.node q.value M (gap_pos q (by omega))
      (gap_pos q (by omega))).1 (h j (by omega))

/-- **The natural cubic-spline moments exist and are unique.** For knots `q : Knots n` with `2 ≤ n`
(strictly increasing nodes, values `q.value`), there is a moment sequence with natural ends
`M 0 = M n = 0` for which adjacent pieces of `interpSpline` match in slope at every interior
pillar, and it is the only one on `0, …, n`. Separately, each piece interpolates the data
(`interpSpline_left_eq`, `interpSpline_right_eq`) and has second derivative `M i` at `q.node i`
from the right and `M (i+1)` at `q.node (i+1)` from the left (`deriv_deriv_interpSpline_left`,
`deriv_deriv_interpSpline_right`). The `C²` statement about one function is
`exists_contDiff_gluedSpline`. -/
theorem exists_unique_natural_spline_moments {n : ℕ} (q : Knots n) (hn : 2 ≤ n) :
    ∃ M : ℕ → ℝ, M 0 = 0 ∧ M n = 0 ∧
      (∀ i, i + 2 ≤ n → deriv (interpSpline q.node q.value M i) (q.node (i + 1)) =
        deriv (interpSpline q.node q.value M (i + 1)) (q.node (i + 1))) ∧
      ∀ M' : ℕ → ℝ, M' 0 = 0 → M' n = 0 →
        (∀ i, i + 2 ≤ n → deriv (interpSpline q.node q.value M' i) (q.node (i + 1)) =
          deriv (interpSpline q.node q.value M' (i + 1)) (q.node (i + 1))) →
        ∀ k ≤ n, M' k = M k := by
  obtain ⟨Mv, hMv, huniq⟩ := exists_unique_moments q hn
  let M : ℕ → ℝ := fun k ↦ if h : 1 ≤ k ∧ k < n then Mv ⟨k - 1, by omega⟩ else 0
  have hM0 : M 0 = 0 := dite_eq_right (by omega)
  have hMn : M n = 0 := dite_eq_right (by omega)
  have hMk : (fun k : Fin (n - 1) ↦ M ((k : ℕ) + 1)) = Mv := by
    funext k
    have h : 1 ≤ (k : ℕ) + 1 ∧ (k : ℕ) + 1 < n := ⟨by omega, by have := k.2; omega⟩
    simp only [M, dite_eq_left h]
    rfl
  refine ⟨M, hM0, hMn, (momentMatrix_mulVec_eq_iff q M hM0 hMn).1 (hMk ▸ hMv), ?_⟩
  intro M' h0 hn' hmatch k hk
  have hM' := huniq (fun k : Fin (n - 1) ↦ M' ((k : ℕ) + 1))
    ((momentMatrix_mulVec_eq_iff q M' h0 hn').2 hmatch)
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [h0, hM0]
  · by_cases hkn : k = n
    · rw [hkn, hn', hMn]
    · have := congrFun hM' ⟨k - 1, by omega⟩
      rw [← hMk] at this
      simpa [show k - 1 + 1 = k by omega] using this

/-! ## One function: the glued natural spline -/

/-- The pieces of the natural spline on `n + 1` nodes: the tangent line at the first node, the `n`
cubics `interpSpline`, and the tangent line at the last node. -/
private noncomputable def splinePiece (x y M : ℕ → ℝ) (n : ℕ) : ℕ → ℝ → ℝ
  | 0, t => y 0 + deriv (interpSpline x y M 0) (x 0) * (t - x 0)
  | k + 1, t =>
    if k < n then interpSpline x y M k t
    else y n + deriv (interpSpline x y M (n - 1)) (x n) * (t - x n)

/-- **The glued spline.** One function on the line: the cubic `interpSpline q.node q.value M i`
between the nodes `i` and `i + 1`, continued beyond the first and the last node by the tangent
lines there. The continuation is a convention; its second derivative is `0`, so natural ends
(`M 0 = M n = 0`) keep the second derivative continuous at the end nodes. For `n = 0` there is no
cubic and the slope is junk. -/
@[no_expose]
noncomputable def gluedSpline {n : ℕ} (q : Knots n) (M : ℕ → ℝ) : ℝ → ℝ :=
  glue q.node (splinePiece q.node q.value M n) (n + 1)

private theorem splinePiece_succ (x y M : ℕ → ℝ) {n k : ℕ} (hk : k < n) :
    splinePiece x y M n (k + 1) = interpSpline x y M k :=
  funext fun _ ↦ ite_eq_left hk

private theorem splinePiece_last (x y M : ℕ → ℝ) (n : ℕ) :
    splinePiece x y M n (n + 1) =
      fun t ↦ y n + deriv (interpSpline x y M (n - 1)) (x n) * (t - x n) :=
  funext fun _ ↦ ite_eq_right (lt_irrefl n)

private theorem deriv_splinePiece_zero (x y M : ℕ → ℝ) (n : ℕ) :
    deriv (splinePiece x y M n 0) = fun _ ↦ deriv (interpSpline x y M 0) (x 0) := by
  funext t
  change deriv (fun t ↦ y 0 + deriv (interpSpline x y M 0) (x 0) * (t - x 0)) t = _
  simp

private theorem deriv_splinePiece_last (x y M : ℕ → ℝ) (n : ℕ) :
    deriv (splinePiece x y M n (n + 1)) = fun _ ↦ deriv (interpSpline x y M (n - 1)) (x n) := by
  funext t
  simp [splinePiece_last]

private theorem node_lt {n : ℕ} (q : Knots n) {i : ℕ} (hi : i < n) :
    q.node i < q.node (i + 1) :=
  sub_pos.1 (gap_pos q hi)

/-- Adjacent pieces have the same value at the node they share. -/
private theorem splinePiece_match {n : ℕ} (q : Knots n) (hn : 1 ≤ n) (M : ℕ → ℝ) {j : ℕ}
    (hj : j < n + 1) : splinePiece q.node q.value M n j (q.node j) =
      splinePiece q.node q.value M n (j + 1) (q.node j) := by
  have hleft {i : ℕ} (hi : i < n) := interpSpline_left_eq q.node q.value M (gap_pos q hi).ne'
  have hright {i : ℕ} (hi : i < n) := interpSpline_right_eq q.node q.value M (gap_pos q hi).ne'
  rcases j with _ | j
  · rw [splinePiece_succ _ _ _ hn, hleft hn]
    simp [splinePiece]
  · rw [splinePiece_succ _ _ _ (by omega : j < n), hright (by omega)]
    rcases (Nat.lt_succ_iff.1 hj).lt_or_eq with h | rfl
    · rw [splinePiece_succ _ _ _ h, hleft h]
    · simp [splinePiece_last]

/-- **On each interval between nodes the glued spline is the cubic piece**, both ends included. -/
theorem gluedSpline_eq_interpSpline {n : ℕ} (q : Knots n) (M : ℕ → ℝ) {i : ℕ} (hi : i < n) {t : ℝ}
    (ht : t ∈ Set.Icc (q.node i) (q.node (i + 1))) :
    gluedSpline q M t = interpSpline q.node q.value M i t := by
  have hdown (k : ℕ) (hik : i + 1 ≤ k) (hk : k ≤ n + 1) :
      glue q.node (splinePiece q.node q.value M n) k t =
        glue q.node (splinePiece q.node q.value M n) (i + 1) t := by
    induction k, hik using Nat.le_induction with
    | base => rfl
    | succ k hik ih =>
      rw [glue_succ_of_le (ht.2.trans (q.node_mono.monotoneOn (Set.mem_Iic.2 hi)
        (Set.mem_Iic.2 (by omega)) hik)), ih (by omega)]
  rw [gluedSpline, hdown (n + 1) (by omega) le_rfl,
    glue_succ_of_ge (x := q.node) (fun j hj ↦ node_lt q (by omega))
      (splinePiece_match q (by omega) M (by omega)) ht.1, splinePiece_succ _ _ _ hi]

/-- Up to the first node the glued spline is the tangent line there. -/
theorem gluedSpline_of_le {n : ℕ} (q : Knots n) (M : ℕ → ℝ) {t : ℝ} (ht : t ≤ q.node 0) :
    gluedSpline q M t =
      q.value 0 + deriv (interpSpline q.node q.value M 0) (q.node 0) * (t - q.node 0) := by
  have hdown (k : ℕ) (hk : k ≤ n + 1) : glue q.node (splinePiece q.node q.value M n) k t =
      splinePiece q.node q.value M n 0 t := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [glue_succ_of_le (ht.trans (q.node_mono.monotoneOn (Set.mem_Iic.2 n.zero_le)
        (Set.mem_Iic.2 (by omega)) k.zero_le)), ih (by omega)]
  exact hdown (n + 1) le_rfl

/-- From the last node on the glued spline is the tangent line there. -/
theorem gluedSpline_of_ge {n : ℕ} (q : Knots n) (hn : 1 ≤ n) (M : ℕ → ℝ) {t : ℝ}
    (ht : q.node n ≤ t) :
    gluedSpline q M t =
      q.value n + deriv (interpSpline q.node q.value M (n - 1)) (q.node n) * (t - q.node n) := by
  rw [gluedSpline, glue_succ_of_ge (x := q.node) (fun j hj ↦ node_lt q hj)
    (splinePiece_match q hn M n.lt_succ_self) ht, splinePiece_last]

/-- **The glued spline passes through every knot**, whatever the moments. -/
theorem gluedSpline_node {n : ℕ} (q : Knots n) (hn : 1 ≤ n) (M : ℕ → ℝ) {i : ℕ} (hi : i ≤ n) :
    gluedSpline q M (q.node i) = q.value i := by
  rcases hi.lt_or_eq with h | rfl
  · rw [gluedSpline_eq_interpSpline q M h ⟨le_rfl, (node_lt q h).le⟩,
      interpSpline_left_eq _ _ _ (gap_pos q h).ne']
  · simp [gluedSpline_of_ge q hn M le_rfl]

private theorem contDiff_splinePiece (x y M : ℕ → ℝ) (n j : ℕ) :
    ContDiff ℝ 2 (splinePiece x y M n j) := by
  have hc (i : ℕ) : ContDiff ℝ 2 (interpSpline x y M i) := by
    unfold interpSpline
    fun_prop
  rcases j with _ | j
  · change ContDiff ℝ 2 fun t ↦ y 0 + deriv (interpSpline x y M 0) (x 0) * (t - x 0)
    fun_prop
  · by_cases h : j < n
    · exact splinePiece_succ x y M h ▸ hc j
    · have : splinePiece x y M n (j + 1) =
          fun t ↦ y n + deriv (interpSpline x y M (n - 1)) (x n) * (t - x n) :=
        funext fun _ ↦ ite_eq_right h
      rw [this]
      fun_prop

/-- **The glued natural spline is `C²` on the whole line.** With natural ends `M 0 = M n = 0` and
equal slopes of adjacent cubics at each interior node, the glued spline is twice continuously
differentiable: at a node the second derivatives of the two cubics are the same moment, and beyond
the end nodes the tangent lines have second derivative `0`, the end moments. -/
theorem contDiff_gluedSpline {n : ℕ} (q : Knots n) (hn : 1 ≤ n) (M : ℕ → ℝ) (hM0 : M 0 = 0)
    (hMn : M n = 0)
    (hslope : ∀ i, i + 2 ≤ n → deriv (interpSpline q.node q.value M i) (q.node (i + 1)) =
      deriv (interpSpline q.node q.value M (i + 1)) (q.node (i + 1))) :
    ContDiff ℝ 2 (gluedSpline q M) := by
  set P := splinePiece q.node q.value M n with hPdef
  have hx (j : ℕ) (hj : j + 1 < n + 1) : q.node j < q.node (j + 1) := node_lt q (by omega)
  have h0 (j : ℕ) (hj : j < n + 1) : P j (q.node j) = P (j + 1) (q.node j) :=
    splinePiece_match q hn M hj
  have h1 (j : ℕ) (hj : j < n + 1) : deriv (P j) (q.node j) = deriv (P (j + 1)) (q.node j) := by
    rcases j with _ | j
    · rw [hPdef, splinePiece_succ _ _ _ hn, deriv_splinePiece_zero]
    · rw [hPdef, splinePiece_succ _ _ _ (by omega : j < n)]
      rcases (Nat.lt_succ_iff.1 hj).lt_or_eq with h | rfl
      · rw [splinePiece_succ _ _ _ h, hslope j h]
      · rw [deriv_splinePiece_last, Nat.add_sub_cancel]
  have h2 (j : ℕ) (hj : j < n + 1) :
      deriv (deriv (P j)) (q.node j) = deriv (deriv (P (j + 1))) (q.node j) := by
    rcases j with _ | j
    · rw [hPdef, splinePiece_succ _ _ _ hn,
        deriv_deriv_interpSpline_left _ _ _ (gap_pos q hn).ne', hM0, deriv_splinePiece_zero,
        deriv_const]
    · rw [hPdef, splinePiece_succ _ _ _ (by omega : j < n),
        deriv_deriv_interpSpline_right _ _ _ (gap_pos q (by omega)).ne']
      rcases (Nat.lt_succ_iff.1 hj).lt_or_eq with h | rfl
      · rw [splinePiece_succ _ _ _ h, deriv_deriv_interpSpline_left _ _ _ (gap_pos q h).ne']
      · rw [deriv_splinePiece_last, deriv_const, hMn]
  have hP (j : ℕ) : ContDiff ℝ 2 (P j) := contDiff_splinePiece _ _ _ _ _
  have hP' (j : ℕ) : ContDiff ℝ 1 (deriv (P j)) :=
    ContDiff.deriv' (by simpa [one_add_one_eq_two] using hP j)
  have hd1 (t : ℝ) := hasDerivAt_glue (fun j ↦ (hP j).differentiable two_ne_zero) t hx h0 h1
  have hd2 (t : ℝ) := hasDerivAt_glue (fun j ↦ (hP' j).differentiable one_ne_zero) t hx h1 h2
  have hderiv : deriv (gluedSpline q M) = glue q.node (fun j ↦ deriv (P j)) (n + 1) :=
    funext fun t ↦ (hd1 t).deriv
  rw [← one_add_one_eq_two, contDiff_succ_iff_deriv]
  refine ⟨fun t ↦ (hd1 t).differentiableAt, by simp, ?_⟩
  rw [hderiv, contDiff_one_iff_deriv, funext fun t ↦ (hd2 t).deriv]
  exact ⟨fun t ↦ (hd2 t).differentiableAt,
    continuous_glue (fun j ↦ (hP' j).continuous_deriv le_rfl) hx h2⟩

/-- A glued spline differentiable at an interior node has equal slopes on its two sides. -/
private theorem slope_match_of_differentiableAt {n : ℕ} (q : Knots n) (M : ℕ → ℝ) {i : ℕ}
    (hi : i + 2 ≤ n) (hd : DifferentiableAt ℝ (gluedSpline q M) (q.node (i + 1))) :
    deriv (interpSpline q.node q.value M i) (q.node (i + 1)) =
      deriv (interpSpline q.node q.value M (i + 1)) (q.node (i + 1)) := by
  have hside {j : ℕ} (hj : j < n) {t : ℝ} (ht : t ∈ Set.Icc (q.node j) (q.node (j + 1)))
      (hdt : DifferentiableAt ℝ (gluedSpline q M) t) :
      deriv (interpSpline q.node q.value M j) t = deriv (gluedSpline q M) t :=
    (uniqueDiffOn_Icc (node_lt q hj) t ht).eq_deriv _
      ((hasDerivAt_interpSpline q.node q.value M j t).differentiableAt.hasDerivAt.hasDerivWithinAt)
      (hdt.hasDerivAt.hasDerivWithinAt.congr
        (fun z hz ↦ (gluedSpline_eq_interpSpline q M hj hz).symm)
        (gluedSpline_eq_interpSpline q M hj ht).symm)
  rw [hside (by omega) ⟨(node_lt q (by omega)).le, le_rfl⟩ hd,
    hside (by omega) ⟨le_rfl, (node_lt q (by omega)).le⟩ hd]

/-- **The moment system is exactly the `C²` condition on the glued spline.** For moments with
natural ends `M 0 = M n = 0`, the interior moments solve the moment system if and only if the one
function `gluedSpline q M` is twice continuously differentiable on the line. -/
theorem momentMatrix_mulVec_eq_iff_contDiff {n : ℕ} (q : Knots n) (hn : 1 ≤ n) (M : ℕ → ℝ)
    (hM0 : M 0 = 0) (hMn : M n = 0) :
    (momentMatrix q.node n).mulVec (fun k : Fin (n - 1) ↦ M ((k : ℕ) + 1)) =
        (fun j : Fin (n - 1) ↦ rhs q.node q.value ((j : ℕ) + 1)) ↔
      ContDiff ℝ 2 (gluedSpline q M) := by
  rw [momentMatrix_mulVec_eq_iff q M hM0 hMn]
  exact ⟨contDiff_gluedSpline q hn M hM0 hMn, fun h i hi ↦
    slope_match_of_differentiableAt q M hi (h.differentiable two_ne_zero _)⟩

/-- **A `C²` natural cubic spline through the knots exists.** For at least three knots there are
moments with natural ends for which the glued spline is twice continuously differentiable on the
line; it passes through every knot and is the cubic `interpSpline` between neighbouring ones. The
moments are the only ones on `0, …, n` with natural ends that make it so. -/
theorem exists_contDiff_gluedSpline {n : ℕ} (q : Knots n) (hn : 2 ≤ n) :
    ∃ M : ℕ → ℝ, M 0 = 0 ∧ M n = 0 ∧ ContDiff ℝ 2 (gluedSpline q M) ∧
      (∀ i ≤ n, gluedSpline q M (q.node i) = q.value i) ∧
      (∀ i < n, Set.EqOn (gluedSpline q M) (interpSpline q.node q.value M i)
        (Set.Icc (q.node i) (q.node (i + 1)))) ∧
      ∀ M' : ℕ → ℝ, M' 0 = 0 → M' n = 0 → ContDiff ℝ 2 (gluedSpline q M') →
        ∀ k ≤ n, M' k = M k := by
  obtain ⟨M, hM0, hMn, hslope, huniq⟩ := exists_unique_natural_spline_moments q hn
  exact ⟨M, hM0, hMn, contDiff_gluedSpline q (by omega) M hM0 hMn hslope,
    fun i hi ↦ gluedSpline_node q (by omega) M hi,
    fun i hi t ht ↦ gluedSpline_eq_interpSpline q M hi ht,
    fun M' h0 hn' hC ↦ huniq M' h0 hn' fun i hi ↦
      slope_match_of_differentiableAt q M' hi (hC.differentiable two_ne_zero _)⟩

/-! ## Connection to the SVI smile -/

/-- **Pillar interpolation of an SVI smile.** If the knot values sample a raw-SVI slice's
total variance at the nodes (`q.value j = MathFinLib.SVI.variance p (q.node j)` for every `j`),
the natural-cubic-spline piecewise formula reproduces that sampled total variance exactly at
both pillars of the piece `[q.node i, q.node (i+1)]`, for any candidate moment sequence `M`
and any piece whose gap is nonzero (`gap q.node i ≠ 0`). This is the
pillar-interpolation reading of SVI's parametric smile: distinct from, and does
not derive, the parametric curve `MathFinLib.SVI.variance` itself between pillars. -/
theorem svi_pillar_interpSpline_eq (p : SVI.Params) {n : ℕ} (q : Knots n) (M : ℕ → ℝ)
    (hv : ∀ j, q.value j = SVI.variance p (q.node j)) {i : ℕ} (hgap : gap q.node i ≠ 0) :
    interpSpline q.node q.value M i (q.node i) = SVI.variance p (q.node i) ∧
      interpSpline q.node q.value M i (q.node (i + 1)) = SVI.variance p (q.node (i + 1)) :=
  ⟨(interpSpline_left_eq q.node q.value M hgap).trans (hv i),
    (interpSpline_right_eq q.node q.value M hgap).trans (hv (i + 1))⟩

/-- **Unique natural-spline moments for an SVI-sampled smile.** Specializing
`exists_unique_moments` to the knots whose nodes are the smile's pillar log-strikes: the
natural cubic spline interpolating samples of a raw-SVI slice's total variance
`MathFinLib.SVI.variance p` at strictly increasing nodes has exactly one moment vector, for any
knots `q` with `2 ≤ n` and any SVI parameters `p`. -/
theorem svi_pillar_moments_unique (p : SVI.Params) {n : ℕ} (q : Knots n) (hn : 2 ≤ n) :
    ∃! M : Fin (n - 1) → ℝ,
      (momentMatrix q.node n).mulVec M =
        fun j : Fin (n - 1) ↦ rhs q.node (fun k ↦ SVI.variance p (q.node k)) ((j : ℕ) + 1) :=
  exists_unique_moments ⟨q.node, fun k ↦ SVI.variance p (q.node k), q.node_mono⟩ hn

end CubicSpline
end MathFinLib
