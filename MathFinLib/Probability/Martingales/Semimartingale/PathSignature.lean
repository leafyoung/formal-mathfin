/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Probability.Analysis.AbsoluteContinuity
public import MathFinLib.Probability.Martingales.Semimartingale.PathCovariation
public import MathFinLib.Probability.Martingales.Semimartingale.QuadraticCovariation
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.LinearAlgebra.TensorAlgebra.Grading
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# The signature of an absolutely continuous path

Let `x` be a path with finitely many real coordinates `xᵢ`. The signature of `x` over `[a, b]` is
the family of its iterated integrals

  `S^{i₁…iₙ}(a, b) = ∫_{a < s₁ < … < sₙ < b} dx_{i₁}(s₁) ⋯ dx_{iₙ}(sₙ)`,

one for each word `i₁…iₙ` in the coordinates. The words of length `n` give one element of the tensor
algebra, homogeneous of degree `n`: the level `n` of the signature. The signature is the sequence of
its levels. All of them can be nonzero, so their sum is a formal series and not an element of the
tensor algebra, which is a direct sum. Here the iterated integral is defined by one-dimensional
integrals, one letter at a time (`iteratedIntegral_concat`). Its equality with the integral over the
simplex is not stated.

The paths are absolutely continuous on `[a, b]`, coordinate by coordinate, and `dxᵢ(s)` is
`xᵢ'(s) ds`. A piecewise `C¹` path is of this kind: it is continuous, and off a finite set it has a
derivative which is integrable (`absolutelyContinuousOnInterval_of_hasDerivAt_off_countable`). Paths
of bounded variation which are not absolutely continuous are not treated, nor is the Stratonovich
signature of Brownian motion.

**Chen's identity.** Over adjacent intervals the signature multiplies: the level `n` over `[a, c]`
is the sum of the products of the levels `p` over `[a, b]` and `q` over `[b, c]`, `p + q = n`. The
concatenation of two paths therefore has the product of their signatures. The proof is an induction
on the word.

**Linear paths.** The level `n` of a linear path is `(x(b) - x(a))ⁿ / n!`, so its signature is the
tensor exponential of its increment.

**No covariation.** Seen as functions of the end of the interval, the coordinates of the signature
are absolutely continuous too, and so is every linear functional of a level. Along grids whose steps
tend to `0` they have covariation zero, each of them and each pair. The covariation is what enters
the term of second order in Föllmer's formula (`HasCovariationAlong.ito_formula`).

## Main definitions

* `iteratedIntegral`: the coordinate of the signature at a word.
* `signatureLevel`: the level `n` of the signature, in the tensor algebra.
* `pathConcat`: the concatenation of two paths.

## Main results

* `iteratedIntegral_nil`, `iteratedIntegral_concat`: the integral of the empty word is `1`, and the
  one of the word `w i` integrates the one of `w` against `xᵢ`.
* `iteratedIntegral_singleton`: the integral of one letter is the increment of its coordinate.
* `iteratedIntegral_congr`: the integrals depend only on the derivative of the path.
* `iteratedIntegral_eq_sum_take_mul_drop`, `signatureLevel_eq_sum_mul`: Chen's identity over
  adjacent intervals, for words and for levels.
* `iteratedIntegral_pathConcat`, `signatureLevel_pathConcat`: Chen's identity for the concatenation.
* `iteratedIntegral_pathConcat_left`, `iteratedIntegral_pathConcat_right`: over `[a, b]` and over
  `[b, c]` the concatenation has the integrals of its parts.
* `signatureLevel_mem`, `signatureLevel_zero`, `signatureLevel_one`: the level `n` is homogeneous of
  degree `n`, the level `0` is `1`, and the level `1` is the increment of the path.
* `iteratedIntegral_of_deriv_eq_const`, `signatureLevel_linear`: the signature of a linear path is
  the tensor exponential of its increment.
* `absolutelyContinuousOnInterval_iteratedIntegral`, `absolutelyContinuousOnInterval_pathConcat`:
  the iterated integrals and the concatenations of absolutely continuous paths are absolutely
  continuous.
* `hasCovariationAlong_zero_of_absolutelyContinuousOnInterval`: absolutely continuous paths have
  covariation zero.
* `hasCovariationAlong_iteratedIntegral`, `hasCovariationAlong_signatureLevel`: so have the
  coordinates of the signature, and the linear functionals of its levels.

## References

* [K.-T. Chen, *Integration of paths, geometric invariants and a generalized Baker–Hausdorff
  formula*][Chen1957]
* [I. Chevyrev and A. Kormilitzin, *A primer on the signature method in machine
  learning*][ChevyrevKormilitzin2025], Definitions 1.4 and 1.21, Theorems 1.17 and 1.22,
  Example 1.20, in the numbering of arXiv:1603.03788v2
* [H. Föllmer, *Calcul d'Itô sans probabilités*][Follmer1981]

## Tags

signature, iterated integral, Chen's identity, tensor algebra, tensor exponential, concatenation,
quadratic covariation, MSC 60L10, MSC 26A42
-/

@[expose] public section

open Filter Set MeasureTheory intervalIntegral
open scoped NNReal ENNReal Topology Interval

namespace MathFinLib

variable {ι : Type*} {x y : ℝ → ι → ℝ} {a b c t : ℝ} {w : List ι}

/-! ### Iterated integrals along words -/

/-- The **iterated integral** of the path `x` along the word `w = i₁…iₙ`, from `a` to `t`:

  `∫_a^t x'_{iₙ}(sₙ) ∫_a^{sₙ} x'_{iₙ₋₁}(sₙ₋₁) ⋯ ∫_a^{s₂} x'_{i₁}(s₁) ds₁ ⋯ dsₙ`.

It is built letter by letter from the left, starting from the constant `1` for the empty word, and
for `t < a` the integrals are oriented. It is the integral against the path itself if the
coordinates are absolutely continuous between `a` and `t`. Otherwise it can miss a part of the path:
`deriv` is `0` where a coordinate has no derivative. -/
noncomputable def iteratedIntegral (x : ℝ → ι → ℝ) (a : ℝ) (w : List ι) : ℝ → ℝ :=
  w.foldl (fun F i t ↦ ∫ s in a..t, F s * deriv (x · i) s) fun _ ↦ 1

@[simp]
theorem iteratedIntegral_nil (x : ℝ → ι → ℝ) (a t : ℝ) : iteratedIntegral x a [] t = 1 := rfl

/-- The integral along `w i` is the integral of the one along `w` against `dxᵢ`. -/
theorem iteratedIntegral_concat (x : ℝ → ι → ℝ) (a : ℝ) (w : List ι) (i : ι) (t : ℝ) :
    iteratedIntegral x a (w ++ [i]) t
      = ∫ s in a..t, iteratedIntegral x a w s * deriv (x · i) s := by
  simp [iteratedIntegral]

/-- For an absolutely continuous path, an iterated integral is absolutely continuous in its end. -/
theorem absolutelyContinuousOnInterval_iteratedIntegral
    (hx : ∀ i, AbsolutelyContinuousOnInterval (x · i) a b) (w : List ι) :
    AbsolutelyContinuousOnInterval (iteratedIntegral x a w) a b := by
  induction w using List.reverseRecOn with
  | nil => exact (LipschitzWith.const 1).lipschitzOnWith.absolutelyContinuousOnInterval
  | append_singleton w i ih =>
    simp only [funext (iteratedIntegral_concat x a w i)]
    exact ((hx i).intervalIntegrable_deriv.continuousOn_mul
      ih.continuousOn).absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc

/-- For a word of one letter the integral is the increment of that coordinate. -/
theorem iteratedIntegral_singleton {i : ι} (hx : AbsolutelyContinuousOnInterval (x · i) a b) :
    iteratedIntegral x a [i] b = x b i - x a i := by
  simpa [hx.integral_deriv_eq_sub] using iteratedIntegral_concat x a [] i b

/-- The iterated integrals depend only on the derivatives of the coordinates, almost everywhere. -/
theorem iteratedIntegral_congr
    (h : ∀ i, ∀ᵐ s, s ∈ Ι a b → deriv (x · i) s = deriv (y · i) s) (w : List ι) :
    ∀ t ∈ [[a, b]], iteratedIntegral x a w t = iteratedIntegral y a w t := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w i ih =>
    intro t ht
    have hsub : Ι a t ⊆ Ι a b := uIoc_subset_uIoc_of_uIcc_subset_uIcc (uIcc_subset_uIcc_left ht)
    rw [iteratedIntegral_concat, iteratedIntegral_concat]
    refine integral_congr_ae ?_
    filter_upwards [h i] with s hs hst
    rw [ih s (uIoc_subset_uIcc (hsub hst)), hs (hsub hst)]

/-- **Chen's identity for words**: for an absolutely continuous path, the integral over adjacent
intervals is the sum, over all ways to cut the word in two, of the products of the integrals of the
two parts. -/
theorem iteratedIntegral_eq_sum_take_mul_drop
    (hab : ∀ i, AbsolutelyContinuousOnInterval (x · i) a b)
    (hbc : ∀ i, AbsolutelyContinuousOnInterval (x · i) b c) (w : List ι) :
    ∀ t ∈ [[b, c]], iteratedIntegral x a w t = ∑ k ∈ Finset.range (w.length + 1),
      iteratedIntegral x a (w.take k) b * iteratedIntegral x b (w.drop k) t := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w i ih =>
    intro t ht
    have hd (v : List ι) : IntervalIntegrable
        (fun s ↦ iteratedIntegral x b v s * deriv (x · i) s) volume b t :=
      (((hbc i).intervalIntegrable_deriv).continuousOn_mul
        (absolutelyContinuousOnInterval_iteratedIntegral hbc v).continuousOn).mono_set
        (uIcc_subset_uIcc_left ht)
    have h1 : EqOn (fun s ↦ iteratedIntegral x a w s * deriv (x · i) s)
        (fun s ↦ ∑ k ∈ Finset.range (w.length + 1), iteratedIntegral x a (w.take k) b *
          (iteratedIntegral x b (w.drop k) s * deriv (x · i) s)) [[b, t]] := fun s hs ↦ by
      simp only [ih s (uIcc_subset_uIcc_left ht hs), Finset.sum_mul, mul_assoc]
    have h2 := IntervalIntegrable.sum (Finset.range (w.length + 1))
      fun k _ ↦ (hd (w.drop k)).const_mul (iteratedIntegral x a (w.take k) b)
    rw [iteratedIntegral_concat, ← integral_add_adjacent_intervals
      ((hab i).intervalIntegrable_deriv.continuousOn_mul
        (absolutelyContinuousOnInterval_iteratedIntegral hab w).continuousOn)
      ((intervalIntegrable_congr (h1.mono uIoc_subset_uIcc)).2
        (by simpa only [Finset.sum_fn] using h2)),
      ← iteratedIntegral_concat, integral_congr h1,
      integral_finsetSum fun k _ ↦ (hd _).const_mul _, List.length_append, List.length_singleton,
      Finset.sum_range_succ _ (w.length + 1), add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk : k ≤ w.length := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      rw [intervalIntegral.integral_const_mul, ← iteratedIntegral_concat,
        List.take_append_of_le_length hk, List.drop_append_of_le_length hk]
    · rw [List.take_of_length_le (by simp), List.drop_of_length_le (by simp),
        iteratedIntegral_nil, mul_one]

/-! ### The levels of the signature -/

section Level

variable [Fintype ι] [DecidableEq ι]

/-- The **level `n` of the signature** of `x` over `[a, b]`: the sum over the words `i₁…iₙ` of the
iterated integral times `e_{i₁} ⊗ ⋯ ⊗ e_{iₙ}`, in the tensor algebra. As for `iteratedIntegral`, the
name is meant for coordinates that are absolutely continuous between `a` and `b`. -/
noncomputable def signatureLevel (x : ℝ → ι → ℝ) (a b : ℝ) (n : ℕ) : TensorAlgebra ℝ (ι → ℝ) :=
  ∑ w : Fin n → ι, iteratedIntegral x a (List.ofFn w) b •
    TensorAlgebra.tprod ℝ (ι → ℝ) n fun k ↦ Pi.single (w k) 1

/-- The level `n` is homogeneous of degree `n` in the tensor algebra. -/
theorem signatureLevel_mem (x : ℝ → ι → ℝ) (a b : ℝ) (n : ℕ) :
    signatureLevel x a b n ∈ LinearMap.range (TensorAlgebra.ι ℝ (M := ι → ℝ)) ^ n := by
  refine Submodule.sum_mem _ fun w _ ↦ Submodule.smul_mem _ _ ?_
  convert SetLike.list_prod_ofFn_mem_graded
    (A := fun n ↦ LinearMap.range (TensorAlgebra.ι ℝ (M := ι → ℝ)) ^ n) (fun _ : Fin n ↦ 1)
    (fun k ↦ TensorAlgebra.ι ℝ (Pi.single (w k) 1)) fun k ↦ ?_
  · simp
  · rfl
  · rw [pow_one]
    exact LinearMap.mem_range_self _ _

@[simp]
theorem signatureLevel_zero (x : ℝ → ι → ℝ) (a b : ℝ) : signatureLevel x a b 0 = 1 := by
  simp [signatureLevel]

/-- The level one is the increment of the path. -/
theorem signatureLevel_one (hx : ∀ i, AbsolutelyContinuousOnInterval (x · i) a b) :
    signatureLevel x a b 1 = TensorAlgebra.ι ℝ (x b - x a) := by
  have h : x b - x a = ∑ i, (x b i - x a i) • (Pi.single i 1 : ι → ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [h, map_sum, signatureLevel, ← (Equiv.funUnique (Fin 1) ι).symm.sum_comp]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [iteratedIntegral_singleton (hx i)]

/-- **Chen's identity for levels**, over adjacent intervals: the signature over `[a, c]` is the
product of the signatures over `[a, b]` and `[b, c]`. -/
theorem signatureLevel_eq_sum_mul (hab : ∀ i, AbsolutelyContinuousOnInterval (x · i) a b)
    (hbc : ∀ i, AbsolutelyContinuousOnInterval (x · i) b c) (n : ℕ) :
    signatureLevel x a c n = ∑ p ∈ Finset.antidiagonal n,
      signatureLevel x a b p.1 * signatureLevel x b c p.2 := by
  have h (p q : ℕ) : signatureLevel x a b p * signatureLevel x b c q
      = ∑ w : Fin (p + q) → ι, (iteratedIntegral x a ((List.ofFn w).take p) b *
        iteratedIntegral x b ((List.ofFn w).drop p) c) •
          TensorAlgebra.tprod ℝ (ι → ℝ) (p + q) fun k ↦ Pi.single (w k) 1 := by
    rw [← (Fin.appendEquiv p q).sum_comp, Fintype.sum_prod_type, signatureLevel, signatureLevel,
      Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [Fin.appendEquiv, Equiv.coe_fn_mk, List.ofFn_fin_append]
    rw [List.take_left' (by simp), List.drop_left' (by simp), smul_mul_smul_comm]
    congr 1
    simp only [TensorAlgebra.tprod_apply, ← List.prod_append]
    rw [List.ofFn_add]
    simp
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have h' (k : ℕ) (hk : k ∈ Finset.range n.succ) :
      signatureLevel x a b k * signatureLevel x b c (n - k)
      = ∑ w : Fin n → ι, (iteratedIntegral x a ((List.ofFn w).take k) b *
        iteratedIntegral x b ((List.ofFn w).drop k) c) •
          TensorAlgebra.tprod ℝ (ι → ℝ) n fun k ↦ Pi.single (w k) 1 := by
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
    rw [Nat.add_sub_cancel_left, h]
  rw [Finset.sum_congr rfl h', Finset.sum_comm, signatureLevel]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [iteratedIntegral_eq_sum_take_mul_drop hab hbc _ c right_mem_uIcc, Finset.sum_smul,
    List.length_ofFn]

end Level

/-! ### Concatenation -/

/-- The **concatenation** of `x` and `y` at the time `b`: it is `x` up to `b` and then moves by the
increments of `y`. -/
noncomputable def pathConcat (x y : ℝ → ι → ℝ) (b : ℝ) (t : ℝ) : ι → ℝ :=
  if t ≤ b then x t else x b + (y t - y b)

/-- At `b` the concatenation has the iterated integrals of the first path. -/
theorem iteratedIntegral_pathConcat_left (hab : a ≤ b) (w : List ι) :
    iteratedIntegral (pathConcat x y b) a w b = iteratedIntegral x a w b := by
  refine iteratedIntegral_congr (fun i ↦ ?_) w b right_mem_uIcc
  filter_upwards [Measure.ae_ne volume b] with s hs hsab
  rw [uIoc_of_le hab] at hsab
  refine EventuallyEq.deriv_eq ?_
  filter_upwards [Iio_mem_nhds (lt_of_le_of_ne hsab.2 hs)] with r hr
  rw [pathConcat, ite_eq_left (le_of_lt hr)]

/-- From `b` on the concatenation has the iterated integrals of the second path. -/
theorem iteratedIntegral_pathConcat_right (hbc : b ≤ c) (w : List ι) :
    iteratedIntegral (pathConcat x y b) b w c = iteratedIntegral y b w c := by
  refine iteratedIntegral_congr (fun i ↦ ae_of_all _ fun s hs ↦ ?_) w c right_mem_uIcc
  rw [uIoc_of_le hbc] at hs
  have h : (pathConcat x y b · i) =ᶠ[𝓝 s] fun r ↦ (x b i - y b i) + y r i := by
    filter_upwards [Ioi_mem_nhds hs.1] with r hr
    rw [pathConcat, ite_eq_right (not_le.2 hr)]
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  rw [h.deriv_eq, deriv_const_add]

private lemma absolutelyContinuousOnInterval_pathConcat_left (hab : a ≤ b)
    (hx : ∀ i, AbsolutelyContinuousOnInterval (x · i) a b) (i : ι) :
    AbsolutelyContinuousOnInterval (pathConcat x y b · i) a b :=
  (hx i).congr fun s hs ↦ by
    rw [uIcc_of_le hab] at hs
    simp only [pathConcat, ite_eq_left hs.2]

private lemma absolutelyContinuousOnInterval_pathConcat_right (hbc : b ≤ c)
    (hy : ∀ i, AbsolutelyContinuousOnInterval (y · i) b c) (i : ι) :
    AbsolutelyContinuousOnInterval (pathConcat x y b · i) b c := by
  refine ((LipschitzWith.const (x b i - y b i)).lipschitzOnWith
    |>.absolutelyContinuousOnInterval.add (hy i)).congr fun s hs ↦ ?_
  rw [uIcc_of_le hbc] at hs
  rcases hs.1.eq_or_lt with rfl | h
  · simp [pathConcat]
  · simp only [pathConcat, ite_eq_right (not_le.2 h), Pi.add_apply, Pi.sub_apply]
    ring

/-- The concatenation of absolutely continuous paths is absolutely continuous. -/
theorem absolutelyContinuousOnInterval_pathConcat (hab : a ≤ b) (hbc : b ≤ c)
    (hx : ∀ i, AbsolutelyContinuousOnInterval (x · i) a b)
    (hy : ∀ i, AbsolutelyContinuousOnInterval (y · i) b c) (i : ι) :
    AbsolutelyContinuousOnInterval (pathConcat x y b · i) a c :=
  absolutelyContinuousOnInterval_trans (absolutelyContinuousOnInterval_pathConcat_left hab hx i)
    (absolutelyContinuousOnInterval_pathConcat_right hbc hy i)

/-- **Chen's identity for words and the concatenation of two paths.** -/
theorem iteratedIntegral_pathConcat (hab : a ≤ b) (hbc : b ≤ c)
    (hx : ∀ i, AbsolutelyContinuousOnInterval (x · i) a b)
    (hy : ∀ i, AbsolutelyContinuousOnInterval (y · i) b c) (w : List ι) :
    iteratedIntegral (pathConcat x y b) a w c = ∑ k ∈ Finset.range (w.length + 1),
      iteratedIntegral x a (w.take k) b * iteratedIntegral y b (w.drop k) c := by
  rw [iteratedIntegral_eq_sum_take_mul_drop
    (absolutelyContinuousOnInterval_pathConcat_left hab hx)
    (absolutelyContinuousOnInterval_pathConcat_right hbc hy) w c right_mem_uIcc]
  simp only [iteratedIntegral_pathConcat_left hab, iteratedIntegral_pathConcat_right hbc]

/-- **Chen's identity**: the signature of the concatenation of two paths is the product of their
signatures. -/
theorem signatureLevel_pathConcat [Fintype ι] [DecidableEq ι] (hab : a ≤ b) (hbc : b ≤ c)
    (hx : ∀ i, AbsolutelyContinuousOnInterval (x · i) a b)
    (hy : ∀ i, AbsolutelyContinuousOnInterval (y · i) b c) (n : ℕ) :
    signatureLevel (pathConcat x y b) a c n = ∑ p ∈ Finset.antidiagonal n,
      signatureLevel x a b p.1 * signatureLevel y b c p.2 := by
  rw [signatureLevel_eq_sum_mul (absolutelyContinuousOnInterval_pathConcat_left hab hx)
    (absolutelyContinuousOnInterval_pathConcat_right hbc hy)]
  simp only [signatureLevel, iteratedIntegral_pathConcat_left hab,
    iteratedIntegral_pathConcat_right hbc]

/-! ### Linear paths -/

/-- A path whose derivative is almost everywhere the constant `v` has the integral
`(t - a)ⁿ / n! · v_{i₁} ⋯ v_{iₙ}` along the word `i₁…iₙ`. -/
theorem iteratedIntegral_of_deriv_eq_const {v : ι → ℝ}
    (h : ∀ i, ∀ᵐ s, s ∈ Ι a b → deriv (x · i) s = v i) (w : List ι) :
    ∀ t ∈ [[a, b]], iteratedIntegral x a w t
      = (t - a) ^ w.length / w.length.factorial * (w.map v).prod := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w i ih =>
    intro t ht
    have hsub : Ι a t ⊆ Ι a b := uIoc_subset_uIoc_of_uIcc_subset_uIcc (uIcc_subset_uIcc_left ht)
    rw [iteratedIntegral_concat, intervalIntegral.integral_congr_ae
      (g := fun s ↦ (s - a) ^ w.length * ((w.map v).prod * v i / w.length.factorial))]
    · rw [intervalIntegral.integral_mul_const,
        intervalIntegral.integral_comp_sub_right (fun s ↦ s ^ w.length) a, integral_pow]
      simp only [sub_self, List.length_append, List.length_singleton, List.map_append,
        List.prod_append, List.map_singleton, List.prod_singleton, Nat.factorial_succ]
      push_cast
      field_simp
      simp
    · filter_upwards [h i] with s hs hst
      rw [ih s (uIoc_subset_uIcc (hsub hst)), hs (hsub hst)]
      ring

/-- **The signature of a linear path is the tensor exponential of its increment**: the level `n` is
`(x(b) - x(a))ⁿ / n!`. -/
theorem signatureLevel_linear [Fintype ι] [DecidableEq ι] (v : ι → ℝ)
    (h : ∀ s ∈ [[a, b]], x s = x a + (s - a) • v) (n : ℕ) :
    signatureLevel x a b n
      = (n.factorial : ℝ)⁻¹ • TensorAlgebra.ι ℝ (x b - x a) ^ n := by
  have hd (i : ι) : ∀ᵐ s, s ∈ Ι a b → deriv (x · i) s = v i := by
    filter_upwards [Measure.ae_ne volume (max a b)] with s hs hsab
    have hI : [[a, b]] ∈ 𝓝 s := Icc_mem_nhds hsab.1 (lt_of_le_of_ne hsab.2 hs)
    have he : (x · i) =ᶠ[𝓝 s] fun r ↦ x a i + (r - a) * v i := by
      filter_upwards [hI] with r hr
      simp [h r hr]
    rw [he.deriv_eq]
    simp
  have hv : x b - x a = ∑ i, ((b - a) * v i) • (Pi.single i 1 : ι → ℝ) := by
    rw [h b right_mem_uIcc]
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  have hp : TensorAlgebra.ι ℝ (x b - x a) ^ n
      = TensorAlgebra.tprod ℝ (ι → ℝ) n fun _ ↦ x b - x a := by
    simp [TensorAlgebra.tprod_apply]
  rw [hp, hv, MultilinearMap.map_sum, Finset.smul_sum, signatureLevel]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [MultilinearMap.map_smul_univ, smul_smul,
    iteratedIntegral_of_deriv_eq_const hd _ b right_mem_uIcc]
  congr 1
  simp only [List.length_ofFn, List.map_ofFn, List.prod_ofFn, Function.comp_apply,
    RingHom.id_apply, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  ring

/-! ### Covariation -/

/-- Absolutely continuous paths have covariation zero along all grids whose steps tend to `0`, each
of them and each pair. -/
theorem hasCovariationAlong_zero_of_absolutelyContinuousOnInterval {g : ℕ → ℕ → ℝ≥0} {n : ℕ → ℕ}
    (hg : IsGridSequence g n) {T : ℝ≥0} {κ : Type*} {y : κ → ℝ → ℝ}
    (hy : ∀ k, AbsolutelyContinuousOnInterval (y k) 0 T) :
    HasCovariationAlong g n T (fun s k ↦ y k s) 0 := by
  have hm : MapsTo ((↑) : ℝ≥0 → ℝ) (Icc 0 T) [[(0 : ℝ), T]] := fun s hs ↦ by
    rw [uIcc_of_le T.coe_nonneg]
    exact ⟨s.coe_nonneg, NNReal.coe_le_coe.2 hs.2⟩
  exact hasCovariationAlong_zero_of_boundedVariationOn hg
    (fun k ↦ (hy k).continuousOn.comp NNReal.continuous_coe.continuousOn hm)
    fun k ↦ ne_top_of_le_ne_top (hy k).boundedVariationOn
      (eVariationOn.comp_le_of_monotoneOn _ _ (NNReal.coe_mono.monotoneOn _) hm)

/-- **The coordinates of the signature have covariation zero** on `[0, T]`, as functions of the end
of the interval, along all grids whose steps tend to `0`. The family `w` picks any set of
words. -/
theorem hasCovariationAlong_iteratedIntegral {g : ℕ → ℕ → ℝ≥0} {n : ℕ → ℕ}
    (hg : IsGridSequence g n) {T : ℝ≥0}
    (hx : ∀ i, AbsolutelyContinuousOnInterval (x · i) 0 T) {κ : Type*} (w : κ → List ι) :
    HasCovariationAlong g n T (fun s k ↦ iteratedIntegral x 0 (w k) s) 0 :=
  hasCovariationAlong_zero_of_absolutelyContinuousOnInterval hg fun k ↦
    absolutelyContinuousOnInterval_iteratedIntegral hx (w k)

/-- **Linear functionals of the signature have covariation zero** on `[0, T]`, as functions of the
end of the interval, along all grids whose steps tend to `0`. Each `ℓ k` is a linear form on the
tensor algebra, read on the level `m k`. So the term of second order in Föllmer's formula
(`HasCovariationAlong.ito_formula`) is zero for them. -/
theorem hasCovariationAlong_signatureLevel [Fintype ι] [DecidableEq ι] {g : ℕ → ℕ → ℝ≥0}
    {n : ℕ → ℕ} (hg : IsGridSequence g n) {T : ℝ≥0}
    (hx : ∀ i, AbsolutelyContinuousOnInterval (x · i) 0 T) {κ : Type*} (m : κ → ℕ)
    (ℓ : κ → TensorAlgebra ℝ (ι → ℝ) →ₗ[ℝ] ℝ) :
    HasCovariationAlong g n T (fun s k ↦ ℓ k (signatureLevel x 0 s (m k))) 0 := by
  refine hasCovariationAlong_zero_of_absolutelyContinuousOnInterval hg
    (y := fun k t ↦ ℓ k (signatureLevel x 0 t (m k))) fun k ↦ ?_
  have h : (fun t ↦ ℓ k (signatureLevel x 0 t (m k))) = ∑ w : Fin (m k) → ι, fun t ↦
      ℓ k (TensorAlgebra.tprod ℝ (ι → ℝ) (m k) fun j ↦ Pi.single (w j) 1) *
        iteratedIntegral x 0 (List.ofFn w) t := by
    ext t
    simp [signatureLevel, mul_comm]
  rw [h]
  exact Finset.sum_induction _ (AbsolutelyContinuousOnInterval · 0 (T : ℝ)) (fun _ _ ↦ .add)
    (LipschitzWith.const 0).lipschitzOnWith.absolutelyContinuousOnInterval
    fun w _ ↦ (absolutelyContinuousOnInterval_iteratedIntegral hx _).const_mul _

end MathFinLib
