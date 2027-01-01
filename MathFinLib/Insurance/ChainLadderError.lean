/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Insurance.ChainLadder
public import MathFinLib.Probability.Analysis.CondExpPullOut

/-!
# Mack's chain ladder: unbiased factors and the error of the reserve

Mack's model of a run-off triangle has three assumptions. In each accident year the claims of the
next development year have conditional mean `f j` times the claims so far (`IsMackRow`). The
accident years are independent (`IsMackTriangle`). The conditional variance of the claims of the
next development year is proportional to the claims so far, `Var[C (j + 1) | 𝓕 j] = α j ^ 2 · C j`
(`IsMackVarianceRow`). The claims are assumed positive, so that the factors can be estimated.

**The first two assumptions make the estimated factors unbiased.** The factor `f̂_j`
(`chainFactor`) is a ratio of column sums. Its denominator is known from the columns up to `j`. By
independence the other accident years do not change the conditional mean of a claim
(`IsMackTriangle.condExp_rowsInformation`), so given these columns `f̂_j` has mean `f j`
(`IsMackTriangle.condExp_chainFactor`). A product of factors of distinct columns has the product of
the model's factors as its mean (`IsMackTriangle.integral_prod_chainFactor`), and the completed
ultimate has the mean of the ultimate (`IsMackTriangle.integral_chainComplete`).

**The third assumption gives the error.** Let `D` be the observed triangle with `n` development
periods. The completed ultimate `Ĉ_{i,n}` (`chainComplete`) is known from `D`. The conditional mean
squared error of a sum of completed ultimates given `D` has two parts
(`IsMackTriangle.condLExp_sum_chainComplete_sub_sq`):

* the **process variance**, the conditional variance of the ultimates themselves, in closed form in
  `f` and `α ^ 2` (`chainProcessVariance`, `IsMackVarianceRow.condVar_eq`);
* the **squared estimation error** `(∑ᵢ C_{i,n-i} (∏ f̂_j - ∏ f_j)) ^ 2`, the products over the
  development years still to come. The factors are common to the accident years, so this part does
  not split over them.

The latest claims are known from `D`, so the error of the predicted reserve, the ultimates less the
latest claims, is the same.

The second part depends on the unknown factors, and with `f̂` in place of `f` it is zero. Mack's
standard error estimates it: he writes `∏ f̂_j - ∏ f_j` as a sum with one term per column,
replaces the square of the term of column `k` by its conditional mean given the columns up to `k`
and the product of two terms by zero, and puts the estimates in place of the parameters. That
estimator is not defined here, and nothing is proved about it.

A mean squared error is the conditional expectation of a nonnegative variable. It is stated with
the conditional Lebesgue expectation `P⁻[· | D]`, which needs no moment of the estimates: the
reciprocal of a column sum can have an infinite mean. The versions with the real conditional
expectation carry the missing integrability as a hypothesis.

## Main definitions

* `chainProcessVariance f α c N m`: the process variance of the value at `N` of the row `c` from its
  value at `m`.
* `chainVarianceFactor n C j`: Mack's estimator `α̂_j²` of the variance parameter.
* `IsMackVarianceRow P 𝓕 C f α`: Mack's model for one accident year, with the variance assumption.
* `IsMackTriangle P 𝓕 C f`: Mack's model for independent accident years with positive claims.
* `rowsInformation`, `triangleInformation 𝓕 n j`: the information in the columns up to `j` of the
  triangle; for `j = n`, in the whole observed triangle.

## Main results

* `IsMackVarianceRow.condVar_eq`: `Var[C N | 𝓕 m]` in closed form.
* `IsMackTriangle.of_iIndepFun`: the triangle from independent rows of claims.
* `rowsInformation_le`, `rowsInformation_mono`, `le_rowsInformation`, `triangleInformation_le`,
  `triangleInformation_mono`: the order of these σ-algebras.
* `IsMackTriangle.condExp_rowsInformation`: given the known parts of all accident years, the others
  do not matter for one of them.
* `IsMackTriangle.condExp_sum_sq`: the errors of different accident years are uncorrelated.
* `IsMackTriangle.condExp_chainFactor`: `E[f̂_j | B_j] = f j`, with `B_j` the columns up to `j`.
* `IsMackTriangle.integral_prod_chainFactor`: `E[∏ f̂_j] = ∏ f j` over distinct columns.
* `IsMackTriangle.integral_mul_prod_chainFactor`: the same with a factor known from earlier columns.
* `IsMackTriangle.integral_chainComplete`: the completed ultimate has the expectation of the
  ultimate.
* `IsMackTriangle.condLExp_chainFactor_sub_sq`: the conditional mean squared error of `f̂_j` given
  `B_j` is `α j ^ 2` over its denominator. `IsMackTriangle.condVar_chainFactor`: it is the
  conditional variance if the reciprocal of the denominator is integrable.
* `IsMackTriangle.condExp_chainVarianceFactor`: `E[α̂_j² | B_j] = α j ^ 2` for `j + 1 < n`.
* `IsMackTriangle.condExp_ultimate`, `IsMackTriangle.condExp_sum_ultimate`: the conditional mean of
  an ultimate, and of a sum of them, given the triangle.
* `IsMackTriangle.condVar_sum_ultimate`: the process variances of accident years add up.
* `IsMackTriangle.condLExp_sum_chainComplete_sub_sq`: the mean squared error for a set of accident
  years, the total reserve among them.
* `IsMackTriangle.condExp_sum_chainComplete_sub_sq`, `IsMackTriangle.condExp_chainComplete_sub_sq`:
  the same for the real conditional expectation, for a set of accident years and for one, if the
  completed claims are square integrable.

## References

* [T. Mack, *Distribution-free Calculation of the Standard Error of Chain Ladder Reserve
  Estimates*][Mack1993], §2 and §3. Mack indexes accident and development years from `1`; here both
  start at `0`.

## Tags

chain ladder, loss reserving, run-off triangle, development factor, Mack model, mean squared error,
process variance, estimation error, standard error of the reserve, MSC 91G05, JEL G22
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Finset

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {f α : ℕ → ℝ}

/-! ### One accident year: the process variance -/

/-- The **process variance** of the value at `N` of a development row `c` from its value at `m`:
`c m · ∑_{k ∈ [m, N)} (∏_{j ∈ [m, k)} f j) · α k ^ 2 · ∏_{j ∈ [k + 1, N)} f j ^ 2`. The claims
grow by the factors to year `k`, take the variance `α k ^ 2` per unit there, and the squared
factors carry it to `N`. It is meant for `m ≤ N`; for `N < m` the sum is empty. -/
noncomputable def chainProcessVariance (f α c : ℕ → ℝ) (N m : ℕ) : ℝ :=
  (∑ k ∈ Ico m N, (∏ j ∈ Ico m k, f j) * α k ^ 2 * ∏ j ∈ Ico (k + 1) N, f j ^ 2) * c m

/-- Mack's **estimator of the variance parameter** `α_j ^ 2`: the weighted squared deviations of the
individual development factors `C i (j + 1) / C i j` from `f̂_j`, over the `n - j` rows observed in
both columns, divided by `n - j - 1`. For `j + 1 < n` it is an estimator; otherwise the value `0`
stands for no estimate. -/
noncomputable def chainVarianceFactor (n : ℕ) (C : ℕ → ℕ → ℝ) (j : ℕ) : ℝ :=
  (n - j - 1 : ℝ)⁻¹ *
    ∑ i ∈ range (n - j), C i j * (C i (j + 1) / C i j - chainFactor n C j) ^ 2

/-- The completed ultimate is the last observed claim times the factors still to come, for every
accident year `i ≤ n`; for `i = 0` nothing is to come. -/
private theorem chainComplete_ultimate {n i : ℕ} (C : ℕ → ℕ → ℝ) (hi : i ≤ n) :
    chainComplete n C i n = C i (n - i) * ∏ j ∈ Ico (n - i) n, chainFactor n C j := by
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · simp [chainComplete_eq n C 0 n (by omega)]
  · exact chainComplete_unobserved n C i n (by omega)

/-- One more development year: the variance so far is carried by `f N ^ 2`, and the year adds
`α N ^ 2` times the prediction of the claims at its start. -/
private theorem chainProcessVariance_succ (f α c : ℕ → ℝ) {N m : ℕ} (h : m ≤ N) :
    chainProcessVariance f α c (N + 1) m
      = α N ^ 2 * chainPrediction f c N m + f N ^ 2 * chainProcessVariance f α c N m := by
  have h1 : ∑ k ∈ Ico m N, (∏ j ∈ Ico m k, f j) * α k ^ 2 * ∏ j ∈ Ico (k + 1) (N + 1), f j ^ 2
      = f N ^ 2 * ∑ k ∈ Ico m N, (∏ j ∈ Ico m k, f j) * α k ^ 2 * ∏ j ∈ Ico (k + 1) N, f j ^ 2 := by
    rw [mul_sum]
    refine sum_congr rfl fun k hk ↦ ?_
    rw [prod_Ico_succ_top (mem_Ico.1 hk).2]
    ring
  rw [chainProcessVariance, sum_Ico_succ_top h, h1, Ico_self, prod_empty, chainPrediction,
    chainProcessVariance]
  ring

/-- **Mack's model for one accident year with the variance assumption**: a square integrable row of
Mack's model with `Var[C (j + 1) | 𝓕 j] = α j ^ 2 · C j`. -/
structure IsMackVarianceRow (P : Measure Ω) (𝓕 : Filtration ℕ mΩ) (C : ℕ → Ω → ℝ) (f α : ℕ → ℝ) :
    Prop extends IsMackRow P 𝓕 C f where
  memLp (j : ℕ) : MemLp (C j) 2 P
  condVar_succ (j : ℕ) : Var[C (j + 1); P | 𝓕 j] =ᵐ[P] fun ω ↦ α j ^ 2 * C j ω

section Row

variable {𝓕 : Filtration ℕ mΩ} {C : ℕ → Ω → ℝ}

/-- The error `C (j + 1) - f j · C j` of the one-year prediction has conditional mean zero. -/
private theorem IsMackRow.condExp_succ_sub [IsFiniteMeasure P] (h : IsMackRow P 𝓕 C f) (j : ℕ) :
    P[fun ω ↦ C (j + 1) ω - f j * C j ω | 𝓕 j] =ᵐ[P] 0 := by
  have hi := (h.integrable j).const_mul (f j)
  filter_upwards [condExp_sub (h.integrable (j + 1)) hi (𝓕 j), h.condExp_succ j] with ω h1 h2
  refine h1.trans ?_
  rw [Pi.sub_apply, h2, condExp_of_stronglyMeasurable (𝓕.le j) ((h.adapted j).const_mul _) hi,
    sub_self, Pi.zero_apply]

namespace IsMackVarianceRow

/-- The one-year prediction error is square integrable. -/
private theorem memLp_sub (h : IsMackVarianceRow P 𝓕 C f α) (j : ℕ) :
    MemLp (fun ω ↦ C (j + 1) ω - f j * C j ω) 2 P :=
  (h.memLp (j + 1)).sub ((h.memLp j).const_mul (f j))

/-- The conditional mean square of the one-year prediction error is `α j ^ 2 · C j`. -/
private theorem condExp_sub_sq (h : IsMackVarianceRow P 𝓕 C f α) (j : ℕ) :
    P[fun ω ↦ (C (j + 1) ω - f j * C j ω) ^ 2 | 𝓕 j] =ᵐ[P] fun ω ↦ α j ^ 2 * C j ω := by
  refine (condExp_congr_ae ?_).trans (h.condVar_succ j)
  filter_upwards [h.condExp_succ j] with ω h1
  simp only [Pi.pow_apply, Pi.sub_apply, h1]

/-- **The process variance of the ultimate, in closed form** (Mack): under Mack's model with the
variance assumption, `Var[C N | 𝓕 m]` is `chainProcessVariance f α C N m` for `m ≤ N`. -/
theorem condVar_eq [IsFiniteMeasure P] (h : IsMackVarianceRow P 𝓕 C f α) {m N : ℕ}
    (hmN : m ≤ N) :
    Var[C N; P | 𝓕 m] =ᵐ[P] fun ω ↦ chainProcessVariance f α (C · ω) N m := by
  -- the variance around the prediction, which is the conditional mean
  suffices hs : P[fun ω ↦ (C N ω - chainPrediction f (C · ω) N m) ^ 2 | 𝓕 m]
      =ᵐ[P] fun ω ↦ chainProcessVariance f α (C · ω) N m by
    refine (condExp_congr_ae ?_).trans hs
    filter_upwards [h.condExp_eq hmN] with ω h1
    simp only [Pi.pow_apply, Pi.sub_apply, h1]
  induction N, hmN using Nat.le_induction with
  | base =>
    simp only [chainPrediction_self, sub_self, chainProcessVariance, Ico_self, sum_empty, zero_mul]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact .of_eq condExp_zero
  | succ N hmN ih =>
    set D : Ω → ℝ := fun ω ↦ C N ω - chainPrediction f (C · ω) N m with hD
    set X : Ω → ℝ := fun ω ↦ C (N + 1) ω - f N * C N ω with hX
    have hDL : MemLp D 2 P := (h.memLp N).sub ((h.memLp m).const_mul _)
    have hXL : MemLp X 2 P := h.memLp_sub N
    have hDm : StronglyMeasurable[𝓕 N] D :=
      (h.adapted N).sub (((h.adapted m).mono (𝓕.mono hmN)).const_mul _)
    have hDX : Integrable (D * X) P := hDL.integrable_mul hXL
    have hsq : (fun ω ↦ (C (N + 1) ω - chainPrediction f (C · ω) (N + 1) m) ^ 2)
        = ((fun ω ↦ X ω ^ 2) + f N ^ 2 • fun ω ↦ D ω ^ 2) + (2 * f N) • (D * X) := by
      funext ω
      simp only [hD, hX, chainPrediction, prod_Ico_succ_top hmN, Pi.add_apply, Pi.smul_apply,
        Pi.mul_apply, smul_eq_mul]
      ring
    have h1 : P[fun ω ↦ X ω ^ 2 | 𝓕 m]
        =ᵐ[P] fun ω ↦ α N ^ 2 * chainPrediction f (C · ω) N m := by
      refine (condExp_condExp_of_le (𝓕.mono hmN) (𝓕.le N)).symm.trans
        ((condExp_congr_ae (h.condExp_sub_sq N)).trans ?_)
      filter_upwards [condExp_smul (α N ^ 2) (C N) (𝓕 m), h.condExp_eq hmN] with ω h2 h3
      refine h2.trans ?_
      rw [Pi.smul_apply, h3, smul_eq_mul]
    have h2 : P[D * X | 𝓕 m] =ᵐ[P] 0 := by
      refine (condExp_condExp_of_le (𝓕.mono hmN) (𝓕.le N)).symm.trans
        ((condExp_congr_ae ?_).trans (.of_eq condExp_zero))
      filter_upwards [condExp_mul_of_stronglyMeasurable_left hDm hDX (hXL.integrable one_le_two),
        h.condExp_succ_sub N] with ω h3 h4
      rw [h3, Pi.mul_apply, h4, Pi.zero_apply, mul_zero]
    have i1 := hXL.integrable_sq
    have i2 := hDL.integrable_sq.smul (f N ^ 2)
    rw [hsq]
    filter_upwards [condExp_add (i1.add i2) (hDX.smul (2 * f N)) (𝓕 m), condExp_add i1 i2 (𝓕 m),
      condExp_smul (f N ^ 2) (fun ω ↦ D ω ^ 2) (𝓕 m), condExp_smul (2 * f N) (D * X) (𝓕 m),
      h1, h2, ih] with ω e1 e2 e3 e4 e5 e6 e7
    rw [e1, Pi.add_apply, e2, Pi.add_apply, e3, e4, Pi.smul_apply, Pi.smul_apply, e5, e6, e7,
      chainProcessVariance_succ _ _ _ hmN]
    simp

end IsMackVarianceRow

end Row

/-! ### The triangle: independent accident years -/

/-- **Mack's model for the whole triangle**: every accident year `i` is a row of Mack's model with
the common factors `f`, the information of different accident years is independent, and the claims
are positive. The rows and columns are indexed by `ℕ`; a triangle with `n` development periods uses
the cells with `i + j ≤ n`. -/
structure IsMackTriangle (P : Measure Ω) (𝓕 : ℕ → Filtration ℕ mΩ) (C : ℕ → ℕ → Ω → ℝ)
    (f : ℕ → ℝ) : Prop where
  row (i : ℕ) : IsMackRow P (𝓕 i) (C i) f
  indep : iIndep (fun i ↦ ⨆ j, 𝓕 i j) P
  pos (i j : ℕ) : ∀ᵐ ω ∂P, 0 < C i j ω

/-- **The triangle from independent rows of claims**: if the rows `(C i j)_j` are independent and
positive, and each is a row of Mack's model for its own past, they form a triangle of Mack's
model. -/
theorem IsMackTriangle.of_iIndepFun {C : ℕ → ℕ → Ω → ℝ} (hC : ∀ i j, StronglyMeasurable (C i j))
    (hrow : ∀ i, IsMackRow P (Filtration.natural (C i) (hC i)) (C i) f)
    (hind : iIndepFun (fun i ω j ↦ C i j ω) P) (hpos : ∀ i j, ∀ᵐ ω ∂P, 0 < C i j ω) :
    IsMackTriangle P (fun i ↦ Filtration.natural (C i) (hC i)) C f where
  row := hrow
  indep := by
    refine iIndep_of_iIndep_of_le hind.iIndep fun i ↦ iSup_le fun j ↦ iSup₂_le fun k _ ↦ ?_
    rintro _ ⟨B, hB, rfl⟩
    exact ⟨(fun x : ℕ → ℝ ↦ x k) ⁻¹' B, measurable_pi_apply k hB, rfl⟩
  pos := hpos

/-- The information in the accident years `i ≤ n` when year `i` is known up to development year
`k i`. -/
@[instance_reducible]
def rowsInformation (𝓕 : ℕ → Filtration ℕ mΩ) (n : ℕ) (k : ℕ → ℕ) : MeasurableSpace Ω :=
  ⨆ i ∈ range (n + 1), 𝓕 i (k i)

/-- The **information in the columns up to `j`** of the triangle with `n` development periods:
accident year `i ≤ n` is known up to development year `min j (n - i)`. It is Mack's `B_j`; for
`j = n` it is the information in the whole observed triangle, Mack's `D`. -/
@[instance_reducible]
def triangleInformation (𝓕 : ℕ → Filtration ℕ mΩ) (n j : ℕ) : MeasurableSpace Ω :=
  rowsInformation 𝓕 n fun i ↦ min j (n - i)

section Information

variable {𝓕 : ℕ → Filtration ℕ mΩ} {n : ℕ} {k k' : ℕ → ℕ}

theorem rowsInformation_le : rowsInformation 𝓕 n k ≤ mΩ :=
  iSup₂_le fun i _ ↦ (𝓕 i).le (k i)

theorem le_rowsInformation {i : ℕ} (hi : i ≤ n) : 𝓕 i (k i) ≤ rowsInformation 𝓕 n k :=
  le_iSup₂_of_le i (mem_range.2 (by omega)) le_rfl

theorem rowsInformation_mono (h : ∀ i ≤ n, k i ≤ k' i) :
    rowsInformation 𝓕 n k ≤ rowsInformation 𝓕 n k' :=
  iSup₂_mono fun i hi ↦ (𝓕 i).mono (h i (by have := mem_range.1 hi; omega))

theorem triangleInformation_le {j : ℕ} : triangleInformation 𝓕 n j ≤ mΩ := rowsInformation_le

theorem triangleInformation_mono {j j' : ℕ} (h : j ≤ j') :
    triangleInformation 𝓕 n j ≤ triangleInformation 𝓕 n j' :=
  rowsInformation_mono fun _ _ ↦ min_le_min_right _ h

end Information

namespace IsMackTriangle

variable {𝓕 : ℕ → Filtration ℕ mΩ} {C : ℕ → ℕ → Ω → ℝ} {n : ℕ}

/-- **The other accident years do not matter for one of them**: the conditional expectation of an
integrable variable of accident year `i ≤ n`, given the known parts of all years, is the one given
the known part of year `i`. This is where the independence of the accident years enters. -/
theorem condExp_rowsInformation [IsProbabilityMeasure P] (h : IsMackTriangle P 𝓕 C f) {i : ℕ}
    (hi : i ≤ n) (k : ℕ → ℕ) {X : Ω → ℝ} (hX : StronglyMeasurable[⨆ j, 𝓕 i j] X)
    (hXi : Integrable X P) :
    P[X | rowsInformation 𝓕 n k] =ᵐ[P] P[X | 𝓕 i (k i)] := by
  have hle (l : ℕ) : ⨆ j, 𝓕 l j ≤ mΩ := iSup_le (𝓕 l).le
  have hsup : rowsInformation 𝓕 n k = 𝓕 i (k i) ⊔ ⨆ l ∈ (range (n + 1)).erase i, 𝓕 l (k l) := by
    rw [rowsInformation, ← insert_erase (mem_range.2 (by omega : i < n + 1)), Finset.iSup_insert,
      erase_insert_eq_erase, erase_idem]
  have hind : Indep (⨆ j, 𝓕 i j) (⨆ l ∈ (range (n + 1)).erase i, 𝓕 l (k l)) P := by
    have h1 := indep_iSup_of_disjoint hle h.indep
      (S := {i}) (T := {l | l ≠ i}) (by simp)
    rw [_root_.iSup_singleton] at h1
    exact indep_of_indep_of_le_right h1 (iSup₂_le fun l hl ↦
      (le_iSup (fun j ↦ 𝓕 l j) (k l)).trans (le_iSup₂_of_le l (ne_of_mem_erase hl) le_rfl))
  rw [hsup]
  exact condExp_sup_eq_condExp_of_indep (le_iSup (fun j ↦ 𝓕 i j) (k i)) (hle i)
    (iSup₂_le fun l _ ↦ (𝓕 l).le _) hind hX hXi

/-- **Errors of different accident years are uncorrelated**: let `Y i`, for `i` in a finite set `s`
of accident years `i ≤ n`, be square integrable, belong to accident year `i` and have conditional
mean zero given the known part of that year. Then the conditional mean square of `∑ i ∈ s, Y i`
given the known parts of all years is the sum of the conditional mean squares. -/
theorem condExp_sum_sq [IsProbabilityMeasure P] (h : IsMackTriangle P 𝓕 C f) {k K : ℕ → ℕ}
    {Y : ℕ → Ω → ℝ} (s : Finset ℕ)
    (hs : ∀ i ∈ s, i ≤ n) (hYm : ∀ i ∈ s, StronglyMeasurable[𝓕 i (K i)] (Y i))
    (hY : ∀ i ∈ s, MemLp (Y i) 2 P) (hY0 : ∀ i ∈ s, P[Y i | 𝓕 i (k i)] =ᵐ[P] 0) :
    P[fun ω ↦ (∑ i ∈ s, Y i ω) ^ 2 | rowsInformation 𝓕 n k]
      =ᵐ[P] fun ω ↦ ∑ i ∈ s, P[fun ω ↦ Y i ω ^ 2 | 𝓕 i (k i)] ω := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact .of_eq condExp_zero
  | insert a s ha ih =>
    simp only [forall_mem_insert] at hs hYm hY hY0
    have ih := ih hs.2 hYm.2 hY.2 hY0.2
    set S : Ω → ℝ := fun ω ↦ ∑ i ∈ s, Y i ω with hS
    have hSL : MemLp S 2 P := memLp_finsetSum s hY.2
    have hSY : Integrable (S * Y a) P := hSL.integrable_mul hY.1
    have hYa : StronglyMeasurable[⨆ j, 𝓕 a j] (Y a) := hYm.1.mono (le_iSup (fun j ↦ 𝓕 a j) _)
    -- the cross term, conditioned first on the later information of the other years
    let k' : ℕ → ℕ := fun l ↦ if l = a then k a else max (k l) (K l)
    have hkk' : rowsInformation 𝓕 n k ≤ rowsInformation 𝓕 n k' :=
      rowsInformation_mono fun l _ ↦ by by_cases hl : l = a <;> simp [k', hl]
    have hSm : StronglyMeasurable[rowsInformation 𝓕 n k'] S :=
      Finset.stronglyMeasurable_fun_sum s fun i hi ↦ (hYm.2 i hi).mono <|
        ((𝓕 i).mono (by
          have hia : i ≠ a := fun e ↦ ha (e ▸ hi)
          simp [k', hia])).trans (le_rowsInformation (hs.2 i hi))
    have hcross : P[S * Y a | rowsInformation 𝓕 n k] =ᵐ[P] 0 := by
      refine (condExp_condExp_of_le hkk' rowsInformation_le).symm.trans
        ((condExp_congr_ae ?_).trans (.of_eq condExp_zero))
      have h1 := h.condExp_rowsInformation hs.1 k' hYa (hY.1.integrable one_le_two)
      simp only [k', ↓reduceIte] at h1
      filter_upwards [condExp_mul_of_stronglyMeasurable_left hSm hSY (hY.1.integrable one_le_two),
        h1, hY0.1] with ω e1 e2 e3
      rw [e1, Pi.mul_apply, e2, e3, Pi.zero_apply, mul_zero]
    have hsq : (fun ω ↦ (∑ i ∈ insert a s, Y i ω) ^ 2)
        = ((fun ω ↦ Y a ω ^ 2) + fun ω ↦ S ω ^ 2) + (2 : ℝ) • (S * Y a) := by
      funext ω
      simp only [sum_insert ha, hS, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
      ring
    rw [hsq]
    filter_upwards [condExp_add (hY.1.integrable_sq.add hSL.integrable_sq) (hSY.smul (2 : ℝ))
        (rowsInformation 𝓕 n k),
      condExp_add hY.1.integrable_sq hSL.integrable_sq (rowsInformation 𝓕 n k),
      condExp_smul (2 : ℝ) (S * Y a) (rowsInformation 𝓕 n k), hcross, ih,
      h.condExp_rowsInformation hs.1 k (hYa.pow 2) hY.1.integrable_sq] with ω e1 e2 e3 e4 e5 e6
    rw [e1, Pi.add_apply, e2, Pi.add_apply, e3, Pi.smul_apply, e4, e5, sum_insert ha]
    simp only [Pi.zero_apply, smul_zero, add_zero]
    exact congrArg (· + _) e6

/-! ### The estimated factors -/

/-- A claim of the observed triangle in column `j ≤ c` is known from the columns up to `c`. -/
private theorem stronglyMeasurable_claims (h : IsMackTriangle P 𝓕 C f) {i j c : ℕ} (hij : i + j ≤ n)
    (hj : j ≤ c) : StronglyMeasurable[triangleInformation 𝓕 n c] (C i j) :=
  ((h.row i).adapted j).mono <| ((𝓕 i).mono (by omega : j ≤ min c (n - i))).trans
    (le_rowsInformation (k := fun i ↦ min c (n - i)) (by omega))

/-- The denominator `S_j` of a development factor is known from the columns up to `j`. -/
private theorem stronglyMeasurable_sum (h : IsMackTriangle P 𝓕 C f) (j : ℕ) :
    StronglyMeasurable[triangleInformation 𝓕 n j] fun ω ↦ ∑ i ∈ range (n - j), C i j ω :=
  Finset.stronglyMeasurable_fun_sum _ fun i hi ↦
    h.stronglyMeasurable_claims (by have := mem_range.1 hi; omega) le_rfl

/-- The development factor of column `j` is known from the columns up to `c`, for `j < c`. -/
private theorem stronglyMeasurable_chainFactor (h : IsMackTriangle P 𝓕 C f) {j c : ℕ} (hj : j < c) :
    StronglyMeasurable[triangleInformation 𝓕 n c] fun ω ↦ chainFactor n (C · · ω) j :=
  (Finset.stronglyMeasurable_fun_sum _ fun i hi ↦ h.stronglyMeasurable_claims
      (by have := mem_range.1 hi; omega) hj).div
    ((h.stronglyMeasurable_sum j).mono (triangleInformation_mono hj.le))

/-- The denominator of a development factor is almost surely positive, for `j < n`. -/
private theorem sum_pos (h : IsMackTriangle P 𝓕 C f) {j : ℕ} (hj : j < n) :
    ∀ᵐ ω ∂P, 0 < ∑ i ∈ range (n - j), C i j ω := by
  filter_upwards [ae_all_iff.2 fun i ↦ h.pos i j] with ω h1
  exact Finset.sum_pos (fun i _ ↦ h1 i) ⟨0, mem_range.2 (by omega)⟩

/-- The estimated development factor is almost surely positive, for `j < n`. -/
private theorem chainFactor_pos (h : IsMackTriangle P 𝓕 C f) {j : ℕ} (hj : j < n) :
    ∀ᵐ ω ∂P, 0 < chainFactor n (C · · ω) j := by
  filter_upwards [ae_all_iff.2 fun i ↦ h.pos i (j + 1), h.sum_pos hj] with ω h1 h2
  exact div_pos (Finset.sum_pos (fun i _ ↦ h1 i) ⟨0, mem_range.2 (by omega)⟩) h2

/-- The estimated factor misses the model's by the sum of the one-year prediction errors over the
denominator. -/
private theorem chainFactor_sub (h : IsMackTriangle P 𝓕 C f) {j : ℕ} (hj : j < n) :
    ∀ᵐ ω ∂P, chainFactor n (C · · ω) j - f j
      = (∑ i ∈ range (n - j), C i j ω)⁻¹
        * ∑ i ∈ range (n - j), (C i (j + 1) ω - f j * C i j ω) := by
  filter_upwards [h.sum_pos hj] with ω h1
  rw [chainFactor, sum_sub_distrib, ← mul_sum]
  field_simp

/-- The completed ultimate of an accident year is known from the observed triangle. -/
private theorem stronglyMeasurable_chainComplete (h : IsMackTriangle P 𝓕 C f) (i : ℕ) (hi : i ≤ n) :
    StronglyMeasurable[triangleInformation 𝓕 n n] fun ω ↦ chainComplete n (C · · ω) i n := by
  simp only [chainComplete_ultimate _ hi]
  exact (h.stronglyMeasurable_claims (by omega) (Nat.sub_le n i)).mul
    (Finset.stronglyMeasurable_fun_prod _ fun j hj ↦
      h.stronglyMeasurable_chainFactor (mem_Ico.1 hj).2)

variable [IsProbabilityMeasure P]

/-- **One column ahead**: given the columns up to `j`, the claims of an accident year observed at
`j + 1` have conditional mean `f j · C i j`. -/
private theorem condExp_claims_succ (h : IsMackTriangle P 𝓕 C f) {i j : ℕ} (hij : i + j < n) :
    P[C i (j + 1) | triangleInformation 𝓕 n j] =ᵐ[P] fun ω ↦ f j * C i j ω := by
  have h1 := h.condExp_rowsInformation (n := n) (by omega : i ≤ n) (fun i ↦ min j (n - i))
    (((h.row i).adapted (j + 1)).mono (le_iSup (fun j ↦ 𝓕 i j) (j + 1)))
    ((h.row i).integrable (j + 1))
  rw [min_eq_left (by omega : j ≤ n - i)] at h1
  exact h1.trans ((h.row i).condExp_succ j)

/-- Given the columns up to `j`, the numerator of `f̂_j` has conditional mean `f j · S_j`. -/
private theorem condExp_sum_succ (h : IsMackTriangle P 𝓕 C f) (j : ℕ) :
    P[fun ω ↦ ∑ i ∈ range (n - j), C i (j + 1) ω | triangleInformation 𝓕 n j]
      =ᵐ[P] fun ω ↦ f j * ∑ i ∈ range (n - j), C i j ω := by
  have h1 := condExp_finsetSum (μ := P) (s := range (n - j)) (f := fun i ↦ C i (j + 1))
    (fun i _ ↦ (h.row i).integrable (j + 1)) (triangleInformation 𝓕 n j)
  have h2 : ∀ᵐ ω ∂P, ∀ i ∈ range (n - j),
      P[C i (j + 1) | triangleInformation 𝓕 n j] ω = f j * C i j ω :=
    (ae_ball_iff (range (n - j)).countable_toSet).2 fun i hi ↦
      h.condExp_claims_succ (by have := mem_range.1 hi; omega)
  have h3 : (fun ω ↦ ∑ i ∈ range (n - j), C i (j + 1) ω) = ∑ i ∈ range (n - j), C i (j + 1) := by
    ext ω; simp
  rw [h3]
  filter_upwards [h1, h2] with ω e1 e2
  rw [e1, Finset.sum_apply, mul_sum]
  exact sum_congr rfl e2

/-- For `j < n` and a nonnegative integrable `R` known from the columns up to `j`, the product of
`R` and the estimated factor `f̂_j` is integrable, with conditional mean `R · f j` given these
columns. -/
private theorem integrable_mul_chainFactor (h : IsMackTriangle P 𝓕 C f) {j : ℕ} (hj : j < n)
    {R : Ω → ℝ} (hR : StronglyMeasurable[triangleInformation 𝓕 n j] R) (hR0 : 0 ≤ᵐ[P] R)
    (hRi : Integrable R P) :
    Integrable (fun ω ↦ R ω * chainFactor n (C · · ω) j) P ∧
      P[fun ω ↦ R ω * chainFactor n (C · · ω) j | triangleInformation 𝓕 n j]
        =ᵐ[P] fun ω ↦ R ω * f j := by
  set a : Ω → ℝ := fun ω ↦ R ω * (∑ i ∈ range (n - j), C i j ω)⁻¹ with ha
  set N : Ω → ℝ := fun ω ↦ ∑ i ∈ range (n - j), C i (j + 1) ω with hN
  have hR' : (fun ω ↦ R ω * chainFactor n (C · · ω) j) = a * N := by
    funext ω
    simp only [ha, hN, chainFactor, Pi.mul_apply, div_eq_mul_inv]
    ring
  have ham : StronglyMeasurable[triangleInformation 𝓕 n j] a :=
    hR.mul (h.stronglyMeasurable_sum j).inv₀
  have ha0 : 0 ≤ᵐ[P] a := by
    filter_upwards [hR0, h.sum_pos hj] with ω h1 h2 using mul_nonneg h1 (inv_pos.2 h2).le
  have hNi : Integrable N P := integrable_finsetSum _ fun i _ ↦ (h.row i).integrable (j + 1)
  have hN0 : 0 ≤ᵐ[P] N := by
    filter_upwards [ae_all_iff.2 fun i ↦ h.pos i (j + 1)] with ω h1
    exact sum_nonneg fun i _ ↦ (h1 i).le
  have hE : a * P[N | triangleInformation 𝓕 n j] =ᵐ[P] fun ω ↦ R ω * f j := by
    filter_upwards [h.condExp_sum_succ j, h.sum_pos hj] with ω h1 h2
    rw [Pi.mul_apply, h1]
    simp only [ha]
    field_simp
  have hi : Integrable (a * N) P := integrable_mul_of_integrable_mul_condExp triangleInformation_le
    ham ha0 hNi hN0 ((hRi.mul_const (f j)).congr hE.symm)
  rw [hR']
  exact ⟨hi, (condExp_mul_of_stronglyMeasurable_left ham hi hNi).trans hE⟩

/-- **The chain-ladder factors are unbiased** (Mack): given the columns up to `j` of the triangle,
the estimated development factor `f̂_j` has conditional mean `f j`, for `j < n`. The variance
assumption is not used. -/
theorem condExp_chainFactor (h : IsMackTriangle P 𝓕 C f) {j : ℕ} (hj : j < n) :
    P[fun ω ↦ chainFactor n (C · · ω) j | triangleInformation 𝓕 n j] =ᵐ[P] fun _ ↦ f j := by
  simpa using (h.integrable_mul_chainFactor hj (R := fun _ ↦ 1) stronglyMeasurable_const
    (.of_forall fun _ ↦ zero_le_one) (integrable_const 1)).2

/-- **Known claims times later factors**: for a nonnegative integrable `R` known from the columns
up to `m` and a finite set `s` of columns `j` with `m ≤ j < n`, the product of `R` and the estimated
factors of `s` is integrable, with expectation `E[R] · ∏ j ∈ s, f j`. -/
theorem integral_mul_prod_chainFactor (h : IsMackTriangle P 𝓕 C f) {m : ℕ} {R : Ω → ℝ}
    (hR : StronglyMeasurable[triangleInformation 𝓕 n m] R) (hR0 : 0 ≤ᵐ[P] R) (hRi : Integrable R P)
    (s : Finset ℕ) (hs : ∀ j ∈ s, m ≤ j ∧ j < n) :
    Integrable (fun ω ↦ R ω * ∏ j ∈ s, chainFactor n (C · · ω) j) P ∧
      ∫ ω, R ω * ∏ j ∈ s, chainFactor n (C · · ω) j ∂P = (∫ ω, R ω ∂P) * ∏ j ∈ s, f j := by
  induction s using Finset.induction_on_max with
  | empty => simpa using hRi
  | insert a s ha ih =>
    simp only [forall_mem_insert] at hs
    have ih := ih hs.2
    have has : a ∉ s := fun h ↦ (ha a h).false
    have hm : StronglyMeasurable[triangleInformation 𝓕 n a]
        fun ω ↦ R ω * ∏ j ∈ s, chainFactor n (C · · ω) j :=
      (hR.mono (triangleInformation_mono hs.1.1)).mul
        (Finset.stronglyMeasurable_fun_prod _ fun j hj ↦ h.stronglyMeasurable_chainFactor (ha j hj))
    have h0 : 0 ≤ᵐ[P] fun ω ↦ R ω * ∏ j ∈ s, chainFactor n (C · · ω) j := by
      filter_upwards [hR0, (ae_ball_iff s.countable_toSet).2 fun j hj ↦
        h.chainFactor_pos (hs.2 j hj).2] with ω h1 h2
      exact mul_nonneg h1 (prod_nonneg fun j hj ↦ (h2 j hj).le)
    have h1 := h.integrable_mul_chainFactor hs.1.2 hm h0 ih.1
    have h2 : (fun ω ↦ R ω * ∏ j ∈ insert a s, chainFactor n (C · · ω) j)
        = fun ω ↦ (R ω * ∏ j ∈ s, chainFactor n (C · · ω) j) * chainFactor n (C · · ω) a := by
      funext ω; rw [prod_insert has]; ring
    rw [h2]
    refine ⟨h1.1, ?_⟩
    rw [← integral_condExp triangleInformation_le, integral_congr_ae h1.2, integral_mul_const, ih.2,
      prod_insert has]
    ring

/-- **The estimated factors of distinct columns multiply in the mean** (Mack): for a finite set `s`
of columns `j < n`, the product of the estimated factors is integrable, and its expectation is the
product of the model's. -/
theorem integral_prod_chainFactor (h : IsMackTriangle P 𝓕 C f) (s : Finset ℕ)
    (hs : ∀ j ∈ s, j < n) :
    Integrable (fun ω ↦ ∏ j ∈ s, chainFactor n (C · · ω) j) P ∧
      ∫ ω, ∏ j ∈ s, chainFactor n (C · · ω) j ∂P = ∏ j ∈ s, f j := by
  simpa using (h.integral_mul_prod_chainFactor (m := 0) (R := fun _ ↦ 1) stronglyMeasurable_const
    (.of_forall fun _ ↦ zero_le_one) (integrable_const 1) s fun j hj ↦ ⟨j.zero_le, hs j hj⟩)

/-- **The chain-ladder ultimate is unbiased** (Mack): for an accident year `i ≤ n` the completed
ultimate is integrable and has the expectation of the ultimate, so the predicted reserve has the
expectation of the outstanding claims. -/
theorem integral_chainComplete (h : IsMackTriangle P 𝓕 C f) {i : ℕ} (hi : i ≤ n) :
    Integrable (fun ω ↦ chainComplete n (C · · ω) i n) P ∧
      ∫ ω, chainComplete n (C · · ω) i n ∂P = ∫ ω, C i n ω ∂P := by
  have h1 := (h.integral_mul_prod_chainFactor (n := n) (R := C i (n - i))
    (h.stronglyMeasurable_claims (by omega) le_rfl) ((h.pos i (n - i)).mono fun _ h ↦ h.le)
    ((h.row i).integrable _) (Ico (n - i) n) fun j hj ↦ mem_Ico.1 hj)
  simp only [chainComplete_ultimate _ hi]
  refine ⟨h1.1, ?_⟩
  rw [h1.2, ← integral_condExp ((𝓕 i).le (n - i)) (f := C i n),
    integral_congr_ae ((h.row i).condExp_eq (Nat.sub_le n i))]
  simp only [chainPrediction]
  rw [integral_const_mul, mul_comm]

section Variance

variable (h : IsMackTriangle P 𝓕 C f) (hv : ∀ i, IsMackVarianceRow P (𝓕 i) (C i) f α)
include h hv

/-- Under the variance assumption and given the columns up to `j`, the one-year prediction errors of
the accident years observed at `j + 1` have total conditional mean square `α j ^ 2` times the
denominator `S_j`. -/
private theorem condExp_sum_sub_sq (j : ℕ) :
    P[fun ω ↦ (∑ i ∈ range (n - j), (C i (j + 1) ω - f j * C i j ω)) ^ 2 |
        triangleInformation 𝓕 n j]
      =ᵐ[P] fun ω ↦ α j ^ 2 * ∑ i ∈ range (n - j), C i j ω := by
  have hk {i : ℕ} (hi : i ∈ range (n - j)) : min j (n - i) = j := by
    have := mem_range.1 hi; omega
  have h1 := h.condExp_sum_sq (n := n) (k := fun i ↦ min j (n - i)) (K := fun _ ↦ j + 1)
    (Y := fun i ω ↦ C i (j + 1) ω - f j * C i j ω) (range (n - j))
    (fun i hi ↦ by have := mem_range.1 hi; omega)
    (fun i _ ↦ ((h.row i).adapted (j + 1)).sub
      ((((h.row i).adapted j).mono ((𝓕 i).mono j.le_succ)).const_mul _))
    (fun i _ ↦ (hv i).memLp_sub j)
    (fun i hi ↦ by rw [hk hi]; exact (h.row i).condExp_succ_sub j)
  refine h1.trans ?_
  filter_upwards [ae_all_iff.2 fun i ↦ (hv i).condExp_sub_sq j] with ω h2
  rw [mul_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [hk hi]
  exact h2 i

/-- **The error of an estimated factor** (Mack): under the variance assumption, for `j < n` and
given the columns up to `j`, the conditional mean square of `f̂_j - f_j` is `α j ^ 2 / S_j`, with
`S_j` the denominator of `f̂_j`. The left side is the conditional expectation of a nonnegative
variable, which exists without an integrability condition. -/
theorem condLExp_chainFactor_sub_sq {j : ℕ} (hj : j < n) :
    P⁻[fun ω ↦ ENNReal.ofReal ((chainFactor n (C · · ω) j - f j) ^ 2) | triangleInformation 𝓕 n j]
      =ᵐ[P] fun ω ↦ ENNReal.ofReal (α j ^ 2 / ∑ i ∈ range (n - j), C i j ω) := by
  set S : Ω → ℝ := fun ω ↦ ∑ i ∈ range (n - j), C i j ω with hS
  set X : Ω → ℝ := fun ω ↦ ∑ i ∈ range (n - j), (C i (j + 1) ω - f j * C i j ω) with hX
  have hXi : Integrable (fun ω ↦ X ω ^ 2) P :=
    (memLp_finsetSum _ fun i _ ↦ (hv i).memLp_sub j).integrable_sq
  have h1 : (fun ω ↦ ENNReal.ofReal ((chainFactor n (C · · ω) j - f j) ^ 2))
      =ᵐ[P] (fun ω ↦ ENNReal.ofReal ((S ω)⁻¹ ^ 2)) * fun ω ↦ ENNReal.ofReal (X ω ^ 2) := by
    filter_upwards [h.chainFactor_sub hj] with ω h2
    rw [h2, Pi.mul_apply, ← ENNReal.ofReal_mul (sq_nonneg _), mul_pow]
  refine (condLExp_congr_ae h1).trans ((condLExp_mul_left triangleInformation_le
    ((h.stronglyMeasurable_sum j).inv₀.pow 2).measurable.ennreal_ofReal
    hXi.aemeasurable.ennreal_ofReal).trans ?_)
  filter_upwards [condLExp_ofReal (triangleInformation 𝓕 n j) hXi (.of_forall fun _ ↦ sq_nonneg _),
    h.condExp_sum_sub_sq hv j, h.sum_pos hj] with ω h2 h3 h4
  rw [Pi.mul_apply, h2, h3, Pi.pow_apply, Pi.inv_apply, ← ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1
  field_simp

/-- **The variance of an estimated factor** (Mack): under the variance assumption, for `j < n` and
given the columns up to `j`, `f̂_j` has conditional variance `α j ^ 2 / S_j`, if the reciprocal of
its denominator `S_j` is integrable. -/
theorem condVar_chainFactor {j : ℕ} (hj : j < n)
    (hS : Integrable (fun ω ↦ (∑ i ∈ range (n - j), C i j ω)⁻¹) P) :
    Var[fun ω ↦ chainFactor n (C · · ω) j; P | triangleInformation 𝓕 n j]
      =ᵐ[P] fun ω ↦ α j ^ 2 / ∑ i ∈ range (n - j), C i j ω := by
  have hc := h.condLExp_chainFactor_sub_sq hv hj
  have hm : StronglyMeasurable fun ω ↦ (chainFactor n (C · · ω) j - f j) ^ 2 :=
    (((h.stronglyMeasurable_chainFactor (n := n) j.lt_succ_self).mono triangleInformation_le).sub
      stronglyMeasurable_const).pow 2
  have hi : Integrable (fun ω ↦ (chainFactor n (C · · ω) j - f j) ^ 2) P := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ sq_nonneg _),
      ← lintegral_condLExp triangleInformation_le, lintegral_congr_ae hc]
    simp only [div_eq_mul_inv]
    exact (hS.const_mul (α j ^ 2)).lintegral_lt_top
  have h1 : Var[fun ω ↦ chainFactor n (C · · ω) j; P | triangleInformation 𝓕 n j]
      =ᵐ[P] P[fun ω ↦ (chainFactor n (C · · ω) j - f j) ^ 2 | triangleInformation 𝓕 n j] := by
    refine condExp_congr_ae ?_
    filter_upwards [h.condExp_chainFactor hj] with ω h2
    simp only [Pi.pow_apply, Pi.sub_apply, h2]
  exact h1.trans (condExp_ae_eq_of_condLExp_ofReal hi (.of_forall fun _ ↦ sq_nonneg _)
    ((h.sum_pos hj).mono fun _ h2 ↦ div_nonneg (sq_nonneg _) h2.le) hc)

/-- **The variance parameter is estimated without bias** (Mack): under the variance assumption, for
`j + 1 < n` and given the columns up to `j`, `α̂_j²` has conditional mean `α j ^ 2`. -/
theorem condExp_chainVarianceFactor {j : ℕ} (hj : j + 1 < n) :
    P[fun ω ↦ chainVarianceFactor n (C · · ω) j | triangleInformation 𝓕 n j]
      =ᵐ[P] fun _ ↦ α j ^ 2 := by
  set G := triangleInformation 𝓕 n j with hG
  set S : Ω → ℝ := fun ω ↦ ∑ i ∈ range (n - j), C i j ω with hS
  set X : ℕ → Ω → ℝ := fun i ω ↦ C i (j + 1) ω - f j * C i j ω with hX
  set T : Ω → ℝ := fun ω ↦ (∑ i ∈ range (n - j), X i ω) ^ 2 with hT
  have hG' : G ≤ mΩ := triangleInformation_le
  have hTi : Integrable T P := (memLp_finsetSum _ fun i _ ↦ (hv i).memLp_sub j).integrable_sq
  have hXi (i : ℕ) : Integrable (fun ω ↦ X i ω ^ 2) P := ((hv i).memLp_sub j).integrable_sq
  -- each summand of the two sums has a constant conditional mean
  have h1 (i : ℕ) (hi : i ∈ range (n - j)) :
      Integrable ((fun ω ↦ (C i j ω)⁻¹) * fun ω ↦ X i ω ^ 2) P ∧
        P[(fun ω ↦ (C i j ω)⁻¹) * fun ω ↦ X i ω ^ 2 | G] =ᵐ[P] fun _ ↦ α j ^ 2 := by
    have hij : i + j < n := by have := mem_range.1 hi; omega
    have hm : StronglyMeasurable[G] fun ω ↦ (C i j ω)⁻¹ :=
      (h.stronglyMeasurable_claims hij.le le_rfl).inv₀
    have hE : P[fun ω ↦ X i ω ^ 2 | G] =ᵐ[P] fun ω ↦ α j ^ 2 * C i j ω := by
      have h2 := h.condExp_rowsInformation (n := n) (by omega : i ≤ n) (fun i ↦ min j (n - i))
        ((((h.row i).adapted (j + 1)).sub ((((h.row i).adapted j).mono
          ((𝓕 i).mono j.le_succ)).const_mul (f j))).pow 2 |>.mono
            (le_iSup (fun j ↦ 𝓕 i j) (j + 1))) (hXi i)
      rw [min_eq_left (by omega : j ≤ n - i)] at h2
      exact h2.trans ((hv i).condExp_sub_sq j)
    have hE' : (fun ω ↦ (C i j ω)⁻¹) * P[fun ω ↦ X i ω ^ 2 | G] =ᵐ[P] fun _ ↦ α j ^ 2 := by
      filter_upwards [hE, h.pos i j] with ω h2 h3
      rw [Pi.mul_apply, h2]
      field_simp
    have hi' := integrable_mul_of_integrable_mul_condExp hG' hm
      ((h.pos i j).mono fun ω h2 ↦ (inv_pos.2 h2).le) (hXi i) (.of_forall fun _ ↦ sq_nonneg _)
      ((integrable_const _).congr hE'.symm)
    exact ⟨hi', (condExp_mul_of_stronglyMeasurable_left hm hi' (hXi i)).trans hE'⟩
  have hSm : StronglyMeasurable[G] fun ω ↦ (S ω)⁻¹ := (h.stronglyMeasurable_sum j).inv₀
  have hSE : (fun ω ↦ (S ω)⁻¹) * P[T | G] =ᵐ[P] fun _ ↦ α j ^ 2 := by
    filter_upwards [h.condExp_sum_sub_sq hv j, h.sum_pos (by omega : j < n)] with ω h2 h3
    rw [Pi.mul_apply, h2]
    simp only [hS]
    field_simp
  have hSi := integrable_mul_of_integrable_mul_condExp hG' hSm
    ((h.sum_pos (by omega : j < n)).mono fun ω h2 ↦ (inv_pos.2 h2).le) hTi
    (.of_forall fun _ ↦ sq_nonneg _) ((integrable_const _).congr hSE.symm)
  have hST := (condExp_mul_of_stronglyMeasurable_left hSm hSi hTi).trans hSE
  -- the weighted squared deviations from `f̂_j`, by the errors around `f_j`
  have hsum : (fun ω ↦ chainVarianceFactor n (C · · ω) j) =ᵐ[P]
      ((n - j - 1 : ℝ)⁻¹) • (∑ i ∈ range (n - j), ((fun ω ↦ (C i j ω)⁻¹) * fun ω ↦ X i ω ^ 2)
        - (fun ω ↦ (S ω)⁻¹) * T) := by
    filter_upwards [ae_all_iff.2 fun i ↦ h.pos i j, h.chainFactor_sub (by omega : j < n),
      h.sum_pos (by omega : j < n)] with ω h2 h3 h4
    have h5 (i : ℕ) : C i j ω * (C i (j + 1) ω / C i j ω - chainFactor n (C · · ω) j) ^ 2
        = (C i j ω)⁻¹ * X i ω ^ 2 - 2 * (chainFactor n (C · · ω) j - f j) * X i ω
          + (chainFactor n (C · · ω) j - f j) ^ 2 * C i j ω := by
      have := (h2 i).ne'
      simp only [hX]
      field_simp
      ring
    change _ = _ * ∑ i ∈ range (n - j), X i ω at h3
    simp only [chainVarianceFactor, h5, sum_add_distrib, sum_sub_distrib, ← mul_sum,
      Pi.smul_apply, Pi.sub_apply, Finset.sum_apply, Pi.mul_apply, smul_eq_mul, h3, hS, hT]
    congr 1
    linear_combination (∑ i ∈ range (n - j), X i ω) ^ 2 * (∑ i ∈ range (n - j), C i j ω)⁻¹
      * mul_inv_cancel₀ h4.ne'
  refine (condExp_congr_ae hsum).trans ((condExp_smul _ _ G).trans ?_)
  filter_upwards [condExp_sub (integrable_finsetSum' _ fun i hi ↦ (h1 i hi).1) hSi G,
    condExp_finsetSum (fun i hi ↦ (h1 i hi).1) G, hST,
    (ae_ball_iff (range (n - j)).countable_toSet).2 fun i hi ↦ (h1 i hi).2] with ω e1 e2 e3 e4
  have hn : (n - j - 1 : ℝ) ≠ 0 := by
    have : (j : ℝ) + 1 < n := by exact_mod_cast hj
    linarith
  rw [Pi.smul_apply, e1, Pi.sub_apply, e2, e3, Finset.sum_apply, sum_congr rfl e4, sum_const,
    card_range, nsmul_eq_mul, Nat.cast_sub (by omega), smul_eq_mul]
  field_simp

end Variance

/-! ### The error of the reserve -/

/-- The best estimate of an ultimate given the observed triangle uses its own accident year:
for `i ≤ n`, `E[C i n | D] = (∏_{j ∈ [n - i, n)} f j) · C i (n - i)` (Mack). -/
theorem condExp_ultimate (h : IsMackTriangle P 𝓕 C f) {i : ℕ} (hi : i ≤ n) :
    P[C i n | triangleInformation 𝓕 n n]
      =ᵐ[P] fun ω ↦ chainPrediction f (C i · ω) n (n - i) := by
  have h1 := h.condExp_rowsInformation hi (fun i ↦ min n (n - i))
    (((h.row i).adapted n).mono (le_iSup (fun j ↦ 𝓕 i j) n)) ((h.row i).integrable n)
  rw [min_eq_right (Nat.sub_le n i)] at h1
  exact h1.trans ((h.row i).condExp_eq (Nat.sub_le n i))

/-- The best estimate of a sum of ultimates, for a finite set of accident years `i ≤ n`, is the sum
of their best estimates. -/
theorem condExp_sum_ultimate (h : IsMackTriangle P 𝓕 C f) (s : Finset ℕ) (hs : ∀ i ∈ s, i ≤ n) :
    P[fun ω ↦ ∑ i ∈ s, C i n ω | triangleInformation 𝓕 n n]
      =ᵐ[P] fun ω ↦ ∑ i ∈ s, chainPrediction f (C i · ω) n (n - i) := by
  have h3 : (fun ω ↦ ∑ i ∈ s, C i n ω) = ∑ i ∈ s, C i n := by ext ω; simp
  rw [h3]
  filter_upwards [condExp_finsetSum (μ := P) (f := fun i ↦ C i n)
      (fun i _ ↦ (h.row i).integrable n) (triangleInformation 𝓕 n n),
    (ae_ball_iff s.countable_toSet).2 fun i hi ↦ h.condExp_ultimate (hs i hi)] with ω e1 e2
  rw [e1, Finset.sum_apply]
  exact sum_congr rfl e2

section Error

variable (h : IsMackTriangle P 𝓕 C f) (hv : ∀ i, IsMackVarianceRow P (𝓕 i) (C i) f α)
include h hv

/-- **The process variance of a set of accident years** (Mack): under the variance assumption and
given the observed triangle, for a finite set of accident years `i ≤ n`, the conditional variance of
the sum of the ultimates is the sum of the process variances. -/
theorem condVar_sum_ultimate (s : Finset ℕ) (hs : ∀ i ∈ s, i ≤ n) :
    Var[fun ω ↦ ∑ i ∈ s, C i n ω; P | triangleInformation 𝓕 n n]
      =ᵐ[P] fun ω ↦ ∑ i ∈ s, chainProcessVariance f α (C i · ω) n (n - i) := by
  set Y : ℕ → Ω → ℝ := fun i ω ↦ C i n ω - chainPrediction f (C i · ω) n (n - i) with hYdef
  have hi (i : ℕ) : Integrable (fun ω ↦ chainPrediction f (C i · ω) n (n - i)) P :=
    ((h.row i).integrable (n - i)).const_mul _
  have hm (i : ℕ) : StronglyMeasurable[𝓕 i (n - i)]
      fun ω ↦ chainPrediction f (C i · ω) n (n - i) := ((h.row i).adapted (n - i)).const_mul _
  have hk (i : ℕ) : min n (n - i) = n - i := min_eq_right (Nat.sub_le n i)
  have h1 := h.condExp_sum_sq (n := n) (k := fun i ↦ min n (n - i)) (K := fun _ ↦ n) (Y := Y) s hs
    (fun i _ ↦ ((h.row i).adapted n).sub
      ((hm i).mono ((𝓕 i).mono (Nat.sub_le n i))))
    (fun i _ ↦ ((hv i).memLp n).sub (((hv i).memLp (n - i)).const_mul _))
    (fun i _ ↦ by
      rw [hk]
      filter_upwards [condExp_sub ((h.row i).integrable n) (hi i) (𝓕 i (n - i)),
        (h.row i).condExp_eq (Nat.sub_le n i)] with ω e1 e2
      refine e1.trans ?_
      rw [Pi.sub_apply, e2, condExp_of_stronglyMeasurable ((𝓕 i).le _) (hm i) (hi i), sub_self,
        Pi.zero_apply])
  have h2 (i : ℕ) : P[fun ω ↦ Y i ω ^ 2 | 𝓕 i (min n (n - i))]
      =ᵐ[P] fun ω ↦ chainProcessVariance f α (C i · ω) n (n - i) := by
    rw [hk]
    refine (condExp_congr_ae ?_).trans ((hv i).condVar_eq (Nat.sub_le n i))
    filter_upwards [(h.row i).condExp_eq (Nat.sub_le n i)] with ω e1
    simp only [hYdef, Pi.pow_apply, Pi.sub_apply, e1]
  refine (condExp_congr_ae ?_).trans (h1.trans ?_)
  · filter_upwards [h.condExp_sum_ultimate s hs] with ω e1
    simp only [hYdef, Pi.pow_apply, Pi.sub_apply, e1, sum_sub_distrib]
  · filter_upwards [ae_all_iff.2 h2] with ω e1 using sum_congr rfl fun i _ ↦ e1 i

/-- **The mean squared error of the reserve** (Mack): under the variance assumption and given the
observed triangle, for a finite set `s` of accident years `i ≤ n`, the conditional mean squared
error of the chain-ladder ultimates is the sum of the process variances plus the squared estimation
error `(∑ i ∈ s, C i (n - i) · (∏ f̂_j - ∏ f_j)) ^ 2`, the products over `j ∈ [n - i, n)`.

With `s = {i}` it is the error of one accident year, with `s = range (n + 1)` that of the total
reserve, since the latest claims are known. The left side is the conditional expectation
of a nonnegative variable, so the completed claims need not be square integrable. -/
theorem condLExp_sum_chainComplete_sub_sq (s : Finset ℕ) (hs : ∀ i ∈ s, i ≤ n) :
    P⁻[fun ω ↦ ENNReal.ofReal
        ((∑ i ∈ s, chainComplete n (C · · ω) i n - ∑ i ∈ s, C i n ω) ^ 2) |
        triangleInformation 𝓕 n n]
      =ᵐ[P] fun ω ↦ ENNReal.ofReal (∑ i ∈ s, chainProcessVariance f α (C i · ω) n (n - i)
        + (∑ i ∈ s, C i (n - i) ω * (∏ j ∈ Ico (n - i) n, chainFactor n (C · · ω) j
          - ∏ j ∈ Ico (n - i) n, f j)) ^ 2) := by
  have h1 := condLExp_ofReal_sq_sub (triangleInformation_le (𝓕 := 𝓕) (n := n) (j := n))
    (memLp_finsetSum s fun i _ ↦ (hv i).memLp n)
    (Finset.stronglyMeasurable_fun_sum s fun i hi ↦ h.stronglyMeasurable_chainComplete i (hs i hi))
  simp only [sub_sq_comm (∑ i ∈ s, chainComplete n _ i n)]
  refine h1.trans ?_
  filter_upwards [h.condVar_sum_ultimate hv s hs, h.condExp_sum_ultimate s hs] with ω e1 e2
  rw [e1, e2, sub_sq_comm, ← sum_sub_distrib]
  congr 3
  refine sum_congr rfl fun i hi ↦ ?_
  rw [chainComplete_ultimate _ (hs i hi), chainPrediction]
  ring

/-- **The mean squared error of the reserve as a real conditional expectation**: the statement of
`condLExp_sum_chainComplete_sub_sq`, if the sum of the completed ultimates is square integrable. -/
theorem condExp_sum_chainComplete_sub_sq (s : Finset ℕ) (hs : ∀ i ∈ s, i ≤ n)
    (hL : MemLp (fun ω ↦ ∑ i ∈ s, chainComplete n (C · · ω) i n) 2 P) :
    P[fun ω ↦ (∑ i ∈ s, chainComplete n (C · · ω) i n - ∑ i ∈ s, C i n ω) ^ 2 |
        triangleInformation 𝓕 n n]
      =ᵐ[P] fun ω ↦ ∑ i ∈ s, chainProcessVariance f α (C i · ω) n (n - i)
        + (∑ i ∈ s, C i (n - i) ω * (∏ j ∈ Ico (n - i) n, chainFactor n (C · · ω) j
          - ∏ j ∈ Ico (n - i) n, f j)) ^ 2 := by
  have hi := (hL.sub (memLp_finsetSum s fun i _ ↦ (hv i).memLp n)).integrable_sq
  refine condExp_ae_eq_of_condLExp_ofReal hi (.of_forall fun _ ↦ sq_nonneg _) ?_
    (h.condLExp_sum_chainComplete_sub_sq hv s hs)
  filter_upwards [h.condVar_sum_ultimate hv s hs,
    condExp_nonneg (m := triangleInformation 𝓕 n n) (μ := P) (.of_forall fun ω ↦ sq_nonneg
      (((fun ω ↦ ∑ i ∈ s, C i n ω) - P[fun ω ↦ ∑ i ∈ s, C i n ω | triangleInformation 𝓕 n n]) ω))]
    with ω h1 h2
  refine add_nonneg ?_ (sq_nonneg _)
  rw [← h1]
  exact h2

/-- **The mean squared error of one accident year** (Mack): under the variance assumption and given
the observed triangle, for `i ≤ n` and a square integrable completed ultimate, the conditional mean
squared error of the chain-ladder ultimate of year `i` is its process variance plus
`C i (n - i) ^ 2 · (∏ f̂_j - ∏ f_j) ^ 2`, the products over `j ∈ [n - i, n)`. -/
theorem condExp_chainComplete_sub_sq {i : ℕ} (hi : i ≤ n)
    (hL : MemLp (fun ω ↦ chainComplete n (C · · ω) i n) 2 P) :
    P[fun ω ↦ (chainComplete n (C · · ω) i n - C i n ω) ^ 2 | triangleInformation 𝓕 n n]
      =ᵐ[P] fun ω ↦ chainProcessVariance f α (C i · ω) n (n - i)
        + C i (n - i) ω ^ 2 * (∏ j ∈ Ico (n - i) n, chainFactor n (C · · ω) j
          - ∏ j ∈ Ico (n - i) n, f j) ^ 2 := by
  simpa [mul_pow] using h.condExp_sum_chainComplete_sub_sq hv {i} (by simpa using hi)
    (by simpa using hL)

end Error

end IsMackTriangle

end MathFinLib
