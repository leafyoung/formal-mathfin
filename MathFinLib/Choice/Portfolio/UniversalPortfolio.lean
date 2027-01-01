/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Laws.UniformSimplex
public import MathFinLib.Pricing.FTAP.PredictableHedge
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Topology.Semicontinuity.Basic

/-!
# Universal portfolios

A price relative is the ratio of a price to the price one period before. A causal strategy chooses
at each date a portfolio from the past price relatives alone. The universal portfolio averages the
constant mixes, weighted by the wealth each has made, and ends within a polynomial factor of the
best constant mix on every sequence of price relatives. The best factor any causal strategy can
guarantee is the reciprocal of a sum over the compositions of the horizon.

## Main definitions

* `rebalancedWealth`: wealth from one of a causal strategy.
* `bestMixWealth`: wealth of the best constant mix in hindsight.
* `universalPortfolio`: the mean of the constant mixes weighted by their past wealth.
* `shtarkovSum`: the sum `V_n` over the compositions of `n` into `m` parts.

## Main results

* `universal_portfolio`: the universal portfolio's wealth and its guarantee, and `1 / V_n` as the
  largest worst-case ratio over all causal strategies.
* `IsEMM.integral_bestMixWealth_le`: under an equivalent martingale measure the universal
  portfolio's wealth has mean one, and that of the best constant mix at most `V_n`.

## References

* [T. M. Cover and J. A. Thomas, *Elements of Information Theory*][CoverThomas2006], §16.7

## Tags

universal portfolio, constant rebalanced portfolio, minimax regret, MSC 91G10, JEL G11
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Set Finset
open scoped Matrix InnerProductSpace

variable {d m n : ℕ}

/-- Wealth from `1` of the strategy `σ`, which at each date is shown the past price relatives
only. -/
def rebalancedWealth (σ : List (Fin m → ℝ) → (Fin m → ℝ)) (x : Fin n → Fin m → ℝ) : ℝ :=
  ∏ t : Fin n, σ ((List.ofFn x).take t) ⬝ᵥ x t

/-- Wealth of the best constant mix in hindsight. -/
noncomputable def bestMixWealth (x : Fin n → Fin m → ℝ) : ℝ :=
  sSup ((fun b ↦ rebalancedWealth (fun _ ↦ b) x) '' portfolioSimplex m)

/-- The universal portfolio: the mean of the constant mixes under the uniform law, each weighted by
its wealth over the past price relatives. -/
noncomputable def universalPortfolio (past : List (Fin (d + 1) → ℝ)) : Fin (d + 1) → ℝ :=
  fun i ↦ (∫ b, b i * (past.map (b ⬝ᵥ ·)).prod ∂uniformSimplex d) /
    ∫ b, (past.map (b ⬝ᵥ ·)).prod ∂uniformSimplex d

/-- The sum `V_n` over the compositions `k` of `n` into `m` parts of the multinomial coefficient
times `∏ i, (k i / n) ^ k i`, with `0 ^ 0 = 1`. -/
noncomputable def shtarkovSum (m n : ℕ) : ℝ :=
  ∑ k ∈ piAntidiag (univ : Finset (Fin m)) n,
    (Nat.multinomial univ k : ℝ) * ∏ i, ((k i : ℝ) / n) ^ k i

/-! ### The best constant mix -/

private theorem barycentre_mem [NeZero m] :
    (fun _ ↦ (m : ℝ)⁻¹) ∈ portfolioSimplex m :=
  mem_portfolioSimplex.mpr ⟨fun _ ↦ by positivity, by simp [NeZero.ne m]⟩

private theorem dotProduct_nonneg_of_mem {b y : Fin m → ℝ} (hb : b ∈ portfolioSimplex m)
    (hy : 0 ≤ y) : 0 ≤ b ⬝ᵥ y :=
  sum_nonneg fun i _ ↦ mul_nonneg ((mem_portfolioSimplex.mp hb).1 i) (hy i)

private theorem continuous_rebalancedWealth_const (x : Fin n → Fin m → ℝ) :
    Continuous fun b : Fin m → ℝ ↦ rebalancedWealth (fun _ ↦ b) x := by
  simp only [rebalancedWealth, dotProduct]
  fun_prop

private theorem exists_bestMix [NeZero m] (x : Fin n → Fin m → ℝ) :
    ∃ b ∈ portfolioSimplex m, bestMixWealth x = ∏ t, b ⬝ᵥ x t ∧
      ∀ c ∈ portfolioSimplex m, ∏ t, c ⬝ᵥ x t ≤ bestMixWealth x := by
  obtain ⟨b, hb, he⟩ := (isCompact_portfolioSimplex m).exists_sSup_image_eq
    ⟨_, barycentre_mem⟩ (continuous_rebalancedWealth_const x).continuousOn
  refine ⟨b, hb, he, fun c hc ↦ ?_⟩
  exact le_csSup
    ((isCompact_portfolioSimplex m).image (continuous_rebalancedWealth_const x)).bddAbove
    (mem_image_of_mem _ hc)

/-- The best constant mix has positive wealth if each date has at least one positive price
relative and none are negative. -/
theorem bestMixWealth_pos [NeZero m] {x : Fin n → Fin m → ℝ}
    (hx : ∀ t, 0 ≤ x t ∧ x t ≠ 0) : 0 < bestMixWealth x := by
  obtain ⟨-, -, -, h⟩ := exists_bestMix x
  refine lt_of_lt_of_le (prod_pos fun t _ ↦ ?_) (h _ barycentre_mem)
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (hx t).2
  have hm : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne m))
  exact sum_pos' (fun j _ ↦ mul_nonneg (inv_pos.2 hm).le ((hx t).1 j))
    ⟨i, mem_univ i, mul_pos (inv_pos.2 hm) (((hx t).1 i).lt_of_ne' hi)⟩

private theorem measurable_bestMixWealth [NeZero m] :
    Measurable (bestMixWealth (m := m) (n := n)) := by
  have : Nonempty (portfolioSimplex m) := ⟨⟨_, barycentre_mem⟩⟩
  have h : bestMixWealth (m := m) (n := n) =
      fun x ↦ ⨆ b : portfolioSimplex m, ∏ t, b.1 ⬝ᵥ x t := by
    funext x
    exact sSup_image'
  have hc (b : portfolioSimplex m) :
      LowerSemicontinuous fun x : Fin n → Fin m → ℝ ↦ ∏ t, b.1 ⬝ᵥ x t := by
    refine Continuous.lowerSemicontinuous ?_
    simp only [dotProduct]
    fun_prop
  have hb (x : Fin n → Fin m → ℝ) :
      BddAbove (range fun b : portfolioSimplex m ↦ ∏ t, b.1 ⬝ᵥ x t) := by
    have := ((isCompact_portfolioSimplex m).image (continuous_rebalancedWealth_const x)).bddAbove
    rwa [image_eq_range] at this
  rw [h]
  exact (lowerSemicontinuous_ciSup hb hc).measurable

/-! ### The universal portfolio -/

private theorem bestMixWealth_div_choose_le {x : Fin n → Fin (d + 1) → ℝ} (hx : ∀ t, 0 ≤ x t) :
    bestMixWealth x / (n + d).choose d ≤ ∫ b, ∏ t, b ⬝ᵥ x t ∂uniformSimplex d := by
  obtain ⟨b, hb, he, -⟩ := exists_bestMix x
  rw [he]
  refine div_choose_le_integral_uniformSimplex hb
    (prod_nonneg fun t _ ↦ dotProduct_nonneg_of_mem hb (hx t))
    (continuous_rebalancedWealth_const x).integrable_uniformSimplex fun c _ s hs h ↦ ?_
  calc s ^ n * ∏ t, b ⬝ᵥ x t = ∏ t, s * (b ⬝ᵥ x t) := by
        rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
    _ ≤ ∏ t, c ⬝ᵥ x t := by
        refine prod_le_prod₀ (fun t _ ↦ mul_nonneg hs.1 (dotProduct_nonneg_of_mem hb (hx t)))
          fun t _ ↦ ?_
        rw [← smul_eq_mul, ← smul_dotProduct]
        exact sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (h i) (hx t i)

private theorem prod_map_dotProduct (l : List (Fin m → ℝ)) (b : Fin m → ℝ) :
    (l.map (b ⬝ᵥ ·)).prod = ∏ i : Fin l.length, b ⬝ᵥ l[i.1] :=
  (Fin.prod_univ_fun_getElem l (b ⬝ᵥ ·)).symm

private theorem universalPortfolio_spec {l : List (Fin (d + 1) → ℝ)}
    (hl : ∀ y ∈ l, 0 ≤ y ∧ y ≠ 0) :
    universalPortfolio l ∈ portfolioSimplex (d + 1) ∧
      0 < ∫ b, (l.map (b ⬝ᵥ ·)).prod ∂uniformSimplex d ∧
      ∀ y, universalPortfolio l ⬝ᵥ y =
        (∫ b, ((l ++ [y]).map (b ⬝ᵥ ·)).prod ∂uniformSimplex d) /
          ∫ b, (l.map (b ⬝ᵥ ·)).prod ∂uniformSimplex d := by
  have hx : ∀ i : Fin l.length, 0 ≤ l[i.1] ∧ l[i.1] ≠ 0 := fun i ↦ hl _ (List.getElem_mem _)
  have hc : Continuous fun b : Fin (d + 1) → ℝ ↦ (l.map (b ⬝ᵥ ·)).prod := by
    simp only [prod_map_dotProduct]
    exact continuous_rebalancedWealth_const _
  have hpos : 0 < ∫ b, (l.map (b ⬝ᵥ ·)).prod ∂uniformSimplex d := by
    simp only [prod_map_dotProduct]
    refine lt_of_lt_of_le (div_pos (bestMixWealth_pos hx) ?_)
      (bestMixWealth_div_choose_le fun i ↦ (hx i).1)
    exact_mod_cast Nat.choose_pos (Nat.le_add_left _ _)
  have hi (i : Fin (d + 1)) :
      Integrable (fun b ↦ b i * (l.map (b ⬝ᵥ ·)).prod) (uniformSimplex d) :=
    ((continuous_apply i).mul hc).integrable_uniformSimplex
  refine ⟨mem_portfolioSimplex.mpr ⟨fun i ↦ div_nonneg (integral_nonneg_of_ae ?_) hpos.le, ?_⟩,
    hpos, fun y ↦ ?_⟩
  · filter_upwards [ae_uniformSimplex_mem d] with b hb
    refine mul_nonneg ((mem_portfolioSimplex.mp hb).1 i) ?_
    rw [prod_map_dotProduct]
    exact prod_nonneg fun t _ ↦ dotProduct_nonneg_of_mem hb (hx t).1
  · simp only [universalPortfolio]
    rw [← sum_div, div_eq_one_iff_eq hpos.ne', ← integral_finsetSum _ fun i _ ↦ hi i]
    refine integral_congr_ae ((ae_uniformSimplex_mem d).mono fun b hb ↦ ?_)
    dsimp only
    rw [← sum_mul, (mem_portfolioSimplex.mp hb).2, one_mul]
  · have h : universalPortfolio l ⬝ᵥ y =
        (∑ i, ∫ b, b i * (l.map (b ⬝ᵥ ·)).prod * y i ∂uniformSimplex d) /
          ∫ b, (l.map (b ⬝ᵥ ·)).prod ∂uniformSimplex d := by
      rw [sum_div]
      exact sum_congr rfl fun i _ ↦ by
        rw [integral_mul_const, universalPortfolio, div_mul_eq_mul_div]
    rw [h, ← integral_finsetSum _ fun i _ ↦ (hi i).mul_const (y i)]
    refine congrArg (· / _) (integral_congr_ae (ae_of_all _ fun b ↦ ?_))
    simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons,
      List.prod_nil, mul_one]
    conv_rhs => arg 2; rw [dotProduct]
    rw [mul_sum]
    exact sum_congr rfl fun i _ ↦ by ring

private theorem rebalancedWealth_universalPortfolio {x : Fin n → Fin (d + 1) → ℝ}
    (hx : ∀ t, 0 ≤ x t ∧ x t ≠ 0) :
    (∀ t : ℕ, universalPortfolio ((List.ofFn x).take t) ∈ portfolioSimplex (d + 1)) ∧
      rebalancedWealth universalPortfolio x = ∫ b, ∏ t, b ⬝ᵥ x t ∂uniformSimplex d := by
  set Z : ℕ → ℝ := fun t ↦
    ∫ b, (((List.ofFn x).take t).map (b ⬝ᵥ ·)).prod ∂uniformSimplex d with hZ
  have hl (t : ℕ) : ∀ y ∈ (List.ofFn x).take t, 0 ≤ y ∧ y ≠ 0 := fun y hy ↦ by
    obtain ⟨s, rfl⟩ := List.mem_ofFn.1 (List.mem_of_mem_take hy)
    exact hx s
  refine ⟨fun t ↦ (universalPortfolio_spec (hl t)).1, ?_⟩
  have hstep (t : Fin n) :
      universalPortfolio ((List.ofFn x).take t) ⬝ᵥ x t = Z (t + 1) / Z t := by
    rw [(universalPortfolio_spec (hl t)).2.2, hZ]
    dsimp only
    rw [List.take_succ_eq_append_getElem (l := List.ofFn x) (i := t) (by simp),
      List.getElem_ofFn]
  have htel (k : ℕ) : ∏ t ∈ range k, Z (t + 1) / Z t = Z k / Z 0 := by
    induction k with
    | zero => simp [hZ]
    | succ k ih =>
      rw [prod_range_succ, ih, div_mul_div_comm, mul_comm (Z 0), mul_div_mul_left]
      exact (universalPortfolio_spec (hl k)).2.1.ne'
  rw [rebalancedWealth, prod_congr rfl fun t _ ↦ hstep t,
    Fin.prod_univ_eq_prod_range (fun t ↦ Z (t + 1) / Z t), htel]
  have h0 : Z 0 = 1 := by simp [hZ]
  rw [h0, div_one, hZ]
  dsimp only
  rw [List.take_of_length_le (by simp)]
  refine integral_congr_ae (ae_of_all _ fun b ↦ ?_)
  simp only [List.map_ofFn, List.prod_ofFn, Function.comp_apply]

/-! ### The minimax value -/

/-- The wealth of the best constant mix when at every date `t` only the asset `j t` pays. -/
private noncomputable def pureBest (j : Fin n → Fin m) : ℝ :=
  ∏ t, (#{s | j s = j t} : ℝ) / n

private theorem pureBest_pos (j : Fin n → Fin m) : 0 < pureBest j := by
  refine prod_pos fun t _ ↦ div_pos ?_ ?_
  · exact_mod_cast card_pos.2 ⟨t, by simp⟩
  · exact_mod_cast t.pos

private theorem pureBest_eq_prod (j : Fin n → Fin m) :
    pureBest j = ∏ i, ((#{s | j s = i} : ℝ) / n) ^ #{s | j s = i} := by
  rw [pureBest, ← prod_fiberwise' univ j fun i ↦ (#{s | j s = i} : ℝ) / n]
  exact prod_congr rfl fun i _ ↦ prod_const _

/-- No portfolio makes more than `pureBest j` on the sequence `j`. -/
private theorem prod_le_pureBest {b : Fin m → ℝ} (hb : b ∈ portfolioSimplex m)
    (j : Fin n → Fin m) : ∏ t, b (j t) ≤ pureBest j := by
  have ⟨hb₀, hb₁⟩ := mem_portfolioSimplex.mp hb
  have hk (t : Fin n) : (0 : ℝ) < #{s | j s = j t} := by
    exact_mod_cast card_pos.2 ⟨t, by simp⟩
  have hn (t : Fin n) : (0 : ℝ) < n := by exact_mod_cast t.pos
  set u : Fin n → ℝ := fun t ↦ b (j t) / ((#{s | j s = j t} : ℝ) / n) with hu
  have hsum : ∑ t, u t ≤ n := by
    have h1 : ∑ t, b (j t) / (#{s | j s = j t} : ℝ) ≤ 1 := by
      rw [← sum_fiberwise' univ j fun i ↦ b i / (#{s | j s = i} : ℝ), ← hb₁]
      refine sum_le_sum fun i _ ↦ ?_
      rw [sum_const, nsmul_eq_mul]
      rcases eq_or_ne (#{s | j s = i} : ℝ) 0 with h | h
      · rw [h, zero_mul]; exact hb₀ i
      · rw [mul_div_cancel₀ _ h]
    calc ∑ t, u t = n * ∑ t, b (j t) / (#{s | j s = j t} : ℝ) := by
          rw [mul_sum]
          exact sum_congr rfl fun t _ ↦ by
            rw [hu]; dsimp only; rw [div_div_eq_mul_div]; ring
      _ ≤ n := mul_le_of_le_one_right (Nat.cast_nonneg _) h1
  have hu1 : ∏ t, u t ≤ 1 := by
    calc ∏ t, u t ≤ ∏ t, Real.exp (u t - 1) := by
          refine prod_le_prod₀ (fun t _ ↦ div_nonneg (hb₀ _) (div_pos (hk t) (hn t)).le)
            fun t _ ↦ ?_
          simpa using Real.add_one_le_exp (u t - 1)
      _ ≤ 1 := by
          rw [← Real.exp_sum, Real.exp_le_one_iff, sum_sub_distrib]
          simpa using hsum
  calc ∏ t, b (j t) = (∏ t, u t) * pureBest j := by
        rw [pureBest, ← prod_mul_distrib]
        exact prod_congr rfl fun t _ ↦ (div_mul_cancel₀ _ (div_pos (hk t) (hn t)).ne').symm
    _ ≤ pureBest j := mul_le_of_le_one_left (pureBest_pos j).le hu1

private theorem bestMixWealth_single [NeZero m] (j : Fin n → Fin m) :
    bestMixWealth (fun t ↦ Pi.single (j t) 1) = pureBest j := by
  obtain ⟨b, hb, he, hmax⟩ := exists_bestMix fun t ↦ Pi.single (j t) (1 : ℝ)
  simp only [dotProduct_single, mul_one] at he hmax
  refine le_antisymm (he ▸ prod_le_pureBest hb j) ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [he, pureBest]
  refine hmax (fun i ↦ (#{s | j s = i} : ℝ) / n)
    (mem_portfolioSimplex.mpr ⟨fun _ ↦ by positivity, ?_⟩)
  have h : ∑ i, #{s | j s = i} = n := by
    rw [← card_eq_sum_card_fiberwise (fun _ _ ↦ mem_univ _), card_univ, Fintype.card_fin]
  rw [← sum_div, ← Nat.cast_sum, h, div_self (Nat.cast_ne_zero.2 hn.ne')]

private theorem sum_pureBest : ∑ j : Fin n → Fin m, pureBest j = shtarkovSum m n := by
  classical
  -- read off the multinomial theorem along the linear map sending a monomial to its weight
  let F : (Fin m →₀ ℕ) → ℝ := fun k ↦ ∏ i, ((k i : ℝ) / n) ^ k i
  let L : MvPolynomial (Fin m) ℕ →ₗ[ℕ] ℝ := (MvPolynomial.basisMonomials (Fin m) ℕ).constr ℕ F
  have hL (k : Fin m → ℕ) : L (∏ i, MvPolynomial.X i ^ k i) = ∏ i, ((k i : ℝ) / n) ^ k i := by
    have h : ∏ i, (MvPolynomial.X i : MvPolynomial (Fin m) ℕ) ^ k i =
        MvPolynomial.basisMonomials (Fin m) ℕ (Finsupp.equivFunOnFinite.symm k) := by
      rw [MvPolynomial.coe_basisMonomials]
      dsimp only
      rw [MvPolynomial.monomial_eq, map_one, one_mul,
        Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _]
      simp
    rw [h, Module.Basis.constr_basis]
    simp [F]
  have hword (j : Fin n → Fin m) : ∏ t, (MvPolynomial.X (j t) : MvPolynomial (Fin m) ℕ) =
      ∏ i, MvPolynomial.X i ^ #{s | j s = i} := by
    rw [← prod_fiberwise' univ j fun i ↦ (MvPolynomial.X i : MvPolynomial (Fin m) ℕ)]
    exact prod_congr rfl fun i _ ↦ prod_const _
  have h := congrArg L (sum_pow_eq_sum_piAntidiag (univ : Finset (Fin m))
    (fun i ↦ (MvPolynomial.X i : MvPolynomial (Fin m) ℕ)) n)
  rw [Fintype.sum_pow, map_sum, map_sum] at h
  simp only [hword, hL, ← nsmul_eq_mul, map_nsmul] at h
  simp only [pureBest_eq_prod]
  rw [h, shtarkovSum]
  simp only [nsmul_eq_mul]

/-- The mixture of the pure sequences, weighted by `pureBest`, covers the best constant mix. -/
private theorem bestMixWealth_le_sum [NeZero m] {x : Fin n → Fin m → ℝ} (hx : ∀ t, 0 ≤ x t) :
    bestMixWealth x ≤ ∑ j : Fin n → Fin m, pureBest j * ∏ t, x t (j t) := by
  obtain ⟨b, hb, he, -⟩ := exists_bestMix x
  rw [he]
  simp only [dotProduct, Fintype.prod_sum]
  refine sum_le_sum fun j _ ↦ ?_
  rw [prod_mul_distrib]
  exact mul_le_mul_of_nonneg_right (prod_le_pureBest hb j) (prod_nonneg fun t _ ↦ hx t _)

/-- Every positive mixture of the pure sequences is the wealth of a causal strategy. -/
private theorem exists_rebalancedWealth_eq_mixture [NeZero m] (q : (Fin n → Fin m) → ℝ)
    (hq : ∀ j, 0 < q j) :
    ∃ σ : List (Fin m → ℝ) → (Fin m → ℝ), (∀ l, σ l ∈ portfolioSimplex m) ∧
      ∀ x : Fin n → Fin m → ℝ, (∀ t, 0 ≤ x t ∧ x t ≠ 0) →
        rebalancedWealth σ x = (∑ j, q j * ∏ t, x t (j t)) / ∑ j, q j := by
  induction n with
  | zero =>
    exact ⟨fun _ _ ↦ (m : ℝ)⁻¹, fun _ ↦ barycentre_mem, fun x _ ↦ by
      simp [rebalancedWealth, (hq _).ne']⟩
  | succ n ih =>
    have hsplit (f : (Fin (n + 1) → Fin m) → ℝ) :
        ∑ j, f j = ∑ a, ∑ j : Fin n → Fin m, f (Fin.cons a j) := by
      rw [← (Fin.consEquiv fun _ ↦ Fin m).sum_comp, Fintype.sum_prod_type]
      rfl
    have hS : 0 < ∑ j, q j := sum_pos (fun j _ ↦ hq j) univ_nonempty
    set h : Fin m → ℝ := fun a ↦ (∑ j, q (Fin.cons a j)) / ∑ j, q j with hh
    have hmem : h ∈ portfolioSimplex m := by
      refine mem_portfolioSimplex.mpr
        ⟨fun a ↦ div_nonneg (sum_nonneg fun j _ ↦ (hq _).le) hS.le, ?_⟩
      rw [hh, ← sum_div, ← hsplit q, div_self hS.ne']
    set q' : (Fin m → ℝ) → (Fin n → Fin m) → ℝ := fun y j ↦ ∑ a, y a * q (Fin.cons a j) with hq'
    have hpos (y : Fin m → ℝ) (hy : 0 ≤ y ∧ y ≠ 0) (j) : 0 < q' y j := by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hy.2
      exact sum_pos' (fun a _ ↦ mul_nonneg (hy.1 a) (hq _).le)
        ⟨i, mem_univ i, mul_pos ((hy.1 i).lt_of_ne' hi) (hq _)⟩
    have htail (y : Fin m → ℝ) : ∃ τ : List (Fin m → ℝ) → (Fin m → ℝ),
        (∀ l, τ l ∈ portfolioSimplex m) ∧ (0 ≤ y ∧ y ≠ 0 →
          ∀ x : Fin n → Fin m → ℝ, (∀ t, 0 ≤ x t ∧ x t ≠ 0) →
            rebalancedWealth τ x = (∑ j, q' y j * ∏ t, x t (j t)) / ∑ j, q' y j) := by
      by_cases hy : 0 ≤ y ∧ y ≠ 0
      · obtain ⟨τ, h1, h2⟩ := ih (q' y) (hpos y hy)
        exact ⟨τ, h1, fun _ ↦ h2⟩
      · exact ⟨fun _ _ ↦ (m : ℝ)⁻¹, fun _ ↦ barycentre_mem, fun h ↦ absurd h hy⟩
    choose τ hτ hτw using htail
    refine ⟨fun l ↦ l.casesOn h fun y l' ↦ τ y l', fun l ↦ ?_, fun x hx ↦ ?_⟩
    · cases l with
      | nil => exact hmem
      | cons y l => exact hτ y l
    have hfirst : rebalancedWealth (fun l ↦ l.casesOn h fun y l' ↦ τ y l') x =
        (h ⬝ᵥ x 0) * rebalancedWealth (τ (x 0)) (Fin.tail x) := by
      simp only [rebalancedWealth, Fin.prod_univ_succ, Fin.val_zero, List.take_zero,
        List.ofFn_succ, Fin.val_succ, List.take_succ_cons]
      rfl
    have hsum : ∑ j, q' (x 0) j = (h ⬝ᵥ x 0) * ∑ j, q j := by
      simp only [hq', hh, dotProduct, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun a _ ↦ ?_
      rw [← mul_sum, div_mul_eq_mul_div, div_mul_cancel₀ _ hS.ne', mul_comm]
    have h0 : h ⬝ᵥ x 0 ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hsum
      exact (sum_pos (fun j _ ↦ hpos _ (hx 0) j) univ_nonempty).ne' hsum
    have htl := hτw (x 0) (hx 0) (Fin.tail x) fun t ↦ hx t.succ
    rw [hfirst, htl, hsum, ← mul_div_assoc,
      mul_div_mul_left _ _ h0]
    refine congrArg (· / _) ?_
    rw [hsplit fun j ↦ q j * ∏ t, x t (j t), sum_comm]
    refine sum_congr rfl fun j _ ↦ ?_
    simp only [hq', sum_mul]
    refine sum_congr rfl fun a _ ↦ ?_
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.tail]
    ring

/-- The wealths of a causal strategy over all pure sequences add up to one. -/
private theorem sum_rebalancedWealth_single (σ : List (Fin m → ℝ) → (Fin m → ℝ))
    (hσ : ∀ past, (∀ y ∈ past, 0 ≤ y ∧ y ≠ 0) → σ past ∈ portfolioSimplex m) :
    ∑ j : Fin n → Fin m, rebalancedWealth σ (fun t ↦ Pi.single (j t) 1) = 1 := by
  induction n generalizing σ with
  | zero => simp [rebalancedWealth]
  | succ n ih =>
    have he (a : Fin m) : (0 : Fin m → ℝ) ≤ Pi.single a 1 ∧ (Pi.single a 1 : Fin m → ℝ) ≠ 0 :=
      ⟨Pi.single_nonneg.2 zero_le_one, by simp⟩
    rw [← (Fin.consEquiv fun _ ↦ Fin m).sum_comp, Fintype.sum_prod_type]
    have hfirst (a : Fin m) (j : Fin n → Fin m) :
        rebalancedWealth σ (fun t ↦ Pi.single ((Fin.cons a j : Fin (n + 1) → Fin m) t) (1 : ℝ)) =
          σ [] a * rebalancedWealth (fun l ↦ σ (Pi.single a 1 :: l))
            (fun t ↦ Pi.single (j t) 1) := by
      simp only [rebalancedWealth, Fin.prod_univ_succ, Fin.val_zero, List.take_zero,
        List.ofFn_succ, Fin.val_succ, List.take_succ_cons, Fin.cons_zero, Fin.cons_succ,
        dotProduct_single, mul_one]
    have htail (a : Fin m) := ih (fun l ↦ σ (Pi.single a 1 :: l)) fun l hl ↦
      hσ _ (List.forall_mem_cons.2 ⟨he a, hl⟩)
    change ∑ a, ∑ j : Fin n → Fin m,
      rebalancedWealth σ (fun t ↦ Pi.single ((Fin.cons a j : Fin (n + 1) → Fin m) t) 1) = 1
    simp only [hfirst, ← mul_sum, htail, mul_one]
    exact (mem_portfolioSimplex.mp (hσ [] (by simp))).2

/-- **Universal portfolios**, for `d + 1` assets and `n` dates.

On every sequence `x` of nonzero nonnegative price relatives the universal portfolio is a portfolio
at every date, its final wealth is the mean of the wealths of the constant mixes under the uniform
law, and the best constant mix ends with at most `(n + d).choose d` times as much.

Over all causal strategies holding portfolios, the largest infimum over such sequences of the ratio
of final wealth to that of the best constant mix is `1 / V_n`. -/
theorem universal_portfolio (d n : ℕ) :
    (∀ x : Fin n → Fin (d + 1) → ℝ, (∀ t, 0 ≤ x t ∧ x t ≠ 0) →
      (∀ t : ℕ, universalPortfolio ((List.ofFn x).take t) ∈ portfolioSimplex (d + 1)) ∧
      rebalancedWealth universalPortfolio x =
        ∫ b, rebalancedWealth (fun _ ↦ b) x ∂uniformSimplex d ∧
      bestMixWealth x / (n + d).choose d ≤ rebalancedWealth universalPortfolio x) ∧
    IsGreatest (range fun σ : {σ : List (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) //
          ∀ past, (∀ y ∈ past, 0 ≤ y ∧ y ≠ 0) → σ past ∈ portfolioSimplex (d + 1)} ↦
        ⨅ x : {x : Fin n → Fin (d + 1) → ℝ // ∀ t, 0 ≤ x t ∧ x t ≠ 0},
          rebalancedWealth σ.1 x.1 / bestMixWealth x.1)
      (shtarkovSum (d + 1) n)⁻¹ := by
  refine ⟨fun x hx ↦ ?_, ?_⟩
  · obtain ⟨hmem, hw⟩ := rebalancedWealth_universalPortfolio hx
    exact ⟨hmem, hw, hw ▸ bestMixWealth_div_choose_le fun t ↦ (hx t).1⟩
  have hV : 0 < shtarkovSum (d + 1) n :=
    sum_pureBest (m := d + 1) (n := n) ▸ sum_pos (fun j _ ↦ pureBest_pos j) univ_nonempty
  have : Nonempty {x : Fin n → Fin (d + 1) → ℝ // ∀ t, 0 ≤ x t ∧ x t ≠ 0} :=
    ⟨⟨fun _ _ ↦ 1, fun _ ↦ ⟨fun _ ↦ zero_le_one, fun h ↦ one_ne_zero (congrFun h 0)⟩⟩⟩
  have hupper (σ : List (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ))
      (hσ : ∀ past, (∀ y ∈ past, 0 ≤ y ∧ y ≠ 0) → σ past ∈ portfolioSimplex (d + 1)) :
      ⨅ x : {x : Fin n → Fin (d + 1) → ℝ // ∀ t, 0 ≤ x t ∧ x t ≠ 0},
        rebalancedWealth σ x.1 / bestMixWealth x.1 ≤ (shtarkovSum (d + 1) n)⁻¹ := by
    obtain ⟨j, -, hj⟩ : ∃ j ∈ (univ : Finset (Fin n → Fin (d + 1))),
        rebalancedWealth σ (fun t ↦ Pi.single (j t) 1) ≤
          pureBest j / shtarkovSum (d + 1) n := by
      refine exists_le_of_sum_le univ_nonempty ?_
      rw [sum_rebalancedWealth_single σ hσ, ← sum_div, sum_pureBest, div_self hV.ne']
    have hx : ∀ t, (0 : Fin (d + 1) → ℝ) ≤ Pi.single (j t) 1 ∧
        (Pi.single (j t) 1 : Fin (d + 1) → ℝ) ≠ 0 :=
      fun t ↦ ⟨Pi.single_nonneg.2 zero_le_one, by simp⟩
    refine ciInf_le_of_le ⟨0, ?_⟩ ⟨_, hx⟩ ?_
    · rintro _ ⟨x, rfl⟩
      refine div_nonneg (prod_nonneg fun t _ ↦ dotProduct_nonneg_of_mem (hσ _ fun y hy ↦ ?_)
        (x.2 t).1) (bestMixWealth_pos x.2).le
      obtain ⟨s, rfl⟩ := List.mem_ofFn.1 (List.mem_of_mem_take hy)
      exact x.2 s
    · dsimp only
      rw [bestMixWealth_single, div_le_iff₀ (pureBest_pos j), inv_mul_eq_div]
      exact hj
  obtain ⟨σ, hσ, hw⟩ := exists_rebalancedWealth_eq_mixture (m := d + 1) (n := n) pureBest
    pureBest_pos
  refine ⟨⟨⟨σ, fun l _ ↦ hσ l⟩, le_antisymm (hupper σ fun l _ ↦ hσ l) (le_ciInf fun x ↦ ?_)⟩, ?_⟩
  · rw [le_div_iff₀ (bestMixWealth_pos x.2), hw x.1 x.2, sum_pureBest, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (bestMixWealth_le_sum fun t ↦ (x.2 t).1) hV.le
  · rintro _ ⟨τ, rfl⟩
    exact hupper τ.1 τ.2

/-! ### Markets without arbitrage -/

/-- **The value of hindsight in a market without arbitrage.** Let `Q` be an equivalent martingale
measure up to `n` for positive discounted stock prices `S`, and take their discounted price
relatives. Under `Q` the universal portfolio's wealth has mean one and the hindsight mix has
integrable wealth with mean at most `V_n`. -/
theorem IsEMM.integral_bestMixWealth_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P Q : Measure Ω} {𝓕 : Filtration ℕ mΩ}
    {S : ℕ → Ω → EuclideanSpace ℝ (Fin (d + 1))} (hQ : IsEMM 𝓕 P S n Q)
    (hS : ∀ t ω i, 0 < S t ω i) :
    let x := fun ω (t : Fin n) i ↦ S (t + 1) ω i / S t ω i
    ∫ ω, rebalancedWealth universalPortfolio (x ω) ∂Q = 1 ∧
      Integrable (fun ω ↦ bestMixWealth (x ω)) Q ∧
      ∫ ω, bestMixWealth (x ω) ∂Q ≤ shtarkovSum (d + 1) n := by
  intro x
  have := hQ.isProb
  -- the price relative of date `s`, for every `s`
  set r : ℕ → Ω → Fin (d + 1) → ℝ := fun s ω i ↦ S (s + 1) ω i / S s ω i with hr
  have hr0 (s ω) : 0 ≤ r s ω ∧ r s ω ≠ 0 :=
    ⟨fun i ↦ (div_pos (hS _ _ _) (hS _ _ _)).le,
      fun h ↦ (div_pos (hS (s + 1) ω 0) (hS s ω 0)).ne' (congrFun h 0)⟩
  have hSm (s t : ℕ) (hst : s ≤ t) (ht : t ≤ n) (i : Fin (d + 1)) :
      Measurable[𝓕 t] fun ω ↦ S s ω i :=
    ((PiLp.continuous_apply 2 _ i).comp_stronglyMeasurable
      ((hQ.adapted (hst.trans ht)).mono (𝓕.mono hst))).measurable
  have hrm (s t : ℕ) (hst : s < t) (ht : t ≤ n) (i : Fin (d + 1)) :
      Measurable[𝓕 t] fun ω ↦ r s ω i :=
    (hSm (s + 1) t hst ht i).div (hSm s t hst.le ht i)
  -- holding `c t i` in money in the stock `i` over the period after `t`, the gains telescope
  have htel (c : ℕ → Ω → Fin (d + 1) → ℝ) (W : ℕ → Ω → ℝ)
      (hW : ∀ t < n, ∀ ω, ∑ i, c t ω i * (r t ω i - 1) = W (t + 1) ω - W t ω) (ω : Ω) :
      martingaleTransform (fun t ω ↦ WithLp.toLp 2 fun i ↦ c (t - 1) ω i / S (t - 1) ω i) S n ω =
        W n ω - W 0 ω := by
    rw [martingaleTransform, ← sum_range_sub (fun t ↦ W t ω)]
    refine sum_congr rfl fun t ht ↦ ?_
    rw [← hW t (mem_range.1 ht), PiLp.inner_apply]
    refine sum_congr rfl fun i _ ↦ ?_
    have h0 := (hS t ω i).ne'
    simp only [Nat.add_sub_cancel, PiLp.sub_apply, RCLike.inner_apply, conj_trivial, hr]
    field_simp
  have hpred (c : ℕ → Ω → Fin (d + 1) → ℝ)
      (hc : ∀ t < n, ∀ i, Measurable[𝓕 t] fun ω ↦ c t ω i) :
      ∀ t < n, StronglyMeasurable[𝓕 t]
        ((fun t ω ↦ WithLp.toLp 2 fun i ↦ c (t - 1) ω i / S (t - 1) ω i) (t + 1)) := by
    intro t ht
    simp only [Nat.add_sub_cancel]
    have h (i : Fin (d + 1)) := (hc t ht i).div (hSm t t le_rfl ht.le i)
    let : MeasurableSpace Ω := 𝓕 t
    exact ((PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval h)).stronglyMeasurable
  -- the universal portfolio
  set Z : ℕ → Ω → ℝ := fun t ω ↦ ∫ b, ∏ s ∈ range t, b ⬝ᵥ r s ω ∂uniformSimplex d with hZ
  set c : ℕ → Ω → Fin (d + 1) → ℝ := fun t ω i ↦
    ∫ b, b i * ∏ s ∈ range t, b ⬝ᵥ r s ω ∂uniformSimplex d with hc
  have hcm (t : ℕ) (ht : t < n) (i : Fin (d + 1)) : Measurable[𝓕 t] fun ω ↦ c t ω i := by
    let : MeasurableSpace Ω := 𝓕 t
    refine (StronglyMeasurable.integral_prod_right' (ν := uniformSimplex d)
      (f := fun p : Ω × (Fin (d + 1) → ℝ) ↦ p.2 i * ∏ s ∈ range t, p.2 ⬝ᵥ r s p.1)
      (Measurable.stronglyMeasurable ?_)).measurable
    refine ((measurable_pi_apply i).comp measurable_snd).mul (measurable_prod _ fun s hs ↦ ?_)
    exact measurable_sum _ fun k _ ↦ ((measurable_pi_apply k).comp measurable_snd).mul
      ((hrm s t (mem_range.1 hs) ht.le k).comp measurable_fst)
  have hcont (t : ℕ) (ω : Ω) :
      Continuous fun b : Fin (d + 1) → ℝ ↦ ∏ s ∈ range t, b ⬝ᵥ r s ω := by
    simp only [dotProduct]
    fun_prop
  have hZstep (t : ℕ) (_ : t < n) (ω : Ω) :
      ∑ i, c t ω i * (r t ω i - 1) = Z (t + 1) ω - Z t ω := by
    have hi (i : Fin (d + 1)) : Integrable
        (fun b ↦ (b i * ∏ s ∈ range t, b ⬝ᵥ r s ω) * (r t ω i - 1)) (uniformSimplex d) :=
      ((((continuous_apply i).mul (hcont t ω)).mul continuous_const)).integrable_uniformSimplex
    simp only [hc, hZ, ← integral_mul_const]
    refine (integral_finsetSum _ fun i _ ↦ hi i).symm.trans ?_
    rw [← integral_sub (hcont _ ω).integrable_uniformSimplex (hcont _ ω).integrable_uniformSimplex]
    refine integral_congr_ae ((ae_uniformSimplex_mem d).mono fun b hb ↦ ?_)
    dsimp only
    have h : ∑ i, b i * (r t ω i - 1) = b ⬝ᵥ r t ω - 1 := by
      simp only [mul_sub, mul_one, sum_sub_distrib, (mem_portfolioSimplex.mp hb).2, dotProduct]
    have e (i : Fin (d + 1)) : (b i * ∏ s ∈ range t, b ⬝ᵥ r s ω) * (r t ω i - 1) =
        (∏ s ∈ range t, b ⬝ᵥ r s ω) * (b i * (r t ω i - 1)) := by ring
    simp only [e, ← mul_sum, h, prod_range_succ]
    ring
  have hZ0 (ω : Ω) : Z 0 ω = 1 := by simp [hZ]
  have hU (ω : Ω) : rebalancedWealth universalPortfolio (x ω) = Z n ω := by
    rw [((universal_portfolio d n).1 (x ω) fun t ↦ hr0 t ω).2.1]
    refine integral_congr_ae (ae_of_all _ fun b ↦ ?_)
    exact Fin.prod_univ_eq_prod_range (fun s ↦ b ⬝ᵥ r s ω) n
  have hZgain (ω : Ω) : Z n ω = 1 +
      martingaleTransform
        (fun t ω ↦ WithLp.toLp 2 fun i ↦ c (t - 1) ω i / S (t - 1) ω i) S n ω := by
    rw [htel c Z hZstep, hZ0]; ring
  have hZint : Integrable (Z n) Q := by
    refine ((integrable_const (1 : ℝ)).add (hQ.integrable_martingaleTransform_of_le
      (hpred c hcm) (integrable_const (-1 : ℝ)) (ae_of_all _ fun ω ↦ ?_) le_rfl)).congr
      (ae_of_all _ fun ω ↦ (hZgain ω).symm)
    have h0 : 0 ≤ Z n ω := integral_nonneg_of_ae ((ae_uniformSimplex_mem d).mono fun b hb ↦
      prod_nonneg fun s _ ↦ dotProduct_nonneg_of_mem hb (hr0 s ω).1)
    linarith [hZgain ω]
  have hmean := hQ.integral_eq_of_predictable_replication (hpred c hcm) hZint (ae_of_all _ hZgain)
  -- the mixture of the pure sequences
  set W : ℕ → Ω → ℝ := fun t ω ↦ ∑ j : Fin n → Fin (d + 1), pureBest j *
    ∏ s ∈ range t, if h : s < n then r s ω (j ⟨s, h⟩) else 1 with hWdef
  set e : ℕ → Ω → Fin (d + 1) → ℝ := fun t ω i ↦
    ∑ j : Fin n → Fin (d + 1), if h : t < n then
      (if j ⟨t, h⟩ = i then
        pureBest j * ∏ s ∈ range t, if h' : s < n then r s ω (j ⟨s, h'⟩) else 1 else 0)
      else 0 with he
  have hem (t : ℕ) (ht : t < n) (i : Fin (d + 1)) : Measurable[𝓕 t] fun ω ↦ e t ω i := by
    refine measurable_sum _ fun j _ ↦ ?_
    simp only [dite_eq_left ht]
    split_ifs with hj
    · refine measurable_const.mul (measurable_prod _ fun s hs ↦ ?_)
      have hst := mem_range.1 hs
      simp only [dite_eq_left (hst.trans ht)]
      exact hrm s t hst ht.le _
    · exact measurable_const
  have hestep (t : ℕ) (ht : t < n) (ω : Ω) :
      ∑ i, e t ω i * (r t ω i - 1) = W (t + 1) ω - W t ω := by
    simp only [he, hWdef, dite_eq_left ht, sum_mul, ite_mul, zero_mul]
    rw [sum_comm, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [sum_ite_eq univ (j ⟨t, ht⟩), ite_eq_left (Finset.mem_univ _), prod_range_succ,
      dite_eq_left ht]
    ring
  have hWn (ω : Ω) : W n ω = ∑ j : Fin n → Fin (d + 1), pureBest j * ∏ t, x ω t (j t) := by
    refine sum_congr rfl fun j _ ↦ ?_
    rw [← Fin.prod_univ_eq_prod_range
      (fun s ↦ if h : s < n then r s ω (j ⟨s, h⟩) else (1 : ℝ)) n]
    congr 1
    exact prod_congr rfl fun t _ ↦ dite_eq_left t.isLt
  have hW0 (ω : Ω) : W 0 ω = shtarkovSum (d + 1) n := by simp [hWdef, sum_pureBest]
  have hxm (t : Fin n) (i : Fin (d + 1)) : Measurable fun ω ↦ x ω t i :=
    (hrm t n t.isLt le_rfl i).mono (𝓕.le n) le_rfl
  have hbm : Measurable fun ω ↦ bestMixWealth (x ω) :=
    measurable_bestMixWealth.comp (Measurable.of_eval fun t ↦ Measurable.of_eval (hxm t))
  have hbint : Integrable (fun ω ↦ bestMixWealth (x ω)) Q := by
    refine (hZint.const_mul ((n + d).choose d : ℝ)).mono' hbm.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    have hx := fun t : Fin n ↦ hr0 t ω
    have h := ((universal_portfolio d n).1 (x ω) hx).2.2
    rw [hU, div_le_iff₀ (by exact_mod_cast Nat.choose_pos (Nat.le_add_left _ _)), mul_comm] at h
    rwa [Real.norm_of_nonneg (bestMixWealth_pos hx).le]
  refine ⟨by simpa only [hU] using hmean, hbint,
    hQ.integral_le_of_predictable_superhedge
      (φ := fun t ω ↦ WithLp.toLp 2 fun i ↦ e (t - 1) ω i / S (t - 1) ω i) (hpred e hem) hbint
      (ae_of_all _ fun ω ↦ ?_)⟩
  dsimp only
  rw [htel e W hestep, hW0, add_sub_cancel, hWn]
  exact bestMixWealth_le_sum fun t ↦ (hr0 t ω).1

end MathFinLib
