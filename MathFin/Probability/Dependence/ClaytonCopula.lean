/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFin.Probability.Dependence.CopulaFamilies

/-!
# The Clayton copula is a copula

For `θ > 0` the Clayton copula function `claytonCopulaFun θ` of
`Probability/Dependence/CopulaFamilies.lean` is the distribution function of a copula
(McNeil–Frey–Embrechts, Chapter 7, Archimedean copulas; Genest and Mackay, 1986). The copula is
built explicitly. Take two independent uniforms `(x, y)` on `(0, 1)` and set

`t(x, y) = ((y · x^{θ+1})^{−θ/(θ+1)} + 1 − x^{−θ})^{−1/θ}`,

the value at which the conditional distribution function of the second coordinate given the first,

`G(x, w) = x^{−θ−1} (x^{−θ} + w^{−θ} − 1)^{−1−1/θ}`,

equals `y`: `G(x, t(x, y)) = y`. Then `claytonCopula θ`, the law of `![x, t(x, y)]`, has both
margins uniform on `(0, 1)` (`isCopula_claytonCopula`), and its distribution function is
`claytonCopulaFun θ` on the nondegenerate square (`claytonCopula_real_Iic`): the rectangle mass is
the iterated integral `∫₀^u G(x, w) dx`, and `claytonCopulaFun θ · w` is a primitive of `G(·, w)`
with limit `0` at the origin. At a zero coordinate the bare closed form carries the junk value `v`
rather than `0` (`claytonCopulaFun_zero_coord` in `CopulaFamilies.lean`), which is why the
agreement is stated on `(0, 1]²` and not on `[0, 1]²`.

## Main definitions

* `claytonCondInv θ x y`: the inverse of the Clayton conditional distribution function.
* `claytonCopula θ`: the Clayton copula as a measure on `Fin 2 → ℝ`, the law of the pair built
  from two independent uniforms by the inverse conditional map above.

## Main results

* `isCopula_claytonCopula`: `claytonCopula θ` is a copula for `θ > 0`.
* `claytonCopula_real_Iic`: its distribution function agrees with `claytonCopulaFun θ` on
  `(0, 1]²`.
* `exists_isCopula_claytonCopulaFun`: some copula has distribution function `claytonCopulaFun θ`
  on `(0, 1]²`.

## References

* [A. J. McNeil, R. Frey and P. Embrechts, *Quantitative Risk Management: Concepts, Techniques and
  Tools*][McNeilFreyEmbrechts], Chapter 7 (Archimedean copulas)
* [C. Genest and J. Mackay, *The Joy of Copulas*][GenestMackay1986]
* [S. Bagaria, *Fixed Income Derivative Pricing Notes*][BagariaFIDP], §18.4.2

The closed form `claytonCopulaFun` is transcribed in `CopulaFamilies.lean` with its sources; this
file proves the family fact that it is a copula, by a direct construction on the library's objects.
The McNeil–Frey–Embrechts locator is at chapter level: the book was not opened for this module, and
the printed sources checked here are Bagaria §18.4.2 and the library's own transcription.

## Tags

Clayton copula, Archimedean copula, copula family, dependence modelling, MSC 62H05, MSC 91G70
-/

@[expose] public section

namespace MathFin

open MeasureTheory ProbabilityTheory Set Filter Topology

/-! ### The inverse conditional map -/

/-- The inverse of the Clayton conditional distribution function: for `0 < x`, `0 < y ≤ 1` and
`θ > 0`,
`t(x, y) = ((y · x^{θ+1})^{−θ/(θ+1)} + 1 − x^{−θ})^{−1/θ}`
is the unique `s ∈ (0, 1]` with `G(x, s) = y`, where `G(x, w) = x^{−θ−1} (x^{−θ} + w^{−θ} −
1)^{−1−1/θ}` is the conditional distribution function of the second Clayton coordinate given the
first. The law of `![x, t(x, y)]` under two independent uniforms is the Clayton copula
(`claytonCopula`). Values off `(0, 1]²` are junk: the bases of the real powers may be nonpositive
there. -/
noncomputable def claytonCondInv (θ x y : ℝ) : ℝ :=
  ((y * x ^ (θ + 1)) ^ (-θ / (θ + 1)) + 1 - x ^ (-θ)) ^ (-1 / θ)

/-- The Clayton conditional distribution function of the second coordinate given the first:
for `x, w > 0`, `G(x, w) = x^{−θ−1} (x^{−θ} + w^{−θ} − 1)^{−1−1/θ}`. -/
private noncomputable def claytonCondCdf (θ x w : ℝ) : ℝ :=
  x ^ (-θ - 1) * (x ^ (-θ) + w ^ (-θ) - 1) ^ (-1 / θ - 1)

/-- The **Clayton copula** as a measure on `Fin 2 → ℝ`: the law of `![x, t(x, y)]` for two
independent uniforms `(x, y)` on `(0, 1)`, where `t = claytonCondInv θ` is the inverse of the
Clayton conditional distribution function. It is a copula for `θ > 0` (`isCopula_claytonCopula`),
and its distribution function is `claytonCopulaFun θ` on `(0, 1]²` (`claytonCopula_real_Iic`).
For `θ ≤ 0` the inverse conditional map is junk on the square and the law is not a copula. -/
noncomputable def claytonCopula (θ : ℝ) : Measure (Fin 2 → ℝ) :=
  ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))).map
    fun p : ℝ × ℝ ↦ ![p.1, claytonCondInv θ p.1 p.2]

variable {θ : ℝ}

/-! ### Pointwise facts about the conditional functions -/

/-- The base of `claytonCondInv θ x y` is at least `1`: `y ≤ 1` makes the `y`-power at least `1`,
which dominates the `−x^{−θ}` term. -/
private lemma one_le_claytonCondInv_base (hθ : 0 < θ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hy1 : y ≤ 1) : 1 ≤ (y * x ^ (θ + 1)) ^ (-θ / (θ + 1)) + 1 - x ^ (-θ) := by
  have hθ1 : 0 < θ + 1 := by linarith
  have h1 : 1 ≤ y ^ (-θ / (θ + 1)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hy hy1
      (div_nonpos_of_nonpos_of_nonneg (by linarith : -(θ : ℝ) ≤ 0) hθ1.le)
  have h2 : (y * x ^ (θ + 1)) ^ (-θ / (θ + 1)) = y ^ (-θ / (θ + 1)) * x ^ (-θ) := by
    rw [Real.mul_rpow hy.le (by positivity)]
    rw [← Real.rpow_mul hx.le (θ + 1) (-θ / (θ + 1))]
    congr 1
    field_simp
  have h3 : x ^ (-θ) ≤ y ^ (-θ / (θ + 1)) * x ^ (-θ) := by
    calc x ^ (-θ) = 1 * x ^ (-θ) := by ring
      _ ≤ y ^ (-θ / (θ + 1)) * x ^ (-θ) := mul_le_mul_of_nonneg_right h1 (by positivity)
  rw [h2]
  linarith [h3, Real.rpow_pos_of_pos hx (-θ)]

/-- On `(0, 1]²` with `θ > 0` the inverse conditional map lands in `(0, 1]`. -/
private lemma claytonCondInv_mem_Ioc_one (hθ : 0 < θ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hy1 : y ≤ 1) : claytonCondInv θ x y ∈ Ioc (0 : ℝ) 1 := by
  have hq : (-1 / θ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num : (-1 : ℝ) ≤ 0) hθ.le
  have hb : 0 < (y * x ^ (θ + 1)) ^ (-θ / (θ + 1)) + 1 - x ^ (-θ) :=
    lt_of_lt_of_le zero_lt_one (one_le_claytonCondInv_base hθ hx hy hy1)
  have hb1 : 1 ≤ (y * x ^ (θ + 1)) ^ (-θ / (θ + 1)) + 1 - x ^ (-θ) :=
    one_le_claytonCondInv_base hθ hx hy hy1
  have hle : claytonCondInv θ x y ≤ (1 : ℝ) ^ (-1 / θ) :=
    Real.rpow_le_rpow_of_nonpos one_pos hb1 hq
  rw [Real.one_rpow] at hle
  exact ⟨Real.rpow_pos_of_pos hb (-1 / θ), hle⟩

/-- `G(x, w) ≤ 1` for `x > 0` and `0 < w ≤ 1`: the conditional distribution function is one at
`w = 1` and below it otherwise. -/
private lemma claytonCondCdf_le_one (hθ : 0 < θ) {x w : ℝ} (hx : 0 < x) (hw : 0 < w)
    (hw1 : w ≤ 1) : claytonCondCdf θ x w ≤ 1 := by
  have hq : (-1 / θ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num : (-1 : ℝ) ≤ 0) hθ.le
  have h1 : 1 ≤ w ^ (-θ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hw hw1 (by linarith)
  have h2 : 0 < x ^ (-θ) := Real.rpow_pos_of_pos hx (-θ)
  have hmono : (x ^ (-θ) + w ^ (-θ) - 1) ^ (-1 / θ - 1) ≤ (x ^ (-θ)) ^ (-1 / θ - 1) :=
    Real.rpow_le_rpow_of_nonpos h2 (by linarith) (by linarith [hq])
  rw [claytonCondCdf]
  refine le_trans (mul_le_mul_of_nonneg_left hmono (Real.rpow_pos_of_pos hx (-θ - 1)).le) ?_
  rw [← Real.rpow_mul hx.le (-θ) (-1 / θ - 1), show (-θ) * (-1 / θ - 1) = 1 + θ from by
    field_simp; ring]
  rw [← Real.rpow_add hx (-θ - 1) (1 + θ), show -θ - 1 + (1 + θ) = 0 from by ring,
    Real.rpow_zero]

/-- `G(x, ·)` is increasing on `(0, 1]`: `claytonCondCdf θ x a ≤ claytonCondCdf θ x b` for
`0 < a ≤ b ≤ 1`. -/
private lemma claytonCondCdf_le_claytonCondCdf (hθ : 0 < θ) {x a b : ℝ} (hx : 0 < x) (ha : 0 < a)
    (ha1 : a ≤ 1) (hb : 0 < b) (hb1 : b ≤ 1) (hab : a ≤ b) :
    claytonCondCdf θ x a ≤ claytonCondCdf θ x b := by
  have hq : (-1 / θ - 1) < 0 :=
    by linarith [div_nonpos_of_nonpos_of_nonneg (by norm_num : (-1 : ℝ) ≤ 0) hθ.le]
  have h1a : 1 ≤ a ^ (-θ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos ha ha1 (by linarith : -(θ : ℝ) ≤ 0)
  have h1b : 1 ≤ b ^ (-θ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hb hb1 (by linarith : -(θ : ℝ) ≤ 0)
  have hposA : 0 < x ^ (-θ) + a ^ (-θ) - 1 := by
    linarith [h1a, Real.rpow_pos_of_pos hx (-θ)]
  have hposB : 0 < x ^ (-θ) + b ^ (-θ) - 1 := by
    linarith [h1b, Real.rpow_pos_of_pos hx (-θ)]
  have hba : x ^ (-θ) + b ^ (-θ) - 1 ≤ x ^ (-θ) + a ^ (-θ) - 1 := by
    linarith [(Real.rpow_le_rpow_iff_of_neg hb ha (by linarith : -(θ : ℝ) < 0)).2 hab]
  rw [claytonCondCdf, claytonCondCdf]
  exact mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_iff_of_neg hposA hposB hq).2 hba)
    (Real.rpow_pos_of_pos hx (-θ - 1)).le

/-- `G(x, ·)` is strictly increasing on `(0, 1]`: `claytonCondCdf θ x a < claytonCondCdf θ x b`
for `0 < a < b ≤ 1`. -/
private lemma claytonCondCdf_lt_claytonCondCdf (hθ : 0 < θ) {x a b : ℝ} (hx : 0 < x) (ha : 0 < a)
    (ha1 : a ≤ 1) (hb : 0 < b) (hb1 : b ≤ 1) (hab : a < b) :
    claytonCondCdf θ x a < claytonCondCdf θ x b := by
  have hq : (-1 / θ - 1) < 0 :=
    by linarith [div_nonpos_of_nonpos_of_nonneg (by norm_num : (-1 : ℝ) ≤ 0) hθ.le]
  have h1a : 1 ≤ a ^ (-θ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos ha ha1 (by linarith : -(θ : ℝ) ≤ 0)
  have h1b : 1 ≤ b ^ (-θ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hb hb1 (by linarith : -(θ : ℝ) ≤ 0)
  have hposA : 0 < x ^ (-θ) + a ^ (-θ) - 1 := by
    linarith [h1a, Real.rpow_pos_of_pos hx (-θ)]
  have hposB : 0 < x ^ (-θ) + b ^ (-θ) - 1 := by
    linarith [h1b, Real.rpow_pos_of_pos hx (-θ)]
  have hba : x ^ (-θ) + b ^ (-θ) - 1 < x ^ (-θ) + a ^ (-θ) - 1 := by
    linarith [(Real.rpow_lt_rpow_iff_of_neg hb ha (by linarith : -(θ : ℝ) < 0)).2 hab]
  rw [claytonCondCdf, claytonCondCdf]
  exact mul_lt_mul_of_pos_left ((Real.rpow_lt_rpow_iff_of_neg hposA hposB hq).2 hba)
    (Real.rpow_pos_of_pos hx (-θ - 1))

/-- The inverse conditional map inverts the conditional distribution function: for `0 < x`,
`0 < y ≤ 1`, `G(x, t(x, y)) = y`. -/
private lemma claytonCondCdf_claytonCondInv (hθ : 0 < θ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hy1 : y ≤ 1) : claytonCondCdf θ x (claytonCondInv θ x y) = y := by
  have hθ1 : 0 < θ + 1 := by linarith
  set s : ℝ := claytonCondInv θ x y with hs_def
  have hb : 1 ≤ (y * x ^ (θ + 1)) ^ (-θ / (θ + 1)) + 1 - x ^ (-θ) :=
    one_le_claytonCondInv_base hθ hx hy hy1
  have hs0 : 0 ≤ s := (claytonCondInv_mem_Ioc_one hθ hx hy hy1).1.le
  have hsθ : s ^ (-θ) = (y * x ^ (θ + 1)) ^ (-θ / (θ + 1)) + 1 - x ^ (-θ) := by
    rw [hs_def]
    unfold claytonCondInv
    rw [← Real.rpow_mul (le_trans zero_le_one hb) (-1 / θ) (-θ),
      show (-1 / θ) * (-θ) = 1 by field_simp, Real.rpow_one]
  have hxθ : 0 < x ^ (-θ) := Real.rpow_pos_of_pos hx (-θ)
  have hbase : 0 < (y * x ^ (θ + 1)) ^ (-θ / (θ + 1)) := by linarith
  rw [claytonCondCdf, hsθ, show x ^ (-θ) + ((y * x ^ (θ + 1)) ^ (-θ / (θ + 1)) + 1 - x ^ (-θ)) - 1
      = (y * x ^ (θ + 1)) ^ (-θ / (θ + 1)) by linarith]
  rw [← Real.rpow_mul (by positivity : 0 ≤ y * x ^ (θ + 1)) (-θ / (θ + 1)) (-1 / θ - 1),
    show (-θ / (θ + 1)) * (-1 / θ - 1) = 1 by field_simp; ring, Real.rpow_one]
  rw [show x ^ (-θ - 1) * (y * x ^ (θ + 1)) = y * (x ^ (-θ - 1) * x ^ (θ + 1)) from by ring,
    ← Real.rpow_add hx (-θ - 1) (θ + 1), show -θ - 1 + (θ + 1) = 0 from by ring,
    Real.rpow_zero, mul_one]

/-- The inverse conditional map respects the conditional distribution function:
`t(x, y) ≤ w ↔ y ≤ G(x, w)` for `0 < x`, `0 < y ≤ 1`, `0 < w ≤ 1`. -/
private lemma claytonCondInv_le_iff (hθ : 0 < θ) {x y w : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hy1 : y ≤ 1) (hw : 0 < w) (hw1 : w ≤ 1) :
    claytonCondInv θ x y ≤ w ↔ y ≤ claytonCondCdf θ x w := by
  have hcond : claytonCondCdf θ x (claytonCondInv θ x y) = y :=
    claytonCondCdf_claytonCondInv hθ hx hy hy1
  have hmem := claytonCondInv_mem_Ioc_one hθ hx hy hy1
  constructor
  · intro hle
    rcases lt_or_eq_of_le hle with hlt | rfl
    · calc y = claytonCondCdf θ x (claytonCondInv θ x y) := hcond.symm
        _ ≤ claytonCondCdf θ x w :=
            claytonCondCdf_le_claytonCondCdf hθ hx hmem.1 hmem.2 hw hw1 hle
    · linarith [hcond]
  · intro hle
    by_contra hcon
    have hcon' : w < claytonCondInv θ x y := not_le.1 hcon
    have hgt := claytonCondCdf_lt_claytonCondCdf hθ hx hw hw1 hmem.1 hmem.2 hcon'
    linarith [hcond ▸ hgt]

/-! ### The conditional function as a derivative, and its zero limit -/

/-- `G(·, w)` is continuous away from the origin. -/
private lemma continuousOn_claytonCondCdf_fst (hθ : 0 < θ) {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    ContinuousOn (fun x ↦ claytonCondCdf θ x w) (Ioi (0 : ℝ)) := by
  have h1w : 1 ≤ w ^ (-θ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hw hw1
    (by linarith : -(θ : ℝ) ≤ 0)
  have hpow : ContinuousOn (fun x ↦ x ^ (-θ - 1)) (Ioi (0 : ℝ)) :=
    continuousOn_id.rpow_const fun x hx ↦ Or.inl (ne_of_gt hx)
  have hs : ContinuousOn (fun x ↦ x ^ (-θ) + w ^ (-θ) - 1) (Ioi (0 : ℝ)) := by
    refine ContinuousOn.add (continuousOn_id.rpow_const fun x hx ↦ Or.inl (ne_of_gt hx))
      continuousOn_const |>.sub continuousOn_const
  refine hpow.mul (hs.rpow_const fun x hx ↦ Or.inl ?_)
  have hx : 0 < x := hx
  have h2x : 0 < x ^ (-θ) + w ^ (-θ) - 1 := by
    have h3 : 0 < x ^ (-θ) := Real.rpow_pos_of_pos hx (-θ)
    linarith
  exact ne_of_gt h2x

/-- For fixed `w ∈ (0, 1]`, `claytonCopulaFun θ · w` has derivative `G(·, w)`: it is a primitive
of the conditional distribution function. -/
private lemma hasDerivAt_claytonCopulaFun_snd (hθ : 0 < θ) {w x : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hx : 0 < x) : HasDerivAt (fun z ↦ claytonCopulaFun θ z w) (claytonCondCdf θ x w) x := by
  set s : ℝ → ℝ := fun z ↦ z ^ (-θ) + w ^ (-θ) - 1 with hs_def
  have h1w : 1 ≤ w ^ (-θ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hw hw1 (by linarith : -(θ : ℝ) ≤ 0)
  have hsx : 0 < s x := by
    have h2 : 0 < x ^ (-θ) := Real.rpow_pos_of_pos hx (-θ)
    simp only [hs_def]
    linarith
  have hS : HasDerivAt s (-θ * x ^ (-θ - 1)) x := by
    have h := Real.hasDerivAt_rpow_const (p := -θ) (Or.inl hx.ne')
    simpa [hs_def] using (h.add (hasDerivAt_const x (w ^ (-θ)))).sub_const 1
  have houter := Real.hasDerivAt_rpow_const (p := -1 / θ) (Or.inl (ne_of_gt hsx))
  have hval : (-1 / θ * (s x) ^ (-1 / θ - 1)) * (-θ * x ^ (-θ - 1))
      = x ^ (-θ - 1) * (s x) ^ (-1 / θ - 1) := by
    field_simp
  rw [show (fun z ↦ claytonCopulaFun θ z w) = fun z ↦ (s z) ^ (-1 / θ) from rfl,
    show claytonCondCdf θ x w = x ^ (-θ - 1) * (s x) ^ (-1 / θ - 1) from rfl, ← hval]
  exact houter.comp x hS

/-- For fixed `w ∈ (0, 1]` the primitive `claytonCopulaFun θ · w` tends to `0` at the origin. -/
private lemma tendsto_claytonCopulaFun_snd_zero (hθ : 0 < θ) {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    Tendsto (fun z ↦ claytonCopulaFun θ z w) (𝓝[>] 0) (𝓝 0) := by
  have hpow : Tendsto (fun z : ℝ ↦ z ^ (-θ)) (𝓝[>] 0) atTop :=
    tendsto_rpow_neg_nhdsGT_zero (by linarith)
  have h1w : 1 ≤ w ^ (-θ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hw hw1 (by linarith : -(θ : ℝ) ≤ 0)
  have hmono : Tendsto (fun z ↦ z ^ (-θ) + w ^ (-θ) - 1) (𝓝[>] 0) atTop :=
    tendsto_atTop_mono (fun z ↦ by linarith) hpow
  have hcomp : Tendsto (fun z ↦ (z ^ (-θ) + w ^ (-θ) - 1) ^ (-(1 / θ))) (𝓝[>] 0) (𝓝 0) :=
    (tendsto_rpow_neg_atTop (div_pos zero_lt_one hθ)).comp hmono
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z _
  simp only [claytonCopulaFun, neg_div]

/-- The rectangle mass of the conditional function over `(0, u]` is the primitive evaluated at the
endpoint: `∫₀^u G(x, w) dx = C_θ(u, w)`. -/
private lemma intervalIntegral_claytonCondCdf (hθ : 0 < θ) {u w : ℝ} (hu : 0 < u) (hw : 0 < w)
    (hw1 : w ≤ 1) : ∫ x in (0 : ℝ)..u, claytonCondCdf θ x w = claytonCopulaFun θ u w := by
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) u, HasDerivAt (fun z ↦ claytonCopulaFun θ z w)
      (claytonCondCdf θ x w) x := fun x hx ↦ hasDerivAt_claytonCopulaFun_snd hθ hw hw1 hx.1
  have hcont := continuousOn_claytonCondCdf_fst hθ hw hw1
  have hint : IntervalIntegrable (fun x ↦ claytonCondCdf θ x w) volume (0 : ℝ) u := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hu.le]
    have hmeas : AEStronglyMeasurable (fun x ↦ claytonCondCdf θ x w)
        (volume.restrict (Ioc (0 : ℝ) u)) :=
      ((hcont.mono Ioc_subset_Ioi_self).aemeasurable measurableSet_Ioc).aestronglyMeasurable
    refine IntegrableOn.of_bound (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top) hmeas 1 ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with x hx
    have hx : 0 < x := hx.1
    have hle := claytonCondCdf_le_one hθ hx hw hw1
    have h1w : 1 ≤ w ^ (-θ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hw hw1
      (by linarith : -(θ : ℝ) ≤ 0)
    have hpos : 0 ≤ claytonCondCdf θ x w := by
      unfold claytonCondCdf
      exact mul_nonneg (Real.rpow_pos_of_pos hx (-θ - 1)).le
        (Real.rpow_pos_of_pos
          (by linarith [Real.rpow_pos_of_pos hx (-θ), h1w]) (-1 / θ - 1)).le
    rw [Real.norm_eq_abs, abs_of_nonneg hpos]
    exact hle
  have hb : Tendsto (fun z ↦ claytonCopulaFun θ z w) (𝓝[<] u) (𝓝 (claytonCopulaFun θ u w)) := by
    have h1w : 1 ≤ w ^ (-θ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hw hw1
      (by linarith : -(θ : ℝ) ≤ 0)
    have hne : (u ^ (-θ) + w ^ (-θ) - 1) ≠ 0 := by
      have h3 : 0 < u ^ (-θ) + w ^ (-θ) - 1 := by
        linarith [Real.rpow_pos_of_pos hu (-θ), h1w]
      exact ne_of_gt h3
    have h1 : ContinuousAt (fun z ↦ z ^ (-θ)) u :=
      Real.continuousAt_rpow_const u (-θ) (Or.inl hu.ne')
    have h2 : Tendsto (fun z ↦ z ^ (-θ) + w ^ (-θ) - 1) (𝓝[<] u)
        (𝓝 (u ^ (-θ) + w ^ (-θ) - 1)) :=
      (by
        have h2' : Tendsto (fun z ↦ z ^ (-θ) + w ^ (-θ) - 1) (𝓝 u)
            (𝓝 (u ^ (-θ) + w ^ (-θ) - 1)) := by
          simpa using (h1.add continuousAt_const).tendsto.sub_const 1
        exact h2'.mono_left (nhdsWithin_le_nhds (s := Iio u)))
    exact (Real.continuousAt_rpow_const (u ^ (-θ) + w ^ (-θ) - 1) (-1 / θ)
      (Or.inl hne)).tendsto.comp h2
  have hres := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hu hderiv hint
    (tendsto_claytonCopulaFun_snd_zero hθ hw hw1) hb
  rwa [sub_zero] at hres

end MathFin
