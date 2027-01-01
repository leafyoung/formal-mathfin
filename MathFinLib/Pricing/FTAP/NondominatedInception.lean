/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.FTAP.NondominatedProductMixture

/-!
# Inception calibration in a two-step market

For a finite book of bounded static quotes, consider the vector of expected net quote payoffs
and the expected claim value under each dynamic pricing law. On each slice calibrating the
preceding quotes, either the next quote is already calibrated or two laws with opposite
deviations can be mixed to calibrate it. Supporting slopes give one shared portfolio at
inception, after which the residual claim is covered by the dynamic duality. The proof needs
neither a closed set of pricing laws nor an optimizer on the dual side.

## Main results

* `Nondominated.exists_inception_position_of_calibrated_bound`: the supporting slope at zero
  for a convex set of deviations and values.
* `Nondominated.exists_inception_book_position_of_calibrated_bound`: if each next quote is
  viable on the previous zero-deviation slice, a finite list of positions supports its bound.
* `Nondominated.twoStep_inception_book_superhedges_iff`: exact two-step superhedging with a
  finite static book under the corresponding prefix viability condition on product pricing laws.
* `Nondominated.twoStep_inception_superhedges_iff`: exact pricing of a bounded terminal claim
  with one bounded static quote given two-sided quote viability (or an already calibrated quote).

## References

* [B. Bouchard and M. Nutz, *Arbitrage and duality in nondominated
  discrete-time models*][BouchardNutz2015], §5.

## Tags

nondominated priors, static option quotes, superhedging, calibration, MSC 91G20, JEL G13
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace

namespace MathFinLib.Nondominated

/-- If a convex set of price-deviation and claim-value pairs is on both sides of zero, or is
entirely at zero, a bound on its zero-deviation slice is supported by a single static position.
No closure or attainment assumption on the set of pairs is required. -/
theorem exists_inception_position_of_calibrated_bound {A : Set (ℝ × ℝ)} (hc : Convex ℝ A)
    (hquote : (∀ p ∈ A, p.1 = 0) ∨ ((∃ p ∈ A, 0 < p.1) ∧ ∃ p ∈ A, p.1 < 0)) {x : ℝ}
    (hx : ∀ p ∈ A, p.1 = 0 → p.2 ≤ x) : ∃ h : ℝ, ∀ p ∈ A, p.2 - h * p.1 ≤ x := by
  rcases hquote with hz | ⟨⟨p₀, hp₀, hp₀pos⟩, ⟨q₀, hq₀, hq₀neg⟩⟩
  · exact ⟨0, fun p hp ↦ by simpa using hx p hp (hz p hp)⟩
  have hslopes (p : ℝ × ℝ) (hp : p ∈ A) (hpos : 0 < p.1)
      (q : ℝ × ℝ) (hq : q ∈ A) (hneg : q.1 < 0) :
      (p.2 - x) / p.1 ≤ (q.2 - x) / q.1 := by
    let d : ℝ := p.1 - q.1
    have hd : 0 < d := sub_pos.2 (hneg.trans hpos)
    have hw : -q.1 / d + p.1 / d = 1 := by
      rw [← add_div, neg_add_eq_sub, div_self hd.ne']
    have hm := hc hp hq (div_nonneg (neg_nonneg.2 hneg.le) hd.le) (div_nonneg hpos.le hd.le) hw
    have hm₀ : ((-q.1 / d) • p + (p.1 / d) • q).1 = 0 := by
      change (-q.1 / d) * p.1 + (p.1 / d) * q.1 = 0
      field_simp [hd.ne']
      <;> ring
    have hv := hx _ hm hm₀
    change (-q.1 / d) * p.2 + (p.1 / d) * q.2 ≤ x at hv
    have hnum : -q.1 * p.2 + p.1 * q.2 ≤ x * d := by
      apply (div_le_iff₀ hd).1
      convert hv using 1 <;> field_simp [hd.ne'] <;> ring
    apply (le_div_iff_of_neg hneg).2
    apply le_of_mul_le_mul_right _ hpos
    calc
      (q.2 - x) * p.1 ≤ (p.2 - x) * q.1 := by dsimp [d] at hnum; nlinarith only [hnum]
      _ = ((p.2 - x) / p.1 * q.1) * p.1 := by field_simp [hpos.ne']
  let B : Set ℝ := (fun p : ℝ × ℝ ↦ (p.2 - x) / p.1) '' {p ∈ A | 0 < p.1}
  have hB : B.Nonempty := ⟨_, p₀, ⟨hp₀, hp₀pos⟩, rfl⟩
  have hub (q : ℝ × ℝ) (hq : q ∈ A) (hneg : q.1 < 0) : ∀ b ∈ B, b ≤ (q.2 - x) / q.1 := by
    rintro _ ⟨p, ⟨hp, hpos⟩, rfl⟩
    exact hslopes p hp hpos q hq hneg
  have hbb : BddAbove B := ⟨_, hub q₀ hq₀ hq₀neg⟩
  refine ⟨sSup B, fun p hp ↦ ?_⟩
  rcases lt_trichotomy p.1 0 with hneg | he | hpos
  · have h := (le_div_iff_of_neg hneg).1 (csSup_le hB (hub p hp hneg))
    linarith only [h]
  · simpa only [he, mul_zero, sub_zero] using hx p hp he
  · have h := (div_le_iff₀ hpos).1 (le_csSup hbb ⟨p, ⟨hp, hpos⟩, rfl⟩)
    linarith only [h]

open scoped BigOperators in
/-- For a finite book, require two-sided viability (or exact calibration) for each quote
on the slice calibrating the preceding quotes. Any upper bound on the fully calibrated
values then has a supporting portfolio. Positions are chosen backwards: choose the tail
while the first deviation is zero, then support the residual with the first position. -/
theorem exists_inception_book_position_of_calibrated_bound {n : ℕ}
    {A : Set ((Fin n → ℝ) × ℝ)} (hc : Convex ℝ A)
    (hquote : ∀ i : Fin n,
      let B := {p ∈ A | ∀ j : Fin n, j < i → p.1 j = 0}
      (∀ p ∈ B, p.1 i = 0) ∨ ((∃ p ∈ B, 0 < p.1 i) ∧ ∃ p ∈ B, p.1 i < 0))
    {x : ℝ} (hx : ∀ p ∈ A, (∀ i, p.1 i = 0) → p.2 ≤ x) :
    ∃ h : Fin n → ℝ, ∀ p ∈ A, p.2 - ∑ i, h i * p.1 i ≤ x := by
  classical
  induction n with
  | zero =>
    refine ⟨Fin.elim0, fun p hp ↦ ?_⟩
    simpa using hx p hp (fun i ↦ Fin.elim0 i)
  | succ n ih =>
    let tail (p : (Fin (n + 1) → ℝ) × ℝ) : (Fin n → ℝ) × ℝ :=
      (fun i ↦ p.1 i.succ, p.2)
    let B := tail '' {p ∈ A | p.1 0 = 0}
    have hB : Convex ℝ B := by
      rintro _ ⟨p, ⟨hp, hp₀⟩, rfl⟩ _ ⟨q, ⟨hq, hq₀⟩, rfl⟩ a b ha hb hab
      refine ⟨a • p + b • q, ⟨hc hp hq ha hb hab, ?_⟩, rfl⟩
      change a * p.1 0 + b * q.1 0 = 0
      simp only [hp₀, hq₀, mul_zero, add_zero]
    have hBquote (i : Fin n) :
        let C := {p ∈ B | ∀ j : Fin n, j < i → p.1 j = 0}
        (∀ p ∈ C, p.1 i = 0) ∨ ((∃ p ∈ C, 0 < p.1 i) ∧ ∃ p ∈ C, p.1 i < 0) := by
      intro C
      have hpull (p : (Fin (n + 1) → ℝ) × ℝ)
          (h₀ : p.1 0 = 0) (ht : ∀ j : Fin n, j < i → (tail p).1 j = 0) :
          ∀ j : Fin (n + 1), j < i.succ → p.1 j = 0 := by
        intro j
        exact Fin.cases (fun _ ↦ h₀) (fun k hk ↦ ht k (Nat.lt_of_succ_lt_succ hk)) j
      have hpush (p : (Fin (n + 1) → ℝ) × ℝ) (hp : p ∈ A)
          (h : ∀ j : Fin (n + 1), j < i.succ → p.1 j = 0) : tail p ∈ C := by
        refine ⟨⟨p, ⟨hp, h 0 (Nat.zero_lt_succ i.val)⟩, rfl⟩, fun j hj ↦ ?_⟩
        exact h j.succ (Nat.succ_lt_succ hj)
      rcases hquote i.succ with hz | ⟨⟨p, ⟨hp, hpz⟩, hpos⟩, ⟨q, ⟨hq, hqz⟩, hneg⟩⟩
      · left
        rintro _ ⟨⟨p, ⟨hp, hp₀⟩, rfl⟩, hpt⟩
        exact hz p ⟨hp, hpull p hp₀ hpt⟩
      · exact Or.inr ⟨⟨tail p, hpush p hp hpz, hpos⟩, ⟨tail q, hpush q hq hqz, hneg⟩⟩
    have hBx : ∀ p ∈ B, (∀ i, p.1 i = 0) → p.2 ≤ x := by
      rintro _ ⟨p, ⟨hp, h₀⟩, rfl⟩ ht
      exact hx p hp (Fin.cases h₀ ht)
    obtain ⟨h, hh⟩ := ih hB hBquote hBx
    let head (p : (Fin (n + 1) → ℝ) × ℝ) : ℝ × ℝ :=
      (p.1 0, p.2 - ∑ i, h i * p.1 i.succ)
    have hhead : Convex ℝ (head '' A) := by
      rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ a b ha hb hab
      refine ⟨a • p + b • q, hc hp hq ha hb hab, Prod.ext rfl ?_⟩
      change (a * p.2 + b * q.2) - (∑ i, h i * (a * p.1 i.succ + b * q.1 i.succ)) =
        a * (p.2 - ∑ i, h i * p.1 i.succ) + b * (q.2 - ∑ i, h i * q.1 i.succ)
      have hsum (r : ℝ) (z : Fin (n + 1) → ℝ) :
          ∑ i, h i * (r * z i.succ) = r * ∑ i, h i * z i.succ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      simp only [mul_add, Finset.sum_add_distrib]
      rw [hsum, hsum]
      ring
    have hheadquote : (∀ p ∈ head '' A, p.1 = 0) ∨
        ((∃ p ∈ head '' A, 0 < p.1) ∧ ∃ p ∈ head '' A, p.1 < 0) := by
      rcases hquote (0 : Fin (n + 1)) with hz | ⟨⟨p, hp, hpos⟩, ⟨q, hq, hneg⟩⟩
      · left
        rintro _ ⟨p, hp, rfl⟩
        exact hz p ⟨hp, fun j hj ↦ (Nat.not_lt_zero j.val hj).elim⟩
      · exact Or.inr ⟨⟨head p, ⟨p, hp.1, rfl⟩, hpos⟩, ⟨head q, ⟨q, hq.1, rfl⟩, hneg⟩⟩
    obtain ⟨k, hk⟩ := exists_inception_position_of_calibrated_bound hhead hheadquote
      (by rintro _ ⟨p, hp, rfl⟩ h₀; exact hh (tail p) ⟨p, ⟨hp, h₀⟩, rfl⟩)
    refine ⟨Fin.cases k h, fun p hp ↦ ?_⟩
    have hv := hk (head p) ⟨p, hp, rfl⟩
    change p.2 - (∑ i, h i * p.1 i.succ) - k * p.1 0 ≤ x at hv
    rw [Fin.sum_univ_succ]
    change p.2 - (k * p.1 0 + ∑ i, h i * p.1 i.succ) ≤ x
    linarith only [hv]

variable {X Ω F G : Type*} [MeasurableSpace X] [MeasurableSpace Ω] [StandardBorelSpace Ω]
  [Nonempty Ω] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasurableSpace F] [BorelSpace F] [MeasurableSpace G] [BorelSpace G]
  {priors : Set (ProbabilityMeasure X)} {𝒟 : Set (X × ProbabilityMeasure Ω)}
  {Y₀ : X → F} {Y₁ : X × Ω → G} {f g : X × Ω → ℝ}

open scoped BigOperators in
/-- Each `g i` is a static instrument's terminal payoff minus its cash quote. Among the
two-step pricing laws that calibrate all earlier quotes, the next quote must have zero
expected net payoff under every such law or admit both signs. Under this condition, cash `x`
and one shared inception portfolio suffice for a two-step superhedge exactly when `x` bounds
the claim's expectations under all product pricing laws that calibrate the entire book. -/
theorem twoStep_inception_book_superhedges_iff {n : ℕ} {g : Fin n → X × Ω → ℝ}
    (hD : IsMeasurableAnalytic 𝒟) (hY₀ : Measurable Y₀) (hY₁ : Measurable Y₁)
    (hf : IsUpperSemianalytic f) (hg : ∀ i, Measurable (g i)) {C : ℝ} {D : Fin n → ℝ}
    (hC : ∀ p, |f p| ≤ C) (hDg : ∀ i p, |g i p| ≤ D i)
    (hne₀ : priors.Nonempty)
    (hdir₀ : DirectedOn (fun P R : ProbabilityMeasure X ↦ (P : Measure X) ≪ (R : Measure X)) priors)
    (hNA₀ : NoArbitrage priors Y₀)
    (hne₁ : ∀ a, ({R | (a, R) ∈ 𝒟} : Set (ProbabilityMeasure Ω)).Nonempty)
    (hdir₁ : ∀ a, DirectedOn (fun P R : ProbabilityMeasure Ω ↦ (P : Measure Ω) ≪ (R : Measure Ω))
      {R | (a, R) ∈ 𝒟})
    (hNA₁ : ∀ a, NoArbitrage {R | (a, R) ∈ 𝒟} (fun ω ↦ Y₁ (a, ω)))
    (hquote : ∀ i : Fin n,
      let B := {Q ∈ twoStepPricingMeasures priors 𝒟 Y₀ Y₁ |
        ∀ j : Fin n, j < i → (∫ p, g j p ∂(Q : Measure (X × Ω))) = 0}
      (∀ Q ∈ B, (∫ p, g i p ∂(Q : Measure (X × Ω))) = 0) ∨
        ((∃ Q ∈ B, 0 < ∫ p, g i p ∂(Q : Measure (X × Ω))) ∧
          ∃ Q ∈ B, (∫ p, g i p ∂(Q : Measure (X × Ω))) < 0)) {x : ℝ} :
    (∃ h : Fin n → ℝ, TwoStepSuperhedges priors 𝒟 Y₀ Y₁ (fun p ↦ f p - ∑ i, h i * g i p) x) ↔
      ∀ Q ∈ twoStepPricingMeasures priors 𝒟 Y₀ Y₁,
        (∀ i, (∫ p, g i p ∂(Q : Measure (X × Ω))) = 0) →
          ∫ p, f p ∂(Q : Measure (X × Ω)) ≤ x := by
  let S := twoStepPricingMeasures priors 𝒟 Y₀ Y₁
  let m (Q : ProbabilityMeasure (X × Ω)) : (Fin n → ℝ) × ℝ :=
    (fun i ↦ ∫ p, g i p ∂(Q : Measure (X × Ω)), ∫ p, f p ∂(Q : Measure (X × Ω)))
  have hIf (Q : ProbabilityMeasure (X × Ω)) : Integrable f (Q : Measure (X × Ω)) :=
    .of_bound (hf.aemeasurable_of_sFinite _).aestronglyMeasurable C
      (ae_of_all _ fun p ↦ by simpa only [Real.norm_eq_abs] using hC p)
  have hIg (Q : ProbabilityMeasure (X × Ω)) (i : Fin n) :
      Integrable (g i) (Q : Measure (X × Ω)) :=
    .of_bound (hg i).aestronglyMeasurable (D i)
      (ae_of_all _ fun p ↦ by simpa only [Real.norm_eq_abs] using hDg i p)
  have hdual (h : Fin n → ℝ) :
      TwoStepSuperhedges priors 𝒟 Y₀ Y₁ (fun p ↦ f p - ∑ i, h i * g i p) x ↔
        ∀ Q ∈ S, (m Q).2 - ∑ i, h i * (m Q).1 i ≤ x := by
    have hm : Measurable (fun p ↦ ∑ i, h i * g i p) :=
      Finset.measurable_sum _ fun i _ ↦ measurable_const.mul (hg i)
    have hfu : IsUpperSemianalytic (fun p ↦ f p - ∑ i, h i * g i p) := by
      simpa only [sub_eq_add_neg, Pi.neg_apply] using hf.add hm.neg.isUpperSemianalytic
    have hbound (p : X × Ω) : |f p - ∑ i, h i * g i p| ≤ C + ∑ i, |h i| * D i := by
      calc
        _ ≤ |f p| + |∑ i, h i * g i p| := by
          simpa only [← sub_eq_add_neg, abs_neg] using abs_add_le (f p) (-(∑ i, h i * g i p))
        _ ≤ _ := add_le_add (hC p) ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ ↦ by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hDg i p) (abs_nonneg (h i))))
    rw [twoStepSuperhedges_iff_forall_integral_le hD hY₀ hY₁ hfu hbound hne₀ hdir₀ hNA₀ hne₁
      hdir₁ hNA₁]
    refine forall_congr' fun Q ↦ imp_congr_right fun _ ↦ ?_
    have hIh (i : Fin n) (_ : i ∈ (Finset.univ : Finset (Fin n))) :
        Integrable (fun p ↦ h i * g i p) (Q : Measure (X × Ω)) := (hIg Q i).const_mul (h i)
    dsimp only [m]
    simp only [integral_sub (hIf Q) (integrable_finsetSum _ hIh), integral_finsetSum _ hIh,
      integral_const_mul]
  constructor
  · rintro ⟨h, hh⟩ Q hQ hz
    change (∀ i, (m Q).1 i = 0) at hz
    simpa only [hz, mul_zero, Finset.sum_const_zero, sub_zero] using (hdual h).1 hh Q hQ
  · intro hx
    have hc : Convex ℝ (m '' S) := by
      rintro _ ⟨P, hP, rfl⟩ _ ⟨Q, hQ, rfl⟩ a b ha hb hab
      have hab' : ENNReal.ofReal a + ENNReal.ofReal b = 1 := by
        rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]
      obtain ⟨R, hR, he⟩ := exists_twoStepPricingMeasures_smul_add hD hdir₀ hne₁ hdir₁ hP hQ hab'
      have hw (k : X × Ω → ℝ) (hPk : Integrable k (P : Measure (X × Ω)))
          (hQk : Integrable k (Q : Measure (X × Ω))) :
          (∫ p, k p ∂(R : Measure (X × Ω))) =
            a * (∫ p, k p ∂(P : Measure (X × Ω))) + b * (∫ p, k p ∂(Q : Measure (X × Ω))) := by
        rw [he, integral_add_measure (hPk.smul_measure ENNReal.ofReal_ne_top)
          (hQk.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
          ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb, smul_eq_mul, smul_eq_mul]
      exact ⟨R, hR, Prod.ext (funext fun i ↦ hw (g i) (hIg P i) (hIg Q i)) (hw f (hIf P) (hIf Q))⟩
    have hstr (i : Fin n) :
        let B := {p ∈ m '' S | ∀ j : Fin n, j < i → p.1 j = 0}
        (∀ p ∈ B, p.1 i = 0) ∨ ((∃ p ∈ B, 0 < p.1 i) ∧ ∃ p ∈ B, p.1 i < 0) := by
      rcases hquote i with hz | ⟨⟨P, ⟨hP, hpast⟩, hp⟩, ⟨Q, ⟨hQ, hqast⟩, hq⟩⟩
      · exact Or.inl (by rintro _ ⟨⟨Q, hQ, rfl⟩, hprev⟩; exact hz Q ⟨hQ, hprev⟩)
      · exact Or.inr ⟨⟨m P, ⟨⟨P, hP, rfl⟩, hpast⟩, hp⟩, ⟨m Q, ⟨⟨Q, hQ, rfl⟩, hqast⟩, hq⟩⟩
    obtain ⟨h, hh⟩ := exists_inception_book_position_of_calibrated_bound hc hstr
      (by rintro _ ⟨Q, hQ, rfl⟩; exact hx Q hQ)
    exact ⟨h, (hdual h).2 fun Q hQ ↦ hh (m Q) ⟨Q, hQ, rfl⟩⟩

/-- `g` is the static instrument's terminal payoff minus its cash quote. Under the dynamic
one-step hypotheses and two-sided viability (or when all dynamic pricing laws already
calibrate `g`), a single inception holding and a predictable dynamic
strategy attain any upper bound on the exactly calibrated claim values. -/
theorem twoStep_inception_superhedges_iff
    (hD : IsMeasurableAnalytic 𝒟) (hY₀ : Measurable Y₀) (hY₁ : Measurable Y₁)
    (hf : IsUpperSemianalytic f) (hg : Measurable g) {C D : ℝ}
    (hC : ∀ p, |f p| ≤ C) (hDg : ∀ p, |g p| ≤ D)
    (hne₀ : priors.Nonempty)
    (hdir₀ : DirectedOn (fun P R : ProbabilityMeasure X ↦ (P : Measure X) ≪ (R : Measure X)) priors)
    (hNA₀ : NoArbitrage priors Y₀)
    (hne₁ : ∀ a, ({R | (a, R) ∈ 𝒟} : Set (ProbabilityMeasure Ω)).Nonempty)
    (hdir₁ : ∀ a, DirectedOn (fun P R : ProbabilityMeasure Ω ↦ (P : Measure Ω) ≪ (R : Measure Ω))
      {R | (a, R) ∈ 𝒟})
    (hNA₁ : ∀ a, NoArbitrage {R | (a, R) ∈ 𝒟} (fun ω ↦ Y₁ (a, ω)))
    (hquote : let S := twoStepPricingMeasures priors 𝒟 Y₀ Y₁
      (∀ Q ∈ S, ∫ p, g p ∂(Q : Measure (X × Ω)) = 0) ∨
        ((∃ Q ∈ S, 0 < ∫ p, g p ∂(Q : Measure (X × Ω))) ∧
          ∃ Q ∈ S, (∫ p, g p ∂(Q : Measure (X × Ω))) < 0)) {x : ℝ} :
    (∃ h : ℝ, TwoStepSuperhedges priors 𝒟 Y₀ Y₁ (fun p ↦ f p - h * g p) x) ↔
      ∀ Q ∈ twoStepPricingMeasures priors 𝒟 Y₀ Y₁,
        (∫ p, g p ∂(Q : Measure (X × Ω))) = 0 → ∫ p, f p ∂(Q : Measure (X × Ω)) ≤ x := by
  have hbook := twoStep_inception_book_superhedges_iff (n := 1) (g := fun _ ↦ g)
    hD hY₀ hY₁ hf (fun _ ↦ hg) (D := fun _ ↦ D) hC (fun _ ↦ hDg)
    hne₀ hdir₀ hNA₀ hne₁ hdir₁ hNA₁ (x := x) (by
      intro i
      have hprev (j : Fin 1) : ¬j < i := by rw [Fin.eq_zero j, Fin.eq_zero i]; exact lt_irrefl _
      rcases hquote with hz | ⟨⟨P, hP, hp⟩, ⟨Q, hQ, hq⟩⟩
      · exact Or.inl fun Q hQ ↦ hz Q hQ.1
      · exact Or.inr ⟨⟨P, ⟨hP, fun j hj ↦ (hprev j hj).elim⟩, hp⟩,
          ⟨Q, ⟨hQ, fun j hj ↦ (hprev j hj).elim⟩, hq⟩⟩)
  constructor
  · rintro ⟨h, hh⟩ Q hQ hz
    exact hbook.mp ⟨fun _ ↦ h, by simpa only [Fin.sum_univ_one] using hh⟩ Q hQ (fun _ ↦ hz)
  · intro hx
    obtain ⟨h, hh⟩ := hbook.mpr (fun Q hQ hz ↦ hx Q hQ (hz 0))
    exact ⟨h 0, by simpa only [Fin.sum_univ_one] using hh⟩

end MathFinLib.Nondominated
