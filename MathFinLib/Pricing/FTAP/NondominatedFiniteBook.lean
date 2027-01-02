/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.FTAP.NondominatedFiniteHorizon
public import MathFinLib.Pricing.FTAP.NondominatedInception

/-!
# Static quotes at inception in a nondominated market

A finite book of static instruments is traded once, at the first date, and the underlying is traded
at every date. Each instrument is given by its terminal payoff net of its quote, a bounded Borel
function of the path. Under no arbitrage of this semistatic market, a capital is enough to
superhedge a bounded upper semianalytic claim exactly when it bounds the claim's expectations under
the pricing laws which give every quoted net payoff mean zero. Such laws exist, and the least
capital is attained by a hedge. The supremum over laws is not claimed to be attained. The laws
allowed at each history are directed under absolute continuity, and the pricing laws are those of
product form.

The quotes are added one at a time. No viability of the quotes under the pricing laws is assumed:
if all pricing laws calibrating the earlier quotes put the next net payoff on one side of zero, the
duality for the earlier quotes and no arbitrage show that they all give it mean zero.

## Main definitions

* `Nondominated.NoSemistaticArbitrage`: no arbitrage with one static position and a predictable
  strategy.
* `Nondominated.calibratedPricing`: the pricing laws which price every quote.

## Main results

* `Nondominated.exists_productPricing_smul_add`: pricing laws are closed under mixtures.
* `Nondominated.semistatic_superhedges_iff_forall_integral_le`: the duality with a finite book.
* `Nondominated.calibratedPricing_nonempty`: some pricing law prices all the quotes.
* `Nondominated.isLeast_semistatic_capital`: the least capital is the supremum of the expectations
  under calibrated pricing laws, and it is attained by a hedge.

## References

* [B. Bouchard and M. Nutz, *Arbitrage and duality in nondominated
  discrete-time models*][BouchardNutz2015], Theorem 5.1.

## Tags

nondominated priors, static options, superhedging duality, calibration, MSC 91G20, JEL G13
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace

namespace MathFinLib.Nondominated

variable {Ω F : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {𝒟 : ∀ t, Set ((Fin t → Ω) × ProbabilityMeasure Ω)} {Y : ∀ t, (Fin t → Ω) × Ω → F}

/-- A mixture of pricing laws over `n` dates is a pricing law over `n` dates. -/
theorem exists_productPricing_smul_add
    (hD : ∀ t, IsMeasurableAnalytic (𝒟 t))
    (hne : ∀ t a, ({R | (a, R) ∈ 𝒟 t} : Set (ProbabilityMeasure Ω)).Nonempty)
    (hdir : ∀ t a, DirectedOn (fun P R : ProbabilityMeasure Ω ↦ (P : Measure Ω) ≪ (R : Measure Ω))
      {R | (a, R) ∈ 𝒟 t})
    {n : ℕ} {S₁ S₂ : ProbabilityMeasure (Fin n → Ω)} (hS₁ : S₁ ∈ productPricing 𝒟 Y n)
    (hS₂ : S₂ ∈ productPricing 𝒟 Y n) {a b : ℝ≥0∞} (hab : a + b = 1) :
    ∃ S ∈ productPricing 𝒟 Y n,
      (S : Measure (Fin n → Ω)) =
        a • (S₁ : Measure (Fin n → Ω)) + b • (S₂ : Measure (Fin n → Ω)) := by
  induction n with
  | zero =>
    exact ⟨⟨_, Measure.isProbabilityMeasure_smul_add (μ := (S₁ : Measure (Fin 0 → Ω))) (ν := S₂)
      hab⟩, mem_univ _, rfl⟩
  | succ n ih =>
    obtain ⟨T₁, hT₁, rfl⟩ := hS₁
    obtain ⟨T₂, hT₂, rfl⟩ := hS₂
    obtain ⟨T, hT, he⟩ := exists_extendPricing_smul_add (hD n) (hne n) (hdir n) hab
      (fun _ h₁ _ h₂ ↦ ih h₁ h₂) (fun _ hQ ↦ exists_prior_of_mem_productPricing hQ) hT₁ hT₂
    refine ⟨T.map (snocEquiv Ω n), ⟨T, hT, rfl⟩, ?_⟩
    change (T : Measure _).map (snocEquiv Ω n) =
      a • (T₁ : Measure _).map (snocEquiv Ω n) + b • (T₂ : Measure _).map (snocEquiv Ω n)
    rw [he, Measure.map_add _ _ (snocEquiv Ω n).measurable, Measure.map_smul, Measure.map_smul]
    all_goals exact (snocEquiv Ω n).measurable.aemeasurable

/-! ### The quote book -/

variable {ι : Type*} [Fintype ι] [MeasurableSpace F]

/-- No arbitrage over `n` dates with static net payoffs `g`: one static position and a predictable
strategy with nonnegative total gain under every prior have no gain under any prior. -/
def NoSemistaticArbitrage (𝒟 : ∀ t, Set ((Fin t → Ω) × ProbabilityMeasure Ω))
    (Y : ∀ t, (Fin t → Ω) × Ω → F) (n : ℕ) (g : ι → (Fin n → Ω) → ℝ) : Prop :=
  ∀ h : ι → ℝ, ∀ H : ∀ t, (Fin t → Ω) → F,
    (∀ t, Measurable[universalCompletion (Fin t → Ω)] (H t)) →
    (∀ P ∈ productPriors 𝒟 n, ∀ᵐ ω ∂(P : Measure (Fin n → Ω)),
      0 ≤ gain Y H n ω + ∑ i, h i * g i ω) →
    ∀ P ∈ productPriors 𝒟 n, ∀ᵐ ω ∂(P : Measure (Fin n → Ω)),
      gain Y H n ω + ∑ i, h i * g i ω = 0

/-- The pricing laws which give every quoted net payoff mean zero. -/
def calibratedPricing (𝒟 : ∀ t, Set ((Fin t → Ω) × ProbabilityMeasure Ω))
    (Y : ∀ t, (Fin t → Ω) × Ω → F) (n : ℕ) (g : ι → (Fin n → Ω) → ℝ) :
    Set (ProbabilityMeasure (Fin n → Ω)) :=
  {S | S ∈ productPricing 𝒟 Y n ∧ ∀ i, ∫ ω, g i ω ∂(S : Measure (Fin n → Ω)) = 0}

omit [StandardBorelSpace Ω] [Nonempty Ω] in
/-- No semistatic arbitrage includes no arbitrage in the underlying alone. -/
theorem NoSemistaticArbitrage.noDynamicArbitrage {n : ℕ} {g : ι → (Fin n → Ω) → ℝ}
    (h : NoSemistaticArbitrage 𝒟 Y n g) : NoDynamicArbitrage 𝒟 Y n := by
  intro H hH hpos P hP
  have h0 := h 0 H hH (fun Q hQ ↦ by
    simpa only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] using hpos Q hQ) P hP
  simpa only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] using h0

variable [FiniteDimensional ℝ F] [BorelSpace F]

/-- The duality with a book, when each next quote is already priced or has both signs on the laws
pricing the earlier ones. -/
private theorem duality_of_viable
    (hD : ∀ t, IsMeasurableAnalytic (𝒟 t)) (hY : ∀ t, Measurable (Y t))
    (hne : ∀ t a, ({R | (a, R) ∈ 𝒟 t} : Set (ProbabilityMeasure Ω)).Nonempty)
    (hdir : ∀ t a, DirectedOn (fun P R : ProbabilityMeasure Ω ↦ (P : Measure Ω) ≪ (R : Measure Ω))
      {R | (a, R) ∈ 𝒟 t})
    {n e : ℕ} (hNA : NoDynamicArbitrage 𝒟 Y n) {g : Fin e → (Fin n → Ω) → ℝ}
    (hg : ∀ i, Measurable (g i)) {D : Fin e → ℝ} (hDg : ∀ i ω, |g i ω| ≤ D i)
    (hquote : ∀ i : Fin e,
      let B := {Q ∈ productPricing 𝒟 Y n |
        ∀ j : Fin e, j < i → (∫ ω, g j ω ∂(Q : Measure (Fin n → Ω))) = 0}
      (∀ Q ∈ B, (∫ ω, g i ω ∂(Q : Measure (Fin n → Ω))) = 0) ∨
        ((∃ Q ∈ B, 0 < ∫ ω, g i ω ∂(Q : Measure (Fin n → Ω))) ∧
          ∃ Q ∈ B, (∫ ω, g i ω ∂(Q : Measure (Fin n → Ω))) < 0))
    {f : (Fin n → Ω) → ℝ} (hf : IsUpperSemianalytic f) {C : ℝ} (hC : ∀ ω, |f ω| ≤ C) {x : ℝ} :
    (∃ h : Fin e → ℝ, PathSuperhedges 𝒟 Y n (fun ω ↦ f ω - ∑ i, h i * g i ω) x) ↔
      ∀ S ∈ calibratedPricing 𝒟 Y n g, ∫ ω, f ω ∂(S : Measure (Fin n → Ω)) ≤ x := by
  let m (Q : ProbabilityMeasure (Fin n → Ω)) : (Fin e → ℝ) × ℝ :=
    (fun i ↦ ∫ ω, g i ω ∂(Q : Measure (Fin n → Ω)), ∫ ω, f ω ∂(Q : Measure (Fin n → Ω)))
  have hIf (Q : ProbabilityMeasure (Fin n → Ω)) : Integrable f (Q : Measure (Fin n → Ω)) :=
    hf.integrable_of_abs_le hC _
  have hIg (Q : ProbabilityMeasure (Fin n → Ω)) (i : Fin e) :
      Integrable (g i) (Q : Measure (Fin n → Ω)) :=
    (hg i).isUpperSemianalytic.integrable_of_abs_le (hDg i) _
  have hdual (h : Fin e → ℝ) :
      PathSuperhedges 𝒟 Y n (fun ω ↦ f ω - ∑ i, h i * g i ω) x ↔
        ∀ Q ∈ productPricing 𝒟 Y n, (m Q).2 - ∑ i, h i * (m Q).1 i ≤ x := by
    have hm : Measurable (fun ω ↦ ∑ i, h i * g i ω) :=
      Finset.measurable_sum _ fun i _ ↦ measurable_const.mul (hg i)
    have hfu : IsUpperSemianalytic (fun ω ↦ f ω - ∑ i, h i * g i ω) := by
      simpa only [sub_eq_add_neg, Pi.neg_apply] using hf.add hm.neg.isUpperSemianalytic
    have hbound (ω : Fin n → Ω) : |f ω - ∑ i, h i * g i ω| ≤ C + ∑ i, |h i| * D i := by
      calc
        _ ≤ |f ω| + |∑ i, h i * g i ω| := by
          simpa only [← sub_eq_add_neg, abs_neg] using abs_add_le (f ω) (-(∑ i, h i * g i ω))
        _ ≤ _ := add_le_add (hC ω) ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ ↦ by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hDg i ω) (abs_nonneg (h i))))
    rw [pathSuperhedges_iff_forall_integral_le hD hY hne hdir hNA hfu hbound]
    refine forall_congr' fun Q ↦ imp_congr_right fun _ ↦ ?_
    have hIh (i : Fin e) (_ : i ∈ (Finset.univ : Finset (Fin e))) :
        Integrable (fun ω ↦ h i * g i ω) (Q : Measure (Fin n → Ω)) := (hIg Q i).const_mul (h i)
    dsimp only [m]
    simp only [integral_sub (hIf Q) (integrable_finsetSum _ hIh), integral_finsetSum _ hIh,
      integral_const_mul]
  constructor
  · rintro ⟨h, hh⟩ Q ⟨hQ, hz⟩
    have := (hdual h).1 hh Q hQ
    simpa only [m, hz, mul_zero, Finset.sum_const_zero, sub_zero] using this
  · intro hx
    have hc : Convex ℝ (m '' productPricing 𝒟 Y n) := by
      rintro _ ⟨P, hP, rfl⟩ _ ⟨Q, hQ, rfl⟩ a b ha hb hab
      have hab' : ENNReal.ofReal a + ENNReal.ofReal b = 1 := by
        rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]
      obtain ⟨R, hR, he⟩ := exists_productPricing_smul_add hD hne hdir hP hQ hab'
      have hw (k : (Fin n → Ω) → ℝ) (hPk : Integrable k (P : Measure (Fin n → Ω)))
          (hQk : Integrable k (Q : Measure (Fin n → Ω))) :
          (∫ ω, k ω ∂(R : Measure (Fin n → Ω))) =
            a * (∫ ω, k ω ∂(P : Measure (Fin n → Ω))) +
              b * (∫ ω, k ω ∂(Q : Measure (Fin n → Ω))) := by
        rw [he, integral_add_measure (hPk.smul_measure ENNReal.ofReal_ne_top)
          (hQk.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
          ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb, smul_eq_mul, smul_eq_mul]
      exact ⟨R, hR, Prod.ext (funext fun i ↦ hw (g i) (hIg P i) (hIg Q i)) (hw f (hIf P) (hIf Q))⟩
    have hstr (i : Fin e) :
        let B := {p ∈ m '' productPricing 𝒟 Y n | ∀ j : Fin e, j < i → p.1 j = 0}
        (∀ p ∈ B, p.1 i = 0) ∨ ((∃ p ∈ B, 0 < p.1 i) ∧ ∃ p ∈ B, p.1 i < 0) := by
      rcases hquote i with hz | ⟨⟨P, ⟨hP, hpast⟩, hp⟩, ⟨Q, ⟨hQ, hqast⟩, hq⟩⟩
      · exact Or.inl (by rintro _ ⟨⟨Q, hQ, rfl⟩, hprev⟩; exact hz Q ⟨hQ, hprev⟩)
      · exact Or.inr ⟨⟨m P, ⟨⟨P, hP, rfl⟩, hpast⟩, hp⟩, ⟨m Q, ⟨⟨Q, hQ, rfl⟩, hqast⟩, hq⟩⟩
    obtain ⟨h, hh⟩ := exists_inception_book_position_of_calibrated_bound hc hstr
      (by rintro _ ⟨Q, hQ, rfl⟩ hz; exact hx Q ⟨hQ, hz⟩)
    exact ⟨h, (hdual h).2 fun Q hQ ↦ hh (m Q) ⟨Q, hQ, rfl⟩⟩

/-- No semistatic arbitrage makes each quote priced by all the laws which price the earlier ones,
or puts both signs among them. -/
private theorem viable_of_noSemistaticArbitrage
    (hD : ∀ t, IsMeasurableAnalytic (𝒟 t)) (hY : ∀ t, Measurable (Y t))
    (hne : ∀ t a, ({R | (a, R) ∈ 𝒟 t} : Set (ProbabilityMeasure Ω)).Nonempty)
    (hdir : ∀ t a, DirectedOn (fun P R : ProbabilityMeasure Ω ↦ (P : Measure Ω) ≪ (R : Measure Ω))
      {R | (a, R) ∈ 𝒟 t})
    {n e : ℕ} {g : Fin e → (Fin n → Ω) → ℝ} (hNA : NoSemistaticArbitrage 𝒟 Y n g)
    (hg : ∀ i, Measurable (g i)) {D : Fin e → ℝ} (hDg : ∀ i ω, |g i ω| ≤ D i) (i : Fin e) :
    let B := {Q ∈ productPricing 𝒟 Y n |
      ∀ j : Fin e, j < i → (∫ ω, g j ω ∂(Q : Measure (Fin n → Ω))) = 0}
    (∀ Q ∈ B, (∫ ω, g i ω ∂(Q : Measure (Fin n → Ω))) = 0) ∨
      ((∃ Q ∈ B, 0 < ∫ ω, g i ω ∂(Q : Measure (Fin n → Ω))) ∧
        ∃ Q ∈ B, (∫ ω, g i ω ∂(Q : Measure (Fin n → Ω))) < 0) := by
  classical
  induction hk : i.val using Nat.strong_induction_on generalizing i with
  | ind k ih =>
    intro B
    by_contra hcon
    rw [not_or] at hcon
    obtain ⟨hzero, hsign⟩ := hcon
    have hσ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
        ∀ Q ∈ B, 0 ≤ σ * ∫ ω, g i ω ∂(Q : Measure (Fin n → Ω)) := by
      by_cases hpos : ∃ Q ∈ B, 0 < ∫ ω, g i ω ∂(Q : Measure (Fin n → Ω))
      · refine ⟨1, Or.inl rfl, fun Q hQ ↦ ?_⟩
        rw [one_mul]
        exact le_of_not_gt fun h ↦ hsign ⟨hpos, Q, hQ, h⟩
      · refine ⟨-1, Or.inr rfl, fun Q hQ ↦ ?_⟩
        rw [neg_one_mul, neg_nonneg]
        exact le_of_not_gt fun h ↦ hpos ⟨Q, hQ, h⟩
    obtain ⟨σ, hσ, hside⟩ := hσ
    have hσ1 : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
    have hσ0 : σ ≠ 0 := abs_ne_zero.1 (hσ1 ▸ one_ne_zero)
    let c (j : Fin i.val) : Fin e := Fin.castLE i.isLt.le j
    have hDNA : NoDynamicArbitrage 𝒟 Y n := hNA.noDynamicArbitrage
    have hB (Q : ProbabilityMeasure (Fin n → Ω))
        (hQ : Q ∈ calibratedPricing 𝒟 Y n (fun j ↦ g (c j))) : Q ∈ B :=
      ⟨hQ.1, fun j hj ↦ hQ.2 ⟨j.val, hj⟩⟩
    have hfm : Measurable (fun ω ↦ -σ * g i ω) := measurable_const.mul (hg i)
    have hfC (ω : Fin n → Ω) : |-σ * g i ω| ≤ D i := by
      rw [abs_mul, abs_neg, hσ1, one_mul]
      exact hDg i ω
    have hprev := duality_of_viable hD hY hne hdir hDNA (g := fun j ↦ g (c j)) (fun j ↦ hg _)
      (D := fun j ↦ D (c j)) (fun j ↦ hDg _) (fun j ↦ by
        have h := ih j.val (hk ▸ j.isLt) (c j) rfl
        intro B'
        have hB' : B' = {Q ∈ productPricing 𝒟 Y n |
            ∀ l : Fin e, l < c j → (∫ ω, g l ω ∂(Q : Measure (Fin n → Ω))) = 0} := by
          ext Q
          refine and_congr_right fun _ ↦ ⟨fun hQ l hl ↦ ?_, fun hQ l hl ↦ hQ (c l) hl⟩
          have hlj : l.val < j.val := hl
          exact hQ ⟨l.val, hlj.trans j.isLt⟩ hlj
        rw [hB']
        exact h) (f := fun ω ↦ -σ * g i ω) hfm.isUpperSemianalytic hfC (x := 0)
    obtain ⟨h, H, hH, hhedge⟩ := hprev.2 fun Q hQ ↦ by
      rw [integral_const_mul, neg_mul, neg_nonpos]
      exact hside Q (hB Q hQ)
    -- The previous book and one unit of the next quote make a nonnegative gain.
    let h' (l : Fin e) : ℝ := (∑ j, if c j = l then h j else 0) + if l = i then σ else 0
    have hsum (ω : Fin n → Ω) :
        ∑ l, h' l * g l ω = (∑ j, h j * g (c j) ω) + σ * g i ω := by
      simp only [h', add_mul, Finset.sum_add_distrib, Finset.sum_mul, ite_mul, zero_mul]
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hzeroGain := hNA h' H hH fun P hP ↦ (hhedge P hP).mono fun ω hω ↦ by
      rw [hsum]
      linarith only [hω]
    refine hzero fun Q hQ ↦ ?_
    obtain ⟨P, hP, hQP⟩ := exists_prior_of_mem_productPricing hQ.1
    have hIg (l : Fin e) : Integrable (g l) (Q : Measure (Fin n → Ω)) :=
      (hg l).isUpperSemianalytic.integrable_of_abs_le (hDg l) _
    have hIs : Integrable (fun ω ↦ ∑ j, h j * g (c j) ω) (Q : Measure (Fin n → Ω)) :=
      integrable_finsetSum _ fun j _ ↦ (hIg _).const_mul _
    have hle : ∫ ω, (∑ j, h j * g (c j) ω) + σ * g i ω ∂(Q : Measure (Fin n → Ω)) ≤ 0 := by
      refine integral_le_of_gain_superhedge (H := fun t a ↦ -H t a) hQ.1
        (hIs.add ((hIg i).const_mul σ)) (hQP.ae_le ((hzeroGain P hP).mono fun ω hω ↦ ?_))
      have hneg (m : ℕ) (ω : Fin m → Ω) :
          gain Y (fun t a ↦ -H t a) m ω = -gain Y H m ω := by
        simp only [gain_eq_sum, inner_neg_left, Finset.sum_neg_distrib]
      rw [hsum] at hω
      change (∑ j, h j * g (c j) ω) + σ * g i ω ≤ 0 + gain Y (fun t a ↦ -H t a) n ω
      rw [hneg]
      linarith only [hω]
    have hprevzero : ∫ ω, ∑ j, h j * g (c j) ω ∂(Q : Measure (Fin n → Ω)) = 0 := by
      rw [integral_finsetSum _ fun j _ ↦ (hIg _).const_mul _]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [integral_const_mul, hQ.2 (c j) j.isLt, mul_zero]
    rw [integral_add hIs ((hIg i).const_mul σ), hprevzero, zero_add, integral_const_mul] at hle
    exact (mul_eq_zero.1 (le_antisymm hle (hside Q hQ))).resolve_left hσ0

variable {n : ℕ} {f : (Fin n → Ω) → ℝ} {C : ℝ}

/-- **Semistatic superhedging duality with a finite quote book.** Under no arbitrage of the
market with the quotes, capital `x` and one static position buy a superhedge of a bounded upper
semianalytic claim exactly when `x` bounds its expectations under the calibrated pricing laws.
No viability of the quotes is assumed and no dominating law. -/
theorem semistatic_superhedges_iff_forall_integral_le
    (hD : ∀ t, IsMeasurableAnalytic (𝒟 t)) (hY : ∀ t, Measurable (Y t))
    (hne : ∀ t a, ({R | (a, R) ∈ 𝒟 t} : Set (ProbabilityMeasure Ω)).Nonempty)
    (hdir : ∀ t a, DirectedOn (fun P R : ProbabilityMeasure Ω ↦ (P : Measure Ω) ≪ (R : Measure Ω))
      {R | (a, R) ∈ 𝒟 t})
    {e : ℕ} {g : Fin e → (Fin n → Ω) → ℝ} (hNA : NoSemistaticArbitrage 𝒟 Y n g)
    (hg : ∀ i, Measurable (g i)) {D : Fin e → ℝ} (hDg : ∀ i ω, |g i ω| ≤ D i)
    (hf : IsUpperSemianalytic f) (hC : ∀ ω, |f ω| ≤ C) {x : ℝ} :
    (∃ h : Fin e → ℝ, PathSuperhedges 𝒟 Y n (fun ω ↦ f ω - ∑ i, h i * g i ω) x) ↔
      ∀ S ∈ calibratedPricing 𝒟 Y n g, ∫ ω, f ω ∂(S : Measure (Fin n → Ω)) ≤ x :=
  duality_of_viable hD hY hne hdir hNA.noDynamicArbitrage hg hDg
    (viable_of_noSemistaticArbitrage hD hY hne hdir hNA hg hDg) hf hC

/-- Under no semistatic arbitrage some pricing law prices every quote. -/
theorem calibratedPricing_nonempty
    (hD : ∀ t, IsMeasurableAnalytic (𝒟 t)) (hY : ∀ t, Measurable (Y t))
    (hne : ∀ t a, ({R | (a, R) ∈ 𝒟 t} : Set (ProbabilityMeasure Ω)).Nonempty)
    (hdir : ∀ t a, DirectedOn (fun P R : ProbabilityMeasure Ω ↦ (P : Measure Ω) ≪ (R : Measure Ω))
      {R | (a, R) ∈ 𝒟 t})
    {e : ℕ} {g : Fin e → (Fin n → Ω) → ℝ} (hNA : NoSemistaticArbitrage 𝒟 Y n g)
    (hg : ∀ i, Measurable (g i)) {D : Fin e → ℝ} (hDg : ∀ i ω, |g i ω| ≤ D i) :
    (calibratedPricing 𝒟 Y n g).Nonempty := by
  by_contra hS
  obtain ⟨h, H, hH, hhedge⟩ := (semistatic_superhedges_iff_forall_integral_le hD hY hne hdir hNA
    hg hDg (f := fun _ ↦ 0) (C := 0) measurable_const.isUpperSemianalytic
    (fun _ ↦ by simp) (x := -1)).2 fun S hS' ↦ (hS ⟨S, hS'⟩).elim
  obtain ⟨P, hP⟩ := productPriors_nonempty hD hne n
  have hge : ∀ Q ∈ productPriors 𝒟 n, ∀ᵐ ω ∂(Q : Measure (Fin n → Ω)),
      1 ≤ gain Y H n ω + ∑ i, h i * g i ω := fun Q hQ ↦ (hhedge Q hQ).mono fun ω hω ↦ by
    linarith only [hω]
  have h0 := hNA h H hH (fun Q hQ ↦ (hge Q hQ).mono fun _ hω ↦ zero_le_one.trans hω) P hP
  obtain ⟨ω, h1, h2⟩ := ((hge P hP).and h0).exists
  rw [h2] at h1
  exact not_le_of_gt zero_lt_one h1

/-- **The least semistatic capital.** For a bounded upper semianalytic claim and finitely many
bounded Borel quotes without semistatic arbitrage, it is the supremum of the expectations of the
claim under the calibrated pricing laws, and a hedge attains it. The supremum over laws is not
claimed to be attained. -/
theorem isLeast_semistatic_capital
    (hD : ∀ t, IsMeasurableAnalytic (𝒟 t)) (hY : ∀ t, Measurable (Y t))
    (hne : ∀ t a, ({R | (a, R) ∈ 𝒟 t} : Set (ProbabilityMeasure Ω)).Nonempty)
    (hdir : ∀ t a, DirectedOn (fun P R : ProbabilityMeasure Ω ↦ (P : Measure Ω) ≪ (R : Measure Ω))
      {R | (a, R) ∈ 𝒟 t})
    {e : ℕ} {g : Fin e → (Fin n → Ω) → ℝ} (hNA : NoSemistaticArbitrage 𝒟 Y n g)
    (hg : ∀ i, Measurable (g i)) {D : Fin e → ℝ} (hDg : ∀ i ω, |g i ω| ≤ D i)
    (hf : IsUpperSemianalytic f) (hC : ∀ ω, |f ω| ≤ C) :
    IsLeast {x | ∃ h : Fin e → ℝ, PathSuperhedges 𝒟 Y n (fun ω ↦ f ω - ∑ i, h i * g i ω) x}
      (sSup ((fun S : ProbabilityMeasure (Fin n → Ω) ↦ ∫ ω, f ω ∂(S : Measure (Fin n → Ω))) ''
        calibratedPricing 𝒟 Y n g)) := by
  have hiff := fun x ↦ semistatic_superhedges_iff_forall_integral_le hD hY hne hdir hNA hg hDg hf
    hC (x := x)
  have hbdd : BddAbove ((fun S : ProbabilityMeasure (Fin n → Ω) ↦
      ∫ ω, f ω ∂(S : Measure (Fin n → Ω))) '' calibratedPricing 𝒟 Y n g) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨S, -, rfl⟩
    simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono (hf.integrable_of_abs_le hC (S : Measure (Fin n → Ω))) (integrable_const C)
        (fun ω ↦ (abs_le.mp (hC ω)).2)
  have hnonempty := (calibratedPricing_nonempty hD hY hne hdir hNA hg hDg).image
    (fun S : ProbabilityMeasure (Fin n → Ω) ↦ ∫ ω, f ω ∂(S : Measure (Fin n → Ω)))
  refine ⟨(hiff _).2 fun S hS ↦ le_csSup hbdd ⟨S, hS, rfl⟩, fun x hx ↦ csSup_le hnonempty ?_⟩
  rintro _ ⟨S, hS, rfl⟩
  exact (hiff x).1 hx S hS

end MathFinLib.Nondominated
