/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.FTAP.NondominatedLocalArbitrage

/-!
# Nondominated superhedging duality over finitely many dates

For a bounded upper semianalytic claim on a market over `n` dates without arbitrage, a capital is
enough to superhedge the claim under every product prior exactly when it bounds the expectation of
the claim under every product pricing law. The proof adds one date at a time. The value of the claim
at the last history is upper semianalytic, so the earlier dates apply to it; near-optimal pricing
kernels give the price bound, and a universally measurable exact holding gives the last hedge.
Local no arbitrage is not assumed: it holds almost everywhere by no arbitrage of the whole market,
and the histories where it fails are polar.

The laws allowed at each history are directed under absolute continuity. Claims are bounded. The
traded increments are Borel and need not be bounded; the pricing laws centre each of them
conditionally on the history, and the gains need not be integrable on the path space.

## Main definitions

* `Nondominated.PathSuperhedges`: one initial capital and universally measurable holdings which
  cover the claim under every prior.

## Main results

* `Nondominated.integral_le_of_gain_superhedge`: a hedge bounds the expectation under every
  pricing law.
* `Nondominated.pathSuperhedges_iff_forall_integral_le`: the duality, with an exact hedge.

## References

* [B. Bouchard and M. Nutz, *Arbitrage and duality in nondominated
  discrete-time models*][BouchardNutz2015], Theorem 4.9.

## Tags

nondominated priors, superhedging duality, backward induction, upper semianalytic claim,
MSC 91G20, MSC 49L20, JEL G13
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace

namespace MathFinLib.Nondominated

variable {Ω F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {𝒟 : ∀ t, Set ((Fin t → Ω) × ProbabilityMeasure Ω)} {Y : ∀ t, (Fin t → Ω) × Ω → F}

variable [MeasurableSpace F] in
/-- One initial capital and universally measurable holdings cover the claim at date `n` under
every prior. -/
def PathSuperhedges (𝒟 : ∀ t, Set ((Fin t → Ω) × ProbabilityMeasure Ω))
    (Y : ∀ t, (Fin t → Ω) × Ω → F) (n : ℕ) (f : (Fin n → Ω) → ℝ) (x : ℝ) : Prop :=
  ∃ H : ∀ t, (Fin t → Ω) → F, (∀ t, Measurable[universalCompletion (Fin t → Ω)] (H t)) ∧
    ∀ P ∈ productPriors 𝒟 n, ∀ᵐ ω ∂(P : Measure (Fin n → Ω)), f ω ≤ x + gain Y H n ω

/-- A hedge which holds almost surely under a pricing law bounds the expectation of the claim
under it. The gains need not be integrable on the path space. -/
theorem integral_le_of_gain_superhedge [CompleteSpace F] {H : ∀ t, (Fin t → Ω) → F} {n : ℕ}
    {S : ProbabilityMeasure (Fin n → Ω)} (hS : S ∈ productPricing 𝒟 Y n) {f : (Fin n → Ω) → ℝ}
    (hf : Integrable f (S : Measure (Fin n → Ω))) {x : ℝ}
    (h : ∀ᵐ ω ∂(S : Measure (Fin n → Ω)), f ω ≤ x + gain Y H n ω) :
    ∫ ω, f ω ∂(S : Measure (Fin n → Ω)) ≤ x := by
  induction n with
  | zero =>
    refine (integral_mono_ae hf (integrable_const x)
      (h.mono fun ω hω ↦ by simpa only [gain, add_zero] using hω)).trans_eq ?_
    rw [integral_const, probReal_univ, one_smul]
  | succ n ih =>
    obtain ⟨S', ⟨Q, hQ, κ, _, hκ, hS', -⟩, rfl⟩ := hS
    let e := snocEquiv Ω n
    change Integrable f ((S' : Measure _).map e) at hf
    change ∀ᵐ ω ∂(S' : Measure _).map e, f ω ≤ x + gain Y H (n + 1) ω at h
    change ∫ ω, f ω ∂(S' : Measure _).map e ≤ x
    rw [e.measurableEmbedding.integrable_map_iff, hS'] at hf
    change Integrable (fun p ↦ f (e p)) ((Q : Measure (Fin n → Ω)) ⊗ₘ κ) at hf
    rw [e.measurableEmbedding.ae_map_iff, hS'] at h
    rw [integral_map_equiv, hS', Measure.integral_compProd hf]
    have hfouter : Integrable (fun a ↦ ∫ w, f (e (a, w)) ∂κ a) (Q : Measure (Fin n → Ω)) := by
      have h' := hf
      rw [Measure.compProd] at h'
      simpa only [Kernel.const_apply, Kernel.prodMkLeft_apply, Function.comp_apply] using
        h'.integral_compProd
    refine ih hQ hfouter (ae_integral_le_of_centred_superhedge (Y := Y n)
      (g := fun a ↦ x + gain Y H n a) (H := H n) hf (hκ.mono fun _ ha ↦ ⟨ha.1, ha.2.1⟩)
      (h.mono fun p hp ↦ ?_))
    change f (snocEquiv Ω n p) ≤ x + gain Y H (n + 1) (Fin.snoc p.1 p.2) at hp
    rwa [gain_snoc, ← add_assoc] at hp

variable [StandardBorelSpace Ω] [Nonempty Ω] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- **Nondominated superhedging duality over `n` dates.** For a bounded upper semianalytic claim in
a market without arbitrage, whose allowed laws at each history are directed under absolute
continuity, capital `x` buys a superhedge under every prior exactly when it bounds the expectations
under all pricing laws of product form. No common dominating law is assumed. -/
theorem pathSuperhedges_iff_forall_integral_le
    (hD : ∀ t, IsMeasurableAnalytic (𝒟 t)) (hY : ∀ t, Measurable (Y t))
    (hne : ∀ t a, ({R | (a, R) ∈ 𝒟 t} : Set (ProbabilityMeasure Ω)).Nonempty)
    (hdir : ∀ t a, DirectedOn (fun P R : ProbabilityMeasure Ω ↦ (P : Measure Ω) ≪ (R : Measure Ω))
      {R | (a, R) ∈ 𝒟 t})
    {n : ℕ} (hNA : NoDynamicArbitrage 𝒟 Y n) {f : (Fin n → Ω) → ℝ} (hf : IsUpperSemianalytic f)
    {C : ℝ} (hC : ∀ ω, |f ω| ≤ C) {x : ℝ} :
    PathSuperhedges 𝒟 Y n f x ↔
      ∀ S ∈ productPricing 𝒟 Y n, ∫ ω, f ω ∂(S : Measure (Fin n → Ω)) ≤ x := by
  constructor
  · rintro ⟨H, -, hH⟩ S hS
    obtain ⟨P, hP, hSP⟩ := exists_prior_of_mem_productPricing hS
    exact integral_le_of_gain_superhedge hS (hf.integrable_of_abs_le hC _) (hSP.ae_le (hH P hP))
  have key : ∀ m : ℕ, NoDynamicArbitrage 𝒟 Y m → ∀ g : (Fin m → Ω) → ℝ, IsUpperSemianalytic g →
      ∀ D : ℝ, (∀ ω, |g ω| ≤ D) → ∀ z : ℝ,
      (∀ S ∈ productPricing 𝒟 Y m, ∫ ω, g ω ∂(S : Measure (Fin m → Ω)) ≤ z) →
      PathSuperhedges 𝒟 Y m g z := by
    intro m
    induction m with
    | zero =>
      intro _ f _ _ _ x hprices
      let ω₀ : Fin 0 → Ω := fun i ↦ i.elim0
      have h0 := hprices ⟨Measure.dirac ω₀, inferInstance⟩ (mem_univ _)
      change ∫ ω, f ω ∂Measure.dirac ω₀ ≤ x at h0
      rw [show f = fun _ ↦ f ω₀ from funext fun ω ↦ congrArg f (Subsingleton.elim _ _),
        integral_const, probReal_univ, one_smul] at h0
      refine ⟨fun _ _ ↦ 0, fun t ↦ @measurable_const F (Fin t → Ω) _ (universalCompletion _) 0,
        fun P _ ↦ ae_of_all _ fun ω ↦ ?_⟩
      have hω : f ω = f ω₀ := congrArg f (Subsingleton.elim _ _)
      simp only [gain, add_zero, hω]
      exact h0
    | succ n ih =>
      intro hNA f hf C hC x hprices
      classical
      have hNA' : NoDynamicArbitrage 𝒟 Y n := hNA.of_succ hD hne
      obtain ⟨hAm, hAae⟩ := hNA.localNoArbitrage hD hne hY (Nat.lt_succ_self n)
      let A : Set (Fin n → Ω) := {a | NoArbitrage {R | (a, R) ∈ 𝒟 n} (fun w ↦ Y n (a, w))}
      let f' (p : (Fin n → Ω) × Ω) : ℝ := f (snocEquiv Ω n p)
      have hf' : IsUpperSemianalytic f' := hf.comp_measurable (snocEquiv Ω n).measurable
      have hC' (p : (Fin n → Ω) × Ω) : |f' p| ≤ C := hC _
      have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC fun _ ↦ Classical.arbitrary Ω)
      have hfE : IsUpperSemianalytic (fun p ↦ (f' p : EReal)) :=
        hf'.comp_monotone (φ := Real.toEReal) EReal.coe_strictMono.monotone
          measurable_id.coe_real_ereal
      let u (a : Fin n → Ω) : EReal :=
        upperExpectation (localPricingGraph (𝒟 n) (Y n)) (fun p ↦ (f' p : EReal)) a
      let φ (e : EReal) : ℝ := (min (max e (-C : ℝ)) (C : ℝ)).toReal
      let c (a : Fin n → Ω) : ℝ := φ (u a)
      have hclamp (e : EReal) : ((-C : ℝ) : EReal) ≤ min (max e (-C : ℝ)) (C : ℝ) ∧
          min (max e (-C : ℝ)) (C : ℝ) ≤ (C : EReal) :=
        ⟨le_min (le_max_right _ _) (EReal.coe_le_coe_iff.2 (neg_le_self hC0)), min_le_right _ _⟩
      have hcast (e : EReal) : ((φ e : ℝ) : EReal) = min (max e (-C : ℝ)) (C : ℝ) :=
        EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top C) (hclamp e).2)
          (ne_bot_of_le_ne_bot (EReal.coe_ne_bot (-C)) (hclamp e).1)
      have hφ : Monotone φ := fun a b hab ↦ by
        rw [← EReal.coe_le_coe_iff, hcast, hcast]
        exact min_le_min (max_le_max hab le_rfl) le_rfl
      have hφm : Measurable φ :=
        ((measurable_id.max measurable_const).min measurable_const).ereal_toReal
      have hc : IsUpperSemianalytic c :=
        (IsUpperSemianalytic.upperExpectation
          (isMeasurableAnalytic_localPricingGraph (hD n) (hY n)) hfE).comp_monotone hφ hφm
      have hcC (a : Fin n → Ω) : |c a| ≤ C := by
        rw [abs_le, ← EReal.coe_le_coe_iff, ← EReal.coe_le_coe_iff, hcast]
        exact hclamp _
      have hIfib (a : Fin n → Ω) (R : Measure Ω) [IsProbabilityMeasure R] :
          Integrable (fun w ↦ f' (a, w)) R :=
        (hf'.comp_measurable measurable_prodMk_left).integrable_of_abs_le (fun w ↦ hC' (a, w)) _
      -- At a history with local no arbitrage the clamp does nothing.
      have hu (a : Fin n → Ω) (ha : a ∈ A) : (c a : EReal) = u a := by
        have hlo : ((-C : ℝ) : EReal) ≤ u a := by
          obtain ⟨R, hR⟩ := hne n a
          obtain ⟨Q, hQ, -⟩ :=
            (noArbitrage_iff ((hY n).comp measurable_prodMk_left) (hdir n a)).1 ha R hR
          have h : -C ≤ ∫ w, f' (a, w) ∂(Q : Measure Ω) := by
            simpa only [integral_const, probReal_univ, one_smul] using
              integral_mono (integrable_const (-C)) (hIfib a Q) (fun w ↦ (abs_le.mp (hC' (a, w))).1)
          refine le_trans ?_ (erealIntegral_le_upperExpectation
            (𝒟 := localPricingGraph (𝒟 n) (Y n)) (f := fun p ↦ (f' p : EReal)) hQ)
          rw [erealIntegral_coe (hIfib a Q)]
          exact EReal.coe_le_coe_iff.mpr h
        have hhi : u a ≤ (C : EReal) := by
          change (⨆ R, ⨆ (_ : (a, R) ∈ localPricingGraph (𝒟 n) (Y n)),
            erealIntegral (R : Measure Ω) (fun w ↦ (f' (a, w) : EReal))) ≤ (C : EReal)
          refine iSup_le fun R ↦ iSup_le fun _ ↦ ?_
          rw [erealIntegral_coe (hIfib a R), EReal.coe_le_coe_iff]
          simpa only [integral_const, probReal_univ, one_smul] using
            integral_mono (hIfib a R) (integrable_const C) (fun w ↦ (abs_le.mp (hC' (a, w))).2)
        rw [hcast, max_eq_left hlo, min_eq_left hhi]
      -- The earlier dates price the value of the claim.
      have hcprices : ∀ Q ∈ productPricing 𝒟 Y n, ∫ a, c a ∂(Q : Measure (Fin n → Ω)) ≤ x := by
        intro Q hQ
        obtain ⟨P, hP, hQP⟩ := exists_prior_of_mem_productPricing hQ
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        obtain ⟨U, hUm, hU⟩ := exists_nearOptimalPricingKernel (hD n) (hY n) hfE hε
        have hLocal (a : Fin n → Ω) (ha : a ∈ A) := hU a ⟨hne n a, hdir n a, ha⟩
        obtain ⟨κ, η, _, _, hvalid, hdom⟩ := exists_dominated_markov_versions (hD n) P hUm
          ((hAae P hP).mono fun a ha ↦ (hLocal a ha).1.2.2)
        have hQκ : ∀ᵐ a ∂(Q : Measure (Fin n → Ω)), κ a = (U a : Measure Ω) :=
          hQP.ae_le (hvalid.mono fun _ hv ↦ hv.2.1)
        have hQA : ∀ᵐ a ∂(Q : Measure (Fin n → Ω)), a ∈ A := hQP.ae_le (hAae P hP)
        have hκ : ∀ᵐ a ∂(Q : Measure (Fin n → Ω)),
            (a, (⟨κ a, inferInstance⟩ : ProbabilityMeasure Ω)) ∈
              localPricingGraph (𝒟 n) (Y n) := by
          filter_upwards [hQκ, hQA] with a ha haA
          rw [show (⟨κ a, inferInstance⟩ : ProbabilityMeasure Ω) = U a from
            ProbabilityMeasure.toMeasure_injective ha]
          exact (hLocal a haA).1
        let S' : ProbabilityMeasure ((Fin n → Ω) × Ω) :=
          ⟨(Q : Measure (Fin n → Ω)) ⊗ₘ κ, inferInstance⟩
        let R : ProbabilityMeasure ((Fin n → Ω) × Ω) :=
          ⟨(P : Measure (Fin n → Ω)) ⊗ₘ η, inferInstance⟩
        have hS : S'.map (snocEquiv Ω n) ∈ productPricing 𝒟 Y (n + 1) :=
          ⟨S', ⟨Q, hQ, κ, inferInstance, hκ, rfl, R,
            ⟨P, hP, η, inferInstance, hvalid.mono (fun _ hv ↦ hv.1), rfl⟩, hdom Q hQP⟩, rfl⟩
        have hSf := hprices _ hS
        change ∫ ω, f ω ∂(S' : Measure _).map (snocEquiv Ω n) ≤ x at hSf
        rw [integral_map_equiv] at hSf
        change ∫ p, f' p ∂(Q : Measure (Fin n → Ω)) ⊗ₘ κ ≤ x at hSf
        have hSInt : Integrable f' ((Q : Measure (Fin n → Ω)) ⊗ₘ κ) :=
          hf'.integrable_of_abs_le hC' _
        have hOuter : Integrable (fun a ↦ ∫ w, f' (a, w) ∂κ a) (Q : Measure (Fin n → Ω)) := by
          have h' := hSInt
          rw [Measure.compProd] at h'
          simpa only [Kernel.const_apply, Kernel.prodMkLeft_apply] using h'.integral_compProd
        have hnear : ∀ᵐ a ∂(Q : Measure (Fin n → Ω)), c a ≤ (∫ w, f' (a, w) ∂κ a) + ε := by
          filter_upwards [hQκ, hQA] with a ha haA
          have hut : u a ≠ ⊤ := by
            rw [← hu a haA]
            exact EReal.coe_ne_top _
          have he := (hLocal a haA).2.1 hut
          change u a ≤ erealIntegral (U a : Measure Ω) (fun w ↦ (f' (a, w) : EReal)) + ε at he
          rw [← hu a haA, erealIntegral_coe (hIfib a (U a)), ← EReal.coe_add,
            EReal.coe_le_coe_iff] at he
          rw [ha]
          exact he
        calc
          ∫ a, c a ∂(Q : Measure (Fin n → Ω)) ≤
              ∫ a, (∫ w, f' (a, w) ∂κ a) + ε ∂(Q : Measure (Fin n → Ω)) :=
            integral_mono_ae (hc.integrable_of_abs_le hcC _) (hOuter.add (integrable_const ε)) hnear
          _ = (∫ p, f' p ∂(Q : Measure (Fin n → Ω)) ⊗ₘ κ) + ε := by
            rw [integral_add hOuter (integrable_const ε), ← Measure.integral_compProd hSInt,
              integral_const, probReal_univ, one_smul]
          _ ≤ x + ε := add_le_add hSf le_rfl
      obtain ⟨H, hHm, hH⟩ := ih hNA' c hc C hcC x hcprices
      -- The last holding, with cash `C` at the polar histories without local no arbitrage.
      let c' (a : Fin n → Ω) : ℝ := if a ∈ A then c a else C
      have hc' : Measurable[universalCompletion (Fin n → Ω)] c' :=
        Measurable.ite hAm hc.measurable_universalCompletion
          (@measurable_const ℝ (Fin n → Ω) _ (universalCompletion _) C)
      have hexact (a : Fin n → Ω) : Superhedges {R | (a, R) ∈ 𝒟 n} (fun w ↦ Y n (a, w))
          (fun w ↦ f' (a, w)) (c' a) := by
        by_cases ha : a ∈ A
        · have hs : IsUpperSemianalytic (fun w : Ω ↦ f' (a, w)) :=
            hf'.comp_measurable measurable_prodMk_left
          have hsu := hs.measurable_universalCompletion
          rw [show c' a = c a from ite_eq_left ha]
          exact (superhedges_section_iff_upperExpectation_le_of_aemeasurable (hY n) a
            (fun R _ ↦ measurable_universalCompletion_iff.1 hsu (R : Measure Ω) R.2)
            (hne n a) (hdir n a) ha).2 (hu a ha).ge
        · rw [show c' a = C from ite_eq_right ha]
          refine ⟨0, fun R _ ↦ ae_of_all _ fun w ↦ ?_⟩
          rw [inner_zero_left, add_zero]
          exact (abs_le.mp (hC' (a, w))).2
      obtain ⟨G, hGm, hG⟩ :=
        exists_universallyMeasurable_exact_holding (hD n) (hY n) hf' hc' hexact
      let H' := Function.update H n G
      have hH' (t : ℕ) : Measurable[universalCompletion (Fin t → Ω)] (H' t) := by
        by_cases h : t = n
        · subst h
          simp only [H', Function.update_self]
          exact hGm
        · simp only [H', Function.update_of_ne h]
          exact hHm t
      have hg (a : Fin n → Ω) (w : Ω) :
          gain Y H' (n + 1) (Fin.snoc a w) = gain Y H n a + inner ℝ (G a) (Y n (a, w)) := by
        rw [gain_snoc, gain_congr (H' := H) (fun t ht ↦ Function.update_of_ne ht.ne _ _)]
        simp only [H', Function.update_self]
      refine ⟨H', hH', ?_⟩
      rintro _ ⟨S, ⟨P, hP, κ, _, hκ, hS⟩, rfl⟩
      refine (snocEquiv Ω n).measurableEmbedding.ae_map_iff.2 ?_
      rw [hS]
      have hproj : Measurable[universalCompletion ((Fin n → Ω) × Ω),
          universalCompletion (Fin n → Ω)] (Prod.fst : (Fin n → Ω) × Ω → Fin n → Ω) :=
        measurable_universalCompletion measurable_fst
      have hg₀ : Measurable[universalCompletion ((Fin n → Ω) × Ω)]
          (fun p : (Fin n → Ω) × Ω ↦ gain Y H n p.1) := (measurable_gain hY hHm n).comp hproj
      have hg₁ : Measurable[universalCompletion ((Fin n → Ω) × Ω)]
          (fun p : (Fin n → Ω) × Ω ↦ inner ℝ (G p.1) (Y n p)) :=
        (hGm.comp hproj).inner ((hY n).mono le_universalCompletion le_rfl)
      have hset : ∀ᵐ p ∂((P : Measure (Fin n → Ω)) ⊗ₘ κ),
          f' p ≤ x + gain Y H n p.1 + inner ℝ (G p.1) (Y n p) := by
        refine (Measure.ae_compProd_iff_of_nullMeasurableSet (κ := κ)
          (nullMeasurableSet_of_universalCompletion (measurableSet_le
            hf'.measurable_universalCompletion ((measurable_const.add hg₀).add hg₁)))).2 ?_
        filter_upwards [hH P hP, hAae P hP, hκ] with a h₀ haA ha
        filter_upwards [hG a ⟨κ a, inferInstance⟩ ha] with w h₁
        rw [show c' a = c a from ite_eq_left haA] at h₁
        change f' (a, w) ≤ x + gain Y H n a + inner ℝ (G a) (Y n (a, w))
        change f' (a, w) ≤ c a + inner ℝ (G a) (Y n (a, w)) at h₁
        linarith only [h₀, h₁]
      filter_upwards [hset] with p hp
      rw [snocEquiv_apply, hg, ← add_assoc]
      exact hp
  exact fun hprices ↦ key n hNA f hf C hC x hprices

end MathFinLib.Nondominated
