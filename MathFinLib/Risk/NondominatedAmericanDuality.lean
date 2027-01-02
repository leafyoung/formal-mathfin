/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.FTAP.NondominatedFiniteBook
public import MathFinLib.Risk.NondominatedExerciseProducts

/-!
# American superhedging duality with static quotes under nondominated priors

An American claim pays `Φ d ω` if it is exercised at date `d + 1`, for `d : Fin (m + 1)`, settled at
the last date; there is no exercise at date `0`. The hedger holds one static position in the quoted
instruments and trades predictably, learning that the claim has been exercised only once it has. So
there is one family of holdings for each exercise date, and the families agree until the earlier of
their dates has passed.

The exercise-time market is again a product market, with state `Ω × Bool`: the mark says whether the
claim is exercised at this date, the exercise date is the first marked one (the last date if none),
and the marks do not move the traded increments. The allowed laws of a state are those whose first
marginal is allowed. Its priors have the polar sets of `Exercise.liftedPriors`, the American hedges
are its European hedges, and the European duality with quotes applies to it.

The laws allowed at each history are directed under absolute continuity (a convex set is), and the
quoted payoffs and the claim are bounded. The pricing laws are products of conditional pricing laws
(`Nondominated.productPricing`). They are not shown here to be all the calibrated martingale laws
dominated by a prior, over which the sources take the supremum.

## Main definitions

* `Nondominated.noticeGraph`, `Nondominated.noticeGain`: the exercise-time market.
* `Nondominated.AmericanSuperhedges`: a semistatic hedge adapted to the exercise notices.

## Main results

* `Nondominated.ae_noticePriors_iff`: quasi-sure events of the exercise-time market are those which
  hold quasi-surely for every choice of marks.
* `Nondominated.ae_noticePriors_iff_liftedPriors`: its polar sets are those of the lifted family.
* `Nondominated.americanSuperhedges_iff`: American hedges are European hedges with exercise notices.
* `Nondominated.isLeast_american_capital`: the least capital is the supremum of the expectations of
  the exercised payoff under calibrated pricing laws of the exercise-time market, and a hedge
  attains it. The supremum over laws is not claimed to be attained.

## References

* [A. Aksamit, S. Deng, J. Obłój and X. Tan, *Robust pricing–hedging duality for American options
  in discrete time financial markets*][AksamitDengOblojTan2019], Theorems 1.3 and 2.2.
* [B. Bouchard and M. Nutz, *Arbitrage and duality in nondominated
  discrete-time models*][BouchardNutz2015], Theorem 5.1.

## Tags

American option, exercise notices, nondominated priors, static options, superhedging duality,
MSC 91G20, JEL G13
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace

namespace MathFinLib.Nondominated

variable {Ω F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-! ### The exercise-time market -/

/-- The market states of a marked path. -/
def marketPath {n : ℕ} (h : Fin n → Ω × Bool) : Fin n → Ω := fun i ↦ (h i).1

/-- A market path with the marks `b`. -/
def markedPath {n : ℕ} (b : ℕ → Bool) (a : Fin n → Ω) : Fin n → Ω × Bool := fun i ↦ (a i, b i)

/-- The allowed laws of a marked state are those whose market marginal is allowed. -/
def noticeGraph (𝒟 : ∀ t, Set ((Fin t → Ω) × ProbabilityMeasure Ω)) (t : ℕ) :
    Set ((Fin t → Ω × Bool) × ProbabilityMeasure (Ω × Bool)) :=
  {p | (marketPath p.1, p.2.map Prod.fst) ∈ 𝒟 t}

/-- The traded increments do not depend on the marks. -/
def noticeGain (Y : ∀ t, (Fin t → Ω) × Ω → F) (t : ℕ) (p : (Fin t → Ω × Bool) × (Ω × Bool)) : F :=
  Y t (marketPath p.1, p.2.1)

/-- The exercise date read from the marks: the first marked date, or the last date if there is no
mark. On a history shorter than the horizon a value at or after its length means not yet. -/
def exerciseDateOf (m : ℕ) {t : ℕ} (c : Fin t → Bool) : Fin (m + 1) :=
  (Finset.univ.filter fun d : Fin (m + 1) ↦
    d = Fin.last m ∨ ∃ hd : d.val < t, c ⟨d.val, hd⟩ = true).min' ⟨Fin.last m, by simp⟩

/-- The exercise date of a marked history. -/
def exerciseDate (m : ℕ) {t : ℕ} (h : Fin t → Ω × Bool) : Fin (m + 1) :=
  exerciseDateOf m fun i ↦ (h i).2

/-- A single mark at `d` exercises at `d`. -/
theorem exerciseDateOf_single (m : ℕ) (d : Fin (m + 1)) :
    exerciseDateOf m (t := m + 1) (fun i ↦ decide (i.val = d.val)) = d := by
  refine le_antisymm (Finset.min'_le _ _ ?_) (Finset.le_min' _ _ _ fun y hy ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Or.inr ⟨d.isLt, by simp⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    rcases hy with rfl | ⟨_, hy⟩
    · exact Fin.le_last d
    · exact (Fin.ext (of_decide_eq_true hy) : y = d).ge

/-- A history and any of its prefixes give the same exercise date, or both say not yet. -/
theorem exerciseDateOf_prefix (m : ℕ) {t n : ℕ} (ht : t ≤ n) (c : Fin n → Bool) :
    exerciseDateOf m (fun i : Fin t ↦ c (i.castLE ht)) = exerciseDateOf m c ∨
      (t ≤ (exerciseDateOf m (fun i : Fin t ↦ c (i.castLE ht))).val ∧
        t ≤ (exerciseDateOf m c).val) := by
  let A : Finset (Fin (m + 1)) := Finset.univ.filter fun d ↦
    d = Fin.last m ∨ ∃ hd : d.val < t, c (Fin.castLE ht ⟨d.val, hd⟩) = true
  let B : Finset (Fin (m + 1)) := Finset.univ.filter fun d ↦
    d = Fin.last m ∨ ∃ hd : d.val < n, c ⟨d.val, hd⟩ = true
  have hA : A.Nonempty := ⟨Fin.last m, by simp [A]⟩
  have hB : B.Nonempty := ⟨Fin.last m, by simp [B]⟩
  change A.min' hA = B.min' hB ∨ t ≤ (A.min' hA).val ∧ t ≤ (B.min' hB).val
  have hAB (d : Fin (m + 1)) (hd : d ∈ A) : d ∈ B := by
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
    exact hd.imp id fun ⟨h, hc⟩ ↦ ⟨h.trans_le ht, hc⟩
  have hBA (d : Fin (m + 1)) (hd : d ∈ B) (hdt : d.val < t) : d ∈ A := by
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
    exact hd.imp id fun ⟨_, hc⟩ ↦ ⟨hdt, hc⟩
  have hle : B.min' hB ≤ A.min' hA := Finset.min'_le _ _ (hAB _ (A.min'_mem hA))
  by_cases h : (B.min' hB).val < t
  · exact Or.inl (le_antisymm (Finset.min'_le _ _ (hBA _ (B.min'_mem hB) h)) hle)
  · have h' : t ≤ (B.min' hB).val := le_of_not_gt h
    exact Or.inr ⟨h'.trans hle, h'⟩

theorem measurable_marketPath (n : ℕ) :
    Measurable (marketPath : (Fin n → Ω × Bool) → Fin n → Ω) :=
  measurable_pi_iff.2 fun i ↦ (measurable_pi_apply i).fst

theorem measurable_markedPath {n : ℕ} (b : ℕ → Bool) :
    Measurable (markedPath b : (Fin n → Ω) → Fin n → Ω × Bool) :=
  measurable_pi_iff.2 fun i ↦ (measurable_pi_apply i).prodMk measurable_const

theorem measurableEmbedding_markedPath [StandardBorelSpace Ω] {n : ℕ} (b : ℕ → Bool) :
    MeasurableEmbedding (markedPath b : (Fin n → Ω) → Fin n → Ω × Bool) :=
  (measurable_markedPath b).measurableEmbedding fun _ _ h ↦
    funext fun i ↦ congrArg Prod.fst (congrFun h i)

theorem measurable_exerciseDate (m t : ℕ) :
    Measurable (exerciseDate m : (Fin t → Ω × Bool) → Fin (m + 1)) :=
  (measurable_of_finite (exerciseDateOf m (t := t))).comp
    (measurable_pi_iff.2 fun i ↦ (measurable_pi_apply i).snd)

variable {𝒟 : ∀ t, Set ((Fin t → Ω) × ProbabilityMeasure Ω)} {Y : ∀ t, (Fin t → Ω) × Ω → F}

theorem isMeasurableAnalytic_noticeGraph (hD : ∀ t, IsMeasurableAnalytic (𝒟 t)) (t : ℕ) :
    IsMeasurableAnalytic (noticeGraph 𝒟 t) :=
  (hD t).preimage (f := fun p : (Fin t → Ω × Bool) × ProbabilityMeasure (Ω × Bool) ↦
      (marketPath p.1, p.2.map Prod.fst))
    (((measurable_marketPath t).comp measurable_fst).prodMk
      ((ProbabilityMeasure.measurable_map measurable_fst).comp measurable_snd))

theorem noticeGraph_nonempty
    (hne : ∀ t a, ({R | (a, R) ∈ 𝒟 t} : Set (ProbabilityMeasure Ω)).Nonempty) (t : ℕ)
    (h : Fin t → Ω × Bool) :
    ({R | (h, R) ∈ noticeGraph 𝒟 t} : Set (ProbabilityMeasure (Ω × Bool))).Nonempty :=
  Exercise.nonempty_liftedPriors (hne t (marketPath h))

theorem noticeGraph_directed
    (hdir : ∀ t a, DirectedOn (fun P R : ProbabilityMeasure Ω ↦ (P : Measure Ω) ≪ (R : Measure Ω))
      {R | (a, R) ∈ 𝒟 t}) (t : ℕ) (h : Fin t → Ω × Bool) :
    DirectedOn (fun P R : ProbabilityMeasure (Ω × Bool) ↦
      (P : Measure (Ω × Bool)) ≪ (R : Measure (Ω × Bool))) {R | (h, R) ∈ noticeGraph 𝒟 t} :=
  Exercise.directedOn_liftedPriors (hdir t (marketPath h))

/-! ### Priors of the exercise-time market -/

variable [StandardBorelSpace Ω] [Nonempty Ω]

omit [Nonempty Ω] in
/-- Marking the path of a prior gives a prior of the exercise-time market. -/
theorem map_markedPath_mem_productPriors (b : ℕ → Bool) {n : ℕ}
    {P : ProbabilityMeasure (Fin n → Ω)} (hP : P ∈ productPriors 𝒟 n) :
    P.map (markedPath b) ∈ productPriors (noticeGraph 𝒟) n := by
  induction n with
  | zero => exact mem_univ _
  | succ n ih =>
    obtain ⟨S, ⟨Q, hQ, κ, _, hκ, hS⟩, rfl⟩ := hP
    have hi := measurableEmbedding_markedPath (Ω := Ω) (n := n) b
    have hpair : Measurable (fun w : Ω ↦ (w, b n)) := measurable_prodMk_right
    let κ' : Kernel (Fin n → Ω × Bool) (Ω × Bool) :=
      (κ.comap marketPath (measurable_marketPath n)).map fun w ↦ (w, b n)
    let : IsMarkovKernel κ' := Kernel.IsMarkovKernel.map _ hpair
    have hκ' (a : Fin n → Ω) : κ' (markedPath b a) = (κ a).map fun w ↦ (w, b n) := by
      rw [Kernel.map_apply _ hpair]
      rfl
    let j : (Fin n → Ω) × Ω → (Fin n → Ω × Bool) × (Ω × Bool) :=
      fun p ↦ (markedPath b p.1, (p.2, b n))
    have hj : Measurable j := ((measurable_markedPath b).comp measurable_fst).prodMk
      (hpair.comp measurable_snd)
    have hprod : Measure.map (markedPath b) (Q : Measure (Fin n → Ω)) ⊗ₘ κ' =
        ((Q : Measure (Fin n → Ω)) ⊗ₘ κ).map j := by
      ext A hA
      rw [Measure.compProd_apply hA, Measure.map_apply hj hA, Measure.compProd_apply (hj hA),
        lintegral_map (Kernel.measurable_kernel_prodMk_left hA) hi.measurable]
      refine lintegral_congr fun a ↦ ?_
      rw [hκ', Measure.map_apply hpair (measurable_prodMk_left hA)]
      rfl
    let Q' : ProbabilityMeasure (Fin n → Ω × Bool) := Q.map (markedPath b)
    refine ⟨⟨(Q' : Measure (Fin n → Ω × Bool)) ⊗ₘ κ', inferInstance⟩,
      ⟨Q', ih hQ, κ', inferInstance, ?_, rfl⟩, ?_⟩
    · refine hi.ae_map_iff.2 (hκ.mono fun a ha ↦ ?_)
      let T : ProbabilityMeasure (Ω × Bool) := ⟨κ' (markedPath b a), inferInstance⟩
      have he : T.map Prod.fst = ⟨κ a, inferInstance⟩ := by
        apply ProbabilityMeasure.toMeasure_injective
        change (κ' (markedPath b a)).map Prod.fst = κ a
        rw [hκ', Measure.map_map measurable_fst hpair]
        exact Measure.map_id
      change (a, T.map Prod.fst) ∈ 𝒟 n
      rwa [he]
    · apply ProbabilityMeasure.toMeasure_injective
      change (Measure.map (markedPath b) (Q : Measure (Fin n → Ω)) ⊗ₘ κ').map
          (snocEquiv (Ω × Bool) n) =
        ((S : Measure _).map (snocEquiv Ω n)).map (markedPath b)
      rw [hprod, hS, Measure.map_map (snocEquiv (Ω × Bool) n).measurable hj,
        Measure.map_map (measurable_markedPath b) (snocEquiv Ω n).measurable]
      congr 1
      funext p i
      induction i using Fin.lastCases with
      | last => simp [j, markedPath]
      | cast k => simp [j, markedPath]

/-- The market path of a prior of the exercise-time market is dominated by a prior. The marks may
depend on the path so far, so the projected law need not itself be a product of allowed laws. -/
theorem exists_prior_of_marketPath (hD : ∀ t, IsMeasurableAnalytic (𝒟 t))
    (hne : ∀ t a, ({R | (a, R) ∈ 𝒟 t} : Set (ProbabilityMeasure Ω)).Nonempty)
    (hdir : ∀ t a, DirectedOn (fun P R : ProbabilityMeasure Ω ↦ (P : Measure Ω) ≪ (R : Measure Ω))
      {R | (a, R) ∈ 𝒟 t})
    {n : ℕ} {R : ProbabilityMeasure (Fin n → Ω × Bool)}
    (hR : R ∈ productPriors (noticeGraph 𝒟) n) :
    ∃ P ∈ productPriors 𝒟 n,
      (R : Measure (Fin n → Ω × Bool)).map marketPath ≪ (P : Measure (Fin n → Ω)) := by
  induction n with
  | zero => exact ⟨R.map marketPath, mem_univ _, Measure.AbsolutelyContinuous.rfl⟩
  | succ n ih =>
    obtain ⟨S, ⟨Q, hQ, κ, _, hκ, hS⟩, rfl⟩ := hR
    obtain ⟨P, hP, hQP⟩ := ih hQ
    let flags (h : Fin n → Ω × Bool) : Fin n → Bool := fun i ↦ (h i).2
    have hflags : Measurable flags := measurable_pi_iff.2 fun i ↦ (measurable_pi_apply i).snd
    let E (b : Fin n → Bool) : Set (Fin n → Ω × Bool) := flags ⁻¹' {b}
    have hE (b : Fin n → Bool) : MeasurableSet (E b) := hflags (measurableSet_singleton b)
    let j (b : Fin n → Bool) : (Fin n → Ω) → Fin n → Ω × Bool :=
      markedPath (Function.extend Fin.val b fun _ ↦ false)
    have hj (b : Fin n → Bool) : Measurable (j b) := measurable_markedPath _
    have hje (b : Fin n → Bool) : MeasurableEmbedding (j b) := measurableEmbedding_markedPath _
    let μ (b : Fin n → Bool) : Measure (Fin n → Ω) :=
      ((Q : Measure (Fin n → Ω × Bool)).restrict (E b)).map marketPath
    have hμj (b : Fin n → Bool) :
        (μ b).map (j b) = (Q : Measure (Fin n → Ω × Bool)).restrict (E b) := by
      rw [Measure.map_map (hj b) (measurable_marketPath n)]
      refine (Measure.map_congr ?_).trans Measure.map_id
      filter_upwards [ae_restrict_mem (hE b)] with h hh
      exact funext fun i ↦ Prod.ext rfl
        ((Fin.val_injective.extend_apply b (fun _ ↦ false) i).trans (congrFun hh i).symm)
    have hμP (b : Fin n → Bool) : μ b ≪ (P : Measure (Fin n → Ω)) :=
      (Measure.absolutelyContinuous_of_le
        (Measure.map_mono Measure.restrict_le_self (measurable_marketPath n))).trans hQP
    let κ' (b : Fin n → Bool) : Kernel (Fin n → Ω) Ω := (κ.comap (j b) (hj b)).map Prod.fst
    let (b : Fin n → Bool) : IsMarkovKernel (κ' b) := Kernel.IsMarkovKernel.map _ measurable_fst
    have hκ' (b : Fin n → Bool) (a : Fin n → Ω) : κ' b a = (κ (j b a)).map Prod.fst := by
      rw [Kernel.map_apply _ measurable_fst]
      rfl
    have hdomκ (b : Fin n → Bool) : ∀ᵐ a ∂μ b, ∃ T : ProbabilityMeasure Ω, (a, T) ∈ 𝒟 n ∧
        κ' b a ≪ (T : Measure Ω) := by
      have h := ae_restrict_of_ae (s := E b) hκ
      rw [← hμj b] at h
      filter_upwards [(hje b).ae_map_iff.1 h] with a ha
      let T : ProbabilityMeasure (Ω × Bool) := ⟨κ (j b a), inferInstance⟩
      refine ⟨T.map Prod.fst, ha, ?_⟩
      rw [hκ']
      exact Measure.AbsolutelyContinuous.rfl
    obtain ⟨η, _, hη, hdom⟩ :=
      exists_dominating_kernel (hD n) (hne n) (hdir n) P μ hμP κ' hdomκ
    let T : ProbabilityMeasure ((Fin n → Ω) × Ω) :=
      ⟨(P : Measure (Fin n → Ω)) ⊗ₘ η, inferInstance⟩
    refine ⟨T.map (snocEquiv Ω n), ⟨T, ⟨P, hP, η, inferInstance, hη, rfl⟩, rfl⟩, ?_⟩
    let k : (Fin n → Ω × Bool) × (Ω × Bool) → (Fin n → Ω) × Ω := fun p ↦ (marketPath p.1, p.2.1)
    have hk : Measurable k :=
      ((measurable_marketPath n).comp measurable_fst).prodMk measurable_snd.fst
    have hkS : (S : Measure _).map k ≪ (P : Measure (Fin n → Ω)) ⊗ₘ η := by
      refine Measure.AbsolutelyContinuous.mk fun A hA h0 ↦ ?_
      rw [Measure.map_apply hk hA, hS, Measure.compProd_apply (hk hA),
        lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left (hk hA))]
      have hb (b : Fin n → Bool) : ∀ᵐ h ∂(Q : Measure (Fin n → Ω × Bool)), h ∈ E b →
          κ h (Prod.mk h ⁻¹' (k ⁻¹' A)) = 0 := by
        refine (ae_restrict_iff' (hE b)).1 ?_
        rw [← hμj b]
        refine (hje b).ae_map_iff.2 ?_
        have h0' : (μ b ⊗ₘ κ' b) A = 0 := hdom b h0
        rw [Measure.compProd_apply hA,
          lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hA)] at h0'
        filter_upwards [h0'] with a ha
        rw [hκ', Pi.zero_apply,
          Measure.map_apply measurable_fst (measurable_prodMk_left hA)] at ha
        exact ha
      filter_upwards [ae_all_iff.2 hb] with h hh
      exact hh (flags h) rfl
    have hcomm : (marketPath : (Fin (n + 1) → Ω × Bool) → Fin (n + 1) → Ω) ∘
        snocEquiv (Ω × Bool) n = snocEquiv Ω n ∘ k := by
      funext p i
      induction i using Fin.lastCases with
      | last => simp [k, marketPath]
      | cast l => simp [k, marketPath]
    change ((S : Measure _).map (snocEquiv (Ω × Bool) n)).map marketPath ≪
      ((P : Measure (Fin n → Ω)) ⊗ₘ η).map (snocEquiv Ω n)
    rw [Measure.map_map (measurable_marketPath _) (snocEquiv (Ω × Bool) n).measurable, hcomm,
      ← Measure.map_map (snocEquiv Ω n).measurable hk]
    exact hkS.map (snocEquiv Ω n).measurable

/-- An event of the exercise-time market holds quasi-surely exactly when, for every choice of
marks, it holds quasi-surely for the market paths. -/
theorem ae_noticePriors_iff (hD : ∀ t, IsMeasurableAnalytic (𝒟 t))
    (hne : ∀ t a, ({R | (a, R) ∈ 𝒟 t} : Set (ProbabilityMeasure Ω)).Nonempty)
    (hdir : ∀ t a, DirectedOn (fun P R : ProbabilityMeasure Ω ↦ (P : Measure Ω) ≪ (R : Measure Ω))
      {R | (a, R) ∈ 𝒟 t})
    {n : ℕ} {p : (Fin n → Ω) → (Fin n → Bool) → Prop} :
    (∀ R ∈ productPriors (noticeGraph 𝒟) n, ∀ᵐ h ∂(R : Measure (Fin n → Ω × Bool)),
        p (marketPath h) fun i ↦ (h i).2) ↔
      ∀ P ∈ productPriors 𝒟 n, ∀ b : Fin n → Bool, ∀ᵐ a ∂(P : Measure (Fin n → Ω)), p a b := by
  constructor
  · intro h P hP b
    let b' (k : ℕ) : Bool := if hk : k < n then b ⟨k, hk⟩ else false
    have hb : (fun i : Fin n ↦ b' i.val) = b := funext fun i ↦ dite_eq_left i.isLt
    refine ((measurableEmbedding_markedPath b').ae_map_iff.1
      (h _ (map_markedPath_mem_productPriors b' hP))).mono fun a ha ↦ ?_
    change p a (fun i : Fin n ↦ b' i.val) at ha
    rwa [hb] at ha
  · intro h R hR
    obtain ⟨P, hP, hac⟩ := exists_prior_of_marketPath hD hne hdir hR
    have hall := hac.ae_le (ae_all_iff.2 (h P hP))
    filter_upwards [ae_of_ae_map (measurable_marketPath n).aemeasurable hall] with ω hω
    exact hω _

/-- The exercise-time market has the polar sets of the lifted family: the laws on paths and
exercise dates whose path marginal is a prior. -/
theorem ae_noticePriors_iff_liftedPriors (hD : ∀ t, IsMeasurableAnalytic (𝒟 t))
    (hne : ∀ t a, ({R | (a, R) ∈ 𝒟 t} : Set (ProbabilityMeasure Ω)).Nonempty)
    (hdir : ∀ t a, DirectedOn (fun P R : ProbabilityMeasure Ω ↦ (P : Measure Ω) ≪ (R : Measure Ω))
      {R | (a, R) ∈ 𝒟 t})
    (m : ℕ) {q : (Fin (m + 1) → Ω) → Fin (m + 1) → Prop} :
    (∀ R ∈ productPriors (noticeGraph 𝒟) (m + 1),
        ∀ᵐ h ∂(R : Measure (Fin (m + 1) → Ω × Bool)), q (marketPath h) (exerciseDate m h)) ↔
      ∀ Q ∈ Exercise.liftedPriors (m + 1) (productPriors 𝒟 (m + 1)),
        ∀ᵐ z ∂(Q : Measure ((Fin (m + 1) → Ω) × Fin (m + 1))), q z.1 z.2 := by
  rw [Exercise.ae_liftedPriors_iff]
  refine (ae_noticePriors_iff hD hne hdir (p := fun a b ↦ q a (exerciseDateOf m b))).trans
    (forall₂_congr fun P _ ↦ ⟨fun h d ↦ ?_, fun h b ↦ h _⟩)
  have := h fun i ↦ decide (i.val = d.val)
  rwa [exerciseDateOf_single] at this

/-! ### Gains and hedges -/

omit [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] in
/-- On a marked path the gain is that of the holdings read along the marks. -/
theorem gain_markedPath (H : ∀ t, (Fin t → Ω × Bool) → F) (b : ℕ → Bool) (n : ℕ)
    (a : Fin n → Ω) :
    gain (noticeGain Y) H n (markedPath b a) = gain Y (fun t h ↦ H t (markedPath b h)) n a := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (· + _) (ih (Fin.init a))

omit [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] in
/-- Holdings which agree until exercise give, on a marked path, the gain of the family of the
exercise date of that path. -/
theorem gain_noticeStrategy {m : ℕ} {H : Fin (m + 1) → ∀ t, (Fin t → Ω) → F}
    (hagree : ∀ (t : ℕ) (d d' : Fin (m + 1)), t ≤ d.val → t ≤ d'.val → H d t = H d' t)
    (ω : Fin (m + 1) → Ω × Bool) :
    gain (noticeGain Y) (fun t h ↦ H (exerciseDate m h) t (marketPath h)) (m + 1) ω =
      gain Y (H (exerciseDate m ω)) (m + 1) (marketPath ω) := by
  rw [gain_eq_sum, gain_eq_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have he : H (exerciseDate m fun i : Fin t.val ↦ ω (i.castLE t.isLt.le)) t.val =
      H (exerciseDate m ω) t.val := by
    rcases exerciseDateOf_prefix m t.isLt.le (fun i ↦ (ω i).2) with h | ⟨h₁, h₂⟩
    · exact congrArg (fun d ↦ H d t.val) h
    · exact hagree _ _ _ h₁ h₂
  rw [he]
  rfl

variable [MeasurableSpace F]

/-- An American hedge: one static position `h` and, for each exercise date `d`, predictable
holdings `H d`, which agree while neither of two dates has passed. There are `m + 1` periods. The
holding `H d t`, chosen at date `t`, covers the increment to date `t + 1`, and the index `d` stands
for exercise at date `d + 1`, of which the hedger learns together with that date's increment. -/
def AmericanSuperhedges (𝒟 : ∀ t, Set ((Fin t → Ω) × ProbabilityMeasure Ω))
    (Y : ∀ t, (Fin t → Ω) × Ω → F) (m : ℕ) {e : ℕ} (g : Fin e → (Fin (m + 1) → Ω) → ℝ)
    (Φ : Fin (m + 1) → (Fin (m + 1) → Ω) → ℝ) (x : ℝ) : Prop :=
  ∃ h : Fin e → ℝ, ∃ H : Fin (m + 1) → ∀ t, (Fin t → Ω) → F,
    (∀ d t, Measurable[universalCompletion (Fin t → Ω)] (H d t)) ∧
    (∀ (t : ℕ) (d d' : Fin (m + 1)), t ≤ d.val → t ≤ d'.val → H d t = H d' t) ∧
    ∀ d, ∀ P ∈ productPriors 𝒟 (m + 1), ∀ᵐ ω ∂(P : Measure (Fin (m + 1) → Ω)),
      Φ d ω ≤ x + gain Y (H d) (m + 1) ω + ∑ i, h i * g i ω

/-- The payoff of the American claim on the exercise-time market. -/
def americanClaim {m : ℕ} (Φ : Fin (m + 1) → (Fin (m + 1) → Ω) → ℝ)
    (ω : Fin (m + 1) → Ω × Bool) : ℝ := Φ (exerciseDate m ω) (marketPath ω)

variable {m e : ℕ} {g : Fin e → (Fin (m + 1) → Ω) → ℝ}
  {Φ : Fin (m + 1) → (Fin (m + 1) → Ω) → ℝ}

/-- American hedges are exactly the European hedges of the exercised payoff in the exercise-time
market. -/
theorem americanSuperhedges_iff (hD : ∀ t, IsMeasurableAnalytic (𝒟 t))
    (hne : ∀ t a, ({R | (a, R) ∈ 𝒟 t} : Set (ProbabilityMeasure Ω)).Nonempty)
    (hdir : ∀ t a, DirectedOn (fun P R : ProbabilityMeasure Ω ↦ (P : Measure Ω) ≪ (R : Measure Ω))
      {R | (a, R) ∈ 𝒟 t}) {x : ℝ} :
    AmericanSuperhedges 𝒟 Y m g Φ x ↔
      ∃ h : Fin e → ℝ, PathSuperhedges (noticeGraph 𝒟) (noticeGain Y) (m + 1)
        (fun ω ↦ americanClaim Φ ω - ∑ i, h i * g i (marketPath ω)) x := by
  constructor
  · rintro ⟨h, H, hH, hagree, hhedge⟩
    refine ⟨h, fun t k ↦ H (exerciseDate m k) t (marketPath k), fun t s hs ↦ ?_, ?_⟩
    · have hdate : Measurable[universalCompletion (Fin t → Ω × Bool)]
          (exerciseDate m : (Fin t → Ω × Bool) → Fin (m + 1)) :=
        (measurable_exerciseDate m t).mono le_universalCompletion le_rfl
      have he : (fun k : Fin t → Ω × Bool ↦ H (exerciseDate m k) t (marketPath k)) ⁻¹' s =
          ⋃ d, exerciseDate m ⁻¹' {d} ∩ (fun k ↦ H d t (marketPath k)) ⁻¹' s := by
        ext k
        simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff, exists_eq_left']
      rw [he]
      exact .iUnion fun d ↦ (hdate (measurableSet_singleton d)).inter
        ((hH d t).comp (measurable_universalCompletion (measurable_marketPath t)) hs)
    · intro R hR
      have hae := (ae_noticePriors_iff hD hne hdir (p := fun a b ↦
        Φ (exerciseDateOf m b) a - ∑ i, h i * g i a ≤
          x + gain Y (H (exerciseDateOf m b)) (m + 1) a)).2
        (fun P hP b ↦ (hhedge _ P hP).mono fun a ha ↦ by linarith only [ha]) R hR
      filter_upwards [hae] with ω hω
      rw [gain_noticeStrategy hagree]
      exact hω
  · rintro ⟨h, H, hH, hhedge⟩
    let b (d : Fin (m + 1)) (k : ℕ) : Bool := decide (k = d.val)
    refine ⟨h, fun d t a ↦ H t (markedPath (b d) a),
      fun d t ↦ (hH t).comp (measurable_universalCompletion (measurable_markedPath (b d))),
      fun t d d' hd hd' ↦ funext fun a ↦ congrArg (H t) (funext fun i ↦ ?_), fun d P hP ↦ ?_⟩
    · have h1 : i.val ≠ d.val := (i.isLt.trans_le hd).ne
      have h2 : i.val ≠ d'.val := (i.isLt.trans_le hd').ne
      simp only [markedPath, b, h1, h2]
    · refine ((measurableEmbedding_markedPath (b d)).ae_map_iff.1
        (hhedge _ (map_markedPath_mem_productPriors (b d) hP))).mono
        fun a ha ↦ ?_
      have hdate : exerciseDate m (markedPath (b d) a) = d := exerciseDateOf_single m d
      rw [gain_markedPath] at ha
      change Φ (exerciseDate m (markedPath (b d) a)) a - ∑ i, h i * g i a ≤ _ at ha
      rw [hdate] at ha
      linarith only [ha]

/-- No semistatic arbitrage passes to the exercise-time market. -/
theorem NoSemistaticArbitrage.notice (hD : ∀ t, IsMeasurableAnalytic (𝒟 t))
    (hne : ∀ t a, ({R | (a, R) ∈ 𝒟 t} : Set (ProbabilityMeasure Ω)).Nonempty)
    (hdir : ∀ t a, DirectedOn (fun P R : ProbabilityMeasure Ω ↦ (P : Measure Ω) ≪ (R : Measure Ω))
      {R | (a, R) ∈ 𝒟 t})
    {n : ℕ} {g : Fin e → (Fin n → Ω) → ℝ} (hNA : NoSemistaticArbitrage 𝒟 Y n g) :
    NoSemistaticArbitrage (noticeGraph 𝒟) (noticeGain Y) n
      (fun i ω ↦ g i (marketPath ω)) := by
  intro h H hH hpos
  have hsec := (ae_noticePriors_iff hD hne hdir (p := fun a b ↦
    0 ≤ gain (noticeGain Y) H n (fun i ↦ (a i, b i)) + ∑ i, h i * g i a)).1 hpos
  refine (ae_noticePriors_iff hD hne hdir (p := fun a b ↦
    gain (noticeGain Y) H n (fun i ↦ (a i, b i)) + ∑ i, h i * g i a = 0)).2 fun P hP b ↦ ?_
  let b' (k : ℕ) : Bool := if hk : k < n then b ⟨k, hk⟩ else false
  have hb (a : Fin n → Ω) : (fun i ↦ (a i, b i)) = markedPath b' a :=
    funext fun i ↦ Prod.ext rfl (by simp [markedPath, b', i.isLt])
  have h0 := hNA h (fun t a ↦ H t (markedPath b' a))
    (fun t ↦ (hH t).comp (measurable_universalCompletion (measurable_markedPath b')))
    (fun Q hQ ↦ (hsec Q hQ b).mono fun a ha ↦ by rwa [hb, gain_markedPath] at ha) P hP
  exact h0.mono fun a ha ↦ by rwa [hb, gain_markedPath]

variable [FiniteDimensional ℝ F] [BorelSpace F]

/-- **American superhedging duality with static quotes.** Let the laws allowed at each history form
a nonempty set, directed under absolute continuity, with analytic graph; no law need dominate them
all. Let the traded increments be Borel, and let finitely many bounded Borel payoffs be quoted
without semistatic arbitrage. For a claim with bounded upper semianalytic payoffs `Φ d`, exercised
at one of the dates `1, …, m + 1`, the least capital of a semistatic hedge adapted to the exercise
notices is the supremum of the expectations of the exercised payoff under the calibrated pricing
laws of the exercise-time market, which are of product form. A hedge attains the least capital; the
supremum over laws is not claimed to be attained. The payoffs `Φ d` need not be adapted to the
history at date `d + 1`. -/
theorem isLeast_american_capital (hD : ∀ t, IsMeasurableAnalytic (𝒟 t))
    (hY : ∀ t, Measurable (Y t))
    (hne : ∀ t a, ({R | (a, R) ∈ 𝒟 t} : Set (ProbabilityMeasure Ω)).Nonempty)
    (hdir : ∀ t a, DirectedOn (fun P R : ProbabilityMeasure Ω ↦ (P : Measure Ω) ≪ (R : Measure Ω))
      {R | (a, R) ∈ 𝒟 t})
    (hNA : NoSemistaticArbitrage 𝒟 Y (m + 1) g) (hg : ∀ i, Measurable (g i))
    {D : Fin e → ℝ} (hDg : ∀ i ω, |g i ω| ≤ D i) (hΦ : ∀ d, IsUpperSemianalytic (Φ d))
    {C : ℝ} (hC : ∀ d ω, |Φ d ω| ≤ C) :
    IsLeast {x | AmericanSuperhedges 𝒟 Y m g Φ x}
      (sSup ((fun S : ProbabilityMeasure (Fin (m + 1) → Ω × Bool) ↦
          ∫ ω, americanClaim Φ ω ∂(S : Measure (Fin (m + 1) → Ω × Bool))) ''
        calibratedPricing (noticeGraph 𝒟) (noticeGain Y) (m + 1)
          (fun i ω ↦ g i (marketPath ω)))) := by
  have he : {x | AmericanSuperhedges 𝒟 Y m g Φ x} =
      {x | ∃ h : Fin e → ℝ, PathSuperhedges (noticeGraph 𝒟) (noticeGain Y) (m + 1)
        (fun ω ↦ americanClaim Φ ω - ∑ i, h i * g i (marketPath ω)) x} :=
    Set.ext fun _ ↦ americanSuperhedges_iff hD hne hdir
  rw [he]
  have hclaim : IsUpperSemianalytic (americanClaim Φ) := by
    intro c
    have hs : {ω : Fin (m + 1) → Ω × Bool | c < americanClaim Φ ω} =
        ⋃ d, (exerciseDate m ⁻¹' {d}) ∩ (marketPath ⁻¹' {a | c < Φ d a}) := by
      ext ω
      simp only [americanClaim, mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage,
        mem_singleton_iff, exists_eq_left']
    rw [hs]
    exact .iUnion fun d ↦ ((measurable_exerciseDate m _)
      (measurableSet_singleton d)).isMeasurableAnalytic.inter
        ((hΦ d c).preimage (measurable_marketPath _))
  have hYn (t : ℕ) : Measurable (noticeGain Y t) :=
    (hY t).comp (((measurable_marketPath t).comp measurable_fst).prodMk measurable_snd.fst)
  exact isLeast_semistatic_capital (isMeasurableAnalytic_noticeGraph hD) hYn
    (noticeGraph_nonempty hne) (noticeGraph_directed hdir) (hNA.notice hD hne hdir)
    (fun i ↦ (hg i).comp (measurable_marketPath _)) (fun i ω ↦ hDg i (marketPath ω)) hclaim
    (fun ω ↦ hC _ _)

end MathFinLib.Nondominated
