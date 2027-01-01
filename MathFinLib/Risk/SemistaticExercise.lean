/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Risk.SemistaticSuperhedging
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Process.Stopping

/-!
# Semistatic exercise and the exercise-time filtration

On the product of the state space and dates `1, …, T`, the stock and the static quotes ignore
exercise. At date `n` the extra observation is the exercise date truncated at `n + 1`.
The exercise reward is settled at `T`, so the hedge may continue trading after notice.

The strategy and polar-set reductions apply to arbitrary measurable state spaces. The
calibrated duality below is finite-state: it needs full support on the state-date pairs and an
equivalent calibrated pricing law. Quasi-sure coverage on the product alone does not establish
such a duality for nondominated priors.

## Main definitions

* `Exercise.filtration` reveals the native market and the exercise notices to date.
* `Exercise.terminalPayoff` evaluates the reward at the chosen exercise date.
* `Exercise.IsSuperhedge` describes predictable families of holdings on the original state space
  with a common static portfolio and no anticipation of an exercise notice.
* `Exercise.liftedPriors` consists of the laws on state-date pairs with a given family of state
  marginals; it does not introduce a reference probability.

## Main results

* `Exercise.isStoppingTime_exerciseTime` gives the canonical exercise rule.
* `Exercise.stronglyMeasurable_iff` characterizes the sections of an augmented holding.
* `Exercise.ae_liftedPriors_iff` identifies quasi-sure events on the exercise-time product with
  events that hold quasi-surely in every exercise-date section.
* `Exercise.isSuperhedge_iff` identifies the pathwise exercise and European hedges.
* `Exercise.superhedgingPrice_isLUB` and `Exercise.isLeast_superhedgingCapital` give the
  calibrated dual and attainment when the augmented market has a full-support reference and a
  calibrated equivalent law.

## References

* [A. Aksamit, S. Deng, J. Obłój and X. Tan, *Robust pricing–hedging duality for American options
  in discrete time financial markets*][AksamitDengOblojTan2019], §1.2 and Theorem 1.3
  (<https://arxiv.org/abs/1604.05517>). The strategy and polar-set reductions have a general
  state space; only the duality here uses equivalent laws on a finite state/date product.

## Tags

American exercise, information enlargement, semistatic superhedging, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.Exercise

open MeasureTheory Filter

variable {Ω E : Type*} {T : ℕ}

/-- Date `d + 1` is observed only up to the cutoff `n + 1`. The zero-based representation
uses `min d n`, with `n` denoting no notice yet. -/
def notice (n : ℕ) (d : Fin T) : Fin T :=
  ⟨min d.val n, (min_le_left _ _).trans_lt d.isLt⟩

private theorem notice_comp {i j : ℕ} (hij : i ≤ j) (d : Fin T) :
    notice i (notice j d) = notice i d := by
  apply Fin.ext
  change min (min d.val j) i = min d.val i
  rw [min_assoc, min_eq_right hij]

/-- The booked stock or quote on the augmented state space does not depend on exercise. -/
def lift (f : Ω → E) (z : Ω × Fin T) : E := f z.1

/-- The actual exercise date, taking values in `1, …, T`. -/
def exerciseTime (z : Ω × Fin T) : WithTop ℕ := WithTop.some (z.2.val + 1)

/-- Comparing a canonical exercise date with a finite deadline is a comparison in `ℕ`. -/
theorem exerciseTime_le (z : Ω × Fin T) (n : ℕ) :
    exerciseTime z ≤ (n : WithTop ℕ) ↔ z.2.val + 1 ≤ n := by
  change WithTop.some (z.2.val + 1) ≤ WithTop.some n ↔ _
  exact WithTop.coe_le_coe

/-- At the terminal settlement date, pay the reward selected by the exercise date. -/
def terminalPayoff (Φ : ℕ → Ω → ℝ) (z : Ω × Fin T) : ℝ := Φ (z.2.val + 1) z.1

variable [mΩ : MeasurableSpace Ω]

/-- No restriction is placed on the choice of exercise date in a lifted prior. Its projection
onto the original state space must be one of the native priors. -/
def liftedPriors (T : ℕ) (priors : Set (ProbabilityMeasure Ω)) :
    Set (ProbabilityMeasure (Ω × Fin T)) :=
  {Q | Q.map Prod.fst ∈ priors}

/-- An event holds quasi-surely in the exercise-time market exactly when each exercise-date
section holds under all native priors. A lifted prior can concentrate on any eligible date. -/
theorem ae_liftedPriors_iff (priors : Set (ProbabilityMeasure Ω)) {p : Ω × Fin T → Prop} :
    (∀ Q ∈ liftedPriors T priors, ∀ᵐ z ∂(Q : Measure (Ω × Fin T)), p z) ↔
      ∀ P ∈ priors, ∀ d : Fin T, ∀ᵐ ω ∂(P : Measure Ω), p (ω, d) := by
  constructor
  · intro h P hP d
    let f : Ω → Ω × Fin T := fun ω ↦ (ω, d)
    have hf : MeasurableEmbedding f := measurableEmbedding_prod_mk_right d
    have hm : (P.map f).map Prod.fst = P := by
      apply Subtype.ext
      change Measure.map Prod.fst (Measure.map f (P : Measure Ω)) = (P : Measure Ω)
      rw [Measure.map_map measurable_fst hf.measurable]
      exact Measure.map_id
    exact hf.ae_map_iff.1
      (h (P.map f) (show (P.map f).map Prod.fst ∈ priors by rw [hm]; exact hP))
  · intro h Q hQ
    have hs (d : Fin T) : ∀ᵐ z ∂(Q : Measure (Ω × Fin T)), p (z.1, d) :=
      ae_of_ae_map measurable_fst.aemeasurable (h (Q.map Prod.fst) hQ d)
    filter_upwards [ae_all_iff.2 hs] with z hz
    exact hz z.2

/-- The state projection and the only visible part of the exercise coordinate at date `n`. -/
def observation (n : ℕ) (z : Ω × Fin T) : Ω × Fin T := (z.1, notice n z.2)

/-- Original information at date `n` together with the truncated exercise notice. -/
def filtration (T : ℕ) (𝓕 : Filtration ℕ mΩ) :
    Filtration ℕ (inferInstance : MeasurableSpace (Ω × Fin T)) where
  seq n := MeasurableSpace.comap (observation n) ((𝓕 n).prod inferInstance)
  mono' i j hij := by
    apply MeasurableSpace.comap_le_comap_of_eq_comp (observation i)
    · exact (measurable_fst.mono le_rfl (𝓕.mono hij)).prodMk
        ((measurable_of_finite (notice i : Fin T → Fin T)).comp measurable_snd)
    · funext z
      exact Prod.ext rfl (notice_comp hij z.2).symm
  le' n :=
    ((measurable_fst.mono le_rfl (𝓕.le n)).prodMk
      ((measurable_of_finite (notice n : Fin T → Fin T)).comp measurable_snd)).comap_le

variable {𝓕 : Filtration ℕ mΩ} {n : ℕ}

private theorem measurable_observation :
    Measurable[filtration T 𝓕 n, (𝓕 n).prod inferInstance] (observation n : Ω × Fin T → _) :=
  comap_measurable _

/-- Projection to the original state uses only the original information at the same date. -/
theorem measurable_state :
    Measurable[filtration T 𝓕 n, 𝓕 n] (Prod.fst : Ω × Fin T → Ω) :=
  (measurable_observation (𝓕 := 𝓕) (n := n) (T := T)).fst

/-- The truncated notice, not the untruncated exercise date, is visible. -/
theorem measurable_notice :
    Measurable[filtration T 𝓕 n] (fun z : Ω × Fin T ↦ notice n z.2) :=
  (measurable_observation (𝓕 := 𝓕) (n := n) (T := T)).snd

/-- A fixed exercise-date section carries the native filtration. -/
theorem measurable_section (d : Fin T) :
    Measurable[𝓕 n, filtration T 𝓕 n] (fun ω : Ω ↦ (ω, d)) := by
  change Measurable[𝓕 n, MeasurableSpace.comap (observation n) ((𝓕 n).prod inferInstance)] _
  apply measurable_comap_iff.mpr
  change Measurable[𝓕 n, (𝓕 n).prod inferInstance] (fun ω ↦ (ω, notice n d))
  exact measurable_prodMk_right

/-- Lifting an adapted price introduces no new information about the state. -/
theorem stronglyMeasurable_lift [TopologicalSpace E] {f : Ω → E}
    (hf : StronglyMeasurable[𝓕 n] f) : StronglyMeasurable[filtration T 𝓕 n] (lift f) :=
  hf.comp_measurable measurable_state

/-- Whether exercise has occurred by the current date is observable. -/
theorem isStoppingTime_exerciseTime (𝓕 : Filtration ℕ mΩ) :
    IsStoppingTime (filtration T 𝓕) (exerciseTime : Ω × Fin T → WithTop ℕ) := by
  intro n
  have h : {z : Ω × Fin T | exerciseTime z ≤ (n : WithTop ℕ)} =
      (fun z ↦ notice n z.2) ⁻¹' {d : Fin T | d.val < n} := by
    ext z
    change exerciseTime z ≤ (n : WithTop ℕ) ↔ min z.2.val n < n
    exact (exerciseTime_le z n).trans (by rw [min_lt_iff]; omega)
  exact h.symm ▸ measurable_notice (Set.toFinite {d : Fin T | d.val < n}).measurableSet

private theorem eq_of_notice_eq [TopologicalSpace E] [T2Space E] {f : Ω × Fin T → E}
    (hf : StronglyMeasurable[filtration T 𝓕 n] f) (ω : Ω) {d e : Fin T}
    (h : notice n d = notice n e) : f (ω, d) = f (ω, e) := by
  have he (i : ℕ) : hf.approx i (ω, d) = hf.approx i (ω, e) := by
    let A := (hf.approx i : Ω × Fin T → E) ⁻¹' {hf.approx i (ω, d)}
    have hA : MeasurableSet[filtration T 𝓕 n] A :=
      @SimpleFunc.measurableSet_fiber _ _ (filtration T 𝓕 n) (hf.approx i) _
    change MeasurableSet[MeasurableSpace.comap (observation n) ((𝓕 n).prod inferInstance)] A at hA
    obtain ⟨B, -, hB⟩ := MeasurableSpace.measurableSet_comap.mp hA
    have hd : (ω, d) ∈ A := Set.mem_singleton _
    have hh : observation n (ω, d) = observation n (ω, e) := Prod.ext rfl h
    have he : (ω, e) ∈ A := by
      rw [← hB] at hd ⊢
      change observation n (ω, e) ∈ B
      rw [← hh]
      exact hd
    exact (Set.mem_singleton_iff.mp he).symm
  exact tendsto_nhds_unique (hf.tendsto_approx (ω, d))
    (by simpa only [he] using hf.tendsto_approx (ω, e))

/-- Until an exercise notice arrives, the holding for the next increment cannot depend on
which of the still-pending dates is eventually selected. -/
theorem eq_of_pending [TopologicalSpace E] [T2Space E] {f : Ω × Fin T → E}
    (hf : StronglyMeasurable[filtration T 𝓕 n] f) (ω : Ω) {d e : Fin T}
    (hd : n ≤ d.val) (he : n ≤ e.val) : f (ω, d) = f (ω, e) := by
  apply eq_of_notice_eq hf ω
  apply Fin.ext
  change min d.val n = min e.val n
  rw [min_eq_right hd, min_eq_right he]

/-- The augmented holdings are exactly the families of native measurable holdings that agree
before notice. After notice the trader can use the known date. -/
theorem stronglyMeasurable_iff [NormedAddCommGroup E] {f : Ω × Fin T → E} :
    StronglyMeasurable[filtration T 𝓕 n] f ↔
      (∀ d : Fin T, StronglyMeasurable[𝓕 n] (fun ω ↦ f (ω, d))) ∧
      (∀ (d e : Fin T), n ≤ d.val → n ≤ e.val → ∀ ω, f (ω, d) = f (ω, e)) := by
  refine ⟨fun hf ↦ ⟨fun d ↦ hf.comp_measurable (measurable_section d),
    fun _ _ hd he ω ↦ eq_of_pending hf ω hd he⟩, ?_⟩
  rintro ⟨hsec, hpend⟩
  classical
  let A (d : Fin T) : Set (Ω × Fin T) := (fun z ↦ notice n z.2) ⁻¹' {d}
  have hA (d : Fin T) : MeasurableSet[filtration T 𝓕 n] (A d) :=
    measurable_notice (measurableSet_singleton d)
  have hf : f = fun z ↦ ∑ d : Fin T, (A d).indicator (lift fun ω ↦ f (ω, d)) z := by
    funext z
    rcases z with ⟨ω, e⟩
    rw [Finset.sum_eq_single (notice n e)]
    · rw [Set.indicator_of_mem (show (ω, e) ∈ A (notice n e) from rfl)]
      change f (ω, e) = f (ω, notice n e)
      by_cases he : n ≤ e.val
      · exact hpend _ _ he (by change n ≤ min e.val n; exact le_min he le_rfl) ω
      · have he' : notice n e = e := Fin.ext (min_eq_left (le_of_not_ge he))
        rw [he']
    · intro d _ hd
      exact Set.indicator_of_notMem (show (ω, e) ∉ A d from fun h ↦ hd h.symm) _
    · simp
  rw [hf]
  exact Finset.stronglyMeasurable_fun_sum Finset.univ fun d _ ↦
    (stronglyMeasurable_lift (hsec d)).indicator (hA d)

section Hedging

variable {F κ : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {S : ℕ → Ω → F} {H : κ → Ω → ℝ} {p : κ → ℝ} {Φ : ℕ → Ω → ℝ}

/-- A pathwise hedge in the original state space, for every exercise date. The stock holdings
for increment `n + 1` are native `𝓕 n`-measurable in each branch and do not distinguish dates
that have not yet gone by. All branches share the same static position. -/
def IsSuperhedge (T : ℕ) (𝓕 : Filtration ℕ mΩ) (S : ℕ → Ω → F) (H : κ → Ω → ℝ)
    (p : κ → ℝ) (Φ : ℕ → Ω → ℝ) (x : ℝ) : Prop :=
  ∃ (φ : Fin T → ℕ → Ω → F) (θ : κ →₀ ℝ),
    (∀ d n, n < T → StronglyMeasurable[𝓕 n] (φ d (n + 1))) ∧
    (∀ n < T, ∀ (d e : Fin T), n ≤ d.val → n ≤ e.val → ∀ ω, φ d (n + 1) ω = φ e (n + 1) ω) ∧
    (∃ K : ℝ, ∀ d n, n ≤ T → ∀ ω, ‖φ d n ω‖ ≤ K) ∧
    ∀ d ω, Φ (d.val + 1) ω ≤ x + (martingaleTransform (φ d) S T ω +
      ∑ k ∈ θ.support, θ k * (H k ω - p k))

private theorem exists_exerciseGain_iff (accept : (Ω × Fin T → ℝ) → Prop) :
    (∃ (φ : Fin T → ℕ → Ω → F) (θ : κ →₀ ℝ),
      (∀ d n, n < T → StronglyMeasurable[𝓕 n] (φ d (n + 1))) ∧
      (∀ n < T, ∀ (d e : Fin T), n ≤ d.val → n ≤ e.val → ∀ ω, φ d (n + 1) ω = φ e (n + 1) ω) ∧
      (∃ K : ℝ, ∀ d n, n ≤ T → ∀ ω, ‖φ d n ω‖ ≤ K) ∧
      accept (fun z ↦ martingaleTransform (φ z.2) S T z.1 +
        ∑ k ∈ θ.support, θ k * (H k z.1 - p k))) ↔
      ∃ g ∈ quotedGainsSubmodule (filtration T 𝓕) (fun n ↦ lift (S n)) T
        (fun k ↦ lift (H k)) p, accept g := by
  constructor
  · rintro ⟨φ, θ, hφ, hp, ⟨K, hK⟩, hpay⟩
    let ψ (n : ℕ) (z : Ω × Fin T) := φ z.2 n z.1
    refine ⟨_, mem_quotedGainsSubmodule_iff.mpr ⟨ψ, θ, ?_, ⟨K, ?_⟩, rfl⟩, ?_⟩
    · exact fun n hn ↦ stronglyMeasurable_iff.mpr ⟨fun d ↦ hφ d n hn, hp n hn⟩
    · exact fun n hn z ↦ hK z.2 n hn z.1
    · exact hpay
  · rintro ⟨g, hg, hpay⟩
    obtain ⟨ψ, θ, hψ, ⟨K, hK⟩, rfl⟩ := mem_quotedGainsSubmodule_iff.mp hg
    refine ⟨fun d n ω ↦ ψ n (ω, d), θ, ?_, ?_, ⟨K, ?_⟩, ?_⟩
    · exact fun d n hn ↦ (stronglyMeasurable_iff.mp (hψ n hn)).1 d
    · exact fun n hn ↦ (stronglyMeasurable_iff.mp (hψ n hn)).2
    · exact fun d n hn ω ↦ hK n hn (ω, d)
    · exact hpay

/-- A pathwise exercise hedge is precisely a European hedge of the selected reward using
booked gains in the augmented filtration. -/
theorem isSuperhedge_iff {x : ℝ} :
    IsSuperhedge T 𝓕 S H p Φ x ↔
      ∃ g ∈ quotedGainsSubmodule (filtration T 𝓕) (fun n ↦ lift (S n)) T
        (fun k ↦ lift (H k)) p, ∀ z, terminalPayoff Φ z ≤ x + g z := by
  have h := exists_exerciseGain_iff (T := T) (𝓕 := 𝓕) (S := S) (H := H) (p := p)
    (fun g ↦ ∀ z, terminalPayoff Φ z ≤ x + g z)
  constructor
  · rintro ⟨φ, θ, hφ, hp, hK, hpay⟩
    exact h.1 ⟨φ, θ, hφ, hp, hK, fun z ↦ hpay z.2 z.1⟩
  · intro hx
    obtain ⟨φ, θ, hφ, hp, hK, hpay⟩ := h.2 hx
    exact ⟨φ, θ, hφ, hp, hK, fun d ω ↦ hpay (ω, d)⟩

/-- One native exercise hedge with no advance notice and one static position, required to
cover the reward under all original priors on each date. -/
def IsQuasiSureSuperhedge (T : ℕ) (𝓕 : Filtration ℕ mΩ) (S : ℕ → Ω → F) (H : κ → Ω → ℝ)
    (p : κ → ℝ) (Φ : ℕ → Ω → ℝ) (priors : Set (ProbabilityMeasure Ω)) (x : ℝ) : Prop :=
  ∃ (φ : Fin T → ℕ → Ω → F) (θ : κ →₀ ℝ),
    (∀ d n, n < T → StronglyMeasurable[𝓕 n] (φ d (n + 1))) ∧
    (∀ n < T, ∀ (d e : Fin T), n ≤ d.val → n ≤ e.val → ∀ ω, φ d (n + 1) ω = φ e (n + 1) ω) ∧
    (∃ K : ℝ, ∀ d n, n ≤ T → ∀ ω, ‖φ d n ω‖ ≤ K) ∧
    ∀ P ∈ priors, ∀ d : Fin T, ∀ᵐ ω ∂(P : Measure Ω),
      Φ (d.val + 1) ω ≤ x + (martingaleTransform (φ d) S T ω +
        ∑ k ∈ θ.support, θ k * (H k ω - p k))

/-- The American hedge in each section and the European hedge in the exercise-time product
have exactly the same feasible cash levels. The family of priors need not be dominated.
This reduces the primal problem; it does not establish duality for a general product market. -/
theorem isQuasiSureSuperhedge_iff (priors : Set (ProbabilityMeasure Ω)) {x : ℝ} :
    IsQuasiSureSuperhedge T 𝓕 S H p Φ priors x ↔
      ∃ g ∈ quotedGainsSubmodule (filtration T 𝓕) (fun n ↦ lift (S n)) T
        (fun k ↦ lift (H k)) p,
        ∀ Q ∈ liftedPriors T priors, ∀ᵐ z ∂(Q : Measure (Ω × Fin T)),
          terminalPayoff Φ z ≤ x + g z := by
  simp only [ae_liftedPriors_iff]
  exact exists_exerciseGain_iff (fun g ↦
    ∀ P ∈ priors, ∀ d : Fin T, ∀ᵐ ω ∂(P : Measure Ω), terminalPayoff Φ (ω, d) ≤ x + g (ω, d))

variable [CompleteSpace F] [Finite Ω] [MeasurableSingletonClass Ω]
  {P Q : Measure (Ω × Fin T)}

/-- The value of the augmented European terminal claim is the supremum of its expectations
under equivalent laws that keep the lifted stock a martingale and price the lifted quotes. -/
theorem superhedgingPrice_isLUB (hP : ∀ z, 0 < P {z})
    (hQ : Q ∈ quoteCalibratedMartingaleMeasures (filtration T 𝓕) P (fun n ↦ lift (S n)) T
      (fun k ↦ lift (H k)) p) (Φ : ℕ → Ω → ℝ) :
    IsLUB ((fun R ↦ ∫ z, terminalPayoff Φ z ∂R) ''
      quoteCalibratedMartingaleMeasures (filtration T 𝓕) P (fun n ↦ lift (S n)) T
        (fun k ↦ lift (H k)) p)
      (superhedgingPriceForGains
        (quotedGainsSubmodule (filtration T 𝓕) (fun n ↦ lift (S n)) T (fun k ↦ lift (H k)) p)
        (terminalPayoff Φ)) :=
  superhedgingPriceForGains_isLUB_quoteCalibrated hP hQ _

/-- The same price is the least capital for a native nonanticipating exercise hedge, and
this capital is attained by predictable holdings and a single finite static portfolio. -/
theorem isLeast_superhedgingCapital (hP : ∀ z, 0 < P {z})
    (hQ : Q ∈ quoteCalibratedMartingaleMeasures (filtration T 𝓕) P (fun n ↦ lift (S n)) T
      (fun k ↦ lift (H k)) p) (Φ : ℕ → Ω → ℝ) :
    IsLeast {x | IsSuperhedge T 𝓕 S H p Φ x}
      (superhedgingPriceForGains
        (quotedGainsSubmodule (filtration T 𝓕) (fun n ↦ lift (S n)) T (fun k ↦ lift (H k)) p)
        (terminalPayoff Φ)) := by
  let _ := Fintype.ofFinite (Ω × Fin T)
  obtain ⟨ψ, θ, hψ, hK, hpay⟩ := exists_quotedSuperhedge_at_price hP hQ (terminalPayoff Φ)
  refine ⟨isSuperhedge_iff.mpr ⟨_, mem_quotedGainsSubmodule_iff.mpr ⟨ψ, θ, hψ, hK, rfl⟩, hpay⟩,
    fun x hx ↦ ?_⟩
  have hq := mem_pricingProbVectorsForGains_of_quoteCalibrated hQ
  exact csInf_le ⟨_, fun _ ⟨g, hg, hy⟩ ↦ gainPricing_le_capital hq hg hy⟩
    (isSuperhedge_iff.mp hx)

end Hedging

section StoppingGraph

variable {𝓖 : Filtration ℕ mΩ} {τ : Ω → Fin T}

private theorem measurable_notice_graph
    (hτ : IsStoppingTime 𝓖 (fun ω ↦ exerciseTime (ω, τ ω))) (n : ℕ) :
    Measurable[𝓖 n] (fun ω ↦ notice n (τ ω)) := by
  refine @measurable_to_countable' (Fin T) Ω inferInstance inferInstance (𝓖 n) _ ?_
  intro d
  let A (k : ℕ) : Set Ω := {ω | exerciseTime (ω, τ ω) ≤ (k : WithTop ℕ)}
  have hA (k : ℕ) (hk : k ≤ n) : MeasurableSet[𝓖 n] (A k) :=
    𝓖.mono hk _ (hτ k)
  by_cases hd : d.val < n
  · have he : (fun ω ↦ notice n (τ ω)) ⁻¹' {d} = A (d.val + 1) \ A d.val := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Fin.ext_iff, Set.mem_diff]
      change min (τ ω).val n = d.val ↔
        exerciseTime (ω, τ ω) ≤ ((d.val + 1 : ℕ) : WithTop ℕ) ∧
          ¬ exerciseTime (ω, τ ω) ≤ (d.val : WithTop ℕ)
      rw [exerciseTime_le, exerciseTime_le]
      change min (τ ω).val n = d.val ↔
        (τ ω).val + 1 ≤ d.val + 1 ∧ ¬ (τ ω).val + 1 ≤ d.val
      by_cases ht : (τ ω).val ≤ n
      · rw [min_eq_left ht]
        omega
      · rw [min_eq_right (by omega)]
        omega
    rw [he]
    exact (hA _ (by omega)).diff (hA _ hd.le)
  · by_cases heq : d.val = n
    · have he : (fun ω ↦ notice n (τ ω)) ⁻¹' {d} = (A n)ᶜ := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Fin.ext_iff, Set.mem_compl_iff]
        change min (τ ω).val n = d.val ↔ ¬ exerciseTime (ω, τ ω) ≤ (n : WithTop ℕ)
        rw [exerciseTime_le, heq]
        change min (τ ω).val n = n ↔ ¬ (τ ω).val + 1 ≤ n
        by_cases ht : (τ ω).val ≤ n
        · rw [min_eq_left ht]
          omega
        · rw [min_eq_right (by omega)]
          omega
      rw [he]
      exact (hA n le_rfl).compl
    · have he : (fun ω ↦ notice n (τ ω)) ⁻¹' {d} = ∅ := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Fin.ext_iff, Set.mem_empty_iff_false]
        change min (τ ω).val n = d.val ↔ False
        have hnd : n < d.val := by omega
        exact ⟨ne_of_lt ((min_le_right (τ ω).val n).trans_lt hnd), False.elim⟩
      rw [he]
      exact @MeasurableSet.empty Ω (𝓖 n)

/-- The exercise graph pulls the native information and the truncated notice at `n` back
to information in the richer filtration at `n`. -/
theorem measurable_stoppingGraph_filtration (h : 𝓕 ≤ 𝓖)
    (hτ : IsStoppingTime 𝓖 (fun ω ↦ exerciseTime (ω, τ ω))) :
    Measurable[𝓖 n, filtration T 𝓕 n] (fun ω ↦ (ω, τ ω)) := by
  change Measurable[𝓖 n, MeasurableSpace.comap (observation n) ((𝓕 n).prod inferInstance)] _
  apply measurable_comap_iff.mpr
  change Measurable[𝓖 n, (𝓕 n).prod inferInstance] (fun ω ↦ (ω, notice n (τ ω)))
  exact (measurable_id.mono le_rfl (h n)).prodMk (measurable_notice_graph hτ n)

/-- A finite-valued stopping rule gives a measurable embedding into the full state-date
space. Its graph over a measurable state event is itself measurable. -/
theorem measurableEmbedding_stoppingGraph
    (hτ : IsStoppingTime 𝓖 (fun ω ↦ exerciseTime (ω, τ ω))) :
    MeasurableEmbedding (fun ω ↦ (ω, τ ω)) := by
  have hnotice : (fun ω ↦ notice T (τ ω)) = τ :=
    funext fun ω ↦ Fin.ext (min_eq_left (τ ω).isLt.le)
  have hm : Measurable τ := hnotice ▸ (measurable_notice_graph hτ T).mono (𝓖.le T) le_rfl
  refine ⟨fun _ _ he ↦ congrArg Prod.fst he, measurable_id.prodMk hm, ?_⟩
  intro A hA
  have he : (fun ω ↦ (ω, τ ω)) '' A = Prod.fst ⁻¹' A ∩ {z | τ z.1 = z.2} := by
    ext z
    constructor
    · rintro ⟨ω, hω, rfl⟩
      exact ⟨hω, rfl⟩
    · rintro ⟨hz, hdate⟩
      exact ⟨z.1, hz, Prod.ext rfl hdate⟩
  rw [he]
  exact (measurable_fst hA).inter (measurableSet_eq_fun (hm.comp measurable_fst) measurable_snd)

/-- Pushing a prior through a stopping graph changes only its exercise coordinate. -/
theorem map_stoppingGraph_mem_liftedPriors {priors : Set (ProbabilityMeasure Ω)}
    {Q : ProbabilityMeasure Ω} (hQ : Q ∈ priors)
    (hτ : IsStoppingTime 𝓖 (fun ω ↦ exerciseTime (ω, τ ω))) :
    Q.map (fun ω ↦ (ω, τ ω)) ∈ liftedPriors T priors := by
  have hm : (Q.map (fun ω ↦ (ω, τ ω))).map Prod.fst = Q := by
    apply Subtype.ext
    change Measure.map Prod.fst (Measure.map (fun ω ↦ (ω, τ ω)) (Q : Measure Ω)) =
      (Q : Measure Ω)
    rw [Measure.map_map measurable_fst (measurableEmbedding_stoppingGraph hτ).measurable]
    exact Measure.map_id
  change (Q.map (fun ω ↦ (ω, τ ω))).map Prod.fst ∈ priors
  rwa [hm]

variable {F κ : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {S : ℕ → Ω → F} {H : κ → Ω → ℝ} {p : κ → ℝ}

/-- A native-adapted stock which remains a martingale in the richer filtration can be
traded in the canonical exercise market under the stopping-graph law. Static calibration
is preserved and the reference law is pushed along the same graph. -/
theorem map_stoppingGraph_quoteCalibrated (h : 𝓕 ≤ 𝓖) {Q : ProbabilityMeasure Ω}
    {P : Measure Ω} (hS : ∀ t ≤ T, StronglyMeasurable[𝓕 t] (S t))
    (hQ : (Q : Measure Ω) ∈ quoteCalibratedMartingaleMeasures 𝓖 P S T H p)
    (hτ : IsStoppingTime 𝓖 (fun ω ↦ exerciseTime (ω, τ ω))) :
    let R := Q.map (fun ω ↦ (ω, τ ω))
    (R : Measure (Ω × Fin T)) ∈ quoteCalibratedMartingaleMeasures (filtration T 𝓕)
      (Measure.map (fun ω ↦ (ω, τ ω)) P) (fun n ↦ lift (S n)) T (fun k ↦ lift (H k)) p := by
  let γ : Ω → Ω × Fin T := fun ω ↦ (ω, τ ω)
  let R := Q.map γ
  change (R : Measure (Ω × Fin T)) ∈ quoteCalibratedMartingaleMeasures (filtration T 𝓕)
    (Measure.map γ P) (fun n ↦ lift (S n)) T (fun k ↦ lift (H k)) p
  have hγ : MeasurableEmbedding γ := measurableEmbedding_stoppingGraph hτ
  refine ⟨⟨⟨inferInstance, hγ.absolutelyContinuous_map hQ.1.ac,
    hγ.absolutelyContinuous_map hQ.1.ac'⟩, ?_⟩, ?_⟩
  · apply martingale_min_of_integral_tradedGainsSubmodule_eq_zero_of_integrable
      (fun t ht ↦ stronglyMeasurable_lift (hS t ht))
    · intro t ht
      exact hγ.integrable_map_iff.mpr (hQ.1.integrable ht)
    · rintro _ ⟨ψ, hψ, ⟨K, hK⟩, rfl⟩
      rw [show (R : Measure (Ω × Fin T)) = Measure.map γ (Q : Measure Ω) from rfl,
        hγ.integral_map]
      exact hQ.1.integral_martingaleTransform
        (φ := fun t ω ↦ ψ t (γ ω))
        (fun t ht ↦ (hψ t ht).comp_measurable (measurable_stoppingGraph_filtration h hτ))
        ⟨K, fun t ht ω ↦ hK t ht (γ ω)⟩
  · intro k
    refine ⟨hγ.integrable_map_iff.mpr (hQ.2 k).1, ?_⟩
    rw [show (R : Measure (Ω × Fin T)) = Measure.map γ (Q : Measure Ω) from rfl,
      hγ.integral_map]
    exact (hQ.2 k).2

end StoppingGraph

end MathFinLib.Exercise
