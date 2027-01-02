/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Pricing.FTAP.FTAPOnePeriodVector
public import MathFinLib.Pricing.FTAP.GeneralSuperhedging
public import MathFinLib.Probability.Analysis.SemianalyticIntegral

import Mathlib.Probability.Kernel.RadonNikodym

/-!
# Nondominated one-period semistatic pricing

With trivial initial information, a finite vector of centered static payoffs can be appended to the
stock increment. The resulting finite-dimensional market need not have a dominating prior. A
compactness argument on portfolio directions gives, for each prior, a possibly different prior
which dominates it and already detects half-space arbitrage on the whole market. Applying the
vector FTAP to these priors gives a calibrated family, not one common reference law. A second
compactness argument selects one hedge across all priors, using the dominated superhedging theorem
only for individual priors.

## Main definitions

* `Nondominated.NoArbitrage`, `Nondominated.Superhedges`: one-period quasi-sure tests.
* `Nondominated.pricingMeasures`: integrable centring laws, each dominated by some prior.
* `Nondominated.localPricingGraph`: the history-dependent correspondence of these laws.

## Main results

* `Nondominated.noArbitrage_iff`: for directed priors, quasi-sure no arbitrage iff calibrated
  laws cover the priors.
* `Nondominated.superhedges_iff_forall_integral_le`: real-capital duality including its boundary.
* `Nondominated.directedOn_of_convex`: the usual convex-family hypothesis implies directedness.
* `Nondominated.isMeasurableAnalytic_localPricingGraph`: analyticity of the local pricing graph.
* `Nondominated.superhedges_section_iff_upperExpectation_le`: extended upper expectation gives the
  hedge threshold for a Borel continuation.
* `Nondominated.exists_nearOptimalPricingKernel`: universally measurable, near-optimal pricing laws
  for one continuation step.

## References

* [B. Bouchard and M. Nutz, *Arbitrage and duality in nondominated
  discrete-time models*][BouchardNutz2015], §§3–5.
* [H. Föllmer and A. Schied, *Stochastic Finance*][FollmerSchied], §§1.2 and 7.3.
* [D. P. Bertsekas and S. E. Shreve, *Stochastic Optimal Control*][BertsekasShreve1978],
  Proposition 7.50.

## Tags

nondominated priors, static options, superhedging, quasi-sure no arbitrage, measurable selection,
MSC 91G20, JEL G13
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology InnerProductSpace

namespace MathFinLib

/-- For a filter closed under countable intersections, the points belonging to eventually all
members of a family of closed sets form a closed set in a sequential space. -/
theorem isClosed_setOf_eventually_mem {ι A : Type*} [TopologicalSpace A] [SequentialSpace A]
    {l : Filter ι} [CountableInterFilter l] {s : ι → Set A} (hs : ∀ i, IsClosed (s i)) :
    IsClosed {a | ∀ᶠ i in l, a ∈ s i} := by
  refine IsSeqClosed.isClosed fun a _ ha hlim ↦ ?_
  exact ((eventually_countable_forall (p := fun i n ↦ a n ∈ s i)).2 ha).mono
    fun i hi ↦ (hs i).mem_of_tendsto hlim (.of_forall hi)

namespace Nondominated

variable {Ω : Type*} [MeasurableSpace Ω]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- A constant holding with nonnegative gain under every prior has zero gain under every prior.
The coordinates of `Y` may include centered static option payoffs. -/
def NoArbitrage (priors : Set (ProbabilityMeasure Ω)) (Y : Ω → F) : Prop :=
  ∀ θ : F, (∀ P ∈ priors, ∀ᵐ ω ∂(P : Measure Ω), 0 ≤ inner ℝ θ (Y ω)) →
    ∀ P ∈ priors, ∀ᵐ ω ∂(P : Measure Ω), inner ℝ θ (Y ω) = 0

/-- A single constant portfolio and cash position cover the claim under every prior. -/
def Superhedges (priors : Set (ProbabilityMeasure Ω)) (Y : Ω → F) (f : Ω → ℝ) (x : ℝ) : Prop :=
  ∃ θ : F, ∀ P ∈ priors, ∀ᵐ ω ∂(P : Measure Ω), f ω ≤ x + inner ℝ θ (Y ω)

/-- Pricing laws have finite moments of the traded gains, center them, and are absolutely
continuous with respect to some prior (not necessarily a common one). -/
def pricingMeasures (priors : Set (ProbabilityMeasure Ω)) (Y : Ω → F) :
    Set (ProbabilityMeasure Ω) :=
  {Q | Integrable Y (Q : Measure Ω) ∧ (∫ ω, Y ω ∂(Q : Measure Ω)) = 0 ∧
    ∃ R ∈ priors, (Q : Measure Ω) ≪ (R : Measure Ω)}

/-- Mixing two priors gives an allowed prior that dominates both when the family is convex. -/
theorem directedOn_of_convex {priors : Set (ProbabilityMeasure Ω)}
    (hconv : Convex ℝ≥0∞ ((fun P : ProbabilityMeasure Ω ↦ (P : Measure Ω)) '' priors)) :
    DirectedOn (fun P R : ProbabilityMeasure Ω ↦ (P : Measure Ω) ≪ (R : Measure Ω)) priors := by
  intro P hP Q hQ
  have hm : (1 / 2 : ℝ≥0∞) + 1 / 2 = 1 := ENNReal.add_halves 1
  obtain ⟨R, hR, he⟩ := convex_iff_add_mem.1 hconv
    (show (P : Measure Ω) ∈ _ from ⟨P, hP, rfl⟩)
    (show (Q : Measure Ω) ∈ _ from ⟨Q, hQ, rfl⟩) zero_le zero_le hm
  change (R : Measure Ω) = (1 / 2 : ℝ≥0∞) • (P : Measure Ω) + (1 / 2 : ℝ≥0∞) •
    (Q : Measure Ω) at he
  have hhalf : (1 / 2 : ℝ≥0∞) ≠ 0 := by norm_num
  refine ⟨R, hR, ?_, ?_⟩
  · change (P : Measure Ω) ≪ (R : Measure Ω)
    rw [he]
    exact (Measure.absolutelyContinuous_smul hhalf).trans
      (Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl))
  · change (Q : Measure Ω) ≪ (R : Measure Ω)
    rw [he]
    exact (Measure.absolutelyContinuous_smul hhalf).trans
      (Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl))

/-- Probability laws carried by a common set form a directed family under absolute continuity. -/
theorem directedOn_carriedBy (s : Set Ω) :
    DirectedOn (fun P R : ProbabilityMeasure Ω ↦ (P : Measure Ω) ≪ (R : Measure Ω))
      {P | ∀ᵐ ω ∂(P : Measure Ω), ω ∈ s} := by
  refine directedOn_of_convex (convex_iff_add_mem.2 ?_)
  rintro _ ⟨P, hP, rfl⟩ _ ⟨R, hR, rfl⟩ a b _ _ hab
  have hprob : IsProbabilityMeasure (a • (P : Measure Ω) + b • (R : Measure Ω)) := ⟨by
    simpa only [_root_.add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one] using hab⟩
  exact ⟨⟨_, hprob⟩, ae_add_measure_iff.2
    ⟨Measure.ae_smul_measure hP a, Measure.ae_smul_measure hR b⟩, rfl⟩

private def nullPortfolios (priors : Set (ProbabilityMeasure Ω)) (Y : Ω → F) : Submodule ℝ F :=
  ⨅ P : priors, OnePeriodVector.gainsKernel (P.1 : Measure Ω) Y

private lemma mem_nullPortfolios {priors : Set (ProbabilityMeasure Ω)} {Y : Ω → F} {θ : F} :
    θ ∈ nullPortfolios priors Y ↔ ∀ P ∈ priors, ∀ᵐ ω ∂(P : Measure Ω), inner ℝ θ (Y ω) = 0 := by
  simp only [nullPortfolios, Submodule.mem_iInf, OnePeriodVector.mem_gainsKernel,
    Subtype.forall, Filter.EventuallyEq, Pi.zero_apply]

section FiniteDimensional

variable [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  {priors : Set (ProbabilityMeasure Ω)} {Y : Ω → F}

omit [MeasurableSpace F] [BorelSpace F] in
private lemma exists_reference
    (hdir : DirectedOn (fun P R : ProbabilityMeasure Ω ↦ (P : Measure Ω) ≪ (R : Measure Ω)) priors)
    (hna : NoArbitrage priors Y) {P : ProbabilityMeasure Ω} (hP : P ∈ priors) :
    ∃ R ∈ priors, (P : Measure Ω) ≪ (R : Measure Ω) ∧
      OnePeriodVector.NoArbitrage (R : Measure Ω) Y ∧
      OnePeriodVector.gainsKernel (R : Measure Ω) Y = nullPortfolios priors Y := by
  let K := nullPortfolios priors Y
  let C : Set F := (Kᗮ : Set F) ∩ Metric.sphere 0 1
  let D (R : priors) : Set F := {θ | ∀ᵐ ω ∂(R.1 : Measure Ω), 0 ≤ inner ℝ θ (Y ω)}
  let : Nonempty priors := ⟨⟨P, hP⟩⟩
  have hC : IsCompact C := (isCompact_sphere 0 1).inter_left
    (Submodule.isClosed_of_finiteDimensional _)
  have hd : Directed (· ⊇ ·) D := by
    intro R R'
    obtain ⟨U, hU, hRU, hR'U⟩ := hdir R.1 R.2 R'.1 R'.2
    exact ⟨⟨U, hU⟩, fun _ h ↦ hRU.ae_le h, fun _ h ↦ hR'U.ae_le h⟩
  have hdis : Disjoint C (⋂ R, D R) := by
    refine Set.disjoint_left.2 fun θ hθ h ↦ ?_
    have hzero : θ ∈ K := mem_nullPortfolios.2 (hna θ fun R hR ↦ mem_iInter.1 h ⟨R, hR⟩)
    have he : θ = 0 := inner_self_eq_zero.1 (K.inner_right_of_mem_orthogonal hzero hθ.1)
    simpa [he] using hθ.2
  have hD (R : priors) : IsClosed (D R) :=
    isClosed_setOf_eventually_mem (l := ae (R.1 : Measure Ω))
      (s := fun ω ↦ {θ : F | 0 ≤ inner ℝ θ (Y ω)})
      (fun _ ↦ isClosed_le continuous_const (continuous_id.inner continuous_const))
  obtain ⟨R₀, hR₀⟩ := hC.elim_directed_family_closed D hD hdis hd
  obtain ⟨R, hR, hPR, hR₀R⟩ := hdir P hP R₀.1 R₀.2
  have hneg {z : F} (hz : z ∈ Kᗮ) (hzNonneg : ∀ᵐ ω ∂(R : Measure Ω), 0 ≤ inner ℝ z (Y ω)) :
      z = 0 := by
    by_contra hz₀
    have hu : ‖z‖⁻¹ • z ∈ C := ⟨Submodule.smul_mem _ _ hz, by simp [norm_smul, hz₀]⟩
    apply Set.disjoint_left.mp hR₀ hu
    change ∀ᵐ ω ∂(R₀.1 : Measure Ω), 0 ≤ inner ℝ (‖z‖⁻¹ • z) (Y ω)
    have hNonneg : ∀ᵐ ω ∂(R₀.1 : Measure Ω), 0 ≤ inner ℝ z (Y ω) := hR₀R.ae_le hzNonneg
    filter_upwards [hNonneg] with ω hω
    rw [real_inner_smul_left]
    exact mul_nonneg (inv_nonneg.2 (norm_nonneg _)) hω
  have hker {θ : F} (hθ : ∀ᵐ ω ∂(R : Measure Ω), 0 ≤ inner ℝ θ (Y ω)) : θ ∈ K := by
    obtain ⟨u, hu, z, hz, rfl⟩ := Submodule.mem_sup.1
      ((Submodule.sup_orthogonal_of_hasOrthogonalProjection (K := K)).symm ▸
        Submodule.mem_top : θ ∈ K ⊔ Kᗮ)
    have hzNonneg : ∀ᵐ ω ∂(R : Measure Ω), 0 ≤ inner ℝ z (Y ω) := by
      filter_upwards [hθ, mem_nullPortfolios.1 hu R hR] with ω hω huω
      change 0 ≤ inner ℝ (u + z) (Y ω) at hω
      rwa [inner_add_left, huω, zero_add] at hω
    simpa [hneg hz hzNonneg] using hu
  refine ⟨R, hR, hPR, fun θ hθ ↦ mem_nullPortfolios.1 (hker hθ) R hR, ?_⟩
  ext θ
  rw [OnePeriodVector.mem_gainsKernel]
  exact ⟨fun h ↦ hker (h.mono fun ω hω ↦ by simpa using hω.ge),
    fun h ↦ mem_nullPortfolios.1 h R hR⟩

/-- **One-period nondominated FTAP.** Upward directedness under absolute continuity is sufficient
(the usual convex family has this property by mixing two priors). The result applies to the joint
vector of stock returns and finitely many centered option payoffs. -/
theorem noArbitrage_iff (hY : Measurable Y)
    (hdir : DirectedOn (fun P R : ProbabilityMeasure Ω ↦
      (P : Measure Ω) ≪ (R : Measure Ω)) priors) :
    NoArbitrage priors Y ↔ ∀ P ∈ priors, ∃ Q ∈ pricingMeasures priors Y,
      (P : Measure Ω) ≪ (Q : Measure Ω) := by
  constructor
  · intro hna P hP
    obtain ⟨R, hR, hPR, hNA, -⟩ := exists_reference hdir hna hP
    obtain ⟨Q, hQ⟩ := (OnePeriodVector.ftap_one_period_vector (R : Measure Ω) Y hY).1 hNA
    exact ⟨⟨Q, hQ.isProb⟩, ⟨hQ.int, hQ.fair, R, hR, hQ.ac⟩, hPR.trans hQ.ac'⟩
  · intro h θ hθ P hP
    obtain ⟨Q, ⟨hIQ, hfair, R, hR, hQR⟩, hPQ⟩ := h P hP
    have hQ : OnePeriodVector.IsCentringMeasure (Q : Measure Ω) Y (Q : Measure Ω) :=
      ⟨⟨inferInstance, Measure.AbsolutelyContinuous.rfl, Measure.AbsolutelyContinuous.rfl⟩,
        hIQ, hfair⟩
    exact hPQ.ae_le
      (OnePeriodVector.noArbitrage_of_isEMM _ _ hY hQ θ (hQR.ae_le (hθ R hR)))

private lemma supervised_reference {R : ProbabilityMeasure Ω} (hY : Measurable Y)
    (hNA : OnePeriodVector.NoArbitrage (R : Measure Ω) Y)
    {f : Ω → ℝ} (hf : AEMeasurable f (R : Measure Ω)) {x : ℝ}
    (hx : ∀ Q, OnePeriodVector.IsCentringMeasure (R : Measure Ω) Y Q →
      Integrable f Q → ∫ ω, f ω ∂Q ≤ x) :
    (∃ Q, OnePeriodVector.IsCentringMeasure (R : Measure Ω) Y Q ∧ Integrable f Q) ∧
      ∃ θ : F, ∀ᵐ ω ∂(R : Measure Ω), f ω ≤ x + inner ℝ θ (Y ω) := by
  let J := Filtration.twoStep Ω
  let S (n : ℕ) (ω : Ω) := if n = 0 then 0 else Y ω
  have h0 : J 0 = ⊥ := Filtration.twoStep_zero Ω
  have hS0 : S 0 = 0 := by funext ω; simp [S]
  have hS1 : S 1 = Y := by funext ω; simp [S]
  have hS : StronglyAdapted J S := by
    intro n
    by_cases hn : n = 0
    · subst n; rw [hS0]; exact stronglyMeasurable_zero
    · have he : S n = Y := by funext ω; simp [S, hn]
      rw [he]
      exact hY.stronglyMeasurable.mono (Filtration.twoStep_of_ne_zero hn).ge
  have hcemm (Q : Measure Ω) : MathFinLib.IsEMM J (R : Measure Ω) S 1 Q ↔
      OnePeriodVector.IsCentringMeasure (R : Measure Ω) Y Q := by
    rw [OnePeriodVector.isEMM_one_iff_isCentringMeasure _ hS h0, hS1, hS0, sub_zero]
  obtain ⟨Q, hQ⟩ := (OnePeriodVector.ftap_one_period_vector (R : Measure Ω) Y hY).1 hNA
  have hT := (hcemm Q).2 hQ
  have hs (n : ℕ) (_ : n ≤ 1) := hS n
  let g := hf.mk f
  have hg : Measurable g := hf.measurable_mk
  have hfg : f =ᵐ[(R : Measure Ω)] g := hf.ae_eq_mk
  obtain ⟨Q', hQ', hgQ'⟩ := exists_isEMM_integrable_claim hs hT.noArbitrage hg
  obtain ⟨φ, hφ, hhedge⟩ :=
    (predictablySuperhedges_const_iff_forall_integral_le hs hT.noArbitrage hg).2 (by
      intro U hU hgU
      have hU' := (hcemm U).1 hU
      have he : f =ᵐ[U] g := hU'.ac.ae_le hfg
      rw [← integral_congr_ae he]
      exact hx U hU' ((integrable_congr he).2 hgU))
  obtain ⟨θ, hθ⟩ := stronglyMeasurable_bot_iff.mp (h0 ▸ hφ 0 Nat.zero_lt_one)
  have hQ'' := (hcemm Q').1 hQ'
  refine ⟨⟨Q', hQ'', (integrable_congr (hQ''.ac.ae_le hfg)).2 hgQ'⟩, θ, ?_⟩
  have he : ∀ᵐ ω ∂(R : Measure Ω), g ω ≤ x + inner ℝ θ (Y ω) := by
    simpa [Filter.EventuallyLE, martingaleTransform, hS0, hS1, hθ] using hhedge
  filter_upwards [he, hfg] with ω hw hgw
  rwa [hgw]

/-- **One-period nondominated semistatic superhedging.** A single constant holding works under
all priors iff every calibrated law integrating the claim values it at most at `x`. A measurable
version may be chosen separately at each prior; no common Borel version is required. -/
theorem superhedges_iff_forall_integral_le_of_aemeasurable
    (hne : priors.Nonempty) (hY : Measurable Y)
    (hdir : DirectedOn (fun P R : ProbabilityMeasure Ω ↦ (P : Measure Ω) ≪ (R : Measure Ω)) priors)
    (hNA : NoArbitrage priors Y) {f : Ω → ℝ}
    (hf : ∀ R ∈ priors, AEMeasurable f (R : Measure Ω)) {x : ℝ} :
    Superhedges priors Y f x ↔ ∀ Q ∈ pricingMeasures priors Y, Integrable f (Q : Measure Ω) →
      ∫ ω, f ω ∂(Q : Measure Ω) ≤ x := by
  constructor
  · rintro ⟨θ, hθ⟩ Q ⟨hYQ, hfair, R, hR, hQR⟩ hfQ
    have hi := Integrable.const_inner (𝕜 := ℝ) θ hYQ
    calc
      (∫ ω, f ω ∂(Q : Measure Ω)) ≤ ∫ ω, x + inner ℝ θ (Y ω) ∂(Q : Measure Ω) :=
        integral_mono_ae hfQ ((integrable_const _).add hi) (hQR.ae_le (hθ R hR))
      _ = x := by
        rw [integral_add (integrable_const _) hi, integral_inner (𝕜 := ℝ) hYQ, hfair,
          inner_zero_right, add_zero, integral_const, probReal_univ, one_smul]
  · intro hx
    obtain ⟨P, hP⟩ := hne
    obtain ⟨R₀, hR₀, -, hNA₀, hK₀⟩ := exists_reference hdir hNA hP
    let K := nullPortfolios priors Y
    let D (R : ProbabilityMeasure Ω) : Set F :=
      {θ | ∀ᵐ ω ∂(R : Measure Ω), f ω ≤ x + inner ℝ θ (Y ω)}
    have hsolve (R : ProbabilityMeasure Ω) (hR : R ∈ priors)
        (hNR : OnePeriodVector.NoArbitrage (R : Measure Ω) Y) :=
      supervised_reference hY hNR (hf R hR) (x := x) fun Q hQ hfQ ↦
        hx ⟨Q, hQ.isProb⟩ ⟨hQ.int, hQ.fair, R, hR, hQ.ac⟩ hfQ
    obtain ⟨U, hU, hfU⟩ := (hsolve R₀ hR₀ hNA₀).1
    have hNU := OnePeriodVector.noArbitrage_of_isEMM U Y hY
      (Q := U) ⟨⟨hU.isProb, Measure.AbsolutelyContinuous.rfl, Measure.AbsolutelyContinuous.rfl⟩,
        hU.int, hU.fair⟩
    have hKU : OnePeriodVector.gainsKernel U Y = K := by
      change OnePeriodVector.gainsKernel U Y = nullPortfolios priors Y
      rw [← hK₀]
      ext θ
      simp only [OnePeriodVector.mem_gainsKernel]
      exact ⟨fun h ↦ hU.ac'.ae_le h, fun h ↦ hU.ac.ae_le h⟩
    obtain ⟨m, hm, hcoercive⟩ :=
      OnePeriodVector.exists_mul_norm_le_lintegral_neg_inner hY.aemeasurable hNU
    let B : ℝ≥0∞ := ∫⁻ ω, ENNReal.ofReal (x - f ω) ∂U
    have := hU.isProb
    have hB : B ≠ ∞ := ((integrable_const x).sub hfU).lintegral_lt_top.ne
    have hbound {θ : F} (hθ : θ ∈ (Kᗮ : Set F) ∩ D R₀) : ‖θ‖ ≤ (B / m).toReal := by
      have hθU : θ ∈ (OnePeriodVector.gainsKernel U Y)ᗮ := by rw [hKU]; exact hθ.1
      have hhedge : ∀ᵐ ω ∂U, f ω ≤ x + inner ℝ θ (Y ω) := hU.ac.ae_le hθ.2
      have h : m * ENNReal.ofReal ‖θ‖ ≤ B := (hcoercive θ hθU).trans
        (lintegral_mono_ae (hhedge.mono fun _ hω ↦ ENNReal.ofReal_le_ofReal (by linarith)))
      rw [← ENNReal.ofReal_le_iff_le_toReal (ENNReal.div_ne_top hB hm)]
      exact (ENNReal.le_div_iff_mul_le (.inl hm) (.inr hB)).2 (by rwa [mul_comm])
    have hD (R : ProbabilityMeasure Ω) : IsClosed (D R) :=
      isClosed_setOf_eventually_mem (l := ae (R : Measure Ω))
        (s := fun ω ↦ {θ : F | f ω ≤ x + inner ℝ θ (Y ω)})
        (fun _ ↦ isClosed_le continuous_const
          (continuous_const.add (continuous_id.inner continuous_const)))
    let C : Set F := ((Kᗮ : Set F) ∩ Metric.closedBall 0 (B / m).toReal) ∩ D R₀
    have hC : IsCompact C := ((isCompact_closedBall 0 _).inter_left
      (Submodule.isClosed_of_finiteDimensional _)).inter_right (hD R₀)
    have hfinite (s : Finset priors) : (C ∩ ⋂ R ∈ s, D R.1).Nonempty := by
      classical
      let R₀' : priors := ⟨R₀, hR₀⟩
      let : Nonempty priors := ⟨R₀'⟩
      let : IsTrans (ProbabilityMeasure Ω)
          (fun P R ↦ (P : Measure Ω) ≪ (R : Measure Ω)) :=
        ⟨fun _ _ _ hPQ hQR ↦ hPQ.trans hQR⟩
      obtain ⟨R, hdom⟩ := hdir.directed_val.finset_le (insert R₀' s)
      have h₀ := hdom R₀' (Finset.mem_insert_self _ _)
      obtain ⟨V, hV, hRV, hNV, -⟩ := exists_reference hdir hNA R.2
      obtain ⟨a, ha⟩ := (hsolve V hV hNV).2
      obtain ⟨u, hu, z, hz, he⟩ := Submodule.mem_sup.1
        ((Submodule.sup_orthogonal_of_hasOrthogonalProjection (K := K)).symm ▸
          Submodule.mem_top : a ∈ K ⊔ Kᗮ)
      have hzV : z ∈ D V := by
        filter_upwards [ha, mem_nullPortfolios.1 hu V hV] with ω hω huω
        rwa [← he, inner_add_left, huω, zero_add] at hω
      have hz₀ : z ∈ D R₀ := (h₀.trans hRV).ae_le hzV
      exact ⟨z, ⟨⟨⟨hz, mem_closedBall_zero_iff.2 (hbound ⟨hz, hz₀⟩)⟩, hz₀⟩,
        mem_iInter₂.2 fun P hP ↦ ((hdom P (Finset.mem_insert_of_mem hP)).trans hRV).ae_le hzV⟩⟩
    obtain ⟨θ, -, hAll⟩ :=
      hC.inter_iInter_nonempty (fun R : priors ↦ D R.1) (fun R ↦ hD R.1) hfinite
    exact ⟨θ, fun R hR ↦ mem_iInter.1 hAll ⟨R, hR⟩⟩

/-- For a real Borel payoff, the one-step hedge threshold is the supremum of the values under
calibrated laws that integrate the payoff. No global bound on the payoff is needed. -/
theorem superhedges_iff_forall_integral_le (hne : priors.Nonempty) (hY : Measurable Y)
    (hdir : DirectedOn (fun P R : ProbabilityMeasure Ω ↦ (P : Measure Ω) ≪ (R : Measure Ω)) priors)
    (hNA : NoArbitrage priors Y) {f : Ω → ℝ} (hf : Measurable f) {x : ℝ} :
    Superhedges priors Y f x ↔ ∀ Q ∈ pricingMeasures priors Y, Integrable f (Q : Measure Ω) →
      ∫ ω, f ω ∂(Q : Measure Ω) ≤ x :=
  superhedges_iff_forall_integral_le_of_aemeasurable hne hY hdir hNA fun _ _ ↦ hf.aemeasurable

end FiniteDimensional

section LocalPricing

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace Ω]
  [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F]

/-- The graph of one-step pricing laws as a function of the current history. The second coordinate
is a law of the next state, not a law of the whole future path. -/
def localPricingGraph (𝒟 : Set (X × ProbabilityMeasure Ω)) (Y : X × Ω → F) :
    Set (X × ProbabilityMeasure Ω) :=
  {p | p.2 ∈ pricingMeasures {R | (p.1, R) ∈ 𝒟} (fun ω ↦ Y (p.1, ω))}

/-- The pointwise domination relation between two measurable families of probability laws
on a standard Borel space is a measurable event. -/
theorem _root_.MeasureTheory.ProbabilityMeasure.measurableSet_family_absolutelyContinuous
    {Q R : X → ProbabilityMeasure Ω} (hQ : Measurable Q) (hR : Measurable R) :
    MeasurableSet {a | (Q a : Measure Ω) ≪ (R a : Measure Ω)} := by
  let κ : Kernel (ProbabilityMeasure Ω) Ω := ⟨Subtype.val, measurable_subtype_coe⟩
  let : IsMarkovKernel κ := ⟨fun P ↦ P.2⟩
  exact Kernel.measurableSet_absolutelyContinuous (κ.comap Q hQ) (κ.comap R hR)

/-- The local martingale/calibration and domination constraints preserve analyticity of the graph.
This is the projection over the witnessing prior, rather than an assumption of an analytic dual. -/
theorem isMeasurableAnalytic_localPricingGraph {𝒟 : Set (X × ProbabilityMeasure Ω)}
    (h𝒟 : IsMeasurableAnalytic 𝒟) {Y : X × Ω → F} (hY : Measurable Y) :
    IsMeasurableAnalytic (localPricingGraph 𝒟 Y) := by
  let A := (X × ProbabilityMeasure Ω) × ProbabilityMeasure Ω
  have hprior : IsMeasurableAnalytic {p : A | (p.1.1, p.2) ∈ 𝒟} :=
    h𝒟.preimage (f := fun p : A ↦ (p.1.1, p.2)) (by fun_prop)
  have hac : MeasurableSet {p : A | (p.1.2 : Measure Ω) ≪ (p.2 : Measure Ω)} :=
    ProbabilityMeasure.measurableSet_family_absolutelyContinuous
      (measurable_snd.comp measurable_fst) measurable_snd
  have hint : MeasurableSet {p : X × ProbabilityMeasure Ω |
      ∫⁻ ω, ‖Y (p.1, ω)‖ₑ ∂(p.2 : Measure Ω) < ∞} :=
    measurableSet_lt hY.eNorm.lintegral_probabilityMeasure measurable_const
  have hfair : MeasurableSet {p : X × ProbabilityMeasure Ω |
      ∫ ω, Y (p.1, ω) ∂(p.2 : Measure Ω) = 0} :=
    measurableSet_eq_fun
      hY.stronglyMeasurable.integral_probabilityMeasure.measurable measurable_const
  have hm : Measurable (Prod.fst : A → X × ProbabilityMeasure Ω) := measurable_fst
  have h := ((hint.inter hfair).preimage hm).isMeasurableAnalytic
  convert (h.inter (hprior.inter hac.isMeasurableAnalytic)).setOf_exists using 1
  ext ⟨a, Q⟩
  simp only [localPricingGraph, pricingMeasures, mem_ofPred_eq, mem_inter_iff, mem_preimage]
  constructor
  · rintro ⟨hI, h0, R, hR, hQR⟩
    exact ⟨R, ⟨hI.2, h0⟩, hR, hQR⟩
  · rintro ⟨R, ⟨hI, h0⟩, hR, hQR⟩
    exact ⟨⟨(hY.comp measurable_prodMk_left).aestronglyMeasurable, hI⟩, h0, R, hR, hQR⟩

omit [StandardBorelSpace Ω] in
/-- If the continuation has a measurable version under each allowed prior at this history,
a finite cash level superhedges exactly when it bounds the extended upper expectation. In the
forward direction, the hedge is an integrable upper bound under every pricing law. -/
theorem superhedges_section_iff_upperExpectation_le_of_aemeasurable
    {𝒟 : Set (X × ProbabilityMeasure Ω)} {Y : X × Ω → F} (hY : Measurable Y) {f : X × Ω → ℝ}
    (a : X) (hf : ∀ R : ProbabilityMeasure Ω, (a, R) ∈ 𝒟 →
      AEMeasurable (fun ω ↦ f (a, ω)) (R : Measure Ω))
    (hne : ({R | (a, R) ∈ 𝒟} : Set (ProbabilityMeasure Ω)).Nonempty)
    (hdir : DirectedOn (fun P R : ProbabilityMeasure Ω ↦ (P : Measure Ω) ≪ (R : Measure Ω))
      {R | (a, R) ∈ 𝒟})
    (hNA : NoArbitrage {R | (a, R) ∈ 𝒟} (fun ω ↦ Y (a, ω))) {x : ℝ} :
    Superhedges {R | (a, R) ∈ 𝒟} (fun ω ↦ Y (a, ω)) (fun ω ↦ f (a, ω)) x ↔
      upperExpectation (localPricingGraph 𝒟 Y) (fun p ↦ (f p : EReal)) a ≤ (x : EReal) := by
  have hYm : Measurable (fun ω : Ω ↦ Y (a, ω)) := hY.comp measurable_prodMk_left
  constructor
  · rintro ⟨θ, hθ⟩
    change (⨆ Q, ⨆ (_ : (a, Q) ∈ localPricingGraph 𝒟 Y),
      erealIntegral (Q : Measure Ω) (fun ω ↦ (f (a, ω) : EReal))) ≤ (x : EReal)
    refine iSup_le fun Q ↦ iSup_le fun hQ ↦ ?_
    obtain ⟨hYQ, hfair, R, hR, hQR⟩ := (show
      Q ∈ pricingMeasures {R | (a, R) ∈ 𝒟} (fun ω ↦ Y (a, ω)) from hQ)
    have hi := Integrable.const_inner (𝕜 := ℝ) θ hYQ
    have hI : Integrable (fun ω ↦ x + inner ℝ θ (Y (a, ω))) (Q : Measure Ω) :=
      (integrable_const x).add hi
    have hh : ∀ᵐ ω ∂(Q : Measure Ω), f (a, ω) ≤ x + inner ℝ θ (Y (a, ω)) :=
      hQR.ae_le (hθ R hR)
    have he : (fun ω ↦ (f (a, ω) : EReal)) ≤ᵐ[(Q : Measure Ω)]
        (fun ω ↦ ((x + inner ℝ θ (Y (a, ω)) : ℝ) : EReal)) :=
      hh.mono fun _ hω ↦ EReal.coe_le_coe_iff.mpr hω
    refine (erealIntegral_mono he).trans ?_
    rw [erealIntegral_coe hI, integral_add (integrable_const _) hi, integral_inner (𝕜 := ℝ) hYQ,
      hfair, inner_zero_right, add_zero, integral_const, probReal_univ, one_smul]
  · intro h
    refine (superhedges_iff_forall_integral_le_of_aemeasurable hne hYm hdir hNA hf).2
      fun Q hQ hI ↦ ?_
    have h' := (erealIntegral_le_upperExpectation
      (f := fun p ↦ (f p : EReal)) (show (a, Q) ∈ localPricingGraph 𝒟 Y from hQ)).trans h
    rwa [erealIntegral_coe hI, EReal.coe_le_coe_iff] at h'

omit [StandardBorelSpace Ω] in
/-- The local upper expectation of a Borel continuation is the hedge threshold at that history.
This equality alone does not choose the holdings measurably. -/
theorem superhedges_section_iff_upperExpectation_le {𝒟 : Set (X × ProbabilityMeasure Ω)}
    {Y : X × Ω → F} (hY : Measurable Y) {f : X × Ω → ℝ} (hf : Measurable f)
    (a : X) (hne : ({R | (a, R) ∈ 𝒟} : Set (ProbabilityMeasure Ω)).Nonempty)
    (hdir : DirectedOn (fun P R : ProbabilityMeasure Ω ↦ (P : Measure Ω) ≪ (R : Measure Ω))
      {R | (a, R) ∈ 𝒟})
    (hNA : NoArbitrage {R | (a, R) ∈ 𝒟} (fun ω ↦ Y (a, ω))) {x : ℝ} :
    Superhedges {R | (a, R) ∈ 𝒟} (fun ω ↦ Y (a, ω)) (fun ω ↦ f (a, ω)) x ↔
      upperExpectation (localPricingGraph 𝒟 Y) (fun p ↦ (f p : EReal)) a ≤ (x : EReal) :=
  superhedges_section_iff_upperExpectation_le_of_aemeasurable hY a
    (fun _ _ ↦ (hf.comp measurable_prodMk_left).aemeasurable) hne hdir hNA

/-- One universally measurable pricing kernel selects nearly optimal laws in all nonempty
arbitrage-free directed fibres, whose dual feasibility follows from the one-period FTAP.
The usual one-step approximation is within `ε` at a finite upper expectation and above `1 / ε`
at an infinite one. This selects laws, not hedges. -/
theorem exists_nearOptimalPricingKernel [Nonempty Ω] {𝒟 : Set (X × ProbabilityMeasure Ω)}
    (h𝒟 : IsMeasurableAnalytic 𝒟) {Y : X × Ω → F} (hY : Measurable Y) {f : X × Ω → EReal}
    (hf : IsUpperSemianalytic f) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : X → ProbabilityMeasure Ω, Measurable[universalCompletion X] Q ∧
      ∀ a, (let priors := {R | (a, R) ∈ 𝒟}; priors.Nonempty ∧
        DirectedOn (fun P R : ProbabilityMeasure Ω ↦ (P : Measure Ω) ≪ (R : Measure Ω)) priors ∧
        NoArbitrage priors (fun ω ↦ Y (a, ω))) →
      Q a ∈ pricingMeasures {R | (a, R) ∈ 𝒟} (fun ω ↦ Y (a, ω)) ∧
      (upperExpectation (localPricingGraph 𝒟 Y) f a ≠ ⊤ →
        upperExpectation (localPricingGraph 𝒟 Y) f a ≤
          erealIntegral (Q a : Measure Ω) (fun ω ↦ f (a, ω)) + ε) ∧
      (upperExpectation (localPricingGraph 𝒟 Y) f a = ⊤ →
        ((ε⁻¹ : ℝ) : EReal) < erealIntegral (Q a : Measure Ω) (fun ω ↦ f (a, ω))) := by
  obtain ⟨Q, hQm, hQ⟩ := exists_selection_upperExpectation
    (isMeasurableAnalytic_localPricingGraph h𝒟 hY) hf hε
  refine ⟨Q, hQm, fun a ⟨⟨P, hP⟩, hdir, hna⟩ ↦ ?_⟩
  obtain ⟨U, hU, -⟩ := (noArbitrage_iff (hY.comp measurable_prodMk_left) hdir).1 hna P hP
  obtain ⟨hmem, -, hnear, hlarge⟩ := hQ a ⟨(a, U), hU, rfl⟩
  exact ⟨hmem, hnear, hlarge⟩

end LocalPricing

end Nondominated

end MathFinLib
