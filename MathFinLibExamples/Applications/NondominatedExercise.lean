/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib

/-!
# Nondominated digital pricing and exercise

The state space is `{-1,0,1} × [0,1]`, with all probability laws as priors. The stock starts at
zero and ends at the first coordinate. One terminal digital, paying one on the middle branch,
is quoted at `1/2`. The least cost of covering the digital is `1/2` with the quote and `1` using
only the stock. The noise coordinate is not priced, but no probability law dominates the priors
on the state space.

With a zero price increment before the exercise decision, early exercise paying `1/2` and late
exercise paying the digital both have calibrated value `1/2` on the native filtration. A signal
revealing whether the stock will be zero gives value `3/4` without breaking the stock martingale.
Its stopping graph attains the greatest calibrated value on the state/date space. The same `3/4`
is the least capital to hedge all exercise dates with one initial static portfolio.

## Main definitions

* `State`, `priors`, `move`, `digital`, `bookedReturns`: the one-step market and its static option.
* `nativeInformation`, `signalInformation`, `reward`: the two exercise information structures.

## Main results

* `no_dominating_probability`, `calibrated_family_covers_priors`: genuine nondomination and the FTAP.
* `calibrated_digital_value`, `digital_replication`, `least_digital_capital`,
  `least_dynamic_digital_capital`: exact prices and the attaining static trade.
* `historySizedForward_holdings`: calibrated upper expectations supply measurable one-step
  hedges of both forward directions, but no constant holding works with cash slack below one.
* `orderedForward_capital_iff`, `orderedForward_pricing_bound_iff`: zero is the least capital and
  the least bound on calibrated product values. Pooling the prior fibres instead forces at
  least one unit of capital.
* `orderedAmerican_quoted_capital_iff`: a quoted digital and observed notice give capital `3/4`
  for early cash versus the late digital, with a calibrated law attaining the amount.
* `orderedDirectionalDigital_book_capital_iff`: two distinct inception quotes price a digital
  paid only on the long order. The second quote has both signs after calibrating the first.
* `orderedNotice_stock_capital_iff`, `orderedNative_stock_capital_iff`,
  `orderedNotice_no_dominating_probability`: in the same ordered market, early cash versus the
  late stock payoff needs `1/2` with notice and `5/8` without it, despite the same digital quote.
  No probability law dominates the augmented product priors.
* `native_exercise_value`, `signal_market_calibrated`, `signal_exercise_value`:
  the exercise information gap.
* `greatest_calibrated_augmented_exercise_value`, `least_augmented_exercise_capital`:
  the attained value and least hedge capital in this augmented market.

## References

* [B. Bouchard and M. Nutz, *Arbitrage and duality in nondominated
  discrete-time models*][BouchardNutz2015], §3.
* [A. Aksamit, S. Deng, J. Obłój and X. Tan, *Robust pricing–hedging duality for American options
  in discrete time financial markets*][AksamitDengOblojTan2019], Example 0.1.

## Tags

nondominated priors, exercise information, semistatic hedging, digital option, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.Examples.NondominatedExercise

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace

/-- Labels `0, 1, 2` represent the down, flat and up moves; the interval is untraded noise. -/
abbrev State := Fin 3 × unitInterval

/-- All probability laws, not only laws on a finite subset of the sample space. -/
def priors : Set (ProbabilityMeasure State) := univ

/-- Discounted stock increment from zero to the down, flat or up level. -/
noncomputable def move (ω : State) : ℝ := if ω.1 = 0 then -1 else if ω.1 = 1 then 0 else 1

/-- The digital pays only when the stock finishes at zero. -/
noncomputable def digital (ω : State) : ℝ := if ω.1 = 1 then 1 else 0

/-- The joint stock and zero-cost option gains; the quote is `1/2`. -/
noncomputable def bookedReturns (ω : State) : WithLp 2 (ℝ × ℝ) :=
  WithLp.toLp 2 (move ω, digital ω - 1 / 2)

private theorem measurable_move : Measurable move :=
  (measurable_of_finite (fun s : Fin 3 ↦ if s = 0 then (-1 : ℝ) else if s = 1 then 0 else 1)).comp
    measurable_fst

private theorem measurable_digital : Measurable digital :=
  (measurable_of_finite (fun s : Fin 3 ↦ if s = 1 then (1 : ℝ) else 0)).comp measurable_fst

private theorem measurable_bookedReturns : Measurable bookedReturns :=
  (measurable_of_finite (fun s : Fin 3 ↦ WithLp.toLp 2
    (move (s, 0), digital (s, 0) - 1 / 2))).comp measurable_fst

private theorem gain_eq (θ : WithLp 2 (ℝ × ℝ)) (ω : State) :
    inner ℝ θ (bookedReturns ω) = θ.fst * move ω + θ.snd * (digital ω - 1 / 2) := by
  simp [bookedReturns, WithLp.ofLp_toLp, Real.inner_apply, mul_comm]

private noncomputable def pointLaw (ω : State) : ProbabilityMeasure State :=
  ⟨Measure.dirac ω, inferInstance⟩

private theorem priorDirected : DirectedOn (fun P R : ProbabilityMeasure State ↦
    (P : Measure State) ≪ (R : Measure State)) priors := by
  refine Nondominated.directedOn_of_convex (convex_iff_add_mem.2 ?_)
  rintro _ ⟨P, -, rfl⟩ _ ⟨R, -, rfl⟩ a b _ _ hab
  refine ⟨⟨a • (P : Measure State) + b • (R : Measure State), ⟨?_⟩⟩, mem_univ _, rfl⟩
  simpa only [Measure.add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one] using hab

private theorem qs_iff_forall {p : State → Prop} :
    (∀ P ∈ priors, ∀ᵐ ω ∂(P : Measure State), p ω) ↔ ∀ ω, p ω := by
  refine ⟨fun h ω ↦ ?_, fun h P _ ↦ ae_of_all (P : Measure State) h⟩
  have ho := h (pointLaw ω) (mem_univ _)
  change ∀ᵐ x ∂Measure.dirac ω, p x at ho
  simpa only [ae_dirac_eq, Filter.eventually_pure] using ho

/-- No probability measure dominates all the priors, even if the proposed law need not price the
stock or the option. The uncountable middle branch alone rules out domination. -/
theorem no_dominating_probability (R : ProbabilityMeasure State) :
    ¬ ∀ P ∈ priors, (P : Measure State) ≪ (R : Measure State) := by
  intro h
  let A : Set State := {ω | (R : Measure State) {ω} ≠ 0}
  have hA : A.Countable := countable_setOf_measure_singleton_ne_zero (R : Measure State)
  have hall (u : unitInterval) : ((1 : Fin 3), u) ∈ A := by
    intro hzero
    have hw := h (pointLaw (1, u)) (mem_univ _) hzero
    change Measure.dirac ((1 : Fin 3), u) {((1 : Fin 3), u)} = 0 at hw
    rw [Measure.dirac_apply_of_mem (mem_singleton _)] at hw
    exact one_ne_zero hw
  have hc : (Set.Icc (0 : ℝ) 1).Countable := by
    apply (hA.image (fun ω : State ↦ (ω.2 : ℝ))).mono
    intro u hu
    let v : unitInterval := ⟨u, hu⟩
    exact ⟨(1, v), hall v, rfl⟩
  rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Icc_real zero_lt_one] at hc
  exact Cardinal.aleph0_lt_continuum.not_ge hc

private theorem noArbitrage_booked : Nondominated.NoArbitrage priors bookedReturns := by
  intro θ hθ
  have hp := qs_iff_forall.1 hθ
  have hn := hp (0, 0)
  have h0 := hp (1, 0)
  have h1 := hp (2, 0)
  simp only [gain_eq] at hn h0 h1
  norm_num [move, digital] at hn h0 h1
  have hb : θ.snd = 0 := by linarith only [hn, h0, h1]
  have ha : θ.fst = 0 := by linarith only [hn, h1, hb]
  exact qs_iff_forall.2 fun ω ↦ by rw [gain_eq, ha, hb, zero_mul, zero_mul, add_zero]

/-- Every prior is covered by a stock martingale law which prices the digital at `1/2`. -/
theorem calibrated_family_covers_priors :
    ∀ P ∈ priors, ∃ Q ∈ Nondominated.pricingMeasures priors bookedReturns,
      (P : Measure State) ≪ (Q : Measure State) :=
  (Nondominated.noArbitrage_iff measurable_bookedReturns priorDirected).1 noArbitrage_booked

private theorem integrable_digital (Q : ProbabilityMeasure State) :
    Integrable digital (Q : Measure State) :=
  .of_bound measurable_digital.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
    by_cases h : ω.1 = 1 <;> simp [digital, h])

/-- Every calibrated law values the digital at its quote. -/
theorem calibrated_digital_value {Q : ProbabilityMeasure State}
    (hQ : Q ∈ Nondominated.pricingMeasures priors bookedReturns) :
    (∫ ω, digital ω ∂(Q : Measure State)) = 1 / 2 := by
  have hz := integral_inner (𝕜 := ℝ) hQ.1 (WithLp.toLp 2 ((0 : ℝ), (1 : ℝ)))
  simp only [hQ.2.1, inner_zero_right, gain_eq, WithLp.toLp_fst, WithLp.toLp_snd,
    Prod.fst, Prod.snd, zero_mul, one_mul, zero_add] at hz
  rw [integral_sub (integrable_digital Q) (integrable_const _), integral_const, probReal_univ,
    one_smul] at hz
  exact sub_eq_zero.mp hz

/-- Cash equal to the quote and one booked digital position replicate the digital on every path. -/
theorem digital_replication (ω : State) :
    (1 / 2 : ℝ) + inner ℝ (WithLp.toLp 2 ((0 : ℝ), (1 : ℝ))) (bookedReturns ω) = digital ω := by
  rw [gain_eq]
  change 1 / 2 + (0 * move ω + 1 * (digital ω - 1 / 2)) = digital ω
  ring

/-- The calibrated supremum is a maximum, and its level is the least quasi-sure semistatic
superhedging capital. Buying the one digital attains the hedge. -/
theorem least_digital_capital :
    IsGreatest ((fun Q : ProbabilityMeasure State ↦ ∫ ω, digital ω ∂(Q : Measure State)) ''
      Nondominated.pricingMeasures priors bookedReturns) (1 / 2) ∧
    IsLeast {x | Nondominated.Superhedges priors bookedReturns digital x} (1 / 2) := by
  let P := pointLaw (1, 0)
  obtain ⟨Q, hQ, -⟩ := calibrated_family_covers_priors P (mem_univ _)
  have hdual (x : ℝ) := Nondominated.superhedges_iff_forall_integral_le (x := x)
    ⟨P, mem_univ _⟩ measurable_bookedReturns priorDirected noArbitrage_booked measurable_digital
  refine ⟨⟨⟨Q, hQ, calibrated_digital_value hQ⟩, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro _ ⟨R, hR, rfl⟩
    exact (calibrated_digital_value hR).le
  · exact (hdual _).2 fun R hR _ ↦ (calibrated_digital_value hR).le
  · intro x hx
    exact (calibrated_digital_value hQ).ge.trans ((hdual x).1 hx Q hQ (integrable_digital Q))

/-- Without the static quote the middle branch requires the full unit of initial cash. -/
theorem least_dynamic_digital_capital :
    IsLeast {x | Nondominated.Superhedges priors move digital x} 1 := by
  refine ⟨⟨0, qs_iff_forall.2 fun ω ↦ ?_⟩, fun x ⟨θ, hθ⟩ ↦ ?_⟩
  · by_cases h : ω.1 = 1 <;> simp [digital, h]
  · simpa [move, digital] using qs_iff_forall.1 hθ (1, 0)

/-- A long or short order of one unit. -/
def forwardSize (long : Bool) : ℝ := if long then 1 else -1

/-- An order fixes the direction of a forward without revealing the terminal stock. Under the
calibrated laws each order has value zero. Positive cash slack gives one measurable rule for
both orders, but no constant holding covers both if the slack is below one. -/
theorem historySizedForward_holdings {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1) :
    (∃ H : Bool → ℝ, Measurable[universalCompletion Bool] H ∧
      ∀ (b : Bool) ω, (if b then (1 : ℝ) else -1) * move ω ≤ ε + H b * move ω) ∧
    ¬ ∃ a : ℝ, ∀ (b : Bool) ω, (if b then (1 : ℝ) else -1) * move ω ≤ ε + a * move ω := by
  let D : Set (Bool × ProbabilityMeasure State) := univ
  have hD : IsMeasurableAnalytic D := MeasurableSet.univ.isMeasurableAnalytic
  have hY : Measurable (fun p : Bool × State ↦ move p.2) :=
    measurable_move.comp measurable_snd
  have hf : Measurable (fun p : Bool × State ↦ forwardSize p.1 * move p.2) :=
    ((measurable_of_finite forwardSize).comp measurable_fst).mul hY
  have hb (p : Bool × State) : ‖move p.2‖ ≤ (1 : ℝ) := by
    simp only [move]
    split_ifs <;> norm_num
  have hNA : Nondominated.NoArbitrage priors move := by
    intro a ha
    have hs := qs_iff_forall.1 ha
    have hdown := hs (0, 0)
    have hup := hs (2, 0)
    norm_num [move, Real.inner_apply] at hdown hup
    have ha₀ : a = 0 := by linarith only [hdown, hup]
    exact qs_iff_forall.2 fun _ ↦ by simp only [ha₀, inner_zero_left]
  have hvalue (b : Bool) :
      upperExpectation (Nondominated.localPricingGraph D (fun p ↦ move p.2))
        (fun p ↦ ((forwardSize p.1 * move p.2 : ℝ) : EReal)) b ≤ ((0 : ℝ) : EReal) := by
    change (⨆ Q, ⨆ (_ : (b, Q) ∈ Nondominated.localPricingGraph D (fun p ↦ move p.2)),
      erealIntegral (Q : Measure State) (fun ω ↦ ((forwardSize b * move ω : ℝ) : EReal))) ≤ _
    refine iSup_le fun Q ↦ iSup_le fun hQ ↦ ?_
    have hP : Q ∈ Nondominated.pricingMeasures priors move := hQ
    rw [erealIntegral_coe (hP.1.const_mul _), integral_const_mul, hP.2.1, mul_zero]
  obtain ⟨H, hH, hall⟩ := Nondominated.exists_universallyMeasurable_holding_of_upperExpectation_le
    (c := fun _ : Bool ↦ 0) hD hY hf measurable_const hb
    (fun _ ↦ ⟨pointLaw (0, 0), mem_univ _⟩) (fun _ ↦ priorDirected) (fun _ ↦ hNA) hvalue hε
  have hh (b : Bool) (ω : State) : forwardSize b * move ω ≤ ε + H b * move ω := by
    refine (qs_iff_forall (p := fun u ↦ forwardSize b * move u ≤ ε + H b * move u)).1 ?_ ω
    intro P _
    simpa only [zero_add, Real.inner_apply] using hall b P (show (b, P) ∈ D from mem_univ _)
  refine ⟨⟨H, hH, hh⟩, ?_⟩
  rintro ⟨a, ha⟩
  have hlong := ha true (2, 0)
  have hshort := ha false (0, 0)
  norm_num [move] at hlong hshort
  linarith only [hlong, hshort, hε₁]

/-- The untraded noise labels an order direction by which half of the interval it lies in. -/
noncomputable def noiseOrder (ω : State) : ℝ :=
  if (ω.2 : ℝ) < 1 / 2 then 1 else -1

/-- Conditional priors allow either stock direction, but noise belongs to the observed order's
half of the interval. -/
def orderedPriors : Set (Bool × ProbabilityMeasure State) :=
  {p | ∀ᵐ ω ∂(p.2 : Measure State), noiseOrder ω = forwardSize p.1}

/-- One forward at each date. The second order depends on the noise label. -/
noncomputable def orderedForward (p : Bool × State) : ℝ :=
  forwardSize p.1 + noiseOrder p.2 * move p.2

private def orderAtom (b : Bool) (i : Fin 3) : State := (i, if b then 0 else 1)

private theorem noiseOrder_atom (b : Bool) (i : Fin 3) :
    noiseOrder (orderAtom b i) = forwardSize b := by
  cases b <;> norm_num [noiseOrder, forwardSize, orderAtom]

private theorem atom_mem_orderedPriors (b : Bool) (i : Fin 3) :
    (b, pointLaw (orderAtom b i)) ∈ orderedPriors := by
  change ∀ᵐ ω ∂Measure.dirac (orderAtom b i), noiseOrder ω = forwardSize b
  simpa only [ae_dirac_eq, Filter.eventually_pure] using noiseOrder_atom b i

private theorem noArbitrage_of_opposite_atoms {A : Type*} [MeasurableSpace A]
    [MeasurableSingletonClass A] {P : Set (ProbabilityMeasure A)} {Y : A → ℝ}
    {u d : A} (hu : (⟨Measure.dirac u, inferInstance⟩ : ProbabilityMeasure A) ∈ P)
    (hd : (⟨Measure.dirac d, inferInstance⟩ : ProbabilityMeasure A) ∈ P) (hyu : Y u = 1)
    (hyd : Y d = -1) : Nondominated.NoArbitrage P Y := by
  intro θ hθ
  have h₁ := hθ ⟨Measure.dirac u, inferInstance⟩ hu
  have h₂ := hθ ⟨Measure.dirac d, inferInstance⟩ hd
  change ∀ᵐ a ∂Measure.dirac u, 0 ≤ inner ℝ θ (Y a) at h₁
  change ∀ᵐ a ∂Measure.dirac d, 0 ≤ inner ℝ θ (Y a) at h₂
  simp only [ae_dirac_eq, Filter.eventually_pure, Real.inner_apply, hyu, hyd, mul_one,
    mul_neg, neg_nonneg] at h₁ h₂
  exact fun _ _ ↦ ae_of_all _ fun _ ↦ by rw [le_antisymm h₂ h₁, inner_zero_left]

private theorem measurable_noiseOrder : Measurable noiseOrder :=
  Measurable.ite (measurableSet_lt (continuous_subtype_val.measurable.comp measurable_snd)
    measurable_const) measurable_const measurable_const

private theorem measurable_forwardSize : Measurable forwardSize := measurable_of_finite _

private theorem measurable_orderedForward : Measurable orderedForward := by
  change Measurable (fun p : Bool × State ↦ forwardSize p.1 + noiseOrder p.2 * move p.2)
  exact (measurable_forwardSize.comp measurable_fst).add
    ((measurable_noiseOrder.comp measurable_snd).mul (measurable_move.comp measurable_snd))

private theorem isMeasurableAnalytic_orderedPriors : IsMeasurableAnalytic orderedPriors := by
  have hS : MeasurableSet {p : Bool × State | noiseOrder p.2 = forwardSize p.1} :=
    measurableSet_eq_fun (measurable_noiseOrder.comp measurable_snd)
      (measurable_forwardSize.comp measurable_fst)
  exact hS.setOf_ae_mem.isMeasurableAnalytic

private theorem directedOn_forwardPriors : DirectedOn
    (fun P R : ProbabilityMeasure Bool ↦ (P : Measure Bool) ≪ (R : Measure Bool)) univ := by
  have hU : {P : ProbabilityMeasure Bool | ∀ᵐ b ∂(P : Measure Bool), b ∈ (univ : Set Bool)} =
      univ := by
    ext P
    exact ⟨fun _ ↦ mem_univ _, fun _ ↦ ae_of_all _ fun _ ↦ mem_univ _⟩
  rw [← hU]
  exact Nondominated.directedOn_carriedBy univ

private theorem noArbitrage_forwardSize :
    Nondominated.NoArbitrage (univ : Set (ProbabilityMeasure Bool)) forwardSize :=
  noArbitrage_of_opposite_atoms (u := true) (d := false) (mem_univ _) (mem_univ _) rfl rfl

/-- With the correct prior fibres the forward is hedgeable at zero under every allowed product
law. Pooling the fibres forces capital of at least one, even with history-dependent holdings. -/
theorem orderedForward_twoStep_at_zero {ε : ℝ} (hε₁ : ε < 1) :
    (∃ a : ℝ, ∃ H : Bool → ℝ, Measurable[universalCompletion Bool] H ∧
      ∀ (P : ProbabilityMeasure Bool) (κ : Kernel Bool State) [IsMarkovKernel κ],
        (∀ᵐ b ∂(P : Measure Bool), (b, (⟨κ b, inferInstance⟩ : ProbabilityMeasure State)) ∈
          orderedPriors) →
        ∀ᵐ p ∂((P : Measure Bool) ⊗ₘ κ),
          orderedForward p ≤ inner ℝ a (forwardSize p.1) + inner ℝ (H p.1) (move p.2)) ∧
    ¬ (∃ (a : ℝ) (H : Bool → ℝ),
      ∀ (P : ProbabilityMeasure Bool) (κ : Kernel Bool State) [IsMarkovKernel κ],
        (∀ᵐ b ∂(P : Measure Bool), ∃ d,
          (d, (⟨κ b, inferInstance⟩ : ProbabilityMeasure State)) ∈ orderedPriors) →
        ∀ᵐ p ∂((P : Measure Bool) ⊗ₘ κ),
          orderedForward p ≤ ε + inner ℝ a (forwardSize p.1) + inner ℝ (H p.1) (move p.2)) := by
  have hvalue (b : Bool) :
      upperExpectation (Nondominated.localPricingGraph orderedPriors (fun p ↦ move p.2))
        (fun p ↦ (orderedForward p : EReal)) b ≤ (forwardSize b : EReal) := by
    change (⨆ Q, ⨆ (_ : (b, Q) ∈ Nondominated.localPricingGraph orderedPriors
      (fun p ↦ move p.2)), erealIntegral (Q : Measure State)
        (fun ω ↦ (orderedForward (b, ω) : EReal))) ≤ _
    refine iSup_le fun Q ↦ iSup_le fun hQ ↦ ?_
    obtain ⟨hint, hfair, R, hR, hQR⟩ := (show Q ∈ Nondominated.pricingMeasures
      {R | (b, R) ∈ orderedPriors} move from hQ)
    have hq : ∀ᵐ ω ∂(Q : Measure State), noiseOrder ω = forwardSize b := hQR.ae_le hR
    have he : (fun ω ↦ orderedForward (b, ω)) =ᵐ[(Q : Measure State)]
        (fun ω ↦ forwardSize b + forwardSize b * move ω) := by
      filter_upwards [hq] with ω hω
      rw [orderedForward, hω]
    have hmul := hint.const_mul (forwardSize b)
    have hsum := (integrable_const (μ := (Q : Measure State)) (forwardSize b)).add hmul
    rw [erealIntegral_coe ((integrable_congr he).2 hsum), integral_congr_ae he,
      integral_add (integrable_const _) hmul, integral_const_mul, hfair, mul_zero,
      add_zero, integral_const, probReal_univ, one_smul]
  have ht := Nondominated.exists_twoStep_superhedge (priors := univ)
    (Y₀ := forwardSize) (Y₁ := fun p ↦ move p.2) (c := forwardSize) (x := 0)
    isMeasurableAnalytic_orderedPriors measurable_forwardSize (measurable_move.comp measurable_snd)
    measurable_orderedForward.isUpperSemianalytic (measurable_forwardSize.mono
      le_universalCompletion le_rfl)
    ⟨⟨Measure.dirac false, inferInstance⟩, mem_univ _⟩ directedOn_forwardPriors noArbitrage_forwardSize
    (fun b ↦ ⟨pointLaw (orderAtom b 0), atom_mem_orderedPriors _ _⟩)
    (fun b ↦ Nondominated.directedOn_carriedBy {ω | noiseOrder ω = forwardSize b})
    (fun b ↦ noArbitrage_of_opposite_atoms (u := orderAtom b 2) (d := orderAtom b 0)
      (atom_mem_orderedPriors _ _) (atom_mem_orderedPriors _ _) rfl rfl)
    hvalue (fun Q hQ _ ↦ le_of_eq hQ.2.1)
  refine ⟨?_, ?_⟩
  · obtain ⟨a, H, hH, hpaste⟩ := ht
    exact ⟨a, H, hH, fun P κ _ hκ ↦ by
      simpa only [zero_add] using hpaste P (mem_univ _) κ hκ⟩
  · rintro ⟨a, H, hall⟩
    have h (b d : Bool) (i : Fin 3) :
        orderedForward (b, orderAtom d i) ≤
          ε + inner ℝ a (forwardSize b) + inner ℝ (H b) (move (orderAtom d i)) := by
      let κ := Kernel.const Bool (Measure.dirac (orderAtom d i))
      let : IsMarkovKernel κ := by dsimp only [κ]; infer_instance
      have hκ : ∀ᵐ b' ∂Measure.dirac b, ∃ e,
          (e, (⟨κ b', inferInstance⟩ : ProbabilityMeasure State)) ∈ orderedPriors := by
        refine ae_of_all _ fun b' ↦ ⟨d, ?_⟩
        have hpoint : (⟨κ b', inferInstance⟩ : ProbabilityMeasure State) =
            pointLaw (orderAtom d i) :=
          ProbabilityMeasure.toMeasure_injective (Kernel.const_apply _ _)
        rw [hpoint]
        exact atom_mem_orderedPriors d i
      have hp := hall ⟨Measure.dirac b, inferInstance⟩ κ hκ
      have hμ : (Measure.dirac b) ⊗ₘ κ = Measure.dirac (b, orderAtom d i) := by
        dsimp only [κ]
        rw [Measure.compProd_const, Measure.dirac_prod_dirac]
      change ∀ᵐ p ∂((Measure.dirac b) ⊗ₘ κ), _ at hp
      rw [hμ] at hp
      simpa only [ae_dirac_eq, Filter.eventually_pure] using hp
    have huu := h true true 2
    have hud := h true false 0
    have hdu := h false true 2
    have hdd := h false false 0
    simp only [orderedForward, noiseOrder_atom, Real.inner_apply] at huu hud hdu hdd
    norm_num [forwardSize, move, orderAtom] at huu hud hdu hdd
    linarith only [huu, hud, hdu, hdd, hε₁]

/-- With the correct conditional prior fibres, zero is the least capital for the forward.
A calibrated product taking the matching flat atom at the second step supplies the lower bound. -/
theorem orderedForward_capital_iff {x : ℝ} :
    (∃ a : ℝ, ∃ H : Bool → ℝ, Measurable[universalCompletion Bool] H ∧
      ∀ (P : ProbabilityMeasure Bool) (κ : Kernel Bool State) [IsMarkovKernel κ],
        (∀ᵐ b ∂(P : Measure Bool), (b, (⟨κ b, inferInstance⟩ : ProbabilityMeasure State))
          ∈ orderedPriors) →
        ∀ᵐ p ∂((P : Measure Bool) ⊗ₘ κ),
          orderedForward p ≤ x + inner ℝ a (forwardSize p.1) + inner ℝ (H p.1) (move p.2)) ↔
    0 ≤ x := by
  constructor
  · rintro ⟨a, H, -, h⟩
    obtain ⟨Q, hQ, -⟩ := (Nondominated.noArbitrage_iff measurable_forwardSize
      directedOn_forwardPriors).1 noArbitrage_forwardSize
        ⟨Measure.dirac false, inferInstance⟩ (mem_univ _)
    obtain ⟨P, -, hQP⟩ := hQ.2.2
    let U (b : Bool) := pointLaw (orderAtom b 1)
    have hu (b : Bool) : ∀ᵐ ω ∂(U b : Measure State), move ω = 0 := by
      change ∀ᵐ ω ∂Measure.dirac (orderAtom b 1), move ω = 0
      rw [ae_dirac_eq, Filter.eventually_pure]
      norm_num [move, orderAtom]
    obtain ⟨κ, η, _, _, hvalid, hdom⟩ := Nondominated.exists_dominated_markov_versions
      isMeasurableAnalytic_orderedPriors P ((measurable_of_finite U).mono le_universalCompletion
        le_rfl) (ae_of_all _ fun b ↦ ⟨U b, atom_mem_orderedPriors b 1, .rfl⟩)
    have hQκ : ∀ᵐ b ∂(Q : Measure Bool), κ b = (U b : Measure State) :=
      hQP.ae_le (hvalid.mono fun _ hb ↦ hb.2.1)
    have hcent : ∀ᵐ b ∂(Q : Measure Bool),
        Integrable (fun ω : State ↦ move ω) (κ b) ∧ ∫ ω, move ω ∂κ b = 0 := by
      filter_upwards [hQκ] with b hb
      rw [hb]
      exact ⟨(integrable_congr (hu b)).2 (integrable_const 0), by
        rw [integral_congr_ae (hu b), integral_zero]⟩
    have he : orderedForward =ᵐ[((Q : Measure Bool) ⊗ₘ κ)] fun p ↦ forwardSize p.1 := by
      refine Measure.ae_compProd_of_ae_ae
        (measurableSet_eq_fun measurable_orderedForward
          (measurable_forwardSize.comp measurable_fst)) ?_
      filter_upwards [hQκ] with b hb
      rw [hb]
      filter_upwards [hu b] with ω hω
      simp [orderedForward, hω]
    have hi : Integrable forwardSize (((Q : Measure Bool) ⊗ₘ κ).map Prod.fst) := by
      rw [← Measure.fst, Measure.fst_compProd]
      exact hQ.1
    have hf : Integrable orderedForward ((Q : Measure Bool) ⊗ₘ κ) :=
      (integrable_congr he).2 (hi.comp_measurable measurable_fst)
    have hh : ∀ᵐ p ∂((Q : Measure Bool) ⊗ₘ κ),
        orderedForward p ≤ x + inner ℝ a (forwardSize p.1) + inner ℝ (H p.1) (move p.2) :=
      (hdom Q hQP).ae_le (h P η (hvalid.mono fun _ hp ↦ hp.1))
    have hval := Nondominated.integral_le_of_twoStep_superhedge Q κ
      (Y₁ := fun p ↦ move p.2) hQ.1 hQ.2.1 hcent hf hh
    rwa [integral_congr_ae he, ← integral_map measurable_fst.aemeasurable hi.1,
      ← Measure.fst, Measure.fst_compProd, hQ.2.1] at hval
  · intro hx
    obtain ⟨⟨a, H, hm, hh⟩, -⟩ := orderedForward_twoStep_at_zero (ε := 0) zero_lt_one
    refine ⟨a, H, hm, fun P κ _ hk ↦ ?_⟩
    filter_upwards [hh P κ hk] with p hp
    exact hp.trans (add_le_add (le_add_of_nonneg_left hx) le_rfl)

/-- Zero is the upper value over the forward's calibrated product laws, from the two-step dual
and the computed primal capital. -/
theorem orderedForward_pricing_bound_iff {x : ℝ} :
    (∀ S ∈ Nondominated.twoStepPricingMeasures univ orderedPriors forwardSize
        (fun p ↦ move p.2), ∫ p, orderedForward p ∂(S : Measure (Bool × State)) ≤ x) ↔ 0 ≤ x := by
  have hC (p : Bool × State) : |orderedForward p| ≤ (2 : ℝ) := by
    have h₀ : |forwardSize p.1| = (1 : ℝ) := by cases p.1 <;> norm_num [forwardSize]
    have h₁ : |noiseOrder p.2| = (1 : ℝ) := by unfold noiseOrder; split <;> norm_num
    have h₂ : |move p.2| ≤ (1 : ℝ) := by unfold move; split_ifs <;> norm_num
    calc
      _ ≤ |forwardSize p.1| + |noiseOrder p.2 * move p.2| := abs_add_le _ _
      _ = 1 + |move p.2| := by rw [abs_mul, h₀, h₁, one_mul]
      _ ≤ 2 := by linarith only [h₂]
  exact (Nondominated.twoStepSuperhedges_iff_forall_integral_le (priors := univ)
    (Y₁ := fun p ↦ move p.2) isMeasurableAnalytic_orderedPriors measurable_forwardSize
    (measurable_move.comp measurable_snd)
    measurable_orderedForward.isUpperSemianalytic hC
    ⟨⟨Measure.dirac false, inferInstance⟩, mem_univ _⟩
    directedOn_forwardPriors noArbitrage_forwardSize
    (fun b ↦ ⟨pointLaw (orderAtom b 0), atom_mem_orderedPriors _ _⟩)
    (fun b ↦ Nondominated.directedOn_carriedBy {ω | noiseOrder ω = forwardSize b})
    (fun b ↦ noArbitrage_of_opposite_atoms (u := orderAtom b 2) (d := orderAtom b 0)
      (atom_mem_orderedPriors _ _) (atom_mem_orderedPriors _ _) rfl rfl)).symm.trans (by
    simpa only [Nondominated.TwoStepSuperhedges, mem_univ, true_implies, Function.comp_apply] using
      (orderedForward_capital_iff (x := x)))

private theorem orderedDigital_weighted_value_law (flatAt : Bool → Bool) :
    ∃ R ∈ Nondominated.twoStepPricingMeasures univ orderedPriors forwardSize (fun p ↦ move p.2),
      ∀ w : Bool → ℝ, (∫ p, w p.1 * digital p.2 ∂(R : Measure (Bool × State))) =
        (w false * (if flatAt false then 1 else 0) + w true * (if flatAt true then 1 else 0)) / 2 := by
  let Y₁ := fun p : Bool × State ↦ move p.2
  let a : ℝ≥0∞ := 1 / 2
  have ha : a + a = 1 := ENNReal.add_halves 1
  have haf : a ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (ha ▸ le_self_add : a ≤ 1)
  have har : a.toReal = 1 / 2 := by norm_num [a, ENNReal.toReal_div]
  let Q₀ : ProbabilityMeasure Bool := ⟨a • Measure.dirac false + a • Measure.dirac true,
    Measure.isProbabilityMeasure_smul_add ha⟩
  have hd0 : Integrable forwardSize (a • Measure.dirac false) :=
    (integrable_dirac (lt_top_iff_ne_top.2 eNorm_ne_top)).smul_measure haf
  have hd1 : Integrable forwardSize (a • Measure.dirac true) :=
    (integrable_dirac (lt_top_iff_ne_top.2 eNorm_ne_top)).smul_measure haf
  have hQ₀ : Q₀ ∈ Nondominated.pricingMeasures univ forwardSize := by
    refine ⟨?_, ?_, Q₀, mem_univ _, Measure.AbsolutelyContinuous.rfl⟩
    · change Integrable forwardSize (a • Measure.dirac false + a • Measure.dirac true)
      exact hd0.add_measure hd1
    change (∫ b, forwardSize b ∂(a • Measure.dirac false + a • Measure.dirac true)) = 0
    rw [integral_add_measure hd0 hd1, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac, har]
    norm_num [forwardSize]
  let U (flat b : Bool) : ProbabilityMeasure State := if flat then pointLaw (orderAtom b 1)
    else ⟨a • Measure.dirac (orderAtom b 0) + a • Measure.dirac (orderAtom b 2),
      Measure.isProbabilityMeasure_smul_add ha⟩
  have hallowed (flat b : Bool) : (b, U flat b) ∈ orderedPriors := by
    cases flat
    · change ∀ᵐ ω ∂(a • Measure.dirac (orderAtom b 0) + a • Measure.dirac (orderAtom b 2)),
        noiseOrder ω = forwardSize b
      exact ae_add_measure_iff.2
        ⟨Measure.ae_smul_measure (atom_mem_orderedPriors b 0) a,
          Measure.ae_smul_measure (atom_mem_orderedPriors b 2) a⟩
    · exact atom_mem_orderedPriors b 1
  have hwing (b : Bool) (k : State → ℝ) :
      (∫ ω, k ω ∂(U false b : Measure State)) =
        a.toReal • k (orderAtom b 0) + a.toReal • k (orderAtom b 2) := by
    change (∫ ω, k ω ∂(a • Measure.dirac (orderAtom b 0) + a • Measure.dirac (orderAtom b 2))) = _
    have h₀ : Integrable k (a • Measure.dirac (orderAtom b 0)) :=
      (integrable_dirac (lt_top_iff_ne_top.2 eNorm_ne_top)).smul_measure haf
    have h₂ : Integrable k (a • Measure.dirac (orderAtom b 2)) :=
      (integrable_dirac (lt_top_iff_ne_top.2 eNorm_ne_top)).smul_measure haf
    rw [integral_add_measure h₀ h₂, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
  have hcenter (flat b : Bool) : (∫ ω, move ω ∂(U flat b : Measure State)) = 0 := by
    cases flat
    · rw [hwing, har]; norm_num [move, orderAtom]
    · change (∫ ω, move ω ∂Measure.dirac (orderAtom b 1)) = 0
      rw [integral_dirac]; norm_num [move, orderAtom]
  have hvalue (flat b : Bool) :
      (∫ ω, digital ω ∂(U flat b : Measure State)) = if flat then 1 else 0 := by
    cases flat
    · rw [hwing, har]; norm_num [digital, orderAtom]
    · change (∫ ω, digital ω ∂Measure.dirac (orderAtom b 1)) = 1
      rw [integral_dirac]; norm_num [digital, orderAtom]
  let κ : Kernel Bool State := ⟨fun b ↦ U (flatAt b) b, measurable_of_finite _⟩
  letI : IsMarkovKernel κ := ⟨fun b ↦ (U (flatAt b) b).2⟩
  let R : ProbabilityMeasure (Bool × State) := ⟨(Q₀ : Measure Bool) ⊗ₘ κ, inferInstance⟩
  have hκ (b : Bool) : (b, (⟨κ b, inferInstance⟩ : ProbabilityMeasure State)) ∈
      Nondominated.localPricingGraph orderedPriors Y₁ := by
    change U (flatAt b) b ∈ Nondominated.pricingMeasures {P | (b, P) ∈ orderedPriors} move
    refine ⟨.of_bound measurable_move.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_),
      hcenter (flatAt b) b, U (flatAt b) b, hallowed (flatAt b) b, Measure.AbsolutelyContinuous.rfl⟩
    unfold move
    split_ifs <;> norm_num
  refine ⟨R, ⟨Q₀, hQ₀, κ, inferInstance, ae_of_all _ hκ, rfl, Q₀, mem_univ _,
    κ, inferInstance, ae_of_all _ (fun b ↦ hallowed (flatAt b) b),
    Measure.AbsolutelyContinuous.rfl⟩, ?_⟩
  intro w
  let f (p : Bool × State) := w p.1 * digital p.2
  have hfm : Measurable f :=
    ((measurable_of_finite w).comp measurable_fst).mul (measurable_digital.comp measurable_snd)
  have hbound (p : Bool × State) : ‖f p‖ ≤ max |w false| |w true| := by
    change ‖w p.1 * digital p.2‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul]
    have hd : |digital p.2| ≤ 1 := by unfold digital; split <;> norm_num
    refine (mul_le_mul_of_nonneg_left hd (abs_nonneg _)).trans ?_
    rw [mul_one]
    rcases p with ⟨b, ω⟩
    cases b
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hfI : Integrable f ((Q₀ : Measure Bool) ⊗ₘ κ) := by
    change Integrable f (R : Measure (Bool × State))
    exact .of_bound hfm.aestronglyMeasurable _ (ae_of_all _ hbound)
  change (∫ p, f p ∂((Q₀ : Measure Bool) ⊗ₘ κ)) = _
  rw [Measure.integral_compProd hfI]
  change (∫ b, ∫ ω, w b * digital ω ∂(U (flatAt b) b : Measure State) ∂(Q₀ : Measure Bool)) = _
  simp_rw [integral_const_mul, hvalue]
  let v (b : Bool) := w b * (if flatAt b then 1 else 0)
  have hI (b : Bool) : Integrable v (a • Measure.dirac b) :=
    (integrable_dirac (lt_top_iff_ne_top.2 eNorm_ne_top)).smul_measure haf
  change (∫ b, v b ∂(a • Measure.dirac false + a • Measure.dirac true)) = (v false + v true) / 2
  rw [integral_add_measure (hI false) (hI true), integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, har, smul_eq_mul, smul_eq_mul]
  ring

private theorem orderedDigital_value_law (flat : Bool) :
    ∃ R ∈ Nondominated.twoStepPricingMeasures univ orderedPriors forwardSize (fun p ↦ move p.2),
      (∫ p, digital p.2 ∂(R : Measure (Bool × State))) = if flat then 1 else 0 := by
  obtain ⟨R, hR, hval⟩ := orderedDigital_weighted_value_law (fun _ ↦ flat)
  refine ⟨R, hR, ?_⟩
  cases flat <;> simpa using hval (fun _ ↦ 1 : Bool → ℝ)

/-- Buying the two-step market's digital at its inception quote of `1/2` reduces its least
hedging capital from `1` to `1/2`. A matched flat conditional law values it at `1`, an equal
mix of the matched wings at `0`, and their product-law mixture calibrates it at `1/2`. -/
theorem orderedDigital_quote_lowers_capital {x : ℝ} :
    let Y₁ := fun p : Bool × State ↦ move p.2
    let f := fun p : Bool × State ↦ digital p.2
    let g := fun p ↦ f p - 1 / 2
    (Nondominated.TwoStepSuperhedges univ orderedPriors forwardSize Y₁ f x ↔ 1 ≤ x) ∧
      ((∃ h : ℝ, Nondominated.TwoStepSuperhedges univ orderedPriors forwardSize Y₁
        (fun p ↦ f p - h * g p) x) ↔ 1 / 2 ≤ x) := by
  intro Y₁ f g
  let S := Nondominated.twoStepPricingMeasures univ orderedPriors forwardSize Y₁
  have hne₁ (b : Bool) : ({R | (b, R) ∈ orderedPriors} : Set (ProbabilityMeasure State)).Nonempty :=
    ⟨pointLaw (orderAtom b 0), atom_mem_orderedPriors b 0⟩
  have hdir₁ (b : Bool) : DirectedOn (fun P R : ProbabilityMeasure State ↦
      (P : Measure State) ≪ (R : Measure State)) {R | (b, R) ∈ orderedPriors} :=
    Nondominated.directedOn_carriedBy {ω | noiseOrder ω = forwardSize b}
  have hNA₁ (b : Bool) :
      Nondominated.NoArbitrage {R | (b, R) ∈ orderedPriors} (fun ω ↦ Y₁ (b, ω)) :=
    noArbitrage_of_opposite_atoms (u := orderAtom b 2) (d := orderAtom b 0)
      (atom_mem_orderedPriors _ _) (atom_mem_orderedPriors _ _) rfl rfl
  let a : ℝ≥0∞ := 1 / 2
  have ha : a + a = 1 := ENNReal.add_halves 1
  have haf : a ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (ha ▸ le_self_add : a ≤ 1)
  have har : a.toReal = 1 / 2 := by norm_num [a, ENNReal.toReal_div]
  have hfm : Measurable f := measurable_digital.comp measurable_snd
  have hfC (p : Bool × State) : |f p| ≤ 1 := by unfold f digital; split <;> norm_num
  have hfI (R : ProbabilityMeasure (Bool × State)) : Integrable f (R : Measure (Bool × State)) :=
    .of_bound hfm.aestronglyMeasurable 1 (ae_of_all _ fun p ↦ by simpa using hfC p)
  obtain ⟨Rf, hRf, hflat⟩ := orderedDigital_value_law true
  obtain ⟨Rw, hRw, hwing'⟩ := orderedDigital_value_law false
  have hnet (R : ProbabilityMeasure (Bool × State)) :
      (∫ p, g p ∂(R : Measure (Bool × State))) =
        (∫ p, f p ∂(R : Measure (Bool × State))) - 1 / 2 := by
    change (∫ p, f p - 1 / 2 ∂(R : Measure (Bool × State))) = _
    rw [integral_sub (hfI R) (integrable_const _), integral_const, probReal_univ, one_smul]
  obtain ⟨Rc, hRc, hc⟩ := Nondominated.exists_twoStepPricingMeasures_smul_add
    isMeasurableAnalytic_orderedPriors directedOn_forwardPriors hne₁ hdir₁ hRf hRw ha
  have hprice : (∫ p, f p ∂(Rc : Measure (Bool × State))) = 1 / 2 := by
    rw [hc, integral_add_measure ((hfI Rf).smul_measure haf) ((hfI Rw).smul_measure haf),
      integral_smul_measure, integral_smul_measure, hflat, hwing', har]
    norm_num
  have hQuotes : ((∃ Q ∈ S, 0 < ∫ p, g p ∂(Q : Measure (Bool × State))) ∧
      ∃ Q ∈ S, (∫ p, g p ∂(Q : Measure (Bool × State))) < 0) := by
    refine ⟨⟨Rf, hRf, ?_⟩, ⟨Rw, hRw, ?_⟩⟩
    · rw [hnet, hflat]; norm_num
    · rw [hnet, hwing']; norm_num
  have hDg (p : Bool × State) : |g p| ≤ (1 / 2 : ℝ) := by
    unfold g f digital
    split <;> norm_num
  have hY : Measurable Y₁ := measurable_move.comp measurable_snd
  have hnonempty : (univ : Set (ProbabilityMeasure Bool)).Nonempty :=
    ⟨⟨Measure.dirac false, inferInstance⟩, mem_univ _⟩
  have hd := Nondominated.twoStepSuperhedges_iff_forall_integral_le
    isMeasurableAnalytic_orderedPriors measurable_forwardSize hY hfm.isUpperSemianalytic hfC
    hnonempty directedOn_forwardPriors noArbitrage_forwardSize hne₁ hdir₁ hNA₁ (x := x)
  have hs := Nondominated.twoStep_inception_superhedges_iff (g := g)
    isMeasurableAnalytic_orderedPriors measurable_forwardSize hY hfm.isUpperSemianalytic
    (hfm.sub measurable_const) hfC hDg hnonempty directedOn_forwardPriors noArbitrage_forwardSize
    hne₁ hdir₁ hNA₁ (Or.inr hQuotes) (x := x)
  refine ⟨hd.trans ⟨fun h ↦ ?_, fun hx Q _ ↦ ?_⟩, hs.trans ⟨fun h ↦ ?_, fun hx Q _ hz ↦ ?_⟩⟩
  · have he : (∫ p, f p ∂(Rf : Measure (Bool × State))) = 1 := by
      change (∫ p, digital p.2 ∂(Rf : Measure (Bool × State))) = 1
      exact hflat
    have hr := h Rf hRf
    rwa [he] at hr
  · refine (integral_mono_ae (hfI Q) (integrable_const 1)
      (ae_of_all _ fun p ↦ (le_abs_self _).trans (hfC p))).trans ?_
    rwa [integral_const, probReal_univ, one_smul]
  · have hz : (∫ p, g p ∂(Rc : Measure (Bool × State))) = 0 := by
      rw [hnet, hprice, sub_self]
    simpa only [hprice] using h Rc hRc hz
  · rw [hnet] at hz
    rwa [sub_eq_zero.mp hz]

private abbrev NoticedState := (Bool × Fin 2) × State

private noncomputable def orderedAmericanReward : NoticedState → ℝ :=
  Exercise.twoStepExercisePayoff (fun _ : Bool ↦ 1 / 2) (fun p ↦ digital p.2)

private noncomputable def orderedAmericanQuote (p : NoticedState) : ℝ := digital p.2 - 1 / 2

private theorem measurable_orderedAmericanReward : Measurable orderedAmericanReward := by
  change Measurable (fun p : NoticedState ↦ if p.1.2.val + 1 = 1 then 1 / 2 else digital p.2)
  have hm : Measurable (fun d : Fin 2 ↦ d.val + 1) := measurable_of_finite _
  exact Measurable.ite
    ((hm.comp (measurable_snd.comp measurable_fst)) (measurableSet_singleton 1))
    measurable_const (measurable_digital.comp measurable_snd)

private theorem abs_orderedAmericanReward_le (p : NoticedState) : |orderedAmericanReward p| ≤ 1 := by
  change |if p.1.2.val + 1 = 1 then (1 / 2 : ℝ) else digital p.2| ≤ 1
  split
  · norm_num
  · unfold digital
    split <;> norm_num

private theorem measurable_orderedAmericanQuote : Measurable orderedAmericanQuote :=
  (measurable_digital.comp measurable_snd).sub measurable_const

private theorem abs_orderedAmericanQuote_le (p : NoticedState) : |orderedAmericanQuote p| ≤ 1 / 2 := by
  unfold orderedAmericanQuote digital
  split <;> norm_num

private def orderedNoticeSection (d : Fin 2) (p : Bool × State) : NoticedState :=
  ((p.1, d), p.2)

private theorem measurable_orderedNoticeSection (d : Fin 2) :
    Measurable (orderedNoticeSection d) :=
  (measurable_fst.prodMk measurable_const).prodMk measurable_snd

private noncomputable def orderedNoticeLaw (d : Fin 2) (R : ProbabilityMeasure (Bool × State)) :
    ProbabilityMeasure NoticedState :=
  R.map (orderedNoticeSection d)

private theorem orderedNoticeLaw_mem (d : Fin 2) {R : ProbabilityMeasure (Bool × State)}
    (hR : R ∈ Nondominated.twoStepPricingMeasures univ orderedPriors forwardSize
      (fun p ↦ move p.2)) :
    orderedNoticeLaw d R ∈ Nondominated.twoStepPricingMeasures
      (Exercise.liftedPriors 2 (univ : Set (ProbabilityMeasure Bool)))
      (Exercise.twoStepPriorGraph 2 orderedPriors) (Exercise.lift forwardSize) (fun p ↦ move p.2) := by
  unfold orderedNoticeLaw orderedNoticeSection
  exact Exercise.twoStepPricingMeasures_map_section (X := Bool) (Ω := State) (F := ℝ) (G := ℝ)
    (T := 2) d (priors := univ) (𝒟 := orderedPriors) (Y₀ := forwardSize)
    (Y₁ := fun p ↦ move p.2) (S := R) measurable_forwardSize.stronglyMeasurable hR

private theorem integral_orderedNoticeLaw (d : Fin 2) (R : ProbabilityMeasure (Bool × State))
    {f : NoticedState → ℝ} (hf : Measurable f) :
    (∫ p, f p ∂(orderedNoticeLaw d R : Measure NoticedState)) =
      ∫ p, f (orderedNoticeSection d p) ∂(R : Measure (Bool × State)) := by
  change (∫ p, f p ∂Measure.map (orderedNoticeSection d) (R : Measure (Bool × State))) = _
  exact integral_map (measurable_orderedNoticeSection d).aemeasurable hf.aestronglyMeasurable

private theorem integral_orderedNoticeLaw_quote (d : Fin 2)
    (R : ProbabilityMeasure (Bool × State)) :
    (∫ p, orderedAmericanQuote p ∂(orderedNoticeLaw d R : Measure NoticedState)) =
      (∫ p, digital p.2 ∂(R : Measure (Bool × State))) - 1 / 2 := by
  rw [integral_orderedNoticeLaw d R measurable_orderedAmericanQuote]
  have hi : Integrable (fun p ↦ digital p.2) (R : Measure (Bool × State)) :=
    .of_bound (measurable_digital.comp measurable_snd).aestronglyMeasurable 1
      (ae_of_all _ fun p ↦ by unfold digital; split <;> norm_num)
  change (∫ p, digital p.2 - 1 / 2 ∂(R : Measure (Bool × State))) = _
  rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul]

private theorem orderedAmerican_notice_pair :
    let P := Exercise.liftedPriors 2 (univ : Set (ProbabilityMeasure Bool))
    let D := Exercise.twoStepPriorGraph 2 orderedPriors
    let S := Nondominated.twoStepPricingMeasures P D (Exercise.lift forwardSize)
      (fun p ↦ move p.2)
    ∃ Re ∈ S, ∃ Rl ∈ S,
      (∫ p, orderedAmericanQuote p ∂(Re : Measure NoticedState)) = -(1 / 2) ∧
      (∫ p, orderedAmericanQuote p ∂(Rl : Measure NoticedState)) = 1 / 2 ∧
      (∫ p, orderedAmericanReward p ∂(Re : Measure NoticedState)) = 1 / 2 ∧
      (∫ p, orderedAmericanReward p ∂(Rl : Measure NoticedState)) = 1 := by
  intro P D S
  obtain ⟨Rf, hRf, hflat⟩ := orderedDigital_value_law true
  obtain ⟨Rw, hRw, hwing⟩ := orderedDigital_value_law false
  refine ⟨orderedNoticeLaw 0 Rw, orderedNoticeLaw_mem 0 hRw,
    orderedNoticeLaw 1 Rf, orderedNoticeLaw_mem 1 hRf, ?_, ?_, ?_, ?_⟩
  · rw [integral_orderedNoticeLaw_quote, hwing] <;> norm_num
  · rw [integral_orderedNoticeLaw_quote, hflat] <;> norm_num
  · rw [integral_orderedNoticeLaw 0 Rw measurable_orderedAmericanReward]
    change (∫ _ : Bool × State, (1 / 2 : ℝ) ∂(Rw : Measure (Bool × State))) = _
    rw [integral_const, probReal_univ, one_smul]
  · rw [integral_orderedNoticeLaw 1 Rf measurable_orderedAmericanReward]
    exact hflat

private theorem orderedAmerican_pricing_witness :
    let P := Exercise.liftedPriors 2 (univ : Set (ProbabilityMeasure Bool))
    let D := Exercise.twoStepPriorGraph 2 orderedPriors
    let S := Nondominated.twoStepPricingMeasures P D (Exercise.lift forwardSize)
      (fun p ↦ move p.2)
    ∃ Rc ∈ S, (∫ p, orderedAmericanQuote p ∂(Rc : Measure NoticedState)) = 0 ∧
      (∫ p, orderedAmericanReward p ∂(Rc : Measure NoticedState)) = 3 / 4 := by
  intro P D S
  obtain ⟨Re, hRe, Rl, hRl, hRe_g, hRl_g, hRe_f, hRl_f⟩ := orderedAmerican_notice_pair
  have hD : IsMeasurableAnalytic D :=
    isMeasurableAnalytic_orderedPriors.preimage
      (f := fun p : (Bool × Fin 2) × ProbabilityMeasure State ↦ (p.1.1, p.2)) (by fun_prop)
  have hdir₀ := Exercise.directedOn_liftedPriors (T := 2) (by decide) directedOn_forwardPriors
  have hne₁ (b : Bool × Fin 2) :
      ({R | (b, R) ∈ D} : Set (ProbabilityMeasure State)).Nonempty :=
    ⟨pointLaw (orderAtom b.1 0), atom_mem_orderedPriors b.1 0⟩
  have hdir₁ (b : Bool × Fin 2) : DirectedOn (fun Q R : ProbabilityMeasure State ↦
      (Q : Measure State) ≪ (R : Measure State)) {R | (b, R) ∈ D} :=
    Nondominated.directedOn_carriedBy {ω | noiseOrder ω = forwardSize b.1}
  let a : ℝ≥0∞ := 1 / 2
  have ha : a + a = 1 := ENNReal.add_halves 1
  have haf : a ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (ha ▸ le_self_add : a ≤ 1)
  have har : a.toReal = 1 / 2 := by norm_num [a, ENNReal.toReal_div]
  obtain ⟨Rc, hRc, hc⟩ :=
    Nondominated.exists_twoStepPricingMeasures_smul_add hD hdir₀ hne₁ hdir₁ hRe hRl ha
  have hmixInt (k : (Bool × Fin 2) × State → ℝ) (hkm : Measurable k) {C : ℝ}
      (hk : ∀ z, |k z| ≤ C) :
      (∫ p, k p ∂(Rc : Measure _)) =
        a.toReal • (∫ p, k p ∂(Re : Measure _)) + a.toReal • (∫ p, k p ∂(Rl : Measure _)) := by
    have hi (R : ProbabilityMeasure ((Bool × Fin 2) × State)) : Integrable k (R : Measure _) :=
      .of_bound hkm.aestronglyMeasurable C (ae_of_all _ fun p ↦ by simpa using hk p)
    rw [hc, integral_add_measure ((hi Re).smul_measure haf) ((hi Rl).smul_measure haf),
      integral_smul_measure, integral_smul_measure]
  refine ⟨Rc, hRc, ?_, ?_⟩
  · rw [hmixInt orderedAmericanQuote measurable_orderedAmericanQuote abs_orderedAmericanQuote_le,
      hRe_g, hRl_g, har]
    norm_num
  · rw [hmixInt orderedAmericanReward measurable_orderedAmericanReward
      abs_orderedAmericanReward_le, hRe_f, hRl_f, har]
    norm_num

/-- In the exercise-time market, the holder can take `1/2` at date one or the digital at date
two. Buying half of the digital at inception hedges both notices for `3/4` in cash. For the
lower bound, one pricing law exercises early on the wing branch and another exercises late
on the flat branch. Their initial notice marginals are disjoint; their mixture calibrates
the quote and attains `3/4`. -/
theorem orderedAmerican_quoted_capital_iff {x : ℝ} :
    let P := Exercise.liftedPriors 2 (univ : Set (ProbabilityMeasure Bool))
    let D := Exercise.twoStepPriorGraph 2 orderedPriors
    let Y₀ := Exercise.lift (T := 2) forwardSize
    let Y₁ := fun p : (Bool × Fin 2) × State ↦ move p.2
    let f := Exercise.twoStepExercisePayoff (fun _ : Bool ↦ 1 / 2) (fun p ↦ digital p.2)
    let g := fun p : (Bool × Fin 2) × State ↦ digital p.2 - 1 / 2
    (∃ h : ℝ, Nondominated.TwoStepSuperhedges P D Y₀ Y₁ (fun p ↦ f p - h * g p) x) ↔
      3 / 4 ≤ x := by
  intro P D Y₀ Y₁ f g
  constructor
  · rintro ⟨h, hedge⟩
    obtain ⟨Rc, hRc, hc_g, hc_f⟩ := orderedAmerican_pricing_witness
    have hIf : Integrable f (Rc : Measure NoticedState) :=
      .of_bound measurable_orderedAmericanReward.aestronglyMeasurable 1
        (ae_of_all _ fun p ↦ by
          change ‖orderedAmericanReward p‖ ≤ 1
          exact (Real.norm_eq_abs _).symm ▸ abs_orderedAmericanReward_le p)
    have hIg : Integrable g (Rc : Measure NoticedState) :=
      .of_bound measurable_orderedAmericanQuote.aestronglyMeasurable (1 / 2)
        (ae_of_all _ fun p ↦ by
          change ‖orderedAmericanQuote p‖ ≤ 1 / 2
          exact (Real.norm_eq_abs _).symm ▸ abs_orderedAmericanQuote_le p)
    have he := hedge.integral_le hRc (hIf.sub (hIg.const_mul h))
    rw [integral_sub hIf (hIg.const_mul h), integral_const_mul] at he
    change (∫ p, orderedAmericanReward p ∂(Rc : Measure NoticedState)) -
      h * (∫ p, orderedAmericanQuote p ∂(Rc : Measure NoticedState)) ≤ x at he
    simpa only [hc_f, hc_g, mul_zero, sub_zero] using he
  · intro hx
    refine ⟨1 / 2, 0, fun _ ↦ 0, measurable_const, fun Q _ η _ _ ↦ ae_of_all _ fun p ↦ ?_⟩
    simp only [inner_zero_left, add_zero]
    refine le_trans ?_ hx
    change (if p.1.2.val + 1 = 1 then 1 / 2 else digital p.2) -
      1 / 2 * (digital p.2 - 1 / 2) ≤ 3 / 4
    unfold digital
    split_ifs <;> norm_num

private theorem exists_ordered_point_product {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {D : Set (X × ProbabilityMeasure State)}
    {a : X} {ω : State} (ha : (a, pointLaw ω) ∈ D) :
    ∃ (κ : Kernel X State) (_ : IsMarkovKernel κ),
      (∀ᵐ b ∂Measure.dirac a, (b, (⟨κ b, inferInstance⟩ : ProbabilityMeasure State)) ∈ D) ∧
      (Measure.dirac a) ⊗ₘ κ = Measure.dirac (a, ω) := by
  let κ := Kernel.const X (Measure.dirac ω)
  letI : IsMarkovKernel κ := by dsimp [κ]; infer_instance
  refine ⟨κ, inferInstance, ?_, ?_⟩
  · simp only [ae_dirac_eq, Filter.eventually_pure]
    have he : (⟨κ a, inferInstance⟩ : ProbabilityMeasure State) = pointLaw ω :=
      ProbabilityMeasure.toMeasure_injective (Kernel.const_apply _ _)
    rwa [he]
  · dsimp only [κ]
    rw [Measure.compProd_const, Measure.dirac_prod_dirac]

private theorem ordered_at_atom {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    {P : Set (ProbabilityMeasure X)} {D : Set (X × ProbabilityMeasure State)}
    {f : X × State → Prop}
    (hf : ∀ Q ∈ P, ∀ (κ : Kernel X State) [IsMarkovKernel κ],
      (∀ᵐ b ∂(Q : Measure X), (b, (⟨κ b, inferInstance⟩ : ProbabilityMeasure State)) ∈ D) →
      ∀ᵐ p ∂((Q : Measure X) ⊗ₘ κ), f p)
    {a : X} (hP : (⟨Measure.dirac a, inferInstance⟩ : ProbabilityMeasure X) ∈ P)
    {ω : State} (ha : (a, pointLaw ω) ∈ D) : f (a, ω) := by
  obtain ⟨κ, hmarkov, hκ, hμ⟩ := exists_ordered_point_product ha
  letI : IsMarkovKernel κ := hmarkov
  have he := hf ⟨Measure.dirac a, inferInstance⟩ hP κ hκ
  change ∀ᵐ p ∂((Measure.dirac a) ⊗ₘ κ), f p at he
  simpa only [hμ, ae_dirac_eq, Filter.eventually_pure] using he

/-- Net payoffs of the digital quoted at `1/2` and its order-signed payoff quoted at zero. -/
noncomputable def orderedDigitalBook (i : Fin 2) (p : Bool × State) : ℝ :=
  if i = 0 then digital p.2 - 1 / 2 else forwardSize p.1 * digital p.2

/-- Pay twice the digital on the long order and zero on the short order. -/
noncomputable def orderedDirectionalDigital (p : Bool × State) : ℝ :=
  digital p.2 + forwardSize p.1 * digital p.2

private theorem measurable_orderedDigitalBook (i : Fin 2) : Measurable (orderedDigitalBook i) := by
  have hd := measurable_digital.comp (measurable_snd : Measurable (Prod.snd : Bool × State → State))
  change Measurable (fun p : Bool × State ↦
    if i = 0 then digital p.2 - 1 / 2 else forwardSize p.1 * digital p.2)
  split_ifs
  · exact hd.sub (measurable_const (a := (1 / 2 : ℝ)))
  · exact (measurable_forwardSize.comp measurable_fst).mul hd

private theorem abs_orderedDigitalBook_le (i : Fin 2) (p : Bool × State) :
    |orderedDigitalBook i p| ≤ 1 := by
  rcases p with ⟨b, ω⟩
  cases b <;> unfold orderedDigitalBook digital forwardSize <;> split_ifs <;> norm_num

private theorem orderedDigitalBook_value_law (flatAt : Bool → Bool) :
    ∃ Q ∈ Nondominated.twoStepPricingMeasures univ orderedPriors forwardSize (fun p ↦ move p.2),
      let e (b : Bool) : ℝ := if flatAt b then 1 else 0
      (∫ p, orderedDigitalBook 0 p ∂(Q : Measure (Bool × State))) = (e false + e true) / 2 - 1 / 2 ∧
      (∫ p, orderedDigitalBook 1 p ∂(Q : Measure (Bool × State))) = (-e false + e true) / 2 := by
  obtain ⟨Q, hQ, hvalue⟩ := orderedDigital_weighted_value_law flatAt
  refine ⟨Q, hQ, ?_⟩
  intro e
  have hd : Integrable (fun p ↦ digital p.2) (Q : Measure (Bool × State)) :=
    .of_bound (measurable_digital.comp measurable_snd).aestronglyMeasurable 1
      (ae_of_all _ fun p ↦ by unfold digital; split <;> norm_num)
  constructor
  · change (∫ p, digital p.2 - 1 / 2 ∂(Q : Measure (Bool × State))) = _
    rw [integral_sub hd (integrable_const _), integral_const, probReal_univ, one_smul]
    have hu := hvalue (fun _ ↦ 1)
    simpa only [one_mul, e] using congrArg (fun x : ℝ ↦ x - 1 / 2) hu
  · change (∫ p, forwardSize p.1 * digital p.2 ∂(Q : Measure (Bool × State))) = _
    have hw := hvalue forwardSize
    change (∫ p, forwardSize p.1 * digital p.2 ∂(Q : Measure (Bool × State))) =
      ((-1) * e false + 1 * e true) / 2 at hw
    simpa only [neg_one_mul, one_mul] using hw

/-- The whole two-quote book is used to price the digital paid on a long order. The first quote
allows opposite deviations under the flat and wing laws. Once it is matched, choosing the flat
branch at only one order gives both signs for the second quote. Both quotes fix the value at
`1/2`, which is attained as a hedge threshold. -/
theorem orderedDirectionalDigital_book_capital_iff {x : ℝ} :
    (∃ h : Fin 2 → ℝ, Nondominated.TwoStepSuperhedges univ orderedPriors forwardSize
      (fun p ↦ move p.2) (fun p ↦ orderedDirectionalDigital p - ∑ i, h i * orderedDigitalBook i p) x) ↔
      1 / 2 ≤ x := by
  have hf : Measurable orderedDirectionalDigital :=
    (measurable_digital.comp measurable_snd).add
      ((measurable_forwardSize.comp measurable_fst).mul (measurable_digital.comp measurable_snd))
  have hfC (p : Bool × State) : |orderedDirectionalDigital p| ≤ 2 := by
    rcases p with ⟨b, ω⟩
    cases b <;> unfold orderedDirectionalDigital digital forwardSize <;> split_ifs <;> norm_num
  have hdual := Nondominated.twoStep_inception_book_superhedges_iff (g := orderedDigitalBook)
    (priors := univ) (Y₁ := fun p ↦ move p.2)
    isMeasurableAnalytic_orderedPriors measurable_forwardSize (measurable_move.comp measurable_snd)
    hf.isUpperSemianalytic measurable_orderedDigitalBook hfC
    abs_orderedDigitalBook_le ⟨⟨Measure.dirac false, inferInstance⟩, mem_univ _⟩
    directedOn_forwardPriors noArbitrage_forwardSize
    (fun b ↦ ⟨pointLaw (orderAtom b 0), atom_mem_orderedPriors b 0⟩)
    (fun b ↦ Nondominated.directedOn_carriedBy {ω | noiseOrder ω = forwardSize b})
    (fun b ↦ noArbitrage_of_opposite_atoms (u := orderAtom b 2) (d := orderAtom b 0)
      (atom_mem_orderedPriors _ _) (atom_mem_orderedPriors _ _) rfl rfl) (x := x) (by
    intro i
    by_cases hi : i = 0
    · subst i
      obtain ⟨Qf, hQf, hf₀, _⟩ := orderedDigitalBook_value_law (fun _ ↦ true)
      obtain ⟨Qw, hQw, hw₀, _⟩ := orderedDigitalBook_value_law (fun _ ↦ false)
      refine Or.inr ⟨⟨Qf, ⟨hQf, ?_⟩, ?_⟩, ⟨Qw, ⟨hQw, ?_⟩, ?_⟩⟩
      · exact fun j hj ↦ (Nat.not_lt_zero j.val hj).elim
      · rw [hf₀]; norm_num
      · exact fun j hj ↦ (Nat.not_lt_zero j.val hj).elim
      · rw [hw₀]; norm_num
    · have hi₁ : i = 1 := by fin_cases i <;> simp_all
      subst i
      obtain ⟨Qp, hQp, hp₀, hp₁⟩ := orderedDigitalBook_value_law id
      obtain ⟨Qn, hQn, hn₀, hn₁⟩ := orderedDigitalBook_value_law (fun b ↦ !b)
      have hj₀ (j : Fin 2) (hj : j < 1) : j = 0 := by fin_cases j <;> simp_all
      refine Or.inr ⟨⟨Qp, ⟨hQp, ?_⟩, ?_⟩, ⟨Qn, ⟨hQn, ?_⟩, ?_⟩⟩
      · intro j hj; rw [hj₀ j hj, hp₀]; norm_num
      · rw [hp₁]; norm_num
      · intro j hj; rw [hj₀ j hj, hn₀]; norm_num
      · rw [hn₁]; norm_num)
  constructor
  · rintro ⟨h, a, H, -, hh⟩
    have hm (b : Bool) (i : Fin 3) :
        orderedDirectionalDigital (b, orderAtom b i) - ∑ j, h j * orderedDigitalBook j
          (b, orderAtom b i) ≤ x + a * forwardSize b + H b * move (orderAtom b i) := by
      simpa only [Real.inner_apply, Prod.fst, Prod.snd] using
        ordered_at_atom hh (mem_univ _) (atom_mem_orderedPriors b i)
    have hb (b : Bool) : (1 + forwardSize b) / 2 - h 1 * (forwardSize b / 2) ≤
        x + a * forwardSize b := by
      have hd := hm b 0
      have hf' := hm b 1
      have hu := hm b 2
      cases b <;>
        norm_num [orderedDirectionalDigital, orderedDigitalBook, Fin.sum_univ_two,
          forwardSize, orderAtom, digital, move] at hd hf' hu ⊢ <;>
        linarith only [hd, hf', hu]
    have hp := hb true
    have hn := hb false
    norm_num [forwardSize] at hp hn
    linarith only [hp, hn]
  · intro hx
    refine hdual.2 fun Q _ hz ↦ ?_
    have hI (i : Fin 2) : Integrable (orderedDigitalBook i) (Q : Measure (Bool × State)) :=
      .of_bound (measurable_orderedDigitalBook i).aestronglyMeasurable 1
        (ae_of_all _ fun p ↦ by simpa only [Real.norm_eq_abs] using abs_orderedDigitalBook_le i p)
    have he (p : Bool × State) :
        orderedDirectionalDigital p = (1 / 2 + orderedDigitalBook 0 p) + orderedDigitalBook 1 p := by
      change digital p.2 + forwardSize p.1 * digital p.2 =
        (1 / 2 + (digital p.2 - 1 / 2)) + forwardSize p.1 * digital p.2
      ring
    have hconst : Integrable (fun _ : Bool × State ↦ (1 / 2 : ℝ)) (Q : Measure (Bool × State)) :=
      integrable_const _
    have hsum : Integrable (fun p ↦ (1 / 2 : ℝ) + orderedDigitalBook 0 p) (Q : Measure _) :=
      hconst.add (hI 0)
    rw [integral_congr_ae (ae_of_all _ he), integral_add hsum (hI 1),
      integral_add hconst (hI 0), integral_const, probReal_univ, one_smul,
      hz 0, hz 1, add_zero, add_zero]
    exact hx

/-- With exercise notice, hold one stock for late settlement and none for early settlement.
The shared digital position is allowed, but cannot reduce capital below `1/2`: combine
the early-notice inequalities with weights that cancel the stock gains and quote deviation. -/
theorem orderedNotice_stock_capital_iff {x : ℝ} :
    let P := Exercise.liftedPriors 2 (univ : Set (ProbabilityMeasure Bool))
    let D := Exercise.twoStepPriorGraph 2 orderedPriors
    let f := Exercise.twoStepExercisePayoff (fun _ : Bool ↦ 1 / 2) (fun p ↦ move p.2)
    (∃ h : ℝ, Nondominated.TwoStepSuperhedges P D (Exercise.lift forwardSize) (fun p ↦ move p.2)
      (fun p ↦ f p - h * (digital p.2 - 1 / 2)) x) ↔ 1 / 2 ≤ x := by
  intro P D f
  constructor
  · rintro ⟨h, a, H, -, hh⟩
    have hm (b : Bool) (i : Fin 3) :
        (1 / 2 : ℝ) - h * (digital (orderAtom b i) - 1 / 2) ≤
          x + a * forwardSize b + H (b, 0) * move (orderAtom b i) := by
      have hP : (⟨Measure.dirac (b, 0), inferInstance⟩ : ProbabilityMeasure (Bool × Fin 2)) ∈ P :=
        mem_univ _
      have hD : ((b, 0), pointLaw (orderAtom b i)) ∈ D :=
        atom_mem_orderedPriors b i
      have he := ordered_at_atom hh hP hD
      simp only [Real.inner_apply, Exercise.lift, Prod.fst, Prod.snd] at he
      exact he
    have hb (b : Bool) : (1 / 2 : ℝ) ≤ x + a * forwardSize b := by
      have hd := hm b 0
      have hf := hm b 1
      have hu := hm b 2
      norm_num [digital, move, orderAtom] at hd hf hu
      linarith only [hd, hf, hu]
    have htrue := hb true
    have hfalse := hb false
    norm_num [forwardSize] at htrue hfalse
    linarith only [htrue, hfalse]
  · intro hx
    let H (b : Bool × Fin 2) : ℝ := if b.2 = 0 then 0 else 1
    refine ⟨0, 0, H, (measurable_of_finite H).mono le_universalCompletion le_rfl,
      fun Q _ κ _ _ ↦ ae_of_all _ fun p ↦ ?_⟩
    rcases p with ⟨⟨b, d⟩, ω⟩
    simp only [Real.inner_apply, Exercise.lift, Prod.fst, Prod.snd]
    change (if d.val + 1 = 1 then (1 / 2 : ℝ) else move ω) -
      0 * (digital ω - 1 / 2) ≤ x + 0 * forwardSize b + H (b, d) * move ω
    fin_cases d <;> norm_num [H] <;> linarith only [hx]

/-- In the same ordered market, a second stock holding that ignores the notice must cover the
larger of the two rewards on each path. Its least capital is `5/8` with the same digital quote. -/
theorem orderedNative_stock_capital_iff {x : ℝ} :
    (∃ h : ℝ, Nondominated.TwoStepSuperhedges univ orderedPriors forwardSize (fun p ↦ move p.2)
      (fun p ↦ max (1 / 2) (move p.2) - h * (digital p.2 - 1 / 2)) x) ↔ 5 / 8 ≤ x := by
  constructor
  · rintro ⟨h, a, H, -, hh⟩
    have hm (b : Bool) (i : Fin 3) :
        max (1 / 2) (move (orderAtom b i)) - h * (digital (orderAtom b i) - 1 / 2) ≤
          x + a * forwardSize b + H b * move (orderAtom b i) := by
      simpa only [Real.inner_apply, Prod.fst, Prod.snd] using
        ordered_at_atom hh (mem_univ _) (atom_mem_orderedPriors b i)
    have hb (b : Bool) : (5 / 8 : ℝ) ≤ x + a * forwardSize b := by
      have hd := hm b 0
      have hf := hm b 1
      have hu := hm b 2
      norm_num [digital, move, orderAtom, max_def] at hd hf hu
      linarith only [hd, hf, hu]
    have htrue := hb true
    have hfalse := hb false
    norm_num [forwardSize] at htrue hfalse
    linarith only [htrue, hfalse]
  · intro hx
    refine ⟨-(1 / 4), 0, fun _ ↦ 1 / 4, measurable_const,
      fun Q _ κ _ _ ↦ ae_of_all _ fun p ↦ ?_⟩
    rcases p with ⟨b, i, u⟩
    simp only [Real.inner_apply, Prod.fst, Prod.snd]
    change max (1 / 2) (move (i, u)) - (-(1 / 4)) * (digital (i, u) - 1 / 2) ≤
      x + 0 * forwardSize b + (1 / 4) * move (i, u)
    fin_cases i <;> norm_num [move, digital, max_def] <;> linarith only [hx]

/-- The very product priors used to price both notices are nondominated. Even the early notice
on the long order allows a distinct atom at every noise point in `[0,1/4]`. -/
theorem orderedNotice_no_dominating_probability
    (R : ProbabilityMeasure ((Bool × Fin 2) × State)) :
    ¬ ∀ Q ∈ Exercise.liftedPriors 2 (univ : Set (ProbabilityMeasure Bool)),
      ∀ (κ : Kernel (Bool × Fin 2) State) [IsMarkovKernel κ],
      (∀ᵐ b ∂(Q : Measure (Bool × Fin 2)), (b, (⟨κ b, inferInstance⟩ : ProbabilityMeasure State)) ∈
        Exercise.twoStepPriorGraph 2 orderedPriors) →
      (Q : Measure (Bool × Fin 2)) ⊗ₘ κ ≪ (R : Measure ((Bool × Fin 2) × State)) := by
  intro h
  let A := {p : NoticedState | (R : Measure NoticedState) {p} ≠ 0}
  have hA : A.Countable := countable_setOf_measure_singleton_ne_zero (R : Measure NoticedState)
  have hcount : (Icc (0 : ℝ) (1 / 4)).Countable := by
    refine (hA.image (fun p : NoticedState ↦ (p.2.2 : ℝ))).mono ?_
    intro u hu
    have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1, hu.2.trans (by norm_num)⟩
    let ω : State := (1, ⟨u, hu'⟩)
    let a : Bool × Fin 2 := (true, 0)
    have hz : noiseOrder ω = forwardSize true := by
      have hu₀ : u < (1 / 2 : ℝ) := hu.2.trans_lt (by norm_num)
      change (if u < (1 / 2 : ℝ) then 1 else -1) = (1 : ℝ)
      rw [if_pos hu₀]
    have ha : (a, pointLaw ω) ∈ Exercise.twoStepPriorGraph 2 orderedPriors := by
      change ∀ᵐ v ∂Measure.dirac ω, noiseOrder v = forwardSize true
      simpa only [ae_dirac_eq, Filter.eventually_pure] using hz
    obtain ⟨κ, hmarkov, hκ, hμ⟩ := exists_ordered_point_product ha
    letI : IsMarkovKernel κ := hmarkov
    refine ⟨(a, ω), ?_, rfl⟩
    intro hnull
    have hd := h ⟨Measure.dirac a, inferInstance⟩ (mem_univ _) κ hκ hnull
    change ((Measure.dirac a) ⊗ₘ κ) {(a, ω)} = 0 at hd
    rw [hμ, Measure.dirac_apply_of_mem (mem_singleton _)] at hd
    exact one_ne_zero hd
  rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Icc_real (by norm_num)] at hcount
  exact Cardinal.aleph0_lt_continuum.not_ge hcount

section Exercise

/-- The intermediate information is revealed at date one, and the full state at date two. -/
def information (m M : MeasurableSpace State) (hM : M ≤ m) : Filtration ℕ m where
  seq n := if n = 0 then ⊥ else if n = 1 then M else m
  mono' i j hij := by
    by_cases hi : i = 0
    · simp [hi]
    · have hj : j ≠ 0 := by omega
      by_cases hj' : j = 1
      · have hi' : i = 1 := by omega
        simp [hi, hj, hi', hj']
      · by_cases hi' : i = 1 <;> simp [hi, hj, hi', hj', hM]
  le' n := by by_cases h0 : n = 0 <;> by_cases h1 : n = 1 <;> simp [h0, h1, hM]

/-- There is no native information before the terminal stock move. -/
def nativeInformation : Filtration ℕ (inferInstance : MeasurableSpace State) :=
  information Prod.instMeasurableSpace ⊥ bot_le

private theorem nativeInformation_one : nativeInformation 1 = ⊥ := rfl

/-- Whether the state lies on the zero stock-increment branch. -/
def flat (ω : State) : Bool := decide (ω.1 = 1)

/-- Date-one information is the middle-branch signal, not the up/down sign. -/
def signalInformation : Filtration ℕ (inferInstance : MeasurableSpace State) :=
  information Prod.instMeasurableSpace (MeasurableSpace.comap flat inferInstance) (by
    have hm : Measurable flat :=
      (measurable_of_finite (fun s : Fin 3 ↦ decide (s = 1))).comp measurable_fst
    exact hm.comap_le)

private theorem signalInformation_one :
    signalInformation 1 = MeasurableSpace.comap flat inferInstance := rfl

private theorem nativeInformation_le_signalInformation : nativeInformation ≤ signalInformation := by
  intro n
  by_cases h0 : n = 0 <;> by_cases h1 : n = 1 <;>
    simp [nativeInformation, signalInformation, information, h0, h1]

/-- Early exercise pays `1/2`; at the terminal date it pays the digital. -/
noncomputable def reward (n : ℕ) (ω : State) : ℝ := if n = 1 then 1 / 2 else digital ω

/-- The stock stays at zero until date two. -/
noncomputable def stock (n : ℕ) (ω : State) : ℝ := if n < 2 then 0 else move ω

private theorem stock_zero (n : ℕ) (hn : n < 2) : stock n = 0 :=
  funext fun _ ↦ by simp [stock, hn]

private theorem stock_terminal (n : ℕ) (hn : ¬ n < 2) : stock n = move :=
  funext fun _ ↦ by simp [stock, hn]

private theorem stock_native_adapted (n : ℕ) : StronglyMeasurable[nativeInformation n] (stock n) := by
  by_cases hn : n < 2
  · rw [stock_zero n hn]
    exact stronglyMeasurable_zero
  · have h0 : n ≠ 0 := by omega
    have h1 : n ≠ 1 := by omega
    have hspace : nativeInformation n = (Prod.instMeasurableSpace : MeasurableSpace State) := by
      change (if n = 0 then ⊥ else if n = 1 then ⊥ else Prod.instMeasurableSpace) = _
      rw [if_neg h0, if_neg h1]
    rw [stock_terminal n hn, hspace]
    exact measurable_move.stronglyMeasurable

private theorem stock_transform (φ : ℕ → State → ℝ) (ω : State) :
    martingaleTransform φ stock 2 ω = φ 2 ω * move ω := by
  simp [martingaleTransform_real, Finset.sum_range_succ, stock]

private theorem integrable_move (Q : ProbabilityMeasure State) : Integrable move (Q : Measure State) :=
  .of_bound measurable_move.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
    by_cases h0 : ω.1 = 0 <;> by_cases h1 : ω.1 = 1 <;> simp [move, h0, h1])

/-- The signal is martingale-compatible: on its flat branch the increment is zero and on the
other branch its total integral is already zero. The same laws still calibrate the quote. -/
theorem signal_market_calibrated {Q : ProbabilityMeasure State}
    (hQ : Q ∈ Nondominated.pricingMeasures priors bookedReturns) :
    (Q : Measure State) ∈ quoteCalibratedMartingaleMeasures signalInformation (Q : Measure State)
      stock 2 (fun _ : Unit ↦ digital) (fun _ ↦ 1 / 2) := by
  have hmove : ∫ ω, move ω ∂(Q : Measure State) = 0 := by
    have hz := integral_inner (𝕜 := ℝ) hQ.1 (WithLp.toLp 2 ((1 : ℝ), (0 : ℝ)))
    simpa only [hQ.2.1, inner_zero_right, gain_eq, WithLp.toLp_fst, WithLp.toLp_snd,
      Prod.fst, Prod.snd, zero_mul, one_mul, add_zero] using hz
  refine ⟨⟨⟨inferInstance, Measure.AbsolutelyContinuous.rfl, Measure.AbsolutelyContinuous.rfl⟩, ?_⟩,
    fun _ ↦ ⟨integrable_digital Q, calibrated_digital_value hQ⟩⟩
  apply martingale_min_of_integral_tradedGainsSubmodule_eq_zero_of_integrable
    (𝓕 := signalInformation) (S := stock) (T := 2) (Q := (Q : Measure State))
  · exact fun n _ ↦ (stock_native_adapted n).mono (nativeInformation_le_signalInformation n)
  · intro n _
    by_cases hn : n < 2
    · rw [stock_zero n hn]
      exact integrable_const 0
    · rw [stock_terminal n hn]
      exact integrable_move Q
  · rintro g ⟨φ, hφ, -, rfl⟩
    let b : State := (0, 0)
    have hsec := (hφ 1 (by omega)).measurable
    rw [signalInformation_one] at hsec
    have hB := hsec (measurableSet_singleton (φ 2 b))
    obtain ⟨A, -, hA⟩ := MeasurableSpace.measurableSet_comap.mp hB
    have hb : b ∈ φ 2 ⁻¹' {φ 2 b} := mem_singleton _
    rw [← hA] at hb
    have heq (ω : State) : martingaleTransform φ stock 2 ω = φ 2 b * move ω := by
      rw [stock_transform]
      by_cases h : ω.1 = 1
      · simp [move, h]
      · have hm : ω ∈ φ 2 ⁻¹' {φ 2 b} := by
          rw [← hA]
          change flat ω ∈ A
          have hh : flat ω = flat b := by simp [flat, b, h]
          rw [hh]
          exact hb
        rw [show φ 2 ω = φ 2 b from hm]
    simp_rw [heq]
    rw [integral_const_mul, hmove, mul_zero]

private theorem early_iff (ω : State) (d : Fin 2) :
    Exercise.exerciseTime (ω, d) ≤ ((1 : ℕ) : WithTop ℕ) ↔ d = 0 := by
  rw [Exercise.exerciseTime_le]
  change d.val + 1 ≤ 1 ↔ d = 0
  fin_cases d <;> decide

/-- Every native stopping rule has calibrated exercise value `1/2`: its date-one exercise event
is trivial, so it cannot switch depending on the terminal digital. -/
theorem native_exercise_value {Q : ProbabilityMeasure State}
    (hQ : Q ∈ Nondominated.pricingMeasures priors bookedReturns) {τ : State → Fin 2}
    (hτ : IsStoppingTime nativeInformation (fun ω ↦ Exercise.exerciseTime (ω, τ ω))) :
    (∫ ω, Exercise.terminalPayoff reward (ω, τ ω) ∂(Q : Measure State)) = 1 / 2 := by
  have hset : MeasurableSet[⊥] {ω : State | τ ω = 0} := by
    have h := hτ 1
    rw [nativeInformation_one] at h
    have he : {ω : State | Exercise.exerciseTime (ω, τ ω) ≤ ((1 : ℕ) : WithTop ℕ)} =
        {ω : State | τ ω = 0} :=
      Set.ext fun ω ↦ early_iff ω (τ ω)
    exact he ▸ h
  rw [MeasurableSpace.measurableSet_bot_iff] at hset
  rcases hset with h | h
  · have ht (ω : State) : τ ω = 1 := by
      have hn : τ ω ≠ 0 := by
        intro he
        have hm : ω ∈ {z | τ z = 0} := he
        rw [h] at hm
        exact hm
      have hfin (d : Fin 2) : d ≠ 0 → d = 1 := by fin_cases d <;> decide
      exact hfin _ hn
    simpa [Exercise.terminalPayoff, ht, reward] using calibrated_digital_value hQ
  · have ht (ω : State) : τ ω = 0 := by
      change ω ∈ {z | τ z = 0}
      rw [h]
      exact mem_univ ω
    simp [Exercise.terminalPayoff, ht, reward, integral_const, probReal_univ]

private def signalRule (ω : State) : Fin 2 := if flat ω then 1 else 0

private theorem signalRule_stopping :
    IsStoppingTime signalInformation (fun ω ↦ Exercise.exerciseTime (ω, signalRule ω)) := by
  intro n
  let A (k : ℕ) : Set State := {ω | Exercise.exerciseTime (ω, signalRule ω) ≤ (k : WithTop ℕ)}
  change MeasurableSet[signalInformation n] (A n)
  by_cases h0 : n = 0
  · subst n
    have he : A 0 = ∅ := by
      ext ω
      change Exercise.exerciseTime (ω, signalRule ω) ≤ ((0 : ℕ) : WithTop ℕ) ↔ False
      exact (Exercise.exerciseTime_le (ω, signalRule ω) 0).trans
        (iff_false_intro (Nat.not_succ_le_zero (signalRule ω).val))
    rw [he]
    exact @MeasurableSet.empty State (signalInformation 0)
  · by_cases h1 : n = 1
    · subst n
      rw [signalInformation_one]
      refine MeasurableSpace.measurableSet_comap.mpr ⟨{false}, measurableSet_singleton _, ?_⟩
      ext ω
      change flat ω ∈ ({false} : Set Bool) ↔
        Exercise.exerciseTime (ω, signalRule ω) ≤ ((1 : ℕ) : WithTop ℕ)
      rw [early_iff]
      cases hf : flat ω <;> simp [signalRule, hf]
    · have hn : 2 ≤ n := by omega
      have he : A n = univ := by
        ext ω
        refine ⟨fun _ ↦ mem_univ _, fun _ ↦ ?_⟩
        exact (Exercise.exerciseTime_le (ω, signalRule ω) n).mpr
          ((Nat.succ_le_of_lt (signalRule ω).isLt).trans hn)
      rw [he]
      exact @MeasurableSet.univ State (signalInformation n)

private theorem signal_payoff (ω : State) :
    Exercise.terminalPayoff reward (ω, signalRule ω) = 1 / 2 + (1 / 2 : ℝ) * digital ω := by
  by_cases h : ω.1 = 1 <;> norm_num [Exercise.terminalPayoff, reward, signalRule, flat, h, digital]

private theorem integral_signal_payoff {Q : ProbabilityMeasure State}
    (hQ : Q ∈ Nondominated.pricingMeasures priors bookedReturns) :
    (∫ ω, Exercise.terminalPayoff reward (ω, signalRule ω) ∂(Q : Measure State)) = 3 / 4 := by
  simp_rw [signal_payoff]
  rw [integral_add (integrable_const _) ((integrable_digital Q).const_mul _), integral_const_mul,
    calibrated_digital_value hQ, integral_const, probReal_univ, one_smul]
  norm_num

/-- The signal permits the holder to wait only on the flat branch. The payoff has value `3/4`
under every law calibrated to the digital, as opposed to `1/2` for native stopping rules. -/
theorem signal_exercise_value {Q : ProbabilityMeasure State}
    (hQ : Q ∈ Nondominated.pricingMeasures priors bookedReturns) :
    ∃ τ : State → Fin 2,
      IsStoppingTime signalInformation (fun ω ↦ Exercise.exerciseTime (ω, τ ω)) ∧
        (∫ ω, Exercise.terminalPayoff reward (ω, τ ω) ∂(Q : Measure State)) = 3 / 4 :=
  ⟨signalRule, signalRule_stopping, integral_signal_payoff hQ⟩

private theorem reward_le_envelope (z : State × Fin 2) :
    Exercise.terminalPayoff reward z ≤ 1 / 2 + (1 / 2 : ℝ) * Exercise.lift digital z := by
  by_cases he : z.2 = 0 <;> by_cases hf : z.1.1 = 1 <;>
    norm_num [Exercise.terminalPayoff, Exercise.lift, reward, digital, he, hf]

/-- A single static position of one half of a digital superhedges every exercise date from `3/4`.
No lower capital can cover all dates: the middle branch requires the late reward, and the
opposite stock moves force the average cash-side cost of early exercise. -/
theorem least_exercise_capital :
    IsLeast {x | Exercise.IsSuperhedge 2 nativeInformation stock (fun _ : Unit ↦ digital)
      (fun _ ↦ 1 / 2) reward x} (3 / 4) := by
  classical
  refine ⟨⟨0, Finsupp.single () (1 / 2), fun _ _ _ ↦ stronglyMeasurable_const,
    fun _ _ _ _ _ _ _ ↦ rfl, ⟨0, fun _ _ _ _ ↦ by simp⟩, ?_⟩, ?_⟩
  · intro d ω
    rw [stock_transform, Finsupp.support_single () (by norm_num : (1 / 2 : ℝ) ≠ 0),
      Finset.sum_singleton, Finsupp.single_eq_same]
    change reward (d.val + 1) ω ≤ (3 / 4 : ℝ) +
      (0 * move ω + (1 / 2) * (digital ω - 1 / 2))
    have h := reward_le_envelope (ω, d)
    change reward (d.val + 1) ω ≤ 1 / 2 + (1 / 2 : ℝ) * digital ω at h
    linarith only [h]
  · rintro x ⟨φ, θ, hφ, -, -, hpay⟩
    have hmeas : StronglyMeasurable[nativeInformation 1] (φ 0 2) := hφ 0 1 (by omega)
    rw [nativeInformation_one] at hmeas
    obtain ⟨a, ha⟩ := stronglyMeasurable_bot_iff.mp hmeas
    have hdown := hpay (0 : Fin 2) (0, 0)
    have hup := hpay (0 : Fin 2) (2, 0)
    have hflat := hpay (1 : Fin 2) (1, 0)
    have he (z : State) : (∑ k ∈ θ.support, θ k * (digital z - (1 / 2 : ℝ))) =
        θ () * (digital z - 1 / 2) := by
      by_cases hu : () ∈ θ.support
      · exact Finset.sum_eq_single_of_mem () hu (fun k _ hk ↦ (hk (Subsingleton.elim _ _)).elim)
      · have ht : θ () = 0 := Finsupp.notMem_support_iff.mp hu
        have hs : θ.support = ∅ := Finset.eq_empty_iff_forall_notMem.2 fun k ↦ by
          rw [show k = () from Subsingleton.elim _ _]
          exact hu
        simp [ht, hs]
    simp only [stock_transform, ha, he] at hdown hup hflat
    norm_num [move, reward, digital] at hdown hup hflat
    linarith

/-- The same least exercise capital prices the booked terminal reward on the canonical
state/date space. This uses the nonanticipating exercise-to-European strategy reduction;
it does not use a finite-state duality on the underlying state space. -/
theorem least_augmented_exercise_capital :
    IsLeast {x | ∃ g ∈ quotedGainsSubmodule (Exercise.filtration 2 nativeInformation)
        (fun n ↦ Exercise.lift (stock n)) 2 (fun _ : Unit ↦ Exercise.lift digital) (fun _ ↦ 1 / 2),
        ∀ z, Exercise.terminalPayoff reward z ≤ x + g z} (3 / 4) := by
  have h : {x | Exercise.IsSuperhedge 2 nativeInformation stock (fun _ : Unit ↦ digital)
      (fun _ ↦ 1 / 2) reward x} = {x | ∃ g ∈ quotedGainsSubmodule
      (Exercise.filtration 2 nativeInformation) (fun n ↦ Exercise.lift (stock n)) 2
      (fun _ : Unit ↦ Exercise.lift digital) (fun _ ↦ 1 / 2),
      ∀ z, Exercise.terminalPayoff reward z ≤ x + g z} :=
    ext fun _ ↦ Exercise.isSuperhedge_iff
  rw [← h]
  exact least_exercise_capital

/-- The same `3/4` capital is least when the augmented hedge is required only quasi-surely under
the projected family. In this particular market every state-date pair is tested by some prior. -/
theorem least_quasiSure_augmented_exercise_capital :
    IsLeast {x | ∃ g ∈ quotedGainsSubmodule (Exercise.filtration 2 nativeInformation)
        (fun n ↦ Exercise.lift (stock n)) 2 (fun _ : Unit ↦ Exercise.lift digital) (fun _ ↦ 1 / 2),
        ∀ Q ∈ Exercise.liftedPriors 2 priors,
          ∀ᵐ z ∂(Q : Measure (State × Fin 2)), Exercise.terminalPayoff reward z ≤ x + g z}
        (3 / 4) := by
  have hs (x : ℝ) :
      Exercise.IsQuasiSureSuperhedge 2 nativeInformation stock (fun _ : Unit ↦ digital)
        (fun _ ↦ 1 / 2) reward priors x ↔
      Exercise.IsSuperhedge 2 nativeInformation stock (fun _ : Unit ↦ digital)
        (fun _ ↦ 1 / 2) reward x := by
    constructor
    · rintro ⟨φ, θ, hφ, hp, hK, hpay⟩
      exact ⟨φ, θ, hφ, hp, hK, fun d ↦ qs_iff_forall.1 fun P hP ↦ hpay P hP d⟩
    · rintro ⟨φ, θ, hφ, hp, hK, hpay⟩
      exact ⟨φ, θ, hφ, hp, hK, fun P _ d ↦ ae_of_all (P : Measure State) (hpay d)⟩
  convert least_exercise_capital using 1
  ext x
  exact (Exercise.isQuasiSureSuperhedge_iff priors).symm.trans (hs x)

/-- Pushing a calibrated state law through the signal stopping rule attains `3/4` in the
canonical augmented market. The pushforward belongs to the lifted family and really prices
the stock and the digital at the augmented filtration. -/
theorem exists_calibrated_graph_attaining {Q : ProbabilityMeasure State}
    (hQ : Q ∈ Nondominated.pricingMeasures priors bookedReturns) :
    ∃ τ : State → Fin 2,
      IsStoppingTime signalInformation (fun ω ↦ Exercise.exerciseTime (ω, τ ω)) ∧
      let R := Q.map (fun ω ↦ (ω, τ ω))
      R ∈ Exercise.liftedPriors 2 priors ∧
        (R : Measure (State × Fin 2)) ∈ quoteCalibratedMartingaleMeasures
          (Exercise.filtration 2 nativeInformation) (R : Measure (State × Fin 2))
          (fun n ↦ Exercise.lift (stock n)) 2 (fun _ : Unit ↦ Exercise.lift digital) (fun _ ↦ 1 / 2) ∧
        (∫ z, Exercise.terminalPayoff reward z ∂(R : Measure (State × Fin 2))) = 3 / 4 := by
  refine ⟨signalRule, signalRule_stopping, Exercise.map_stoppingGraph_mem_liftedPriors
    (mem_univ Q) signalRule_stopping, Exercise.map_stoppingGraph_quoteCalibrated
    nativeInformation_le_signalInformation (fun n _ ↦ stock_native_adapted n)
    (signal_market_calibrated hQ) signalRule_stopping, ?_⟩
  change (∫ z, Exercise.terminalPayoff reward z
      ∂Measure.map (fun ω ↦ (ω, signalRule ω)) (Q : Measure State)) = 3 / 4
  rw [(Exercise.measurableEmbedding_stoppingGraph signalRule_stopping).integral_map]
  exact integral_signal_payoff hQ

/-- Among the lifted priors that keep the stock a martingale in the augmented filtration and
price the digital at its quote, the greatest exercise value is `3/4`. Each candidate is
compared with itself for equivalence; no common dominating prior is required. -/
theorem greatest_calibrated_augmented_exercise_value :
    IsGreatest ((fun R : ProbabilityMeasure (State × Fin 2) ↦
      ∫ z, Exercise.terminalPayoff reward z ∂(R : Measure (State × Fin 2))) ''
      {R ∈ Exercise.liftedPriors 2 priors |
        (R : Measure (State × Fin 2)) ∈ quoteCalibratedMartingaleMeasures
          (Exercise.filtration 2 nativeInformation) (R : Measure (State × Fin 2))
          (fun n ↦ Exercise.lift (stock n)) 2 (fun _ : Unit ↦ Exercise.lift digital)
          (fun _ ↦ 1 / 2)}) (3 / 4) := by
  obtain ⟨Q, hQ, -⟩ := calibrated_family_covers_priors (pointLaw (1, 0)) (mem_univ _)
  obtain ⟨τ, -, hRprior, hRcal, hprice⟩ := exists_calibrated_graph_attaining hQ
  refine ⟨⟨Q.map (fun ω ↦ (ω, τ ω)), ⟨hRprior, hRcal⟩, hprice⟩, ?_⟩
  rintro _ ⟨R, ⟨-, hR⟩, rfl⟩
  have hd := hR.2 ()
  have hm : Measurable (Exercise.terminalPayoff reward : State × Fin 2 → ℝ) := by
    change Measurable (fun z : State × Fin 2 ↦
      if z.2.val + 1 = 1 then (1 / 2 : ℝ) else digital z.1)
    have hdate := (measurable_of_finite (fun d : Fin 2 ↦ d.val + 1)).comp
      (measurable_snd : Measurable (Prod.snd : State × Fin 2 → Fin 2))
    exact Measurable.ite (hdate (measurableSet_singleton 1)) measurable_const
      (measurable_digital.comp measurable_fst)
  have hi : Integrable (Exercise.terminalPayoff reward) (R : Measure (State × Fin 2)) :=
    .of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun z ↦ by
      by_cases he : z.2 = 0 <;> by_cases hf : z.1.1 = 1 <;>
        norm_num [Exercise.terminalPayoff, reward, digital, he, hf])
  calc
    _ ≤ ∫ z, (1 / 2 : ℝ) + (1 / 2 : ℝ) * Exercise.lift digital z
        ∂(R : Measure (State × Fin 2)) :=
      integral_mono hi ((integrable_const _).add (hd.1.const_mul _)) reward_le_envelope
    _ = 3 / 4 := by
      rw [integral_add (integrable_const _) (hd.1.const_mul _), integral_const_mul,
        hd.2, integral_const, probReal_univ, one_smul]
      norm_num

end Exercise

end MathFinLib.Examples.NondominatedExercise
