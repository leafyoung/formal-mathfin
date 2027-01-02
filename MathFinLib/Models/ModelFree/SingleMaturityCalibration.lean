/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.ModelFree.BidAskCallQuotes
public import MathFinLib.Pricing.Market

/-!
# Finite calibration with a strictly positive shadow stock

A cash-settled call observes a reference fixing, which the model takes to be at least the allowed
spread `ε`. At the same date the stock has a positive
shadow fixing no farther than the allowed spread from the reference. With a unit discount factor
the shadow stock starts at its mean. Grouping states by which calls finish in the money preserves
every quoted call and the mean stock. This gives a finite feasibility test in the quotes alone.

## Main definitions

* `FitsSheet`: a finite law that prices the stock and every call inside their respective quotes.
* `CellCertificate`: each exercise pattern records its mass and two unnormalized first moments.

## Main results

* `finite_calibration_iff`: a finite strictly positive model exists exactly when the cell
  constraints have a solution. Once the occupied cells are fixed, all constraints are linear,
  including the strict shadow-positivity condition on occupied cells.

## References

* [Gerhold and Gülüm, *Consistency of option prices under bid–ask spreads*][GerholdGulum2020],
  Definition 2.4

## Tags

option calibration, bid–ask spread, martingale measure, linear inequalities, MSC 91G20
-/

@[expose] public section

namespace MathFinLib.BidAskCalls

open Finset Set MeasureTheory Contracts
open scoped NNReal

variable {ι : Type} [Fintype ι] [DecidableEq ι] {α : Type} [Fintype α]

/-- Finite risk-neutral probabilities (zero-weight atoms are allowed), reference and shadow
fixings. A common stock spread of width at most ε is obtained by taking their min and max. -/
structure FitsSheet (K bid ask : ι → ℝ) (ε stockBid stockAsk : ℝ) (p x y : α → ℝ) : Prop where
  nonneg : ∀ a, 0 ≤ p a
  total : ∑ a, p a = 1
  fixing : ∀ a, 0 < p a → ε ≤ x a ∧ 0 < y a ∧ |x a - y a| ≤ ε
  stock : statePricePricing univ p y ∈ Icc stockBid stockAsk
  calls : ∀ i, statePricePricing univ p (fun a ↦ max (x a - K i) 0) ∈ Icc (bid i) (ask i)

/-- Finite moment inequalities. Empty cells have zero moments. In an occupied cell the shadow
moment must be strictly positive, including cells touching the lower reference floor. -/
structure CellCertificate (K bid ask : ι → ℝ) (ε stockBid stockAsk : ℝ)
    (p u v : Finset ι → ℝ) : Prop where
  nonneg : ∀ c, 0 ≤ p c
  total : ∑ c, p c = 1
  empty : ∀ c, p c = 0 → u c = 0 ∧ v c = 0
  positive : ∀ c, 0 < p c → 0 < v c
  floor : ∀ c, ε * p c ≤ u c
  spread : ∀ c, -(ε * p c) ≤ u c - v c ∧ u c - v c ≤ ε * p c
  exercise : ∀ c i, (i ∈ c → K i * p c ≤ u c) ∧ (i ∉ c → u c ≤ K i * p c)
  stock : ∑ c, v c ∈ Icc stockBid stockAsk
  calls : ∀ i, ∑ c, (if i ∈ c then u c - K i * p c else 0) ∈ Icc (bid i) (ask i)

/-- Moment inequalities on any finite partition on which the calls are affine. A cell
can carry additional labels, such as the exercise pattern at an earlier date. -/
structure ExerciseCertificate {β : Type} [Fintype β] (mask : β → Finset ι)
    (K bid ask : ι → ℝ) (ε stockBid stockAsk : ℝ) (p u v : β → ℝ) : Prop where
  nonneg : ∀ c, 0 ≤ p c
  total : ∑ c, p c = 1
  empty : ∀ c, p c = 0 → u c = 0 ∧ v c = 0
  positive : ∀ c, 0 < p c → 0 < v c
  floor : ∀ c, ε * p c ≤ u c
  spread : ∀ c, -(ε * p c) ≤ u c - v c ∧ u c - v c ≤ ε * p c
  exercise : ∀ c i, (i ∈ mask c → K i * p c ≤ u c) ∧ (i ∉ mask c → u c ≤ K i * p c)
  stock : ∑ c, v c ∈ Icc stockBid stockAsk
  calls : ∀ i, ∑ c, (if i ∈ mask c then u c - K i * p c else 0) ∈ Icc (bid i) (ask i)

variable {K bid ask : ι → ℝ} {ε sb sa : ℝ}

/-- Sum outcomes in one fiber of a finite partition. -/
noncomputable def cellSum {β : Type} [DecidableEq β] (key : α → β) (f : α → ℝ) (c : β) : ℝ :=
  ∑ a ∈ univ.filter (fun a ↦ key a = c), f a

omit [Fintype ι] in
/-- Collapse a finite model to masses and moments while keeping any labels finer than the
exercise pattern. -/
theorem FitsSheet.certificate_partition {β : Type} [Fintype β] [DecidableEq β]
    {w x y : α → ℝ} (h : FitsSheet K bid ask ε sb sa w x y) (key : α → β)
    (mask : β → Finset ι) (hmask : ∀ a i, i ∈ mask (key a) ↔ K i ≤ x a) :
    ExerciseCertificate mask K bid ask ε sb sa (cellSum key w)
      (cellSum key (fun a ↦ w a * x a)) (cellSum key (fun a ↦ w a * y a)) := by
  classical
  let fiber := fun c ↦ univ.filter (fun a ↦ key a = c)
  let agg := cellSum key
  have sumAgg (f : α → ℝ) : ∑ c, agg f c = ∑ a, f a := sum_fiberwise univ key f
  let p := agg w
  let u := agg (fun a ↦ w a * x a)
  let v := agg (fun a ↦ w a * y a)
  have onCell {a c} (ha : a ∈ fiber c) (i : ι) : i ∈ mask c ↔ K i ≤ x a := by
    rw [← (mem_filter.mp ha).2]
    exact hmask a i
  have leAgg {f g : α → ℝ} (c : β) (hl : ∀ a ∈ fiber c, f a ≤ g a) :
      agg f c ≤ agg g c := sum_le_sum hl
  have scale (k : ℝ) (c : β) : k * p c = agg (fun a ↦ w a * k) c := by
    change k * (∑ a ∈ fiber c, w a) = ∑ a ∈ fiber c, w a * k
    rw [mul_comm, sum_mul]
  have wy (a : α) : 0 ≤ w a * y a := by
    rcases (h.nonneg a).eq_or_lt with ha | ha
    · simp [← ha]
    · exact (mul_pos ha (h.fixing a ha).2.1).le
  refine ⟨fun _ ↦ sum_nonneg (fun a _ ↦ h.nonneg a), (sumAgg w).trans h.total,
    ?_, ?_, ?_, ?_, ?_, (sumAgg _).symm ▸ h.stock, ?_⟩
  · intro c hz
    have hall := (sum_eq_zero_iff_of_nonneg (s := fiber c) fun a _ ↦ h.nonneg a).mp hz
    exact ⟨sum_eq_zero fun a ha ↦ by simp [hall a ha], sum_eq_zero fun a ha ↦ by simp [hall a ha]⟩
  · intro c hc
    apply sum_pos' (fun a _ ↦ wy a)
    by_contra! hn
    have hz : p c = 0 := sum_eq_zero fun a ha ↦ (h.nonneg a).eq_or_lt.elim Eq.symm fun hp ↦
      False.elim ((mul_pos hp (h.fixing a hp).2.1).not_ge (hn a ha))
    exact hc.ne' hz
  · intro c
    rw [scale]
    apply leAgg
    intro a _
    rcases (h.nonneg a).eq_or_lt with ha | ha
    · simp [← ha]
    · exact mul_le_mul_of_nonneg_left (h.fixing a ha).1 ha.le
  · intro c
    rw [scale, show u c - v c = agg (fun a ↦ w a * (x a-y a)) c by
      simp [u, v, agg, cellSum, mul_sub, sum_sub_distrib]]
    have hb (a : α) : -(w a*ε) ≤ w a*(x a-y a) ∧ w a*(x a-y a) ≤ w a*ε := by
      rcases (h.nonneg a).eq_or_lt with ha | ha
      · simp [← ha]
      · obtain ⟨hl, hu⟩ := abs_le.mp (h.fixing a ha).2.2
        exact ⟨by simpa using mul_le_mul_of_nonneg_left hl ha.le,
          mul_le_mul_of_nonneg_left hu ha.le⟩
    exact ⟨by simpa only [agg, cellSum, sum_neg_distrib] using leAgg c (fun a _ ↦ (hb a).1),
      leAgg c (fun a _ ↦ (hb a).2)⟩
  · intro c i
    rw [scale]
    exact ⟨fun hi ↦ leAgg c fun a ha ↦ mul_le_mul_of_nonneg_left ((onCell ha i).mp hi) (h.nonneg a),
      fun hi ↦ leAgg c fun a ha ↦ mul_le_mul_of_nonneg_left (le_of_not_ge fun hg ↦
        hi ((onCell ha i).mpr hg)) (h.nonneg a)⟩
  · intro i
    have hi := h.calls i
    unfold statePricePricing at hi
    rw [← sumAgg (fun a ↦ w a * max (x a - K i) 0)] at hi
    convert hi using 1
    apply sum_congr rfl
    intro c _
    by_cases hc : i ∈ mask c
    · rw [ite_eq_left hc]
      change u c - K i * p c = _
      rw [scale]
      simp only [u, agg, cellSum, ← sum_sub_distrib]
      exact sum_congr rfl fun a ha ↦ by
        rw [max_eq_left (sub_nonneg.mpr ((onCell ha i).mp hc)), mul_sub]
    · simp only [ite_eq_right hc]
      exact (sum_eq_zero fun a ha ↦ by
        rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge fun hh ↦ hc ((onCell ha i).mpr hh))),
          mul_zero]).symm

omit [Fintype ι] in
/-- Divide occupied moments by their masses to recover actual fixings, preserving each quote. -/
theorem ExerciseCertificate.fit {β : Type} [Fintype β] {mask : β → Finset ι}
    {p u v : β → ℝ} (h : ExerciseCertificate mask K bid ask ε sb sa p u v) :
    FitsSheet K bid ask ε sb sa p (fun c ↦ u c / p c) (fun c ↦ v c / p c) := by
  classical
  have cancel (c : β) : p c * (v c / p c) = v c := by
    rcases (h.nonneg c).eq_or_lt with hz | hp
    · simp [← hz, (h.empty c hz.symm).2]
    · field_simp
  refine ⟨h.nonneg, h.total, ?_, by simpa only [statePricePricing, cancel] using h.stock, ?_⟩
  · intro c hp
    obtain ⟨hl, hu⟩ := h.spread c
    rw [div_sub_div_same, abs_div, abs_of_pos hp, div_le_iff₀ hp]
    exact ⟨(le_div_iff₀ hp).mpr (h.floor c), div_pos (h.positive c hp) hp, abs_le.mpr ⟨hl, hu⟩⟩
  · intro i
    unfold statePricePricing
    convert h.calls i using 1
    apply sum_congr rfl
    intro c _
    dsimp only
    rcases (h.nonneg c).eq_or_lt with hz | hp
    · simp [← hz, (h.empty c hz.symm).1]
    by_cases hc : i ∈ mask c
    · rw [ite_eq_left hc,
        max_eq_left (sub_nonneg.mpr ((le_div_iff₀ hp).mpr ((h.exercise c i).1 hc)))]
      field_simp
    · rw [ite_eq_right hc,
        max_eq_right (sub_nonpos.mpr ((div_le_iff₀ hp).mpr ((h.exercise c i).2 hc))), mul_zero]

/-- Collapse a finite model to masses and moments indexed by the exercise pattern alone. -/
theorem FitsSheet.certificate {w x y : α → ℝ} (h : FitsSheet K bid ask ε sb sa w x y) :
    ∃ p u v, CellCertificate K bid ask ε sb sa p u v := by
  classical
  let key := fun a ↦ univ.filter (fun i ↦ K i ≤ x a)
  have C := h.certificate_partition key id (fun a i ↦ by simp [key])
  exact ⟨_, _, _, ⟨C.nonneg, C.total, C.empty, C.positive, C.floor, C.spread, C.exercise,
    C.stock, C.calls⟩⟩

/-- Divide occupied moments by their masses to recover actual fixings, preserving each quote. -/
theorem CellCertificate.fit {p u v : Finset ι → ℝ} (h : CellCertificate K bid ask ε sb sa p u v) :
    FitsSheet K bid ask ε sb sa p (fun c ↦ u c / p c) (fun c ↦ v c / p c) :=
  ExerciseCertificate.fit (mask := id)
    ⟨h.nonneg, h.total, h.empty, h.positive, h.floor, h.spread, h.exercise, h.stock, h.calls⟩

/-- Exact feasibility in the finite-space convention for a unit numéraire. There is one cell
per exercise pattern, independent of the original number of physical states. -/
theorem finite_calibration_iff :
    (∃ (α : Type) (_ : Fintype α) (w x y : α → ℝ), FitsSheet K bid ask ε sb sa w x y) ↔
      ∃ p u v, CellCertificate K bid ask ε sb sa p u v := by
  constructor
  · rintro ⟨α, inst, w, x, y, h⟩
    exact h.certificate
  · rintro ⟨p, u, v, h⟩
    exact ⟨Finset ι, inferInstance, p, _, _, h.fit⟩

omit [Fintype ι] [DecidableEq ι] in
/-- On a finite probability space with unit terminal deflator, fitting a sheet is equivalent
to putting the actual European call prices and the shadow stock mean inside their quotes. -/
theorem fitsSheet_iff_market_quotes [MeasurableSpace α] [MeasurableSingletonClass α]
    (M : Market Unit α) (Q : Measure α) [IsProbabilityMeasure Q] (T : ℝ≥0) (y : α → ℝ)
    (hD : ∀ a, M.deflator T a = 1)
    (hs : ∀ a, 0 < Q.real {a} → ε ≤ M.asset () T a ∧
      0 < y a ∧ |M.asset () T a - y a| ≤ ε) :
    FitsSheet K bid ask ε sb sa (fun a ↦ Q.real {a}) (M.asset () T) y ↔
      statePricePricing univ (fun a ↦ Q.real {a}) y ∈ Icc sb sa ∧
        ∀ i, M.price Q (europeanCall (K i) T) ∈ Icc (bid i) (ask i) := by
  have eqPrice (i : ι) : M.price Q (europeanCall (K i) T) =
      statePricePricing univ (fun a ↦ Q.real {a}) (fun a ↦ max (M.asset () T a - K i) 0) := by
    rw [europeanCall, M.price_pay_eq_statePricePricing]
    simp only [statePricePricing, Market.statePrice, hD, one_mul, europeanCallPayoff,
      Payoff.eval, scenarioAt]
  simp only [eqPrice]
  exact ⟨fun h ↦ ⟨h.stock, h.calls⟩, fun ⟨hstock, hcalls⟩ ↦
    ⟨fun _ ↦ measureReal_nonneg, (sum_measureReal_singleton univ).trans (by simp),
      hs, hstock, hcalls⟩⟩

end MathFinLib.BidAskCalls
