/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Contracts.Instruments.OvernightAccrual

/-!
# Business-day observation rules for overnight coupons

The calendar supplies business dates in order and the year fraction from each date to the
next. Thus a Friday-to-Monday weight need not equal a Monday-to-Tuesday weight. The calendar
is indexed from zero; shifting dates cannot supply history the calendar does not contain.
The accrual boundaries and settlement date do not move. A lookback moves the fixing only;
an observation shift also uses the year fraction at the shifted fixing. A lockout of `d`
intervals reads the last fixing before that tail for every interval in the tail, without
coalescing their separate factors or moving their accrual weights. We use one benchmark
index per coupon, so repeating a fixing means repeating both its underlying and its date.

## Main definitions

* `OvernightBusinessCalendar`, `OvernightAccrualPeriod`: supplied dates, year fractions and
  coupon terms, including payment no earlier than accrual end.
* `OvernightObservationRule`: ordinary, lookback, observation shift and lockout terms with
  bounds on available history and on the lockout length.
* `OvernightAccrualPeriod.toCoupon`: compiles the observation rule to `OvernightCoupon`.
* `overnightLookbackLeg`, `overnightObservationShiftLeg`, `overnightLockoutLeg`: settlement
  schedules whose term sheets specify the respective rule for every coupon.

## Main results

* `eval_compounded_lookback`, `eval_compounded_observationShift`, `eval_compounded_lockout`:
  the factors of each realized compounded payoff.
* `amount_observationShift_of_rollover`: the funding ratio on the observation window,
  when the actual observations reproduce funding on that window.
* `amount_lookback_of_rollover`: the funding growth increments must instead be rescaled
  by the ratio of accrual to observation weights.
* `amount_lockout_congr`: fixings after the last eligible date do not affect any convention.

## References

* [Lyashenko and Mercurio, *Looking forward to backward-looking rates*][LyashenkoMercurio2019].
* [S. Willems, *SABR smiles for RFR caplets*][Willems2020], §3.

## Tags

overnight coupon, business-day calendar, lookback, observation shift, lockout, MSC 91G30, JEL G12
-/

@[expose] public section

open scoped NNReal BigOperators

namespace MathFinLib.Contracts

/-- Business dates indexed from the first supplied date, and strictly positive year fractions
for the intervals between successive dates. No holiday rule or daycount basis is inferred. -/
structure OvernightBusinessCalendar where
  /-- The date of each business day. -/
  date : ℕ → ℝ≥0
  /-- The dates are in chronological order, with no duplicates. -/
  date_strictMono : StrictMono date
  /-- The year fraction for the interval from `date k` to `date (k + 1)`. -/
  daycount : ℕ → ℝ
  /-- Each business-day interval has positive accrual weight. -/
  daycount_pos : ∀ k, 0 < daycount k

/-- The coupon accrues from business index `start` to `start + resets` and pays at `payment`.
`resets = 0` specifies an empty strip and a zero coupon, not a rate obtained by annualizing zero. -/
structure OvernightAccrualPeriod (cal : OvernightBusinessCalendar) where
  /-- The first business-day index of the accrual period. -/
  start : ℕ
  /-- The number of business-day intervals. -/
  resets : ℕ
  /-- The date of the single coupon payment. -/
  payment : ℝ≥0
  /-- Settlement must not precede the accrual end. -/
  end_le_payment : cal.date (start + resets) ≤ payment

/-- Valid observation rules at the given coupon start and length. A lag can be zero, but may
not go before the start of the calendar, even when the specified observation window is empty.
A lockout needs at least one eligible fixing before its tail; an empty coupon uses another rule. -/
inductive OvernightObservationRule (start resets : ℕ) where
  /-- Read each fixing at the start of its own accrual interval. -/
  | ordinary
  /-- Read the earlier fixing, retaining the accrual interval's year fraction. -/
  | lookback (days : ℕ) (enoughHistory : days ≤ start)
  /-- Read the earlier fixing and take the year fraction from the earlier interval. -/
  | observationShift (days : ℕ) (enoughHistory : days ≤ start)
  /-- Freeze the last `days` rates at the preceding eligible fixing. `days = 0` does not
  freeze anything; `days ≥ resets` would leave no eligible fixing and is disallowed. -/
  | lockout (days : ℕ) (hasEligible : days < resets)

namespace OvernightObservationRule

variable {start resets : ℕ}

/-- The index at which the rate is read. Only slots `j < resets` enter the payoff.
The constructors justify the two subtractions: `days ≤ start` and `days + 1 ≤ resets`. -/
def fixingIndex : OvernightObservationRule start resets → ℕ → ℕ
  | .ordinary, j => start + j
  | .lookback days _, j | .observationShift days _, j => start - days + j
  | .lockout days _, j => start + min j (resets - (days + 1))

/-- The index whose business-day interval supplies the weight for the accrual slot `j`. -/
def weightIndex : OvernightObservationRule start resets → ℕ → ℕ
  | .observationShift days _, j => start - days + j
  | _, j => start + j

/-- The fixing is never after the start of its own accrual slot. -/
theorem fixingIndex_le (obs : OvernightObservationRule start resets) (j : ℕ) :
    obs.fixingIndex j ≤ start + j := by
  cases obs with
  | ordinary => exact le_rfl
  | lookback days h | observationShift days h =>
      change start - days + j ≤ start + j
      omega
  | lockout days h => exact Nat.add_le_add_left (min_le_left _ _) _

/-- The selected weight slots are in chronological order. The weights themselves need not
be monotone: the calendar supplies each interval's own year fraction. -/
theorem weightIndex_strictMono (obs : OvernightObservationRule start resets) :
    StrictMono obs.weightIndex := by
  intro j k hjk
  cases obs <;> exact Nat.add_lt_add_left hjk _

/-- The earlier observation is exactly `days` business intervals before the original slot. -/
theorem fixingIndex_lookback_add_days (days : ℕ) (h : days ≤ start) (j : ℕ) :
    (lookback (resets := resets) days h).fixingIndex j + days = start + j := by
  change start - days + j + days = start + j
  omega

/-- Before the frozen tail (including the last eligible slot itself), each fixing is its own. -/
theorem fixingIndex_lockout_prefix (days : ℕ) (h : days < resets) {j : ℕ}
    (hj : j < resets - days) :
    (lockout (start := start) days h).fixingIndex j = start + j := by
  change start + min j (resets - (days + 1)) = start + j
  rw [min_eq_left (show j ≤ resets - (days + 1) by omega)]

/-- In the frozen tail every fixing is the last eligible one. -/
theorem fixingIndex_lockout_tail (days : ℕ) (h : days < resets) {j : ℕ}
    (hj : resets - days ≤ j) :
    (lockout (start := start) days h).fixingIndex j = start + (resets - (days + 1)) := by
  change start + min j (resets - (days + 1)) = _
  rw [min_eq_right (show resets - (days + 1) ≤ j by omega)]

end OvernightObservationRule

variable {ι : Type*} {cal : OvernightBusinessCalendar}

/-- Build the overnight coupon from its calendar, benchmark, and observation rule. The
accrual boundaries and settlement date are those of the original term sheet. -/
noncomputable def OvernightAccrualPeriod.toCoupon (p : OvernightAccrualPeriod cal) (index : ι)
    (obs : OvernightObservationRule p.start p.resets) : OvernightCoupon ι where
  resets := p.resets
  index _ := index
  accrualDate j := cal.date (p.start + j)
  fixing j := cal.date (obs.fixingIndex j)
  daycount j := cal.daycount (obs.weightIndex j)
  payment := p.payment

/-- A floating leg with each benchmark read before its accrual interval, keeping the original
year fractions and settlement dates. -/
noncomputable def overnightLookbackLeg (p : ℕ → OvernightAccrualPeriod cal)
    (index : ℕ → ι) (lag : ℕ → ℕ) (h : ∀ i, lag i ≤ (p i).start)
    (rule : OvernightConvention) (n : ℕ) : Contract ι :=
  overnightLeg (fun i ↦ (p i).toCoupon (index i) (.lookback (lag i) (h i))) rule n

/-- A floating leg reading earlier benchmark fixings with year fractions from their earlier
intervals, but paying on the original schedule. -/
noncomputable def overnightObservationShiftLeg (p : ℕ → OvernightAccrualPeriod cal)
    (index : ℕ → ι) (lag : ℕ → ℕ) (h : ∀ i, lag i ≤ (p i).start)
    (rule : OvernightConvention) (n : ℕ) : Contract ι :=
  overnightLeg (fun i ↦ (p i).toCoupon (index i) (.observationShift (lag i) (h i))) rule n

/-- A floating leg whose tail intervals reuse the last eligible fixing in each coupon,
keeping separate accrual weights and unchanged settlement dates. -/
noncomputable def overnightLockoutLeg (p : ℕ → OvernightAccrualPeriod cal)
    (index : ℕ → ι) (cut : ℕ → ℕ) (h : ∀ i, cut i < (p i).resets)
    (rule : OvernightConvention) (n : ℕ) : Contract ι :=
  overnightLeg (fun i ↦ (p i).toCoupon (index i) (.lockout (cut i) (h i))) rule n

/-- The settlement date does not depend on the observation rule. -/
@[simp] theorem OvernightAccrualPeriod.payment_toCoupon (p : OvernightAccrualPeriod cal)
    (index : ι) (obs : OvernightObservationRule p.start p.resets) :
    (p.toCoupon index obs).payment = p.payment := rfl

/-- The total weight sums the selected calendar intervals, once per accrual slot. -/
theorem OvernightAccrualPeriod.accrual_toCoupon (p : OvernightAccrualPeriod cal) (index : ι)
    (obs : OvernightObservationRule p.start p.resets) :
    (p.toCoupon index obs).accrual =
      ∑ j ∈ Finset.range p.resets, cal.daycount (obs.weightIndex j) := rfl

/-- Every fixing used by the coupon is known strictly before its settlement date. -/
theorem OvernightAccrualPeriod.fixing_lt_payment (p : OvernightAccrualPeriod cal) (index : ι)
    (obs : OvernightObservationRule p.start p.resets) {j : ℕ} (hj : j < p.resets) :
    (p.toCoupon index obs).fixing j < p.payment :=
  (cal.date_strictMono ((obs.fixingIndex_le j).trans_lt (Nat.add_lt_add_left hj _))).trans_le
    p.end_le_payment

/-- Zero intervals give zero amount in every accrual convention, irrespective of the fixing
scenario or spread. The specified payment date is still part of the term sheet. -/
theorem OvernightAccrualPeriod.amount_of_zero_resets (p : OvernightAccrualPeriod cal) (index : ι)
    (obs : OvernightObservationRule p.start p.resets) (s : Scenario ι) (rule : OvernightConvention)
    (h : p.resets = 0) : (p.toCoupon index obs).amount s rule = 0 := by
  cases rule <;> simp [OvernightCoupon.amount, OvernightCoupon.accrual,
    OvernightAccrualPeriod.toCoupon, h]

private theorem growthPayoff_obsList (c : OvernightCoupon ι) (spread : ℝ) (n : ℕ) :
    (c.growthPayoff spread n).obsList = (List.range n).map (fun j ↦ (c.index j, c.fixing j)) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [OvernightCoupon.growthPayoff, Payoff.obsList, ih, List.range_succ]

private theorem simplePayoff_obsList (c : OvernightCoupon ι) (n : ℕ) :
    (c.simplePayoff n).obsList = (List.range n).map (fun j ↦ (c.index j, c.fixing j)) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [OvernightCoupon.simplePayoff, Payoff.obsList, ih, List.range_succ]

/-- All the accrual conventions read exactly the chosen strip of observations, including
repetitions under a lockout. -/
theorem obsList_overnightPayoff (c : OvernightCoupon ι) (rule : OvernightConvention) :
    (overnightPayoff c rule).obsList =
      (List.range c.resets).map (fun j ↦ (c.index j, c.fixing j)) := by
  cases rule <;> simp [overnightPayoff, Payoff.obsList, growthPayoff_obsList, simplePayoff_obsList]

/-- A lookback compounds the earlier fixings with the original accrual weights. -/
theorem eval_compounded_lookback (p : OvernightAccrualPeriod cal) (index : ι)
    (days : ℕ) (h : days ≤ p.start) (s : Scenario ι) :
    (overnightPayoff (p.toCoupon index (.lookback days h)) .compounded).eval s =
      (∏ j ∈ Finset.range p.resets,
        (1 + cal.daycount (p.start + j) * s index (cal.date (p.start - days + j)))) - 1 :=
  eval_overnightPayoff _ _ _

/-- An observation shift compounds both the fixings and weights from the earlier intervals. -/
theorem eval_compounded_observationShift (p : OvernightAccrualPeriod cal) (index : ι)
    (days : ℕ) (h : days ≤ p.start) (s : Scenario ι) :
    (overnightPayoff (p.toCoupon index (.observationShift days h)) .compounded).eval s =
      (∏ j ∈ Finset.range p.resets,
        (1 + cal.daycount (p.start - days + j) * s index (cal.date (p.start - days + j)))) - 1 :=
  eval_overnightPayoff _ _ _

/-- A lockout retains one original weight and one growth factor for every accrual interval.
The `min` repeats the last eligible fixing, not the last eligible weight. -/
theorem eval_compounded_lockout (p : OvernightAccrualPeriod cal) (index : ι)
    (days : ℕ) (h : days < p.resets) (s : Scenario ι) :
    (overnightPayoff (p.toCoupon index (.lockout days h)) .compounded).eval s =
      (∏ j ∈ Finset.range p.resets, (1 + cal.daycount (p.start + j) *
        s index (cal.date (p.start + min j (p.resets - (days + 1)))))) - 1 :=
  eval_overnightPayoff _ _ _

/-- If the actual earlier fixings reproduce funding returns on the earlier business-day
intervals, the observation-shift amount telescopes over that earlier window, not over the
accrual window. No hypothesis about how the coupon is discounted is needed here. -/
theorem amount_observationShift_of_rollover (p : OvernightAccrualPeriod cal) (index : ι)
    (days : ℕ) (h : days ≤ p.start) (s : Scenario ι) (N : ℝ≥0 → ℝ) (hN : ∀ t, 0 < N t)
    (hroll : ∀ j < p.resets, 1 + cal.daycount (p.start - days + j) *
      s index (cal.date (p.start - days + j)) =
        N (cal.date (p.start - days + (j + 1))) / N (cal.date (p.start - days + j))) :
    (p.toCoupon index (.observationShift days h)).amount s .compounded =
      N (cal.date (p.start - days + p.resets)) / N (cal.date (p.start - days)) - 1 := by
  let c := p.toCoupon index (.observationShift days h)
  let observed : OvernightCoupon ι :=
    { c with accrualDate := fun j ↦ cal.date (p.start - days + j) }
  exact observed.amount_compounded_of_rollover s N hN hroll

/-- Even with funding-matched earlier fixings, a lookback rescales each funding increment by
its own accrual weight divided by the fixing's weight. The resulting factors do not generally
form a funding-account ratio. -/
theorem amount_lookback_of_rollover (p : OvernightAccrualPeriod cal) (index : ι)
    (days : ℕ) (h : days ≤ p.start) (s : Scenario ι) (N : ℝ≥0 → ℝ)
    (hroll : ∀ j < p.resets, 1 + cal.daycount (p.start - days + j) *
      s index (cal.date (p.start - days + j)) =
        N (cal.date (p.start - days + (j + 1))) / N (cal.date (p.start - days + j))) :
    (p.toCoupon index (.lookback days h)).amount s .compounded =
      (∏ j ∈ Finset.range p.resets, (1 + cal.daycount (p.start + j) /
        cal.daycount (p.start - days + j) *
        (N (cal.date (p.start - days + (j + 1))) /
          N (cal.date (p.start - days + j)) - 1))) - 1 := by
  change (∏ j ∈ Finset.range p.resets,
    (1 + cal.daycount (p.start + j) * s index (cal.date (p.start - days + j)))) - 1 = _
  apply congrArg (· - (1 : ℝ))
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  rw [← hroll j (Finset.mem_range.mp hj)]
  field_simp [(cal.daycount_pos (p.start - days + j)).ne']
  ring

/-- An overnight amount depends only on the observations its coupon reads. -/
theorem OvernightCoupon.amount_congr_fixings (c : OvernightCoupon ι) {s t : Scenario ι}
    (h : ∀ j < c.resets, s (c.index j) (c.fixing j) = t (c.index j) (c.fixing j))
    (rule : OvernightConvention) : c.amount s rule = c.amount t rule := by
  have hp (spread : ℝ) :
      (∏ j ∈ Finset.range c.resets, (1 + c.daycount j * (s (c.index j) (c.fixing j) + spread))) =
        ∏ j ∈ Finset.range c.resets, (1 + c.daycount j * (t (c.index j) (c.fixing j) + spread)) :=
    Finset.prod_congr rfl fun j hj ↦ by rw [h j (Finset.mem_range.mp hj)]
  have hzero := hp 0
  simp only [add_zero] at hzero
  have hs : (∑ j ∈ Finset.range c.resets, c.daycount j * s (c.index j) (c.fixing j)) =
      ∑ j ∈ Finset.range c.resets, c.daycount j * t (c.index j) (c.fixing j) :=
    Finset.sum_congr rfl fun j hj ↦ by rw [h j (Finset.mem_range.mp hj)]
  cases rule <;> simp only [OvernightCoupon.amount, hzero, hs, hp]

/-- Changing any post-cutoff fixing leaves the lockout coupon unchanged, for compounding,
averaging, and either treatment of a spread. Only fixings in the eligible prefix must agree. -/
theorem amount_lockout_congr (p : OvernightAccrualPeriod cal) (index : ι)
    (days : ℕ) (h : days < p.resets) {s t : Scenario ι}
    (hfix : ∀ j < p.resets - days, s index (cal.date (p.start + j)) =
      t index (cal.date (p.start + j))) (rule : OvernightConvention) :
    (p.toCoupon index (.lockout days h)).amount s rule =
      (p.toCoupon index (.lockout days h)).amount t rule := by
  apply OvernightCoupon.amount_congr_fixings _ _ rule
  intro j _
  have hmin := min_le_right j (p.resets - (days + 1))
  exact hfix (min j (p.resets - (days + 1))) (by omega)

end MathFinLib.Contracts
