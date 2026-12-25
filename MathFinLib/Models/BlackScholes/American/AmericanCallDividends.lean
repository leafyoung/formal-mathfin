/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Models.BlackScholes.DiscreteDividends
public import MathFinLib.Models.BlackScholes.Market
public import MathFinLib.Models.ModelFree.CalendarArbitrage
public import MathFinLib.Pricing.AmericanPrice
public import MathFinLib.Probability.Martingales.OptionalStopping

/-!
# The American call with a cash dividend: the ex-date threshold and Black's bound

An American call on a stock paying one cash dividend `D` at the ex-date `t₁` has two candidate
exercises: stopping at the ex-date, which captures the dividend at the unshifted strike, and
waiting to the horizon, which keeps the call on the now dividend-free stock at the strike
shifted by the dividend grown at the money-market rate — the reading of
`Models/BlackScholes/DiscreteDividends.lean`, whose market asset is the cum-dividend wealth
with dividends retained and reinvested. In the Black–Scholes market under its Girsanov pricing
measure this file proves the two classical statements about that pair.

The **ex-date threshold**: if the dividend does not exceed the interest forgone on the strike
over the remaining life, `D ≤ K · (1 − e^{−r(T − t₁)})`, then the expected deflated exercise
value of stopping at the ex-date is at most the value of waiting to the horizon
(`expectedExercise_exDate_le_expectedExercise_expiry`). The proof reads both values as calls on
the deflated-asset martingale, whose values are non-decreasing in maturity at a fixed level
(`integral_posPart_sub_mono_of_martingale`); the threshold orders the two levels. Only a
dividend above the threshold can make stopping at the ex-date the better of the two.

**Black's approximation** is the maximum of the two European values, and it is a proved lower
bound: both candidates are stopping rules of the exercise right, and for a driver with
continuous paths every expected exercise value is at most the spot — the exercise value is at
most the deflated asset, and optional stopping at a rule bounded by the maturity returns the
deflated-asset martingale's mean (`expectedExercise_le_spot`) — so the maximum is at most the
market's American price (`blackApproximation_le_americanPrice`). Under the threshold the
maximum collapses to the shifted-strike European value
(`blackApproximation_eq_expiry_of_dividend_le_threshold`).

In the leg maturing at `T`, Black's printed form substitutes the escrowed spot `S₀ − PV(D)` into
Black–Scholes; that substitution prices the dividend-adjusted forward exactly but is a different
approximation of the European value than this file's exact shifted-strike price, which the lower
bound uses. The timing structure (that early exercise, if at all, happens only just before the
ex-date) is not claimed here. For `r ≥ 0` it would follow from optional sampling of the deflated
exercise value on each side of the ex-date; for `r < 0` it is false.

## Main definitions

* `MathFinLib.Contracts.BlackScholes.dividendCallExercise D K r t₁ t`: the exercise right of the
  call — the plain call payoff at `t ≤ t₁`, the call at the strike shifted by
  `D · e^{r(t − t₁)}` after the ex-date.

## Main results

* `MathFinLib.Contracts.BlackScholes.cumDividendCall_equiv_dividendCallExercise`: after the ex-date
  the exercise right pays what `cumDividendCall` pays, at the dividend grown from `t₁` to `t`.
* `MathFinLib.Contracts.BlackScholes.expectedExercise_exDate_eq_bsCallFormula`,
  `expectedExercise_expiry_eq_bsCallFormula`: the two candidate stopping values are the two
  European call values, at the unshifted and the shifted strike.
* `MathFinLib.Contracts.BlackScholes.expectedExercise_exDate_le_expectedExercise_expiry`: the
  ex-date threshold.
* `MathFinLib.Contracts.BlackScholes.expectedExercise_le_spot`: for a driver with continuous
  paths, every expected exercise value of the call is at most the spot.
* `MathFinLib.Contracts.BlackScholes.blackApproximation_le_americanPrice`: the maximum of the two
  European values bounds the American price from below, for a driver with continuous paths
  (`expectedExercise_le_spot`).
* `MathFinLib.Contracts.BlackScholes.blackApproximation_eq_expiry_of_dividend_le_threshold`:
  under the threshold the maximum collapses to the shifted-strike value.

## References

* [J. C. Hull, *Options, Futures, and Other Derivatives, 11th edition, lecture
  slides*][HullOFOD11eSlides], ch. 15 slide 31 "Dividends" (the escrowed substitution), slide
  32 "American Calls" (early exercise only immediately prior to an ex-dividend date, and
  sometimes optimal at `tᵢ` if the dividend is greater than `K[1 − e^{−r(tᵢ₊₁ − tᵢ)}]`; the
  threshold here is that formula for one dividend, with `T` as the next date, and the proof is
  this file's own), slide 33 "Black's Approximation" (the maximum of two European prices).

## Tags

American option, early exercise, ex-dividend, Black's approximation, discrete dividends,
Black–Scholes market, MSC 91G20, JEL G13
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

namespace MathFinLib.Contracts.BlackScholes

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : ℝ≥0 → Ω → ℝ}

/-- The exercise right of an American call with strike `K` on a stock paying one cash dividend
`D` at its ex-date `t₁`: at each exercise time `t` the payoff is the call on the stock read on
the market's asset. Up to the ex-date (`t ≤ t₁`) exercising buys the cum-dividend stock, so the
strike is unshifted; after the ex-date (`t > t₁`) the stock has dropped by the dividend grown to
`t` at the money-market rate `r`, which raises the strike by that amount — the reading of
`Models/BlackScholes/DiscreteDividends.lean`, whose market asset is the cum-dividend wealth with
the dividends retained and reinvested. -/
noncomputable def dividendCallExercise (D K r : ℝ) (t₁ t : ℝ≥0) : Payoff Unit :=
  europeanCallPayoff (K + if t₁ < t then D * Real.exp (r * ((t : ℝ) - t₁)) else 0) t

/-- **After the ex-date the exercise right is the call on the stock.** For `t₁ < t`, the contract
`cumDividendCall` at the dividend grown from `t₁` to `t`, `D · e^{r(t − t₁)}`, is statically
equivalent to the payment of `dividendCallExercise D K r t₁ t` at `t`. -/
theorem cumDividendCall_equiv_dividendCallExercise (D K r : ℝ) {t₁ t : ℝ≥0} (ht : t₁ < t) :
    cumDividendCall (D * Real.exp (r * ((t : ℝ) - t₁))) K t
      ≈ Contract.pay t (dividendCallExercise D K r t₁ t) := by
  simpa [dividendCallExercise, ht, europeanCall] using
    cumDividendCall_equiv (D * Real.exp (r * ((t : ℝ) - t₁))) K t

private theorem price_eq_integral_exerciseValue {g : ℝ≥0 → Payoff Unit}
    (M : Market Unit Ω) (Q : Measure Ω) (t : ℝ≥0) :
    M.price Q (.pay t (g t)) = ∫ ω, M.exerciseValue g t ω ∂Q := by
  simp [Market.price_contract, Contract.value_pay, Market.exerciseValue]

omit [IsProbabilityMeasure μ] in
private theorem exerciseValue_eq_posPart (hWmeas : ∀ t, Measurable (W t))
    {S₀ m r σ k : ℝ} {g : ℝ≥0 → Payoff Unit} {t : ℝ≥0} (hg : g t = europeanCallPayoff k t)
    (ω : Ω) :
    (market μ hWmeas S₀ m r σ).exerciseValue g t ω
      = ((market μ hWmeas S₀ m r σ).deflated () t ω - Real.exp (-r * t) * k)⁺ := by
  have hd : (market μ hWmeas S₀ m r σ).deflated () t ω
      = Real.exp (-r * t) * pathAssets S₀ m σ W () t ω := by
    simp [Market.deflated, market, Real.exp_neg, div_eq_inv_mul]
  rw [Market.exerciseValue, hg, deflator_market, hd, ← mul_sub, posPart_def,
    ← mul_zero (Real.exp (-r * t)), ← mul_max_of_nonneg _ _ (Real.exp_nonneg _)]
  simp [europeanCallPayoff, Payoff.eval, scenarioAt, market]

/-- **The value of stopping at the ex-date is the European call at the unshifted strike.** At
`t₁` the dividend has not gone ex, so the exercise family is the plain call payoff, and the
expected deflated exercise value is the market's European call price at maturity `t₁`. -/
theorem expectedExercise_exDate_eq_bsCallFormula
    (hW : IsPreBrownianReal W μ) (hWmeas : ∀ t, Measurable (W t))
    {S₀ m r σ D K : ℝ} {t₁ H : ℝ≥0} (ht₁H : t₁ ≤ H) (hS₀ : 0 < S₀) (hK : 0 < K)
    (hσ : 0 < σ) (ht₁ : 0 < (t₁ : ℝ)) :
    ∫ ω, (market μ hWmeas S₀ m r σ).exerciseValue
        (dividendCallExercise D K r t₁) t₁ ω ∂ (constGirsanovMeasure hW hWmeas ((m - r) / σ) H)
      = bsCallFormula K r σ S₀ t₁ := by
  have hex : dividendCallExercise D K r t₁ t₁ = europeanCallPayoff K t₁ := by
    simp [dividendCallExercise]
  rw [← price_eq_integral_exerciseValue (market μ hWmeas S₀ m r σ)
    (constGirsanovMeasure hW hWmeas ((m - r) / σ) H) t₁, hex]
  exact price_europeanCall_eq_bsCallFormula hW hWmeas ht₁H hS₀ hK hσ ht₁

/-- **The value of waiting to the horizon is the European call at the shifted strike.** After
the ex-date the stock has dropped by the dividend grown to `T` at the money-market rate, so the
call on the stock is the call on the market's asset at the strike `K + D · e^{r(T − t₁)}` (the
reading of `Models/BlackScholes/DiscreteDividends.lean`), and the expected deflated exercise
value at the horizon is its market price. -/
theorem expectedExercise_expiry_eq_bsCallFormula
    (hW : IsPreBrownianReal W μ) (hWmeas : ∀ t, Measurable (W t))
    {S₀ m r σ D K : ℝ} {t₁ T H : ℝ≥0} (ht₁T : t₁ < T) (hTH : T ≤ H) (hS₀ : 0 < S₀)
    (hKC : 0 < K + D * Real.exp (r * ((T : ℝ) - t₁))) (hσ : 0 < σ) :
    ∫ ω, (market μ hWmeas S₀ m r σ).exerciseValue
        (dividendCallExercise D K r t₁) T ω ∂ (constGirsanovMeasure hW hWmeas ((m - r) / σ) H)
      = bsCallFormula (K + D * Real.exp (r * ((T : ℝ) - t₁))) r σ S₀ T := by
  have hopen : dividendCallExercise D K r t₁ T
      = europeanCallPayoff (K + D * Real.exp (r * ((T : ℝ) - t₁))) T := by
    simp [dividendCallExercise, ht₁T]
  rw [← price_eq_integral_exerciseValue (market μ hWmeas S₀ m r σ)
    (constGirsanovMeasure hW hWmeas ((m - r) / σ) H) T, hopen]
  exact price_europeanCall_eq_bsCallFormula hW hWmeas hTH hS₀ hKC hσ
    (NNReal.coe_pos.2 (pos_of_gt ht₁T))

/-- **The ex-date threshold.** If the dividend does not exceed the interest forgone on the
strike over the remaining life, `D ≤ K · (1 − e^{−r(T−t₁)})`, then the expected deflated
exercise value of stopping at the ex-date `t₁` is at most the expected deflated exercise value
of waiting to the horizon `T`: stopping at the ex-date captures the dividend, but waiting keeps
the strike invested, and at a fixed level the call on the deflated asset gains with maturity.
Only a dividend above the threshold can make stopping at the ex-date the better of the two. -/
theorem expectedExercise_exDate_le_expectedExercise_expiry
    (hW : IsPreBrownianReal W μ) (hWmeas : ∀ t, Measurable (W t))
    {S₀ m r σ D K : ℝ} {t₁ T H : ℝ≥0} (ht₁T : t₁ ≤ T) (hTH : T ≤ H) (hσ : 0 < σ)
    (hD : D ≤ K * (1 - Real.exp (-r * ((T : ℝ) - t₁)))) :
    ∫ ω, (market μ hWmeas S₀ m r σ).exerciseValue
        (dividendCallExercise D K r t₁) t₁ ω ∂ (constGirsanovMeasure hW hWmeas ((m - r) / σ) H)
      ≤ ∫ ω, (market μ hWmeas S₀ m r σ).exerciseValue
          (dividendCallExercise D K r t₁) T ω
          ∂ (constGirsanovMeasure hW hWmeas ((m - r) / σ) H) := by
  rcases eq_or_lt_of_le ht₁T with rfl | hlt
  · exact le_rfl
  have hprob := constGirsanovMeasure_isProbabilityMeasure hW hWmeas ((m - r) / σ) H
  have hmg := (isPricingMeasure_constGirsanovMeasure hW hWmeas (S_0 := S₀) (m := m) (r := r)
    hσ.ne' hTH).martingale ()
  have hint := hmg.integrable t₁
  have hJ := integral_posPart_sub_mono_of_martingale hmg
    (Real.exp (-r * T) * (K + D * Real.exp (r * ((T : ℝ) - t₁)))) ht₁T
  simp only [min_self, min_eq_left ht₁T] at hint hJ
  have hlevel : Real.exp (-r * T) * (K + D * Real.exp (r * ((T : ℝ) - t₁)))
      ≤ Real.exp (-r * t₁) * K := by
    have h := mul_le_mul_of_nonneg_left hD (Real.exp_pos (-r * (t₁ : ℝ))).le
    have hT : Real.exp (-r * (t₁ : ℝ)) * Real.exp (-r * ((T : ℝ) - t₁)) = Real.exp (-r * T) := by
      rw [← Real.exp_add]; ring_nf
    have ht : Real.exp (-r * (T : ℝ)) * Real.exp (r * ((T : ℝ) - t₁)) = Real.exp (-r * t₁) := by
      rw [← Real.exp_add]; ring_nf
    linear_combination h + D * ht - K * hT
  simp_rw [exerciseValue_eq_posPart hWmeas (g := dividendCallExercise D K r t₁) (t := t₁) (k := K)
      (by simp [dividendCallExercise]),
    exerciseValue_eq_posPart hWmeas (g := dividendCallExercise D K r t₁) (t := T)
      (k := K + D * Real.exp (r * ((T : ℝ) - t₁))) (by simp [dividendCallExercise, hlt])]
  exact (integral_mono (hint.sub (integrable_const _)).pos_part
    (hint.sub (integrable_const _)).pos_part
    fun ω ↦ posPart_mono (sub_le_sub_left hlevel _)).trans hJ

/-- **Every expected exercise value of the dividend call is at most the spot.** At each time the
exercise value is the call on the deflated asset at a nonnegative strike, so it is at most the
deflated asset; the deflated asset, frozen at `T`, is a martingale under the Girsanov pricing
measure, and optional stopping at a rule bounded by `T`
(`Martingale.integral_stoppedProcess`) makes its mean `S₀`. This is the bound
`blackApproximation_le_americanPrice` consumes; the driver's paths are assumed
continuous at every point, which is what the optional-stopping theorem consumes (an
`IsBrownianReal` driver has them only almost surely). The strike and the spot are taken
strictly positive, the family's convention; at a zero strike and no dividend the statement
degenerates to the martingale's optional-stopping equality. -/
theorem expectedExercise_le_spot
    (hW : IsPreBrownianReal W μ) (hWmeas : ∀ t, Measurable (W t))
    (hcont : ∀ ω, Continuous (W · ω))
    {S₀ m r σ D K : ℝ} {t₁ T H : ℝ≥0} (hTH : T ≤ H) (hS₀ : 0 < S₀) (hK : 0 < K)
    (hσ : σ ≠ 0) (hD : 0 ≤ D)
    (θ : StoppingRule (market μ hWmeas S₀ m r σ).𝓕 T) :
    ∫ ω, (market μ hWmeas S₀ m r σ).exerciseValue
        (dividendCallExercise D K r t₁) (θ.time ω) ω
        ∂ (constGirsanovMeasure hW hWmeas ((m - r) / σ) H) ≤ S₀ := by
  set Q := constGirsanovMeasure hW hWmeas ((m - r) / σ) H
  set X : ℝ≥0 → Ω → ℝ := fun t ↦ (market μ hWmeas S₀ m r σ).deflated () (min t T) with hX
  have hQprob := constGirsanovMeasure_isProbabilityMeasure hW hWmeas ((m - r) / σ) H
  have hQμ := (isEquivProbMeasure_constGirsanovMeasure hW hWmeas ((m - r) / σ) H).ac
  have hmg := (isPricingMeasure_constGirsanovMeasure hW hWmeas (S_0 := S₀) (m := m) (r := r)
    hσ hTH).martingale ()
  have hminc : Continuous fun t : ℝ≥0 ↦ min (t : ℝ≥0) T := continuous_id.min continuous_const
  have hrc : ∀ ω, IsRightContinuous (X · ω) := by
    intro ω
    have hXc : Continuous fun t : ℝ≥0 ↦ X t ω := by
      have hcoe : Continuous fun t : ℝ≥0 ↦ ((min t T : ℝ≥0) : ℝ) :=
        NNReal.continuous_coe.comp' hminc
      have hWc : Continuous fun t : ℝ≥0 ↦ W (min t T) ω := (hcont ω).comp' hminc
      have : (fun t : ℝ≥0 ↦ X t ω) = fun t : ℝ≥0 ↦ S₀ * Real.exp
          ((m - r - σ ^ 2 / 2) * ((min t T : ℝ≥0) : ℝ) + σ * W (min t T) ω) :=
        funext fun t ↦ deflated_market μ hWmeas S₀ m r σ (min t T) ω
      rw [this]
      exact (Real.continuous_exp.comp'
        (((continuous_const.mul hcoe).add (hWc.const_mul σ)))).const_mul S₀
    exact hXc.isRightContinuous
  have hsp : ∀ ω : Ω, MeasureTheory.stoppedProcess X
      (fun ω ↦ ((θ.time ω : ℝ≥0) : WithTop ℝ≥0)) T ω = X (θ.time ω) ω := by
    intro ω
    have h2 : MeasureTheory.stoppedProcess X
        (fun ω ↦ ((θ.time ω : ℝ≥0) : WithTop ℝ≥0)) T ω
        = X ((↑(θ.time ω) : WithTop ℝ≥0).untopA) ω :=
      MeasureTheory.stoppedProcess_eq_of_ge (WithTop.coe_le_coe.2 (θ.le_horizon ω))
    rw [h2]
    rfl
  have hintT : Integrable (fun ω ↦ X (θ.time ω) ω) Q := by
    rw [← funext hsp]
    exact hmg.stoppedProcess hrc θ.stopping |>.integrable T
  have hint : ∫ ω, X (θ.time ω) ω ∂Q = ∫ ω, X 0 ω ∂Q := by
    rw [← funext hsp]
    exact hmg.integral_stoppedProcess hrc θ.stopping T
  have hx0 : ∀ᵐ ω ∂Q, X 0 ω = S₀ := by
    filter_upwards [ae_asset_zero_eq hW hWmeas hQμ] with ω hω
    have h1 : (market μ hWmeas S₀ m r σ).numeraire 0 ω = 1 := by
      simp [market]
    have hd0 : (market μ hWmeas S₀ m r σ).deflated () (min (0 : ℝ≥0) T) ω
        = (market μ hWmeas S₀ m r σ).asset () 0 ω := by
      simp only [Market.deflated, min_eq_left zero_le, h1, div_one]
    simpa [hX] using hd0.trans hω
  have hint0 : ∫ ω, X 0 ω ∂Q = S₀ := by
    rw [integral_congr_ae hx0, integral_const]
    simp
  have hdom : ∀ (t : ℝ≥0), t ≤ T → ∀ ω : Ω,
      (market μ hWmeas S₀ m r σ).exerciseValue (dividendCallExercise D K r t₁) t ω ≤ X t ω := by
    intro t ht ω
    have hx : 0 ≤ (market μ hWmeas S₀ m r σ).deflated () t ω := by
      rw [deflated_market μ hWmeas S₀ m r σ]
      exact mul_nonneg hS₀.le (Real.exp_nonneg _)
    have hk : 0 ≤ K + if t₁ < t then D * Real.exp (r * ((t : ℝ) - t₁)) else 0 := by
      split_ifs with h
      · exact add_nonneg hK.le (mul_nonneg hD (Real.exp_nonneg _))
      · linarith [hK.le]
    have hgx : dividendCallExercise D K r t₁ t
        = europeanCallPayoff (K + if t₁ < t then D * Real.exp (r * ((t : ℝ) - t₁)) else 0) t := by
      simp [dividendCallExercise]
    have h := exerciseValue_eq_posPart (μ := μ) (S₀ := S₀) (m := m) (r := r) (σ := σ)
      hWmeas hgx ω
    rw [h]
    simp only [hX, min_eq_left ht]
    rcases le_total (Real.exp (-r * (t : ℝ))
        * (K + if t₁ < t then D * Real.exp (r * ((t : ℝ) - t₁)) else 0))
        ((market μ hWmeas S₀ m r σ).deflated () t ω) with hcx | hcx
    · rw [posPart_of_nonneg (by linarith [hx, hcx])]
      exact sub_le_self _ (mul_nonneg (Real.exp_nonneg _) hk)
    · rw [posPart_of_nonpos (by linarith)]
      exact hx
  have hmeasθ : Measurable (fun ω ↦ (market μ hWmeas S₀ m r σ).exerciseValue
      (dividendCallExercise D K r t₁) (θ.time ω) ω) := by
    have hθr : Measurable (fun ω ↦ ((θ.time ω : ℝ≥0) : ℝ)) :=
      measurable_coe_nnreal_real.comp θ.measurable_time
    have hif : Measurable fun ω : Ω ↦
        (if t₁ < θ.time ω then D * Real.exp (r * ((θ.time ω : ℝ) - t₁)) else 0) := by
      refine Measurable.ite ?_
        (measurable_const.mul (Real.measurable_exp.comp
          ((hθr.sub measurable_const).const_mul r))) measurable_const
      exact measurableSet_lt measurable_const θ.measurable_time
    have hstopm : StronglyMeasurable (fun ω ↦ X (θ.time ω) ω) := by
      rw [← funext hsp]
      exact ((hmg.stoppedProcess hrc θ.stopping).1 T).mono
        ((market μ hWmeas S₀ m r σ).𝓕.le T)
    have hXt : ∀ ω : Ω, X (θ.time ω) ω
        = (market μ hWmeas S₀ m r σ).deflated () (θ.time ω) ω := fun ω ↦ by
      simp only [hX, min_eq_left (θ.le_horizon ω)]
    have heq : (fun ω : Ω ↦ (market μ hWmeas S₀ m r σ).exerciseValue
        (dividendCallExercise D K r t₁) (θ.time ω) ω)
        = fun ω : Ω ↦ max (X (θ.time ω) ω - Real.exp (-r * ((θ.time ω : ℝ≥0) : ℝ))
            * (K + if t₁ < θ.time ω then D * Real.exp (r * ((θ.time ω : ℝ) - t₁)) else 0))
          (0 : ℝ) := by
      funext ω
      have hgx : dividendCallExercise D K r t₁ (θ.time ω)
          = europeanCallPayoff
              (K + if t₁ < θ.time ω then D * Real.exp (r * ((θ.time ω : ℝ) - t₁)) else 0)
              (θ.time ω) := by
        simp [dividendCallExercise]
      rw [exerciseValue_eq_posPart hWmeas hgx (t := θ.time ω) ω, hXt ω, posPart_def, max_def]
    rw [heq]
    exact (hstopm.measurable.sub ((Real.measurable_exp.comp
      (hθr.const_mul (-r))).mul (measurable_const.add hif))).max measurable_const
  have hinteg : Integrable (fun ω ↦ (market μ hWmeas S₀ m r σ).exerciseValue
      (dividendCallExercise D K r t₁) (θ.time ω) ω) Q := by
    have hgx : ∀ ω : Ω, dividendCallExercise D K r t₁ (θ.time ω)
        = europeanCallPayoff
            (K + if t₁ < θ.time ω then D * Real.exp (r * ((θ.time ω : ℝ) - t₁)) else 0)
            (θ.time ω) := fun ω ↦ by
      simp [dividendCallExercise]
    have hpos : ∀ ω : Ω, 0 ≤ (market μ hWmeas S₀ m r σ).exerciseValue
        (dividendCallExercise D K r t₁) (θ.time ω) ω := fun ω ↦ by
      rw [exerciseValue_eq_posPart (μ := μ) (S₀ := S₀) (m := m) (r := r) (σ := σ) hWmeas
        (hgx ω) (t := θ.time ω) ω]
      exact posPart_nonneg _
    have hXpos : ∀ ω : Ω, 0 ≤ X (θ.time ω) ω := fun ω ↦ by
      simp only [hX, min_eq_left (θ.le_horizon ω), deflated_market μ hWmeas S₀ m r σ]
      exact mul_nonneg hS₀.le (Real.exp_nonneg _)
    exact hintT.mono hmeasθ.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (hpos ω), Real.norm_of_nonneg (hXpos ω)]
        exact hdom (θ.time ω) (θ.le_horizon ω) ω)
  exact le_trans (integral_mono hinteg hintT
    fun ω ↦ hdom (θ.time ω) (θ.le_horizon ω) ω) (le_of_eq (hint.trans hint0))

/-- **Black's approximation bounds the American price from below.** Both candidate exercises —
waiting to the horizon (the European call at the strike shifted by the dividend grown at the
money-market rate) and stopping at the ex-date (the European call at the unshifted strike) —
are stopping rules of the exercise right, and for a driver with continuous paths every expected
exercise value is at most the spot (`expectedExercise_le_spot`), so the maximum of the two
European values is at most the American price. Black's approximation is this maximum; the true
American price is at least it. -/
theorem blackApproximation_le_americanPrice
    (hW : IsPreBrownianReal W μ) (hWmeas : ∀ t, Measurable (W t))
    (hcont : ∀ ω, Continuous (W · ω))
    {S₀ m r σ D K : ℝ} {t₁ T H : ℝ≥0} (ht₁T : t₁ < T) (hTH : T ≤ H) (hS₀ : 0 < S₀) (hK : 0 < K)
    (hσ : 0 < σ) (ht₁ : 0 < (t₁ : ℝ)) (hD : 0 ≤ D) :
    max (bsCallFormula K r σ S₀ t₁)
        (bsCallFormula (K + D * Real.exp (r * ((T : ℝ) - t₁))) r σ S₀ T)
      ≤ (market μ hWmeas S₀ m r σ).americanPrice
          (constGirsanovMeasure hW hWmeas ((m - r) / σ) H)
          (dividendCallExercise D K r t₁) T := by
  have hC : ∀ θ : StoppingRule (market μ hWmeas S₀ m r σ).𝓕 T,
      ∫ ω, (market μ hWmeas S₀ m r σ).exerciseValue
          (dividendCallExercise D K r t₁) (θ.time ω) ω
          ∂ (constGirsanovMeasure hW hWmeas ((m - r) / σ) H) ≤ S₀ := fun θ ↦
    expectedExercise_le_spot hW hWmeas hcont hTH hS₀ hK hσ.ne' hD θ
  have hKC : 0 < K + D * Real.exp (r * ((T : ℝ) - t₁)) := by positivity
  have hleg1 := expectedExercise_exDate_eq_bsCallFormula hW hWmeas (D := D) (r := r) (m := m)
    (ht₁T.le.trans hTH) hS₀ hK hσ ht₁
  have hlegT := expectedExercise_expiry_eq_bsCallFormula hW hWmeas (D := D) (r := r) (m := m)
    ht₁T hTH hS₀ hKC hσ
  have h1 : ∫ ω, (market μ hWmeas S₀ m r σ).exerciseValue
        (dividendCallExercise D K r t₁) t₁ ω ∂ (constGirsanovMeasure hW hWmeas ((m - r) / σ) H)
      ≤ (market μ hWmeas S₀ m r σ).americanPrice
          (constGirsanovMeasure hW hWmeas ((m - r) / σ) H) (dividendCallExercise D K r t₁) T := by
    simpa [StoppingRule.constant] using Market.integral_le_americanPrice hC
      (StoppingRule.constant _ _ t₁ ht₁T.le)
  have h2 : ∫ ω, (market μ hWmeas S₀ m r σ).exerciseValue
        (dividendCallExercise D K r t₁) T ω ∂ (constGirsanovMeasure hW hWmeas ((m - r) / σ) H)
      ≤ (market μ hWmeas S₀ m r σ).americanPrice
          (constGirsanovMeasure hW hWmeas ((m - r) / σ) H) (dividendCallExercise D K r t₁) T := by
    simpa [StoppingRule.constant] using Market.integral_le_americanPrice hC
      (StoppingRule.constant _ _ T le_rfl)
  rw [← hleg1, ← hlegT]
  exact max_le h1 h2

/-- **Under the ex-date threshold, Black's approximation is the European value at the
horizon.** When the dividend does not exceed the interest forgone on the strike, stopping at the
ex-date is dominated by waiting to the horizon, so the maximum of the two European values
collapses to the shifted-strike one. -/
theorem blackApproximation_eq_expiry_of_dividend_le_threshold
    (hW : IsPreBrownianReal W μ) (hWmeas : ∀ t, Measurable (W t))
    {S₀ r σ D K : ℝ} {t₁ T H : ℝ≥0} (ht₁T : t₁ < T) (hTH : T ≤ H) (hS₀ : 0 < S₀) (hK : 0 < K)
    (hσ : 0 < σ) (ht₁ : 0 < (t₁ : ℝ)) (hD : 0 ≤ D)
    (hDthr : D ≤ K * (1 - Real.exp (-r * ((T : ℝ) - t₁)))) :
    max (bsCallFormula K r σ S₀ t₁)
        (bsCallFormula (K + D * Real.exp (r * ((T : ℝ) - t₁))) r σ S₀ T)
      = bsCallFormula (K + D * Real.exp (r * ((T : ℝ) - t₁))) r σ S₀ T := by
  have hKC : 0 < K + D * Real.exp (r * ((T : ℝ) - t₁)) := by positivity
  have hleg1 := expectedExercise_exDate_eq_bsCallFormula hW hWmeas (D := D) (r := r) (m := 0)
    (ht₁T.le.trans hTH) hS₀ hK hσ ht₁
  have hlegT := expectedExercise_expiry_eq_bsCallFormula hW hWmeas (D := D) (r := r) (m := 0)
    ht₁T hTH hS₀ hKC hσ
  have hthr := expectedExercise_exDate_le_expectedExercise_expiry hW hWmeas (S₀ := S₀)
    (m := 0) ht₁T.le hTH hσ hDthr
  rw [← hleg1, ← hlegT]
  exact max_eq_right hthr

end MathFinLib.Contracts.BlackScholes
