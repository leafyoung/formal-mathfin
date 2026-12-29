/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.FTAP.Continuous.QuadraticHedge
public import MathFinLib.Pricing.FTAP.Continuous.IntegralGains
public import MathFinLib.Pricing.DynamicValue

/-!
# Risk-minimizing hedges of payment streams

A payment stream has a cumulative discounted payment process `A`. The hedger's
discounted portfolio value just after payments is `W`, and the trading gain is
`Y`. The cumulative cost is `W - Y + A`. Its conditional squared increment to
the final date measures the risk remaining at each valuation date.

For locally square-integrable martingale prices, the Galtchouk–Kunita–Watanabe
decomposition of the cumulative payment martingale gives the risk-minimizing gain.
The ex-dividend value is the conditional expectation of remaining discounted
payments. The residual risk comes from the increment of the orthogonal martingale.

## Main definitions

* `paymentHedgeRisk`: the conditional squared increment of cumulative cost.

## Main results

* `IsKunitaWatanabeDecomposition.condExp_sq_sub_eq`: conditional Pythagoras for
  the cost of a hedge evaluated from an intermediate date.
* `exists_riskMinimizingPaymentHedge`: existence and conditional optimality for
  dated payments in a martingale market.
* `IsKunitaWatanabeDecomposition.eq_of_paymentHedgeRisk_le`: uniqueness of the
  after-payment value and trading gain at each date.
* `Market.IsPricingMeasure.exists_riskMinimizingPaymentHedge`: the optimum for
  the ordinary contract cashflows and market gain process.

## References

* [T. Møller, *Risk-minimizing hedging strategies for insurance payment processes*][Moller2001]
* [H. Kunita and S. Watanabe, *On square integrable martingales*][KunitaWatanabe1967]

## Tags

quadratic hedging, insurance payments, risk minimization, conditional expectation, MSC 91G20
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal

variable {Ω ι : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ} {S : ι → ℝ≥0 → Ω → ℝ}
  {V Y L Z : ℝ≥0 → Ω → ℝ} {H G : ι → ℝ≥0 × Ω → ℝ}
  [IsFiniteMeasure P] [𝓕.IsComplete P] [𝓕.IsRightContinuous]

/-- The conditional squared cost of a portfolio with after-payment value `W` and
gain process `Y` when cumulative discounted payments are `A`. -/
noncomputable def paymentHedgeRisk (P : Measure Ω) (𝓕 : Filtration ℝ≥0 mΩ)
    (A W Y : ℝ≥0 → Ω → ℝ) (t T : ℝ≥0) : Ω → ℝ :=
  P[((W - Y + A) T - (W - Y + A) t) ^ 2 | 𝓕 t]

/-- Conditional Pythagoras at date `t`. Today's value discrepancy, the future
difference of trading gains, and the future orthogonal loss contribute separate
squares to the conditional hedging error. -/
theorem IsKunitaWatanabeDecomposition.condExp_sq_sub_eq
    (h : IsKunitaWatanabeDecomposition 𝓕 P S V H Y L) (hV : IsSquareIntegrable V 𝓕 P)
    (hS : ∀ i, IsLocalMartingale (S i) 𝓕 P) (hSa : ∀ i, StronglyAdapted 𝓕 (S i))
    (hSc : ∀ i ω, IsCadlag (S i · ω)) (hZ : IsVectorIntegral 𝓕 P S G Z)
    (hZs : IsSquareIntegrable Z 𝓕 P) {t T : ℝ≥0} (ht : t ≤ T)
    {ξ : Ω → ℝ} (hξ : StronglyMeasurable[𝓕 t] ξ) (hξ2 : MemLp ξ 2 P) :
    P[(V T - ξ - (Z T - Z t)) ^ 2 | 𝓕 t] =ᵐ[P]
      (V t - ξ) ^ 2 + P[((Y - Z) T - (Y - Z) t) ^ 2 | 𝓕 t] +
        P[(L T - L t) ^ 2 | 𝓕 t] := by
  let D := Y - Z
  let a := V t - ξ
  let b := D T - D t
  let c := L T - L t
  have hD : IsVectorIntegral 𝓕 P S (H + (-1 : ℝ) • G) D := by
    simpa [D, sub_eq_add_neg] using h.isVectorIntegral.add_smul hZ (-1)
  have hDs : IsSquareIntegrable D 𝓕 P := h.isSquareIntegrable_integral.sub hZs
  have hLs := h.isSquareIntegrable_orthogonal
  have ha := (hV.martingale.stronglyAdapted t).sub hξ
  have ha₂ : MemLp a 2 P := (hV.memLp_two t).sub hξ2
  have hb₂ : MemLp b 2 P := (hDs.memLp_two T).sub (hDs.memLp_two t)
  have hc₂ : MemLp c 2 P := (hLs.memLp_two T).sub (hLs.memLp_two t)
  have incMean {N : ℝ≥0 → Ω → ℝ} (hN : IsSquareIntegrable N 𝓕 P) :
      P[N T - N t | 𝓕 t] =ᵐ[P] (0 : Ω → ℝ) := by
    have hint := hN.martingale.integrable
    filter_upwards [condExp_sub (hint T) (hint t) (𝓕 t), hN.martingale.2 t T ht] with ω h₁ h₂
    rw [condExp_of_stronglyMeasurable (𝓕.le t) (hN.martingale.stronglyAdapted t)
      (hint t)] at h₁
    simpa [h₂] using h₁
  have orthoKnown {f : Ω → ℝ} (hf : MemLp f 2 P) (hzero : P[f | 𝓕 t] =ᵐ[P] (0 : Ω → ℝ)) :
      P[a * f | 𝓕 t] =ᵐ[P] (0 : Ω → ℝ) := by
    filter_upwards [condExp_mul_of_stronglyMeasurable_left ha (ha₂.integrable_mul hf)
      (hf.integrable one_le_two), hzero] with ω h₁ h₂
    simpa [h₂] using h₁
  have hab := orthoKnown hb₂ (incMean hDs)
  have hac := orthoKnown hc₂ (incMean hLs)
  have hbc : P[b * c | 𝓕 t] =ᵐ[P] (0 : Ω → ℝ) := by
    have hDT := hDs.memLp_two T
    have hDt := hDs.memLp_two t
    have hLT := hLs.memLp_two T
    have hLt := hLs.memLp_two t
    have left : Integrable (L T * D T) P := hLT.integrable_mul hDT
    have cross₁ : Integrable (L t * D T) P := hLt.integrable_mul hDT
    have cross₂ : Integrable (D t * L T) P := hDt.integrable_mul hLT
    have right : Integrable (L t * D t) P := hLt.integrable_mul hDt
    have eqn : b * c = (L T * D T - (L t * D T + D t * L T)) + L t * D t := by
      ext ω
      dsimp [b, c, Pi.mul_apply, Pi.add_apply, Pi.sub_apply]
      ring
    rw [eqn]
    filter_upwards [condExp_add (left.sub (cross₁.add cross₂)) right (𝓕 t),
      condExp_sub left (cross₁.add cross₂) (𝓕 t), condExp_add cross₁ cross₂ (𝓕 t),
      (h.martingale_mul hS hSa hSc hD hDs).2 t T ht,
      condExp_mul_of_stronglyMeasurable_left (hLs.martingale.stronglyAdapted t) cross₁
        (hDs.martingale.integrable T),
      condExp_mul_of_stronglyMeasurable_left (hDs.martingale.stronglyAdapted t) cross₂
        (hLs.martingale.integrable T), hDs.martingale.2 t T ht, hLs.martingale.2 t T ht]
      with ω h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
    rw [condExp_of_stronglyMeasurable (𝓕.le t) ((hLs.martingale.stronglyAdapted t).mul
      (hDs.martingale.stronglyAdapted t)) right] at h₁
    change P[L T * D T | 𝓕 t] ω = L t ω * D t ω at h₄
    change P[L t * D T | 𝓕 t] ω = L t ω * P[D T | 𝓕 t] ω at h₅
    change P[D t * L T | 𝓕 t] ω = D t ω * P[L T | 𝓕 t] ω at h₆
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.zero_apply] at h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ ⊢
    rw [h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈]
    ring
  have habc : P[(a + b) * c | 𝓕 t] =ᵐ[P] (0 : Ω → ℝ) := by
    rw [add_mul]
    filter_upwards [condExp_add (ha₂.integrable_mul hc₂) (hb₂.integrable_mul hc₂) (𝓕 t),
      hac, hbc] with ω h₁ h₂ h₃
    simpa [h₂, h₃] using h₁
  have split {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P)
      (horth : P[f * g | 𝓕 t] =ᵐ[P] (0 : Ω → ℝ)) :
      P[(f + g) ^ 2 | 𝓕 t] =ᵐ[P] P[f ^ 2 | 𝓕 t] + P[g ^ 2 | 𝓕 t] := by
    have hf₂ : Integrable (f ^ 2) P := hf.integrable_sq
    have hg₂ : Integrable (g ^ 2) P := hg.integrable_sq
    have eqn : (f + g) ^ 2 = f ^ 2 + g ^ 2 + (2 : ℝ) • (f * g) := by
      ext ω
      simp only [Pi.add_apply, Pi.pow_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
      ring
    rw [eqn]
    filter_upwards [condExp_add (hf₂.add hg₂)
      (Integrable.smul (2 : ℝ) (hf.integrable_mul hg)) (𝓕 t),
      condExp_add hf₂ hg₂ (𝓕 t), condExp_smul (μ := P) (2 : ℝ) (f * g) (𝓕 t),
      horth] with ω h₁ h₂ h₃ h₄
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at h₁ h₂ h₃ h₄ ⊢
    rw [h₁, h₂, h₃, h₄, mul_zero, add_zero]
  have eqn : V T - ξ - (Z T - Z t) =ᵐ[P] a + b + c := by
    filter_upwards [h.ae_eq] with ω hω
    simp only [a, b, c, D, Pi.sub_apply, Pi.add_apply, hω t, hω T]
    ring
  have hsq : (V T - ξ - (Z T - Z t)) ^ 2 =ᵐ[P] (a + b + c) ^ 2 :=
    eqn.mono fun ω hω ↦ by simp only [Pi.pow_apply, hω]
  refine (condExp_congr_ae hsq).trans ?_
  filter_upwards [split (ha₂.add hb₂) hc₂ habc, split ha₂ hb₂ hab] with ω h₁ h₂
  rw [condExp_of_stronglyMeasurable (𝓕.le t) (ha.pow 2) ha₂.integrable_sq] at h₂
  rw [Pi.add_apply, h₂] at h₁
  exact h₁

/-- The risk of a payment hedge ending with zero portfolio value decomposes into
the squared after-payment value discrepancy, the conditional squared difference of
future trading gains, and the residual risk of the Galtchouk–Kunita–Watanabe hedge. -/
theorem IsKunitaWatanabeDecomposition.paymentHedgeRisk_ae_eq
    (h : IsKunitaWatanabeDecomposition 𝓕 P S V H Y L) (hV : IsSquareIntegrable V 𝓕 P)
    (hS : ∀ i, IsLocalMartingale (S i) 𝓕 P) (hSa : ∀ i, StronglyAdapted 𝓕 (S i))
    (hSc : ∀ i ω, IsCadlag (S i · ω)) (hZ : IsVectorIntegral 𝓕 P S G Z)
    (hZs : IsSquareIntegrable Z 𝓕 P) {A W : ℝ≥0 → Ω → ℝ} {t T : ℝ≥0} (ht : t ≤ T)
    (hVT : V T =ᵐ[P] A T) (hWT : W T =ᵐ[P] 0)
    (hAt : StronglyMeasurable[𝓕 t] (A t)) (hWt : StronglyMeasurable[𝓕 t] (W t))
    (hAt₂ : MemLp (A t) 2 P) (hWt₂ : MemLp (W t) 2 P) :
    paymentHedgeRisk P 𝓕 A W Z t T =ᵐ[P]
      (V t - (W t + A t)) ^ 2 + P[((Y - Z) T - (Y - Z) t) ^ 2 | 𝓕 t] +
        P[(L T - L t) ^ 2 | 𝓕 t] := by
  have hcost : ((W - Z + A) T - (W - Z + A) t) ^ 2 =ᵐ[P]
      (V T - (W t + A t) - (Z T - Z t)) ^ 2 := by
    filter_upwards [hVT, hWT] with ω h₁ h₂
    simp only [Pi.pow_apply, Pi.sub_apply, Pi.add_apply, Pi.zero_apply, h₁, h₂]
    congr 1
    ring
  exact (condExp_congr_ae hcost).trans
    (h.condExp_sq_sub_eq hV hS hSa hSc hZ hZs ht (hWt.add hAt) (hWt₂.add hAt₂))

/-- Risk minimization for a stream of discounted payments in a market with
locally square-integrable martingale prices. The after-payment value is `V - A`,
where `V` is the martingale of total payments. The hedging gain `Y` and residual
`L` come from its Galtchouk–Kunita–Watanabe decomposition. At every date up to
the horizon, the conditional squared cost is minimal among all square-integrable
competitors whose value is zero after the final payment. -/
theorem exists_riskMinimizingPaymentHedge
    (hSi : ∀ i, IsIntegrator 𝓕 P (S i))
    (hS : ∀ i, IsLocallySquareIntegrable (S i) 𝓕 P)
    {A : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (hA : StronglyAdapted 𝓕 A) (hA₂ : ∀ t, MemLp (A t) 2 P)
    (hAc : ∀ ω, IsCadlag (A · ω)) :
    ∃ V H Y L, IsSquareIntegrable V 𝓕 P ∧ IsKunitaWatanabeDecomposition 𝓕 P S V H Y L ∧
      (∀ t, V t =ᵐ[P] P[A T | 𝓕 t]) ∧ ((V - A) T =ᵐ[P] 0) ∧
      (∀ ω, IsCadlag ((V - A) · ω)) ∧
      (∀ t ≤ T, paymentHedgeRisk P 𝓕 A (V - A) Y t T =ᵐ[P] P[(L T - L t) ^ 2 | 𝓕 t]) ∧
      ∀ (W : ℝ≥0 → Ω → ℝ) (G : ι → ℝ≥0 × Ω → ℝ) (Z : ℝ≥0 → Ω → ℝ),
        StronglyAdapted 𝓕 W → (∀ t, MemLp (W t) 2 P) → W T =ᵐ[P] 0 →
        IsVectorIntegral 𝓕 P S G Z → IsSquareIntegrable Z 𝓕 P → ∀ t ≤ T,
        paymentHedgeRisk P 𝓕 A (V - A) Y t T ≤ᵐ[P] paymentHedgeRisk P 𝓕 A W Z t T := by
  have hSa (i : ι) := (hSi i).adapted
  have hSc (i : ι) := (hSi i).cadlag
  have hSl (i : ι) : IsLocalMartingale (S i) 𝓕 P :=
    (hS i).mono fun _ h ↦ ⟨h.martingale, h.cadlag⟩
  obtain ⟨V, hV, hVE⟩ := exists_isSquareIntegrable_ae_eq_condExp
    (𝓕 := 𝓕) (hA₂ T)
  obtain ⟨H, Y, L, h⟩ := exists_isKunitaWatanabeDecomposition hS hSa hSc hV
  have hVT : V T =ᵐ[P] A T := by
    simpa only [condExp_of_stronglyMeasurable (𝓕.le T) (hA T) ((hA₂ T).integrable one_le_two)]
      using hVE T
  have hVzero : (V - A) T =ᵐ[P] 0 :=
    hVT.mono fun ω hω ↦ by simp only [Pi.sub_apply, Pi.zero_apply, hω, sub_self]
  have hmin (t : ℝ≥0) (ht : t ≤ T) :
      paymentHedgeRisk P 𝓕 A (V - A) Y t T =ᵐ[P] P[(L T - L t) ^ 2 | 𝓕 t] := by
    have hE := h.paymentHedgeRisk_ae_eq hV hSl hSa hSc h.isVectorIntegral
      h.isSquareIntegrable_integral ht hVT hVzero (hA t)
      ((hV.martingale.stronglyAdapted t).sub (hA t)) (hA₂ t)
      ((hV.memLp_two t).sub (hA₂ t))
    simpa only [Pi.sub_apply, sub_add_cancel, sub_self, zero_pow
      (by decide : (2 : ℕ) ≠ 0), condExp_zero, zero_add] using hE
  refine ⟨V, H, Y, L, hV, h, hVE, hVzero,
    fun ω ↦ (hV.cadlag ω).sub (hAc ω), hmin, ?_⟩
  intro W G Z hW hW₂ hWT hZ hZ₂ t ht
  have hZrisk := h.paymentHedgeRisk_ae_eq hV hSl hSa hSc hZ hZ₂ ht hVT hWT
    (hA t) (hW t) (hA₂ t) (hW₂ t)
  have hnn : 0 ≤ᵐ[P] P[((Y - Z) T - (Y - Z) t) ^ 2 | 𝓕 t] :=
    condExp_nonneg (.of_forall fun ω ↦ by simp only [Pi.pow_apply, Pi.zero_apply]; positivity)
  filter_upwards [hmin t ht, hZrisk, hnn] with ω h₁ h₂ h₃
  rw [h₁, h₂]
  simp only [Pi.add_apply, Pi.pow_apply, Pi.zero_apply] at h₃ ⊢
  linarith [sq_nonneg ((V t - (W t + A t)) ω)]

/-- A payment hedge whose conditional risk is no larger than the orthogonal
residual at each date has the same after-payment value and the same gains
as the Galtchouk–Kunita–Watanabe hedge, almost surely at each date. -/
theorem IsKunitaWatanabeDecomposition.eq_of_paymentHedgeRisk_le
    (h : IsKunitaWatanabeDecomposition 𝓕 P S V H Y L) (hV : IsSquareIntegrable V 𝓕 P)
    (hS : ∀ i, IsLocalMartingale (S i) 𝓕 P) (hSa : ∀ i, StronglyAdapted 𝓕 (S i))
    (hSc : ∀ i ω, IsCadlag (S i · ω)) (hZ : IsVectorIntegral 𝓕 P S G Z)
    (hZs : IsSquareIntegrable Z 𝓕 P) {A W : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (hVT : V T =ᵐ[P] A T) (hWT : W T =ᵐ[P] 0)
    (hA : StronglyAdapted 𝓕 A) (hW : StronglyAdapted 𝓕 W)
    (hA₂ : ∀ t, MemLp (A t) 2 P) (hW₂ : ∀ t, MemLp (W t) 2 P)
    (hmin : ∀ t ≤ T, paymentHedgeRisk P 𝓕 A W Z t T ≤ᵐ[P] P[(L T - L t) ^ 2 | 𝓕 t]) :
    ∀ t ≤ T, (W t =ᵐ[P] V t - A t) ∧ (Z t =ᵐ[P] Y t) := by
  let D := Y - Z
  have hpenalty (t : ℝ≥0) (ht : t ≤ T) :
      (W t =ᵐ[P] V t - A t) ∧ (P[(D T - D t) ^ 2 | 𝓕 t] =ᵐ[P] (0 : Ω → ℝ)) := by
    have hsplit := h.paymentHedgeRisk_ae_eq hV hS hSa hSc hZ hZs ht hVT hWT
      (hA t) (hW t) (hA₂ t) (hW₂ t)
    have hnn : 0 ≤ᵐ[P] P[(D T - D t) ^ 2 | 𝓕 t] :=
      condExp_nonneg (.of_forall fun ω ↦ sq_nonneg _)
    have hz : ∀ᵐ ω ∂P, (V t ω - (W t ω + A t ω)) ^ 2 = 0 ∧
        P[(D T - D t) ^ 2 | 𝓕 t] ω = 0 := by
      filter_upwards [hsplit, hmin t ht, hnn] with ω hs hm hω
      rw [hs] at hm
      simp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply, Pi.zero_apply, D] at hm hω ⊢
      exact ⟨by linarith [sq_nonneg (V t ω - (W t ω + A t ω))],
        by linarith [sq_nonneg (V t ω - (W t ω + A t ω))]⟩
    exact ⟨hz.mono fun ω hω ↦ by
      simp only [Pi.sub_apply]
      linarith [(pow_eq_zero_iff two_ne_zero).1 hω.1], hz.mono fun _ hω ↦ hω.2⟩
  have hd := (h.isSquareIntegrable_integral.sub hZs).memLp_two
  have hzeroInt : ∫ ω, ((D T - D 0) ^ 2) ω ∂P = 0 :=
    (integral_condExp (𝓕.le 0)).symm.trans (integral_eq_zero_of_ae (hpenalty 0 zero_le).2)
  have hzeroSq := (integral_eq_zero_iff_of_nonneg (f := (D T - D 0) ^ 2)
    (fun _ ↦ sq_nonneg _) ((hd T).sub (hd 0)).integrable_sq).1 hzeroInt
  have hterminal : Z T =ᵐ[P] Y T := by
    filter_upwards [hzeroSq, h.isVectorIntegral.zero_ae_eq, hZ.zero_ae_eq] with ω h₁ h₂ h₃
    have h₄ := (pow_eq_zero_iff two_ne_zero).1 h₁
    simp only [D, Pi.sub_apply, h₂, h₃, sub_self, sub_zero] at h₄
    exact (sub_eq_zero.1 h₄).symm
  intro t ht
  exact ⟨(hpenalty t ht).1, ((hZs.martingale.2 t T ht).symm.trans
    (condExp_congr_ae hterminal)).trans (h.isSquareIntegrable_integral.martingale.2 t T ht)⟩

namespace Market

open Contracts

/-- A contract's deflated ex-dividend price is the after-payment value of a
risk-minimizing hedge under the chosen pricing law. The numéraire starts at one
so that deflated cashflows and trading gains use the same units. -/
theorem IsPricingMeasure.exists_riskMinimizingPaymentHedge
    {M : Market ι Ω} {Q : Measure Ω} {C : Type*} [HasCashflows ι C] {c : C} {T : ℝ≥0}
    [M.𝓕.IsComplete Q] [M.𝓕.IsRightContinuous] (hQ : M.IsPricingMeasure T Q)
    (hN₀ : ∀ ω, M.numeraire 0 ω = 1) (hC : M.CashflowValueInputs Q c)
    (hDates : ∀ ω, ∀ p ∈ HasCashflows.cashflows c (scenarioAt M.asset ω), p.1 ≤ T)
    (hS₂ : ∀ i, MemLp (M.priceGain T i T) 2 Q)
    (hSc : ∀ i ω, IsCadlag (M.priceGain T i · ω))
    (hA₂ : ∀ t, MemLp (M.paidPV t c) 2 Q) (hAc : ∀ ω, IsCadlag fun t ↦ M.paidPV t c ω) :
    ∃ V H Y L, IsKunitaWatanabeDecomposition M.𝓕 Q (M.priceGain T) V H Y L ∧
      (∀ t, V t - M.paidPV t c =ᵐ[Q]
        fun ω ↦ M.exDividendPriceAt Q t c ω / M.numeraire t ω) ∧
      (∀ t ≤ T, paymentHedgeRisk Q M.𝓕 (M.paidPV · c) (V - (M.paidPV · c)) Y t T
        =ᵐ[Q] Q[(L T - L t) ^ 2 | M.𝓕 t]) ∧
      ∀ (W : ℝ≥0 → Ω → ℝ) (G : ι → ℝ≥0 × Ω → ℝ) (Z : ℝ≥0 → Ω → ℝ),
        StronglyAdapted M.𝓕 W → (∀ t, MemLp (W t) 2 Q) → W T =ᵐ[Q] 0 →
        IsVectorIntegral M.𝓕 Q (M.priceGain T) G Z → IsSquareIntegrable Z M.𝓕 Q → ∀ t ≤ T,
        paymentHedgeRisk Q M.𝓕 (M.paidPV · c) (V - (M.paidPV · c)) Y t T
          ≤ᵐ[Q] paymentHedgeRisk Q M.𝓕 (M.paidPV · c) W Z t T := by
  have := hQ.isProb
  have hm (i : ι) : Martingale (M.priceGain T i) M.𝓕 Q := (hQ.martingale i).sub
    (martingale_const_fun M.𝓕 Q (M.stronglyAdapted_deflated i 0)
      (by simpa using (hQ.martingale i).integrable 0))
  have hs (i : ι) : IsSquareIntegrable (M.priceGain T i) M.𝓕 Q := by
    refine isSquareIntegrable_of_ae_eq_condExp (hS₂ i) (M.stronglyAdapted_priceGain T i)
      (hSc i) fun t ↦ ?_
    rcases le_total t T with ht | ht
    · exact ((hm i).2 _ _ ht).symm
    · have he : M.priceGain T i t = M.priceGain T i T := by
        funext ω
        simp only [Market.priceGain, min_eq_right ht, min_self]
      rw [he, condExp_of_stronglyMeasurable (M.𝓕.le t)
        ((M.stronglyAdapted_priceGain T i T).mono (M.𝓕.mono ht)) ((hS₂ i).integrable one_le_two)]
  have hS (i : ι) : IsIntegrator M.𝓕 Q (M.priceGain T i) :=
    isIntegrator_of_isLocalMartingale
      (ProbabilityTheory.Martingale.IsLocalMartingale (hm i) (hSc i))
      (M.stronglyAdapted_priceGain T i) (hSc i)
  obtain ⟨V, H, Y, L, -, hg, hV, -, -, hrisk, hmin⟩ :=
    MathFinLib.exists_riskMinimizingPaymentHedge (T := T) hS
      (fun i ↦ (hs i).isLocallySquareIntegrable) hC.paid_adapted hA₂ hAc
  have hlast : M.paidPV T c = M.cashflowPV c := by
    have he : M.remainingPV T c = 0 :=
      funext fun ω ↦ HasCashflows.remainingPV_eq_zero_of_dates_le _ _ _ (hDates ω)
    simpa only [he, add_zero] using (paidPV_add_remainingPV (M := M) (c := c) T)
  refine ⟨V, H, Y, L, hg, fun t ↦ ?_, hrisk, hmin⟩
  filter_upwards [hV t, deflatedGains_ae_eq_condExp hC t] with ω h₁ h₂
  rw [hlast] at h₁
  rw [deflatedGains, Pi.add_apply] at h₂
  simp only [deflator, hN₀, one_div] at h₂
  simp only [Pi.sub_apply, div_eq_mul_inv]
  rw [h₁, ← h₂]
  ring

end Market

end MathFinLib
