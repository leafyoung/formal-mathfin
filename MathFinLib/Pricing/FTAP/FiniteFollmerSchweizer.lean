/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.FTAP.FTAPMultiState
public import MathFinLib.Probability.Discrete.MartingaleTransform
public import MathFinLib.Probability.Martingales.MartingaleFrozen

/-!
# The finite-date Föllmer–Schweizer decomposition

For a discounted asset with drift, the projection at a date uses the
*centered* increment of the asset. Its conditional regression coefficient is
the predictable holding. Subtracting the conditional mean gain from the
conditional future value gives the current value. The cost increment has
conditional mean zero and is orthogonal to the centered price increment.

On a finite state space the backward recursion then constructs a
Föllmer–Schweizer decomposition for every terminal claim, for one asset whose
conditional variance is positive at every trading date.

## Main definitions

* `FiniteFollmerSchweizer.innovation`: the price increment with its conditional mean removed.
* `FiniteFollmerSchweizer.holding`: the one-step conditional regression coefficient.
* `FiniteFollmerSchweizer.value`: the backward value recursion.

## Main results

* `FiniteFollmerSchweizer.conditionalNormalEquations`: the conditional cost and
  its product with the price innovation have mean zero.
* `FiniteFollmerSchweizer.conditionalRisk_eq`: the one-step risk of any competing
  holding and after-trade value exceeds the risk of the recursion by its squared error.
* `FiniteFollmerSchweizer.exists_decomposition`: the claim is initial value plus
  predictable trading gains plus a martingale orthogonal to price innovations.

## References

* [H. Föllmer and M. Schweizer, *Hedging of contingent claims under incomplete
  information*][FollmerSchweizer1991]
* [H. Föllmer and A. Schied, *Stochastic Finance*][FollmerSchied]

## Tags

Föllmer–Schweizer decomposition, quadratic hedging, drift, conditional regression, MSC 91G20
-/

@[expose] public section

namespace MathFinLib.FiniteFollmerSchweizer

open MeasureTheory ProbabilityTheory Filter

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The martingale increment of the discounted price at the next trading date. -/
noncomputable def innovation (𝓕 : Filtration ℕ ‹MeasurableSpace Ω›) (P : Measure Ω)
    (S : ℕ → Ω → ℝ) (t : ℕ) : Ω → ℝ :=
  S (t + 1) - S t - P[S (t + 1) - S t | 𝓕 t]

/-- The conditional covariance with the price increment divided by its
conditional variance. -/
noncomputable def holding (𝓕 : Filtration ℕ ‹MeasurableSpace Ω›) (P : Measure Ω)
    (S : ℕ → Ω → ℝ) (t : ℕ) (U : Ω → ℝ) : Ω → ℝ :=
  P[U * innovation 𝓕 P S t | 𝓕 t] / P[(innovation 𝓕 P S t) ^ 2 | 𝓕 t]

/-- The value before the next date is the conditional expectation of the next
value less the conditional gain of the regression holding. -/
noncomputable def previousValue (𝓕 : Filtration ℕ ‹MeasurableSpace Ω›) (P : Measure Ω)
    (S : ℕ → Ω → ℝ) (t : ℕ) (U : Ω → ℝ) : Ω → ℝ :=
  P[U | 𝓕 t] - holding 𝓕 P S t U * P[S (t + 1) - S t | 𝓕 t]

variable {𝓕 : Filtration ℕ ‹MeasurableSpace Ω›} {P : Measure Ω} {S : ℕ → Ω → ℝ}
  {t : ℕ} {U : Ω → ℝ}

theorem stronglyMeasurable_holding : StronglyMeasurable[𝓕 t] (holding 𝓕 P S t U) := by
  have hn : Measurable[𝓕 t] P[U * innovation 𝓕 P S t | 𝓕 t] :=
    stronglyMeasurable_condExp.measurable
  have hd : Measurable[𝓕 t] P[(innovation 𝓕 P S t) ^ 2 | 𝓕 t] :=
    stronglyMeasurable_condExp.measurable
  exact (hn.div hd).stronglyMeasurable

theorem stronglyMeasurable_previousValue :
    StronglyMeasurable[𝓕 t] (previousValue 𝓕 P S t U) :=
  stronglyMeasurable_condExp.sub (stronglyMeasurable_holding.mul stronglyMeasurable_condExp)

variable [Finite Ω] [MeasurableSingletonClass Ω] [IsFiniteMeasure P]

/-- If the martingale increment has a positive conditional variance, the residual has conditional
mean zero and is conditionally orthogonal to the increment, even when the discounted price has
drift. -/
theorem conditionalNormalEquations
    (hvar : ∀ᵐ ω ∂P, 0 < P[(innovation 𝓕 P S t) ^ 2 | 𝓕 t] ω) :
    let R := U - previousValue 𝓕 P S t U - holding 𝓕 P S t U * (S (t + 1) - S t)
    P[R | 𝓕 t] =ᵐ[P] (0 : Ω → ℝ) ∧
      P[R * innovation 𝓕 P S t | 𝓕 t] =ᵐ[P] (0 : Ω → ℝ) := by
  let D := S (t + 1) - S t
  let d := innovation 𝓕 P S t
  let β := holding 𝓕 P S t U
  let V := previousValue 𝓕 P S t U
  let R := U - V - β * D
  have hint (f : Ω → ℝ) : Integrable f P := Integrable.of_finite
  have hcenter : P[d | 𝓕 t] =ᵐ[P] (0 : Ω → ℝ) := by
    change P[D - P[D | 𝓕 t] | 𝓕 t] =ᵐ[P] 0
    filter_upwards [condExp_sub (hint D) (hint (P[D | 𝓕 t])) (𝓕 t)] with ω hω
    rw [condExp_of_stronglyMeasurable (𝓕.le t) stronglyMeasurable_condExp (hint _)] at hω
    simpa only [Pi.sub_apply, sub_self, Pi.zero_apply] using hω
  have hknown {f g : Ω → ℝ} (hf : StronglyMeasurable[𝓕 t] f)
      (hg : P[g | 𝓕 t] =ᵐ[P] (0 : Ω → ℝ)) :
      P[f * g | 𝓕 t] =ᵐ[P] (0 : Ω → ℝ) := by
    filter_upwards [condExp_mul_of_stronglyMeasurable_left hf (hint (f * g)) (hint g), hg]
      with ω h₁ h₂
    simpa [h₂] using h₁
  have hR : R = U - P[U | 𝓕 t] - β * d := by
    ext ω
    simp only [R, V, previousValue, D, d, innovation, β, Pi.sub_apply, Pi.mul_apply]
    ring
  change P[R | 𝓕 t] =ᵐ[P] 0 ∧ P[R * d | 𝓕 t] =ᵐ[P] 0
  rw [hR]
  constructor
  · filter_upwards [condExp_sub (hint (U - P[U | 𝓕 t])) (hint (β * d)) (𝓕 t),
      condExp_sub (hint U) (hint (P[U | 𝓕 t])) (𝓕 t),
      hknown (show StronglyMeasurable[𝓕 t] β from stronglyMeasurable_holding) hcenter]
      with ω h₁ h₂ h₃
    rw [condExp_of_stronglyMeasurable (𝓕.le t) stronglyMeasurable_condExp (hint _)] at h₂
    simp only [Pi.sub_apply, Pi.zero_apply] at h₁ h₂ h₃ ⊢
    rw [h₁, h₂, h₃, sub_self, sub_self]
  · have heq : (U - P[U | 𝓕 t] - β * d) * d =
        U * d - P[U | 𝓕 t] * d - β * d ^ 2 := by ring
    rw [heq]
    filter_upwards [condExp_sub (hint (U * d - P[U | 𝓕 t] * d)) (hint (β * d ^ 2)) (𝓕 t),
      condExp_sub (hint (U * d)) (hint (P[U | 𝓕 t] * d)) (𝓕 t),
      hknown stronglyMeasurable_condExp hcenter,
      condExp_mul_of_stronglyMeasurable_left
        (show StronglyMeasurable[𝓕 t] β from stronglyMeasurable_holding)
        (hint (β * d ^ 2)) (hint (d ^ 2)), hvar] with ω h₁ h₂ h₃ h₄ hω
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.zero_apply] at h₁ h₂ h₃ h₄ ⊢
    rw [h₁, h₂, h₃, h₄, sub_zero]
    change P[U * d | 𝓕 t] ω - (P[U * d | 𝓕 t] ω /
      P[d ^ 2 | 𝓕 t] ω) * P[d ^ 2 | 𝓕 t] ω = 0
    rw [div_mul_cancel₀ _ hω.ne', sub_self]

/-- The one-step conditional risk has the usual least-squares decomposition.
A competitor can use any current value and holding known at the date. -/
theorem conditionalRisk_eq
    (hvar : ∀ᵐ ω ∂P, 0 < P[(innovation 𝓕 P S t) ^ 2 | 𝓕 t] ω)
    {v k : Ω → ℝ} (hv : StronglyMeasurable[𝓕 t] v) (hk : StronglyMeasurable[𝓕 t] k) :
    let D := S (t + 1) - S t
    let R := U - previousValue 𝓕 P S t U - holding 𝓕 P S t U * D
    let W := previousValue 𝓕 P S t U - v + (holding 𝓕 P S t U - k) * D
    P[(U - v - k * D) ^ 2 | 𝓕 t] =ᵐ[P] P[R ^ 2 | 𝓕 t] + P[W ^ 2 | 𝓕 t] := by
  let D := S (t + 1) - S t
  let d := innovation 𝓕 P S t
  let β := holding 𝓕 P S t U
  let V := previousValue 𝓕 P S t U
  let R := U - V - β * D
  let W := V - v + (β - k) * D
  have hβ : StronglyMeasurable[𝓕 t] β := stronglyMeasurable_holding
  have hV : StronglyMeasurable[𝓕 t] V := stronglyMeasurable_previousValue
  have hint (f : Ω → ℝ) : Integrable f P := Integrable.of_finite
  have ⟨hR, hRd⟩ := conditionalNormalEquations (U := U) hvar
  have hR : P[R | 𝓕 t] =ᵐ[P] (0 : Ω → ℝ) := hR
  have hRd : P[R * d | 𝓕 t] =ᵐ[P] (0 : Ω → ℝ) := hRd
  have pull (f g : Ω → ℝ) (hf : StronglyMeasurable[𝓕 t] f)
      (hg : P[g | 𝓕 t] =ᵐ[P] (0 : Ω → ℝ)) :
      P[f * g | 𝓕 t] =ᵐ[P] (0 : Ω → ℝ) := by
    filter_upwards [condExp_mul_of_stronglyMeasurable_left hf (hint (f * g)) (hint g), hg]
      with ω h₁ h₂
    simpa [h₂] using h₁
  let A := V - v + (β - k) * P[D | 𝓕 t]
  have hA : StronglyMeasurable[𝓕 t] A :=
    (hV.sub hv).add ((hβ.sub hk).mul stronglyMeasurable_condExp)
  have hRW : P[R * W | 𝓕 t] =ᵐ[P] (0 : Ω → ℝ) := by
    have he : R * W = A * R + (β - k) * (R * d) := by
      dsimp only [A, W, d, innovation, D]
      ring
    rw [he]
    filter_upwards [condExp_add (hint (A * R)) (hint ((β - k) * (R * d))) (𝓕 t),
      pull A R hA hR, pull (β - k) (R * d) (hβ.sub hk) hRd] with ω h₁ h₂ h₃
    simpa [h₂, h₃] using h₁
  change P[(U - v - k * D) ^ 2 | 𝓕 t] =ᵐ[P] P[R ^ 2 | 𝓕 t] + P[W ^ 2 | 𝓕 t]
  have he : (U - v - k * D) ^ 2 = R ^ 2 + W ^ 2 + (2 : ℝ) • (R * W) := by
    ext ω
    simp only [R, W, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, Pi.smul_apply,
      smul_eq_mul]
    ring
  rw [he]
  filter_upwards [condExp_add (hint (R ^ 2 + W ^ 2)) (hint ((2 : ℝ) • (R * W))) (𝓕 t),
    condExp_add (hint (R ^ 2)) (hint (W ^ 2)) (𝓕 t),
    condExp_smul (μ := P) (2 : ℝ) (R * W) (𝓕 t), hRW] with ω h₁ h₂ h₃ h₄
  simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at h₁ h₂ h₃ h₄ ⊢
  rw [h₁, h₂, h₃, h₄, mul_zero, add_zero]

/-- The value at the current date has the minimum conditional squared
one-step cost among all values and holdings known at that date. -/
theorem conditionalRisk_le
    (hvar : ∀ᵐ ω ∂P, 0 < P[(innovation 𝓕 P S t) ^ 2 | 𝓕 t] ω)
    {v k : Ω → ℝ} (hv : StronglyMeasurable[𝓕 t] v) (hk : StronglyMeasurable[𝓕 t] k) :
    let D := S (t + 1) - S t
    P[(U - previousValue 𝓕 P S t U - holding 𝓕 P S t U * D) ^ 2 | 𝓕 t] ≤ᵐ[P]
      P[(U - v - k * D) ^ 2 | 𝓕 t] := by
  dsimp only
  filter_upwards [conditionalRisk_eq hvar hv hk, condExp_nonneg (m := 𝓕 t) (μ := P)
    (f := (previousValue 𝓕 P S t U - v +
      (holding 𝓕 P S t U - k) * (S (t + 1) - S t)) ^ 2)
    (.of_forall fun ω ↦ sq_nonneg _)] with ω h₁ h₂
  exact h₁ ▸ le_add_of_nonneg_right h₂

/-- The backward-regression value at date `t`, frozen at the terminal claim
after its maturity. -/
noncomputable def value (𝓕 : Filtration ℕ ‹MeasurableSpace Ω›) (P : Measure Ω)
    (S : ℕ → Ω → ℝ) (T : ℕ) (X : Ω → ℝ) (t : ℕ) : Ω → ℝ :=
  Nat.rec X (fun n U ↦ previousValue 𝓕 P S (T - (n + 1)) U) (T - t)

variable {T : ℕ} {X : Ω → ℝ}

omit [Finite Ω] [MeasurableSingletonClass Ω] [IsFiniteMeasure P] in
@[simp] theorem value_at_maturity : value 𝓕 P S T X T = X := by
  simp [value]

omit [Finite Ω] [MeasurableSingletonClass Ω] [IsFiniteMeasure P] in
theorem value_eq_previousValue (ht : t < T) :
    value 𝓕 P S T X t = previousValue 𝓕 P S t (value 𝓕 P S T X (t + 1)) := by
  have he : T - t = (T - (t + 1)) + 1 := by omega
  have he' : T - ((T - (t + 1)) + 1) = t := by omega
  unfold value
  rw [he]
  change previousValue 𝓕 P S (T - (T - (t + 1) + 1)) (value 𝓕 P S T X (t + 1)) =
    previousValue 𝓕 P S t (value 𝓕 P S T X (t + 1))
  rw [he']

omit [Finite Ω] [MeasurableSingletonClass Ω] [IsFiniteMeasure P] in
theorem stronglyAdapted_value (hX : StronglyMeasurable[𝓕 T] X) :
    StronglyAdapted 𝓕 (value 𝓕 P S T X) := by
  intro t
  rcases lt_or_ge t T with ht | ht
  · rw [value_eq_previousValue ht]
    exact stronglyMeasurable_previousValue
  · simpa [value, Nat.sub_eq_zero_of_le ht] using hX.mono (𝓕.mono ht)

/-- The backward regression produces a predictable trading strategy and a
zero-initial martingale cost, orthogonal to the price innovations. At each
trading date the hedge minimizes conditional squared cost for the recursively
determined next value. The price itself may have any predictable drift. -/
theorem exists_decomposition (hS : StronglyAdapted 𝓕 S)
    (hX : StronglyMeasurable[𝓕 T] X)
    (hvar : ∀ n < T, ∀ᵐ ω ∂P, 0 < P[(innovation 𝓕 P S n) ^ 2 | 𝓕 n] ω) :
    ∃ φ L : ℕ → Ω → ℝ, StronglyAdapted 𝓕 (fun n ↦ φ (n + 1)) ∧ L 0 = 0 ∧
      Martingale (fun n ↦ L (min n T)) 𝓕 P ∧
      (∀ n < T, φ (n + 1) = holding 𝓕 P S n (value 𝓕 P S T X (n + 1))) ∧
      (∀ n ≤ T, value 𝓕 P S T X n =
        value 𝓕 P S T X 0 + martingaleTransform φ S n + L n) ∧
      (∀ n < T, P[(L (n + 1) - L n) * innovation 𝓕 P S n | 𝓕 n] =ᵐ[P] (0 : Ω → ℝ)) ∧
      ∀ n < T, ∀ v k : Ω → ℝ, StronglyMeasurable[𝓕 n] v → StronglyMeasurable[𝓕 n] k →
        P[(L (n + 1) - L n) ^ 2 | 𝓕 n] ≤ᵐ[P]
          P[(value 𝓕 P S T X (n + 1) - v - k * (S (n + 1) - S n)) ^ 2 | 𝓕 n] := by
  let V := value 𝓕 P S T X
  let φ : ℕ → Ω → ℝ := fun n ↦
    match n with
    | 0 => 0
    | n + 1 => holding 𝓕 P S n (V (n + 1))
  let L (n : ℕ) := V n - V 0 - martingaleTransform φ S n
  have hφ : StronglyAdapted 𝓕 (fun n ↦ φ (n + 1)) :=
    fun _ ↦ stronglyMeasurable_holding
  have hV := stronglyAdapted_value (P := P) (S := S) hX
  have hL : StronglyAdapted 𝓕 L := fun n ↦
    ((hV n).sub ((hV 0).mono (𝓕.mono n.zero_le))).sub
      (stronglyAdapted_martingaleTransform hS hφ n)
  have hinc (n : ℕ) : L (n + 1) - L n =
      V (n + 1) - V n - φ (n + 1) * (S (n + 1) - S n) := by
    ext ω
    simp only [L, martingaleTransform_succ, Pi.sub_apply, Pi.add_apply, Pi.mul_apply,
      Real.inner_apply]
    ring
  have normal (n : ℕ) (hn : n < T) :
      P[L (n + 1) - L n | 𝓕 n] =ᵐ[P] (0 : Ω → ℝ) ∧
        P[(L (n + 1) - L n) * innovation 𝓕 P S n | 𝓕 n] =ᵐ[P] (0 : Ω → ℝ) := by
    rw [hinc, show V n = previousValue 𝓕 P S n (V (n + 1)) from value_eq_previousValue hn]
    exact conditionalNormalEquations (hvar n hn)
  have hmart : Martingale (fun n ↦ L (min n T)) 𝓕 P := by
    refine martingale_of_condExp_sub_eq_zero_nat
      (fun n ↦ (hL (min n T)).mono (𝓕.mono (min_le_left _ _)))
      (fun _ ↦ Integrable.of_finite) fun n ↦ ?_
    rcases lt_or_ge n T with hn | hn
    · simpa only [min_eq_left hn.le, min_eq_left (Nat.succ_le_of_lt hn)]
        using (normal n hn).1
    · simp [min_eq_right hn, min_eq_right (hn.trans n.le_succ)]
  refine ⟨φ, L, hφ, by simp [L], hmart, fun _ _ ↦ rfl, fun n _ ↦ ?_,
    fun n hn ↦ (normal n hn).2, ?_⟩
  · change V n = V 0 + martingaleTransform φ S n + L n
    dsimp only [L]
    abel
  · intro n hn v k hv hk
    rw [hinc, show V n = previousValue 𝓕 P S n (V (n + 1)) from value_eq_previousValue hn]
    exact conditionalRisk_le (hvar n hn) hv hk

end MathFinLib.FiniteFollmerSchweizer
