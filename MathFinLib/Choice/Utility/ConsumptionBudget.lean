/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.DCF.DiscountedGains
public import MathFinLib.Pricing.FTAP.GeneralSuperhedging

/-!
# A dynamic budget for consumption and a bequest

For a nonnegative stream of adapted consumption and a nonnegative terminal bequest,
turn the plan into one terminal claim in discounted units. Asset prices and the bequest
are already discounted. Each consumption payment is expressed in cash at its own date.
A predictable superhedge
of that claim also finances the earlier withdrawals. At each date the cumulative
payments are already known and lie below the conditional value of the terminal claim.

## Main results

* `exists_solvent_consumption_iff_forall_integral_le` gives the exact budget test over
  all equivalent martingale measures integrating the total liability. The same strategy
  finances all withdrawals and leaves at least the bequest.

## References

* [H. Föllmer and A. Schied, *Stochastic Finance*][FollmerSchied], chapter 5.

## Tags

consumption, bequest, budget constraint, dynamic superhedging, MSC 91G10, MSC 91G20
-/

@[expose] public section

open MeasureTheory Filter

namespace MathFinLib

open DCF

variable {Ω F : Type*} {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ℕ mΩ}
  {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  {S : ℕ → Ω → F} {T : ℕ} {r : ℕ → ℝ} {C : ℕ → Ω → ℝ} {B : Ω → ℝ} {x : ℝ}

/-- In an arbitrage-free market, a constant discounted capital finances a nonnegative
adapted consumption stream and leaves a nonnegative discounted bequest precisely when
it dominates their total price under every equivalent martingale measure that integrates
the total. At each trading date the wealth net of payments already made stays nonnegative. -/
theorem exists_solvent_consumption_iff_forall_integral_le
    (hS : ∀ t ≤ T, StronglyMeasurable[𝓕 t] (S t)) (hNA : NoArbitrage 𝓕 P S T)
    (hr : ∀ i < T, 0 < 1 + r i) (hC : ∀ i ≤ T, Measurable[𝓕 i] (C i))
    (hC₀ : ∀ᵐ ω ∂P, ∀ i ≤ T, 0 ≤ C i ω)
    (hB : Measurable[𝓕 T] B) (hB₀ : 0 ≤ᵐ[P] B) :
    (∃ φ : ℕ → Ω → F, (∀ t < T, StronglyMeasurable[𝓕 t] (φ (t + 1))) ∧
      (∀ n ≤ T, 0 ≤ᵐ[P] fun ω ↦ x + martingaleTransform φ S n ω -
        discountedPayments r C n ω) ∧
      B ≤ᵐ[P] fun ω ↦ x + martingaleTransform φ S T ω - discountedPayments r C T ω) ↔
    ∀ Q, IsEMM 𝓕 P S T Q → Integrable (discountedPayments r C T + B) Q →
      ∫ ω, (discountedPayments r C T + B) ω ∂Q ≤ x := by
  let A := discountedPayments r C
  let X := A T + B
  have hAm (n : ℕ) (hn : n ≤ T) : StronglyMeasurable[𝓕 n] (A n) :=
    stronglyMeasurable_discountedPayments r fun i hi ↦ hC i (hi.trans hn)
  have hXm : Measurable X := ((hAm T le_rfl).measurable.add hB).mono (𝓕.le T) le_rfl
  refine Iff.trans ?_ (predictablySuperhedges_const_iff_forall_integral_le hS hNA hXm)
  constructor
  · rintro ⟨φ, hφ, -, h⟩
    refine ⟨φ, hφ, ?_⟩
    filter_upwards [h] with ω hω
    change B ω ≤ x + martingaleTransform φ S T ω - A T ω at hω
    change A T ω + B ω ≤ x + martingaleTransform φ S T ω
    rw [add_comm]
    exact le_sub_iff_add_le.mp hω
  · rintro ⟨φ, hφ, hT⟩
    obtain ⟨Q, hQ, hXi⟩ := exists_isEMM_integrable_claim hS hNA hXm
    have := hQ.isProb
    have hD (i : ℕ) (hi : i ≤ T) : 0 ≤ (discountDenom r 0 i)⁻¹ :=
      inv_nonneg.mpr (discountDenom_pos fun j hj ↦ hr j ((Finset.mem_Ico.mp hj).2.trans_le hi)).le
    have hA₀ (n : ℕ) (hn : n ≤ T) : 0 ≤ᵐ[P] A n := by
      filter_upwards [hC₀] with ω hω
      simp only [A, discountedPayments, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      refine Finset.sum_nonneg fun i hi ↦ ?_
      have hiT := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hn
      exact mul_nonneg (hD i hiT) (hω i hiT)
    have hAX (n : ℕ) (hn : n ≤ T) : A n ≤ᵐ[P] X := by
      filter_upwards [hC₀, hB₀] with ω hω hb
      simp only [X, A, discountedPayments, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Pi.add_apply]
      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hn))
        fun i hi _ ↦ ?_).trans (le_add_of_nonneg_right hb)
      have hiT := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      exact mul_nonneg (hD i hiT) (hω i hiT)
    refine ⟨φ, hφ, fun n hn ↦ ?_, ?_⟩
    · have hAi : Integrable (A n) Q :=
        hXi.mono_nonneg ((hAm n hn).mono (𝓕.le n)).aestronglyMeasurable
          (hQ.ac.ae_le (hA₀ n hn)) (hQ.ac.ae_le (hAX n hn))
      have hcond := condExp_mono (m := 𝓕 n) hAi hXi (hQ.ac.ae_le (hAX n hn))
      rw [condExp_of_stronglyMeasurable (𝓕.le n) (hAm n hn) hAi] at hcond
      have hwealth := hQ.condExp_le_of_predictable_superhedge hφ stronglyMeasurable_const hXi hT hn
      filter_upwards [hQ.ac'.ae_le (hcond.trans hwealth)] with ω hω
      exact sub_nonneg.mpr hω
    · filter_upwards [hT] with ω hω
      change A T ω + B ω ≤ x + martingaleTransform φ S T ω at hω
      change B ω ≤ x + martingaleTransform φ S T ω - A T ω
      rw [le_sub_iff_add_le, add_comm]
      exact hω

end MathFinLib
