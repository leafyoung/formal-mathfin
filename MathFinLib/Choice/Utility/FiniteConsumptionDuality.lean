/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Choice.Utility.ConsumptionBudget
public import MathFinLib.Choice.Utility.MarketUtilityDuality
public import MathFinLib.Probability.Discrete.FiltrationAtoms
public import Mathlib.Basic.Finite.Sigma
public import Mathlib.Data.Fintype.Powerset
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Consumption utility on a finite information tree

A dated consumption amount is constant on each atom of the information available on its date.
Sampling a date and then its atom gives a law on the space of withdrawals. The physical law uses
the investor's calendar weights. A pricing law samples dates in proportion to their deterministic
discount factors and uses a martingale measure for the atom on each date.

This is a finite-state, deterministic-date instance of intermediate-consumption duality. The
household values nominal withdrawals, including final-date consumption, with a common Inada
utility. The asset prices are supplied already discounted at the same deterministic rate schedule
as the withdrawals. The wealth argument of the dual pair is capital divided by the sum of the
discount factors.

## Main definitions

* `FiniteConsumption.Node` is a date and an atom of its information.
* `FiniteConsumption.stateLaw` samples a date and then the atom of the market outcome.
* `FiniteConsumption.pricingLaws` gives the dated atom laws of equivalent martingale measures.

## Main results

* `FiniteConsumption.integral_stateLaw` gives the weighted expectation over dates.
* `FiniteConsumption.isFunded_iff_mem_polar` characterizes a funded stream by the polar budget.
* `FiniteConsumption.exists_optimal` gives strong value duality and an attained optimum with one
  predictable trading strategy funding the withdrawals at every date.

## References

* [H. Föllmer and A. Schied, *Stochastic Finance*][FollmerSchied], chapter 5.
* [D. Kramkov and W. Schachermayer, *The asymptotic elasticity of utility functions and optimal
  investment in incomplete markets*][KramkovSchachermayer1999], Theorems 2.1 and 2.2.
* [O. Mostovyi, *Necessary and sufficient conditions in the problem of optimal investment with
  intermediate consumption*][Mostovyi2015IntermediateConsumption], Theorem 3.2 and Proposition 4.4.

## Tags

dated consumption, utility duality, filtration atoms, optimal consumption, MSC 91G10, MSC 91B16
-/

@[expose] public section

namespace MathFinLib.FiniteConsumption

open MeasureTheory Filter Set DCF
open scoped ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ℕ mΩ} {T : ℕ}

/-- A consumption date and an atom of the information available on that date. -/
abbrev Node (𝓕 : Filtration ℕ mΩ) (T : ℕ) := Σ i : Fin (T + 1), FiltrationAtom 𝓕 i

instance [Countable Ω] : MeasurableSingletonClass (Node 𝓕 T) where
  measurableSet_singleton a := by
    change MeasurableSet[⨅ i : Fin (T + 1),
      (inferInstance : MeasurableSpace (FiltrationAtom 𝓕 i)).map (Sigma.mk i)] {a}
    rw [MeasurableSpace.measurableSet_iInf]
    intro i
    let node (b : FiltrationAtom 𝓕 i) : Node 𝓕 T := ⟨i, b⟩
    change MeasurableSet (node ⁻¹' {a})
    have hInjective : Function.Injective node := by
      intro b c h
      change (⟨i, b⟩ : Node 𝓕 T) = ⟨i, c⟩ at h
      exact eq_of_heq (Sigma.mk.inj_iff.mp h).2
    exact ((Set.countable_singleton a).preimage hInjective).measurableSet

/-- The date-`i` node seen on the path `ω`. -/
def nodeAt (𝓕 : Filtration ℕ mΩ) (i : Fin (T + 1)) (ω : Ω) : Node 𝓕 T :=
  ⟨i, atomOf 𝓕 i ω⟩

/-- Interpret a node allocation as a process, taking its value on the observed atom. -/
def withdrawals (c : Node 𝓕 T → ℝ) (i : ℕ) (ω : Ω) : ℝ :=
  if hi : i < T + 1 then c (nodeAt 𝓕 ⟨i, hi⟩ ω) else 0

@[simp]
theorem withdrawals_apply (c : Node 𝓕 T → ℝ) (i : Fin (T + 1)) (ω : Ω) :
    withdrawals c i ω = c (nodeAt 𝓕 i ω) := dite_eq_left i.isLt

/-- Record the value of an adapted withdrawal on each node using its representative. -/
noncomputable def allocation (C : ℕ → Ω → ℝ) (a : Node 𝓕 T) : ℝ := C a.1 a.2.rep

@[simp]
theorem allocation_withdrawals (c : Node 𝓕 T → ℝ) : allocation (withdrawals c) = c := by
  funext ⟨i, a⟩
  simp [allocation, nodeAt, atomOf_rep]

theorem allocation_nodeAt {C : ℕ → Ω → ℝ} (i : Fin (T + 1))
    (hC : Measurable[𝓕 i] (C i)) (ω : Ω) : allocation C (nodeAt 𝓕 i ω) = C i ω :=
  apply_eq_of_mem_atomOf hC.stronglyMeasurable (FiltrationAtom.rep_mem _)

theorem measurable_withdrawals [Finite Ω] (c : Node 𝓕 T → ℝ) {i : ℕ} (hi : i ≤ T) :
    Measurable[𝓕 i] (withdrawals c i) := by
  let j : Fin (T + 1) := ⟨i, Nat.lt_succ_iff.mpr hi⟩
  have hm : StronglyMeasurable[𝓕 i] (fun ω ↦ c (nodeAt 𝓕 j ω)) :=
    stronglyMeasurable_atomOf le_rfl fun a ↦ c ⟨j, a⟩
  change Measurable[𝓕 (j : ℕ)] (withdrawals c j)
  rw [show withdrawals c j = fun ω ↦ c (nodeAt 𝓕 j ω) from funext (withdrawals_apply c j)]
  exact hm.measurable

/-- Sample a date with weight `w`, then observe that date's atom under `Q`. -/
noncomputable def stateLaw (𝓕 : Filtration ℕ mΩ) (w : Fin (T + 1) → ℝ) (Q : Measure Ω) :
    Measure (Node 𝓕 T) :=
  Measure.sum fun i ↦ ENNReal.ofReal (w i) • Q.map (nodeAt 𝓕 i)

variable [Finite Ω] [MeasurableSingletonClass Ω]

theorem isProbabilityMeasure_stateLaw (w : Fin (T + 1) → ℝ) (Q : Measure Ω)
    [IsProbabilityMeasure Q] (hw : ∀ i, 0 ≤ w i) (hws : ∑ i, w i = 1) :
    IsProbabilityMeasure (stateLaw 𝓕 w Q) := by
  constructor
  rw [stateLaw, Measure.sum_apply_of_countable, tsum_fintype]
  calc
    _ = ∑ i, ENNReal.ofReal (w i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_apply, smul_eq_mul,
        Measure.map_apply (measurable_of_finite (nodeAt 𝓕 i)) MeasurableSet.univ,
        preimage_univ, measure_univ, mul_one]
    _ = 1 := by rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hw i), hws, ENNReal.ofReal_one]

/-- Integration under a dated atom law averages the date-by-date integrals. -/
theorem integral_stateLaw (w : Fin (T + 1) → ℝ) (Q : Measure Ω) [IsProbabilityMeasure Q]
    (hw : ∀ i, 0 ≤ w i) (hws : ∑ i, w i = 1) (g : Node 𝓕 T → ℝ) :
    ∫ a, g a ∂stateLaw 𝓕 w Q = ∑ i, w i * ∫ ω, g (nodeAt 𝓕 i ω) ∂Q := by
  have := isProbabilityMeasure_stateLaw (𝓕 := 𝓕) w Q hw hws
  have hi : Integrable g (stateLaw 𝓕 w Q) := Integrable.of_finite
  rw [stateLaw, integral_sum_measure hi, tsum_fintype]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (hw i), smul_eq_mul,
    integral_map (measurable_of_finite (nodeAt 𝓕 i)).aemeasurable
      (measurable_of_finite g).aestronglyMeasurable]

private theorem stateLaw_pos_singleton {Q : Measure Ω} {w : Fin (T + 1) → ℝ}
    (hw : ∀ i, 0 < w i) (hQ : ∀ ω, 0 < Q {ω}) (a : Node 𝓕 T) :
    0 < stateLaw 𝓕 w Q {a} := by
  refine lt_of_lt_of_le ?_ ((Measure.le_sum _ a.1) {a})
  rw [smul_apply, smul_eq_mul,
    Measure.map_apply (measurable_of_finite (nodeAt 𝓕 a.1)) (measurableSet_singleton a)]
  refine ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (hw a.1)).ne'
    ((hQ a.2.rep).trans_le (measure_mono ?_)).ne'
  rw [singleton_subset_iff]
  rcases a with ⟨i, v⟩
  simp [nodeAt, atomOf_rep]

section Budget

variable {r : ℕ → ℝ}

/-- The sum of the date-zero prices of one unit at each consumption date. -/
noncomputable def discountMass (r : ℕ → ℝ) (T : ℕ) : ℝ :=
  ∑ i : Fin (T + 1), (discountDenom r 0 i)⁻¹

private theorem inv_discountDenom_pos (hr : ∀ j < T, 0 < 1 + r j) (i : Fin (T + 1)) :
    0 < (discountDenom r 0 i)⁻¹ :=
  inv_pos.mpr (discountDenom_pos fun j hj ↦
    hr j ((Finset.mem_Ico.mp hj).2.trans_le (Nat.lt_succ_iff.mp i.isLt)))

theorem discountMass_pos (hr : ∀ j < T, 0 < 1 + r j) : 0 < discountMass r T :=
  Finset.sum_pos (fun i _ ↦ inv_discountDenom_pos hr i) Finset.univ_nonempty

/-- The probability weight of a date in the normalized pricing law. -/
noncomputable def pricingWeight (r : ℕ → ℝ) (i : Fin (T + 1)) : ℝ :=
  (discountDenom r 0 i)⁻¹ / discountMass r T

private theorem pricingWeight_pos (hr : ∀ j < T, 0 < 1 + r j) (i : Fin (T + 1)) :
    0 < pricingWeight r i := div_pos (inv_discountDenom_pos hr i) (discountMass_pos hr)

private theorem sum_pricingWeight (hr : ∀ j < T, 0 < 1 + r j) :
    ∑ i : Fin (T + 1), pricingWeight r i = 1 := by
  simp only [pricingWeight, ← Finset.sum_div]
  exact div_self (discountMass_pos hr).ne'

/-- A pricing law reports the present value of the whole stream divided by the total date mass. -/
theorem integral_allocation_pricingLaw (Q : Measure Ω) [IsProbabilityMeasure Q]
    (hr : ∀ j < T, 0 < 1 + r j) {C : ℕ → Ω → ℝ} (hC : ∀ i ≤ T, Measurable[𝓕 i] (C i)) :
    (∫ a, allocation C a ∂stateLaw 𝓕 (pricingWeight (T := T) r) Q) =
      (∫ ω, discountedPayments r C T ω ∂Q) / discountMass r T := by
  have hEval (i : Fin (T + 1)) (ω : Ω) : allocation C (nodeAt 𝓕 i ω) = C i ω :=
    allocation_nodeAt i (hC i (Nat.lt_succ_iff.mp i.isLt)) ω
  have hsum : (∫ ω, discountedPayments r C T ω ∂Q) =
      ∑ i : Fin (T + 1), (discountDenom r 0 i)⁻¹ * ∫ ω, C i ω ∂Q := by
    simp only [discountedPayments, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [integral_finsetSum _ (fun i _ ↦ Integrable.of_finite)]
    simp_rw [integral_const_mul]
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ (discountDenom r 0 i)⁻¹ * ∫ ω, C i ω ∂Q)]
  rw [integral_stateLaw _ _ (fun i ↦ (pricingWeight_pos hr i).le) (sum_pricingWeight hr)]
  simp_rw [hEval, pricingWeight, div_mul_eq_mul_div, ← Finset.sum_div, ← hsum]

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  {P : Measure Ω} [IsProbabilityMeasure P] {S : ℕ → Ω → F} {C : ℕ → Ω → ℝ} {x : ℝ}
  {w : Fin (T + 1) → ℝ}

/-- The laws of discounted dates and their atoms induced by the equivalent martingale measures. -/
noncomputable def pricingLaws (𝓕 : Filtration ℕ mΩ) (P : Measure Ω) (S : ℕ → Ω → F)
    (T : ℕ) (r : ℕ → ℝ) : Set (Measure (Node 𝓕 T)) :=
  (fun Q ↦ stateLaw 𝓕 (pricingWeight (T := T) r) Q) '' {Q | IsEMM 𝓕 P S T Q}

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] [IsProbabilityMeasure P] in
private theorem equiv_pricingLaws (hP : ∀ ω, 0 < P {ω}) (hr : ∀ j < T, 0 < 1 + r j)
    (hw : ∀ i, 0 < w i) :
    ∀ Q ∈ pricingLaws 𝓕 P S T r, IsEquivProbMeasure (stateLaw 𝓕 w P) Q := by
  rintro _ ⟨Q, hQ, rfl⟩
  have := hQ.isProb
  have hQfull (ω : Ω) : 0 < Q {ω} := pos_iff_ne_zero.mpr fun h ↦ (hP ω).ne' (hQ.ac' h)
  have hμ (a : Node 𝓕 T) : stateLaw 𝓕 w P {a} ≠ 0 := (stateLaw_pos_singleton hw hP a).ne'
  have hν (a : Node 𝓕 T) : stateLaw 𝓕 (pricingWeight r) Q {a} ≠ 0 :=
    (stateLaw_pos_singleton (pricingWeight_pos hr) hQfull a).ne'
  have hae : ae (stateLaw 𝓕 w P) = ae (stateLaw 𝓕 (pricingWeight r) Q) := by
    ext s
    change (∀ᵐ a ∂stateLaw 𝓕 w P, a ∈ s) ↔ (∀ᵐ a ∂stateLaw 𝓕 (pricingWeight r) Q, a ∈ s)
    rw [ae_iff_forall_of_singleton_ne_zero hμ, ae_iff_forall_of_singleton_ne_zero hν]
  exact ⟨isProbabilityMeasure_stateLaw _ Q (fun i ↦ (pricingWeight_pos hr i).le)
      (sum_pricingWeight hr),
    hae.symm.le.absolutelyContinuous_of_ae, hae.le.absolutelyContinuous_of_ae⟩

/-- A strategy finances the withdrawals if its discounted wealth net of cumulative withdrawals
is nonnegative at every date. The filtration measures the holdings before each price increment. -/
def IsFunded (𝓕 : Filtration ℕ mΩ) (P : Measure Ω) (S : ℕ → Ω → F) (T : ℕ)
    (r : ℕ → ℝ) (x : ℝ) (C : ℕ → Ω → ℝ) : Prop :=
  ∃ φ : ℕ → Ω → F, (∀ i < T, StronglyMeasurable[𝓕 i] (φ (i + 1))) ∧
    ∀ i ≤ T, 0 ≤ᵐ[P] fun ω ↦ x + martingaleTransform φ S i ω - discountedPayments r C i ω

private theorem isFunded_iff_integral_le (hS : ∀ i ≤ T, StronglyMeasurable[𝓕 i] (S i))
    (hNA : NoArbitrage 𝓕 P S T) (hr : ∀ j < T, 0 < 1 + r j)
    (hC : ∀ i ≤ T, Measurable[𝓕 i] (C i)) (hC₀ : ∀ᵐ ω ∂P, ∀ i ≤ T, 0 ≤ C i ω) :
    IsFunded 𝓕 P S T r x C ↔
      ∀ Q, IsEMM 𝓕 P S T Q → ∫ ω, discountedPayments r C T ω ∂Q ≤ x := by
  refine Iff.trans ?_ ((exists_solvent_consumption_iff_forall_integral_le (x := x)
    (B := 0) hS hNA hr hC hC₀ measurable_const (ae_of_all _ fun _ ↦ le_rfl)).trans ?_)
  · exact ⟨fun ⟨φ, hφ, h⟩ ↦ ⟨φ, hφ, h, h T le_rfl⟩, fun ⟨φ, hφ, h, _⟩ ↦ ⟨φ, hφ, h⟩⟩
  · simp only [add_zero]
    exact ⟨fun h Q hQ ↦ by have := hQ.isProb; exact h Q hQ Integrable.of_finite,
      fun h Q hQ _ ↦ h Q hQ⟩

/-- An adapted nonnegative stream is funded precisely when its node allocation normalized by
capital per unit of discount mass lies in the polar of the dated pricing densities. -/
theorem isFunded_iff_mem_polar (hP : ∀ ω, 0 < P {ω})
    (hS : ∀ i ≤ T, StronglyMeasurable[𝓕 i] (S i)) (hNA : NoArbitrage 𝓕 P S T)
    (hr : ∀ j < T, 0 < 1 + r j) (hw : ∀ i, 0 < w i) (hws : ∑ i, w i = 1) (hx : 0 < x)
    (hC : ∀ i ≤ T, Measurable[𝓕 i] (C i)) (hC₀ : ∀ᵐ ω ∂P, ∀ i ≤ T, 0 ≤ C i ω) :
    IsFunded 𝓕 P S T r x C ↔
      (fun a ↦ allocation C a / (x / discountMass r T)) ∈
        polarL0 (stateLaw 𝓕 w P) (lawDensities (stateLaw 𝓕 w P) (pricingLaws 𝓕 P S T r)) := by
  let μ := stateLaw 𝓕 w P
  let 𝒬 := pricingLaws 𝓕 P S T r
  let z := x / discountMass r T
  let g : Node 𝓕 T → ℝ := fun a ↦ allocation C a / z
  change IsFunded 𝓕 P S T r x C ↔ g ∈ polarL0 μ (lawDensities μ 𝒬)
  have : IsProbabilityMeasure μ := isProbabilityMeasure_stateLaw w P (fun i ↦ (hw i).le) hws
  have heqL := equiv_pricingLaws (𝓕 := 𝓕) (S := S) hP hr hw
  have hz : 0 < z := div_pos hx (discountMass_pos hr)
  have hmz : discountMass r T * z = x := by
    dsimp [z]
    field_simp [(discountMass_pos hr).ne']
  have hCpt := (ae_iff_forall_of_singleton_ne_zero (fun ω ↦ (hP ω).ne')).mp hC₀
  have hg (a : Node 𝓕 T) : 0 ≤ g a :=
    div_nonneg (hCpt a.2.rep a.1 (Nat.lt_succ_iff.mp a.1.isLt)) hz.le
  rw [isFunded_iff_integral_le hS hNA hr hC hC₀,
    mem_polarL0_lawDensities_iff (fun Q hQ ↦ by
      have := (heqL Q hQ).isProb
      exact ⟨inferInstance, (heqL Q hQ).ac⟩)]
  have hbudget (Q : Measure Ω) (hQ : IsEMM 𝓕 P S T Q) :
      (∫ ω, discountedPayments r C T ω ∂Q) ≤ x ↔
      (∫⁻ a, ENNReal.ofReal (g a) ∂stateLaw 𝓕 (pricingWeight r) Q) ≤ 1 := by
    have := hQ.isProb
    have := isProbabilityMeasure_stateLaw (𝓕 := 𝓕) (pricingWeight r) Q
      (fun i ↦ (pricingWeight_pos hr i).le) (sum_pricingWeight hr)
    rw [← ofReal_integral_eq_lintegral_ofReal Integrable.of_finite (ae_of_all _ hg),
      ENNReal.ofReal_le_one]
    change _ ↔ (∫ a, allocation C a / z ∂stateLaw 𝓕 (pricingWeight r) Q) ≤ 1
    simp_rw [div_eq_mul_inv]
    rw [integral_mul_const, integral_allocation_pricingLaw Q hr hC, ← div_eq_mul_inv, div_div, hmz,
      div_le_one hx]
  constructor
  · intro h
    refine ⟨⟨(measurable_of_finite g).aemeasurable, ae_of_all _ hg⟩, ?_⟩
    rintro _ ⟨Q, hQ, rfl⟩
    exact (hbudget Q hQ).mp (h Q hQ)
  · rintro ⟨-, h⟩ Q hQ
    exact (hbudget Q hQ).mpr (h _ ⟨Q, hQ, rfl⟩)

end Budget

section Optimisation

private theorem dualUtilityValue_lt_top_of_finite {α : Type*} [MeasurableSpace α] [Finite α]
    [MeasurableSingletonClass α] {μ : Measure α} [IsFiniteMeasure μ] {U : ℝ → ℝ}
    {A D : Set (α → ℝ)} (hAD : IsUtilityDualPair μ A D) (hU : IsInadaUtility U)
    {y : ℝ} (hy : 0 < y) : dualUtilityValue μ U D y < ⊤ := by
  obtain ⟨Z, hZ, hZpos⟩ := hAD.exists_pos
  refine (dualUtilityValue_le (U := U) hZ y).trans_lt ?_
  have he : ∀ᵐ a ∂μ, utilityConjugate U (y * Z a) =
      ((U (inverseMarginal U (y * Z a)) - inverseMarginal U (y * Z a) * (y * Z a) : ℝ) : EReal) :=
    hZpos.mono fun _ h ↦ hU.utilityConjugate_eq (mul_pos hy h)
  rw [erealIntegral_congr he, erealIntegral_coe Integrable.of_finite]
  exact EReal.coe_lt_top _

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  {P : Measure Ω} [IsProbabilityMeasure P] {S : ℕ → Ω → F}
  {r : ℕ → ℝ} {w : Fin (T + 1) → ℝ} {U : ℝ → ℝ} {x : ℝ}

/-- A finite arbitrage-free market with full support attains the consumption utility optimum.
The primal and dual values are conjugate at normalized capital `x / discountMass r T`. A positive
dual scalar and a bipolar density attain the dual value. Their inverse marginal utility gives
the optimal nominal withdrawals, funded by a single predictable strategy through the horizon. -/
theorem exists_optimal (hP : ∀ ω, 0 < P {ω}) (hS : ∀ i ≤ T, StronglyMeasurable[𝓕 i] (S i))
    (hNA : NoArbitrage 𝓕 P S T) (hr : ∀ j < T, 0 < 1 + r j)
    (hw : ∀ i, 0 < w i) (hws : ∑ i, w i = 1) (hU : IsInadaUtility U) (hx : 0 < x) :
    let μ := stateLaw 𝓕 w P
    let A := polarL0 μ (lawDensities μ (pricingLaws 𝓕 P S T r))
    let D := polarL0 μ A
    let z := x / discountMass r T
    (primalUtilityValue μ U A z =
      ⨅ y ∈ Ioi (0 : ℝ), (dualUtilityValue μ U D y + ((z * y : ℝ) : EReal))) ∧
    ∃ y : ℝ, 0 < y ∧ dualUtilityValue μ U D y + ((z * y : ℝ) : EReal) =
      primalUtilityValue μ U A z ∧
      ∃ Z ∈ D, (∀ᵐ a ∂μ, 0 < Z a) ∧
        erealIntegral μ (fun a ↦ utilityConjugate U (y * Z a)) = dualUtilityValue μ U D y ∧
        ∃ C : ℕ → Ω → ℝ, (∀ i ≤ T, Measurable[𝓕 i] (C i)) ∧
          (∀ ω i, i ≤ T → 0 < C i ω) ∧ IsFunded 𝓕 P S T r x C ∧
          (∀ᵐ a : Node 𝓕 T ∂μ, allocation C a = inverseMarginal U (y * Z a)) ∧
          (∫ a, allocation C a * (y * Z a) ∂μ) = z * y ∧
          erealIntegral μ (fun a ↦ extendedUtility U (allocation C a)) =
            primalUtilityValue μ U A z ∧
          ∀ C' : ℕ → Ω → ℝ, (∀ i ≤ T, Measurable[𝓕 i] (C' i)) →
            (∀ᵐ ω ∂P, ∀ i ≤ T, 0 ≤ C' i ω) → IsFunded 𝓕 P S T r x C' →
            erealIntegral μ (fun a ↦ extendedUtility U (allocation C' a)) ≤
              erealIntegral μ (fun a ↦ extendedUtility U (allocation C a)) := by
  let μ := stateLaw 𝓕 w P
  let 𝒬 := pricingLaws 𝓕 P S T r
  let A := polarL0 μ (lawDensities μ 𝒬)
  let D := polarL0 μ A
  let z := x / discountMass r T
  have : IsProbabilityMeasure μ := isProbabilityMeasure_stateLaw w P (fun i ↦ (hw i).le) hws
  have hne : 𝒬.Nonempty := by
    obtain ⟨Q, hQ, -⟩ := exists_isEMM_integrable_claim (X := fun _ ↦ (0 : ℝ)) hS hNA
      measurable_const
    exact ⟨_, Q, hQ, rfl⟩
  have hAD : IsUtilityDualPair μ A D :=
    isUtilityDualPair_lawDensities (equiv_pricingLaws hP hr hw) hne
  have hv (y : ℝ) (hy : 0 < y) : dualUtilityValue μ U D y < ⊤ :=
    dualUtilityValue_lt_top_of_finite hAD hU hy
  have hfin := (hAD.exists_primalUtilityValue_lt_top_iff hU).2 ⟨1, one_pos, hv 1 one_pos⟩
  have hz : 0 < z := div_pos hx (discountMass_pos hr)
  let y := deriv (fun x ↦ (primalUtilityValue μ U A x).toReal) z
  have hy : 0 < y := hAD.deriv_primalUtilityValue_pos hU hfin hz
  have hvy : dualUtilityValue μ U D y + ((z * y : ℝ) : EReal) = primalUtilityValue μ U A z := by
    rw [hAD.dualUtilityValue_deriv hU hfin hz (show y = _ from rfl), ← EReal.coe_add,
      sub_add_cancel, hAD.coe_toReal_primalUtilityValue hU hfin hz]
  obtain ⟨Z, hZ, hZpos, hZv, g, hg, hfirst, hgv, -, hpair, -⟩ :=
    hAD.exists_optimisers hU hv hz (show y = _ from rfl)
  let c : Node 𝓕 T → ℝ := fun a ↦ z * g a
  let C := withdrawals c
  have hpos : ∀ a, 0 < c a := by
    refine (ae_iff_forall_of_singleton_ne_zero (p := fun a ↦ 0 < c a)
      (fun a ↦ (stateLaw_pos_singleton (𝓕 := 𝓕) hw hP a).ne')).mp ?_
    filter_upwards [hfirst, hZpos] with a ha hZa
    change 0 < z * g a
    rw [ha]
    exact hU.inverseMarginal_pos (mul_pos hy hZa)
  have hC (i : ℕ) (hi : i ≤ T) : Measurable[𝓕 i] (C i) := measurable_withdrawals c hi
  have hCpos (ω : Ω) (i : ℕ) (hi : i ≤ T) : 0 < C i ω := by
    let j : Fin (T + 1) := ⟨i, Nat.lt_succ_iff.mpr hi⟩
    change 0 < withdrawals c j ω
    rw [withdrawals_apply]
    exact hpos _
  have hfund : IsFunded 𝓕 P S T r x C := by
    apply (isFunded_iff_mem_polar hP hS hNA hr hw hws hx hC
      (ae_of_all _ fun ω i hi ↦ (hCpos ω i hi).le)).2
    change (fun a ↦ allocation C a / z) ∈ A
    simpa only [C, allocation_withdrawals, c, mul_div_cancel_left₀ _ hz.ne'] using hg
  refine ⟨hAD.primalUtilityValue_eq_iInf hU hz, y, hy, hvy, Z, hZ, hZpos, hZv,
    C, hC, hCpos, hfund, ?_, ?_, ?_, ?_⟩
  · simpa only [C, allocation_withdrawals, c] using hfirst
  · simpa only [C, allocation_withdrawals, c] using hpair
  · simpa only [C, allocation_withdrawals, c] using hgv
  · intro C' hC' hC'₀ hfund'
    rw [show erealIntegral μ (fun a ↦ extendedUtility U (allocation C a)) =
      primalUtilityValue μ U A z by simpa only [C, allocation_withdrawals, c] using hgv]
    have hg' : (fun a ↦ allocation C' a / z) ∈ A :=
      (isFunded_iff_mem_polar hP hS hNA hr hw hws hx hC' hC'₀).1 hfund'
    have he (a : Node 𝓕 T) : z * (allocation C' a / z) = allocation C' a :=
      mul_div_cancel₀ _ hz.ne'
    simpa only [he] using le_primalUtilityValue (U := U) hg' z

end Optimisation

end MathFinLib.FiniteConsumption
