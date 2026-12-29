/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib
public import MathFinLibExamples.Applications.FairCoin

/-!
# Expected shortfall on two successive coin flips

A desk loses one unit precisely if both of two independent fair coin flips are heads. It
observes the first flip at date one. At confidence one half, terminal expected shortfall looks
at a tail of probability one half and so reports one half. If the desk re-evaluates expected
shortfall after observing the first flip, the conditional capital is one after heads and zero
after tails. Applying expected shortfall at the root to those two capital requirements reports
one unit. All three computations use the library's expected shortfall on probability measures.

For a separate pricing calculation on the same tree, a traded first-flip digital finances equal
capital at the two date-one nodes. Holding half a unit of the digital leaves a conditional
expected loss of a quarter at either node. The dynamic hedged-capital theorem then gives a
quarter of a unit of capital at the root.

## Main definitions

* `law`, `information`, and `loss` give the probability tree and its liability.
* `discountedStock` gives a traded first-flip digital.

## Main results

* `conditionalExpectedShortfall_one` computes the date-one capital on both nodes.
* `nestedExpectedShortfall_values` computes the two distinct date-zero capital requirements.
* `riskCapital_after_trading` prices the residual loss under the fair-coin martingale law.
* `leastRiskCapital_after_trading` proves that optimising over all predictable gains gives the
  same quarter unit under the pricing scenario.

## References

* [H. Föllmer and A. Schied, *Stochastic Finance*][FollmerSchied], chapter 11.

## Tags

time consistency, expected shortfall, two-date risk, worked example, MSC 91G70
-/

@[expose] public section

namespace MathFinLib.Examples.NestedExpectedShortfall

open MeasureTheory ProbabilityTheory Set FiniteDynamicRisk
open scoped ENNReal

/-- The two outcomes on each path. -/
abbrev State := Bool × Bool

/-- The two outcomes are independent and equally likely. -/
noncomputable def law : Measure State := FairCoin.law.prod FairCoin.law

instance : IsProbabilityMeasure law := by unfold law; infer_instance

/-- At date one the first outcome is known. At date two both outcomes are known. -/
def information : Filtration ℕ (inferInstance : MeasurableSpace State) where
  seq
    | 0 => ⊥
    | 1 => MeasurableSpace.comap Prod.fst inferInstance
    | _ + 2 => inferInstance
  mono' := monotone_nat_of_le_succ fun
    | 0 => bot_le
    | 1 => measurable_fst.comap_le
    | _ + 2 => le_rfl
  le'
    | 0 => bot_le
    | 1 => measurable_fst.comap_le
    | _ + 2 => le_rfl

/-- The date-one information node after the first coin is revealed. -/
def branch (b : Bool) : Set State := ({b} : Set Bool) ×ˢ univ

/-- The terminal event on which the desk owes one unit. -/
def defaultEvent : Set State := ({true} : Set Bool) ×ˢ {true}

private theorem measurableSet_branch (b : Bool) : MeasurableSet (branch b) :=
  (measurableSet_singleton b).prod MeasurableSet.univ

private theorem measurableSet_defaultEvent : MeasurableSet defaultEvent :=
  (measurableSet_singleton true).prod (measurableSet_singleton true)

/-- The liability pays one only when both flips are heads. -/
noncomputable def loss : State → ℝ := defaultEvent.indicator (fun _ ↦ 1)

private theorem atom_zero (ω : State) : (atomOf information 0 ω).1 = univ := by
  apply eq_univ_of_forall
  intro x
  change x ∈ @measurableAtom State ⊥ ω
  simp only [measurableAtom, mem_iInter]
  intro A hω hA
  rcases MeasurableSpace.measurableSet_bot_iff.mp hA with rfl | rfl
  · exact (notMem_empty ω hω).elim
  · exact mem_univ _

private theorem atom_one (ω : State) : (atomOf information 1 ω).1 = branch ω.1 := by
  change @measurableAtom State (MeasurableSpace.comap Prod.fst inferInstance) ω = branch ω.1
  have hf : branch ω.1 = Prod.fst ⁻¹' {ω.1} := by ext x; simp [branch]
  rw [hf]
  have hm : MeasurableSet[MeasurableSpace.comap (Prod.fst : State → Bool) inferInstance]
      (Prod.fst ⁻¹' {ω.1}) :=
    MeasurableSpace.measurableSet_comap.mpr ⟨_, measurableSet_singleton _, rfl⟩
  refine subset_antisymm
    (@measurableAtom_subset State (MeasurableSpace.comap Prod.fst inferInstance) _ _ hm rfl) ?_
  intro x hx
  have he : x.1 = ω.1 := hx
  simp only [measurableAtom, mem_iInter]
  intro A hω hA
  obtain ⟨B, _, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hA
  simpa only [Set.mem_preimage, he] using hω

private theorem mass_branch (b : Bool) : law.real (branch b) = 1 / 2 := by
  rw [law, branch, measureReal_prod_prod, probReal_univ, mul_one, FairCoin.real_singleton]

private theorem mass_default : law.real defaultEvent = 1 / 4 := by
  rw [law, defaultEvent, measureReal_prod_prod]
  norm_num only [FairCoin.real_singleton]

private theorem mass_branch_ne_zero (b : Bool) : law (branch b) ≠ 0 := fun h ↦ by
  have he := mass_branch b
  rw [measureReal_def, h] at he
  norm_num at he

private theorem mass_singleton_pos (x : State) : 0 < law {x} := by
  apply pos_iff_ne_zero.mpr
  intro h
  have he : law.real {x} = 1 / 4 := by
    rw [show {x} = ({x.1} : Set Bool) ×ˢ {x.2} from by cases x; simp]
    rw [law, measureReal_prod_prod]
    norm_num only [FairCoin.real_singleton]
  rw [measureReal_def, h] at he
  norm_num at he

private theorem mass_cond_default (b : Bool) :
    (law[|branch b]).real defaultEvent = if b then 1 / 2 else 0 := by
  rw [measureReal_def, ProbabilityTheory.cond_apply (measurableSet_branch b),
      ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def, mass_branch]
  cases b
  · rw [show branch false ∩ defaultEvent = ∅ from by ext x; simp [branch, defaultEvent]]
    simp
  · rw [inter_eq_right.mpr (show defaultEvent ⊆ branch true from
        fun _ h ↦ ⟨h.1, mem_univ _⟩), mass_default]
    norm_num

private theorem es_indicator (Q : Measure State) [IsProbabilityMeasure Q] {A : Set State}
    (hA : MeasurableSet A) (hm : Q.real A ≤ 1 / 2) :
    expectedShortfall (A.indicator fun _ ↦ (1 : ℝ)) Q (1 / 2) = 2 * Q.real A := by
  have hnonneg : ∀ x, 0 ≤ (A.indicator fun _ ↦ (1 : ℝ)) x := by
    intro x
    by_cases hx : x ∈ A <;> simp [hx]
  have hpos : {x | 0 < (A.indicator fun _ ↦ (1 : ℝ)) x} = A := by
    ext x
    by_cases hx : x ∈ A <;> simp [hx]
  have hm' : Q.real {x | 0 < (A.indicator fun _ ↦ (1 : ℝ)) x} ≤ 1 - 1 / 2 := by
    rw [hpos]
    linarith
  rw [expectedShortfall_eq_inv_mul_integral_of_nonneg Integrable.of_finite
      (by norm_num) (ae_of_all _ hnonneg) hm', integral_indicator hA,
      setIntegral_const, smul_eq_mul, mul_one]
  norm_num

/-- With one flip observed, the conditional capital is one after heads and zero after tails. -/
theorem conditionalExpectedShortfall_one (ω : State) :
    conditionalExpectedShortfall information law 1 loss (1 / 2) ω =
      (branch true).indicator (fun _ ↦ (1 : ℝ)) ω := by
  let _ := ProbabilityTheory.cond_isProbabilityMeasure (mass_branch_ne_zero ω.1)
  rw [conditionalExpectedShortfall, atom_one, loss,
    es_indicator _ measurableSet_defaultEvent
      (by rw [mass_cond_default]; split <;> norm_num), mass_cond_default]
  cases h : ω.1 <;> norm_num [branch, h]

/-- The nested 50 percent expected shortfall is one, while the 50 percent expected shortfall of
the terminal loss is one half. In particular the terminal expected shortfall does not satisfy
the risk recursion for this information tree. -/
theorem nestedExpectedShortfall_values (ω : State) :
    conditionalExpectedShortfall information law 0
      (conditionalExpectedShortfall information law 1 loss (1 / 2)) (1 / 2) ω = 1 ∧
    conditionalExpectedShortfall information law 0 loss (1 / 2) ω = 1 / 2 := by
  simp only [conditionalExpectedShortfall, atom_zero, ProbabilityTheory.cond_univ]
  change expectedShortfall (conditionalExpectedShortfall information law 1 loss (1 / 2))
        law (1 / 2) = 1 ∧ expectedShortfall loss law (1 / 2) = 1 / 2
  rw [funext conditionalExpectedShortfall_one]
  constructor
  · rw [es_indicator law (measurableSet_branch true)
        (by rw [mass_branch]), mass_branch]
    norm_num
  · rw [loss, es_indicator law measurableSet_defaultEvent
        (by rw [mass_default]; norm_num), mass_default]
    norm_num

/-- The first-flip digital is traded at one half and stays at its revealed value after date one. -/
noncomputable def discountedStock (t : ℕ) (x : State) : ℝ :=
  if t = 0 then 1 / 2 else (branch true).indicator (fun _ ↦ 1) x

private theorem discountedStock_adapted (t : ℕ) :
    StronglyMeasurable[information t] (discountedStock t) := by
  match t with
  | 0 => exact stronglyMeasurable_const
  | 1 =>
    let f (b : Bool) : ℝ := if b then 1 else 0
    have hm : Measurable[(MeasurableSpace.comap (Prod.fst : State → Bool) inferInstance)]
        (Prod.fst : State → Bool) := Measurable.of_comap_le le_rfl
    have he : discountedStock 1 = f ∘ Prod.fst := by
      funext x
      cases h : x.1 <;> simp [discountedStock, branch, f, h]
    rw [he]
    exact (measurable_of_finite f).stronglyMeasurable.comp_measurable hm
  | t + 2 =>
    change StronglyMeasurable (discountedStock (t + 2))
    exact (measurable_of_finite _).stronglyMeasurable

private theorem isEMM_law : IsEMM information law discountedStock 2 law := by
  refine IsEMM.of_condExp_succ ⟨inferInstance, .rfl, .rfl⟩ (fun t _ ↦ discountedStock_adapted t)
    (fun _ _ ↦ Integrable.of_finite) fun t ht ↦ ?_
  have ht' : t = 0 ∨ t = 1 := by omega
  rcases ht' with rfl | rfl
  · rw [show information 0 = ⊥ from rfl, condExp_bot]
    have hh : (∫ x, discountedStock 1 x ∂law) = 1 / 2 := by
      simp only [discountedStock, Nat.one_ne_zero, ite_false]
      rw [integral_indicator (measurableSet_branch true), setIntegral_const, smul_eq_mul,
        mul_one, mass_branch]
    change discountedStock 0 =ᵐ[law] fun _ ↦ ∫ x, discountedStock 1 x ∂law
    rw [hh]
    exact ae_of_all _ fun _ ↦ by simp [discountedStock]
  · rw [show discountedStock (1 + 1) = discountedStock 1 from rfl,
      condExp_of_stronglyMeasurable (information.le 1) (discountedStock_adapted 1)
        Integrable.of_finite]

/-- The desk holds half a unit of the traded first-flip digital. -/
noncomputable def holdings (_ : ℕ) (_ : State) : ℝ := 1 / 2

private theorem scenario_full_support :
    ∀ Q ∈ ({law} : Set (Measure State)), IsProbabilityMeasure Q ∧ ∀ x, 0 < Q {x} := by
  rintro _ ⟨rfl⟩
  exact ⟨inferInstance, mass_singleton_pos⟩

private theorem scenario_isEMM :
    ∀ Q ∈ ({law} : Set (Measure State)), IsEMM information law discountedStock 2 Q := by
  rintro _ ⟨rfl⟩
  exact isEMM_law

private theorem holdings_bounded : ∃ K : ℝ, ∀ n ≤ 2, ∀ x, ‖holdings n x‖ ≤ K :=
  ⟨1, by intro n _ x; norm_num [holdings]⟩

/-- Holding half a traded first-flip digital gives a quarter of a unit of date-one capital
in either information state. Its date-zero risk capital, obtained by the hedged-capital
recursion, is also a quarter. -/
theorem riskCapital_after_trading (ω : State) :
    conditionalUpperRisk information {law} 0
      (loss - martingaleTransform holdings discountedStock 2) ω = 1 / 4 := by
  have hnext : conditionalUpperRisk information {law} 1 loss -
      martingaleTransform holdings discountedStock 1 = fun _ ↦ 1 / 4 := by
    funext x
    simp only [Pi.sub_apply, conditionalUpperRisk, image_singleton, csSup_singleton]
    have hatom : law (atomOf information 1 x).1 ≠ 0 := by
      rw [atom_one]
      exact mass_branch_ne_zero x.1
    rw [condExp_eq_integral_condAtom law loss x hatom, atom_one, loss,
      integral_indicator measurableSet_defaultEvent,
      setIntegral_const, smul_eq_mul, mul_one, mass_cond_default]
    cases hx : x.1 <;> norm_num [hx, martingaleTransform_real, holdings, discountedStock, branch]
  rw [conditionalUpperRisk_netGain_tower (s := 0) (t := 1) (φ := holdings)
    ⟨law, mem_singleton _⟩ scenario_full_support scenario_isEMM
    (stableUnderPasting_singleton law mass_singleton_pos) (by norm_num) (by norm_num)
    (fun _ _ ↦ stronglyMeasurable_const) holdings_bounded loss, hnext]
  simp [conditionalUpperRisk, condExp_const (information.le 0)]

/-- Optimising the initial capital over the market's predictable gains leaves one quarter of a
unit. The pricing scenario assigns zero initial value to every such gain. -/
theorem leastRiskCapital_after_trading (ω : State) :
    hedgedRisk (fun H ↦ conditionalUpperRisk information {law} 0 H ω)
      (tradedGainsSubmodule information discountedStock 2) loss = 1 / 4 := by
  rw [hedgedRisk_conditionalUpperRisk_eq ⟨law, mem_singleton _⟩
    scenario_full_support scenario_isEMM loss]
  have he := conditionalUpperRisk_netGain (t := 0) (φ := holdings)
    ⟨law, mem_singleton _⟩ scenario_full_support scenario_isEMM (by norm_num)
    (fun _ _ ↦ stronglyMeasurable_const) holdings_bounded loss
  rw [martingaleTransform_zero, sub_zero] at he
  exact (congrFun he ω).symm.trans (riskCapital_after_trading ω)

end MathFinLib.Examples.NestedExpectedShortfall
