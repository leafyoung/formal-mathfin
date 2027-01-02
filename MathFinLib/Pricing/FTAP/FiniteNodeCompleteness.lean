/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.FTAP.PredictableHedge
public import MathFinLib.Pricing.FTAP.GeneralAttainability
public import MathFinLib.Pricing.FTAP.FTAPDiscrete
public import MathFinLib.Probability.Discrete.FiltrationAtoms
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Completeness from the successor prices of each node

Use the atoms of the market filtration as nodes. Cash and the risky assets span all payoffs
on the children of a node exactly when the children's discounted price vectors are affinely
independent. Under an equivalent martingale measure, the affine fit of a martingale's next
value in these prices costs exactly its current value. The risky positions from the fits at
each date therefore combine into one predictable strategy.

## Main definitions

* `HasAffinelyIndependentSuccessors` requires affine independence of the discounted price
  vectors on the children of every pre-maturity node.

## Main results

* `affineIndependent_iff_exists_cash_holdings` gives the linear algebra test for one node.
* `IsEMM.exists_martingaleTransform_of_affineIndependent_successors` represents the change
  in a scalar martingale's value through maturity using predictable holdings.
* `IsEMM.predictablyReplicates_of_affineIndependent_successors` hedges every terminal claim
  on a finite space with trivial initial information at its risk-neutral expectation.
* `IsEMM.isCompleteMarket_iff_affineIndependent_successors` characterizes completeness
  with trivial initial information and positive terminal node masses.

## References

* [H. Föllmer and A. Schied, *Stochastic Finance: An Introduction in Discrete Time*][FollmerSchied],
  §1.3, §5.4.

## Tags

market completeness, martingale representation, discrete trading, affine independence,
predictable hedge, MSC 91G20, MSC 60G42, JEL G13
-/

@[expose] public section

namespace MathFinLib

open Filter Finset MeasureTheory
open scoped InnerProductSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- A cash holding and a risky position can fit every payoff on finitely many states
exactly when their risky price vectors are affinely independent. -/
theorem affineIndependent_iff_exists_cash_holdings {I : Type*} [Finite I] (x : I → F) :
    AffineIndependent ℝ x ↔ ∀ y : I → ℝ, ∃ (c : ℝ) (φ : F), ∀ i, y i = c + ⟪φ, x i⟫_ℝ := by
  classical
  let _ := Fintype.ofFinite I
  constructor
  · intro hx y
    let u : I → ℝ × F := fun i ↦ (1, x i)
    have hu : LinearIndependent ℝ u := by
      refine Fintype.linearIndependent_iff.2 fun a ha i ↦
        (affineIndependent_iff.1 hx) univ a ?_ ?_ i (mem_univ i)
      · have hfst := congrArg (LinearMap.fst ℝ ℝ F) ha
        rw [map_sum] at hfst
        simpa [u] using hfst
      · have hsnd := congrArg (LinearMap.snd ℝ ℝ F) ha
        rw [map_sum] at hsnd
        simpa [u] using hsnd
    let b := Module.Basis.span hu
    let L := b.constr ℝ y
    obtain ⟨A, hA⟩ := L.exists_extend
    have hy (i : I) : A (u i) = y i := by
      have hi := LinearMap.congr_fun hA (b i)
      change A (b i).1 = (b.constr ℝ y) (b i) at hi
      rw [Module.Basis.constr_basis] at hi
      simpa only [b, Module.Basis.span_apply] using hi
    let g := A.comp (LinearMap.inr ℝ ℝ F)
    let φ := (InnerProductSpace.toDual ℝ F).symm (LinearMap.toContinuousLinearMap g)
    refine ⟨A (1, 0), φ, fun i ↦ ?_⟩
    calc
      y i = A (u i) := (hy i).symm
      _ = A (1, 0) + A (0, x i) := by
        rw [← A.map_add]
        simp [u]
      _ = A (1, 0) + ⟪φ, x i⟫_ℝ := by
        rw [InnerProductSpace.toDual_symm_apply]
        rfl
  · intro hspan
    refine affineIndependent_iff.2 fun s a ha hx i hi ↦ ?_
    let y : I → ℝ := fun j ↦ if j = i then 1 else 0
    obtain ⟨c, φ, hy⟩ := hspan y
    have hinner : ∑ j ∈ s, a j * ⟪φ, x j⟫_ℝ = 0 := by
      simpa only [inner_sum, inner_smul_right, inner_zero_right] using
        congrArg (fun v ↦ ⟪φ, v⟫_ℝ) hx
    calc
      a i = ∑ j ∈ s, a j * y j := by
        symm
        rw [sum_eq_single_of_mem i hi]
        · simp [y]
        · intro j _ hj
          simp [y, hj]
      _ = (∑ j ∈ s, a j) * c + ∑ j ∈ s, a j * ⟪φ, x j⟫_ℝ := by
        simp only [hy, mul_add, sum_add_distrib, sum_mul]
      _ = 0 := by rw [ha, hinner, zero_mul, add_zero]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ℕ mΩ}
  {P Q : Measure Ω} {S : ℕ → Ω → F} {T : ℕ}

/-- At each node before maturity, the price vectors of its children are affinely
independent. Different nodes may have different numbers of children. -/
def HasAffinelyIndependentSuccessors (𝓕 : Filtration ℕ mΩ) (S : ℕ → Ω → F) (T : ℕ) : Prop :=
  ∀ t < T, ∀ a : FiltrationAtom 𝓕 t, AffineIndependent ℝ (fun b : a.Child ↦ S (t + 1) b.1.rep)

variable [Finite Ω]

/-- A one-period martingale increment is hedged by fitting its next value on each current node.
Taking conditional expectations identifies the cost of the fit with the current mark. -/
theorem IsEMM.exists_holding_of_affineIndependent_successors (hQ : IsEMM 𝓕 P S T Q)
    {V : ℕ → Ω → ℝ} (hV : Martingale V 𝓕 Q) {t : ℕ} (ht : t < T)
    (hspan : ∀ a : FiltrationAtom 𝓕 t,
      AffineIndependent ℝ (fun b : a.Child ↦ S (t + 1) b.1.rep)) :
    ∃ φ : Ω → F, StronglyMeasurable[𝓕 t] φ ∧
      V (t + 1) =ᵐ[Q] fun ω ↦ V t ω + ⟪φ ω, S (t + 1) ω - S t ω⟫_ℝ := by
  have := hQ.isProb
  let _ : Finite (FiltrationAtom 𝓕 (t + 1)) := (Set.finite_range _).to_subtype
  choose c h hh using fun a : FiltrationAtom 𝓕 t ↦
    (affineIndependent_iff_exists_cash_holdings _).mp (hspan a) (fun b ↦ V (t + 1) b.1.rep)
  let φ := fun ω ↦ h (atomOf 𝓕 t ω)
  let W := fun ω ↦ c (atomOf 𝓕 t ω) + ⟪φ ω, S t ω⟫_ℝ
  have hφ : StronglyMeasurable[𝓕 t] φ := stronglyMeasurable_atomOf le_rfl h
  have hW : StronglyMeasurable[𝓕 t] W :=
    (stronglyMeasurable_atomOf le_rfl c).add (hφ.inner (hQ.adapted ht.le))
  have hnext (ω : Ω) : V (t + 1) ω = W ω + ⟪φ ω, S (t + 1) ω - S t ω⟫_ℝ := by
    have hf := hh (atomOf 𝓕 t ω) (childOf 𝓕 t ω)
    change V (t + 1) (atomOf 𝓕 (t + 1) ω).rep =
      c (atomOf 𝓕 t ω) + ⟪φ ω, S (t + 1) (atomOf 𝓕 (t + 1) ω).rep⟫_ℝ at hf
    rw [apply_rep hV.stronglyAdapted,
      apply_eq_of_mem_atomOf (hQ.adapted ht) (FiltrationAtom.rep_mem _)] at hf
    rw [hf, inner_sub_right]
    dsimp [W]
    ring
  have hmark : V t =ᵐ[Q] W :=
    (hV.2 t (t + 1) t.le_succ).symm.trans <|
      condExp_eq_of_eq_add_martingale_gain hQ.martingale (hV.integrable _) hW hφ
        (Eventually.of_forall fun ω ↦ by
          simpa only [min_eq_left ht.le, min_eq_left (Nat.succ_le_of_lt ht)] using hnext ω)
  refine ⟨φ, hφ, ?_⟩
  filter_upwards [hmark] with ω hω
  rw [hω]
  exact hnext ω

/-- In a finite market with locally spanning successor prices, the same predictable holdings
represent a scalar martingale at every date through maturity. -/
theorem IsEMM.exists_martingaleTransform_of_affineIndependent_successors
    (hQ : IsEMM 𝓕 P S T Q) {V : ℕ → Ω → ℝ} (hV : Martingale V 𝓕 Q)
    (hspan : HasAffinelyIndependentSuccessors 𝓕 S T) :
    ∃ φ : ℕ → Ω → F, (∀ t < T, StronglyMeasurable[𝓕 t] (φ (t + 1))) ∧
      ∀ n ≤ T, V n =ᵐ[Q] fun ω ↦ V 0 ω + martingaleTransform φ S n ω := by
  classical
  choose h hh he using fun t : {t // t < T} ↦
    hQ.exists_holding_of_affineIndependent_successors hV t.2 (hspan t t.2)
  let φ : ℕ → Ω → F
    | 0 => 0
    | t + 1 => if ht : t < T then h ⟨t, ht⟩ else 0
  have hφ (t : ℕ) (ht : t < T) : φ (t + 1) = h ⟨t, ht⟩ := dite_eq_left ht
  refine ⟨φ, fun t ht ↦ hφ t ht ▸ hh ⟨t, ht⟩, ?_⟩
  intro n hn
  induction n with
  | zero => simp
  | succ n ih =>
    have ht : n < T := hn
    filter_upwards [ih ht.le, he ⟨n, ht⟩] with ω hprev hnext
    rw [hnext, hprev, martingaleTransform_succ, Pi.add_apply, hφ n ht, add_assoc]

variable [MeasurableSingletonClass Ω]

/-- In a finite market with trivial initial information and locally spanning successor prices,
each terminal claim is hedged at its expectation under the equivalent martingale measure. -/
theorem IsEMM.predictablyReplicates_of_affineIndependent_successors (hQ : IsEMM 𝓕 P S T Q)
    (h0 : 𝓕 0 = ⊥) (hspan : HasAffinelyIndependentSuccessors 𝓕 S T)
    {X : Ω → ℝ} (hX : StronglyMeasurable[𝓕 T] X) :
    PredictablyReplicates 𝓕 P S T X (∫ ω, X ω ∂Q) := by
  have := hQ.isProb
  obtain ⟨φ, hφ, he⟩ := hQ.exists_martingaleTransform_of_affineIndependent_successors
    (martingale_condExp X 𝓕 Q) hspan
  refine ⟨φ, hφ, hQ.ac'.ae_eq ?_⟩
  simpa only [h0, condExp_bot, condExp_of_stronglyMeasurable (𝓕.le T) hX Integrable.of_finite]
    using he T le_rfl

/-- In a market with an equivalent martingale measure, completeness with positive terminal node
masses forces local affine independence. A payoff payable on each child of one node is a terminal
claim already known on the next date. Its replicating strategy gives cash and risky holdings that
interpolate the child payoffs. -/
theorem IsEMM.affineIndependent_successors_of_isCompleteMarket (hQ : IsEMM 𝓕 P S T Q)
    (hP : ∀ a : FiltrationAtom 𝓕 T, 0 < P a.1) (hcomplete : IsCompleteMarket 𝓕 P S T) :
    HasAffinelyIndependentSuccessors 𝓕 S T := by
  classical
  have := hQ.isProb
  intro t ht a
  let _ : Finite (FiltrationAtom 𝓕 (t + 1)) := (Set.finite_range _).to_subtype
  refine (affineIndependent_iff_exists_cash_holdings _).2 fun y ↦ ?_
  let pay : FiltrationAtom 𝓕 (t + 1) → ℝ := fun b ↦ if hb : b.parent = a then y ⟨b, hb⟩ else 0
  let X := fun ω ↦ pay (atomOf 𝓕 (t + 1) ω)
  have hX : StronglyMeasurable[𝓕 (t + 1)] X := stronglyMeasurable_atomOf le_rfl pay
  obtain ⟨C, hC⟩ := (Set.finite_range (fun ω ↦ |X ω|)).bddAbove
  obtain ⟨c, φ, hφ, hb, hrep⟩ :=
    hcomplete X (hX.mono (𝓕.mono ht)) ⟨C, fun ω ↦ hC (Set.mem_range_self _)⟩
  obtain ⟨G, hG, hG_eq⟩ := hQ.exists_martingale_gains_eq_through_horizon hφ hb
  have hterm : X =ᵐ[Q] ((fun _ ↦ c) + G T) := by
    rw [hG_eq T le_rfl]
    exact hQ.ac.ae_eq hrep
  have hval : X =ᵐ[Q] ((fun _ ↦ c) + martingaleTransform φ S (t + 1)) := by
    have hwealth := (martingale_const 𝓕 Q c).add hG
    simpa only [condExp_of_stronglyMeasurable (𝓕.le (t + 1)) hX Integrable.of_finite,
      Pi.add_apply, hG_eq (t + 1) ht] using
      (condExp_congr_ae (m := 𝓕 (t + 1)) hterm).trans (hwealth.2 (t + 1) T ht)
  have hpos (b : FiltrationAtom 𝓕 (t + 1)) : 0 < Q b.1 := by
    refine pos_iff_ne_zero.2 fun hz ↦ (hP (atomOf 𝓕 T b.rep)).ne' ?_
    have hsubset := atomOf_subset_of_le (ω := b.rep) (𝓕 := 𝓕) ht
    rw [atomOf_rep] at hsubset
    exact measure_mono_null hsubset (hQ.ac' hz)
  have hnext : StronglyMeasurable[𝓕 (t + 1)] (martingaleTransform φ S (t + 1)) := by
    rw [← hG_eq (t + 1) ht]
    exact hG.stronglyAdapted _
  have hval_at := congrFun ((ae_eq_iff_eq_of_pos_atoms hpos hX
    (stronglyMeasurable_const.add hnext)).1 hval)
  have hGt : StronglyMeasurable[𝓕 t] (martingaleTransform φ S t) := by
    rw [← hG_eq t ht.le]
    exact hG.stronglyAdapted t
  let θ := φ (t + 1) a.rep
  refine ⟨c + martingaleTransform φ S t a.rep - ⟪θ, S t a.rep⟫_ℝ, θ, fun b ↦ ?_⟩
  have hm : b.1.rep ∈ (atomOf 𝓕 t a.rep).1 := by
    rw [atomOf_rep]
    exact (mem_iff_atomOf_eq a).2 b.2
  have hy : X b.1.rep = y b := by
    change pay (atomOf 𝓕 (t + 1) b.1.rep) = y b
    rw [atomOf_rep]
    exact dite_eq_left b.2
  calc
    y b = X b.1.rep := hy.symm
    _ = c + martingaleTransform φ S (t + 1) b.1.rep := hval_at _
    _ = c + martingaleTransform φ S t a.rep - ⟪θ, S t a.rep⟫_ℝ +
        ⟪θ, S (t + 1) b.1.rep⟫_ℝ := by
      rw [martingaleTransform_succ, Pi.add_apply, apply_eq_of_mem_atomOf hGt hm,
        apply_eq_of_mem_atomOf (hφ t ht) hm, apply_eq_of_mem_atomOf (hQ.adapted ht.le) hm,
        inner_sub_right]
      dsimp [θ]
      ring

/-- A finite market with an equivalent martingale measure, positive terminal node masses and
trivial initial information is complete exactly when each node's successor prices are affinely
independent. Individual states within a positive terminal node may have zero mass. -/
theorem IsEMM.isCompleteMarket_iff_affineIndependent_successors (hQ : IsEMM 𝓕 P S T Q)
    (hP : ∀ a : FiltrationAtom 𝓕 T, 0 < P a.1) (h0 : 𝓕 0 = ⊥) :
    IsCompleteMarket 𝓕 P S T ↔ HasAffinelyIndependentSuccessors 𝓕 S T := by
  refine ⟨hQ.affineIndependent_successors_of_isCompleteMarket hP, fun hspan X hX _ ↦ ?_⟩
  obtain ⟨φ, hφ, he⟩ := hQ.predictablyReplicates_of_affineIndependent_successors h0 hspan hX
  obtain ⟨C, hC⟩ := exists_bound_horizon T (fun t ω ↦ ‖φ t ω‖)
  refine ⟨_, φ, hφ, ⟨C, fun n hn ω ↦ ?_⟩, he⟩
  simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg (φ n ω))] using hC n hn ω

end MathFinLib
