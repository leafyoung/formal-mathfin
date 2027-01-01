/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Risk.ConvexRepresentation
public import MathFinLib.Risk.HedgedRisk

/-!
# Convex risk under trading constraints

A desk with loss `X` can offset it by any discounted zero-cost gain in a convex set `C`
containing zero. Its capital is the infimum of `ρ (X - g)` over `g ∈ C`. If these values are
bounded below, finite-state duality represents the adjusted risk with least penalty
`α_ρ(Q) + sup_{g ∈ C} E_Q[g]`. The support term is extended-real: on a cone it excludes
probabilities with any strictly positive expected admissible gain. On a subspace this reduces to
zero expected gain; for norm-bounded holdings the support term is finite. No closedness of `C`
or attainment by an optimal hedge is assumed.

## Main definitions

* `constrainedHedgedRisk`: least risk after a permitted gain.
* `IsProperHedge`: the risks after permitted gains have a lower bound at every loss.
* `gainSupport`: extended-real support of the permitted gains in a probability direction.
* `finiteStateLossLp`: the map from payoff vectors to their bounded-loss classes.

## Main results

* `leastPenalty_constrainedHedgedRisk`: the least penalty is the sum of the original least penalty
  and the support term, including infinite penalties.
* `constrainedHedgedRisk_representation`: the finite-state representation with this penalty.
* `isProperHedge_iff_exists_finite_penalty`: properness is equivalent to a common finite-penalty
  direction for the risk and the trading constraint.
* `gainSupport_ne_top_iff_of_smul`, `gainSupport_ne_top_iff_submodule`,
  `leastPenalty_constrainedHedgedRisk_ne_top_iff_of_isBounded`: cone, subspace and bounded cases.
* `constrainedHedgedRisk_map_eq_hedgedRisk`, `gainSupport_ne_top_iff_pricingProbVectorsForGains`:
  compatibility with the existing gains-subspace model and its pricing vectors.

## References

* [H. Föllmer and A. Schied, *Convex measures of risk and trading constraints*][FollmerSchied2002]

## Tags

convex risk measure, trading constraints, hedging, least penalty, support function, finite states,
MSC 91G70, MSC 91G20, JEL G32
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P Q : Measure Ω}
  {ρ : Lp ℝ ∞ P → ℝ} {C : Set (Lp ℝ ∞ P)}

/-- The least risk after a feasible gain. The real infimum is used only with nonempty gains and
an explicit lower bound; outside that domain its totalized value is not capital. -/
noncomputable def constrainedHedgedRisk (ρ : Lp ℝ ∞ P → ℝ) (C : Set (Lp ℝ ∞ P))
    (X : Lp ℝ ∞ P) : ℝ :=
  sInf ((fun g ↦ ρ (X - g)) '' C)

/-- Trading cannot make the residual risk arbitrarily negative at any loss. -/
def IsProperHedge (ρ : Lp ℝ ∞ P → ℝ) (C : Set (Lp ℝ ∞ P)) : Prop :=
  ∀ X, BddBelow ((fun g ↦ ρ (X - g)) '' C)

/-- Support of the gain set at the expectation under `Q`. The intended directions are
probabilities absolutely continuous with respect to `P`. -/
noncomputable def gainSupport (C : Set (Lp ℝ ∞ P)) (Q : Measure Ω) : EReal :=
  ⨆ g : C, ((∫ ω, (g : Lp ℝ ∞ P) ω ∂Q : ℝ) : EReal)

/-- Every feasible residual risk bounds the optimized capital from above. -/
theorem constrainedHedgedRisk_le (hp : IsProperHedge ρ C) {X g : Lp ℝ ∞ P} (hg : g ∈ C) :
    constrainedHedgedRisk ρ C X ≤ ρ (X - g) :=
  csInf_le (hp X) ⟨g, hg, rfl⟩

/-- A common lower bound on feasible residual risks bounds the capital from below. -/
theorem le_constrainedHedgedRisk (h0 : (0 : Lp ℝ ∞ P) ∈ C) {X : Lp ℝ ∞ P} {a : ℝ}
    (h : ∀ g ∈ C, a ≤ ρ (X - g)) : a ≤ constrainedHedgedRisk ρ C X :=
  le_csInf ⟨_, 0, h0, rfl⟩ (by rintro _ ⟨g, hg, rfl⟩; exact h g hg)

/-- For monetary risk, a lower bound at zero suffices for properness at every bounded loss. -/
theorem isProperHedge_iff_bddBelow_at_zero [IsFiniteMeasure P] (hρ : IsConvexOnBoundedLosses ρ) :
    IsProperHedge ρ C ↔ BddBelow ((fun g ↦ ρ (-g)) '' C) := by
  refine ⟨fun hp ↦ by simpa using hp 0, ?_⟩
  rintro ⟨a, ha⟩ X
  refine ⟨a - ‖X‖, ?_⟩
  rintro _ ⟨g, hg, rfl⟩
  have hx : Lp.const ∞ P (-‖X‖) ≤ X := (Lp.mem_Icc_const_of_norm_le le_rfl).1
  have hle : -g + Lp.const ∞ P (-‖X‖) ≤ X - g := by
    rw [add_comm, ← sub_eq_add_neg]
    exact sub_le_sub_right hx g
  calc a - ‖X‖ ≤ ρ (-g) - ‖X‖ := sub_le_sub_right (ha ⟨g, hg, rfl⟩) _
    _ = ρ (-g + Lp.const ∞ P (-‖X‖)) := by rw [hρ.add_const, sub_eq_add_neg]
    _ ≤ ρ (X - g) := hρ.mono hle

/-- Optimization over convex constraints preserves the convex risk axioms when it is proper. -/
theorem isConvexOnBoundedLosses_constrainedHedgedRisk [IsFiniteMeasure P]
    (hρ : IsConvexOnBoundedLosses ρ) (hC : Convex ℝ C) (h0 : (0 : Lp ℝ ∞ P) ∈ C)
    (hp : IsProperHedge ρ C) : IsConvexOnBoundedLosses (constrainedHedgedRisk ρ C) := by
  refine ⟨?_, ?_, convex_univ, ?_⟩
  · intro X Y hXY
    exact le_constrainedHedgedRisk h0 fun g hg ↦
      (constrainedHedgedRisk_le hp hg).trans (hρ.mono (sub_le_sub_right hXY g))
  · intro X m
    have hshift (g : Lp ℝ ∞ P) : ρ ((X + Lp.const ∞ P m) - g) = ρ (X - g) + m := by
      rw [← hρ.add_const]
      exact congrArg ρ (by abel)
    refine le_antisymm (sub_le_iff_le_add.mp ?_) (le_constrainedHedgedRisk h0 fun g hg ↦ ?_)
    · exact le_constrainedHedgedRisk h0 fun g hg ↦ sub_le_iff_le_add.mpr
        ((constrainedHedgedRisk_le hp hg).trans_eq (hshift g))
    · rw [hshift]
      exact add_le_add_left (constrainedHedgedRisk_le hp hg) m
  · intro X _ Y _ a b ha hb hab
    simp only [smul_eq_mul]
    apply _root_.le_of_forall_pos_le_add
    intro ε hε
    have happ (Z : Lp ℝ ∞ P) : ∃ g ∈ C, ρ (Z - g) < constrainedHedgedRisk ρ C Z + ε := by
      obtain ⟨_, ⟨g, hg, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt
        (show ((fun g ↦ ρ (Z - g)) '' C).Nonempty from ⟨_, 0, h0, rfl⟩)
        (lt_add_of_pos_right (constrainedHedgedRisk ρ C Z) hε)
      exact ⟨g, hg, hlt⟩
    obtain ⟨g, hg, hX⟩ := happ X
    obtain ⟨k, hk, hY⟩ := happ Y
    calc
      constrainedHedgedRisk ρ C (a • X + b • Y) ≤ ρ ((a • X + b • Y) - (a • g + b • k)) :=
        constrainedHedgedRisk_le hp (hC hg hk ha hb hab)
      _ = ρ (a • (X - g) + b • (Y - k)) := by congr 1; simp only [smul_sub]; abel
      _ ≤ a * ρ (X - g) + b * ρ (Y - k) := by
        simpa only [smul_eq_mul] using hρ.convexOn.2 (mem_univ (X - g)) (mem_univ (Y - k)) ha hb hab
      _ ≤ a * (constrainedHedgedRisk ρ C X + ε) + b * (constrainedHedgedRisk ρ C Y + ε) :=
        add_le_add (mul_le_mul_of_nonneg_left hX.le ha) (mul_le_mul_of_nonneg_left hY.le hb)
      _ = a * constrainedHedgedRisk ρ C X + b * constrainedHedgedRisk ρ C Y + ε := by
        rw [mul_add, mul_add, add_add_add_comm, ← add_mul, hab, one_mul]

section Support

variable [IsProbabilityMeasure Q]

/-- Expectation under `Q` on bounded `P`-classes, without assuming that `P` is finite. -/
private noncomputable def boundedLossExpectation (hQP : Q ≪ P) : Lp ℝ ∞ P →ₗ[ℝ] ℝ where
  toFun X := ∫ ω, X ω ∂Q
  map_add' X Y :=
    (integral_congr_ae (hQP.ae_eq (Lp.coeFn_add X Y))).trans <|
      integral_add' ((Lp.memLp X).integrable_of_ac_top hQP)
        ((Lp.memLp Y).integrable_of_ac_top hQP)
  map_smul' a X :=
    (integral_congr_ae (hQP.ae_eq (Lp.coeFn_smul a X))).trans (integral_smul a (X : Ω → ℝ))

omit [IsProbabilityMeasure Q] in
private theorem integral_le_gainSupport (g : C) :
    ((∫ ω, (g : Lp ℝ ∞ P) ω ∂Q : ℝ) : EReal) ≤ gainSupport C Q := by
  rw [gainSupport]
  exact le_iSup (fun g : C ↦ ((∫ ω, (g : Lp ℝ ∞ P) ω ∂Q : ℝ) : EReal)) g

/-- Because the zero gain is feasible, the support term is nonnegative. -/
theorem gainSupport_nonneg (hQP : Q ≪ P) (h0 : (0 : Lp ℝ ∞ P) ∈ C) : 0 ≤ gainSupport C Q := by
  calc
    0 = (boundedLossExpectation hQP 0 : EReal) := by rw [map_zero, EReal.coe_zero]
    _ ≤ gainSupport C Q := integral_le_gainSupport ⟨0, h0⟩

/-- The support term is zero exactly when every permitted gain has nonpositive mean. -/
theorem gainSupport_eq_zero_iff (hQP : Q ≪ P) (h0 : (0 : Lp ℝ ∞ P) ∈ C) :
    gainSupport C Q = 0 ↔ ∀ g ∈ C, (∫ ω, g ω ∂Q) ≤ 0 := by
  rw [le_antisymm_iff, and_iff_left (gainSupport_nonneg hQP h0), gainSupport, iSup_le_iff]
  exact ⟨fun h g hg ↦ EReal.coe_le_coe_iff.mp (by simpa only [EReal.coe_zero] using h ⟨g, hg⟩),
    fun h g ↦ by simpa only [EReal.coe_zero] using EReal.coe_le_coe_iff.mpr (h g g.prop)⟩

/-- On a cone, the support term is finite exactly in the polar: every admissible gain has
nonpositive mean. It is zero there and `⊤` otherwise. -/
theorem gainSupport_ne_top_iff_of_smul (hQP : Q ≪ P) (h0 : (0 : Lp ℝ ∞ P) ∈ C)
    (hC : ∀ g ∈ C, ∀ a : ℝ, 0 ≤ a → a • g ∈ C) :
    gainSupport C Q ≠ ⊤ ↔ ∀ g ∈ C, (∫ ω, g ω ∂Q) ≤ 0 := by
  refine ⟨fun ht g hg ↦ ?_, fun h ↦ by rw [(gainSupport_eq_zero_iff hQP h0).2 h]; simp⟩
  by_contra! hpos
  have hs := EReal.coe_toReal ht (ne_bot_of_le_ne_bot EReal.zero_ne_bot (gainSupport_nonneg hQP h0))
  obtain ⟨n, hn⟩ := exists_nat_gt ((gainSupport C Q).toReal / (∫ ω, g ω ∂Q))
  have hle := integral_le_gainSupport (Q := Q) (C := C)
    ⟨(n : ℝ) • g, hC g hg n n.cast_nonneg⟩
  change (boundedLossExpectation hQP ((n : ℝ) • g) : EReal) ≤ gainSupport C Q at hle
  rw [map_smul, smul_eq_mul, ← hs, EReal.coe_le_coe_iff] at hle
  exact (not_lt_of_ge hle) ((div_lt_iff₀ hpos).mp hn)

/-- On a subspace, the two opposite cone inequalities require zero mean for every gain. -/
theorem gainSupport_ne_top_iff_submodule (hQP : Q ≪ P) (G : Submodule ℝ (Lp ℝ ∞ P)) :
    gainSupport (G : Set (Lp ℝ ∞ P)) Q ≠ ⊤ ↔ ∀ g ∈ G, (∫ ω, g ω ∂Q) = 0 := by
  rw [gainSupport_ne_top_iff_of_smul hQP G.zero_mem (fun g hg a _ ↦ G.smul_mem a hg)]
  refine ⟨fun h g hg ↦ (h g hg).antisymm ?_, fun h g hg ↦ (h g hg).le⟩
  have hn := h (-g) (G.neg_mem hg)
  change boundedLossExpectation hQP (-g) ≤ 0 at hn
  rw [map_neg, neg_nonpos] at hn
  exact hn

/-- A norm bound rules out infinite gain support. When zero is feasible the support is therefore
real, though the original risk penalty can still be infinite. -/
theorem gainSupport_ne_top_of_isBounded (hQP : Q ≪ P) (hC : Bornology.IsBounded C) :
    gainSupport C Q ≠ ⊤ := by
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp hC
  refine ne_top_of_le_ne_top (EReal.coe_ne_top B) (iSup_le fun g ↦ EReal.coe_le_coe_iff.mpr ?_)
  exact (le_abs_self _).trans <| by
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using norm_integral_le_of_norm_le_const
      (hQP.ae_le ((Lp.ae_le_norm_top (g : Lp ℝ ∞ P)).mono fun _ hg ↦ hg.trans (hB g g.prop)))

omit [IsProbabilityMeasure Q] in
private theorem leastPenalty_ne_bot_of_real : leastPenalty ρ Q ≠ ⊥ :=
  ((EReal.bot_lt_coe _).trans_le (integral_sub_le_leastPenalty ρ Q 0)).ne'

private theorem risk_sub_gain_bound (hQP : Q ≪ P) (X : Lp ℝ ∞ P) (g : C) :
    (((∫ ω, X ω ∂Q) - ρ (X - g) : ℝ) : EReal) ≤ leastPenalty ρ Q + gainSupport C Q := by
  have hsplit : (∫ ω, X ω ∂Q) - ρ (X - g) =
      ((∫ ω, (X - g : Lp ℝ ∞ P) ω ∂Q) - ρ (X - g)) + ∫ ω, (g : Lp ℝ ∞ P) ω ∂Q := by
    let e := boundedLossExpectation hQP
    change e X - ρ (X - g) = e (X - g) - ρ (X - g) + e g
    rw [map_sub]
    abel
  rw [hsplit, EReal.coe_add]
  exact add_le_add (integral_sub_le_leastPenalty ρ Q (X - g)) (integral_le_gainSupport g)

/-- A dual probability with finite original penalty and finite gain support certifies properness. -/
theorem isProperHedge_of_finite_penalty (hQP : Q ≪ P) (h0 : (0 : Lp ℝ ∞ P) ∈ C)
    (hρQ : leastPenalty ρ Q ≠ ⊤) (hCQ : gainSupport C Q ≠ ⊤) : IsProperHedge ρ C := by
  let p := leastPenalty ρ Q + gainSupport C Q
  have hp : (p.toReal : EReal) = p := EReal.coe_toReal (EReal.add_ne_top hρQ hCQ)
    (EReal.add_ne_bot_iff.2 ⟨leastPenalty_ne_bot_of_real,
      ne_bot_of_le_ne_bot EReal.zero_ne_bot (gainSupport_nonneg hQP h0)⟩)
  intro X
  refine ⟨(∫ ω, X ω ∂Q) - p.toReal, ?_⟩
  rintro _ ⟨g, hg, rfl⟩
  have h : (((∫ ω, X ω ∂Q) - ρ (X - g) : ℝ) : EReal) ≤ p := risk_sub_gain_bound hQP X ⟨g, hg⟩
  rw [← hp, EReal.coe_le_coe_iff] at h
  exact sub_le_comm.mp h

/-- The least penalty of the adjusted risk is the original least penalty plus the gain support.
This conjugate identity does not require the constraints to be convex. -/
theorem leastPenalty_constrainedHedgedRisk (hQP : Q ≪ P) (h0 : (0 : Lp ℝ ∞ P) ∈ C)
    (hp : IsProperHedge ρ C) :
    leastPenalty (constrainedHedgedRisk ρ C) Q = leastPenalty ρ Q + gainSupport C Q := by
  refine le_antisymm (iSup_le fun X ↦ ?_) ?_
  · have h (g : C) := risk_sub_gain_bound (ρ := ρ) hQP X g
    generalize leastPenalty ρ Q + gainSupport C Q = a at h ⊢
    induction a with
    | bot => exact ((EReal.bot_lt_coe _).not_ge (h ⟨0, h0⟩)).elim
    | top => exact le_top
    | coe a =>
      rw [EReal.coe_le_coe_iff]
      exact sub_le_comm.mpr (le_constrainedHedgedRisk h0 fun g hg ↦
        sub_le_comm.mp (EReal.coe_le_coe_iff.mp (h ⟨g, hg⟩)))
  · apply EReal.add_le_of_forall_lt
    intro a ha b hb
    rw [leastPenalty] at ha
    rw [gainSupport] at hb
    obtain ⟨Y, hY⟩ := lt_iSup_iff.mp ha
    obtain ⟨g, hg⟩ := lt_iSup_iff.mp hb
    refine (add_le_add hY.le hg.le).trans ?_
    refine le_trans ?_ (integral_sub_le_leastPenalty (constrainedHedgedRisk ρ C) Q (Y + g))
    have hsub : (Y + (g : Lp ℝ ∞ P)) - g = Y := add_sub_cancel_right Y g
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    have hle := constrainedHedgedRisk_le hp (X := Y + g) g.prop
    rw [hsub] at hle
    let e := boundedLossExpectation hQP
    change e Y - ρ Y + e g ≤ e (Y + g) - constrainedHedgedRisk ρ C (Y + g)
    rw [map_add, add_sub_right_comm]
    linarith only [hle]

/-- Bounded holdings add a finite surcharge and do not exclude any probability of finite
original penalty. -/
theorem leastPenalty_constrainedHedgedRisk_ne_top_iff_of_isBounded (hQP : Q ≪ P)
    (h0 : (0 : Lp ℝ ∞ P) ∈ C) (hp : IsProperHedge ρ C) (hC : Bornology.IsBounded C) :
    leastPenalty (constrainedHedgedRisk ρ C) Q ≠ ⊤ ↔ leastPenalty ρ Q ≠ ⊤ := by
  rw [leastPenalty_constrainedHedgedRisk hQP h0 hp, EReal.add_ne_top_iff_ne_top_left
    (ne_bot_of_le_ne_bot EReal.zero_ne_bot (gainSupport_nonneg hQP h0))
    (gainSupport_ne_top_of_isBounded hQP hC)]

end Support

section Finite

variable [Finite Ω] [MeasurableSingletonClass Ω] [IsFiniteMeasure P]

/-- View a finite payoff vector as its almost-sure class in bounded losses. -/
noncomputable def finiteStateLossLp (P : Measure Ω) [IsFiniteMeasure P] :
    (Ω → ℝ) →ₗ[ℝ] Lp ℝ ∞ P where
  toFun X := (MemLp.of_discrete : MemLp X ∞ P).toLp X
  map_add' X Y := (MemLp.of_discrete : MemLp X ∞ P).toLp_add
    (MemLp.of_discrete : MemLp Y ∞ P)
  map_smul' a X := (MemLp.of_discrete : MemLp X ∞ P).toLp_const_smul a

/-- The finite payoff and its bounded-loss class agree almost surely. -/
theorem finiteStateLossLp_ae (X : Ω → ℝ) : finiteStateLossLp P X =ᵐ[P] X :=
  (MemLp.of_discrete : MemLp X ∞ P).coeFn_toLp

/-- Trading over the image of a gains subspace recovers `hedgedRisk` on payoff vectors. -/
theorem constrainedHedgedRisk_map_eq_hedgedRisk (G : Submodule ℝ (Ω → ℝ)) (H : Ω → ℝ) :
    constrainedHedgedRisk ρ (G.map (finiteStateLossLp P)) (finiteStateLossLp P H) =
      hedgedRisk (ρ ∘ finiteStateLossLp P) G H := by
  rw [constrainedHedgedRisk, hedgedRisk, Submodule.map_coe, Set.image_image]
  exact congrArg sInf (Set.image_congr fun g _ ↦ by simp [map_sub])

/-- On a finite state space convex risk on bounded losses has the Fatou property, even when the
reference law has null states. -/
theorem IsConvexOnBoundedLosses.finite_hasFatouProperty (hρ : IsConvexOnBoundedLosses ρ) :
    HasFatouProperty ρ := by
  classical
  letI := Fintype.ofFinite Ω
  intro X Y _ hlim
  let onSupport (f : Ω → ℝ) (i : Ω) : ℝ := if P {i} = 0 then 0 else f i
  have hrepr (Z : Lp ℝ ∞ P) : finiteStateLossLp P (onSupport Z) = Z :=
    Lp.ext <| (finiteStateLossLp_ae _).trans <| ae_iff_of_countable.mpr fun i hi ↦ ite_eq_right hi
  have hconv : ConvexOn ℝ univ (ρ ∘ finiteStateLossLp P) := by
    simpa only [Set.preimage_univ] using hρ.convexOn.comp_linearMap (finiteStateLossLp P)
  have hcont : Continuous (ρ ∘ finiteStateLossLp P) := by
    rw [← continuousOn_univ]
    exact hconv.continuousOn isOpen_univ
  have hcon : Tendsto (fun n ↦ onSupport (X n)) atTop (𝓝 (onSupport Y)) := by
    refine tendsto_pi_nhds.mpr fun i ↦ ?_
    by_cases hi : P {i} = 0
    · simp [onSupport, hi]
    · simpa [onSupport, hi] using (ae_iff_of_countable.mp hlim) i hi
  have ht : Tendsto (fun n ↦ ρ (X n)) atTop (𝓝 (ρ Y)) := by
    simpa only [Function.comp_def, hrepr] using (hcont.tendsto (onSupport Y)).comp hcon
  exact ht.liminf_eq.ge

end Finite

/-- For a finite gains subspace, the dual probabilities with finite gain support are exactly those
whose singleton masses are pricing vectors for the gains. -/
theorem gainSupport_ne_top_iff_pricingProbVectorsForGains [Fintype Ω] [MeasurableSingletonClass Ω]
    [IsFiniteMeasure P] [IsProbabilityMeasure Q] (hQP : Q ≪ P) (G : Submodule ℝ (Ω → ℝ)) :
    gainSupport (G.map (finiteStateLossLp P) : Set (Lp ℝ ∞ P)) Q ≠ ⊤ ↔
      (fun i ↦ Q.real {i}) ∈ pricingProbVectorsForGains G := by
  rw [gainSupport_ne_top_iff_submodule hQP, real_singleton_mem_pricingProbVectorsForGains_iff]
  have h (g : Ω → ℝ) : (∫ i, finiteStateLossLp P g i ∂Q) = ∫ i, g i ∂Q :=
    integral_congr_ae (hQP.ae_eq (finiteStateLossLp_ae g))
  refine ⟨fun hz g hg ↦ (h g).symm.trans (hz _ (Submodule.mem_map_of_mem hg)), ?_⟩
  intro hz g hg
  obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hg
  exact (h w).trans (hz w hw)

section Representation

variable [Finite Ω] [MeasurableSingletonClass Ω] [IsProbabilityMeasure P]

/-- **Finite-state convex risk under constraints.** After optimization, the capital is represented
by the original least penalty plus the support of the admissible gains. -/
theorem constrainedHedgedRisk_representation (hρ : IsConvexOnBoundedLosses ρ) (hC : Convex ℝ C)
    (h0 : (0 : Lp ℝ ∞ P) ∈ C) (hp : IsProperHedge ρ C) :
    IsRepresentedByPenalty (constrainedHedgedRisk ρ C)
      (fun Q ↦ leastPenalty ρ Q + gainSupport C Q) := by
  have h := isConvexOnBoundedLosses_constrainedHedgedRisk hρ hC h0 hp
  refine (convexRisk_representation h h.finite_hasFatouProperty).congr fun Q hQ hQP ↦ ?_
  letI := hQ
  exact leastPenalty_constrainedHedgedRisk hQP h0 hp

/-- The finite-state capital is proper exactly when some dual probability has both penalties
finite. Neither penalty can be `⊥` at such a probability. -/
theorem isProperHedge_iff_exists_finite_penalty (hρ : IsConvexOnBoundedLosses ρ) (hC : Convex ℝ C)
    (h0 : (0 : Lp ℝ ∞ P) ∈ C) : IsProperHedge ρ C ↔
      ∃ Q : Measure Ω, IsProbabilityMeasure Q ∧ Q ≪ P ∧
        leastPenalty ρ Q ≠ ⊤ ∧ gainSupport C Q ≠ ⊤ := by
  constructor
  · intro hp
    obtain ⟨_, Q, ⟨hQ, hQP, ht⟩, _⟩ :=
      ((constrainedHedgedRisk_representation hρ hC h0 hp).isLUB_toReal 0).nonempty
    letI := hQ
    exact ⟨Q, hQ, hQP, (EReal.add_ne_top_iff_ne_top₂ leastPenalty_ne_bot_of_real
      (ne_bot_of_le_ne_bot EReal.zero_ne_bot (gainSupport_nonneg hQP h0))).mp ht⟩
  · rintro ⟨Q, hQ, hQP, hρQ, hCQ⟩
    letI := hQ
    exact isProperHedge_of_finite_penalty hQP h0 hρQ hCQ

end Representation

end MathFinLib
