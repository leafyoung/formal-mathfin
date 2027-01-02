/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Choice.Utility.RiskAversion
public import MathFinLib.Risk.EntropicRisk
public import Mathlib.Analysis.Convex.Deriv

/-!
# Sharing a risk: entropic agents and Pareto optimal splits

Finitely many agents share one total. Two classical statements.

**Entropic agents.** Agent `i` measures a loss by the entropic risk `ρ_{γᵢ}` at risk aversion
`γᵢ > 0`. Over the splits of an essentially bounded loss `X` into essentially bounded parts
`Xᵢ`, the least total risk `∑ ρ_{γᵢ}(Xᵢ)` is the entropic risk of `X` at the pooled risk
aversion `1/γ = ∑ 1/γᵢ` (`entropicRiskSharing_min`), attained when agent `i` takes the fraction
`γ/γᵢ` of the loss (`entropicRiskSharing_attained`). The lower bound is Gibbs' variational
inequality for every agent at one measure, the Esscher tilt of `X` at `γ`, where the dual
formula for `ρ_γ(X)` is an equality.

**Pareto optimal splits.** A split of an endowment `S` is Pareto optimal when no other split of
`S` leaves every agent at least as well off in expected utility and one agent better off
(`IsParetoOptimal`). On a finite space with positive state weights, and for utilities that are
differentiable, strictly increasing and strictly concave on `ℝ` (`IsUtilityProfile`), this holds
exactly when there are weights `αᵢ > 0` with `αᵢ uᵢ'(Yᵢ ω)` the same for every agent in each
state (`borch_of_isParetoOptimal`, `isParetoOptimal_of_borch`). The condition is sufficient on
any measure space, among splits with integrable utilities (`integral_eq_of_borch`): a concave
utility lies below its tangents. It is necessary because, where two agents' ratios of marginal
utility between two states differ, an exchange between the two states helps both. Every share
is then a nondecreasing function of `S` (`shares_mono_of_isParetoOptimal`).

## Main definitions

* `MathFinLib.RiskSharing.sharedRiskAversion`: the pooled risk aversion `1/γ = ∑ 1/γᵢ`.
* `MathFinLib.RiskSharing.IsUtilityProfile`: differentiable, strictly increasing, strictly
  concave utilities.
* `MathFinLib.RiskSharing.IsParetoOptimal`: a split that no other split improves.

## Main results

* `MathFinLib.RiskSharing.entropicRiskSharing_min`,
  `MathFinLib.RiskSharing.entropicRiskSharing_attained`: the least total entropic risk.
* `MathFinLib.RiskSharing.integral_eq_of_borch`: under the marginal-utility condition, a split
  that leaves nobody worse off leaves everybody exactly as well off, on any measure space.
* `MathFinLib.RiskSharing.isParetoOptimal_of_borch`,
  `MathFinLib.RiskSharing.borch_of_isParetoOptimal`: Borch's theorem on a finite space.
* `MathFinLib.RiskSharing.shares_mono_of_isParetoOptimal`: each share of a Pareto optimal split
  rises with the endowment.
* `MathFinLib.RiskSharing.isUtilityProfile_caraUtility`,
  `MathFinLib.RiskSharing.isParetoOptimal_entropicSplit`: for CARA utilities the split of the
  entropic agents is Pareto optimal.

## References

* [P. Barrieu, N. El Karoui, *Inf-convolution of risk measures and optimal risk
  transfer*][BarrieuElKaroui2005]
* [K. Borch, *Equilibrium in a reinsurance market*][Borch1962]
* [F. Niakh, *A fixed point approach for computing actuarially fair Pareto optimal
  risk-sharing rules*][Niakh2023], Thm 2.5, which states Borch's theorem for disutilities of a
  loss; here it is stated for utilities of an endowment.

## Tags

risk sharing, Pareto optimality, Borch theorem, entropic risk measure, inf-convolution,
MSC 91G05, JEL G22
-/

@[expose] public section

namespace MathFinLib.RiskSharing

open MeasureTheory Real Finset Filter InformationTheory
open scoped ENNReal Topology

/-! ### Entropic agents share a loss in proportion to their risk tolerance -/

section Entropic

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ι : Type*} [Fintype ι] {γ : ι → ℝ}

/-- The **pooled risk aversion** `γ` of agents with risk aversions `γᵢ > 0`: `1/γ = ∑ 1/γᵢ`. -/
noncomputable def sharedRiskAversion (γ : ι → ℝ) : ℝ := (∑ i, (γ i)⁻¹)⁻¹

variable [Nonempty ι]

private theorem sharedRiskAversion_pos (hγ : ∀ i, 0 < γ i) : 0 < sharedRiskAversion γ :=
  inv_pos.2 (sum_pos (fun i _ ↦ inv_pos.2 (hγ i)) univ_nonempty)

private theorem sum_sharedRiskAversion_div (hγ : ∀ i, 0 < γ i) :
    ∑ i, sharedRiskAversion γ / γ i = 1 := by
  simp_rw [div_eq_mul_inv, ← mul_sum]
  exact inv_mul_cancel₀ (inv_pos.1 (sharedRiskAversion_pos hγ)).ne'

/-- **The entropic split attains the least total risk**: the fractions `γ/γᵢ` of an essentially
bounded loss `X` add up to `X`, and when agent `i` takes the fraction `γ/γᵢ` the total entropic
risk is the entropic risk of `X` at the pooled risk aversion `γ`. -/
theorem entropicRiskSharing_attained (hγ : ∀ i, 0 < γ i) (X : Lp ℝ ∞ P) :
    ∑ i, (sharedRiskAversion γ / γ i) • X = X ∧
      ∑ i, entropicRisk ((sharedRiskAversion γ / γ i) • X : Lp ℝ ∞ P) P (γ i)
        = entropicRisk X P (sharedRiskAversion γ) := by
  refine ⟨by rw [← sum_smul, sum_sharedRiskAversion_div hγ, one_smul], ?_⟩
  have h (i : ι) : entropicRisk ((sharedRiskAversion γ / γ i) • X : Lp ℝ ∞ P) P (γ i)
      = sharedRiskAversion γ / γ i * entropicRisk X P (sharedRiskAversion γ) := by
    have hc := entropicRisk_smul (P := P) (γ := γ i)
      (div_pos (sharedRiskAversion_pos hγ) (hγ i)).ne' X
    rw [div_mul_cancel₀ _ (hγ i).ne'] at hc
    rw [← hc]
    exact congrArg (fun m ↦ (γ i)⁻¹ * log m) (integral_congr_ae
      ((Lp.coeFn_smul (sharedRiskAversion γ / γ i) X).fun_comp fun x ↦ exp (γ i * x)))
  rw [sum_congr rfl fun i _ ↦ h i, ← sum_mul, sum_sharedRiskAversion_div hγ, one_mul]

/-- **The least total entropic risk**: however an essentially bounded loss `X` is split into
essentially bounded parts `Xᵢ`, the total entropic risk of the parts is at least the entropic
risk of `X` at the pooled risk aversion. -/
theorem entropicRiskSharing_min [IsProbabilityMeasure P] (hγ : ∀ i, 0 < γ i) {X : Lp ℝ ∞ P}
    {Xs : ι → Lp ℝ ∞ P} (hsum : ∑ i, Xs i = X) :
    entropicRisk X P (sharedRiskAversion γ) ≤ ∑ i, entropicRisk (Xs i) P (γ i) := by
  have hexp := integrable_exp_mul_of_bounded X (sharedRiskAversion γ)
  set Q := P.tilted fun ω ↦ sharedRiskAversion γ * X ω
  have : IsProbabilityMeasure Q := isProbabilityMeasure_tilted hexp
  have hac : Q ≪ P := tilted_absolutelyContinuous P _
  have hint (Y : Lp ℝ ∞ P) : Integrable Y Q := (Lp.memLp Y).integrable_of_ac_top hac
  obtain ⟨hK, heq⟩ :=
    klDiv_tilted_ne_top_and_eq_entropicRisk (sharedRiskAversion_pos hγ) hexp (hint X)
  have hX : ∫ ω, X ω ∂Q = ∑ i, ∫ ω, Xs i ω ∂Q := by
    rw [← integral_finsetSum _ fun i _ ↦ hint (Xs i), ← hsum]
    exact integral_congr_ae (hac.ae_eq (Lp.coeFn_fun_finsetSum _ _))
  have hinv : (sharedRiskAversion γ)⁻¹ = ∑ i, (γ i)⁻¹ := inv_inv _
  calc entropicRisk X P (sharedRiskAversion γ)
      = ∑ i, (∫ ω, Xs i ω ∂Q - (γ i)⁻¹ * (klDiv Q P).toReal) := by
        rw [← heq, hX, hinv, sum_sub_distrib, sum_mul]
    _ ≤ ∑ i, entropicRisk (Xs i) P (γ i) := sum_le_sum fun i _ ↦
        integral_sub_inv_mul_klDiv_le_entropicRisk (hγ i)
          (integrable_exp_mul_of_bounded (Xs i) (γ i)) hK (hint (Xs i))

end Entropic

/-! ### Pareto optimal splits: Borch's theorem -/

section Borch

variable {ι Ω : Type*} {u : ι → ℝ → ℝ}

/-- The utilities of Borch's agents: differentiable, strictly increasing and strictly concave on
the whole line. -/
def IsUtilityProfile (u : ι → ℝ → ℝ) : Prop :=
  ∀ i, Differentiable ℝ (u i) ∧ StrictMono (u i) ∧ StrictConcaveOn ℝ Set.univ (u i)

/-- CARA utilities with positive risk aversions are a profile of Borch's agents. -/
theorem isUtilityProfile_caraUtility {γ : ι → ℝ} (hγ : ∀ i, 0 < γ i) :
    IsUtilityProfile fun i ↦ caraUtility (γ i) := fun i ↦
  ⟨fun x ↦ (hasDerivAt_caraUtility (γ i) x).differentiableAt, strictMono_caraUtility (hγ i),
    strictConcaveOn_caraUtility (hγ i)⟩

private theorem deriv_strictAnti (hu : IsUtilityProfile u) (i : ι) : StrictAnti (deriv (u i)) :=
  fun _ _ h ↦ (hu i).2.2.strictAntiOn_deriv (fun x _ ↦ (hu i).1 x)
    (Set.mem_univ _) (Set.mem_univ _) h

private theorem deriv_pos (hu : IsUtilityProfile u) (i : ι) (x : ℝ) : 0 < deriv (u i) x :=
  ((hu i).2.1.monotone.deriv_nonneg (x := x + 1)).trans_lt
    (deriv_strictAnti hu i (lt_add_one x))

private theorem le_tangent (hu : IsUtilityProfile u) (i : ι) (x z : ℝ) :
    u i z ≤ u i x + deriv (u i) x * (z - x) := by
  have hc := (hu i).2.2.concaveOn
  rcases lt_trichotomy z x with h | rfl | h
  · have hs := hc.deriv_le_slope (Set.mem_univ z) (Set.mem_univ x) h ((hu i).1 x)
    rw [slope_def_field, le_div_iff₀ (sub_pos.2 h)] at hs
    linarith
  · simp
  · have hs := hc.slope_le_deriv (Set.mem_univ x) (Set.mem_univ z) h ((hu i).1 x)
    rw [slope_def_field, div_le_iff₀ (sub_pos.2 h)] at hs
    linarith

variable [Fintype ι]

/-- Under the marginal-utility condition the weighted total utility of a state is largest at `y`
among the splits of the same total. -/
private theorem sum_mul_le_of_borch (hu : IsUtilityProfile u) {α : ι → ℝ} (hα : ∀ i, 0 < α i)
    {y z : ι → ℝ} {l : ℝ} (hl : ∀ i, α i * deriv (u i) (y i) = l) (hs : ∑ i, z i = ∑ i, y i) :
    ∑ i, α i * u i (z i) ≤ ∑ i, α i * u i (y i) := by
  have h (i : ι) : α i * u i (z i) ≤ α i * u i (y i) + l * (z i - y i) := by
    rw [← hl i, mul_assoc, ← mul_add]
    exact mul_le_mul_of_nonneg_left (le_tangent hu i (y i) (z i)) (hα i).le
  refine (sum_le_sum fun i _ ↦ h i).trans_eq ?_
  rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, hs, sub_self, mul_zero, add_zero]

/-- **Borch's condition is sufficient on any measure space.** Let `αᵢ > 0` and let
`αᵢ uᵢ'(Yᵢ)` be the same almost everywhere for every agent. If `Z` splits the same total as `Y`,
all the utilities are integrable, and no agent has a lower expected utility under `Z`, then
every agent has the same expected utility under both. -/
theorem integral_eq_of_borch [MeasurableSpace Ω] {P : Measure Ω} (hu : IsUtilityProfile u)
    {α : ι → ℝ} (hα : ∀ i, 0 < α i) {Y Z : ι → Ω → ℝ} {lam : Ω → ℝ}
    (hlam : ∀ i, ∀ᵐ ω ∂P, α i * deriv (u i) (Y i ω) = lam ω)
    (hsum : ∀ᵐ ω ∂P, ∑ i, Z i ω = ∑ i, Y i ω)
    (hY : ∀ i, Integrable (fun ω ↦ u i (Y i ω)) P) (hZ : ∀ i, Integrable (fun ω ↦ u i (Z i ω)) P)
    (hdom : ∀ i, ∫ ω, u i (Y i ω) ∂P ≤ ∫ ω, u i (Z i ω) ∂P) (i : ι) :
    ∫ ω, u i (Z i ω) ∂P = ∫ ω, u i (Y i ω) ∂P := by
  have hle : ∀ j ∈ univ, α j * ∫ ω, u j (Y j ω) ∂P ≤ α j * ∫ ω, u j (Z j ω) ∂P :=
    fun j _ ↦ mul_le_mul_of_nonneg_left (hdom j) (hα j).le
  refine (mul_left_cancel₀ (hα i).ne' ((sum_eq_sum_iff_of_le hle).1
    (le_antisymm (sum_le_sum hle) ?_) i (mem_univ i))).symm
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ fun i _ ↦ (hZ i).const_mul (α i),
    ← integral_finsetSum _ fun i _ ↦ (hY i).const_mul (α i)]
  refine integral_mono_ae (integrable_finsetSum _ fun i _ ↦ (hZ i).const_mul (α i))
    (integrable_finsetSum _ fun i _ ↦ (hY i).const_mul (α i)) ?_
  filter_upwards [ae_all_iff.2 hlam, hsum] with ω hl hs using sum_mul_le_of_borch hu hα hl hs

variable [Fintype Ω] {p S : Ω → ℝ} {Y : ι → Ω → ℝ}

/-- A split `Y` of the endowment `S` is **Pareto optimal** when a split of `S` that leaves every
agent at least as well off in expected utility leaves every agent exactly as well off: nobody can
gain unless somebody loses. The state `ω` has weight `p ω`. -/
structure IsParetoOptimal (u : ι → ℝ → ℝ) (p S : Ω → ℝ) (Y : ι → Ω → ℝ) : Prop where
  feasible : ∀ ω, ∑ i, Y i ω = S ω
  noImprovement : ∀ Z : ι → Ω → ℝ, (∀ ω, ∑ i, Z i ω = S ω) →
    (∀ i, expectedUtility univ (fun ω ↦ u i (Y i ω)) p
      ≤ expectedUtility univ (fun ω ↦ u i (Z i ω)) p) →
    ∀ i, expectedUtility univ (fun ω ↦ u i (Z i ω)) p
      = expectedUtility univ (fun ω ↦ u i (Y i ω)) p

/-- **Borch's theorem, sufficiency**: a split of `S` for which there are weights `αᵢ > 0` with
`αᵢ uᵢ'(Yᵢ ω)` the same for every agent in each state is Pareto optimal. -/
theorem isParetoOptimal_of_borch (hu : IsUtilityProfile u) (hp : ∀ ω, 0 ≤ p ω)
    (hY : ∀ ω, ∑ i, Y i ω = S ω)
    (hborch : ∃ α : ι → ℝ, (∀ i, 0 < α i) ∧
      ∃ lam : Ω → ℝ, ∀ i ω, α i * deriv (u i) (Y i ω) = lam ω) :
    IsParetoOptimal u p S Y := by
  obtain ⟨α, hα, lam, hlam⟩ := hborch
  let _ : MeasurableSpace Ω := ⊤
  have hfin (f : Ω → ℝ) : Integrable f (Measure.ofWeights univ p) :=
    integrable_finsetSum_measure.2 fun ω _ ↦
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  refine ⟨hY, fun Z hZ ↦ ?_⟩
  simp_rw [expectedUtility_eq_integral univ fun ω _ ↦ hp ω]
  exact integral_eq_of_borch hu hα (fun i ↦ .of_forall (hlam i))
    (.of_forall fun ω ↦ (hZ ω).trans (hY ω).symm) (fun _ ↦ hfin _) (fun _ ↦ hfin _)

/-- If agent `i` values state `ω` against state `ω₀` more than agent `j` does, the two can
trade: `i` receives a small amount `t` in `ω` and gives `r t` in `ω₀`, at a rate `r` strictly
between the two agents' rates of substitution, and both gain. -/
private theorem not_isParetoOptimal_of_lt (hu : IsUtilityProfile u) (hp : ∀ ω, 0 < p ω)
    {i j : ι} {ω ω₀ : Ω} (h : deriv (u j) (Y j ω) * deriv (u i) (Y i ω₀)
      < deriv (u i) (Y i ω) * deriv (u j) (Y j ω₀)) :
    ¬ IsParetoOptimal u p S Y := by
  classical
  intro hY
  have hij : i ≠ j := by rintro rfl; exact lt_irrefl _ h
  have hpos (k : ι) (σ : Ω) : 0 < p σ * deriv (u k) (Y k σ) := mul_pos (hp σ) (deriv_pos hu k _)
  obtain ⟨r, hrj, hri⟩ : ∃ r, p ω * deriv (u j) (Y j ω) / (p ω₀ * deriv (u j) (Y j ω₀)) < r ∧
      r < p ω * deriv (u i) (Y i ω) / (p ω₀ * deriv (u i) (Y i ω₀)) := by
    refine exists_between ((div_lt_div_iff₀ (hpos j ω₀) (hpos i ω₀)).2 ?_)
    nlinarith [mul_lt_mul_of_pos_left h (mul_pos (hp ω) (hp ω₀))]
  rw [div_lt_iff₀ (hpos j ω₀)] at hrj
  rw [lt_div_iff₀ (hpos i ω₀)] at hri
  let a : Ω → ℝ := Pi.single ω 1 - Pi.single ω₀ r
  let s : ι → ℝ := Pi.single i 1 - Pi.single j 1
  have hs : ∑ k, s k = 0 := by simp [s]
  let G (k : ι) (t : ℝ) : ℝ := expectedUtility univ (fun σ ↦ u k (Y k σ + t * (s k * a σ))) p
  have hG0 (k : ι) : G k 0 = expectedUtility univ (fun σ ↦ u k (Y k σ)) p := by simp [G]
  have hG (k : ι) : HasDerivAt (G k)
      (s k * (p ω * deriv (u k) (Y k ω) - r * (p ω₀ * deriv (u k) (Y k ω₀)))) 0 := by
    have hd (σ : Ω) : HasDerivAt (fun t ↦ p σ * u k (Y k σ + t * (s k * a σ)))
        (p σ * (deriv (u k) (Y k σ) * (1 * (s k * a σ)))) 0 :=
      (HasDerivAt.comp_of_eq 0 ((hu k).1 (Y k σ)).hasDerivAt
        (((hasDerivAt_id' 0).mul_const _).const_add _) (by simp)).const_mul _
    refine (HasDerivAt.fun_sum fun σ (_ : σ ∈ univ) ↦ hd σ).congr_deriv ?_
    have he (σ : Ω) : p σ * (deriv (u k) (Y k σ) * (1 * (s k * a σ)))
        = s k * (p σ * deriv (u k) (Y k σ) * (Pi.single ω 1 : Ω → ℝ) σ
          - p σ * deriv (u k) (Y k σ) * (Pi.single ω₀ r : Ω → ℝ) σ) := by
      simp only [a, Pi.sub_apply]; ring
    simp_rw [he, ← mul_sum, sum_sub_distrib]
    simp [Pi.single_apply, mul_comm r]
  have hgain (k : ι)
      (hk : 0 < s k * (p ω * deriv (u k) (Y k ω) - r * (p ω₀ * deriv (u k) (Y k ω₀)))) :
      ∀ᶠ t in 𝓝[>] 0, G k 0 < G k t := by
    filter_upwards [((hasDerivAt_iff_tendsto_slope.1 (hG k)).mono_left
      (nhdsGT_le_nhdsNE 0)).eventually (eventually_gt_nhds hk), self_mem_nhdsWithin] with t ht ht0
    rw [slope_def_field, sub_zero, div_pos_iff_of_pos_right ht0] at ht
    exact sub_pos.1 ht
  obtain ⟨t, hi, hj⟩ := ((hgain i (by simp [s, hij]; linarith)).and
    (hgain j (by simp [s, hij.symm]; linarith))).exists
  refine hi.ne' ((hY.noImprovement (fun k σ ↦ Y k σ + t * (s k * a σ)) (fun σ ↦ ?_)
    (fun k ↦ ?_) i).trans (hG0 i).symm)
  · rw [sum_add_distrib, ← mul_sum, ← sum_mul, hs, zero_mul, mul_zero, add_zero, hY.feasible]
  · rw [← hG0 k]
    by_cases hki : k = i
    · exact hki ▸ hi.le
    by_cases hkj : k = j
    · exact hkj ▸ hj.le
    · simpa [s, hki, hkj] using (hG0 k).le

/-- **Borch's theorem, necessity**: on a finite space whose states all have positive weight, a
Pareto optimal split has weights `αᵢ > 0` with `αᵢ uᵢ'(Yᵢ ω)` the same for every agent in each
state. -/
theorem borch_of_isParetoOptimal (hu : IsUtilityProfile u) (hp : ∀ ω, 0 < p ω)
    (hY : IsParetoOptimal u p S Y) :
    ∃ α : ι → ℝ, (∀ i, 0 < α i) ∧
      ∃ lam : Ω → ℝ, ∀ i ω, α i * deriv (u i) (Y i ω) = lam ω := by
  rcases isEmpty_or_nonempty Ω with _ | ⟨⟨ω₀⟩⟩
  · exact ⟨1, fun _ ↦ one_pos, 0, fun _ ↦ isEmptyElim⟩
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨i₀⟩⟩
  · exact ⟨1, isEmptyElim, 0, isEmptyElim⟩
  refine ⟨fun k ↦ deriv (u i₀) (Y i₀ ω₀) / deriv (u k) (Y k ω₀),
    fun k ↦ div_pos (deriv_pos hu i₀ _) (deriv_pos hu k _),
    fun σ ↦ deriv (u i₀) (Y i₀ σ), fun k σ ↦ ?_⟩
  rw [div_mul_eq_mul_div, div_eq_iff (deriv_pos hu k _).ne', mul_comm]
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact not_isParetoOptimal_of_lt hu hp h hY
  · exact not_isParetoOptimal_of_lt hu hp h hY

/-- **Each share rises with the endowment**: in a Pareto optimal split, no agent has less in a
state where the endowment is larger. In particular each share depends on the state only through
the endowment. -/
theorem shares_mono_of_isParetoOptimal (hu : IsUtilityProfile u) (hp : ∀ ω, 0 < p ω)
    (hY : IsParetoOptimal u p S Y) (i : ι) {ω ω' : Ω} (hS : S ω ≤ S ω') : Y i ω ≤ Y i ω' := by
  obtain ⟨α, hα, lam, hlam⟩ := borch_of_isParetoOptimal hu hp hY
  by_contra! h
  have hl : lam ω < lam ω' := by
    rw [← hlam i ω, ← hlam i ω']
    exact mul_lt_mul_of_pos_left (deriv_strictAnti hu i h) (hα i)
  have hall (k : ι) : Y k ω' < Y k ω := by
    rw [← hlam k ω, ← hlam k ω'] at hl
    exact (deriv_strictAnti hu k).lt_iff_gt.1 (lt_of_mul_lt_mul_left hl (hα k).le)
  have hlt := sum_lt_sum_of_nonempty ⟨i, mem_univ i⟩ fun k _ ↦ hall k
  rw [hY.feasible, hY.feasible] at hlt
  exact hlt.not_ge hS

/-- **The split of the entropic agents is Pareto optimal.** Let agent `i` have CARA utility with
risk aversion `γᵢ > 0`, and let the agents share a loss `L`, that is, the endowment `-L`. If agent
`i` bears the fraction `γ/γᵢ` of the loss, as in `entropicRiskSharing_attained`, the split is
Pareto optimal: with `αᵢ = 1/γᵢ` the weighted marginal utility of every agent is
`exp (γ L ω)`. -/
theorem isParetoOptimal_entropicSplit [Nonempty ι] {γ : ι → ℝ} (hγ : ∀ i, 0 < γ i)
    (hp : ∀ ω, 0 ≤ p ω) (L : Ω → ℝ) :
    IsParetoOptimal (fun i ↦ caraUtility (γ i)) p (-L)
      (fun i ω ↦ -(sharedRiskAversion γ / γ i * L ω)) := by
  refine isParetoOptimal_of_borch (isUtilityProfile_caraUtility hγ) hp (fun ω ↦ ?_)
    ⟨fun i ↦ (γ i)⁻¹, fun i ↦ inv_pos.2 (hγ i), fun ω ↦ exp (sharedRiskAversion γ * L ω),
      fun i ω ↦ ?_⟩
  · rw [sum_neg_distrib, ← sum_mul, sum_sharedRiskAversion_div hγ, one_mul, Pi.neg_apply]
  · have hi := (hγ i).ne'
    rw [(hasDerivAt_caraUtility _ _).deriv, inv_mul_cancel_left₀ hi]
    congr 1
    field_simp

end Borch

end MathFinLib.RiskSharing
