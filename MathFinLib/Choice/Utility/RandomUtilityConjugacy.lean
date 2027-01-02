/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Choice.Utility.RandomUtilityValueGeometry

/-!
# Conjugacy for random Inada utility

Support the negative dual value at a positive price. An outward perturbation of a dual optimiser
by any element of the polar, tested against the pointwise inverse marginal, bounds the cost of the
inverse-marginal rate. Perturbing towards an optimiser at a smaller price gives the reverse budget
bound as that price tends to zero. These two bounds give an uncapped saddle point and identify the
actual extended-real value functions as conjugates, on a finite measure when the primal value is
above `-∞` at every capital and the dual value is finite at every price.

## Main results

* `IsUtilityDualPair.randomDualUtilityValue_eq_iSup`,
  `IsUtilityDualPair.randomPrimalUtilityValue_eq_iInf`: conjugacy of the extended-real values.
* `IsUtilityDualPair.exists_randomUtilityOptimisers`: the unique optimal rates at a capital and
  its marginal value, with marginal equality and budget saturation.
* `IsUtilityDualPair.isInadaUtility_randomPrimalUtilityValue`,
  `IsUtilityDualPair.contDiffOn_randomDualUtilityValue`: Inada regularity of the primal value and
  continuous differentiability of the dual value, with dual endpoint derivative limits.

## References

* [O. Mostovyi, *Necessary and sufficient conditions in the problem of optimal investment with
  intermediate consumption*][Mostovyi2015IntermediateConsumption], Theorem 3.2.

## Tags

random utility, convex conjugacy, optimal consumption, incomplete markets, MSC 91G10
-/

@[expose] public section

namespace MathFinLib

open Filter MeasureTheory Set
open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {U : Ω → ℝ → ℝ}
  {C D : Set (Ω → ℝ)} {x y : ℝ} {h k : Ω → ℝ}

namespace IsUtilityDualPair

variable (hCD : IsUtilityDualPair μ C D) (hU : IsRandomInadaUtility U)
include hCD hU

local notation "primal" => randomPrimalUtilityValue μ U C
local notation "dual" => randomDualUtilityValue μ U D
local notation "realPrimal" => (fun s ↦ EReal.toReal (primal s))
local notation "realDual" => (fun s ↦ EReal.toReal (dual s))
local notation "negDual" => (fun s ↦ -EReal.toReal (dual s))
local notation "V" => (fun s f ω ↦ utilityConjugate (U ω) (s * f ω))
local notation "Q" => (fun s f ω ↦ EReal.toReal (V s f ω))
local notation "X" => (fun ω ↦ inverseMarginal (U ω) (y * h ω))

private theorem randomDual_rep (hh : h ∈ D) (hbot : ⊥ < dual y)
    (htop : erealIntegral μ (V y h) < ⊤) :
    Integrable (Q y h) μ ∧ (∀ᵐ ω ∂μ, V y h ω = (Q y h ω : EReal)) ∧
      erealIntegral μ (V y h) = ((∫ ω, Q y h ω ∂μ : ℝ) : EReal) := by
  obtain ⟨f, hf, he⟩ := exists_integrable_of_erealIntegral
    (hU.aemeasurable_utilityConjugate ((hCD.right_subset hh).1.const_mul y))
    (hbot.trans_le (iInf₂_le h hh)).ne' htop.ne
  have hQ : Q y h =ᵐ[μ] f := he.mono fun ω hω ↦ by simpa using congrArg EReal.toReal hω
  have hQi := hf.congr hQ.symm
  have hV : ∀ᵐ ω ∂μ, V y h ω = (Q y h ω : EReal) :=
    he.mono fun ω hω ↦ by simp only [hω, EReal.toReal_coe]
  exact ⟨hQi, hV, (erealIntegral_congr hV).trans (erealIntegral_coe hQi)⟩

/-- An outward change of price and dual rate bounds the cost of the perturbed inverse marginal. -/
private theorem lintegral_inverseMarginal_outward_le (hy : 0 < y)
    (hu : ⊥ < primal 1) (hfin : dual y < ⊤) (hs : IsSupergradient negDual y x)
    (hh : h ∈ D) (hopt : erealIntegral μ (V y h) = dual y) (hk : k ∈ D)
    (hpos : ∀ᵐ ω ∂μ, 0 < h ω ∨ 0 < k ω) {t : ℝ} (ht : 0 < t) :
    (∫⁻ ω, ENNReal.ofReal (inverseMarginal (U ω) (y * h ω + t * k ω) * k ω) ∂μ) ≤
      ENNReal.ofReal x := by
  let w := y + t
  have hw : 0 < w := add_pos hy ht
  let m (ω : Ω) := (y * h ω + t * k ω) / w
  have hm : m ∈ D := hCD.isConvexSolidClosed_right.convex.add_div_mem hh hk hy.le ht.le hw
  have hwm (ω : Ω) : w * m ω = y * h ω + t * k ω := mul_div_cancel₀ _ hw.ne'
  have hle : erealIntegral μ (V w m) ≤ erealIntegral μ (V y h) := by
    refine erealIntegral_mono ?_
    filter_upwards [(hCD.right_subset hk).2] with ω hk₀
    rw [hwm]
    exact antitone_utilityConjugate _ (le_add_of_nonneg_right (mul_nonneg ht.le hk₀))
  obtain ⟨hφ, heφ, hφv⟩ := hCD.randomDual_rep hU hh
    (hCD.bot_lt_randomDualUtilityValue hU one_pos hy hu) (hopt.symm ▸ hfin)
  obtain ⟨hψ, _, hψv⟩ := hCD.randomDual_rep hU hm
    (hCD.bot_lt_randomDualUtilityValue hU one_pos hw hu) (hle.trans_lt (hopt.symm ▸ hfin))
  have hcost : (∫ ω, Q y h ω ∂μ) - (∫ ω, Q w m ω ∂μ) ≤ t * x := by
    have hs' := hs w hw
    change -(dual w).toReal ≤ -(dual y).toReal + x * (w - y) at hs'
    have hp : dual w ≤ erealIntegral μ (V w m) := iInf₂_le m hm
    rw [← hCD.coe_toReal_randomDualUtilityValue hU one_pos hw hu (hp.trans_lt
      (hle.trans_lt (hopt.symm ▸ hfin))), hψv, EReal.coe_le_coe_iff] at hp
    rw [hopt, ← hCD.coe_toReal_randomDualUtilityValue hU one_pos hy hu hfin,
      EReal.coe_eq_coe_iff] at hφv
    dsimp [w] at hs'
    linarith
  have hpoint : ∀ᵐ ω ∂μ, 0 ≤ inverseMarginal (U ω) (y * h ω + t * k ω) * k ω ∧
      inverseMarginal (U ω) (y * h ω + t * k ω) * k ω ≤ (Q y h ω - Q w m ω) / t := by
    filter_upwards [hpos, (hCD.right_subset hh).2, (hCD.right_subset hk).2, heφ]
      with ω hposω hh₀ hk₀ hφω
    have hz : 0 < y * h ω + t * k ω := hposω.elim
      (fun hp ↦ add_pos_of_pos_of_nonneg (mul_pos hy hp) (mul_nonneg ht.le hk₀))
      (fun hp ↦ add_pos_of_nonneg_of_pos (mul_nonneg hy.le hh₀) (mul_pos ht hp))
    let I := inverseMarginal (U ω) (y * h ω + t * k ω)
    have hI : 0 < I := (hU.inada ω).inverseMarginal_pos hz
    refine ⟨mul_nonneg hI.le hk₀, ?_⟩
    have hψω : (utilityConjugate (U ω) (w * m ω)).toReal = U ω I - I * (y * h ω + t * k ω) := by
      rw [hwm, (hU.inada ω).toReal_utilityConjugate hz]
    have hbound := le_utilityConjugate (U := U ω) hI (y * h ω)
    change _ ≤ utilityConjugate (U ω) (y * h ω) at hbound
    rw [hφω, EReal.coe_le_coe_iff] at hbound
    change I * k ω ≤ _
    rw [le_div_iff₀ ht, hψω]
    linarith
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal ((Q y h ω - Q w m ω) / t) ∂μ :=
      lintegral_mono_ae (hpoint.mono fun ω hw ↦ ENNReal.ofReal_le_ofReal hw.2)
    _ = ENNReal.ofReal (((∫ ω, Q y h ω ∂μ) - ∫ ω, Q w m ω ∂μ) / t) := by
      have hi : Integrable (fun ω ↦ (Q y h ω - Q w m ω) / t) μ := (hφ.sub hψ).div_const _
      have hn : 0 ≤ᵐ[μ] fun ω ↦ (Q y h ω - Q w m ω) / t := hpoint.mono fun ω hw ↦ hw.1.trans hw.2
      exact (ofReal_integral_eq_lintegral_ofReal hi hn).symm.trans (by
        rw [integral_div, integral_sub hφ hψ])
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by rwa [div_le_iff₀ ht, mul_comm x t])

private noncomputable def perturbation (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

omit [MeasurableSpace Ω] hCD hU in
private theorem perturbation_pos (n : ℕ) : 0 < perturbation n := Nat.one_div_pos_of_nat

omit [MeasurableSpace Ω] hCD hU in
private theorem tendsto_perturbation : Tendsto perturbation atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private theorem lintegral_liminf_inverseMarginal_le (hy : 0 < y)
    (hu : ⊥ < primal 1) (hfin : dual y < ⊤) (hs : IsSupergradient negDual y x)
    (hh : h ∈ D) (hopt : erealIntegral μ (V y h) = dual y) (hk : k ∈ D)
    (hpos : ∀ᵐ ω ∂μ, 0 < h ω ∨ 0 < k ω) :
    let F := fun n ω ↦ ENNReal.ofReal (inverseMarginal (U ω) (y * h ω + perturbation n * k ω) * k ω)
    AEMeasurable (fun ω ↦ liminf (fun n ↦ F n ω) atTop) μ ∧
      (∫⁻ ω, liminf (fun n ↦ F n ω) atTop ∂μ) ≤ ENNReal.ofReal x := by
  let F := fun n ω ↦ ENNReal.ofReal (inverseMarginal (U ω) (y * h ω + perturbation n * k ω) * k ω)
  have hm (n) : AEMeasurable (F n) μ := by
    refine ((hU.aemeasurable_inverseMarginal (((hCD.right_subset hh).1.const_mul y).add
      ((hCD.right_subset hk).1.const_mul (perturbation n))) ?_).mul
      (hCD.right_subset hk).1).ennreal_ofReal
    filter_upwards [hpos, (hCD.right_subset hh).2, (hCD.right_subset hk).2] with ω hw hh₀ hk₀
    exact hw.elim
      (fun hp ↦ add_pos_of_pos_of_nonneg (mul_pos hy hp) (mul_nonneg (perturbation_pos n).le hk₀))
      (fun hp ↦ add_pos_of_nonneg_of_pos (mul_nonneg hy.le hh₀) (mul_pos (perturbation_pos n) hp))
  refine ⟨.liminf hm, (lintegral_liminf_le' hm).trans (liminf_le_of_le (by isBoundedDefault) ?_)⟩
  intro b hb
  obtain ⟨n, hn⟩ := hb.exists
  exact hn.trans (hCD.lintegral_inverseMarginal_outward_le hU hy hu hfin hs hh hopt hk hpos
    (perturbation_pos n))

private theorem randomDual_pos_and_cost (hy : 0 < y) (hx : 0 < x)
    (hu : ⊥ < primal 1) (hfin : dual y < ⊤) (hs : IsSupergradient negDual y x)
    (hh : h ∈ D) (hopt : erealIntegral μ (V y h) = dual y) :
    (∀ᵐ ω ∂μ, 0 < h ω) ∧ ∀ k ∈ D, Integrable (fun ω ↦ X ω * k ω) μ ∧
      (∫ ω, X ω * k ω ∂μ) ≤ x := by
  obtain ⟨k₀, hk₀, hkpos⟩ := hCD.exists_pos
  obtain ⟨hm, hl⟩ := hCD.lintegral_liminf_inverseMarginal_le hU hy hu hfin hs hh hopt hk₀
    (hkpos.mono fun _ hw ↦ Or.inr hw)
  have hpos : ∀ᵐ ω ∂μ, 0 < h ω := by
    filter_upwards [ae_lt_top' hm (hl.trans_lt ENNReal.ofReal_lt_top).ne,
      (hCD.right_subset hh).2, hkpos] with ω ht hh₀ hk₁
    refine lt_of_le_of_ne hh₀ fun hzero ↦ ht.ne ?_
    have ht₀ : Tendsto (fun n ↦ perturbation n * k₀ ω) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun n ↦ mul_pos (perturbation_pos n) hk₁⟩
      simpa using tendsto_perturbation.mul_const (k₀ ω)
    simp only [← hzero, mul_zero, zero_add]
    exact (ENNReal.tendsto_ofReal_atTop.comp
      (((hU.inada ω).tendsto_inverseMarginal_zero.comp ht₀).atTop_mul_const hk₁)).liminf_eq
  refine ⟨hpos, fun k hk ↦ ?_⟩
  have hXm := hU.aemeasurable_inverseMarginal ((hCD.right_subset hh).1.const_mul y)
    (hpos.mono fun ω hw ↦ mul_pos hy hw)
  have hX₀ : 0 ≤ᵐ[μ] fun ω ↦ X ω * k ω := by
    filter_upwards [hpos, (hCD.right_subset hk).2] with ω hh₀ hk₀
    exact mul_nonneg ((hU.inada ω).inverseMarginal_pos (mul_pos hy hh₀)).le hk₀
  refine (lintegral_ofReal_le_iff (hXm.mul (hCD.right_subset hk).1) hX₀ hx.le).1 ?_
  have hl := (hCD.lintegral_liminf_inverseMarginal_le hU hy hu hfin hs hh hopt hk
    (hpos.mono fun _ hw ↦ Or.inl hw)).2
  refine (le_of_eq (lintegral_congr_ae ?_)).trans hl
  filter_upwards [hpos] with ω hw
  have ht : Tendsto (fun n ↦ y * h ω + perturbation n * k ω) atTop (𝓝 (y * h ω)) := by
    simpa using (tendsto_perturbation.mul_const (k ω)).const_add (y * h ω)
  have hc := ((hU.inada ω).continuousOn_inverseMarginal.continuousAt (Ioi_mem_nhds (mul_pos hy hw)))
  exact ((ENNReal.continuous_ofReal.tendsto _).comp
    ((hc.tendsto.comp ht).mul_const (k ω))).liminf_eq.symm

/-- Compare the directional slope at the optimal rate to the chord towards another finite dual
rate. Subtracting the slope from the chord makes the integrand nonnegative for Fatou's lemma. -/
private theorem randomDual_inward_cost_le (hy : 0 < y) (hu : ⊥ < primal 1)
    (hfin : dual y < ⊤) (hs : IsSupergradient negDual y x) (hh : h ∈ D)
    (hopt : erealIntegral μ (V y h) = dual y) (hpos : ∀ᵐ ω ∂μ, 0 < h ω)
    (hXi : ∀ k ∈ D, Integrable (fun ω ↦ X ω * k ω) μ) {z : ℝ} (hz : 0 < z)
    (hk : k ∈ D) (hkfin : erealIntegral μ (V z k) < ⊤) :
    (y - z) * x ≤ y * (∫ ω, X ω * h ω ∂μ) - z * (∫ ω, X ω * k ω ∂μ) := by
  obtain ⟨hφ, heφ, hφv⟩ := hCD.randomDual_rep hU hh
    (hCD.bot_lt_randomDualUtilityValue hU one_pos hy hu) (hopt.symm ▸ hfin)
  obtain ⟨hχ, heχ, _⟩ := hCD.randomDual_rep hU hk
    (hCD.bot_lt_randomDualUtilityValue hU one_pos hz hu) hkfin
  let t (n : ℕ) := perturbation (n + 1)
  have ht₀ (n : ℕ) : 0 < t n := perturbation_pos _
  have ht₁ (n : ℕ) : t n < 1 := by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    dsimp [t, perturbation]
    rw [div_lt_one (by positivity)]
    push_cast
    linarith
  have ht : Tendsto t atTop (𝓝 0) := tendsto_perturbation.comp (tendsto_add_atTop_nat 1)
  let w (n : ℕ) := (1 - t n) * y + t n * z
  have hw (n : ℕ) : 0 < w n := add_pos (mul_pos (sub_pos.2 (ht₁ n)) hy) (mul_pos (ht₀ n) hz)
  let m (n : ℕ) (ω : Ω) := ((1 - t n) * y * h ω + t n * z * k ω) / w n
  have hm (n : ℕ) : m n ∈ D := hCD.isConvexSolidClosed_right.convex.add_div_mem hh hk
    (mul_nonneg (sub_pos.2 (ht₁ n)).le hy.le) (mul_nonneg (ht₀ n).le hz.le) (hw n)
  have hwm (n ω) : w n * m n ω = y * h ω + t n * (z * k ω - y * h ω) := by
    rw [show w n * m n ω = _ from mul_div_cancel₀ _ (hw n).ne']
    ring
  let F (n : ℕ) (ω : Ω) := (1 - t n) * Q y h ω + t n * Q z k ω
  have hFi (n) : Integrable (F n) μ := (hφ.const_mul _).add (hχ.const_mul _)
  have hVF (n) : ∀ᵐ ω ∂μ, V (w n) (m n) ω ≤ (F n ω : EReal) := by
    filter_upwards [heφ, heχ] with ω hφω hχω
    rw [hwm, show y * h ω + t n * (z * k ω - y * h ω) =
      (1 - t n) * (y * h ω) + t n * (z * k ω) by ring]
    exact utilityConjugate_add_le (sub_pos.2 (ht₁ n)).le (ht₀ n).le (by ring) hφω.le hχω.le
  have hfinm (n) : erealIntegral μ (V (w n) (m n)) < ⊤ :=
    (erealIntegral_mono (hVF n)).trans_lt
      ((erealIntegral_coe (hFi n)).trans_lt (EReal.coe_lt_top _))
  have hrep (n) := hCD.randomDual_rep hU (hm n)
    (hCD.bot_lt_randomDualUtilityValue hU one_pos (hw n) hu) (hfinm n)
  let L (ω : Ω) := Q z k ω - Q y h ω
  let S (n : ℕ) (ω : Ω) := (t n)⁻¹ * (Q (w n) (m n) ω - Q y h ω)
  let A (ω : Ω) := y * (X ω * h ω) - z * (X ω * k ω)
  let R (n : ℕ) (ω : Ω) := L ω - S n ω
  have hLi : Integrable L μ := hχ.sub hφ
  have hSi (n) : Integrable (S n) μ := ((hrep n).1.sub hφ).const_mul _
  have hR₀ (n) : 0 ≤ᵐ[μ] R n := by
    filter_upwards [hVF n, (hrep n).2.1] with ω h₁ h₂
    rw [h₂, EReal.coe_le_coe_iff] at h₁
    have h₃ : S n ω ≤ (t n)⁻¹ * (t n * L ω) :=
      mul_le_mul_of_nonneg_left (by dsimp [F, L] at *; linarith) (inv_pos.2 (ht₀ n)).le
    rw [inv_mul_cancel_left₀ (ht₀ n).ne'] at h₃
    exact sub_nonneg.2 h₃
  have hSb (n) : (y - z) * x ≤ ∫ ω, S n ω ∂μ := by
    have hs' := hs (w n) (hw n)
    change -(dual (w n)).toReal ≤ -(dual y).toReal + x * (w n - y) at hs'
    have hv : dual (w n) ≤ erealIntegral μ (V (w n) (m n)) := iInf₂_le (m n) (hm n)
    rw [← hCD.coe_toReal_randomDualUtilityValue hU one_pos (hw n) hu (hv.trans_lt (hfinm n)),
      (hrep n).2.2, EReal.coe_le_coe_iff] at hv
    rw [hopt, ← hCD.coe_toReal_randomDualUtilityValue hU one_pos hy hu hfin,
      EReal.coe_eq_coe_iff] at hφv
    have hd : w n - y = t n * (z - y) := by dsimp [w]; ring
    rw [hd] at hs'
    have hb : t n * ((y - z) * x) ≤ (∫ ω, Q (w n) (m n) ω ∂μ) - ∫ ω, Q y h ω ∂μ := by
      linarith
    dsimp [S]
    rw [integral_const_mul, integral_sub (hrep n).1 hφ]
    exact (le_inv_mul_iff₀ (ht₀ n)).2 hb
  have hRb (n) : (∫ ω, R n ω ∂μ) ≤ (∫ ω, L ω ∂μ) - (y - z) * x := by
    exact (integral_sub hLi (hSi n)).le.trans (sub_le_sub_left (hSb n) _)
  have hlim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ R n ω) atTop (𝓝 (L ω - A ω)) := by
    filter_upwards [hpos] with ω hposω
    have hd : HasDerivAt
        (fun s ↦ (utilityConjugate (U ω) (y * h ω + s * (z * k ω - y * h ω))).toReal)
        (A ω) 0 := by
      have harg : HasDerivAt (fun s : ℝ ↦ y * h ω + s * (z * k ω - y * h ω))
          (z * k ω - y * h ω) 0 := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (z * k ω - y * h ω)).const_add (y * h ω)
      have hderiv := ((hU.inada ω).hasDerivAt_utilityConjugate (mul_pos hy hposω)).comp_of_eq
        (x := 0) harg (by simp)
      convert hderiv using 1
      · rfl
      · unfold A
        ring
    have hslope := (hasDerivAt_iff_tendsto_slope_zero.1 hd).comp
      (tendsto_nhdsWithin_iff.2 ⟨ht, .of_forall fun n ↦ (ht₀ n).ne'⟩)
    refine (hslope.const_sub (L ω)).congr fun n ↦ ?_
    simp only [Function.comp_apply, add_zero, zero_add, zero_mul, smul_eq_mul, R, S, hwm]
  have hf := (integrable_and_integral_le_of_tendsto (fun n ↦ hLi.sub (hSi n))
    (integrable_zero _ _ _) hR₀ (.of_forall hRb) tendsto_const_nhds hlim).2
  have hAi : Integrable A μ := ((hXi h hh).const_mul y).sub ((hXi k hk).const_mul z)
  rw [integral_sub hLi hAi] at hf
  dsimp [A] at hf
  rw [integral_sub ((hXi h hh).const_mul y) ((hXi k hk).const_mul z),
    integral_const_mul, integral_const_mul] at hf
  linarith

variable [IsFiniteMeasure μ] (hu : ∀ s > 0, ⊥ < randomPrimalUtilityValue μ U C s)
  (hv : ∀ s > 0, randomDualUtilityValue μ U D s < ⊤)
include hu hv

omit [IsFiniteMeasure μ] in
private theorem realPrimal_le_add (hx : 0 < x) (hy : 0 < y) :
    realPrimal x ≤ realDual y + x * y := by
  change (primal x).toReal ≤ (dual y).toReal + x * y
  rw [← EReal.coe_le_coe_iff, EReal.coe_add,
    hCD.coe_toReal_randomPrimalUtilityValue hU hx (hu x hx) (hv 1 one_pos),
    hCD.coe_toReal_randomDualUtilityValue hU one_pos hy (hu 1 one_pos) (hv y hy)]
  exact hCD.randomPrimalUtilityValue_le_add hU hx hy

/-- At a supergradient of the negative dual value, every dual optimiser gives a positive
inverse-marginal primal optimiser that exhausts the budget. -/
theorem randomUtilityOptimisers_of_isSupergradient [NeZero μ] (hy : 0 < y)
    (hs : IsSupergradient negDual y x) (hh : h ∈ D) (hopt : erealIntegral μ (V y h) = dual y) :
    0 < x ∧ (∀ᵐ ω ∂μ, 0 < h ω) ∧
      ∃ g ∈ C, (∀ ω, x * g ω = X ω) ∧ (∀ᵐ ω ∂μ, deriv (U ω) (x * g ω) = y * h ω) ∧
        (∫ ω, x * g ω * (y * h ω) ∂μ) = x * y ∧
        erealIntegral μ (fun ω ↦ extendedUtility (U ω) (x * g ω)) = primal x ∧
        primal x = dual y + ((x * y : ℝ) : EReal) := by
  have hx : 0 < x := by
    have hz := hy.trans (lt_add_one y)
    have hlt := hCD.strictAntiOn_randomDualUtilityValue hU hu hv hy hz (lt_add_one y)
    have hs' := hs (y + 1) hz
    change -(dual (y + 1)).toReal ≤ -(dual y).toReal + x * (y + 1 - y) at hs'
    linarith
  obtain ⟨hpos, hcost⟩ := hCD.randomDual_pos_and_cost hU hy hx (hu 1 one_pos) (hv y hy) hs hh hopt
  let g (ω : Ω) := X ω / x
  have hg : g ∈ C := hCD.div_mem_left hx
    ⟨hU.aemeasurable_inverseMarginal ((hCD.right_subset hh).1.const_mul y)
      (hpos.mono fun ω hw ↦ mul_pos hy hw),
      hpos.mono fun ω hw ↦ ((hU.inada ω).inverseMarginal_pos (mul_pos hy hw)).le⟩ hcost
  have hX (ω : Ω) : x * g ω = X ω := mul_div_cancel₀ _ hx.ne'
  have hsaturates : (∫ ω, X ω * h ω ∂μ) = x := by
    refine (hcost h hh).2.antisymm (le_of_mul_le_mul_left ?_ hy)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let z := ε / x
    have hz : 0 < z := div_pos hε hx
    obtain ⟨k, hk, hkopt⟩ := hCD.exists_randomDualUtilityValue_eq hU hz hu (hv z hz)
    have hi := hCD.randomDual_inward_cost_le hU hy (hu 1 one_pos) (hv y hy) hs hh hopt hpos
      (fun k hk ↦ (hcost k hk).1) hz hk (hkopt.symm ▸ hv z hz)
    have h₀ : 0 ≤ z * ∫ ω, X ω * k ω ∂μ := mul_nonneg hz.le (integral_nonneg_of_ae (by
      filter_upwards [hpos, (hCD.right_subset hk).2] with ω hp hk₀
      exact mul_nonneg ((hU.inada ω).inverseMarginal_pos (mul_pos hy hp)).le hk₀))
    have hzx : z * x = ε := div_mul_cancel₀ _ hx.ne'
    rw [sub_mul, hzx] at hi
    linarith
  have hbudget : (∫ ω, x * g ω * (y * h ω) ∂μ) = x * y := by
    simp_rw [hX, show ∀ ω, X ω * (y * h ω) = y * (X ω * h ω) from fun ω ↦ by ring]
    rw [integral_const_mul, hsaturates, mul_comm]
  have he : ∀ᵐ ω ∂μ, extendedUtility (U ω) (x * g ω) =
      utilityConjugate (U ω) (y * h ω) + ((x * g ω * (y * h ω) : ℝ) : EReal) := by
    filter_upwards [hpos] with ω hω
    have hyh := mul_pos hy hω
    rw [hX, extendedUtility_of_pos _ ((hU.inada ω).inverseMarginal_pos hyh),
      (hU.inada ω).utilityConjugate_eq hyh, ← EReal.coe_add, sub_add_cancel]
  obtain ⟨hval, hprimal, _⟩ := (hCD.randomUtilityValues_eq_iff_budget_saturated hU hx hy hg hh
    (hu x hx) (hopt.symm ▸ hv y hy) he).1 hbudget
  refine ⟨hx, hpos, g, hg, hX, ?_, hbudget, hprimal, hval⟩
  filter_upwards [hpos] with ω hω
  rw [hX]
  exact (hU.inada ω).deriv_inverseMarginal (mul_pos hy hω)

private theorem randomPrimal_supergradient_pos [NeZero μ] (hx : 0 < x)
    (hs : IsSupergradient realPrimal x y) : 0 < y := by
  have hz := hx.trans (lt_add_one x)
  have hlt := hCD.strictMonoOn_randomPrimalUtilityValue hU hu hv hx hz (lt_add_one x)
  have hs' := hs (x + 1) hz
  linarith

omit hU hu hv [IsFiniteMeasure μ] in
private theorem randomUtilityValues_zero_measure (hμ : μ = 0) (s : ℝ) :
    primal s = 0 ∧ dual s = 0 := by
  have h₀ (f : Ω → EReal) : erealIntegral (0 : Measure Ω) f = 0 := by simp [erealIntegral]
  obtain ⟨h, hh, _⟩ := hCD.exists_pos
  constructor
  · unfold randomPrimalUtilityValue
    simp only [hμ, h₀]
    exact (iSup₂_le fun _ _ ↦ le_rfl).antisymm (le_iSup₂_of_le 1 hCD.one_mem le_rfl)
  · unfold randomDualUtilityValue
    simp only [hμ, h₀]
    exact (iInf₂_le h hh).antisymm (le_iInf₂ fun _ _ ↦ le_rfl)

/-- The finite random dual value is the conjugate of the actual extended-real primal value. -/
theorem randomDualUtilityValue_eq_iSup (hy : 0 < y) :
    dual y = ⨆ s ∈ Ioi (0 : ℝ), (primal s - ((s * y : ℝ) : EReal)) := by
  refine le_antisymm ?_ (iSup₂_le fun s hs ↦ ?_)
  · by_cases hμ : μ = 0
    · rw [(hCD.randomUtilityValues_zero_measure hμ y).2]
      by_contra! hlt
      obtain ⟨r, hr, hr₀⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
      have hr₀' : r < 0 := EReal.coe_lt_coe_iff.1 hr₀
      let s := -r / y
      have hs : 0 < s := div_pos (neg_pos.2 hr₀') hy
      have hsy : s * y = -r := div_mul_cancel₀ _ hy.ne'
      exact hr.not_ge (le_iSup₂_of_le s (show s ∈ Ioi (0 : ℝ) from hs) (by
        rw [(hCD.randomUtilityValues_zero_measure hμ s).1, hsy, ← EReal.coe_zero, ← EReal.coe_sub]
        simp))
    · let : NeZero μ := ⟨hμ⟩
      obtain ⟨s, hs⟩ := exists_isSupergradient (hCD.convexOn_randomDualUtilityValue hU hu hv).neg hy
      obtain ⟨h, hh, hopt⟩ := hCD.exists_randomDualUtilityValue_eq hU hy hu (hv y hy)
      obtain ⟨hs₀, _, _, _, _, _, _, _, hval⟩ :=
        hCD.randomUtilityOptimisers_of_isSupergradient hU hu hv hy hs hh hopt
      refine le_iSup₂_of_le s (show s ∈ Ioi (0 : ℝ) from hs₀) ?_
      exact (EReal.le_sub_iff_add_le
        (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))).2 hval.ge
  · exact (EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))).2
      (hCD.randomPrimalUtilityValue_le_add hU hs hy)

private theorem randomPrimal_contact (hx : 0 < x) (hy : 0 < y)
    (hs : IsSupergradient realPrimal x y) :
    primal x = dual y + ((x * y : ℝ) : EReal) := by
  refine (hCD.randomPrimalUtilityValue_le_add hU hx hy).antisymm ?_
  apply (EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))).1
  rw [hCD.randomDualUtilityValue_eq_iSup hU hu hv hy]
  refine iSup₂_le fun s hs₀ ↦ ?_
  have hs₀' : 0 < s := hs₀
  rw [← hCD.coe_toReal_randomPrimalUtilityValue hU hs₀' (hu s hs₀') (hv 1 one_pos),
    ← hCD.coe_toReal_randomPrimalUtilityValue hU hx (hu x hx) (hv 1 one_pos),
    ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff]
  have hsupport := hs s hs₀'
  change (primal s).toReal ≤ (primal x).toReal + y * (s - x) at hsupport
  linarith

/-- The finite random primal value is the conjugate of the actual extended-real dual value. -/
theorem randomPrimalUtilityValue_eq_iInf (hx : 0 < x) :
    primal x = ⨅ s ∈ Ioi (0 : ℝ), (dual s + ((x * s : ℝ) : EReal)) := by
  refine le_antisymm (le_iInf₂ fun s hs ↦ hCD.randomPrimalUtilityValue_le_add hU hx hs) ?_
  by_cases hμ : μ = 0
  · rw [(hCD.randomUtilityValues_zero_measure hμ x).1]
    by_contra! hlt
    obtain ⟨r, hr₀, hr⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
    have hr₀' : 0 < r := EReal.coe_lt_coe_iff.1 hr₀
    let s := r / x
    have hs : 0 < s := div_pos hr₀' hx
    have hxs : x * s = r := mul_div_cancel₀ _ hx.ne'
    exact hr.not_ge (iInf₂_le_of_le s (show s ∈ Ioi (0 : ℝ) from hs) (by
      rw [(hCD.randomUtilityValues_zero_measure hμ s).2, hxs, zero_add]))
  · let : NeZero μ := ⟨hμ⟩
    obtain ⟨s, hs⟩ := exists_isSupergradient (hCD.concaveOn_randomPrimalUtilityValue hU hu hv) hx
    have hs₀ := hCD.randomPrimal_supergradient_pos hU hu hv hx hs
    exact iInf₂_le_of_le s (show s ∈ Ioi (0 : ℝ) from hs₀)
      (hCD.randomPrimal_contact hU hu hv hx hs₀ hs).ge

/-- The dual value is also the pointwise utility conjugate of the real primal value. -/
theorem randomDualUtilityValue_eq_utilityConjugate (hy : 0 < y) :
    dual y = utilityConjugate realPrimal y := by
  rw [hCD.randomDualUtilityValue_eq_iSup hU hu hv hy]
  refine iSup_congr fun s ↦ iSup_congr fun hs ↦ ?_
  rw [EReal.coe_sub, hCD.coe_toReal_randomPrimalUtilityValue hU hs (hu s hs) (hv 1 one_pos)]

omit [IsFiniteMeasure μ] in
private theorem randomUtility_contact_iff (hx : 0 < x) (hy : 0 < y) :
    realPrimal x = realDual y + x * y ↔ primal x = dual y + ((x * y : ℝ) : EReal) := by
  change (primal x).toReal = (dual y).toReal + x * y ↔ _
  rw [← EReal.coe_eq_coe_iff, EReal.coe_add,
    hCD.coe_toReal_randomPrimalUtilityValue hU hx (hu x hx) (hv 1 one_pos),
    hCD.coe_toReal_randomDualUtilityValue hU one_pos hy (hu 1 one_pos) (hv y hy)]

private theorem randomPrimal_supergradient_unique [NeZero μ] (hx : 0 < x) {p q : ℝ}
    (hp : IsSupergradient realPrimal x p) (hq : IsSupergradient realPrimal x q) : p = q := by
  by_contra hne
  have hp₀ := hCD.randomPrimal_supergradient_pos hU hu hv hx hp
  have hq₀ := hCD.randomPrimal_supergradient_pos hU hu hv hx hq
  have hcp := (hCD.randomUtility_contact_iff hU hu hv hx hp₀).2
    (hCD.randomPrimal_contact hU hu hv hx hp₀ hp)
  have hcq := (hCD.randomUtility_contact_iff hU hu hv hx hq₀).2
    (hCD.randomPrimal_contact hU hu hv hx hq₀ hq)
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  let r := (1 / 2 : ℝ) * p + (1 / 2 : ℝ) * q
  have hr : 0 < r := add_pos (mul_pos hhalf hp₀) (mul_pos hhalf hq₀)
  have hstrict := (hCD.strictConvexOn_randomDualUtilityValue hU hu hv).2 hp₀ hq₀ hne
    hhalf hhalf (by norm_num)
  have hw := hCD.realPrimal_le_add hU hu hv hx hr
  change (primal x).toReal ≤ (dual r).toReal + x * r at hw
  simp only [smul_eq_mul] at hstrict
  change (dual r).toReal < (1 / 2 : ℝ) * (dual p).toReal + (1 / 2 : ℝ) * (dual q).toReal at hstrict
  change (primal x).toReal = (dual p).toReal + x * p at hcp
  change (primal x).toReal = (dual q).toReal + x * q at hcq
  dsimp [r] at hw hstrict
  linarith

private theorem differentiableAt_randomPrimalUtilityValue [NeZero μ] (hx : 0 < x) :
    DifferentiableAt ℝ realPrimal x :=
  differentiableAt_of_forall_isSupergradient_eq (hCD.concaveOn_randomPrimalUtilityValue hU hu hv) hx
    (fun _ _ ↦ hCD.randomPrimal_supergradient_unique hU hu hv hx)

private theorem surjOn_deriv_randomPrimalUtilityValue [NeZero μ] :
    SurjOn (deriv realPrimal) (Ioi 0) (Ioi 0) := by
  intro y hy
  obtain ⟨x, hs⟩ := exists_isSupergradient (hCD.convexOn_randomDualUtilityValue hU hu hv).neg hy
  obtain ⟨h, hh, hopt⟩ := hCD.exists_randomDualUtilityValue_eq hU hy hu (hv y hy)
  obtain ⟨hx, _, _, _, _, _, _, _, hval⟩ :=
    hCD.randomUtilityOptimisers_of_isSupergradient hU hu hv hy hs hh hopt
  have hc := (hCD.randomUtility_contact_iff hU hu hv hx hy).2 hval
  have hp : IsSupergradient realPrimal x y := by
    intro s hs₀
    have hw := hCD.realPrimal_le_add hU hu hv hs₀ hy
    change (primal s).toReal ≤ (dual y).toReal + s * y at hw
    change (primal x).toReal = (dual y).toReal + x * y at hc
    change (primal s).toReal ≤ (primal x).toReal + y * (s - x)
    linarith
  exact ⟨x, hx, hCD.randomPrimal_supergradient_unique hU hu hv hx
    (isSupergradient_deriv (hCD.concaveOn_randomPrimalUtilityValue hU hu hv) hx
      (hCD.differentiableAt_randomPrimalUtilityValue hU hu hv hx)) hp⟩

/-- The real primal value on a nonzero finite measure satisfies the Inada conditions. -/
theorem isInadaUtility_randomPrimalUtilityValue [NeZero μ] : IsInadaUtility realPrimal := by
  have hd (x : ℝ) (hx : 0 < x) := hCD.differentiableAt_randomPrimalUtilityValue hU hu hv hx
  have hc := hCD.concaveOn_randomPrimalUtilityValue hU hu hv
  have ha := hc.antitoneOn_deriv (fun x hx ↦ hd x hx)
  have hp (x : ℝ) (hx : 0 < x) : 0 < deriv realPrimal x :=
    hCD.randomPrimal_supergradient_pos hU hu hv hx (isSupergradient_deriv hc hx (hd x hx))
  have hsurj := hCD.surjOn_deriv_randomPrimalUtilityValue hU hu hv
  refine ⟨hCD.strictConcaveOn_randomPrimalUtilityValue hU hu hv, hd, ?_, ?_⟩
  · refine Filter.tendsto_atTop.2 fun b ↦ ?_
    obtain ⟨x, hx, he⟩ := hsurj
      (show max b 1 ∈ Ioi (0 : ℝ) from one_pos.trans_le (le_max_right _ _))
    filter_upwards [Ioo_mem_nhdsGT hx] with z hz
    exact (le_max_left b 1).trans (he.symm.le.trans (ha hz.1 hx hz.2.le))
  · refine tendsto_order.2 ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
      exact hb.trans (hp z hz)
    · obtain ⟨x, hx, he⟩ := hsurj (show b / 2 ∈ Ioi (0 : ℝ) from half_pos hb)
      filter_upwards [eventually_ge_atTop x] with z hz
      exact ((ha hx (hx.trans_le hz) hz).trans_eq he).trans_lt (half_lt_self hb)

/-- The real primal value is continuously differentiable on positive capital. -/
theorem contDiffOn_randomPrimalUtilityValue [NeZero μ] : ContDiffOn ℝ 1 realPrimal (Ioi 0) :=
  (hCD.isInadaUtility_randomPrimalUtilityValue hU hu hv).contDiffOn

/-- The real dual value is continuously differentiable on positive prices. -/
theorem contDiffOn_randomDualUtilityValue [NeZero μ] : ContDiffOn ℝ 1 realDual (Ioi 0) := by
  refine (hCD.isInadaUtility_randomPrimalUtilityValue hU hu hv).contDiffOn_utilityConjugate.congr
    fun s hs ↦ ?_
  exact congrArg EReal.toReal (hCD.randomDualUtilityValue_eq_utilityConjugate hU hu hv hs)

/-- The marginal dual value is minus the primal capital associated with its positive price. -/
theorem hasDerivAt_randomDualUtilityValue [NeZero μ] (hy : 0 < y) :
    HasDerivAt realDual (-inverseMarginal realPrimal y) y := by
  have hd := (hCD.isInadaUtility_randomPrimalUtilityValue hU hu hv).hasDerivAt_utilityConjugate hy
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hy] with s hs
  exact congrArg EReal.toReal (hCD.randomDualUtilityValue_eq_utilityConjugate hU hu hv hs)

/-- The dual derivative tends to `-∞` as the price decreases to zero. -/
theorem tendsto_deriv_randomDualUtilityValue_zero [NeZero μ] :
    Tendsto (deriv realDual) (𝓝[>] 0) atBot := by
  refine (tendsto_neg_atTop_atBot.comp
    (hCD.isInadaUtility_randomPrimalUtilityValue hU hu hv).tendsto_inverseMarginal_zero).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (hCD.hasDerivAt_randomDualUtilityValue hU hu hv hs).deriv.symm

/-- The dual derivative tends to zero as the price increases to infinity. -/
theorem tendsto_deriv_randomDualUtilityValue_atTop [NeZero μ] :
    Tendsto (deriv realDual) atTop (𝓝 0) := by
  have hi := (hCD.isInadaUtility_randomPrimalUtilityValue hU hu hv).tendsto_inverseMarginal_atTop
  have ht := (hi.mono_right nhdsWithin_le_nhds).neg
  rw [neg_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  exact (hCD.hasDerivAt_randomDualUtilityValue hU hu hv hs).deriv.symm

/-- At capital `x > 0` and its marginal value `y`, the actual optimal rates are unique almost
everywhere and satisfy the marginal identity and budget equality. -/
theorem exists_randomUtilityOptimisers [NeZero μ] (hx : 0 < x) :
    let y := deriv realPrimal x
    ∃ h ∈ D, (∀ᵐ ω ∂μ, 0 < h ω) ∧ erealIntegral μ (V y h) = dual y ∧
      (∀ k ∈ D, erealIntegral μ (V y k) = dual y → k =ᵐ[μ] h) ∧
      ∃ g ∈ C, (∀ᵐ ω ∂μ, 0 < x * g ω ∧ deriv (U ω) (x * g ω) = y * h ω) ∧
        (∫ ω, x * g ω * (y * h ω) ∂μ) = x * y ∧
        erealIntegral μ (fun ω ↦ extendedUtility (U ω) (x * g ω)) = primal x ∧
        (∀ f ∈ C, erealIntegral μ (fun ω ↦ extendedUtility (U ω) (x * f ω)) = primal x →
          f =ᵐ[μ] g) := by
  let y := deriv realPrimal x
  change ∃ h ∈ D, _
  have hy : 0 < y := (hCD.isInadaUtility_randomPrimalUtilityValue hU hu hv).deriv_pos hx
  have hs := isSupergradient_deriv (hCD.concaveOn_randomPrimalUtilityValue hU hu hv) hx
    (hCD.differentiableAt_randomPrimalUtilityValue hU hu hv hx)
  have hc := (hCD.randomUtility_contact_iff hU hu hv hx hy).2
    (hCD.randomPrimal_contact hU hu hv hx hy hs)
  have hd : IsSupergradient negDual y x := by
    intro s hs
    have hw := hCD.realPrimal_le_add hU hu hv hx hs
    change (primal x).toReal ≤ (dual s).toReal + x * s at hw
    change (primal x).toReal = (dual y).toReal + x * y at hc
    change -(dual s).toReal ≤ -(dual y).toReal + x * (s - y)
    linarith
  obtain ⟨h, hh, hopt⟩ := hCD.exists_randomDualUtilityValue_eq hU hy hu (hv y hy)
  obtain ⟨_, hp, g, hg, hX, hm, hbudget, hoptg, _⟩ :=
    hCD.randomUtilityOptimisers_of_isSupergradient hU hu hv hy hd hh hopt
  refine ⟨h, hh, hp, hopt, fun k hk hkopt ↦ hCD.randomDualOptimiser_ae_eq hU hy
    (hCD.bot_lt_randomDualUtilityValue hU hx hy (hu x hx)) (hv y hy) hk hh hkopt hopt,
    g, hg, ?_, hbudget, hoptg, fun f hf hfopt ↦ ?_⟩
  · filter_upwards [hp, hm] with ω hpω hmω
    exact ⟨(hX ω).symm ▸ (hU.inada ω).inverseMarginal_pos (mul_pos hy hpω), hmω⟩
  · have hfinite : primal x < ⊤ := by
      rw [← hCD.coe_toReal_randomPrimalUtilityValue hU hx (hu x hx) (hv 1 one_pos)]
      exact EReal.coe_lt_top _
    exact hCD.randomPrimalOptimiser_ae_eq hU hx (hu x hx) hfinite hf hg hfopt hoptg

end IsUtilityDualPair

end MathFinLib
