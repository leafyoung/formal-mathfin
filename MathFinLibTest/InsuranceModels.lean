/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, Yang Ye
-/
module

public import MathFinLib

/-!
# The insurance models hold together

* `IsMackRow`, the chain-ladder assumption of Mack: claims that are a product of independent
  positive development factors, here `3/2` or `1` with equal probability.
* `IsMackTriangle` and `IsMackVarianceRow`, Mack's model of a whole triangle with its variance
  assumption: independent accident years whose claims double each year up to a fair shock of one
  square root.
* `IsLatentModel`, the mixture of Bühlmann's credibility theorem: two kinds of risk, with claim
  probabilities `1/4` and `3/4`.
-/

@[expose] public section

open MathFinLib MeasureTheory ProbabilityTheory Finset
open scoped NNReal

namespace MathFinLibTest.InsuranceModels

/-- Cumulative claims of one accident year: `100` times independent development factors. -/
noncomputable def claims (j : ℕ) (ω : ℕ → Bool) : ℝ :=
  100 * ∏ k ∈ range j, if ω k then (3 / 2 : ℝ) else 1

lemma pathAdaptedAt_claims (j : ℕ) : PathAdaptedAt j (claims j) := fun ω ω' h ↦ by
  unfold claims
  congr 1
  exact prod_congr rfl fun k hk ↦ by rw [h k (mem_range.1 hk)]

lemma half_le_one : (1 / 2 : ℝ≥0) ≤ 1 := by norm_num

/-- Mack's assumption with development factor `5/4` in each year. -/
example : IsMackRow (coinFlipMeasure (1 / 2) half_le_one) flipFiltration claims
    (fun _ ↦ 5 / 4) where
  adapted j := stronglyMeasurable_flipFiltration_iff.2 (pathAdaptedAt_claims j)
  integrable j := (pathAdaptedAt_claims j).integrable _
  condExp_succ j := by
    refine (condExp_flipFiltration_succ half_le_one (pathAdaptedAt_claims (j + 1))).trans
      (.of_forall fun ω ↦ ?_)
    have h (b : Bool) : claims (j + 1) (Function.update ω j b)
        = claims j ω * (if b then (3 / 2 : ℝ) else 1) := by
      have hpast : claims j (Function.update ω j b) = claims j ω :=
        pathAdaptedAt_claims j _ _ fun i hi ↦ Function.update_of_ne hi.ne _ _
      rw [← hpast]
      simp [claims, prod_range_succ, mul_assoc]
    simp only [h, ↓reduceIte, Bool.false_eq_true]
    push_cast
    ring

/-- Claims with a variance proportional to their size: each year they double, and move up or down
by their square root with equal probability. -/
noncomputable def shocked : ℕ → (ℕ → Bool) → ℝ
  | 0, _ => 1
  | j + 1, ω => 2 * shocked j ω + (if ω j then 1 else -1) * √(shocked j ω)

private lemma one_le_shocked (j : ℕ) (ω : ℕ → Bool) : 1 ≤ shocked j ω := by
  induction j with
  | zero => simp [shocked]
  | succ j ih =>
    have h1 : √(shocked j ω) ≤ shocked j ω := by
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith
    have h2 := Real.sqrt_nonneg (shocked j ω)
    simp only [shocked]
    split_ifs <;> linarith

private lemma pathAdaptedAt_shocked (j : ℕ) : PathAdaptedAt j (shocked j) := by
  induction j with
  | zero => exact fun _ _ _ ↦ rfl
  | succ j ih =>
    intro ω ω' h
    simp only [shocked, ih ω ω' fun i hi ↦ h i (by omega), h j j.lt_succ_self]

private lemma shocked_update (j : ℕ) (ω : ℕ → Bool) (b : Bool) :
    shocked (j + 1) (Function.update ω j b)
      = 2 * shocked j ω + (if b then 1 else -1) * √(shocked j ω) := by
  have h : shocked j (Function.update ω j b) = shocked j ω :=
    pathAdaptedAt_shocked j _ _ fun i hi ↦ Function.update_of_ne hi.ne _ _
  simp only [shocked, h, Function.update_self]

/-- The conditional expectation of a pulled-back variable given the pulled-back information. -/
private lemma condExp_comp_measurePreserving {Ω Ω' : Type*} {m' mΩ' : MeasurableSpace Ω'}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P]
    [IsProbabilityMeasure P'] {g : Ω → Ω'} (hg : MeasurePreserving g P P') (hm : m' ≤ mΩ')
    {X : Ω' → ℝ} (hX : Integrable X P') :
    P[X ∘ g | m'.comap g] =ᵐ[P] P'[X | m'] ∘ g := by
  have hle : m'.comap g ≤ mΩ := (MeasurableSpace.comap_mono hm).trans hg.measurable.comap_le
  refine (ae_eq_condExp_of_forall_setIntegral_eq hle (hg.integrable_comp_of_integrable hX)
    (fun _ _ _ ↦ (hg.integrable_comp_of_integrable integrable_condExp).integrableOn)
    (fun s hs _ ↦ ?_) (stronglyMeasurable_condExp.comp_measurable
      (comap_measurable g)).aestronglyMeasurable).symm
  obtain ⟨t, ht, rfl⟩ := hs
  have h (Y : Ω' → ℝ) (hY : Integrable Y P') :
      ∫ ω in g ⁻¹' t, (Y ∘ g) ω ∂P = ∫ ω in t, Y ω ∂P' := by
    rw [← hg.map_eq, setIntegral_map (hm t ht) (hg.map_eq ▸ hY.aestronglyMeasurable)
      hg.measurable.aemeasurable]
    rfl
  rw [h _ integrable_condExp, h _ hX, setIntegral_condExp hm hX ht]

/-- Independent sequences of fair coin flips, one per accident year. -/
noncomputable abbrev flipsMeasure : Measure (ℕ → ℕ → Bool) :=
  Measure.infinitePi fun _ ↦ coinFlipMeasure (1 / 2) half_le_one

/-- The information of accident year `i`: its own flips. -/
def yearFiltration (i : ℕ) : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ℕ → Bool)) where
  seq j := (flipFiltration j).comap fun ω ↦ ω i
  mono' _ _ h := MeasurableSpace.comap_mono (flipFiltration.mono h)
  le' j := (MeasurableSpace.comap_mono (flipFiltration.le j)).trans
    (measurable_pi_apply i).comap_le

private lemma measurePreserving_year (i : ℕ) :
    MeasurePreserving (fun ω : ℕ → ℕ → Bool ↦ ω i) flipsMeasure
      (coinFlipMeasure (1 / 2) half_le_one) :=
  measurePreserving_eval_infinitePi _ i

/-- The claims of accident year `i` at development year `j`. -/
noncomputable def shockedTriangle (i j : ℕ) (ω : ℕ → ℕ → Bool) : ℝ := shocked j (ω i)

private lemma memLp_shocked (j : ℕ) : MemLp (shocked j) 2 (coinFlipMeasure (1 / 2) half_le_one) :=
  (memLp_two_iff_integrable_sq ((pathAdaptedAt_shocked j).integrable _).aestronglyMeasurable).2
    (PathAdaptedAt.integrable (fun ω ω' h ↦ by rw [pathAdaptedAt_shocked j ω ω' h]) _)

/-- Mack's model with its variance assumption, for one accident year: factor `2` and variance
parameter `1`. -/
lemma isMackVarianceRow_shocked (i : ℕ) :
    IsMackVarianceRow flipsMeasure (yearFiltration i) (shockedTriangle i) (fun _ ↦ 2)
      (fun _ ↦ 1) := by
  have hcond (j : ℕ) : flipsMeasure[shockedTriangle i (j + 1) | yearFiltration i j]
      =ᵐ[flipsMeasure] fun ω ↦ 2 * shockedTriangle i j ω := by
    refine (condExp_comp_measurePreserving (measurePreserving_year i) (flipFiltration.le j)
      ((pathAdaptedAt_shocked (j + 1)).integrable _)).trans ?_
    filter_upwards [(measurePreserving_year i).quasiMeasurePreserving.ae
      (condExp_flipFiltration_succ half_le_one (pathAdaptedAt_shocked (j + 1)))] with ω h1
    rw [Function.comp_apply, h1, shocked_update, shocked_update]
    simp only [shockedTriangle, ↓reduceIte, Bool.false_eq_true]
    push_cast
    ring
  refine
    { adapted := fun j ↦ (stronglyMeasurable_flipFiltration_iff.2
        (pathAdaptedAt_shocked j)).comp_measurable (comap_measurable _)
      integrable := fun j ↦ (measurePreserving_year i).integrable_comp_of_integrable
        ((pathAdaptedAt_shocked j).integrable _)
      condExp_succ := hcond
      memLp := fun j ↦ (memLp_shocked j).comp_measurePreserving (measurePreserving_year i)
      condVar_succ := fun j ↦ ?_ }
  have hq : PathAdaptedAt (j + 1) fun ω ↦ (shocked (j + 1) ω - 2 * shocked j ω) ^ 2 :=
    fun ω ω' h ↦ by
      simp only [pathAdaptedAt_shocked (j + 1) ω ω' h,
        pathAdaptedAt_shocked j ω ω' fun i hi ↦ h i (by omega)]
  refine (condExp_congr_ae ?_).trans ((condExp_comp_measurePreserving (measurePreserving_year i)
    (flipFiltration.le j) (hq.integrable _)).trans ?_)
  · filter_upwards [hcond j] with ω h1
    simp only [Pi.pow_apply, Pi.sub_apply, h1, Function.comp_apply, shockedTriangle]
  · filter_upwards [(measurePreserving_year i).quasiMeasurePreserving.ae
      (condExp_flipFiltration_succ half_le_one hq)] with ω h1
    have hpast (b : Bool) : shocked j (Function.update (ω i) j b) = shocked j (ω i) :=
      pathAdaptedAt_shocked j _ _ fun i hi ↦ Function.update_of_ne hi.ne _ _
    rw [Function.comp_apply, h1, shocked_update, shocked_update, hpast, hpast]
    simp only [shockedTriangle, ↓reduceIte, Bool.false_eq_true]
    have h2 := Real.sq_sqrt (zero_le_one.trans (one_le_shocked j (ω i)))
    push_cast
    linear_combination h2

/-- Mack's model of the whole triangle: the accident years are independent and the claims
positive. -/
lemma isMackTriangle_shocked :
    IsMackTriangle flipsMeasure yearFiltration shockedTriangle (fun _ ↦ 2) where
  row i := (isMackVarianceRow_shocked i).toIsMackRow
  indep := iIndep_of_iIndep_of_le (iIndepFun_infinitePi (X := fun _ ω ↦ ω) fun _ ↦
    measurable_id).iIndep fun _ ↦ iSup_le fun j ↦ MeasurableSpace.comap_mono (flipFiltration.le j)
  pos i j := .of_forall fun ω ↦ zero_lt_one.trans_le (one_le_shocked j (ω i))

/-- The mean squared error of the total reserve holds in this triangle. -/
example (n : ℕ) := isMackTriangle_shocked.condLExp_sum_chainComplete_sub_sq (n := n)
  isMackVarianceRow_shocked (range (n + 1)) fun _ hi ↦ Nat.lt_succ_iff.1 (mem_range.1 hi)

/-- Two kinds of risk, equally likely, with claim probabilities `1/4` and `3/4`. -/
example : IsLatentModel (fun _ : Bool ↦ (1 / 2 : ℝ))
    (fun θ ξ : Bool ↦ if ξ = θ then (3 / 4 : ℝ) else 1 / 4) where
  p_nonneg _ := by norm_num
  p_sum := by norm_num [Fintype.sum_bool]
  w_nonneg θ ξ := by split_ifs <;> norm_num
  w_sum θ := by cases θ <;> norm_num [Fintype.sum_bool]

end MathFinLibTest.InsuranceModels
