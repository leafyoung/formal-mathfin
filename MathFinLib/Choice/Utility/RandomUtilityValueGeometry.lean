/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Choice.Utility.RandomUtilityPrimalOptimisers

/-!
# Geometry of random Inada value functions

Under the two finiteness conditions, the random primal and dual values are real at positive
capital and price. Convex combinations of optimal rates give the corresponding Jensen
inequalities. On a nonzero finite reference measure, the primal value is strictly increasing and
the dual value strictly decreasing: an increase in capital or price allows an increment in the
actual rate using, respectively, the unit primal rate or a positive element of the dual set.
Thus actual optimisers at different multipliers cannot agree almost everywhere, and strict
pointwise curvature gives strict curvature of the value functions, without value conjugacy.

## Main results

* `IsUtilityDualPair.coe_toReal_randomPrimalUtilityValue`,
  `IsUtilityDualPair.coe_toReal_randomDualUtilityValue`: the extended-real values are finite.
* `IsUtilityDualPair.concaveOn_randomPrimalUtilityValue`,
  `IsUtilityDualPair.convexOn_randomDualUtilityValue`: curvature of the real values.
* `IsUtilityDualPair.strictConcaveOn_randomPrimalUtilityValue`,
  `IsUtilityDualPair.strictConvexOn_randomDualUtilityValue`: strict curvature on a nonzero measure.

## References

* [O. Mostovyi, *Necessary and sufficient conditions in the problem of optimal investment with
  intermediate consumption*][Mostovyi2015IntermediateConsumption], Theorem 3.2.

## Tags

random utility, value function, strict concavity, strict convexity, optimal consumption, MSC 91G10
-/

@[expose] public section

namespace MathFinLib

open Filter MeasureTheory Set

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {U : Ω → ℝ → ℝ}
  {C D : Set (Ω → ℝ)}

private theorem erealIntegral_lt_of_ae_le_of_not_ae_eq {f g : Ω → EReal}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) (hf₀ : ⊥ < erealIntegral μ f)
    (hg₁ : erealIntegral μ g < ⊤) (hle : f ≤ᵐ[μ] g) (hne : ¬ f =ᵐ[μ] g) :
    erealIntegral μ f < erealIntegral μ g := by
  have hm := erealIntegral_mono hle
  refine lt_of_le_of_ne hm fun he ↦ hne ?_
  obtain ⟨φ, hφ, heφ⟩ := exists_integrable_of_erealIntegral hf hf₀.ne' (hm.trans_lt hg₁).ne
  obtain ⟨ψ, hψ, heψ⟩ := exists_integrable_of_erealIntegral hg (hf₀.trans_le hm).ne' hg₁.ne
  have hcomp : φ ≤ᵐ[μ] ψ := by
    filter_upwards [hle, heφ, heψ] with ω hw h₁ h₂
    rwa [h₁, h₂, EReal.coe_le_coe_iff] at hw
  have hmean : (∫ ω, φ ω ∂μ) = ∫ ω, ψ ω ∂μ := by
    rwa [erealIntegral_congr heφ, erealIntegral_congr heψ, erealIntegral_coe hφ,
      erealIntegral_coe hψ, EReal.coe_eq_coe_iff] at he
  exact heφ.trans (((integral_eq_iff_of_ae_le hφ hψ hcomp).1 hmean).fun_comp
    ((↑) : ℝ → EReal) |>.trans heψ.symm)

private theorem extendedUtility_strictMonoOn {u : ℝ → ℝ} (hu : IsInadaUtility u) :
    StrictMonoOn (extendedUtility u) (Ici 0) := by
  intro s hs t ht hst
  let m := (s + t) / 2
  have hm : 0 < m := by dsimp [m]; linarith only [show 0 ≤ s from hs, hst]
  have hsm : s ≤ m := by dsimp [m]; linarith only [hst]
  have hmt : m < t := by dsimp [m]; linarith only [hst]
  refine ((monotone_extendedUtility hu.strictMonoOn.monotoneOn) hsm).trans_lt ?_
  rw [extendedUtility_of_pos _ hm, extendedUtility_of_pos _ (hm.trans hmt), EReal.coe_lt_coe_iff]
  exact hu.strictMonoOn hm (hm.trans hmt) hmt

/-- Move both endpoints halfway towards the mixture before applying strict concavity on `(0,∞)`.
This allows one original endpoint to be zero. -/
private theorem lt_extendedUtility_mix {u : ℝ → ℝ} (hu : IsInadaUtility u)
    {s t a b p q : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s ≠ t) (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) (hp : (p : EReal) ≤ extendedUtility u s)
    (hq : (q : EReal) ≤ extendedUtility u t) :
    ((a * p + b * q : ℝ) : EReal) < extendedUtility u (a * s + b * t) := by
  let m := a * s + b * t
  have hm : 0 < m := by
    rcases hs.eq_or_lt with he | h
    · exact (mul_pos hb (lt_of_le_of_ne ht (he.trans_ne hst))).trans_le
        (le_add_of_nonneg_left (mul_nonneg ha.le hs))
    · exact (mul_pos ha h).trans_le (le_add_of_nonneg_right (mul_nonneg hb.le ht))
  let s' := (1 / 2 : ℝ) * s + (1 / 2 : ℝ) * m
  let t' := (1 / 2 : ℝ) * t + (1 / 2 : ℝ) * m
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hs' : 0 < s' := add_pos_of_nonneg_of_pos (mul_nonneg hhalf.le hs) (mul_pos hhalf hm)
  have ht' : 0 < t' := add_pos_of_nonneg_of_pos (mul_nonneg hhalf.le ht) (mul_pos hhalf hm)
  have hst' : s' ≠ t' := by intro h; apply hst; dsimp [s', t'] at h; linarith
  have hmix : a * s' + b * t' = m := by
    dsimp only [s', t']
    calc
      _ = (a * s + b * t) / 2 + (a + b) * m / 2 := by ring
      _ = m := by rw [hab, one_mul]; change m / 2 + m / 2 = m; ring
  have hu_m := (extendedUtility_of_pos u hm).ge
  have hsU := hu.le_extendedUtility_add hs hm.le hhalf hhalf (by norm_num) hp hu_m
  have htU := hu.le_extendedUtility_add ht hm.le hhalf hhalf (by norm_num) hq hu_m
  change ((1 / 2 * p + 1 / 2 * u m : ℝ) : EReal) ≤ extendedUtility u s' at hsU
  change ((1 / 2 * q + 1 / 2 * u m : ℝ) : EReal) ≤ extendedUtility u t' at htU
  rw [extendedUtility_of_pos _ hs', EReal.coe_le_coe_iff] at hsU
  rw [extendedUtility_of_pos _ ht', EReal.coe_le_coe_iff] at htU
  have hl := add_le_add (mul_le_mul_of_nonneg_left hsU ha.le) (mul_le_mul_of_nonneg_left htU hb.le)
  have he : a * (1 / 2 * p + 1 / 2 * u m) + b * (1 / 2 * q + 1 / 2 * u m) =
      (a * p + b * q + u m) / 2 := by linear_combination u m / 2 * hab
  rw [he] at hl
  have hstrict := hu.strictConcaveOn.2 hs' ht' hst' ha hb hab
  simp only [smul_eq_mul, hmix] at hstrict
  rw [extendedUtility_of_pos _ hm, EReal.coe_lt_coe_iff]
  linarith

namespace IsUtilityDualPair

variable (hCD : IsUtilityDualPair μ C D) (hU : IsRandomInadaUtility U)
include hCD hU

/-- Under the finiteness hypotheses, the primal value at positive capital is real. -/
theorem coe_toReal_randomPrimalUtilityValue {x : ℝ} (hx : 0 < x)
    (hu : ⊥ < randomPrimalUtilityValue μ U C x) (hv : randomDualUtilityValue μ U D 1 < ⊤) :
    ((randomPrimalUtilityValue μ U C x).toReal : EReal) = randomPrimalUtilityValue μ U C x := by
  refine EReal.coe_toReal (ne_top_of_le_ne_top ?_
    (hCD.randomPrimalUtilityValue_le_add hU hx one_pos))
    hu.ne'
  rw [add_comm]
  exact fun h ↦ hv.ne (EReal.coe_add_eq_top_iff.1 h)

/-- A finite dual upper value and a primal lower value at some positive capital give a real dual
value at the given positive price. -/
theorem coe_toReal_randomDualUtilityValue {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hu : ⊥ < randomPrimalUtilityValue μ U C x) (hv : randomDualUtilityValue μ U D y < ⊤) :
    ((randomDualUtilityValue μ U D y).toReal : EReal) = randomDualUtilityValue μ U D y :=
  EReal.coe_toReal hv.ne (hCD.bot_lt_randomDualUtilityValue hU hx hy hu).ne'

variable [IsFiniteMeasure μ]
  (hu : ∀ x > 0, ⊥ < randomPrimalUtilityValue μ U C x)
  (hv : ∀ y > 0, randomDualUtilityValue μ U D y < ⊤)
include hu hv

/-- With more capital, add the slack to an optimal actual consumption rate. -/
theorem strictMonoOn_randomPrimalUtilityValue [NeZero μ] :
    StrictMonoOn (fun x ↦ (randomPrimalUtilityValue μ U C x).toReal) (Ioi 0) := by
  intro x hx z hz hxz
  change 0 < x at hx
  change 0 < z at hz
  obtain ⟨g, hg, hgopt⟩ := hCD.exists_randomPrimalUtilityValue_eq hU hx (hu x hx) hv
  let k (ω : Ω) := (x * g ω + (z - x)) / z
  have he : x + (z - x) = z := by ring
  have hk : k ∈ C := by
    have hk := hCD.isConvexSolidClosed_left.convex.add_div_mem hg hCD.one_mem
      (le_of_lt hx) (sub_pos.2 hxz).le (he.symm ▸ hz)
    rw [he] at hk
    simpa only [mul_one] using hk
  let P (ω : Ω) := extendedUtility (U ω) (x * g ω)
  let Q (ω : Ω) := extendedUtility (U ω) (z * k ω)
  have hlt : ∀ᵐ ω ∂μ, P ω < Q ω := by
    filter_upwards [(hCD.left_subset hg).2] with ω hg₀
    have hkval : z * k ω = x * g ω + (z - x) := by
      dsimp [k]
      rw [mul_comm, div_mul_cancel₀ _ (ne_of_gt hz)]
    change extendedUtility (U ω) (x * g ω) < extendedUtility (U ω) (z * k ω)
    rw [hkval]
    exact extendedUtility_strictMonoOn (hU.inada ω) (mul_nonneg hx.le hg₀)
      (add_nonneg (mul_nonneg hx.le hg₀) (sub_pos.2 hxz).le)
      (lt_add_of_pos_right _ (sub_pos.2 hxz))
  have hne : ¬ P =ᵐ[μ] Q := fun heq ↦ by
    obtain ⟨ω, hltω, heqω⟩ := (hlt.and heq).exists
    exact hltω.ne heqω
  have hQle : erealIntegral μ Q ≤ randomPrimalUtilityValue μ U C z := le_iSup₂_of_le k hk le_rfl
  have hQ₁ : erealIntegral μ Q < ⊤ := hQle.trans_lt (by
    rw [← hCD.coe_toReal_randomPrimalUtilityValue hU hz (hu z hz) (hv 1 one_pos)]
    exact EReal.coe_lt_top _)
  have hstrict := erealIntegral_lt_of_ae_le_of_not_ae_eq
    (hU.aemeasurable_extendedUtility ((hCD.left_subset hg).1.const_mul x))
    (hU.aemeasurable_extendedUtility ((hCD.left_subset hk).1.const_mul z))
    (hgopt.symm ▸ hu x hx) hQ₁ (hlt.mono fun _ h ↦ h.le) hne
  have hVal : randomPrimalUtilityValue μ U C x < randomPrimalUtilityValue μ U C z :=
    hgopt.symm.le.trans_lt (hstrict.trans_le hQle)
  rwa [← hCD.coe_toReal_randomPrimalUtilityValue hU hx (hu x hx) (hv 1 one_pos),
    ← hCD.coe_toReal_randomPrimalUtilityValue hU hz (hu z hz) (hv 1 one_pos),
    EReal.coe_lt_coe_iff] at hVal

/-- With a larger dual multiplier, add positive slack using the positive element of the polar. -/
theorem strictAntiOn_randomDualUtilityValue [NeZero μ] :
    StrictAntiOn (fun y ↦ (randomDualUtilityValue μ U D y).toReal) (Ioi 0) := by
  intro y hy z hz hyz
  change 0 < y at hy
  change 0 < z at hz
  obtain ⟨h, hh, hhopt⟩ := hCD.exists_randomDualUtilityValue_eq hU hy hu (hv y hy)
  obtain ⟨h₀, hh₀, hpos⟩ := hCD.exists_pos
  let k (ω : Ω) := (y * h ω + (z - y) * h₀ ω) / z
  have he : y + (z - y) = z := by ring
  have hk : k ∈ D := by
    have hk := hCD.isConvexSolidClosed_right.convex.add_div_mem hh hh₀
      (le_of_lt hy) (sub_pos.2 hyz).le (he.symm ▸ hz)
    rwa [he] at hk
  let P (ω : Ω) := utilityConjugate (U ω) (y * h ω)
  let Q (ω : Ω) := utilityConjugate (U ω) (z * k ω)
  have hlt : ∀ᵐ ω ∂μ, Q ω < P ω := by
    filter_upwards [(hCD.right_subset hh).2, hpos] with ω hhω h₀ω
    have hkval : z * k ω = y * h ω + (z - y) * h₀ ω := by
      dsimp [k]
      rw [mul_comm, div_mul_cancel₀ _ (ne_of_gt hz)]
    change utilityConjugate (U ω) (z * k ω) < utilityConjugate (U ω) (y * h ω)
    rw [hkval]
    exact (hU.inada ω).strictAntiOn_utilityConjugate (mul_nonneg hy.le hhω)
      (add_nonneg (mul_nonneg hy.le hhω) (mul_pos (sub_pos.2 hyz) h₀ω).le)
      (lt_add_of_pos_right _ (mul_pos (sub_pos.2 hyz) h₀ω))
  have hne : ¬ Q =ᵐ[μ] P := fun heq ↦ by
    obtain ⟨ω, hltω, heqω⟩ := (hlt.and heq).exists
    exact hltω.ne heqω
  have hQle : randomDualUtilityValue μ U D z ≤ erealIntegral μ Q := iInf₂_le k hk
  have hQ₀ := (hCD.bot_lt_randomDualUtilityValue hU one_pos hz (hu 1 one_pos)).trans_le hQle
  have hstrict := erealIntegral_lt_of_ae_le_of_not_ae_eq
    (hU.aemeasurable_utilityConjugate ((hCD.right_subset hk).1.const_mul z))
    (hU.aemeasurable_utilityConjugate ((hCD.right_subset hh).1.const_mul y)) hQ₀
    (hhopt.symm ▸ hv y hy) (hlt.mono fun _ h ↦ h.le) hne
  have hVal : randomDualUtilityValue μ U D z < randomDualUtilityValue μ U D y :=
    hQle.trans_lt (hstrict.trans_le hhopt.le)
  rwa [← hCD.coe_toReal_randomDualUtilityValue hU one_pos hz (hu 1 one_pos) (hv z hz),
    ← hCD.coe_toReal_randomDualUtilityValue hU one_pos hy (hu 1 one_pos) (hv y hy),
    EReal.coe_lt_coe_iff] at hVal

private theorem randomPrimal_mix {x z a b : ℝ} (hx : 0 < x) (hz : 0 < z) (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) :
    let u (c : ℝ) := (randomPrimalUtilityValue μ U C c).toReal
    a * u x + b * u z ≤ u (a * x + b * z) ∧
      (u x ≠ u z → a * u x + b * u z < u (a * x + b * z)) := by
  let u (c : ℝ) := (randomPrimalUtilityValue μ U C c).toReal
  let m := a * x + b * z
  have hm : 0 < m := add_pos (mul_pos ha hx) (mul_pos hb hz)
  have hco (c : ℝ) (hc : 0 < c) : (u c : EReal) = randomPrimalUtilityValue μ U C c :=
    hCD.coe_toReal_randomPrimalUtilityValue hU hc (hu c hc) (hv 1 one_pos)
  obtain ⟨f, hf, hfopt⟩ := hCD.exists_randomPrimalUtilityValue_eq hU hx (hu x hx) hv
  obtain ⟨g, hg, hgopt⟩ := hCD.exists_randomPrimalUtilityValue_eq hU hz (hu z hz) hv
  let P (c : ℝ) (g : Ω → ℝ) (ω : Ω) := extendedUtility (U ω) (c * g ω)
  have hP (c : ℝ) (g : Ω → ℝ) (hg : g ∈ C) : AEMeasurable (P c g) μ :=
    hU.aemeasurable_extendedUtility ((hCD.left_subset hg).1.const_mul c)
  have hrep (c : ℝ) (hc : 0 < c) (g : Ω → ℝ) (hg : g ∈ C)
      (hopt : erealIntegral μ (P c g) = randomPrimalUtilityValue μ U C c) :
      ∃ φ : Ω → ℝ, Integrable φ μ ∧ P c g =ᵐ[μ] (fun ω ↦ (φ ω : EReal)) ∧ ∫ ω, φ ω ∂μ = u c := by
    have he := hopt.trans (hco c hc).symm
    obtain ⟨φ, hφ, heφ⟩ := exists_integrable_of_erealIntegral (hP c g hg)
      (he.symm ▸ EReal.coe_ne_bot _) (he.symm ▸ EReal.coe_ne_top _)
    refine ⟨φ, hφ, heφ, EReal.coe_eq_coe_iff.1 ?_⟩
    exact (erealIntegral_coe hφ).symm.trans ((erealIntegral_congr heφ).symm.trans he)
  obtain ⟨φ, hφ, heφ, hφu⟩ := hrep x hx f hf hfopt
  obtain ⟨ψ, hψ, heψ, hψu⟩ := hrep z hz g hg hgopt
  let w (ω : Ω) := (a * x * f ω + b * z * g ω) / m
  have hw : w ∈ C := hCD.isConvexSolidClosed_left.convex.add_div_mem hf hg
    (mul_pos ha hx).le (mul_pos hb hz).le hm
  have hwval (ω : Ω) : m * w ω = a * (x * f ω) + b * (z * g ω) := by
    dsimp [w]
    rw [mul_comm m, div_mul_cancel₀ _ hm.ne', mul_assoc a, mul_assoc b]
  let R (ω : Ω) := a * φ ω + b * ψ ω
  have hRi : Integrable R μ := (hφ.const_mul a).add (hψ.const_mul b)
  have hR : erealIntegral μ (fun ω ↦ (R ω : EReal)) = ((a * u x + b * u z : ℝ) : EReal) := by
    rw [erealIntegral_coe hRi]
    change ((∫ ω, a * φ ω + b * ψ ω ∂μ : ℝ) : EReal) = _
    rw [integral_add (hφ.const_mul a) (hψ.const_mul b), integral_const_mul, integral_const_mul,
      hφu, hψu]
  have hRP : (fun ω ↦ (R ω : EReal)) ≤ᵐ[μ] P m w := by
    filter_upwards [(hCD.left_subset hf).2, (hCD.left_subset hg).2, heφ, heψ] with ω hf₀ hg₀ hφω hψω
    change (R ω : EReal) ≤ extendedUtility (U ω) (m * w ω)
    rw [hwval]
    exact (hU.inada ω).le_extendedUtility_add (mul_nonneg hx.le hf₀) (mul_nonneg hz.le hg₀)
      ha hb hab hφω.ge hψω.ge
  have hPw : erealIntegral μ (P m w) ≤ (u m : EReal) :=
    (le_iSup₂_of_le w hw le_rfl).trans_eq (hco m hm).symm
  change a * u x + b * u z ≤ u m ∧ (u x ≠ u z → a * u x + b * u z < u m)
  refine ⟨EReal.coe_le_coe_iff.1
    (hR.symm.le.trans ((erealIntegral_mono hRP).trans hPw)), fun hne ↦ ?_⟩
  have hnRP : ¬ (fun ω ↦ (R ω : EReal)) =ᵐ[μ] P m w := by
    intro he
    apply hne
    apply congrArg EReal.toReal
    refine hfopt.symm.trans ((erealIntegral_congr ?_).trans hgopt)
    filter_upwards [(hCD.left_subset hf).2, (hCD.left_subset hg).2, heφ, heψ, he]
      with ω hf₀ hg₀ hφω hψω heω
    congr 1
    by_contra hneq
    have hlt := lt_extendedUtility_mix (hU.inada ω) (mul_nonneg hx.le hf₀) (mul_nonneg hz.le hg₀)
      hneq ha hb hab hφω.ge hψω.ge
    rw [← hwval] at hlt
    exact hlt.ne heω
  exact EReal.coe_lt_coe_iff.1 (hR.symm.le.trans_lt
    ((erealIntegral_lt_of_ae_le_of_not_ae_eq hRi.aemeasurable.coe_real_ereal (hP m w hw)
      (hR.symm ▸ EReal.bot_lt_coe _) (hPw.trans_lt (EReal.coe_lt_top _)) hRP hnRP).trans_le hPw))

private theorem randomDual_mix {y z a b : ℝ} (hy : 0 < y) (hz : 0 < z) (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) :
    let v (c : ℝ) := (randomDualUtilityValue μ U D c).toReal
    v (a * y + b * z) ≤ a * v y + b * v z ∧
      (v y ≠ v z → v (a * y + b * z) < a * v y + b * v z) := by
  let v (c : ℝ) := (randomDualUtilityValue μ U D c).toReal
  let m := a * y + b * z
  have hm : 0 < m := add_pos (mul_pos ha hy) (mul_pos hb hz)
  have hco (c : ℝ) (hc : 0 < c) : (v c : EReal) = randomDualUtilityValue μ U D c :=
    hCD.coe_toReal_randomDualUtilityValue hU one_pos hc (hu 1 one_pos) (hv c hc)
  obtain ⟨f, hf, hfopt⟩ := hCD.exists_randomDualUtilityValue_eq hU hy hu (hv y hy)
  obtain ⟨g, hg, hgopt⟩ := hCD.exists_randomDualUtilityValue_eq hU hz hu (hv z hz)
  let Q (c : ℝ) (h : Ω → ℝ) (ω : Ω) := utilityConjugate (U ω) (c * h ω)
  have hQ (c : ℝ) (h : Ω → ℝ) (hh : h ∈ D) : AEMeasurable (Q c h) μ :=
    hU.aemeasurable_utilityConjugate ((hCD.right_subset hh).1.const_mul c)
  have hrep (c : ℝ) (hc : 0 < c) (h : Ω → ℝ) (hh : h ∈ D)
      (hopt : erealIntegral μ (Q c h) = randomDualUtilityValue μ U D c) :
      ∃ φ : Ω → ℝ, Integrable φ μ ∧ Q c h =ᵐ[μ] (fun ω ↦ (φ ω : EReal)) ∧ ∫ ω, φ ω ∂μ = v c := by
    have he := hopt.trans (hco c hc).symm
    obtain ⟨φ, hφ, heφ⟩ := exists_integrable_of_erealIntegral (hQ c h hh)
      (he.symm ▸ EReal.coe_ne_bot _) (he.symm ▸ EReal.coe_ne_top _)
    refine ⟨φ, hφ, heφ, EReal.coe_eq_coe_iff.1 ?_⟩
    exact (erealIntegral_coe hφ).symm.trans ((erealIntegral_congr heφ).symm.trans he)
  obtain ⟨φ, hφ, heφ, hφv⟩ := hrep y hy f hf hfopt
  obtain ⟨ψ, hψ, heψ, hψv⟩ := hrep z hz g hg hgopt
  let w (ω : Ω) := (a * y * f ω + b * z * g ω) / m
  have hw : w ∈ D := hCD.isConvexSolidClosed_right.convex.add_div_mem hf hg
    (mul_pos ha hy).le (mul_pos hb hz).le hm
  have hwval (ω : Ω) : m * w ω = a * (y * f ω) + b * (z * g ω) := by
    dsimp [w]
    rw [mul_comm m, div_mul_cancel₀ _ hm.ne', mul_assoc a, mul_assoc b]
  let R (ω : Ω) := a * φ ω + b * ψ ω
  have hRi : Integrable R μ := (hφ.const_mul a).add (hψ.const_mul b)
  have hR : erealIntegral μ (fun ω ↦ (R ω : EReal)) = ((a * v y + b * v z : ℝ) : EReal) := by
    rw [erealIntegral_coe hRi]
    change ((∫ ω, a * φ ω + b * ψ ω ∂μ : ℝ) : EReal) = _
    rw [integral_add (hφ.const_mul a) (hψ.const_mul b), integral_const_mul, integral_const_mul,
      hφv, hψv]
  have hQR : Q m w ≤ᵐ[μ] fun ω ↦ (R ω : EReal) := by
    filter_upwards [heφ, heψ] with ω hφω hψω
    change utilityConjugate (U ω) (m * w ω) ≤ (R ω : EReal)
    rw [hwval]
    exact utilityConjugate_add_le ha.le hb.le hab hφω.le hψω.le
  have hQw : (v m : EReal) ≤ erealIntegral μ (Q m w) := (hco m hm).le.trans (iInf₂_le w hw)
  change v m ≤ a * v y + b * v z ∧ (v y ≠ v z → v m < a * v y + b * v z)
  refine ⟨EReal.coe_le_coe_iff.1 (hQw.trans ((erealIntegral_mono hQR).trans_eq hR)), fun hne ↦ ?_⟩
  have hnQR : ¬ Q m w =ᵐ[μ] (fun ω ↦ (R ω : EReal)) := by
    intro he
    apply hne
    apply congrArg EReal.toReal
    refine hfopt.symm.trans ((erealIntegral_congr ?_).trans hgopt)
    filter_upwards [(hCD.right_subset hf).2, (hCD.right_subset hg).2, heφ, heψ, he]
      with ω hf₀ hg₀ hφω hψω heω
    congr 1
    apply (hU.inada ω).eq_of_le_utilityConjugate_add (mul_nonneg hy.le hf₀) (mul_nonneg hz.le hg₀)
      ha hb hab hφω.le hψω.le
    simpa only [Q, hwval] using heω.ge
  exact EReal.coe_lt_coe_iff.1 (hQw.trans_lt
    ((erealIntegral_lt_of_ae_le_of_not_ae_eq (hQ m w hw) hRi.aemeasurable.coe_real_ereal
      ((EReal.bot_lt_coe _).trans_le hQw) (hR.symm ▸ EReal.coe_lt_top _) hQR hnQR).trans_le hR.le))

/-- The real random primal value is concave on positive capital. -/
theorem concaveOn_randomPrimalUtilityValue :
    ConcaveOn ℝ (Ioi 0) (fun x ↦ (randomPrimalUtilityValue μ U C x).toReal) := by
  refine ⟨convex_Ioi 0, fun x hx z hz a b ha hb hab ↦ ?_⟩
  rcases ha.eq_or_lt with rfl | ha
  · simp [show b = 1 by simpa using hab]
  rcases hb.eq_or_lt with rfl | hb
  · simp [show a = 1 by simpa using hab]
  exact (hCD.randomPrimal_mix hU hu hv hx hz ha hb hab).1

/-- The real random dual value is convex on positive prices. -/
theorem convexOn_randomDualUtilityValue :
    ConvexOn ℝ (Ioi 0) (fun y ↦ (randomDualUtilityValue μ U D y).toReal) := by
  refine ⟨convex_Ioi 0, fun y hy z hz a b ha hb hab ↦ ?_⟩
  rcases ha.eq_or_lt with rfl | ha
  · simp [show b = 1 by simpa using hab]
  rcases hb.eq_or_lt with rfl | hb
  · simp [show a = 1 by simpa using hab]
  exact (hCD.randomDual_mix hU hu hv hy hz ha hb hab).1

/-- The real primal value is strictly concave on positive capital on a nonzero finite measure. -/
theorem strictConcaveOn_randomPrimalUtilityValue [NeZero μ] :
    StrictConcaveOn ℝ (Ioi 0) (fun x ↦ (randomPrimalUtilityValue μ U C x).toReal) :=
  ⟨convex_Ioi 0, fun _ hx _ hz hne _ _ ha hb hab ↦
    (hCD.randomPrimal_mix hU hu hv hx hz ha hb hab).2
      (fun he ↦ hne ((hCD.strictMonoOn_randomPrimalUtilityValue hU hu hv).injOn hx hz he))⟩

/-- The real dual value is strictly convex on positive prices on a nonzero finite measure. -/
theorem strictConvexOn_randomDualUtilityValue [NeZero μ] :
    StrictConvexOn ℝ (Ioi 0) (fun y ↦ (randomDualUtilityValue μ U D y).toReal) :=
  ⟨convex_Ioi 0, fun _ hy _ hz hne _ _ ha hb hab ↦
    (hCD.randomDual_mix hU hu hv hy hz ha hb hab).2
      (fun he ↦ hne ((hCD.strictAntiOn_randomDualUtilityValue hU hu hv).injOn hy hz he))⟩

end IsUtilityDualPair

end MathFinLib
