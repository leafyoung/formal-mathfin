/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Martingales.Semimartingale.CovariationOfIntegral
public import MathFinLib.Probability.Martingales.Semimartingale.VectorIntegralRules
import MathFinLib.Probability.Martingales.Semimartingale.BichtelerDellacherie
import MathFinLib.Probability.Martingales.Semimartingale.ItoFormulaComplete

/-!
# Products of self-financing wealth and a price integrator

Multiplying a vector-integral wealth by an integrator changes each underlying price.
The extra cash coordinate is part of the new holdings. The bracket correction is the
actual covariation of the portfolio and follows from the vector integral rules.

## Main results

* `IsVectorIntegral.stochInt_covariation_left_ae_eq`: covariation of a vector gain.
* `IsVectorIntegral.mul_withCash`: product of a gain with an integrator.
* `IsVectorIntegral.exists_mul_wealth_withCash`: product of wealth with an integrator.

## References

* [H. N. Chau, A. Cosso, C. Fontana and O. Mostovyi, *Optimal investment with intermediate
  consumption under no unbounded profit with bounded risk*][ChauCossoFontanaMostovyi2017],
  Lemma 3.1.

## Tags

semimartingale product, stochastic integral, self-financing, MSC 60H05, MSC 91G10
-/

@[expose] public section

open MeasureTheory Filter
open scoped NNReal

namespace MathFinLib

variable {Ω κ : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m} {P : Measure Ω}
  [IsFiniteMeasure P] [𝓕.IsComplete P] {S : κ → ℝ≥0 → Ω → ℝ} {Y : ℝ≥0 → Ω → ℝ}

/-- Covariation in the first argument commutes with finite sums of integrators. -/
theorem covariation_finsetSum_left_ae_eq (s : Finset κ)
    (hS : ∀ i, IsIntegrator 𝓕 P (S i)) (hY : IsIntegrator 𝓕 P Y) :
    ∀ᵐ ω ∂P, ∀ t, covariation (stochInt 𝓕 P (∑ i ∈ s, S i)) (stochInt 𝓕 P Y)
        (∑ i ∈ s, S i) Y t ω =
      ∑ i ∈ s, covariation (stochInt 𝓕 P (S i)) (stochInt 𝓕 P Y) (S i) Y t ω := by
  classical
  have hsum (u : Finset κ) : IsIntegrator 𝓕 P (∑ i ∈ u, S i) :=
    isIntegrator_sum u fun i _ ↦ hS i
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have hz : IsIntegrator 𝓕 P (0 : ℝ≥0 → Ω → ℝ) := by simpa only [Finset.sum_empty] using hsum ∅
    have hk : IsIntegralOperator 𝓕 P (0 + (1 : ℝ) • (0 : ℝ≥0 → Ω → ℝ))
        (stochInt 𝓕 P 0) := by simpa only [one_smul, zero_add] using hz.isIntegralOperator_stochInt
    filter_upwards [covariation_add_smul_ae_eq hk hz.isIntegralOperator_stochInt
      hz.isIntegralOperator_stochInt hY.isIntegralOperator_stochInt hz.adapted hz.cadlag
      hz.adapted hz.cadlag hY.adapted hY.cadlag] with ω h t
    have he := h t
    simp only [one_smul, zero_add, one_mul] at he
    linarith only [he]
  | insert i s hi ih =>
    have hk := ((hS i).add (hsum s)).isIntegralOperator_stochInt
    have hk' : IsIntegralOperator 𝓕 P (S i + (1 : ℝ) • (∑ j ∈ s, S j))
        (stochInt 𝓕 P (S i + ∑ j ∈ s, S j)) := by simpa only [one_smul] using hk
    filter_upwards [covariation_add_smul_ae_eq hk' (hS i).isIntegralOperator_stochInt
      (hsum s).isIntegralOperator_stochInt hY.isIntegralOperator_stochInt (hS i).adapted
      (hS i).cadlag (hsum s).adapted (hsum s).cadlag hY.adapted hY.cadlag, ih] with ω h hs t
    simpa only [Finset.sum_insert hi, one_smul, one_mul, hs t] using h t

/-- After a locally bounded predictable test, the bracket of a vector integral is the
sum of the tested integrals against the component brackets. Neither the original portfolio
holdings nor their individual untested stochastic integrals have to be locally bounded. -/
theorem IsVectorIntegral.stochInt_covariation_left_ae_eq [Fintype κ]
    {H : κ → ℝ≥0 × Ω → ℝ} {V : ℝ≥0 → Ω → ℝ} {φ : ℝ≥0 × Ω → ℝ}
    {L : (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ}
    {Lᵢ : κ → (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ}
    (hV : IsVectorIntegral 𝓕 P S H V) (hY : IsIntegrator 𝓕 P Y)
    (hφ : StronglyMeasurable[𝓕.predictable] φ) (hb : IsLocallyBounded 𝓕 P φ)
    (hbH : ∀ i, IsLocallyBounded 𝓕 P (φ * H i))
    (hL : IsIntegralOperator 𝓕 P (covariation (stochInt 𝓕 P V) (stochInt 𝓕 P Y) V Y) L)
    (hLᵢ : ∀ i, IsIntegralOperator 𝓕 P
      (covariation (stochInt 𝓕 P (S i)) (stochInt 𝓕 P Y) (S i) Y) (Lᵢ i)) :
    ∀ᵐ ω ∂P, ∀ t, L φ t ω = ∑ i, Lᵢ i (φ * H i) t ω := by
  classical
  let A (i : κ) := stochInt 𝓕 P (S i) (φ * H i)
  have hpred (i : κ) := hφ.mul (hV.predictable i)
  have hA (i : κ) : IsIntegrator 𝓕 P (A i) :=
    (hV.integrator i).isIntegralOperator_stochInt.isIntegrator (hV.integrator i) (hpred i) (hbH i)
  have hSum := isIntegrator_sum (𝓕 := 𝓕) (P := P) Finset.univ fun i _ ↦ hA i
  have hV' := hV.isIntegrator
  have hprobe := hV'.isIntegralOperator_stochInt.isIntegrator hV' hφ hb
  have hJ := hY.isIntegralOperator_stochInt
  have hleft := covariation_integral_left_ae_eq hV'.isIntegralOperator_stochInt hJ hL
    hV'.adapted hV'.cadlag hY.adapted hY.cadlag hφ hb
  have hcongr := covariation_ae_eq (hV'.isIntegralOperator_stochInt.assoc hφ hb)
    hSum.isIntegralOperator_stochInt hJ hJ hprobe.adapted hprobe.cadlag hSum.adapted hSum.cadlag
    hY.adapted hY.cadlag hY.adapted hY.cadlag (hV.stochInt_ae_eq hφ hb hbH)
    (.of_forall fun _ _ ↦ rfl)
  have hcomp (i : κ) : ∀ᵐ ω ∂P, ∀ t,
      covariation (stochInt 𝓕 P (A i)) (stochInt 𝓕 P Y) (A i) Y t ω =
        Lᵢ i (φ * H i) t ω := by
    have hs := hV.integrator i
    have h1 := covariation_ae_eq (hA i).isIntegralOperator_stochInt
      (hs.isIntegralOperator_stochInt.assoc (hpred i) (hbH i)) hJ hJ
      (hA i).adapted (hA i).cadlag (hA i).adapted (hA i).cadlag
      hY.adapted hY.cadlag hY.adapted hY.cadlag
      (.of_forall fun _ _ ↦ rfl) (.of_forall fun _ _ ↦ rfl)
    have h2 := covariation_integral_left_ae_eq hs.isIntegralOperator_stochInt hJ (hLᵢ i)
      hs.adapted hs.cadlag hY.adapted hY.cadlag (hpred i) (hbH i)
    filter_upwards [h1, h2] with ω h1 h2 t
    exact (h1 t).trans (h2 t)
  filter_upwards [hleft, hcongr, covariation_finsetSum_left_ae_eq Finset.univ hA hY,
    ae_all_iff.2 hcomp]
    with ω hl hc hsum hi t
  exact (hl t).symm.trans ((hc t).trans ((hsum t).trans (Finset.sum_congr rfl fun i _ ↦ hi i t)))

end MathFinLib

open MeasureTheory Filter Set
open scoped NNReal

namespace MathFinLib

variable {Ω κ : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m} {P : Measure Ω}
  [IsFiniteMeasure P] [𝓕.IsComplete P]

variable [𝓕.IsRightContinuous]

private theorem integrator_mul_numeraire {X R : ℝ≥0 → Ω → ℝ}
    (hX : IsIntegrator 𝓕 P X) (hR : IsIntegrator 𝓕 P R) : IsIntegrator 𝓕 P (X * R) := by
  have hf : ContDiffOn ℝ 2 (fun v : Fin 2 → ℝ ↦ v 0 * v 1) univ := by fun_prop
  have he := isSemimartingale_comp (X := ![X, R])
    (Fin.forall_fin_two.2 ⟨hX.isSemimartingale, hR.isSemimartingale⟩) isOpen_univ hf
    (fun _ _ ↦ ⟨mem_univ _, mem_univ _⟩)
  exact he.isIntegrator

variable [Fintype κ] {S : κ → ℝ≥0 → Ω → ℝ} {H : κ → ℝ≥0 × Ω → ℝ}
  {G R : ℝ≥0 → Ω → ℝ}

/-- Multiplying a zero-initial trading gain by `R` preserves self-financing when the
stocks and cash are quoted in the new units. The cash holding is the left-limit gain
less the left-limit stock positions. Individual stock integrals need not exist without
joint vector integrability. -/
theorem IsVectorIntegral.mul_withCash (hG : IsVectorIntegral 𝓕 P S H G)
    (hR : IsIntegrator 𝓕 P R) :
    IsVectorIntegral 𝓕 P (fun i : Option κ ↦ i.elim R (fun j ↦ S j * R))
      (fun i : Option κ ↦ i.elim (leftProcess G - ∑ j, H j * leftProcess (S j)) H) (G * R) := by
  classical
  let I (X : ℝ≥0 → Ω → ℝ) := stochInt 𝓕 P X
  let J := I R
  let C := leftProcess G - ∑ i, H i * leftProcess (S i)
  have hGi := hG.isIntegrator
  have hS := hG.integrator
  have hRop : IsIntegralOperator 𝓕 P R J := hR.isIntegralOperator_stochInt
  have hRG := integrator_mul_numeraire hGi hR
  have hRS (i : κ) := integrator_mul_numeraire (hS i) hR
  have hgl := stronglyMeasurable_leftProcess hGi.adapted hGi.cadlag
  have hrl := stronglyMeasurable_leftProcess hR.adapted hR.cadlag
  have hsl i := stronglyMeasurable_leftProcess (hS i).adapted (hS i).cadlag
  have hbrl := isLocallyBounded_leftProcess (P := P) hR.adapted hR.cadlag
  have hbsl i := isLocallyBounded_leftProcess (P := P) (hS i).adapted (hS i).cadlag
  have hC : StronglyMeasurable[𝓕.predictable] C :=
    hgl.sub (Finset.stronglyMeasurable_sum Finset.univ fun i _ ↦ (hG.predictable i).mul (hsl i))
  have hs' (i : Option κ) : IsIntegrator 𝓕 P (i.elim R (fun j ↦ S j * R)) := by
    cases i with
    | none => exact hR
    | some j => exact hRS j
  have hh' (i : Option κ) : StronglyMeasurable[𝓕.predictable] (i.elim C H) := by
    cases i with
    | none => exact hC
    | some j => exact hG.predictable j
  refine (isVectorIntegral_iff_forall hs' hh').2 ⟨hRG, ?_, ?_⟩
  · filter_upwards [hG.zero_ae_eq] with ω hω
    simp [hω]
  intro φ hφ ⟨_, hbφ⟩ ⟨_, hbφH⟩
  have hb := isLocallyBounded_of_bounded (𝓕 := 𝓕) (P := P) hbφ
  have hbH (i : κ) : IsLocallyBounded 𝓕 P (φ * H i) :=
    isLocallyBounded_of_bounded (hbφH (some i))
  have hbC : IsLocallyBounded 𝓕 P (φ * C) := isLocallyBounded_of_bounded (hbφH none)
  have hcov (X : ℝ≥0 → Ω → ℝ) (hX : IsIntegrator 𝓕 P X) :
      ∃ L, IsIntegralOperator 𝓕 P (covariation (I X) J X R) L :=
    exists_isIntegralOperator_covariation hX.isIntegralOperator_stochInt hRop
      hX.adapted hX.cadlag hR.adapted hR.cadlag
  obtain ⟨L, hL⟩ := hcov G hGi
  choose Lᵢ hLᵢ using fun i ↦ hcov (S i) (hS i)
  have hleft := hRG.isIntegralOperator_stochInt.ae_eq
    (hGi.isIntegralOperator_stochInt.mul hRop hL hGi.adapted hGi.cadlag hR.adapted hR.cadlag)
    hφ hb
  have hright (i : κ) := (hRS i).isIntegralOperator_stochInt.ae_eq
    ((hS i).isIntegralOperator_stochInt.mul hRop (hLᵢ i) (hS i).adapted (hS i).cadlag
      hR.adapted hR.cadlag) (hφ.mul (hG.predictable i)) (hbH i)
  have htest := hG.stochInt_ae_eq (hφ.mul hrl) (hb.mul hbrl) fun i ↦ by
    simpa only [mul_right_comm] using (hbH i).mul hbrl
  have hbracket := hG.stochInt_covariation_left_ae_eq hR hφ hb hbH hL hLᵢ
  let F i := φ * H i * leftProcess (S i)
  have hF (i : κ) : StronglyMeasurable[𝓕.predictable] (F i) :=
    (hφ.mul (hG.predictable i)).mul (hsl i)
  have hbF (i : κ) : IsLocallyBounded 𝓕 P (F i) := (hbH i).mul (hbsl i)
  obtain ⟨hmF, hbsum, hsum⟩ :=
    hRop.sum_ae_eq Finset.univ (fun i _ ↦ hF i) (fun i _ ↦ hbF i)
  have hcash := hRop.add_smul 1 (φ * C) (∑ i, F i) (hφ.mul hC) hbC hmF hbsum
  have e : φ * C + (1 : ℝ) • (∑ i, F i) = φ * leftProcess G := by
    ext z
    simp only [C, F, one_smul, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Finset.sum_apply,
      mul_sub, Finset.mul_sum, mul_assoc, sub_add_cancel]
  rw [e] at hcash
  filter_upwards [hleft, ae_all_iff.2 hright, htest, hbracket, hsum, hcash]
    with ω hleft hright htest hbracket hsum hcash t
  rw [hleft t]
  simp only [Pi.add_apply]
  rw [htest t, hbracket t, hcash t, hsum t]
  simp only [sumInt, Fintype.sum_option, Finset.sum_apply, Option.elim_none, Option.elim_some,
    hright, Pi.add_apply, Finset.sum_add_distrib, one_mul, F, mul_right_comm φ (leftProcess R)]
  change _ = J (φ * C) t ω + _
  ring

/-- An arbitrary capital `x` is transported by adding `x` units of the converted cash
account to the transport of the zero-initial gains. -/
theorem IsVectorIntegral.exists_mul_wealth_withCash (hG : IsVectorIntegral 𝓕 P S H G)
    (hR : IsIntegrator 𝓕 P R) (x : ℝ) :
    ∃ K, IsVectorIntegral 𝓕 P (fun i : Option κ ↦ i.elim R (fun j ↦ S j * R)) K
      (fun t ω ↦ (x + G t ω) * R t ω - x * R 0 ω) := by
  classical
  have h := hG.mul_withCash hR
  let q : ℝ≥0 → Ω → ℝ := fun t ω ↦ R t ω - R 0 ω
  have hq : IsVectorIntegral 𝓕 P (fun i : Option κ ↦ i.elim R (fun j ↦ S j * R))
      (Pi.single none 1) q := isVectorIntegral_single h.integrator none
  have e : (G * R) + x • q = fun t ω ↦ (x + G t ω) * R t ω - x * R 0 ω := by
    funext t ω
    simp only [q, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
    ring
  exact ⟨_, e ▸ h.add_smul hq x⟩

end MathFinLib
