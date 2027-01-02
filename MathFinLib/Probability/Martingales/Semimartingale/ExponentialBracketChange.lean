/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Martingales.Semimartingale.GirsanovMeyer
public import MathFinLib.Probability.Martingales.Semimartingale.PredictableBracket

/-!
# Predictable bracket drift under a continuous exponential change of law

For the equivalent change of law with density `Z = Z₀ ℰ(L)`, a local martingale `X` becomes a
local martingale after subtracting `⟨X,L⟩` when the logarithm `L` is continuous. Neither `X` nor
its chosen predictable bracket version is required to have continuous paths. In contrast to the
predictable compensator equivalence for general exponential changes of law, this result does not
need right-continuity of the filtration.

## Main results

* `IsDensityProcess.isLocalMartingale_sub_predictableBracket_of_continuousLog`: the local
  martingale under the new law after subtracting its bracket with the continuous logarithm.

## References

* [P. Protter, *Stochastic Integration and Differential Equations*][Protter2005], chapter III.
* [J. Jacod and A. Shiryaev, *Limit Theorems for Stochastic Processes*][JacodShiryaev2003], §III.3.

## Tags

Girsanov theorem, predictable bracket, stochastic exponential, MSC 60G44, MSC 60H05
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P Q : Measure Ω}
  [IsFiniteMeasure P] [IsFiniteMeasure Q] {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsComplete P]
  {X L B Z : ℝ≥0 → Ω → ℝ} {K : (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ}

/-- If an equivalent density is the stochastic exponential of an almost surely continuous `L`,
then a `P`-local martingale `X` minus its predictable bracket with `L` is a `Q`-local martingale.
The density process supplies `Q ≪ P` and implies that `L` is a `P`-local martingale. -/
theorem IsDensityProcess.isLocalMartingale_sub_predictableBracket_of_continuousLog
    (hZ : IsDensityProcess 𝓕 P Q Z) (hPQ : P ≪ Q)
    (hK : IsIntegralOperator 𝓕 P L K) (hLa : StronglyAdapted 𝓕 L)
    (hLc : ∀ ω, IsCadlag (L · ω)) (hLcont : ∀ᵐ ω ∂P, Continuous (L · ω))
    (hExp : ∀ᵐ ω ∂P, ∀ t, Z t ω = Z 0 ω * stochasticExp K L t ω)
    (hX : IsLocalMartingale X 𝓕 P) (hXa : StronglyAdapted 𝓕 X) (hXc : ∀ ω, IsCadlag (X · ω))
    (hB : IsPredictableBracket 𝓕 P X L B) : IsLocalMartingale (X - B) 𝓕 Q := by
  have hL := hZ.isLocalMartingale_log hPQ hK hLa hLc hExp
  have hI := (isIntegrator_of_isLocalMartingale hX hXa hXc).isIntegralOperator_stochInt
  have hBI := hB.finiteVariation.isIntegralOperator (P := P)
  have hcov := hB.swap.covariation_ae_eq hL hLa hLc hX hXa hXc hK hI hLcont
  rw [covariation_comm] at hcov
  have hzero := covariation_ae_eq_zero hBI hK hB.finiteVariation.adapted hB.finiteVariation.cadlag
    (.of_forall hB.finiteVariation.boundedVariation) hLa hLc
    (hLcont.mono fun _ hc t ↦ Or.inr (hc.continuousAt : ContinuousAt _ t))
  have hU := hI.add (hBI.const_smul (-1))
  have hBn := hB.finiteVariation.const_smul (-1)
  have hUa := hXa.add hBn.adapted
  have hUc (ω : Ω) := (hXc ω).add (hBn.cadlag ω)
  rw [sub_eq_add_neg, ← neg_one_smul ℝ B]
  apply (hZ.isLocalMartingale_iff_add_covariation hPQ hUa hUc hU hK hLa hLc hExp).2
  refine isLocalMartingale_congr_ae hX
    (hUa.add (stronglyAdapted_covariation hU hK hUa hUc hLa hLc))
    (fun ω ↦ (hUc ω).add (isCadlag_covariation hU hK hUa hUc hLa hLc ω)) ?_
  filter_upwards [covariation_add_smul_ae_eq hU hI hBI hK hXa hXc hB.finiteVariation.adapted
    hB.finiteVariation.cadlag hLa hLc, hcov, hzero] with ω hadd he hz t
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hadd t, he t, hz t]
  ring

end MathFinLib
