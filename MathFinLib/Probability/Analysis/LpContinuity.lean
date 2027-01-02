/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Init
public import Mathlib.MeasureTheory.Function.UniformIntegrable

/-!
# Continuity in `Lᵖ` from a higher moment

A family with a bounded `Lq` norm is uniformly integrable in `Lᵖ` for `p < q`, by Hölder's
inequality on small sets. With Vitali's theorem, a process with continuous paths and a bounded
`Lq` norm on a finite measure space is therefore continuous in `Lᵖ`.

## Main results

* `unifIntegrable_of_eLpNorm_le`: a bounded `Lq` norm gives uniform integrability below `q`.
* `continuous_toLp_of_eLpNorm_le`: continuous paths and a bounded `Lq` norm give a continuous map
  into `Lᵖ` for finite `p < q`.

## Tags

uniform integrability, Vitali convergence theorem, higher moment, MSC 28A20, MSC 60G17
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory Filter
open scoped ENNReal Topology

variable {α E : Type*} {m : MeasurableSpace α} {μ : Measure α} [NormedAddCommGroup E]

/-- A family whose `Lq` norms are at most `M < ∞` is uniformly integrable in `Lᵖ` for `p < q`. -/
theorem unifIntegrable_of_eLpNorm_le {ι : Type*} {f : ι → α → E} {p q M : ℝ≥0∞} (hp : p ≠ 0)
    (hpq : p < q) (hM : M ≠ ∞) (h : ∀ i, eLpNorm (f i) q μ ≤ M) : UnifIntegrable f p μ := by
  have he : 0 < 1 / p.toReal - 1 / q.toReal := by
    have hp' : 0 < p.toReal := ENNReal.toReal_pos hp hpq.ne_top
    rcases eq_or_ne q ∞ with rfl | hq
    · simpa using hp'
    · exact sub_pos.2 (one_div_lt_one_div_of_lt hp'
        ((ENNReal.toReal_lt_toReal hpq.ne_top hq).2 hpq))
  have h0 : Tendsto (fun ε : ℝ≥0∞ ↦ M * ε ^ (1 / p.toReal - 1 / q.toReal)) (𝓝 0) (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul
      ((ENNReal.continuous_rpow_const (y := 1 / p.toReal - 1 / q.toReal)).tendsto 0) (Or.inr hM)
    rwa [ENNReal.zero_rpow_of_pos he, mul_zero] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ ↦ zero_le)
    fun ε ↦ iSup_le fun i ↦ iSup₂_le fun s hs ↦ ?_
  have hf : AEStronglyMeasurable (f i) μ :=
    MemLp.aestronglyMeasurable (p := q) ((h i).trans_lt hM.lt_top)
  refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpq.le hf.restrict).trans ?_
  rw [Measure.restrict_apply_univ]
  exact mul_le_mul' ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans (h i))
    (ENNReal.rpow_le_rpow hs he.le)

/-- On a finite measure space, a process with continuous paths whose `Lq` norms are at most
`M < ∞` is continuous in `Lᵖ` for finite `p < q`. -/
theorem continuous_toLp_of_eLpNorm_le {T : Type*} [TopologicalSpace T] [FirstCountableTopology T]
    [IsFiniteMeasure μ] {X : T → α → E} {p q M : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (hpq : p < q)
    (hX : ∀ x, Continuous (X · x)) (hM : M ≠ ∞) (h : ∀ t, eLpNorm (X t) q μ ≤ M)
    (h2 : ∀ t, MemLp (X t) p μ) : Continuous fun t ↦ (h2 t).toLp (X t) := by
  refine continuous_iff_continuousAt.2 fun a ↦ tendsto_iff_seq_tendsto.2 fun u hu ↦ ?_
  refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun n ↦ X (u n)) (fun n ↦ h2 (u n)) (X a)
    (h2 a)).2 ?_
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  exact tendsto_Lp_finite_of_tendsto_ae Fact.out hp (fun n ↦ (h2 (u n)).aestronglyMeasurable)
    (h2 a) (unifIntegrable_of_eLpNorm_le hp0 hpq hM fun n ↦ h (u n))
    (ae_of_all _ fun x ↦ ((hX x).tendsto a).comp hu)

end MathFinLib
