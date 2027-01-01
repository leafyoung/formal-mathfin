/-
Copyright (c) 2026 Huishu Xue. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Huishu Xue, Yang Ye
-/
module

public import MathFinLib.Probability.Brownian.Ito.Filtered.HorizonConsistency
public import MathFinLib.Probability.Brownian.Wiener.WienerIntegralIto

/-!
# Deterministic Itô integrands up to an observation time

The Itô integral at time `t` of a predictable process on a longer horizon `H` agrees with
the Wiener integral on `(0,t]` whenever the process agrees there with a deterministic kernel.
The integrand after `t` can be random.

## Main results

* `itoProcessCLM_eq_wiener_of_det` identifies the two random variables in `L²`.

## References

* [B. Oksendal, *Stochastic Differential Equations*][Oksendal2003], §3.1-3.2

## Tags

Wiener integral, Itô process, deterministic kernel, MSC 60H05, MSC 60J65
-/

@[expose] public section

open MathFinLib.ItoIntegralL2 (natFiltration)
open MathFinLib.FilteredIto (trimMeasureT ae_fst_mem_Ioc_trimMeasureT itoIntegralCLM itoProcessCLM
  restrictKernel coeFn_restrictKernel trimMeasureT_mono itoIntegralCLM_restrictKernel)
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace MathFinLib.WienerIntegralIto

open WienerIntegralL2

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ}

/-- If the integrand agrees with a deterministic kernel up to `t`, its Itô integral at `t`
is the Wiener integral of that kernel on the shorter horizon. -/
theorem itoProcessCLM_eq_wiener_of_det (hB : IsMeasurablePathPreBrownian B μ)
    {t H : ℝ≥0} (ht : t ≤ H) (g : Lp ℝ 2 (trimMeasureT (μ := μ) H (natFiltration hB.measurable)))
    (f : Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) t))) (F : ℝ → ℝ)
    (hf : ⇑f =ᵐ[volume.restrict (Ioc (0 : ℝ) t)] F)
    (hg : ∀ᵐ p ∂(trimMeasureT (μ := μ) H (natFiltration hB.measurable)), p.1 ≤ t → g p = F p.1) :
    itoProcessCLM hB.isFilteredPreBrownian_natural H t g =
      wienerIntegralLp B hB.toIsPreBrownianReal t f := by
  have e : detEmbed (μ := μ) t hB.measurable f = restrictKernel ht g := by
    refine Lp.ext ?_
    filter_upwards [coeFn_detEmbed (μ := μ) t hB.measurable hf, coeFn_restrictKernel ht g,
      hg.filter_mono (ae_mono (trimMeasureT_mono ht)),
      ae_fst_mem_Ioc_trimMeasureT (μ := μ) t (natFiltration hB.measurable)] with p h1 h2 h3 hp
    rw [h1, h2, h3 hp.2]
  rw [wienerIntegralLp_eq_itoIntegralCLM hB t]
  change _ = itoIntegralCLM hB.isFilteredPreBrownian_natural t (detEmbed (μ := μ) t hB.measurable f)
  rw [e]
  exact (itoIntegralCLM_restrictKernel _ ht g).symm

end MathFinLib.WienerIntegralIto
