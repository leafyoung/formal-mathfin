/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Probability.Brownian.Girsanov.GirsanovPredictableTheta
public import MathFinLib.Probability.Brownian.Ito.Filtered.LocalItoFormulaScalar

/-!
# The Itô integral under a change of measure

Let `B` be a Brownian motion of a filtration under `μ`, and let `Q ≪ μ` be a probability measure
under which `B^θ_t = B_t + ∫₀^{t∧T} θ ds` is a Brownian motion of the same filtration, as in
Girsanov's theorem. Let `B` and `θ` have continuous paths. For an adapted integrand `σ` with
continuous paths, the Itô integral against `B^θ` under `Q` and the Itô integral against `B` under
`μ` differ by the drift,

  `∫₀ᵗ σ dB^θ = ∫₀ᵗ σ dB + ∫₀ᵗ σ θ ds`,

for all `t ≤ T` at once, `Q`-almost surely. So an equation driven by `B` under `μ` becomes an
equation driven by `B^θ` under `Q`, with the drift lowered by `σ θ`.

Both integrals are limits of the same Riemann sums, one in `Q`-measure and one in `μ`-measure.

## Main results

* `localItoMod_BthetaPred`: the identity above.

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  §3.5

## Tags

Girsanov theorem, Itô integral, change of measure, Riemann sums, MSC 60H05, MSC 60J65
-/

@[expose] public section

noncomputable section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Set Filter Topology
open MathFinLib.FilteredIto
open MathFinLib.FilteredIto.LocalIto (localItoMod PathwiseSquareIntegrable)
open MathFinLib.AdaptedDrift
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.ItoIsometryAdapted
open MathFinLib.ItoIntegralBrownian
open MathFinLib.ItoIntegralRiemannBridge (riemannσ)
open scoped NNReal ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}

omit mΩ in
/-- A process with continuous paths is bounded on each path over each compact interval. -/
private theorem exists_pathBound {f : ℝ≥0 → Ω → ℝ} (h : ∀ ω, Continuous fun s ↦ f s ω)
    (t : ℝ≥0) (ω : Ω) : ∃ C : ℝ, ∀ s ≤ t, |f s ω| ≤ C := by
  have himg : IsCompact ((fun x ↦ |f x ω|) '' (Set.Icc (0 : ℝ≥0) t)) :=
    isCompact_Icc.image (h ω).abs
  obtain ⟨C, hC⟩ := himg.bddAbove
  exact ⟨C, fun s hs ↦ hC ⟨s, ⟨zero_le, hs⟩, rfl⟩⟩

omit mΩ in
/-- The Riemann–Itô sums of an integrand against the drift-corrected Brownian are the sums
against the original Brownian plus the drift correction, on every path. -/
private theorem riemannσ_BthetaPred {B Bθ θpr g : ℝ≥0 → Ω → ℝ} {u : ℝ≥0} (ω : Ω) (n : ℕ)
    (h : ∀ v ≤ u, Bθ v ω = B v ω + driftPath θpr v ω) :
    riemannσ (B := Bθ) g u n ω
      = riemannσ (B := B) g u n ω + ∑ k ∈ Finset.range n, g (unifPart u n k) ω
          * (driftPath θpr (unifPart u n (k + 1)) ω - driftPath θpr (unifPart u n k) ω) := by
  simp only [riemannσ, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have e1 : Bθ (unifPart u n k) ω
      = B (unifPart u n k) ω + driftPath θpr (unifPart u n k) ω :=
    h _ (unifPart_le_T (le_of_lt (Finset.mem_range.1 hk)))
  have e2 : Bθ (unifPart u n (k + 1)) ω
      = B (unifPart u n (k + 1)) ω + driftPath θpr (unifPart u n (k + 1)) ω :=
    h _ (unifPart_le_T (by have hkn := Finset.mem_range.1 hk; omega))
  rw [e1, e2]
  ring

/-- The identity of `localItoMod_BthetaPred` at one time: the sums against `B^θ` converge in
`Q`-measure, the sums against `B` in `μ`-measure, and the sums of the drift on every path. -/
private theorem localItoMod_BthetaPred_at (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hT : 0 < T) {θpr : ℝ≥0 → Ω → ℝ}
    (hθc : ∀ ω, Continuous fun s ↦ θpr s ω)
    {σ : ℝ≥0 → Ω → ℝ} (hσ : StronglyAdapted ℱ σ) (hσc : ∀ ω, Continuous fun t ↦ σ t ω)
    (hσL : PathwiseSquareIntegrable ℱ T σ)
    {Q : Measure Ω} [IsProbabilityMeasure Q]
    (hBθQ : IsFilteredPreBrownian (BthetaPred B θpr T) ℱ Q) (hQμ : Q ≪ μ)
    (t : ℝ≥0) (ht : t ≤ T) :
    ∀ᵐ ω ∂Q, localItoMod (μ := Q) hBθQ hσL t ω
      = localItoMod hB hσL t ω + ∫ s in Set.Ioc 0 t, σ s ω * θpr s ω ∂timeMeasure := by
  have hBcθ : ∀ ω, Continuous fun u ↦ BthetaPred B θpr T u ω := fun ω ↦
    continuous_BthetaPred (hBc ω)
      (ItoIntegralL2.integrableOn_Ioc_of_continuousOn (hθc ω).continuousOn)
  have hcorr (ω : Ω) : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n,
      σ (unifPart t n k) ω * (driftPath θpr (unifPart t n (k + 1)) ω
        - driftPath θpr (unifPart t n k) ω)) atTop
      (𝓝 (∫ s in Set.Ioc 0 t, σ s ω * θpr s ω ∂timeMeasure)) := by
    obtain ⟨Cσ, hCσ⟩ := exists_pathBound hσc t ω
    obtain ⟨Cθ, hCθ⟩ := exists_pathBound hθc t ω
    -- the lemma's drift must be bounded along the whole path: cut `θpr` at `t`, where it
    -- agrees with `θpr` on the whole integration range
    have hθbc : Continuous fun s : ℝ≥0 ↦ θpr (min s t) ω :=
      (hθc ω).comp (continuous_id.min continuous_const)
    have hθbb : ∀ s : ℝ≥0, |θpr (min s t) ω| ≤ Cθ := fun s ↦
      hCθ _ (min_le_right s t)
    have hgb : ∀ s ∈ Set.Icc ((0 : ℝ≥0)) t, |σ s ω| ≤ Cσ := fun s hs ↦ hCσ s hs.2
    have hmain := tendsto_sum_mul_driftPath_sub hθbc hθbb t
      (ContinuousOn.mono (hσc ω).continuousOn (subset_univ _)) hgb
    have hconv : ∀ (v : ℝ≥0), v ≤ t →
        driftPath (fun s ω ↦ θpr (min s t) ω) v ω = driftPath θpr v ω :=
      fun v hv ↦ driftPath_congr (fun s hs ↦ by rw [min_eq_left (hs.2.trans hv)])
    rw [setIntegral_congr_fun measurableSet_Ioc (fun s hs ↦ by
      rw [min_eq_left hs.2])] at hmain
    refine hmain.congr fun n ↦ ?_
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hconv _ (unifPart_le_T (T := t) (n := n) (j := k)
          (le_of_lt (Finset.mem_range.1 hk))),
      hconv _ (unifPart_le_T (T := t) (n := n) (j := k + 1)
          (by have hkn := Finset.mem_range.1 hk; omega))]
  have hQsum : TendstoInMeasure Q
      (fun n ↦ riemannσ (B := BthetaPred B θpr T) σ t n) atTop
      (localItoMod (μ := Q) hBθQ hσL t) :=
    tendstoInMeasure_riemannσ_localItoMod hBθQ hBcθ hσ hσc hσL hT ht
  have hμsum : TendstoInMeasure μ (fun n ↦ riemannσ (B := B) σ t n) atTop
      (localItoMod hB hσL t) :=
    tendstoInMeasure_riemannσ_localItoMod hB hBc hσ hσc hσL hT ht
  obtain ⟨ns, hns, haeQ⟩ := hQsum.exists_seq_tendsto_ae
  obtain ⟨ms, hms, haeμ⟩ := (hμsum.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  have haeμQ : ∀ᵐ ω ∂Q, Tendsto
      (fun k : ℕ ↦ riemannσ (B := B) σ t (ns (ms k)) ω)
      atTop (𝓝 (localItoMod hB hσL t ω)) := by
    exact hQμ.ae_le haeμ
  filter_upwards [haeQ, haeμQ] with ω h1 h2
  have h1c : Tendsto
      (fun k : ℕ ↦ riemannσ (B := BthetaPred B θpr T) σ t (ns (ms k)) ω)
      atTop (𝓝 (localItoMod (μ := Q) hBθQ hσL t ω)) := h1.comp hms.tendsto_atTop
  have hc := (hcorr ω).comp (hns.tendsto_atTop.comp hms.tendsto_atTop)
  have hid : ∀ k : ℕ, riemannσ (B := BthetaPred B θpr T) σ t (ns (ms k)) ω
      = riemannσ (B := B) σ t (ns (ms k)) ω
        + ∑ i ∈ Finset.range (ns (ms k)), σ (unifPart t (ns (ms k)) i) ω
            * (driftPath θpr (unifPart t (ns (ms k)) (i + 1)) ω
              - driftPath θpr (unifPart t (ns (ms k)) i) ω) :=
    fun k ↦ riemannσ_BthetaPred ω _ (fun v hv ↦ by
      rw [BthetaPred, min_eq_left (hv.trans ht)])
  exact tendsto_nhds_unique (h1c.congr hid) (h2.add hc)

/-- **The Itô integral under a change of measure.** Let `B` and `θ` have continuous paths, and let
`Q ≪ μ` be a probability measure under which `B^θ_t = B_t + ∫₀^{t∧T} θ ds` is a Brownian motion of
the filtration. Let `σ` be adapted with continuous paths. Then `Q`-almost surely, for every `t ≤ T`,
the Itô integral of `σ` against `B^θ` under `Q` is the Itô integral of `σ` against `B` under `μ` plus
`∫₀ᵗ σ θ ds`. -/
theorem localItoMod_BthetaPred (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hT : 0 < T) {θ σ : ℝ≥0 → Ω → ℝ}
    (hθc : ∀ ω, Continuous fun s ↦ θ s ω)
    (hσ : StronglyAdapted ℱ σ) (hσc : ∀ ω, Continuous fun t ↦ σ t ω)
    (hσL : PathwiseSquareIntegrable ℱ T σ) {Q : Measure Ω} [IsProbabilityMeasure Q]
    (hBθ : IsFilteredPreBrownian (BthetaPred B θ T) ℱ Q) (hQ : Q ≪ μ) :
    ∀ᵐ ω ∂Q, ∀ t ≤ T, localItoMod hBθ hσL t ω
      = localItoMod hB hσL t ω + ∫ s in Ioc 0 t, σ s ω * θ s ω ∂timeMeasure :=
  ae_forall_eq_of_continuousOn T
    (LocalIto.localItoMod_continuousOn hBθ (fun ω ↦ continuous_BthetaPred (hBc ω)
      (ItoIntegralL2.integrableOn_Ioc_of_continuousOn (hθc ω).continuousOn)) hσL)
    (((LocalIto.localItoMod_continuousOn hB hBc hσL).filter_mono hQ.ae_le).mono fun ω h ↦
      h.add (continuousOn_setIntegral_Ioc (ItoIntegralL2.integrableOn_Ioc_of_continuousOn
        ((hσc ω).mul (hθc ω)).continuousOn)))
    fun t ht ↦ localItoMod_BthetaPred_at hB hBc hT hθc hσ hσc hσL hBθ hQ t ht

end MathFinLib
