/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Models.StochVol.Heston.State
public import MathFinLib.Probability.Brownian.Girsanov.NovikovGirsanov
public import MathFinLib.Probability.Brownian.Ito.Filtered.LocalItoFormulaScalar

/-!
# The Heston variance under a market price of variance risk

Let the variance of the Heston model follow the square-root diffusion
`dV = κ (θ - V) dt + ξ √V dB` under the historical measure `μ`, and let the market price of
variance risk be proportional to volatility, `λ√V` for a constant `λ` (Bagaria, Calculation
21.10). The density `Z_T = exp(−λ∫₀ᵀ √V dB − ½λ²∫₀ᵀ V ds)` (the Doléans density of `λ√V`) is
positive, so whenever it has total mass one it defines an equivalent measure
`varianceGirsanovMeasure`, and Girsanov's theorem under Novikov's condition makes
`B + λ∫₀^{·∧T} √V ds` a Brownian motion of the same filtration under it. On that measure the
variance solves the square-root equation with the risk-adjusted parameters of eq. (21.6):

  `κ^Q = κ + λη` (`η` the library's `ξ`),   `θ^Q = κθ / κ^Q`   (`κ^Q ≠ 0`),

and the same volatility `ξ`: a change of measure moves drifts and leaves diffusion
coefficients alone, so the premium has nowhere to go but into `κ` and `θ`.

The measure change is carried at the level of the Itô integral, not the terminal law: the
module's private core is an integrator-shift identity (the Itô integral of an adapted integrand
against the corrected Brownian equals the original integral plus the drift correction), proved
from the convergence of the Riemann–Itô sums of unbounded adapted integrands
(`tendstoInMeasure_riemannσ_localItoMod`) and of Riemann–Stieltjes sums against a drift path
(`tendsto_sum_mul_driftPath_sub`). This is what the Gaussian sibling
`VasicekMarketPriceOfRisk.lean` does not state: there the transport lives at the
Wiener-representation level, which the square-root variance does not have.

The total mass of `Z_T` is one under Novikov's bound `E exp(½λ²∫₀ᵀ V) < ∞` — which holds, for
example, whenever the variance paths are bounded (in particular for the stopped variance at the
hitting time of any level `n`, where the exponent is bounded by `½λ²nT`). For `λ < 0`, the sign
the variance premium needs, the exponent is unbounded above on the whole interval, and
Novikov's bound on all of `[0, T]` need not hold; the stopped-density route of the brief is
left as the next step.

The fair variance, the time average of the variance under a measure, is derived for the
library's own object: for a square-root diffusion with `κ ≠ 0` and a square-integrable start,
`E[∫₀ᵗ V ds] = θt + (∫y − θ)(1 − e^{−κt})/κ` (`IsSquareRootDiffusion.integral_driftPath_eq`).
At the two parameter sets this gives the variance premium of Calculation 21.10: for
`κ > 0`, `θ > 0` and `λη < 0` (the library's `ξ` for `η`), the fair variance under the Girsanov
measure is strictly larger than under the historical measure (`fairVariance_lt_riskAdjusted`).

## Main definitions

* `Heston.variancePriceOfRisk lam V`: the market price of variance risk `λ√V` as a process.
* `Heston.varianceGirsanovMeasure`: the measure `Q = Z_T·μ` of that market price of risk.

## Main results

* `Heston.isProbabilityMeasure_varianceGirsanovMeasure`: under Novikov's bound `Q` is a
  probability measure.
* `Heston.isFilteredPreBrownian_varianceGirsanovBrownian`: under `Q` the drift-corrected
  process `B + λ∫₀^{·∧T} √V ds` is a pre-Brownian motion of the filtration.
* `Heston.isSquareRootDiffusion_varianceGirsanovMeasure`: under `Q` the variance solves the
  square-root equation with speed `κ + λη` and level `κθ/(κ + λη)`, the same volatility vector:
  eq. (21.6).
* `IsSquareRootDiffusion.integral_driftPath_eq` (`SquareRootDiffusion.lean`): the closed-form
  mean of the time integral of a square-root diffusion.
* `Heston.fairVariance_girsanovMeasure_eq`: the fair variance under `Q` at the risk-adjusted
  parameters, in the form of Calculation 21.10.
* `Heston.fairVariance_lt_riskAdjusted`: for `κ > 0`, `θ > 0`, `λη < 0` the fair variance under
  `Q` is strictly larger than under `μ`.

## References

* [S. Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], ch. 21 §21.7,
  Calculation 21.10 and (21.6)
* [S. Heston, *A closed-form solution for options with stochastic volatility*][Heston1993]
* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  Proposition 5.2.13, section 5.3

## Tags

market price of variance risk, variance risk premium, Heston variance, Girsanov theorem,
square-root diffusion, risk-adjusted parameters, MSC 91G20, MSC 60H10, JEL G13
-/

@[expose] public section

noncomputable section

namespace MathFinLib.Heston

open MeasureTheory ProbabilityTheory Set Filter Topology
open MathFinLib.FilteredIto
open MathFinLib.FilteredIto.LocalIto (localItoMod PathwiseSquareIntegrable)
open MathFinLib.AdaptedDrift
open MathFinLib.ItoLocalMartingale (nullsAlg)
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.ItoIsometryAdapted
open MathFinLib.ItoIntegralBrownian
open MathFinLib.ItoIntegralRiemannBridge (riemannσ)
open scoped NNReal ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {κ θ ξ lam v₀ : ℝ}
  {V : ℝ≥0 → Ω → ℝ}

/-! ### The market price of variance risk -/

/-- **The market price of variance risk**: `λ√V`, for a constant `λ` — proportional to
volatility, so that the change of measure it defines adds `−λη V` to the variance's drift. -/
def variancePriceOfRisk (lam : ℝ) (V : ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ :=
  fun s ω ↦ lam * √(V s ω)

omit mΩ in
omit mΩ in
theorem variancePriceOfRisk_def (lam : ℝ) (V : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) :
    variancePriceOfRisk lam V s ω = lam * √(V s ω) := rfl

/-- A square-root diffusion makes its own market price of variance risk strongly predictable:
the composition `x ↦ λ√x` is continuous on the line, `V` is predictable. -/
theorem isStronglyPredictable_variancePriceOfRisk {hB : IsFilteredPreBrownian B ℱ μ}
    (hV : IsSquareRootDiffusion (IsBrownianFamily.singleton hB) κ θ (fun _ : Unit ↦ ξ) T
      (fun _ ↦ v₀) V) :
    IsStronglyPredictable ℱ (variancePriceOfRisk lam V) :=
  isStronglyPredictable_comp (f := fun (_ : ℝ≥0) (x : ℝ) ↦ lam * √x)
    (by fun_prop : Measurable (Function.uncurry fun (_ : ℝ≥0) (x : ℝ) ↦ lam * √x))
    (IsScalarSDESolution.adapted hV) (fun ω ↦ IsScalarSDESolution.continuous hV ω)

/-! ### The Girsanov measure of the market price of variance risk -/

/-- **The Girsanov measure of the market price of variance risk `λ√V`** at horizon `T`:
`Q = Z_T·μ` for the Doléans density `Z_T = exp(−λ∫₀ᵀ √V dB − ½λ²∫₀ᵀ V ds)` of the Itô integral
of `λ√V`. It is a probability measure under Novikov's bound
(`isProbabilityMeasure_varianceGirsanovMeasure`), and equivalent to `μ` since `Z_T > 0`. -/
def varianceGirsanovMeasure (hB : IsFilteredPreBrownian B ℱ μ) (T : ℝ≥0) (lam : ℝ)
    (V : ℝ≥0 → Ω → ℝ) (hpred : IsStronglyPredictable ℱ (variancePriceOfRisk lam V))
    (hslice : ∀ᵐ ω ∂μ, Integrable (fun s ↦ variancePriceOfRisk lam V s ω ^ 2)
      (timeMeasure.restrict (Set.Ioc (0 : ℝ≥0) T)))
    (hNov : ∫⁻ ω, ENNReal.ofReal (Real.exp (2⁻¹ *
      ∫ s in Set.Ioc (0 : ℝ≥0) T, variancePriceOfRisk lam V s ω ^ 2 ∂timeMeasure)) ∂μ ≠ ⊤) :
    Measure Ω :=
  let φ : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ) :=
    (memLp_trim_of_novikov T hpred hslice hNov).toLp
      (Function.uncurry (variancePriceOfRisk lam V))
  μ.withDensity fun ω ↦ ENNReal.ofReal
    (contDoleansExp (⇑(itoIntegralCLM hB T φ)) (variancePriceOfRisk lam V) T ω)

/-- The Girsanov measure of the market price of variance risk is a probability measure, under
Novikov's bound `E exp(½∫₀ᵀ (λ√V)² ds) < ∞`. On a pathwise bounded variance (a stopped
variance, a deterministic variance) the bound holds with room to spare. -/
theorem isProbabilityMeasure_varianceGirsanovMeasure (hB : IsFilteredPreBrownian B ℱ μ)
    (T : ℝ≥0) (lam : ℝ) (V : ℝ≥0 → Ω → ℝ)
    (hpred : IsStronglyPredictable ℱ (variancePriceOfRisk lam V))
    (hslice : ∀ᵐ ω ∂μ, Integrable (fun s ↦ variancePriceOfRisk lam V s ω ^ 2)
      (timeMeasure.restrict (Set.Ioc (0 : ℝ≥0) T)))
    (hNov : ∫⁻ ω, ENNReal.ofReal (Real.exp (2⁻¹ *
      ∫ s in Set.Ioc (0 : ℝ≥0) T, variancePriceOfRisk lam V s ω ^ 2 ∂timeMeasure)) ∂μ ≠ ⊤) :
    IsProbabilityMeasure (varianceGirsanovMeasure hB T lam V hpred hslice hNov) := by
  let φ : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ) :=
    (memLp_trim_of_novikov T hpred hslice hNov).toLp
      (Function.uncurry (variancePriceOfRisk lam V))
  exact isProbabilityMeasure_withDensity_of_novikov hB T hpred φ
    (memLp_trim_of_novikov T hpred hslice hNov).coeFn_toLp hNov

/-- **Girsanov's theorem at the market price of variance risk**: under
`Q = varianceGirsanovMeasure`, the drift-corrected process `B + λ∫₀^{·∧T} √V ds` is a
pre-Brownian motion of the same filtration. -/
theorem isFilteredPreBrownian_varianceGirsanovBrownian (hB : IsFilteredPreBrownian B ℱ μ)
    (T : ℝ≥0) (lam : ℝ) (V : ℝ≥0 → Ω → ℝ)
    (hpred : IsStronglyPredictable ℱ (variancePriceOfRisk lam V))
    (hslice : ∀ᵐ ω ∂μ, Integrable (fun s ↦ variancePriceOfRisk lam V s ω ^ 2)
      (timeMeasure.restrict (Set.Ioc (0 : ℝ≥0) T)))
    (hNov : ∫⁻ ω, ENNReal.ofReal (Real.exp (2⁻¹ *
      ∫ s in Set.Ioc (0 : ℝ≥0) T, variancePriceOfRisk lam V s ω ^ 2 ∂timeMeasure)) ∂μ ≠ ⊤) :
    IsFilteredPreBrownian (BthetaPred B (variancePriceOfRisk lam V) T) ℱ
      (varianceGirsanovMeasure hB T lam V hpred hslice hNov) := by
  let φ : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ) :=
    (memLp_trim_of_novikov T hpred hslice hNov).toLp
      (Function.uncurry (variancePriceOfRisk lam V))
  exact isFilteredPreBrownian_of_novikov hB T hpred φ
    (memLp_trim_of_novikov T hpred hslice hNov).coeFn_toLp hNov

/-! ### The integrator shift under the change of measure -/

omit mΩ in
/-- A process with continuous paths is bounded on each path over each compact interval. -/
private theorem exists_pathBound {f : ℝ≥0 → Ω → ℝ} (h : ∀ ω, Continuous fun s ↦ f s ω)
    (t : ℝ≥0) (ω : Ω) : ∃ C : ℝ, ∀ s ≤ t, |f s ω| ≤ C := by
  have himg : IsCompact ((fun x ↦ |f x ω|) '' (Set.Icc (0 : ℝ≥0) t)) :=
    isCompact_Icc.image (h ω).abs
  obtain ⟨C, hC⟩ := himg.bddAbove
  exact ⟨C, fun s hs ↦ hC ⟨s, ⟨⟨zero_le, hs⟩, by rfl⟩⟩⟩

/-- A pathwise-continuous function that vanishes at every rational time of `[0, T]` vanishes at
every time of `[0, T]`. -/
private theorem eqOn_of_eqOn_rat {d : ℝ≥0 → ℝ} {T : ℝ≥0} (hd : ContinuousOn d (Set.Icc 0 T))
    (hrat : ∀ (q : ℚ) (_hq0 : 0 ≤ (q : ℝ)) (_hqT : (q : ℝ) ≤ (T : ℝ)),
      d (Real.toNNReal (q : ℝ)) = 0)
    {t : ℝ≥0} (ht : t ≤ T) : d t = 0 := by
  by_contra hne
  have hpos : (0 : ℝ) < |d t| := abs_pos.2 hne
  have hcd := hd t ⟨zero_le, ht⟩
  rw [Metric.continuousWithinAt_iff] at hcd
  obtain ⟨δ, hδ, hδd⟩ := hcd (|d t| / 2) (by positivity)
  have hep : (0 : ℝ) < min δ (|d t| / 2) := lt_min hδ (by positivity)
  have ht0 : (0 : ℝ) ≤ (t : ℝ) := t.2
  have hT0 : (0 : ℝ) ≤ (T : ℝ) := T.2
  by_cases h0 : t = 0
  · subst h0
    have hzero := hrat 0 (by norm_num) (by simp)
    exact hne (by simpa using hzero)
  have htp : (0 : ℝ) < (t : ℝ) := by
    refine lt_of_le_of_ne ht0 ?_
    intro hc
    exact h0 (by simpa using hc.symm)
  obtain ⟨q : ℚ, hq1, hq2⟩ := exists_rat_btwn
    (show max ((t : ℝ) - min δ (|d t| / 2)) 0 < min ((t : ℝ) + min δ (|d t| / 2)) ((T : ℝ)) by
      have hlo : max ((t : ℝ) - min δ (|d t| / 2)) 0 < (t : ℝ) := by
        rcases le_or_gt ((t : ℝ) - min δ (|d t| / 2)) 0 with h1 | h1
        · rw [max_eq_right h1]; linarith
        · rw [max_eq_left (le_of_lt h1)]; linarith
      exact lt_of_lt_of_le hlo
        (le_min (le_of_lt (show (t : ℝ) < (t : ℝ) + min δ (|d t| / 2) by linarith)) ht))
  have hq0 : 0 ≤ (q : ℝ) := by linarith [hq1, le_max_right ((t : ℝ) - min δ (|d t| / 2)) 0]
  have hqT : (q : ℝ) ≤ (T : ℝ) :=
    le_of_lt (lt_of_lt_of_le hq2 (min_le_right _ _))
  have hmem : Real.toNNReal (q : ℝ) ∈ Set.Icc ((0 : ℝ≥0)) T :=
    ⟨by positivity, by
      show ((Real.toNNReal (q : ℝ) : ℝ)) ≤ ((T : ℝ≥0) : ℝ)
      rw [Real.coe_toNNReal (q : ℝ) hq0]
      exact hqT⟩
  have hele : min δ (|d t| / 2) ≤ δ := min_le_left δ (|d t| / 2)
  have hqlo : (t : ℝ) - min δ (|d t| / 2) < (q : ℝ) := by
    have h1 := le_max_left ((t : ℝ) - min δ (|d t| / 2)) 0
    linarith
  have hqhi : (q : ℝ) < (t : ℝ) + min δ (|d t| / 2) := by
    have h1 := min_le_left ((t : ℝ) + min δ (|d t| / 2)) ((T : ℝ))
    linarith
  have hclose : |d (Real.toNNReal (q : ℝ)) - d t| < |d t| / 2 := by
    refine hδd (x := Real.toNNReal (q : ℝ)) hmem ?_
    rw [(NNReal.isometry_coe.dist_eq _ _).symm, Real.dist_eq,
      Real.coe_toNNReal (q : ℝ) hq0, abs_lt]
    constructor
    · linarith
    · linarith
  rw [hrat q hq0 hqT, zero_sub, abs_neg] at hclose
  linarith [hpos, hclose]

omit mΩ in
/-- The Riemann–Itô sums of an integrand against the drift-corrected Brownian are the sums
against the original Brownian plus the drift correction, on every path. -/
private theorem riemannσ_bthetaPred {B Bθ θpr g : ℝ≥0 → Ω → ℝ} {u : ℝ≥0} (ω : Ω) (n : ℕ)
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

/-- **The integrator shift at a fixed time**: under `Q`, with `B + ∫θ` a Brownian motion of
the filtration and `Q ≪ μ`, the local Itô integral of an adapted continuous integrand against
the corrected Brownian differs from the original integral by the drift correction `∫₀ᵗ σθ ds`,
outside a `Q`-null set. The sums against the corrected Brownian converge in `Q`-measure, the
sums against the original Brownian in `μ`-measure and hence also in `Q`-measure, and the
correction sums converge on every path, so two subsequences with almost-everywhere convergence
agree. -/
private theorem localItoMod_bthetaPred_add_driftShift_at (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) {T : ℝ≥0} (hT : 0 < (T : ℝ))
    (θpr : ℝ≥0 → Ω → ℝ)
    (hθc : ∀ ω, Continuous fun s ↦ θpr s ω)
    (hθint : ∀ ω, Integrable (fun s ↦ θpr s ω) (timeMeasureT T))
    {σ : ℝ≥0 → Ω → ℝ} (hσ : StronglyAdapted ℱ σ) (hσc : ∀ ω, Continuous fun t ↦ σ t ω)
    (hσL : PathwiseSquareIntegrable ℱ T σ)
    {Q : Measure Ω} [IsProbabilityMeasure Q]
    (hBθQ : IsFilteredPreBrownian (BthetaPred B θpr T) ℱ Q) (hQμ : Q ≪ μ)
    (t : ℝ≥0) (ht : t ≤ T) :
    ∀ᵐ ω ∂Q, localItoMod (μ := Q) hBθQ hσL t ω
      = localItoMod hB hσL t ω + ∫ s in Set.Ioc 0 t, σ s ω * θpr s ω ∂timeMeasure := by
  have hBcθ : ∀ ω, Continuous fun u ↦ BthetaPred B θpr T u ω := fun ω ↦
    continuous_BthetaPred (hBc ω) (hθint ω)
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
    exact ae_iff.2 (hQμ (ae_iff.1 haeμ))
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
    fun k ↦ riemannσ_bthetaPred ω _ (fun v hv ↦ by
      rw [BthetaPred, min_eq_left (hv.trans ht)])
  exact tendsto_nhds_unique (h1c.congr hid) (h2.add hc)


/-- **The integrator shift, all times at once**: under `Q`, with `B + ∫θ` a Brownian motion of
the filtration and `Q ≪ μ`, the local Itô integral of an adapted continuous integrand against
the corrected Brownian differs from the original integral by the drift correction `∫₀ᵗ σθ ds`
simultaneously at every time `t ≤ T`, outside a `Q`-null set. Both integrators have continuous
paths (`localItoMod_continuousOn`), the correction is an integral with a continuous integrand
(`continuousOn_setIntegral_Ioc`), and the fixed-time statement holds at every rational time, so
the difference — continuous in `t`, zero on a dense set of times — vanishes identically. -/
private theorem localItoMod_bthetaPred_add_driftShift (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) {T : ℝ≥0} (hT : 0 < (T : ℝ))
    (θpr : ℝ≥0 → Ω → ℝ)
    (hθc : ∀ ω, Continuous fun s ↦ θpr s ω)
    (hθint : ∀ ω, Integrable (fun s ↦ θpr s ω) (timeMeasureT T))
    {σ : ℝ≥0 → Ω → ℝ} (hσ : StronglyAdapted ℱ σ) (hσc : ∀ ω, Continuous fun t ↦ σ t ω)
    (hσL : PathwiseSquareIntegrable ℱ T σ)
    {Q : Measure Ω} [IsProbabilityMeasure Q]
    (hBθQ : IsFilteredPreBrownian (BthetaPred B θpr T) ℱ Q) (hQμ : Q ≪ μ) :
    ∀ᵐ ω ∂Q, ∀ t ≤ T, localItoMod (μ := Q) hBθQ hσL t ω
      = localItoMod hB hσL t ω + ∫ s in Set.Ioc 0 t, σ s ω * θpr s ω ∂timeMeasure := by
  have hBcθ : ∀ ω, Continuous fun u ↦ BthetaPred B θpr T u ω := fun ω ↦
    continuous_BthetaPred (hBc ω) (hθint ω)
  have hcQ : ∀ᵐ ω ∂Q, ContinuousOn (fun t : ℝ≥0 ↦ localItoMod (μ := Q) hBθQ hσL t ω)
      (Set.Icc 0 T) := FilteredIto.LocalIto.localItoMod_continuousOn hBθQ hBcθ hσL
  have hcμ : ∀ᵐ ω ∂Q, ContinuousOn (fun t : ℝ≥0 ↦ localItoMod hB hσL t ω) (Set.Icc 0 T) :=
    ae_iff.2 (hQμ (ae_iff.1 (FilteredIto.LocalIto.localItoMod_continuousOn hB hBc hσL)))
  have hcorrC : ∀ ω : Ω, ContinuousOn
      (fun t : ℝ≥0 ↦ ∫ s in Set.Ioc 0 t, σ s ω * θpr s ω ∂timeMeasure) (Set.Icc 0 T) := by
    intro ω
    refine continuousOn_setIntegral_Ioc
      (ItoIntegralL2.integrableOn_Ioc_of_continuousOn ?_)
    exact ((hσc ω).mul (hθc ω)).continuousOn
  have hrats : ∀ (q : ℚ), 0 ≤ (q : ℝ) → (q : ℝ) ≤ (T : ℝ) → ∀ᵐ ω ∂Q,
      localItoMod (μ := Q) hBθQ hσL (Real.toNNReal (q : ℝ)) ω
        = localItoMod hB hσL (Real.toNNReal (q : ℝ)) ω
          + ∫ s in Set.Ioc 0 (Real.toNNReal (q : ℝ)), σ s ω * θpr s ω ∂timeMeasure :=
    fun q hq0 hqT ↦ localItoMod_bthetaPred_add_driftShift_at hB hBc hT θpr hθc hθint hσ hσc
      hσL hBθQ hQμ _ (NNReal.coe_le_coe.1 ((Real.coe_toNNReal (q : ℝ) hq0).trans_le hqT))
  have hgoodRats : ∀ᵐ ω ∂Q, ∀ (q : ℚ), 0 ≤ (q : ℝ) → (q : ℝ) ≤ (T : ℝ) →
      localItoMod (μ := Q) hBθQ hσL (Real.toNNReal (q : ℝ)) ω
        = localItoMod hB hσL (Real.toNNReal (q : ℝ)) ω
          + ∫ s in Set.Ioc 0 (Real.toNNReal (q : ℝ)), σ s ω * θpr s ω ∂timeMeasure := by
    rw [ae_iff]
    refine measure_mono_null ?_
      (measure_iUnion_null_iff.2 fun
        q : {q : ℚ // 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ (T : ℝ)} ↦
          ae_iff.1 (hrats q.1 q.2.1 q.2.2))
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    push Not at hω
    obtain ⟨q, hq0, hqT, hn⟩ := hω
    exact ⟨⟨q, ⟨hq0, hqT⟩⟩, hn⟩
  filter_upwards [hcQ, hcμ, hgoodRats] with ω hcQω hcμω hratsω t ht
  have hd : ContinuousOn
      (fun u : ℝ≥0 ↦ localItoMod (μ := Q) hBθQ hσL u ω - localItoMod hB hσL u ω
        - ∫ s in Set.Ioc 0 u, σ s ω * θpr s ω ∂timeMeasure) (Set.Icc 0 T) :=
    (hcQω.sub hcμω).sub (hcorrC ω)
  have hzero := eqOn_of_eqOn_rat hd (fun q hq0 hqT ↦ by
    have hq := hratsω q hq0 hqT
    linarith) ht
  linarith

/-! ### The variance process under the measure change -/

/-- The market price of variance risk has continuous paths when the variance does. -/
theorem continuous_variancePriceOfRisk {hB : IsFilteredPreBrownian B ℱ μ}
    (hV : IsSquareRootDiffusion (IsBrownianFamily.singleton hB) κ θ (fun _ : Unit ↦ ξ) T
      (fun _ ↦ v₀) V) (ω : Ω) :
    Continuous fun s ↦ variancePriceOfRisk lam V s ω := by
  simp only [variancePriceOfRisk_def]
  exact (continuous_const.mul Real.continuous_sqrt).comp (IsScalarSDESolution.continuous hV ω)

/-- The volatility-scaled integrand `ξ√V` of a square-root diffusion is adapted. -/
theorem stronglyAdapted_sqrtDiffusion {hB : IsFilteredPreBrownian B ℱ μ}
    (hV : IsSquareRootDiffusion (IsBrownianFamily.singleton hB) κ θ (fun _ : Unit ↦ ξ) T
      (fun _ ↦ v₀) V) :
    StronglyAdapted ℱ fun s ω ↦ ξ * √(V s ω) := fun t ↦
  (continuous_const.mul Real.continuous_sqrt).comp_stronglyMeasurable
    (IsScalarSDESolution.adapted hV t)

/-- **The variance process under the market price of variance risk** (Bagaria ch. 21
Calc 21.10): under any measure `Q ≪ μ` for which the drift-corrected process `B + λ∫√V` is a
Brownian motion of the same filtration — in particular under the Girsanov measure
`varianceGirsanovMeasure` — `V` still solves the square-root diffusion driven by that
`Q`-Brownian, with the risk-adjusted speed and level

  `κ^Q = κ + λη`,   `θ^Q = κθ / κ^Q`,

and the same volatility `η`. For `κη < 0` the adjusted level is higher than `θ`: the premium
the market charges for variance risk shows up as a level shift, not a shape change. -/
theorem isSquareRootDiffusion_varianceGirsanovMeasure {Q : Measure Ω} [IsProbabilityMeasure Q]
    (hB : IsFilteredPreBrownian B ℱ μ) (hBc : ∀ ω, Continuous fun t ↦ B t ω)
    {T : ℝ≥0} (hT : 0 < (T : ℝ)) (hκQ : κ + lam * ξ ≠ 0) (hκθ : 0 ≤ κ * θ)
    (hy₀ : ∀ᵐ _ω ∂μ, 0 ≤ v₀)
    (hV : IsSquareRootDiffusion (IsBrownianFamily.singleton hB) κ θ (fun _ : Unit ↦ ξ) T
      (fun _ ↦ v₀) V)
    (hBQ : IsFilteredPreBrownian (BthetaPred B (variancePriceOfRisk lam V) T) ℱ Q)
    (hQμ : Q ≪ μ) :
    IsSquareRootDiffusion (IsBrownianFamily.singleton hBQ) (κ + lam * ξ)
      (κ * θ / (κ + lam * ξ)) (fun _ : Unit ↦ ξ) T (fun _ ↦ v₀) V := by
  obtain ⟨hVad, hVc, hVdr, hVdf, hVeq⟩ := id hV
  have hθc : ∀ ω, Continuous fun s ↦ variancePriceOfRisk lam V s ω :=
    continuous_variancePriceOfRisk (hB := hB) hV
  have hθint : ∀ ω, Integrable (fun s ↦ variancePriceOfRisk lam V s ω) (timeMeasureT T) :=
    fun ω ↦ ItoIntegralL2.integrableOn_Ioc_of_continuousOn (hθc ω).continuousOn
  have hσ : StronglyAdapted ℱ fun s ω ↦ ξ * √(V s ω) := fun t ↦
    (continuous_const.mul Real.continuous_sqrt).comp_stronglyMeasurable
      (IsScalarSDESolution.adapted hV t)
  have hσc : ∀ ω, Continuous fun t ↦ ξ * √(V t ω) := fun ω ↦
    (continuous_const.mul Real.continuous_sqrt).comp (IsScalarSDESolution.continuous hV ω)
  have hσL : PathwiseSquareIntegrable ℱ T fun s ω ↦ ξ * √(V s ω) :=
    hVdf () ()
  have hshift := localItoMod_bthetaPred_add_driftShift hB hBc hT (variancePriceOfRisk lam V)
    hθc hθint hσ hσc hσL hBQ hQμ
  -- the physical-measure equation, with the unit-family sum collapsed
  have heqμ : ∀ᵐ ω ∂μ, ∀ t ≤ T, V t ω = v₀
      + ∫ s in Set.Ioc 0 t, κ * (θ - V s ω) ∂timeMeasure
      + localItoMod hB (hVdf () ()) t ω := by
    filter_upwards [hVeq] with ω hω t ht
    have h := hω t ht ()
    beta_reduce at h
    simp only [Finset.univ_unique, Finset.sum_singleton] at h
    exact h
  -- the adjusted drift equals the physical drift plus the risk premium on the integrand
  have hdrift : ∀ (_i : Unit) ω, IntegrableOn
      (fun s ↦ (κ + lam * ξ) * (κ * θ / (κ + lam * ξ) - V s ω)) (Set.Ioc 0 T) timeMeasure := by
    intro _i ω
    have hEq : (fun s : ℝ≥0 ↦ (κ + lam * ξ) * (κ * θ / (κ + lam * ξ) - V s ω))
        = fun s : ℝ≥0 ↦ κ * (θ - V s ω) - lam * ξ * V s ω := by
      funext s
      field_simp
      ring
    rw [hEq]
    exact (hVdr () ω).sub
      ((IsScalarSDESolution.integrableOn hV T ω).const_mul (lam * ξ))
  refine ⟨hVad, hVc, hdrift, hVdf, ?_⟩
  have heqQ : ∀ᵐ ω ∂Q, ∀ t ≤ T, V t ω = v₀
      + ∫ s in Set.Ioc 0 t, κ * (θ - V s ω) ∂timeMeasure
      + localItoMod hB (hVdf () ()) t ω :=
    ae_iff.2 (hQμ (ae_iff.1 heqμ))
  have hVposQ : ∀ᵐ ω ∂Q, ∀ t ≤ T, 0 ≤ V t ω :=
    ae_iff.2 (hQμ (ae_iff.1
      (IsSquareRootDiffusion.ae_forall_nonneg (fun (_ : Unit) ω ↦ hBc ω) hV hκθ hy₀)))
  filter_upwards [heqQ, hshift, hVposQ] with ω heqω hshω hωpos t ht i
  have h1 := heqω t ht
  simp only [Finset.univ_unique, Finset.sum_singleton]
  show V t ω = v₀ + ∫ s in Set.Ioc 0 t,
      (κ + lam * ξ) * (κ * θ / (κ + lam * ξ) - V s ω) ∂timeMeasure
    + localItoMod hBQ (hVdf () ()) t ω
  have hEq : ∫ s in Set.Ioc 0 t, κ * (θ - V s ω) ∂timeMeasure
      = ∫ s in Set.Ioc 0 t, (κ + lam * ξ) * (κ * θ / (κ + lam * ξ) - V s ω) ∂timeMeasure
        + ∫ s in Set.Ioc 0 t, ξ * √(V s ω) * variancePriceOfRisk lam V s ω ∂timeMeasure := by
    have hcorrC : ∫ s in Set.Ioc 0 t, ξ * √(V s ω) * variancePriceOfRisk lam V s ω ∂timeMeasure
        = ∫ s in Set.Ioc 0 t, lam * ξ * V s ω ∂timeMeasure :=
      setIntegral_congr_fun measurableSet_Ioc (fun s hs ↦ by
        have hs0 : 0 ≤ V s ω := hωpos s (le_trans hs.2 ht)
        calc ξ * √(V s ω) * variancePriceOfRisk lam V s ω
            = lam * (ξ * (√(V s ω) * √(V s ω))) := by
              rw [variancePriceOfRisk_def]; ring
          _ = lam * (ξ * V s ω) := by rw [Real.mul_self_sqrt hs0]
          _ = lam * ξ * V s ω := by ring)
    rw [hcorrC, ← integral_add
      ((hdrift () ω).mono_set (Set.Ioc_subset_Ioc_right ht))
      ((IsScalarSDESolution.integrableOn hV t ω).const_mul (lam * ξ))]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    have hadj : (κ + lam * ξ) * (κ * θ / (κ + lam * ξ) - V s ω)
        = κ * (θ - V s ω) - lam * ξ * V s ω := by
      field_simp
      ring
    rw [hadj]
    ring
  rw [hshω t ht, h1, hEq]
  linarith

end MathFinLib.Heston
