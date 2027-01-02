/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Models.Rates.GaussianShortRateSDE
public import MathFinLib.Models.Rates.HJMExpVol
public import MathFinLib.Probability.Brownian.Ito.Filtered.ItoDifferentialDrift

/-!
# The short rate of a Heath–Jarrow–Morton model

In an HJM model the short rate is the value of the forward curve at its short end, `r_t = f(t,t)`.
If the initial curve, the drift `α(s,T)` and the volatility `σ(s,T)` are differentiable in the
maturity `T`, with integrable derivatives, and the paths of `r` and of the Brownian motion are
continuous, then `r` is an Itô process:

`dr_t = (∂_T f(t,t) + α(t,t)) dt + σ(t,t) dB_t`.

The date and the maturity move together in `f(t,t)`. The change of the date gives `α(t,t) dt` and
`σ(t,t) dB_t`, the change of the maturity gives the slope `∂_T f(t,t) dt`. The proof exchanges the
integral over maturities with the time integral and with the Itô integral (the stochastic Fubini
theorem). Under the drift condition `α(s,u) = σ(s,u) σ*(s,u)` the term `α(t,t)` is zero, and the
short rate drifts at the slope of the forward curve.

The derivatives are taken in integrated form: the coefficients are absolutely continuous in the
maturity. Then, for each `t ≤ T`, almost surely `f(t,T) = f(t,t) + ∫_t^T ∂_T f(t,u) du`, and `∂_T f`
is a density, fixed up to a null set of maturities. `HJMModel.IsFwdDeriv` says which process `D` is
a version of it, by its value `f₀'(u) + ∫ α'(s,u) ds + ∫ σ'(s,u) dB_s`. The model determines
`f(t,T)` only up to a null set for each `t` and `T`, so the continuity of the short rate is a
hypothesis.

For the Ho–Lee model the identification needs no null set. On the initial curve
`f₀(u) = r₀ + ∫₀ᵘ θ − σ² u²/2`, with `θ` continuous, the short rate of the HJM model is, on every
path, the solution of `dr = θ(t) dt + σ dB`, and `HoLee.bondRate` is its integral almost surely.
For an exponential volatility with `κ > 0`, the drift condition and the initial curve induced by a
Hull–White model, `HJMModel.HasExponentialVol.shortRate_sde` identifies the short rate with the
Hull–White one, date by date.

One Brownian motion with continuous paths drives the curve, and the measure is taken as given.

## Main definitions

* `HJMModel.HasMaturityDeriv`: the coefficients are differentiable in the maturity.
* `HJMModel.IsFwdDeriv`: a version of the maturity derivative of the forward curve.

## Main results

* `HJMModel.HasMaturityDeriv.exists_isFwdDeriv_min`,
  `HJMModel.HasMaturityDeriv.exists_isFwdDeriv_diag`: the maturity derivative of the curve exists,
  at a fixed date and on the diagonal.
* `HJMModel.HasMaturityDeriv.fwd_eq_add_integral`: the curve is the integral of its derivative.
* `HJMModel.HasMaturityDeriv.integrableOn_drift_diag`,
  `HJMModel.HasMaturityDeriv.memLp_vol_diag`: the coefficients on the diagonal.
* `HJMModel.HasMaturityDeriv.hasItoDifferential_shortRate`: the differential of the short rate.
* `HJMModel.HasMaturityDeriv.hasItoDifferential_shortRate_of_drift_eq`: the same under the drift
  condition.
* `HJMModel.exists_hasMaturityDeriv_of_det`: deterministic coefficients with continuous derivatives.
* `hoLee_shortRate_eq_gaussRatePath`, `hoLee_isScalarSDESolution_shortRate`,
  `hoLee_integratedRate_ae_eq_bondRate`: the HJM model and the short-rate model of Ho and Lee.
* `hoLee_hasMaturityDeriv`, `hoLee_hasItoDifferential_shortRate`: the Ho–Lee coefficients, and the
  Ho–Lee short rate for any continuous initial curve that is absolutely continuous on `[0,H]`.
* `tenorVol_exists_hasMaturityDeriv`, `expVol_exists_hasMaturityDeriv`: the volatilities `g(u-s)`
  and `σ e^{-κ(u-s)}`.

## References

* [Heath–Jarrow–Morton, *Bond pricing and the term structure*][HeathJarrowMorton1992], §3
* [T. Ho and S.-B. Lee, *Term structure movements and pricing interest rate contingent
  claims*][HoLee1986]
* [D. Brigo and F. Mercurio, *Interest Rate Models --- Theory and Practice*][BrigoMercurio2006],
  §5.1–5.2
* [M. Veraar, *The stochastic Fubini theorem revisited*][Veraar2012], Thm 2.2

## Tags

Heath–Jarrow–Morton, short rate, forward rate, Ho–Lee model, stochastic differential equation,
stochastic Fubini theorem, JEL E43, MSC 60H05, MSC 91G30
-/

@[expose] public section

open MathFinLib.ItoIntegralL2 (natFiltration timeMeasure)
open MathFinLib.FilteredIto
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal

namespace MathFinLib
namespace HJM

open ItoIntegralL2 StochasticFubini

namespace HJMModel

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsMeasurablePathPreBrownian B μ} {H : ℝ≥0}
  (M : HJMModel μ hB H)

/-- **The initial curve, the drift and the volatility are differentiable in the maturity, with
integrable derivatives** `f₀' = ∂_T f(0,·)`, `α' = ∂_T α`, `σ' = ∂_T σ`. Differentiability is used
in its integrated form, so the coefficients are absolutely continuous in the maturity. The
derivative of the volatility enters through the classes `φ u` of `s ↦ 𝟙_{s < u} σ'(s,u)` in
`L²(dt ⊗ μ)`, whose norms are integrable over the maturities `u ∈ (0,H]`. -/
structure HasMaturityDeriv (f₀' : ℝ≥0 → Ω → ℝ) (α' σ' : ℝ≥0 → ℝ≥0 → Ω → ℝ)
    (φ : ℝ≥0 → Lp ℝ 2 (trimMeasureT (μ := μ) H (natFiltration hB.measurable))) : Prop where
  measurable_initial : Measurable fun q : ℝ≥0 × Ω ↦ f₀' q.1 q.2
  measurable_drift : Measurable fun q : ℝ≥0 × ℝ≥0 × Ω ↦ α' q.1 q.2.1 q.2.2
  /-- `f(0,T) = f(0,0) + ∫₀ᵀ f₀'(u) du`. -/
  initial_eq : ∀ T ≤ H, ∀ᵐ ω ∂μ,
    M.fwd 0 T ω = M.fwd 0 0 ω + ∫ u in Ioc 0 T, f₀' u ω ∂timeMeasure
  integrable_initial : ∀ᵐ ω ∂μ, IntegrableOn (fun u ↦ f₀' u ω) (Ioc 0 H) timeMeasure
  /-- `α(s,T) = α(s,s) + ∫_s^T α'(s,u) du`. -/
  drift_eq : ∀ᵐ ω ∂μ, ∀ s T, s ≤ T → T ≤ H →
    M.drift s T ω = M.drift s s ω + ∫ u in Ioc s T, α' s u ω ∂timeMeasure
  integrable_drift : ∀ᵐ ω ∂μ, IntegrableOn (fun p : ℝ≥0 × ℝ≥0 ↦ α' p.1 p.2 ω)
    (Ioc 0 H ×ˢ Ioc 0 H) (timeMeasure.prod timeMeasure)
  /-- `σ(s,T) = σ(s,s) + ∫_s^T σ'(s,u) du`. -/
  vol_eq : ∀ T ≤ H, ∀ᵐ p ∂trimMeasureT (μ := μ) H (natFiltration hB.measurable), p.1 ≤ T →
    M.vol p.1 T p.2 = M.vol p.1 p.1 p.2 + ∫ u in Ioc p.1 T, σ' p.1 u p.2 ∂timeMeasure
  /-- `φ u` is the class of `s ↦ 𝟙_{s < u} σ'(s,u)`. -/
  volDeriv_ae : ∀ᵐ u ∂timeMeasureT H, ⇑(φ u) =ᵐ[trimMeasureT (μ := μ) H (natFiltration
      hB.measurable)]
    fun p ↦ (Ioi p.1).indicator (fun w ↦ σ' p.1 w p.2) u
  jointIntegrable_volDeriv : JointIntegrable
    (fun u (p : ℝ≥0 × Ω) ↦ (Ioi p.1).indicator (fun w ↦ σ' p.1 w p.2) u) (timeMeasureT H)
    (trimMeasureT (μ := μ) H (natFiltration hB.measurable))
  integrable_volDeriv : Integrable φ (timeMeasureT H)

/-- **`D u` is the maturity derivative `∂_T f(τ u, T)` at `T = u`**, for almost every maturity
`u ∈ (0,H]`, given by its formula in the derivatives of the coefficients:

`D u = f₀'(u) + ∫₀^{τ u} α'(s,u) ds + ∫₀^{τ u} σ'(s,u) dB_s` almost surely,

in a version that is jointly measurable in `(u,ω)`. With `τ u = min u t` it is the derivative of the
curve at time `t`, for maturities `u ≥ t` (`fwd_eq_add_integral`), and with `τ u = u` it is the
derivative on the diagonal, `∂_T f(u,u)`. This reading supposes that `f₀'`, `α'` and `φ` are the
derivatives of the coefficients of the model (`HasMaturityDeriv`). -/
def IsFwdDeriv (_M : HJMModel μ hB H) (f₀' : ℝ≥0 → Ω → ℝ) (α' : ℝ≥0 → ℝ≥0 → Ω → ℝ)
    (φ : ℝ≥0 → Lp ℝ 2 (trimMeasureT (μ := μ) H (natFiltration hB.measurable))) (τ : ℝ≥0 → ℝ≥0)
    (D : ℝ≥0 → Ω → ℝ) : Prop :=
  (Measurable fun q : ℝ≥0 × Ω ↦ D q.1 q.2) ∧ ∀ᵐ u ∂timeMeasureT H, D u =ᵐ[μ] fun ω ↦
    f₀' u ω + ∫ s in Ioc 0 (τ u), α' s u ω ∂timeMeasure
      + itoProcessCLM (hB.isFilteredPreBrownian hB.measurable) H (τ u) (φ u) ω

/-- The integral over `(0,T]` of a function switched on after `s` is the integral over `(s,T]`. -/
private lemma integral_indicator_Ioi (g : ℝ≥0 → ℝ) (s T : ℝ≥0) :
    ∫ u in Ioc 0 T, (Ioi s).indicator g u ∂timeMeasure = ∫ u in Ioc s T, g u ∂timeMeasure := by
  rw [setIntegral_indicator measurableSet_Ioi, Ioc_inter_Ioi, max_eq_right zero_le]

/-- `u ↦ ∫₀^{u ∧ t} α'(s,u) ds` is jointly measurable. -/
private lemma measurable_driftIntegral {α' : ℝ≥0 → ℝ≥0 → Ω → ℝ}
    (hα : Measurable fun q : ℝ≥0 × ℝ≥0 × Ω ↦ α' q.1 q.2.1 q.2.2) (t : ℝ≥0) :
    Measurable fun q : ℝ≥0 × Ω ↦ ∫ s in Ioc 0 (min q.1 t), α' s q.1 q.2 ∂timeMeasure := by
  have hS : MeasurableSet {x : (ℝ≥0 × Ω) × ℝ≥0 | x.2 ∈ Ioc 0 (min x.1.1 t)} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd ((measurable_fst.comp measurable_fst).min measurable_const))
  have hg : Measurable ({x : (ℝ≥0 × Ω) × ℝ≥0 | x.2 ∈ Ioc 0 (min x.1.1 t)}.indicator
      fun x ↦ α' x.2 x.1.1 x.1.2) :=
    (hα.comp (measurable_snd.prodMk measurable_fst)).indicator hS
  convert (hg.stronglyMeasurable.integral_prod_right' (ν := timeMeasure)).measurable using 1
  funext q
  rw [← integral_indicator measurableSet_Ioc]
  rfl

namespace HasMaturityDeriv

variable {M} {f₀' : ℝ≥0 → Ω → ℝ} {α' σ' : ℝ≥0 → ℝ≥0 → Ω → ℝ}
  {φ : ℝ≥0 → Lp ℝ 2 (trimMeasureT (μ := μ) H (natFiltration hB.measurable))} {D : ℝ≥0 → Ω → ℝ}
  (h : M.HasMaturityDeriv f₀' α' σ' φ)
include h

/-- The class `φ u` vanishes after `u`, so its Itô integral stops there. -/
private lemma itoProcessCLM_min {t : ℝ≥0} (ht : t ≤ H) :
    ∀ᵐ u ∂timeMeasureT H, itoProcessCLM (hB.isFilteredPreBrownian hB.measurable) H (min u t) (φ u)
      = itoProcessCLM (hB.isFilteredPreBrownian hB.measurable) H t (φ u) := by
  filter_upwards [h.volDeriv_ae] with u hu
  rcases le_total t u with htu | hut
  · rw [min_eq_right htu]
  have h0 : ∀ᵐ p ∂trimMeasureT (μ := μ) H (natFiltration hB.measurable), u < p.1 → φ u p = 0 := by
    filter_upwards [hu] with p hp hup
    rw [hp, indicator_of_notMem (notMem_Ioi.2 hup.le)]
  rw [min_eq_left hut,
    ← itoIntegralCLM_eq_itoProcessCLM_of_vanishes_after _ H u (hut.trans ht) (φ u) h0,
    ← itoIntegralCLM_eq_itoProcessCLM_of_vanishes_after _ H t ht (φ u)
      (h0.mono fun p hp h1 ↦ hp (hut.trans_lt h1))]

/-- The drift on the diagonal is integrable. -/
theorem integrableOn_drift_diag :
    ∀ᵐ ω ∂μ, IntegrableOn (fun s ↦ M.drift s s ω) (Ioc 0 H) timeMeasure := by
  filter_upwards [h.drift_eq, h.integrable_drift] with ω h1 h2
  refine ((M.drift_integrable H ω).sub (integral_integral_Ioc_min_swap
    (a := fun v w ↦ α' v w ω) le_rfl h2).2.2).congr_fun (fun s hs ↦ ?_) measurableSet_Ioc
  simp only [Pi.sub_apply]
  rw [h1 s H hs.2 le_rfl, add_sub_cancel_right]

/-- The volatility on the diagonal is square integrable. -/
theorem memLp_vol_diag : MemLp (Function.uncurry fun s ω ↦ M.vol s s ω) 2
    (trimMeasureT (μ := μ) H (natFiltration hB.measurable)) := by
  refine (Lp.memLp (M.volLp H - ∫ u, φ u ∂timeMeasureT H)).ae_eq ?_
  filter_upwards [Lp.coeFn_sub (M.volLp H) (∫ u, φ u ∂timeMeasureT H), M.volLp_ae H,
    coeFn_integral_ae_eq φ h.integrable_volDeriv _ h.jointIntegrable_volDeriv h.volDeriv_ae,
    h.vol_eq H le_rfl, ae_fst_mem_Ioc_trimMeasureT (μ := μ) H (natFiltration hB.measurable)]
    with p h1 h2 h3 h4 h5
  rw [h1, Pi.sub_apply, h2, h3, h4 h5.2, timeMeasureT, integral_indicator_Ioi,
    add_sub_cancel_right]
  rfl

/-- The Itô integral up to `t` of the volatility of maturity `T ≥ t` is that of the volatility on
the diagonal and the integral over the maturities of those of `σ'`. -/
private lemma itoProcessCLM_volLp {t T : ℝ≥0} (ht : t ≤ T) (hT : T ≤ H) :
    itoProcessCLM (hB.isFilteredPreBrownian hB.measurable) H t (M.volLp T)
      = itoProcessCLM (hB.isFilteredPreBrownian hB.measurable) H t (h.memLp_vol_diag.toLp _)
        + ∫ u in Ioc 0 T, itoProcessCLM (hB.isFilteredPreBrownian hB.measurable) H t (φ u)
            ∂timeMeasure := by
  have hle : timeMeasure.restrict (Ioc 0 T) ≤ timeMeasureT H :=
    Measure.restrict_mono_set _ (Ioc_subset_Ioc_right hT)
  have hφ : Integrable φ (timeMeasure.restrict (Ioc 0 T)) := h.integrable_volDeriv.mono_measure hle
  have hj : JointIntegrable
      (fun u (p : ℝ≥0 × Ω) ↦ (Ioi p.1).indicator (fun w ↦ σ' p.1 w p.2) u)
      (timeMeasure.restrict (Ioc 0 T)) (trimMeasureT (μ := μ) H (natFiltration hB.measurable)) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := (natFiltration hB.measurable).predictable
    exact Integrable.mono_measure h.jointIntegrable_volDeriv (Measure.prod_mono hle le_rfl)
  rw [ContinuousLinearMap.integral_comp_comm _ hφ, ← map_add, ← sub_eq_zero, ← map_sub]
  refine itoProcessCLM_eq_zero_of_vanishes_before _ H t (ht.trans hT) _ ?_
  filter_upwards [Lp.coeFn_sub (M.volLp T)
      (h.memLp_vol_diag.toLp _ + ∫ u in Ioc 0 T, φ u ∂timeMeasure),
    Lp.coeFn_add (h.memLp_vol_diag.toLp _) (∫ u in Ioc 0 T, φ u ∂timeMeasure),
    M.volLp_ae T, h.memLp_vol_diag.coeFn_toLp,
    coeFn_integral_ae_eq φ hφ _ hj (ae_mono hle h.volDeriv_ae), h.vol_eq T hT]
    with p h1 h2 h3 h4 h5 h6 hp
  rw [h1, Pi.sub_apply, h2, Pi.add_apply, h3, h4, h5, h6 (hp.trans ht), integral_indicator_Ioi]
  exact sub_self _

/-- **The forward curve through its diagonal.** For `t ≤ T ≤ H`, almost surely

`f(t,T) = f(0,0) + ∫₀ᵗ α(s,s) ds + ∫₀ᵗ σ(s,s) dB_s + ∫₀ᵀ D u du`,

if `D u` is the derivative `∂_T f(u ∧ t, u)` for almost every `u ≤ T`. The path of `D` is integrable
over `(0,T]`. -/
private lemma fwd_eq_of_deriv {t T : ℝ≥0} (ht : t ≤ T) (hT : T ≤ H)
    (hDm : Measurable fun q : ℝ≥0 × Ω ↦ D q.1 q.2)
    (hD : ∀ᵐ u ∂timeMeasure.restrict (Ioc 0 T), D u =ᵐ[μ] fun ω ↦
      f₀' u ω + ∫ s in Ioc 0 (min u t), α' s u ω ∂timeMeasure
        + itoProcessCLM (hB.isFilteredPreBrownian hB.measurable) H (min u t) (φ u) ω) :
    ∀ᵐ ω ∂μ, IntegrableOn (fun u ↦ D u ω) (Ioc 0 T) timeMeasure ∧
      M.fwd t T ω = M.fwd 0 0 ω + ∫ s in Ioc 0 t, M.drift s s ω ∂timeMeasure
        + itoProcessCLM (hB.isFilteredPreBrownian hB.measurable) H t (h.memLp_vol_diag.toLp _) ω
        + ∫ u in Ioc 0 T, D u ω ∂timeMeasure := by
  set I := itoProcessCLM (hB.isFilteredPreBrownian hB.measurable) H t with hI
  have hle : timeMeasure.restrict (Ioc 0 T) ≤ timeMeasureT H :=
    Measure.restrict_mono_set _ (Ioc_subset_Ioc_right hT)
  have hφ : Integrable φ (timeMeasure.restrict (Ioc 0 T)) := h.integrable_volDeriv.mono_measure hle
  have hA := measurable_driftIntegral h.measurable_drift t
  -- the noise of `D`, a jointly measurable version of the family of Itô integrals of `σ'`
  let n : ℝ≥0 → Ω → ℝ := fun u ω ↦
    D u ω - f₀' u ω - ∫ s in Ioc 0 (min u t), α' s u ω ∂timeMeasure
  have hnm : Measurable (Function.uncurry n) := (hDm.sub h.measurable_initial).sub hA
  have hn : ∀ᵐ u ∂timeMeasure.restrict (Ioc 0 T), ⇑(I (φ u)) =ᵐ[μ] n u := by
    filter_upwards [hD, ae_mono hle (h.itoProcessCLM_min (ht.trans hT))] with u h1 h2
    filter_upwards [h1] with ω h3
    simp only [n]
    rw [h3, h2]
    ring
  have hnj := jointIntegrable_of_integrable_lp (fun u ↦ I (φ u)) (I.integrable_comp hφ) n
    hnm.aestronglyMeasurable hn
  have hnI := coeFn_integral_ae_eq (fun u ↦ I (φ u)) (I.integrable_comp hφ) n hnj hn
  filter_upwards [M.fwd_ito T t ht (ht.trans hT), h.initial_eq T hT, h.integrable_initial,
    h.drift_eq, h.integrable_drift, h.integrableOn_drift_diag, hnj.prod_left_ae, hnI,
    Lp.coeFn_add (I (h.memLp_vol_diag.toLp _)) (∫ u in Ioc 0 T, I (φ u) ∂timeMeasure)]
    with ω h1 h2 h3 h4 h5 h6 h7 h8 h9
  obtain ⟨hs, hs1, hs2⟩ := integral_integral_Ioc_min_swap (a := fun v w ↦ α' v w ω) ht
    (h5.mono_set (prod_mono (Ioc_subset_Ioc_right hT) (Ioc_subset_Ioc_right hT)))
  have h3' := h3.mono_set (Ioc_subset_Ioc_right hT)
  have h7' : IntegrableOn (fun u ↦ n u ω) (Ioc 0 T) timeMeasure := h7
  have e (u : ℝ≥0) : D u ω = f₀' u ω + ∫ s in Ioc 0 (min u t), α' s u ω ∂timeMeasure + n u ω := by
    simp only [n]
    ring
  have hdrift : ∫ s in Ioc 0 t, M.drift s T ω ∂timeMeasure
      = ∫ s in Ioc 0 t, M.drift s s ω ∂timeMeasure
        + ∫ w in Ioc 0 T, ∫ v in Ioc 0 (min w t), α' v w ω ∂timeMeasure ∂timeMeasure := by
    rw [hs, ← integral_add (h6.mono_set (Ioc_subset_Ioc_right (ht.trans hT))) hs2]
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ h4 s T (hs.2.trans ht) hT
  have h10 := integral_add (h3'.add hs1) h7'
  simp only [Pi.add_apply] at h10
  simp only [e]
  refine ⟨(h3'.add hs1).add h7', ?_⟩
  rw [h1, h2, hdrift, ← hI, hI, h.itoProcessCLM_volLp ht hT, ← hI, h9, Pi.add_apply, h8,
    h10, integral_add h3' hs1]
  ring

/-- **The maturity derivative of the curve at time `t` exists** in a jointly measurable version,
for `t ≤ H`. -/
theorem exists_isFwdDeriv_min {t : ℝ≥0} (ht : t ≤ H) :
    ∃ D, M.IsFwdDeriv f₀' α' φ (fun u ↦ min u t) D := by
  obtain ⟨f, hf, hfe⟩ := Lp.exists_jointVersion_ae (μ := μ) (ν := timeMeasureT H)
    (F := fun u ↦ itoProcessCLM (hB.isFilteredPreBrownian hB.measurable) H t (φ u))
    ((itoProcessCLM (hB.isFilteredPreBrownian hB.measurable) H t).integrable_comp
      h.integrable_volDeriv).aestronglyMeasurable
  refine ⟨fun u ω ↦ f₀' u ω + ∫ s in Ioc 0 (min u t), α' s u ω ∂timeMeasure + f (u, ω),
    (h.measurable_initial.add (measurable_driftIntegral h.measurable_drift t)).add hf.measurable,
    ?_⟩
  filter_upwards [hfe, h.itoProcessCLM_min ht] with u h1 h2
  filter_upwards [h1] with ω h3
  rw [h2, h3]

/-- **The maturity derivative on the diagonal exists**, `u ↦ ∂_T f(u,u)`. -/
theorem exists_isFwdDeriv_diag : ∃ D, M.IsFwdDeriv f₀' α' φ (fun u ↦ u) D := by
  obtain ⟨D, hDm, hD⟩ := h.exists_isFwdDeriv_min le_rfl
  refine ⟨D, hDm, ?_⟩
  filter_upwards [hD, ae_restrict_mem measurableSet_Ioc] with u h1 h2
  simpa only [min_eq_left h2.2] using h1

/-- **The forward curve is the integral of its maturity derivative**: for `t ≤ T ≤ H`, almost
surely, `f(t,T) = f(t,t) + ∫_t^T ∂_T f(t,u) du`. -/
theorem fwd_eq_add_integral {t T : ℝ≥0} (hD : M.IsFwdDeriv f₀' α' φ (fun u ↦ min u t) D)
    (ht : t ≤ T) (hT : T ≤ H) :
    M.fwd t T =ᵐ[μ] fun ω ↦ M.shortRate t ω + ∫ u in Ioc t T, D u ω ∂timeMeasure := by
  have hle {S : ℝ≥0} (hS : S ≤ H) : timeMeasure.restrict (Ioc 0 S) ≤ timeMeasureT H :=
    Measure.restrict_mono_set _ (Ioc_subset_Ioc_right hS)
  filter_upwards [h.fwd_eq_of_deriv ht hT hD.1 (ae_mono (hle hT) hD.2),
    h.fwd_eq_of_deriv le_rfl (ht.trans hT) hD.1 (ae_mono (hle (ht.trans hT)) hD.2)]
    with ω ⟨h1, h2⟩ ⟨h3, h4⟩
  rw [shortRate, h2, h4, ← Ioc_union_Ioc_eq_Ioc zero_le ht,
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc h3
      (h1.mono_set (Ioc_subset_Ioc_left zero_le))]
  ring

/-- **The short rate of an HJM model has the differential**

`dr = (∂_T f(t,t) + α(t,t)) dt + σ(t,t) dB` on `[0,H]`.

`D` is any version of the maturity derivative of the forward curve on the diagonal. The Brownian
paths are continuous. The path of the short rate is assumed continuous, since the model fixes
`f(t,T)` only up to a null set for each `t` and `T`. No drift condition is assumed. -/
theorem hasItoDifferential_shortRate (hD : M.IsFwdDeriv f₀' α' φ (fun u ↦ u) D)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω)
    (hr : ∀ᵐ ω ∂μ, ContinuousOn (fun t ↦ M.shortRate t ω) (Icc 0 H)) :
    HasItoDifferential (isBrownianFamily_natFiltration hB).nullAugmentation H M.shortRate
      (fun t ω ↦ D t ω + M.drift t t ω) fun _ t ω ↦ M.vol t t ω := by
  have hkey {t : ℝ≥0} (ht : t ≤ H) := h.fwd_eq_of_deriv (D := D) le_rfl ht hD.1 (by
    filter_upwards [ae_mono (Measure.restrict_mono_set _ (Ioc_subset_Ioc_right ht)) hD.2,
      ae_restrict_mem measurableSet_Ioc] with u h1 h2
    simpa only [min_eq_left h2.2] using h1)
  refine .of_forall_ae_eq (hB.isFilteredPreBrownian hB.measurable) hBc (fun t ↦ M.fwd_adapted t t)
      ?_
    h.memLp_vol_diag hr fun t ht ↦ ?_
  · filter_upwards [hkey le_rfl, h.integrableOn_drift_diag] with ω h1 h2 using h1.1.add h2
  · filter_upwards [hkey ht, h.integrableOn_drift_diag] with ω h1 h2
    rw [integral_add h1.1 (h2.mono_set (Ioc_subset_Ioc_right ht)), shortRate, h1.2, shortRate]
    ring

/-- **Under the drift condition the short rate drifts at the slope of the forward curve**:
`dr = ∂_T f(t,t) dt + σ(t,t) dB` on `[0,H]`. The condition `α(s,u) = σ(s,u) σ*(s,u)` gives
`α(s,s) = 0`, because `σ*(s,s) = 0`. The Brownian paths and the short rate are continuous, as in
`hasItoDifferential_shortRate`. -/
theorem hasItoDifferential_shortRate_of_drift_eq (hD : M.IsFwdDeriv f₀' α' φ (fun u ↦ u) D)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω)
    (hr : ∀ᵐ ω ∂μ, ContinuousOn (fun t ↦ M.shortRate t ω) (Icc 0 H))
    (hα : ∀ᵐ ω ∂μ, ∀ s u, s < H → s ≤ u → u ≤ H →
      M.drift s u ω = M.vol s u ω * M.starVol s u ω) :
    HasItoDifferential (isBrownianFamily_natFiltration hB).nullAugmentation H M.shortRate D
      fun _ t ω ↦ M.vol t t ω := by
  refine (h.hasItoDifferential_shortRate hD hBc hr).congr (ae_of_all _ fun _ _ _ ↦ rfl) ?_
    fun _ ↦ ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl
  filter_upwards [hα] with ω h1
  have hH : ∀ᵐ s ∂timeMeasureT H, s ≠ H :=
    ae_restrict_of_ae (by simp [ae_iff])
  filter_upwards [hH, ae_restrict_mem measurableSet_Ioc] with s h2 h3
  rw [h1 s s (lt_of_le_of_ne h3.2 h2) le_rfl h3.2, M.starVol_of_ge le_rfl, mul_zero, add_zero]

end HasMaturityDeriv

/-- **Deterministic coefficients.** If the initial curve, the drift and the volatility are
deterministic, with maturity derivatives `f₀'`, `α'`, `σ'` that are continuous in all variables,
then `HasMaturityDeriv` holds, for some family `φ`. -/
theorem exists_hasMaturityDeriv_of_det {f₀ f₀' : ℝ≥0 → ℝ} {α α' σ σ' : ℝ≥0 → ℝ≥0 → ℝ}
    (hf₀' : Continuous f₀') (hα' : Continuous fun p : ℝ≥0 × ℝ≥0 ↦ α' p.1 p.2)
    (hσ' : Continuous fun p : ℝ≥0 × ℝ≥0 ↦ σ' p.1 p.2)
    (hf : ∀ u ω, M.fwd 0 u ω = f₀ u) (hα : ∀ s u ω, M.drift s u ω = α s u)
    (hσ : ∀ s u ω, M.vol s u ω = σ s u)
    (hfd : ∀ T, f₀ T = f₀ 0 + ∫ u in Ioc 0 T, f₀' u ∂timeMeasure)
    (hαd : ∀ s T, s ≤ T → α s T = α s s + ∫ u in Ioc s T, α' s u ∂timeMeasure)
    (hσd : ∀ s T, s ≤ T → σ s T = σ s s + ∫ u in Ioc s T, σ' s u ∂timeMeasure) :
    ∃ φ, M.HasMaturityDeriv (fun u _ ↦ f₀' u) (fun s u _ ↦ α' s u) (fun s u _ ↦ σ' s u) φ := by
  let k : ℝ≥0 → ℝ≥0 → ℝ := fun u s ↦ (Ioi s).indicator (σ' s) u
  have hkm : Measurable fun q : ℝ≥0 × ℝ≥0 ↦ k q.1 q.2 :=
    (hσ'.measurable.comp (measurable_snd.prodMk measurable_fst)).indicator
      (measurableSet_lt measurable_snd measurable_fst :
        MeasurableSet {q : ℝ≥0 × ℝ≥0 | q.2 < q.1})
  have hkb (u : ℝ≥0) {C : ℝ} {s : ℝ≥0} (h : ‖σ' s u‖ ≤ C) : ‖k u s‖ ≤ C :=
    (norm_indicator_le_norm_self _ _).trans h
  have hk (u : ℝ≥0) : MemLp (k u) 2 (timeMeasureT H) := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 H)
      (f := fun s ↦ σ' s u) (hσ'.comp (continuous_id.prodMk continuous_const)).continuousOn
    exact .of_bound (hkm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable C
      (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ hkb u (hC s ⟨zero_le, hs.2⟩))
  have hK : Integrable (fun u ↦ (hk u).toLp (k u)) (timeMeasureT H) := by
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (s := Icc (0 : ℝ≥0) H ×ˢ Icc (0 : ℝ≥0) H) hσ'.continuousOn
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC (0, 0) ⟨⟨le_rfl, zero_le⟩, ⟨le_rfl, zero_le⟩⟩)
    refine .of_bound (aestronglyMeasurable_toLp_kernel (k := k) hkm hk _)
      (measureUnivNNReal (timeMeasureT H) ^ (2 : ℝ≥0∞).toReal⁻¹ * C)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ Lp.norm_le_of_ae_bound hC0 ?_)
    filter_upwards [(hk u).coeFn_toLp, ae_restrict_mem measurableSet_Ioc] with s h1 h2
    rw [h1]
    exact hkb u (hC (s, u) ⟨⟨zero_le, h2.2⟩, ⟨zero_le, hu.2⟩⟩)
  let E := WienerIntegralIto.timeEmbed (μ := μ) H (natFiltration hB.measurable)
  have hE (u : ℝ≥0) : ⇑(E ((hk u).toLp (k u))) =ᵐ[trimMeasureT (μ := μ) H (natFiltration
      hB.measurable)]
      fun p ↦ k u p.1 := by
    let : MeasurableSpace (ℝ≥0 × Ω) := (natFiltration hB.measurable).predictable
    exact (WienerIntegralIto.coeFn_timeEmbed (μ := μ) (𝓕 := natFiltration hB.measurable) _).trans
      ((WienerIntegralIto.measurePreserving_fst_trimMeasure (μ := μ) H
        (natFiltration hB.measurable)).quasiMeasurePreserving.ae_eq_comp (hk u).coeFn_toLp)
  have hφ : Integrable (fun u ↦ E ((hk u).toLp (k u))) (timeMeasureT H) :=
    E.toContinuousLinearMap.integrable_comp hK
  refine ⟨fun u ↦ E ((hk u).toLp (k u)), {
    measurable_initial := hf₀'.measurable.comp measurable_fst
    measurable_drift := hα'.measurable.comp
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    initial_eq := fun T _ ↦ ae_of_all _ fun ω ↦ by rw [hf, hf, hfd]
    integrable_initial := ae_of_all _ fun _ ↦ integrableOn_Ioc_of_continuousOn hf₀'.continuousOn
    drift_eq := ae_of_all _ fun ω s T hsT _ ↦ by rw [hα, hα, hαd s T hsT]
    integrable_drift := ae_of_all _ fun _ ↦
      (hα'.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    vol_eq := fun T _ ↦ ae_of_all _ fun p hp ↦ by rw [hσ, hσ, hσd p.1 T hp]
    volDeriv_ae := ae_of_all _ hE
    jointIntegrable_volDeriv := ?_
    integrable_volDeriv := hφ }⟩
  let : MeasurableSpace (ℝ≥0 × Ω) := (natFiltration hB.measurable).predictable
  exact jointIntegrable_of_integrable_lp _ hφ _ (hkm.comp (measurable_fst.prodMk
    ((WienerIntegralIto.measurable_fst_predictable (natFiltration hB.measurable)).comp
      measurable_snd))).aestronglyMeasurable (ae_of_all _ hE)

end HJMModel

section Instances

open Rates

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} (hB : IsMeasurablePathPreBrownian B μ)
  (hBc : ∀ ω, Continuous fun t ↦ B t ω) (H : ℝ≥0)

/-! ### The Ho–Lee model -/

section HoLee

variable {θ : ℝ → ℝ} (hθ : Continuous θ) (σ r₀ : ℝ)

/-- **The short rate of the Ho–Lee HJM model is the short rate of the Ho–Lee model**, on every path
and at every time: on the initial curve `hoLeeCurve θ σ r₀`, `f(t,t)` is the path `gaussRatePath` at
mean reversion `κ = 0`. Here `θ` and the Brownian paths are continuous. -/
theorem hoLee_shortRate_eq_gaussRatePath (t : ℝ≥0) (ω : Ω) :
    (hoLee hB hBc H σ (hoLeeCurve θ σ r₀) (continuous_hoLeeCurve hθ σ r₀)).shortRate t ω
      = gaussRatePath θ 0 σ r₀ B t ω := by
  rw [gaussRatePath_eq_add_integral hθ 0 σ r₀ (hBc ω)]
  simp only [zero_mul, sub_zero]
  rw [setIntegral_timeMeasure_Ioc_eq_intervalIntegral zero_le θ]
  change hoLeeFwd σ (hoLeeCurve θ σ r₀) B t t ω = _
  simp only [hoLeeFwd, hoLeeCurve, NNReal.coe_zero]
  ring

/-- **The short rate of the Ho–Lee HJM model solves the Ho–Lee equation** `dr = θ(t) dt + σ dB`,
`r₀ = f(0,0)`, on any horizon, for `θ` and Brownian paths that are continuous. -/
theorem hoLee_isScalarSDESolution_shortRate (T : ℝ≥0) :
    IsScalarSDESolution (.singleton (hB.isFilteredPreBrownian hB.measurable)) (fun t _ ↦ θ t)
      (fun _ _ _ ↦ σ) T (fun _ ↦ r₀)
      (hoLee hB hBc H σ (hoLeeCurve θ σ r₀) (continuous_hoLeeCurve hθ σ r₀)).shortRate := by
  have h := isScalarSDESolution_gaussRatePath (hB.isFilteredPreBrownian hB.measurable) hBc hθ
      0 σ r₀ T
  simp only [zero_mul, sub_zero] at h
  convert h using 1
  exact funext₂ fun t ω ↦ hoLee_shortRate_eq_gaussRatePath hB hBc H hθ σ r₀ t ω

/-- **`HoLee.bondRate` is the integral of the short rate of the HJM model**:
`∫₀ᵀ f(s,s) ds = bondRate T` almost surely. So the discount factors of the two models agree almost
surely, and not only their expectations (`hoLee_integral_discount_eq_shortRate`). Here `θ` and the
Brownian paths are continuous. -/
theorem hoLee_integratedRate_ae_eq_bondRate (T : ℝ≥0) :
    (hoLee hB hBc H σ (hoLeeCurve θ σ r₀) (continuous_hoLeeCurve hθ σ r₀)).integratedRate T
      =ᵐ[μ] HoLee.bondRate hB.toIsPreBrownianReal θ σ r₀ T := by
  filter_upwards [setIntegral_gaussRatePath_ae_eq_bondRate hB hBc
      hθ σ r₀ T] with ω h
  rw [← h]
  exact integral_congr_ae (ae_of_all _ fun s ↦
    hoLee_shortRate_eq_gaussRatePath hB hBc H hθ σ r₀ s ω)

end HoLee

section InitialCurve

variable {H} (σ : ℝ) {f₀ f₀' : ℝ≥0 → ℝ} (hf₀ : Continuous f₀) (hf₀' : Measurable f₀')
  (hint : IntegrableOn f₀' (Ioc 0 H) timeMeasure)
  (hfd : ∀ T ≤ H, f₀ T = f₀ 0 + ∫ u in Ioc 0 T, f₀' u ∂timeMeasure)

include hf₀' hint hfd in
/-- The Ho–Lee coefficients are differentiable in the maturity, with `α' = σ²` and `σ' = 0`, for an
absolutely continuous initial curve with derivative `f₀'`. -/
theorem hoLee_hasMaturityDeriv : (hoLee hB hBc H σ f₀ hf₀).HasMaturityDeriv
    (fun u _ ↦ f₀' u) (fun _ _ _ ↦ σ ^ 2) (fun _ _ _ ↦ 0) fun _ ↦ 0 where
  measurable_initial := hf₀'.comp measurable_fst
  measurable_drift := measurable_const
  initial_eq T hT := ae_of_all _ fun ω ↦ by
    simpa [hoLee, HJMModel.copy, hoLeeFwd] using hfd T hT
  integrable_initial := ae_of_all _ fun _ ↦ hint
  drift_eq := ae_of_all _ fun ω s T hsT _ ↦ by
    rw [setIntegral_timeMeasure_Ioc_eq_intervalIntegral hsT fun _ ↦ σ ^ 2,
      intervalIntegral.integral_const]
    simp only [hoLee, HJMModel.copy, smul_eq_mul]
    ring
  integrable_drift := ae_of_all _ fun _ ↦
    (continuousOn_const.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  vol_eq _ _ := ae_of_all _ fun _ _ ↦ by simp [hoLee, HJMModel.copy, tenorVol]
  volDeriv_ae := ae_of_all _ fun _ ↦ by
    simp only [indicator_zero]
    exact Lp.coeFn_zero ℝ 2 _
  jointIntegrable_volDeriv := by
    let : MeasurableSpace (ℝ≥0 × Ω) := (natFiltration hB.measurable).predictable
    simp only [indicator_zero]
    exact integrable_zero _ _ _
  integrable_volDeriv := integrable_zero _ _ _

include hf₀' hint hfd in
/-- **The Ho–Lee short rate for an absolutely continuous initial curve**: over continuous Brownian
paths, with a continuous initial curve `f₀(T) = f₀(0) + ∫₀ᵀ f₀'(u) du`, `f₀'` integrable,
`dr = (f₀'(t) + σ² t) dt + σ dB` on `[0,H]`. The drift is the slope `∂_T f(t,t)` of the forward
curve at the short end. -/
theorem hoLee_hasItoDifferential_shortRate :
    HasItoDifferential (isBrownianFamily_natFiltration hB).nullAugmentation H
      (hoLee hB hBc H σ f₀ hf₀).shortRate (fun t _ ↦ f₀' t + σ ^ 2 * t)
      fun _ _ _ ↦ σ := by
  have h := hoLee_hasMaturityDeriv hB hBc σ hf₀ hf₀' hint hfd
  refine h.hasItoDifferential_shortRate_of_drift_eq
    ⟨by fun_prop, ae_of_all _ fun u ↦ ?_⟩ hBc
    (ae_of_all _ fun ω ↦
      ((hoLee_isRegular hB hBc H σ f₀ hf₀).continuous_shortRate ω).continuousOn)
    (ae_of_all _ fun ω _ _ _ hsu _ ↦ hoLee_drift_condition hB hBc H σ f₀ hf₀ hsu ω)
  filter_upwards [Lp.coeFn_zero ℝ 2 μ] with ω h
  rw [map_zero, h, Pi.zero_apply, add_zero,
    setIntegral_timeMeasure_Ioc_eq_intervalIntegral zero_le fun _ ↦ σ ^ 2,
    intervalIntegral.integral_const, NNReal.coe_zero, sub_zero, smul_eq_mul, mul_comm (u : ℝ)]

end InitialCurve

/-! ### The volatility `σ e^{-κ(u-t)}` -/

/-- The fundamental theorem of calculus for the time measure. -/
private lemma eq_add_integral {g g' : ℝ → ℝ} (hd : ∀ x, HasDerivAt g (g' x) x) (hc : Continuous g')
    {s T : ℝ≥0} (hsT : s ≤ T) : g T = g s + ∫ u in Ioc s T, g' u ∂timeMeasure := by
  rw [setIntegral_timeMeasure_Ioc_eq_intervalIntegral hsT g',
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x) (hc.intervalIntegrable _ _)]
  ring

/-- **The model with volatility `g(u - s)` has differentiable coefficients** when `g` is `C¹`, with
`σ'(s,u) = g'(u - s)` and `α'(s,u) = g'(u - s) ∫₀^{u-s} g + g(u - s)²`, for an initial curve with
continuous derivative, over continuous Brownian paths. -/
theorem tenorVol_exists_hasMaturityDeriv {g g' : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (g' x) x)
    (hg' : Continuous g') {f₀ f₀' : ℝ≥0 → ℝ} (hf₀ : Continuous f₀) (hf₀' : Continuous f₀')
    (hfd : ∀ T, f₀ T = f₀ 0 + ∫ u in Ioc 0 T, f₀' u ∂timeMeasure) :
    ∃ φ, (tenorVol hB hBc H hg hg' hf₀).HasMaturityDeriv (fun u _ ↦ f₀' u)
      (fun s u _ ↦ g' ((u : ℝ) - s) * (∫ x in (0 : ℝ)..((u : ℝ) - s), g x) + g ((u : ℝ) - s) ^ 2)
      (fun s u _ ↦ g' ((u : ℝ) - s)) φ := by
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun x ↦ (hg x).continuousAt
  have hG : Continuous fun y : ℝ ↦ ∫ x in (0 : ℝ)..y, g x :=
    intervalIntegral.continuous_primitive (fun _ _ ↦ hgc.intervalIntegrable _ _) 0
  have hτ : Continuous fun p : ℝ≥0 × ℝ≥0 ↦ (p.2 : ℝ) - p.1 := by fun_prop
  refine HJMModel.exists_hasMaturityDeriv_of_det _ (f₀ := f₀)
    (α := fun s u ↦ g ((u : ℝ) - s) * ∫ x in (0 : ℝ)..((u : ℝ) - s), g x)
    (σ := fun s u ↦ g ((u : ℝ) - s)) hf₀'
    (((hg'.comp hτ).mul (hG.comp hτ)).add ((hgc.comp hτ).pow 2)) (hg'.comp hτ)
    (fun u ω ↦ ?_) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) hfd (fun s T hsT ↦ ?_) fun s T hsT ↦ ?_
  · change tenorVolFwd g g' f₀ B 0 u ω = f₀ u
    simp [tenorVolFwd]
  · refine eq_add_integral (g := fun x ↦ g (x - s) * ∫ y in (0 : ℝ)..(x - s), g y)
      (g' := fun x ↦ g' (x - s) * (∫ y in (0 : ℝ)..(x - s), g y) + g (x - s) ^ 2) (fun x ↦ ?_)
      (((hg'.comp (by fun_prop)).mul (hG.comp (by fun_prop))).add
        ((hgc.comp (by fun_prop)).pow 2)) hsT
    refine ((HasDerivAt.comp_sub_const x (s : ℝ) (hg _)).mul (HasDerivAt.comp_sub_const x (s : ℝ)
      (hgc.integral_hasStrictDerivAt 0 _).hasDerivAt)).congr_deriv ?_
    ring
  · exact eq_add_integral (g := fun x ↦ g (x - s)) (g' := fun x ↦ g' (x - s))
      (fun x ↦ HasDerivAt.comp_sub_const x (s : ℝ) (hg _)) (hg'.comp (by fun_prop)) hsT

/-- **The model with volatility `σ e^{-κ(u-s)}`, `κ ≠ 0`, has differentiable coefficients**, with
`σ'(s,u) = -κ σ e^{-κ(u-s)}` and `α'(s,u) = σ² (2 e^{-2κ(u-s)} - e^{-κ(u-s)})`, for an initial curve
with continuous derivative, over continuous Brownian paths. For `σ ≠ 0` the derivative of the
volatility is not zero. -/
theorem expVol_exists_hasMaturityDeriv {κ : ℝ} (hκ : κ ≠ 0) (σ : ℝ) {f₀ f₀' : ℝ≥0 → ℝ}
    (hf₀ : Continuous f₀) (hf₀' : Continuous f₀')
    (hfd : ∀ T, f₀ T = f₀ 0 + ∫ u in Ioc 0 T, f₀' u ∂timeMeasure) :
    ∃ φ, (expVol hB hBc H hκ σ f₀ hf₀).HasMaturityDeriv (fun u _ ↦ f₀' u)
      (fun s u _ ↦ σ ^ 2 * (2 * Real.exp (-(κ * ((u : ℝ) - s))) ^ 2
        - Real.exp (-(κ * ((u : ℝ) - s)))))
      (fun s u _ ↦ -(κ * (σ * Real.exp (-(κ * ((u : ℝ) - s)))))) φ := by
  obtain ⟨φ, h⟩ := tenorVol_exists_hasMaturityDeriv hB hBc H (hasDerivAt_expVolKernel κ σ)
    (by fun_prop) hf₀ hf₀' hfd
  have e : (fun (s u : ℝ≥0) (_ : Ω) ↦ σ ^ 2 * (2 * Real.exp (-(κ * ((u : ℝ) - s))) ^ 2
        - Real.exp (-(κ * ((u : ℝ) - s)))))
      = fun (s u : ℝ≥0) (_ : Ω) ↦ -(κ * (σ * Real.exp (-(κ * ((u : ℝ) - s)))))
          * (∫ x in (0 : ℝ)..((u : ℝ) - s), σ * Real.exp (-(κ * x)))
        + (σ * Real.exp (-(κ * ((u : ℝ) - s)))) ^ 2 := by
    funext s u _
    rw [integral_expVolKernel hκ, vasicekBondB]
    field_simp
    ring
  refine ⟨φ, ?_⟩
  rw [expVol_eq_tenorVol, e]
  exact h

end Instances

end HJM
end MathFinLib
