/-
Copyright (c) 2027 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye, Raphael Coelho
-/
module

public import MathFinLib.Probability.Brownian.Ito.Filtered.ItoHalfLine
public import MathFinLib.Probability.Brownian.Ito.Filtered.ItoProcess

/-!
# Itô's formula on the half-line

`HasItoDifferential hB T X a σ` is a statement about one horizon `T`. Let it hold on every horizon
with the same coefficients, as it does for the solution of an equation with no last date. Then the
noise of `X` is one process `M` on `[0, ∞)`, not one for each horizon: a continuous local martingale
from `0` with

`X_t = X_0 + ∫₀ᵗ a ds + M_t` for all `t ≥ 0`, almost surely.

On every `[0, T]` it is the sum of the Itô integrals of the `σⱼ`, and this is stated as
`dM = ∑ⱼ σⱼ dBʲ` on every horizon. `HasItoDifferential.ae_forall_eq` turns it into an equation
with `localItoMod`, for any predictable versions of the `σⱼ` that are square integrable in time on
every path. No second integral is defined. For given integrands of that kind, without a process `X`,
`FilteredIto.LocalIto.exists_isLocalMartingale_forall_sum_localItoMod` already gives the local
martingale.

Itô's formula holds on every horizon, so it is such an equation on `[0, ∞)` too. The Brownian paths
are continuous and the filtration contains the measurable null sets from time zero on. It need not
be right-continuous. `IsFilteredPreBrownian.isLocalMartingale_ito` is the case of one Brownian
motion and a function on the whole plane, for a filtration that need not contain the null sets.

For a complete filtration `ito_formula_continuous` states the formula for continuous semimartingales
with `stochInt`, the integral of locally bounded predictable processes. Against a Brownian motion
that integral is `localItoMod` on every horizon (`IsIntegralOperator.localItoMod_ae_eq`). Here the
coefficients need only be integrable and square integrable in time.

An integrand given in advance need only be predictable with almost every path continuous: it is
changed to zero on the null set of the other paths, which is known at time zero, and then the local
Itô integrals on all horizons are one local martingale, to whose Itô processes the formula applies.

## Main results

* `HasItoDifferential.exists_isLocalMartingale_forall`: an Itô process on `[0, ∞)` is its start,
  the integral of its drift and one local martingale, the Itô integral on every horizon.
* `HasItoDifferential.exists_isLocalMartingale_comp_time`: Itô's formula on `[0, ∞)`, for a function
  of time and of finitely many Itô processes, of class `C^{1,2}` on an open set.
* `HasItoDifferential.exists_isLocalMartingale_ito_of_ae_continuous`: for a predictable integrand
  with almost surely continuous paths, one local martingale that is its Itô integral on every
  horizon, and Itô's formula on `[0, ∞)` for the Itô process built on it.

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  §3.2.D and Theorem 3.3.6
* [D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*][RevuzYor], §IV.2 and §IV.3

## Tags

Itô formula, Itô process, local martingale, half-line, stochastic integral, MSC 60H05
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open MathFinLib.AdaptedDrift (driftPath)
open MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto
open MathFinLib.ItoLocalMartingale (nullsAlg)
open scoped NNReal

namespace MathFinLib.HasItoDifferential

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {J : Type*} [Fintype J] {B : J → ℝ≥0 → Ω → ℝ}
  {hB : IsBrownianFamily B ℱ μ}

/-- **An Itô process on the half-line.** Let `dX = a dt + ∑ⱼ σⱼ dBʲ` on every `[0, T]`, with the
same coefficients. There is one local martingale `M` on `[0, ∞)`, adapted, with every path
continuous and started at `0`, such that `dM = ∑ⱼ σⱼ dBʲ` on every `[0, T]` and, almost surely,
`X_t = X_0 + ∫₀ᵗ a ds + M_t` for all `t ≥ 0` at once. The Brownian paths are continuous and the
filtration contains the null sets at time zero. -/
theorem exists_isLocalMartingale_forall (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) {X a : ℝ≥0 → Ω → ℝ} {σ : J → ℝ≥0 → Ω → ℝ}
    (hX : ∀ T, HasItoDifferential hB T X a σ) :
    ∃ M : ℝ≥0 → Ω → ℝ, IsLocalMartingale M ℱ μ ∧ StronglyAdapted ℱ M ∧
      (∀ ω, Continuous fun t ↦ M t ω) ∧ (∀ ω, M 0 ω = 0) ∧
      (∀ T, HasItoDifferential hB T M (fun _ _ ↦ 0) σ) ∧
      ∀ᵐ ω ∂μ, ∀ t, X t ω = X 0 ω + driftPath a t ω + M t ω := by
  choose N _ hNa hNc hN0 hNd hNX using fun n : ℕ ↦ (hX n).exists_isLocalMartingale h0 hBc
  have hNe (n : ℕ) : ∀ᵐ ω ∂μ, ∀ t ≤ (n : ℝ≥0), X t ω = X 0 ω + driftPath a t ω + N n t ω := by
    filter_upwards [hNX n] with ω h t ht
    simpa only [min_eq_left ht] using h t
  obtain ⟨M, hMa, hMc, hM0, hM⟩ := exists_continuous_version_of_forall h0
    (Y := fun t ω ↦ X t ω - X 0 ω - driftPath a t ω) fun n ↦
      ⟨N n, hNa n, hNc n, hN0 n, fun t ht ↦ by
        filter_upwards [hNe n] with ω h
        rw [h t ht]
        ring⟩
  have hMN (n : ℕ) : ∀ᵐ ω ∂μ, ∀ t ≤ (n : ℝ≥0), N n t ω = M t ω :=
    ae_forall_eq_of_continuousOn (n : ℝ≥0) (ae_of_all _ fun ω ↦ (hNc n ω).continuousOn)
      (ae_of_all _ fun ω ↦ (hMc ω).continuousOn) fun t ht ↦ by
        filter_upwards [hNe n, hM t] with ω h1 h2
        rw [h2, h1 t ht]
        ring
  have hMd (T : ℝ≥0) : HasItoDifferential hB T M (fun _ _ ↦ 0) σ := by
    obtain ⟨n, hn⟩ := exists_nat_ge T
    exact ((hNd n).congr (hMN n) (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl)
      fun _ ↦ ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl).mono_horizon hBc hn
  refine ⟨M, isLocalMartingale h0 hBc hMa (fun ω ↦ (hMc ω).isCadlag) fun T ↦ ⟨σ, hMd T⟩,
    hMa, hMc, hM0, hMd, ?_⟩
  filter_upwards [ae_all_iff.2 hNe, ae_all_iff.2 hMN] with ω h1 h2 t
  obtain ⟨n, hn⟩ := exists_nat_ge t
  rw [h1 n t hn, h2 n t hn]

/-- **Itô's formula on the half-line.** Let `dXⁱ = aⁱ dt + ∑ⱼ σⁱʲ dBʲ` on every `[0, T]` for
finitely many `i`, and let `f` be of class `C^{1,2}` on an open set that `(t, X_t)` almost surely
never leaves. There is one local martingale `M` on `[0, ∞)`, adapted, with every path continuous
and started at `0`, such that, almost surely, for all `t ≥ 0` at once,
`f(t, X_t) = f(0, X_0) + ∫₀ᵗ (∂ₜf + ∑ᵢ ∂ᵢf aⁱ + ½ ∑ᵢₖ ∂ᵢₖf ∑ⱼ σⁱʲ σᵏʲ) ds + M_t`,
and on every `[0, T]` it is the sum of Itô integrals `dM = ∑ⱼ (∑ᵢ ∂ᵢf σⁱʲ) dBʲ`. The derivatives
are taken at `(s, X_s)`. Nothing is assumed about the growth of `f`. The Brownian paths are
continuous and the filtration contains the null sets at time zero. -/
theorem exists_isLocalMartingale_comp_time {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X a : ι → ℝ≥0 → Ω → ℝ} {σ : ι → J → ℝ≥0 → Ω → ℝ} {f f_t : ℝ × (ι → ℝ) → ℝ}
    {f_x : ι → ℝ × (ι → ℝ) → ℝ} {f_xx : ι → ι → ℝ × (ι → ℝ) → ℝ} {U : Set (ℝ × (ι → ℝ))}
    (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hX : ∀ i T, HasItoDifferential hB T (X i) (a i) (σ i)) (hU : IsOpen U)
    (hf : HasC12On f f_t f_x f_xx U)
    (hXU : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, ((t : ℝ), fun i ↦ X i t ω) ∈ U) :
    ∃ M : ℝ≥0 → Ω → ℝ, IsLocalMartingale M ℱ μ ∧ StronglyAdapted ℱ M ∧
      (∀ ω, Continuous fun t ↦ M t ω) ∧ (∀ ω, M 0 ω = 0) ∧
      (∀ T, HasItoDifferential hB T M (fun _ _ ↦ 0)
        fun j s ω ↦ ∑ i, f_x i ((s : ℝ), fun k ↦ X k s ω) * σ i j s ω) ∧
      ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, f ((t : ℝ), fun i ↦ X i t ω) = f (0, fun i ↦ X i 0 ω)
        + driftPath (fun s ω ↦ itoDriftND f_t f_x f_xx ((s : ℝ), fun i ↦ X i s ω)
            (fun i ↦ a i s ω) fun i j ↦ σ i j s ω) t ω
        + M t ω := by
  simpa only [NNReal.coe_zero] using exists_isLocalMartingale_forall h0 hBc fun T ↦
    comp_time_of_isOpen hBc h0 (fun i ↦ hX i T) hU hf (hXU.mono fun ω h t _ ↦ h t)

/-- **The Itô integral of a continuous integrand on every horizon at once.** Let the `σⱼ` be
predictable with almost every path continuous, let `x` be known at time zero, and let `a` be
predictable and integrable on every horizon along every path. There is one continuous local
martingale `M` from `0` on `[0, ∞)` with `dM = ∑ⱼ σⱼ dBʲ` on every `[0, T]`. The Itô process
`X_t = x + ∫₀ᵗ a ds + M_t` has `dX = a dt + ∑ⱼ σⱼ dBʲ` on every `[0, T]`, and if `f` is of class
`C^{1,2}` on an open set that `(t, X_t)` almost surely never leaves, then, almost surely, for all
`t ≥ 0`, `f(t, X_t) = f(0, X_0) + ∫₀ᵗ (∂ₜf + ∂ₓf a + ½ ∂ₓₓf ∑ⱼ σⱼ²) ds + N_t` with a continuous
local martingale `N` from `0`, `dN = ∑ⱼ ∂ₓf σⱼ dBʲ`. The Brownian paths are continuous and the
filtration contains the null sets at time zero. -/
theorem exists_isLocalMartingale_ito_of_ae_continuous (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) {σ : J → ℝ≥0 → Ω → ℝ}
    (hσ : ∀ j, IsStronglyPredictable ℱ (σ j))
    (hσc : ∀ j, ∀ᵐ ω ∂μ, Continuous fun t ↦ σ j t ω) {x : Ω → ℝ} (hx : Measurable[ℱ 0] x)
    {a : ℝ≥0 → Ω → ℝ} (ha : IsStronglyPredictable ℱ a)
    (hai : ∀ T ω, Integrable (fun s ↦ a s ω) (timeMeasureT T)) :
    ∃ M : ℝ≥0 → Ω → ℝ, IsLocalMartingale M ℱ μ ∧ StronglyAdapted ℱ M ∧
      (∀ ω, Continuous fun t ↦ M t ω) ∧ (∀ ω, M 0 ω = 0) ∧
      (∀ T, HasItoDifferential hB T M (fun _ _ ↦ 0) σ) ∧
      (∀ T, HasItoDifferential hB T (fun t ω ↦ x ω + driftPath a t ω + M t ω) a σ) ∧
      ∀ (f f_t f_x f_xx : ℝ → ℝ → ℝ) (U : Set (ℝ × ℝ)), IsOpen U →
        HasC12OnReal f f_t f_x f_xx U →
        (∀ᵐ ω ∂μ, ∀ t : ℝ≥0, ((t : ℝ), x ω + driftPath a t ω + M t ω) ∈ U) →
        ∃ N : ℝ≥0 → Ω → ℝ, IsLocalMartingale N ℱ μ ∧ StronglyAdapted ℱ N ∧
          (∀ ω, Continuous fun t ↦ N t ω) ∧ (∀ ω, N 0 ω = 0) ∧
          (∀ T, HasItoDifferential hB T N (fun _ _ ↦ 0)
            fun j s ω ↦ f_x s (x ω + driftPath a s ω + M s ω) * σ j s ω) ∧
          ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, f t (x ω + driftPath a t ω + M t ω) = f 0 (x ω + M 0 ω)
            + driftPath (fun s ω ↦ f_t s (x ω + driftPath a s ω + M s ω)
                + f_x s (x ω + driftPath a s ω + M s ω) * a s ω
                + 1 / 2 * (f_xx s (x ω + driftPath a s ω + M s ω) * ∑ j, σ j s ω ^ 2)) t ω
            + N t ω := by
  -- the integrand is changed on a null set known at time zero
  obtain ⟨Z, hZsub, hZm, hZ0⟩ := exists_measurable_superset_of_null
    (ae_iff.1 (ae_all_iff.2 hσc))
  have hZ : MeasurableSet[ℱ 0] Z := h0 _ (.basic Z ⟨hZm, hZ0⟩)
  set τ : J → ℝ≥0 → Ω → ℝ := fun j s ω ↦ Zᶜ.indicator (σ j s) ω with hτ
  have hτp (j : J) : IsStronglyPredictable ℱ (τ j) := by
    have h : Function.uncurry (τ j) = (univ ×ˢ Zᶜ).indicator (Function.uncurry (σ j)) := by
      funext ⟨s, ω⟩
      by_cases hω : ω ∈ Z <;> simp [τ, hω]
    rw [IsStronglyPredictable, h]
    exact (hσ j).indicator (measurableSet_predictable_univ_prod hZ.compl)
  have hτc (j : J) (ω : Ω) : Continuous fun s ↦ τ j s ω := by
    by_cases hω : ω ∈ Z
    · simp only [τ, indicator_of_notMem (notMem_compl_iff.2 hω)]
      exact continuous_const
    · simp only [τ, indicator_of_mem (mem_compl hω)]
      exact not_not.1 (fun h ↦ hω (hZsub h)) j
  have hτi (T : ℝ≥0) (j : J) : PathwiseSquareIntegrable ℱ T (τ j) :=
    .ofContinuous (hτp j).isStronglyProgressive.stronglyAdapted (hτc j)
  have hτσ (T : ℝ≥0) (j : J) : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, τ j s ω = σ j s ω := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hZ0] with ω hω
    exact ae_of_all _ fun s ↦ indicator_of_mem (mem_compl hω) _
  obtain ⟨M, hM, hMa, hMc, hM0, hMe⟩ :=
    exists_isLocalMartingale_forall_sum_localItoMod h0 hB.filtered hBc hτi
  have hXd {y : Ω → ℝ} (hy : Measurable[ℱ 0] y) {b : ℝ≥0 → Ω → ℝ}
      (hb : IsStronglyPredictable ℱ b) (hbi : ∀ T ω, Integrable (fun s ↦ b s ω) (timeMeasureT T))
      (T : ℝ≥0) : HasItoDifferential hB T (fun t ω ↦ y ω + driftPath b t ω + M t ω) b σ := by
    refine of_eq hy ⟨b, hb, fun ω ↦ memLp_one_iff_integrable.2 (hbi T ω),
      ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl⟩ (hτi T) (hτσ T) ?_
    filter_upwards [hMe T] with ω h t ht
    rw [h t ht]
  have hMd (T : ℝ≥0) : HasItoDifferential hB T M (fun _ _ ↦ 0) σ := by
    have h := hXd (y := fun _ ↦ 0) (b := fun _ _ ↦ (0 : ℝ)) measurable_const
      IsStronglyPredictable.const (fun _ _ ↦ integrable_zero _ _ _) T
    exact h.congr (ae_of_all _ fun ω t _ ↦ by simp [driftPath])
      (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl)
      fun _ ↦ ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl
  refine ⟨M, hM, hMa, hMc, hM0, hMd, hXd hx ha hai, fun f f_t f_x f_xx U hU hf hXU ↦ ?_⟩
  obtain ⟨N, hN, hNa, hNc, hN0, hNd, hNe⟩ :=
    exists_isLocalMartingale_comp_time (ι := Unit)
      (X := fun _ t ω ↦ x ω + driftPath a t ω + M t ω) (a := fun _ ↦ a) (σ := fun _ ↦ σ) h0 hBc
      (fun _ ↦ hXd hx ha hai) (hU.preimage (by fun_prop)) hf (hXU.mono fun ω h t ↦ h t)
  refine ⟨N, hN, hNa, hNc, hN0, fun T ↦ by simpa using hNd T, ?_⟩
  filter_upwards [hNe] with ω h t
  simpa [itoDriftND, driftPath, sq] using h t

end MathFinLib.HasItoDifferential
