/-
Copyright (c) 2026 Andreas Löffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andreas Löffler
-/
module

public import MathFinLib.Init
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic

/-!
# Conditional integration of discounted payment rates

Fix the information available at the valuation date. Use a finite time
measure, for instance Lebesgue measure restricted to a bounded payment
interval. The conditional means must be chosen compatibly in time.

## Main definitions

No new definitions.

## Main results

`conditional_payment_integral` identifies the conditional integral under
product integrability, including measurability of the result up to null sets.

## Tags

continuous time, discounted cash flow, JEL G32
-/

@[expose] public section


open MeasureTheory

namespace MathFinLib.DCF.Continuous

/-- Conditional integration with a common, product-integrable version.
Test against arbitrary events by moving conditioning to their indicators.
This also proves measurability of the integrated version up to null sets. -/
theorem conditional_payment_integral
    {Ω : Type*} {I : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    {Q : Measure Ω} [IsProbabilityMeasure Q]
    {ν : Measure ℝ} [IsFiniteMeasure ν] (hI : I ≤ m)
    (x p : ℝ → Ω → ℝ)
    (hs : ∀ᵐ s ∂ν, Integrable (x s) Q ∧ p s =ᵐ[Q] Q[x s | I])
    (hx : Integrable (fun z : Ω × ℝ => x z.2 z.1) (Q.prod ν))
    (hp : Integrable (fun z : Ω × ℝ => p z.2 z.1) (Q.prod ν)) :
    Q[(fun ω => ∫ s, x s ω ∂ν) | I] =ᵐ[Q] fun ω => ∫ s, p s ω ∂ν := by
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun _ _ _ => integrable_condExp.integrableOn)
    (fun _ _ _ => hp.integral_prod_left.integrableOn) ?_
  intro B hB _
  let f := B.indicator (fun _ => (1 : ℝ))
  let w := Q[f | I]
  have hfi : Integrable f Q := (integrable_const _).indicator hB
  have hw : StronglyMeasurable[I] w := stronglyMeasurable_condExp
  have hw' := (hw.mono hI).aestronglyMeasurable (μ := Q)
  have hb : ∀ᵐ ω ∂Q, ‖w ω‖ ≤ 1 := by
    have h₀ : (0 : Ω → ℝ) ≤ᵐ[Q] f :=
      Filter.Eventually.of_forall fun ω => by simp [f, Set.indicator]; split <;> simp
    have h₁ : f ≤ᵐ[Q] fun _ => (1 : ℝ) :=
      Filter.Eventually.of_forall fun ω => by simp [f, Set.indicator]; split <;> simp
    have hu := condExp_mono (m := I) hfi (integrable_const 1) h₁
    rw [condExp_const hI] at hu
    filter_upwards [condExp_nonneg (m := I) h₀, hu] with ω hl hr
    exact (Real.norm_of_nonneg hl).le.trans hr
  have dual (g : Ω → ℝ) (hg : Integrable g Q) :
      ∫ ω in B, Q[g | I] ω ∂Q = ∫ ω, w ω * g ω ∂Q := by
    have he : f * Q[g | I] = B.indicator Q[g | I] := by
      ext ω
      by_cases h : ω ∈ B <;> simp [f, h]
    have hi : Integrable (f * Q[g | I]) Q := he.symm ▸ integrable_condExp.indicator hB
    have hl := condExp_mul_of_stronglyMeasurable_right
      (stronglyMeasurable_condExp (m := I)) hi hfi
    have hr := condExp_mul_of_stronglyMeasurable_left hw (hg.bdd_mul hw' hb) hg
    change _ = ∫ ω, (w * g) ω ∂Q
    rw [← integral_indicator hB, ← he, ← integral_condExp (f := f * Q[g | I]) hI,
      ← integral_condExp (f := w * g) hI]
    exact integral_congr_ae (hl.trans hr.symm)
  have hprod : Integrable (fun z : Ω × ℝ => w z.1 * x z.2 z.1) (Q.prod ν) :=
    hx.bdd_mul ((hw.mono hI).comp_measurable measurable_fst).aestronglyMeasurable
      (Measure.quasiMeasurePreserving_fst.ae hb)
  have hpB := hp.mono_measure (Measure.prod_mono
    (Measure.restrict_le_self (μ := Q) (s := B)) (le_refl ν))
  rw [dual _ hx.integral_prod_left]
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap (f := fun ω s => w ω * x s ω) hprod,
    integral_integral_swap (f := fun ω s => p s ω) hpB]
  apply integral_congr_ae
  filter_upwards [hs] with s h
  exact (dual _ h.1).symm.trans (integral_congr_ae (ae_restrict_of_ae h.2.symm))

/-- A continuous version of conditional rates inherits product integrability
from the actual rates. We use only countably many dates to choose the common
exceptional set. Contraction of conditional expectation controls the norm. -/
theorem integrable_conditional_rates
    {Ω : Type*} {I : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    {Q : Measure Ω} [IsProbabilityMeasure Q] (hI : I ≤ m)
    {t T : ℝ} (ht : t ≤ T) (x p : ℝ → Ω → ℝ)
    (hs : ∀ s ∈ Set.Icc t T, p s =ᵐ[Q] Q[x s | I])
    (hc : ∀ᵐ ω ∂Q, Continuous (fun s => p s ω))
    (hx : Integrable (fun z : Ω × ℝ => x z.2 z.1)
      (Q.prod (volume.restrict (Set.Ioc t T)))) :
    Integrable (fun z : Ω × ℝ => p z.2 z.1) (Q.prod (volume.restrict (Set.Ioc t T))) := by
  let c := fun s : ℝ => max t (min s T)
  have hc' (s : ℝ) : c s ∈ Set.Icc t T := ⟨le_max_left _ _, max_le ht (min_le_right _ _)⟩
  obtain ⟨D, hD, _, hdense⟩ := TopologicalSpace.exists_countable_dense_subset (Set.univ : Set ℝ)
  have hall : ∀ᵐ ω ∂Q, ∀ s ∈ D, p (c s) ω = Q[x (c s) | I] ω :=
    (ae_ball_iff hD).2 fun s _ => hs _ (hc' s)
  obtain ⟨N, hN, hm, hn⟩ := exists_measurable_superset_of_null (ae_iff.mp (hc.and hall))
  have good (ω : Ω) (hω : ω ∉ N) := not_not.mp (mt (@hN ω) hω)
  let g := fun s => Nᶜ.indicator (p (c s))
  have hgc (ω : Ω) : Continuous (fun s => g s ω) := by
    by_cases h : ω ∈ N
    · simp [g, h, continuous_const]
    · have hcont : Continuous c := by unfold c; fun_prop
      simpa [g, h, Function.comp_def] using (good ω h).1.comp hcont
  have hgm (s : ℝ) : Measurable (g s) := by
    obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp (hdense (Set.mem_univ s))
    refine measurable_of_tendsto_metrizable (f := fun n => g (u n)) ?_
      (tendsto_pi_nhds.mpr fun ω => (hgc ω).continuousAt.tendsto.comp hlim)
    intro n
    have he : g (u n) = Nᶜ.indicator Q[x (c (u n)) | I] := by
      funext ω
      by_cases h : ω ∈ N
      · simp [g, h]
      · simp [g, h, (good ω h).2 _ (hu n)]
    rw [he]
    exact (stronglyMeasurable_condExp.mono hI).measurable.indicator hm.compl
  have hgm' := measurable_uncurry_of_continuous_of_measurable hgc hgm
  have hNae : ∀ᵐ ω ∂Q, ω ∉ N := by simpa [ae_iff] using hn
  let ν := volume.restrict (Set.Ioc t T)
  have hall' : ∀ᵐ s ∂ν, g s =ᵐ[Q] Q[x s | I] := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s h
    filter_upwards [hNae, hs s ⟨h.1.le, h.2⟩] with ω hw he
    simpa [g, hw, c, min_eq_left h.2, max_eq_right h.1.le] using he
  have hg : Integrable (fun z : Ω × ℝ => g z.2 z.1) (Q.prod ν) := by
    refine (integrable_prod_iff' (hgm'.comp measurable_swap).aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · filter_upwards [hall'] with s he
      exact integrable_condExp.congr he.symm
    · refine hx.integral_norm_prod_right.mono'
        (hgm'.stronglyMeasurable.norm.integral_prod_right' (ν := Q)).aestronglyMeasurable ?_
      filter_upwards [hall'] with s he
      change ‖∫ ω, ‖g s ω‖ ∂Q‖ ≤ ∫ ω, ‖x s ω‖ ∂Q
      have he' : (fun ω => ‖g s ω‖) =ᵐ[Q] fun ω => ‖Q[x s | I] ω‖ :=
        he.mono fun _ hw => congrArg norm hw
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _),
        integral_congr_ae he']
      exact integral_norm_condExp_le _
  apply hg.congr
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hNae,
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)] with z hw h
  change z.1 ∉ N at hw
  change z.2 ∈ Set.Ioc t T at h
  simp [g, hw, c, min_eq_left h.2, max_eq_right h.1.le]

/-- Conditioning the operating payment and the tax saving separately gives
the conditional rate of the total payment. -/
theorem conditional_tcf_rate
    {Ω : Type*} {I : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    {Q : Measure Ω}
    {x v q y : Ω → ℝ} (b : ℝ)
    (h : Integrable x Q ∧ Integrable v Q ∧
      q =ᵐ[Q] Q[x | I] ∧ y =ᵐ[Q] Q[v | I]) :
    Integrable (x + b • v) Q ∧
      q + b • y =ᵐ[Q] Q[x + b • v | I] := by
  obtain ⟨hxs, hvs, hq, hy⟩ := h
  have hb : Integrable (b • v) Q := hvs.const_mul b
  refine ⟨hxs.add hb, ?_⟩
  refine Filter.EventuallyEq.trans ?_ (condExp_add hxs hb I).symm
  filter_upwards [hq, hy, condExp_smul (μ := Q) b v I] with ω hqω hyω hbω
  simp only [Pi.add_apply, hbω, Pi.smul_apply, hqω, hyω]

/-- Discounted payments consist of the unlevered flow x and a deterministic
multiple b of the discounted price v. The cutoff identity is supplied by
value_of_flow after rewriting the time integral with the restricted measure.
The assertion holds for one fixed valuation date and cutoff. -/
theorem conditional_tcf_cutoff
    {Ω : Type*} {I : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    {Q : Measure Ω} [IsProbabilityMeasure Q]
    {ν : Measure ℝ} [IsFiniteMeasure ν] (hI : I ≤ m)
    (x v q y : ℝ → Ω → ℝ) (b : ℝ → ℝ) (now last : Ω → ℝ)
    (hs : ∀ᵐ s ∂ν, Integrable (x s) Q ∧ Integrable (v s) Q ∧
      q s =ᵐ[Q] Q[x s | I] ∧ y s =ᵐ[Q] Q[v s | I])
    (hlast : Integrable last Q)
    (hx : Integrable (fun z : Ω × ℝ => x z.2 z.1 + b z.2 * v z.2 z.1) (Q.prod ν))
    (hp : Integrable (fun z : Ω × ℝ => q z.2 z.1 + b z.2 * y z.2 z.1) (Q.prod ν))
    (hcut : Q[last + (fun ω => ∫ s, x s ω + b s * v s ω ∂ν) | I] =ᵐ[Q] now) :
    now =ᵐ[Q] Q[last | I] + (fun ω => ∫ s, q s ω + b s * y s ω ∂ν) := by
  refine hcut.symm.trans ((condExp_add hlast hx.integral_prod_left I).trans ?_)
  refine Filter.EventuallyEq.add .rfl (conditional_payment_integral hI
    (fun s => x s + b s • v s) (fun s => q s + b s • y s) ?_ hx hp)
  filter_upwards [hs] with s h
  exact conditional_tcf_rate (b s) h

/-- For continuous versions a countable dense set of cutoffs suffices.
The integral defines an extension with two-sided derivatives at the endpoints. -/
theorem conditional_tcf_paths
    {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    (t T : ℝ) (q y : ℝ → Ω → ℝ) (b : ℝ → ℝ) (hb : Continuous b)
    (hc : ∀ᵐ ω ∂Q, Continuous (fun s => q s ω) ∧ Continuous (fun s => y s ω))
    (hcut : ∀ u ∈ Set.Icc t T, ∀ᵐ ω ∂Q,
      y t ω = y u ω + ∫ s in t..u, q s ω + b s * y s ω) :
    ∀ᵐ ω ∂Q, ∃ z : ℝ → ℝ, Set.EqOn z (fun s => y s ω) (Set.Icc t T) ∧
      ∀ u ∈ Set.Icc t T, HasDerivAt z (-(q u ω + b u * z u)) u := by
  obtain ⟨D, hD, hsub, hdense⟩ := TopologicalSpace.exists_countable_dense_subset (Set.Icc t T)
  have hall : ∀ᵐ ω ∂Q, ∀ u ∈ D,
      y t ω = y u ω + ∫ s in t..u, q s ω + b s * y s ω :=
    (ae_ball_iff hD).2 fun u hu => hcut u (hsub hu)
  filter_upwards [hc, hall] with ω hw he
  let f := fun s => q s ω + b s * y s ω
  let z := fun u => y t ω - ∫ s in t..u, f s
  have hf : Continuous f := hw.1.add (hb.mul hw.2)
  have hz (u : ℝ) : HasDerivAt z (-(f u)) u :=
    (intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable t u)
      hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt).const_sub (y t ω)
  have hd : Set.EqOn z (fun s => y s ω) D :=
    fun u hu => sub_eq_iff_eq_add.mpr (he u hu)
  have heq : Set.EqOn z (fun s => y s ω) (Set.Icc t T) :=
    (hd.closure (continuous_iff_continuousAt.mpr fun s => (hz s).continuousAt) hw.2).mono hdense
  refine ⟨z, heq, fun u hu => ?_⟩
  rw [heq hu]
  exact hz u

end MathFinLib.DCF.Continuous

#print axioms MathFinLib.DCF.Continuous.conditional_payment_integral
#print axioms MathFinLib.DCF.Continuous.conditional_tcf_cutoff
#print axioms MathFinLib.DCF.Continuous.conditional_tcf_paths

#print axioms MathFinLib.DCF.Continuous.integrable_conditional_rates
#print axioms MathFinLib.DCF.Continuous.conditional_tcf_rate
