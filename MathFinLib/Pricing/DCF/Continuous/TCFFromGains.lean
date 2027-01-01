/-
Copyright (c) 2026 Andreas Löffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andreas Löffler
-/
module

public import MathFinLib.Pricing.DCF.Continuous.ContinuousGains
public import MathFinLib.Pricing.DCF.Continuous.ConditionalPayments
public import MathFinLib.Pricing.DCF.Continuous.ContinuousTCF


/-!
# Conditional total cash flow from gains

## Main definitions

No new definitions.

## Main results

`tcf_from_gains` derives conditional valuation from discounted gains.
`integrable_volterra_const_eq_exp` solves the conditional mean equation
at each fixed date using jointly measurable, time-integrable paths.

## Tags

continuous time, discounted cash flow, JEL G32
-/

@[expose] public section

open MeasureTheory
open scoped NNReal
open MathFinLib.DCF.ContinuousTCF

namespace MathFinLib.DCF.Continuous

/-- All values and flows are discounted to date zero. At fixed t, q and y
are continuous versions of the conditional means of x and v. The coefficient b
is the deterministic tax saving per unit of levered value. -/
theorem tcf_from_gains
    {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P Q : Measure Ω} {v A : ℝ≥0 → Ω → ℝ} {t T : ℝ≥0}
    (ht : t ≤ T) (hQ : IsEMM F P (gains v A) T Q)
    (ha : StronglyMeasurable[F t] (A t)) (hi : Integrable (A t) Q)
    (x q y : ℝ → Ω → ℝ) (b : ℝ → ℝ) (hb : Continuous b)
    (hc : ∀ᵐ ω ∂Q, Continuous (fun s => q s ω) ∧ Continuous (fun s => y s ω))
    (hA : ∀ s : ℝ≥0, ∀ ω, A s ω =
      ∫ z in (0 : ℝ)..(s : ℝ), x z ω + b z * v z.toNNReal ω)
    (hpath : ∀ ω, IntervalIntegrable
      (fun z : ℝ => x z ω + b z * v z.toNNReal ω) volume 0 (T : ℝ))
    (hs : ∀ s ∈ Set.Icc (t : ℝ) (T : ℝ), Integrable (x s) Q ∧
      Integrable (v s.toNNReal) Q ∧ q s =ᵐ[Q] Q[x s | F t] ∧
      y s =ᵐ[Q] Q[v s.toNNReal | F t])
    (hf :
      let ν := volume.restrict (Set.Ioc (t : ℝ) (T : ℝ))
      Integrable (fun z : Ω × ℝ => x z.2 z.1 + b z.2 * v z.2.toNNReal z.1) (Q.prod ν)) :
    ∀ᵐ ω ∂Q, v t ω = (∫ s in (t : ℝ)..(T : ℝ), uplift b t s * q s ω) +
      uplift b t T * Q[v T | F t] ω := by
  have := hQ.isProb
  have htT : (t : ℝ) ≤ T := ht
  have hp := integrable_conditional_rates (Q := Q) (F.le t) htT
    (fun s => x s + b s • v s.toNNReal) (fun s => q s + b s • y s)
    (fun s h => (conditional_tcf_rate (b s) (hs s h)).2)
    (hc.mono fun ω h => h.1.add (hb.mul h.2)) hf
  have hcut (u : ℝ) (hu : u ∈ Set.Icc (t : ℝ) (T : ℝ)) :
      ∀ᵐ ω ∂Q, v t ω = y u ω + ∫ s in (t : ℝ)..u, q s ω + b s * y s ω := by
    have hu0 := t.coe_nonneg.trans hu.1
    have htu : t ≤ u.toNNReal := by
      change (t : ℝ) ≤ (u.toNNReal : ℝ)
      rw [Real.coe_toNNReal _ hu0]
      exact hu.1
    have huT : u.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hu.2
    have hflow := value_of_flow (fun s ω => x s ω + b s * v s.toNNReal ω)
      htu huT hQ ha hi hA
      (fun ω => (hpath ω).mono_set
        (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le t.coe_nonneg htT)))
      (fun ω => (hpath ω).mono_set (Set.uIcc_subset_uIcc
        (Set.mem_uIcc_of_le t.coe_nonneg htT)
        (Set.mem_uIcc_of_le u.toNNReal.coe_nonneg (show (u.toNNReal : ℝ) ≤ T from huT))))
    rw [Real.coe_toNNReal _ hu0] at hflow
    simp only [intervalIntegral.integral_of_le hu.1] at hflow ⊢
    have hν : volume.restrict (Set.Ioc (t : ℝ) u) ≤
        volume.restrict (Set.Ioc (t : ℝ) (T : ℝ)) :=
      Measure.restrict_mono (Set.Ioc_subset_Ioc_right hu.2) le_rfl
    have hμ := Measure.prod_mono (le_refl Q) hν
    have he := conditional_tcf_cutoff (ν := volume.restrict (Set.Ioc (t : ℝ) u))
      (F.le t) x (fun s => v s.toNNReal) q y b (v t) (v u.toNNReal)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s h
        exact hs s ⟨h.1.le, h.2.trans hu.2⟩)
      (hs u hu).2.1 (hf.mono_measure hμ) (hp.mono_measure hμ) hflow
    exact he.trans ((hs u hu).2.2.2.symm.add .rfl)
  have hnow := hcut t ⟨le_rfl, htT⟩
  simp only [intervalIntegral.integral_same, add_zero] at hnow
  have hpaths := conditional_tcf_paths (Q := Q) t T q y b hb hc (by
    intro u hu
    filter_upwards [hnow, hcut u hu] with ω h₁ h₂
    exact h₁.symm.trans h₂)
  have hend := (hs T ⟨htT, le_rfl⟩).2.2.2
  rw [Real.toNNReal_coe] at hend
  filter_upwards [hpaths, hnow, hend, hc] with ω hp h₀ hT hw
  obtain ⟨z, heq, hz⟩ := hp
  have h := tcf_cutoff (t := (t : ℝ)) (T := (T : ℝ)) (y := z) hb hw.1
    (by rw [Set.uIcc_of_le htT]; exact hz)
  rw [heq (Set.left_mem_Icc.mpr htT), heq (Set.right_mem_Icc.mpr htT)] at h
  rw [h₀, ← hT]
  exact h

/-- Convert a discounted-gains EMM cutoff to a pathwise integrable flow on
the real time index. This variant lets the cutoff theorem share the time
domain of the finite-liquidation results. -/
theorem value_of_flow_real
    {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ m}
    {P Q : Measure Ω} {v A : ℝ → Ω → ℝ} {t u T : ℝ}
    (htu : t ≤ u) (hu : u ≤ T)
    (hQ : IsEMM F P (fun s => v s + A s) T Q)
    (ha : StronglyMeasurable[F t] (A t)) (hi : Integrable (A t) Q)
    (c : ℝ → Ω → ℝ)
    (hc : ∀ s ω, A s ω = ∫ z in (0 : ℝ)..s, c z ω)
    (h0 : ∀ ω, IntervalIntegrable (fun z => c z ω) volume 0 t)
    (h1 : ∀ ω, IntervalIntegrable (fun z => c z ω) volume t u) :
    Q[v u + (fun ω => ∫ z in t..u, c z ω) | F t] =ᵐ[Q] v t := by
  have hflow : A u - A t = (fun ω => ∫ z in t..u, c z ω) := by
    funext ω
    rw [Pi.sub_apply, hc, hc, ← intervalIntegral.integral_add_adjacent_intervals
      (h0 ω) (h1 ω), add_sub_cancel_left]
  rw [← hflow]
  exact Continuous.value_at_cutoff htu hu hQ ha hi

/-- Real-time version of `tcf_from_gains`. Values and cumulative payments are
already discounted to date zero. The terminal price is retained as a
conditional expectation; no zero-terminal-value convention is imposed. -/
theorem tcf_from_gains_real
    {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ m}
    {P Q : Measure Ω} {v A : ℝ → Ω → ℝ} {t T : ℝ}
    (ht0 : 0 ≤ t) (ht : t ≤ T)
    (hQ : IsEMM F P (fun s => v s + A s) T Q)
    (ha : StronglyMeasurable[F t] (A t)) (hi : Integrable (A t) Q)
    (x q y : ℝ → Ω → ℝ) (b : ℝ → ℝ) (hb : Continuous b)
    (hc : ∀ᵐ ω ∂Q, Continuous (fun s => q s ω) ∧ Continuous (fun s => y s ω))
    (hA : ∀ s : ℝ, ∀ ω,
      A s ω = ∫ z in (0 : ℝ)..s, x z ω + b z * v z ω)
    (hpath : ∀ ω, IntervalIntegrable
      (fun z : ℝ => x z ω + b z * v z ω) volume 0 T)
    (hs : ∀ s ∈ Set.Icc t T, Integrable (x s) Q ∧ Integrable (v s) Q ∧
      q s =ᵐ[Q] Q[x s | F t] ∧ y s =ᵐ[Q] Q[v s | F t])
    (hf :
      let ν := volume.restrict (Set.Ioc t T)
      Integrable (fun z : Ω × ℝ => x z.2 z.1 + b z.2 * v z.2 z.1)
        (Q.prod ν)) :
    ∀ᵐ ω ∂Q, v t ω =
      (∫ s in t..T, uplift b t s * q s ω) + uplift b t T * Q[v T | F t] ω := by
  have := hQ.isProb
  have hp := integrable_conditional_rates (Q := Q) (F.le t) ht
    (fun s => x s + b s • v s) (fun s => q s + b s • y s)
    (fun s h => (conditional_tcf_rate (b s) (hs s h)).2)
    (hc.mono fun ω h => h.1.add (hb.mul h.2)) hf
  have hcut (u : ℝ) (hu : u ∈ Set.Icc t T) :
      ∀ᵐ ω ∂Q, v t ω = y u ω + ∫ s in t..u, q s ω + b s * y s ω := by
    have hflow := value_of_flow_real (t := t) (u := u) (T := T)
      hu.1 hu.2 hQ ha hi (fun s ω => x s ω + b s * v s ω) hA
      (fun ω => (hpath ω).mono_set
        (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le ht0 ht)))
      (fun ω => (hpath ω).mono_set
        (Set.uIcc_subset_uIcc
          (Set.mem_uIcc_of_le ht0 ht)
          (Set.mem_uIcc_of_le (ht0.trans hu.1) hu.2)))
    simp only [intervalIntegral.integral_of_le hu.1] at hflow ⊢
    have hν : volume.restrict (Set.Ioc t u) ≤ volume.restrict (Set.Ioc t T) :=
      Measure.restrict_mono (Set.Ioc_subset_Ioc_right hu.2) le_rfl
    have hμ := Measure.prod_mono (le_refl Q) hν
    have he := conditional_tcf_cutoff (ν := volume.restrict (Set.Ioc t u))
      (F.le t) x v q y b (v t) (v u)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s h
        exact hs s ⟨h.1.le, h.2.trans hu.2⟩)
      (hs u hu).2.1 (hf.mono_measure hμ) (hp.mono_measure hμ) hflow
    exact he.trans ((hs u hu).2.2.2.symm.add .rfl)
  have hnow := hcut t ⟨le_rfl, ht⟩
  simp only [intervalIntegral.integral_same, add_zero] at hnow
  have hpaths := conditional_tcf_paths t T q y b hb hc (by
    intro u hu
    filter_upwards [hnow, hcut u hu] with ω h₁ h₂
    exact h₁.symm.trans h₂)
  have hend := (hs T ⟨ht, le_rfl⟩).2.2.2
  filter_upwards [hpaths, hnow, hend, hc] with ω hp h₀ hT hw
  obtain ⟨z, heq, hz⟩ := hp
  have h := tcf_cutoff (t := t) (T := T) (y := z) hb hw.1
    (by rw [Set.uIcc_of_le ht]; exact hz)
  rw [heq (Set.left_mem_Icc.mpr ht), heq (Set.right_mem_Icc.mpr ht)] at h
  rw [h₀, ← hT]
  exact h

end MathFinLib.DCF.Continuous

namespace MathFinLib.DCF.ContinuousTCF

/-- A continuous version satisfying the constant-coefficient Volterra
equation is uniquely determined by its value at the initial date. -/
theorem continuous_volterra_const_eq_exp
    {Ω : Type*} {m : MeasurableSpace Ω} {Q : Measure Ω}
    {t T d : ℝ} {y : ℝ → Ω → ℝ}
    (hcont : ∀ᵐ ω ∂Q, Continuous (fun s => y s ω))
    (hvolterra : ∀ s ∈ Set.Icc t T, ∀ᵐ ω ∂Q,
      y t ω = y s ω + ∫ u in t..s, d * y u ω) :
    ∀ s ∈ Set.Icc t T, y s =ᵐ[Q]
      fun ω => Real.exp (-d * (s - t)) * y t ω := by
  have hpaths := MathFinLib.DCF.Continuous.conditional_tcf_paths
    (Q := Q) t T (fun _ _ => 0) y (fun _ => d) continuous_const
    (hcont.mono fun _ h => ⟨continuous_const, h⟩)
    (by
      intro s hs
      filter_upwards [hvolterra s hs] with ω hω
      simpa only [zero_add] using hω)
  intro s hs
  filter_upwards [hpaths] with ω hω
  obtain ⟨z, hz, hderiv⟩ := hω
  have hcut := tcf_cutoff (a := fun _ => d) (q := fun _ => (0 : ℝ))
    (y := z) (t := t) (T := s) continuous_const continuous_const
    (by
      intro u hu
      have hu' : u ∈ Set.Icc t s := by
        simpa [Set.uIcc_of_le hs.1] using hu
      exact hderiv u ⟨hu'.1, hu'.2.trans hs.2⟩)
  have hzt : z t = y t ω := hz ⟨le_rfl, hs.1.trans hs.2⟩
  have hzs : z s = y s ω := hz hs
  rw [hzt, hzs] at hcut
  simp only [mul_zero, intervalIntegral.integral_zero, zero_add] at hcut
  have hexp : uplift (fun _ : ℝ => d) t s = Real.exp (d * (s - t)) := by
    unfold uplift
    rw [intervalIntegral.integral_const]
    congr 1
    ring
  rw [hexp] at hcut
  have hsolve : y s ω = Real.exp (-d * (s - t)) * y t ω := by
    have hinv : Real.exp (-d * (s - t)) * Real.exp (d * (s - t)) = 1 := by
      rw [← Real.exp_add]
      rw [show -d * (s - t) + d * (s - t) = 0 by ring, Real.exp_zero]
    have hright := congrArg (fun z => Real.exp (-d * (s - t)) * z) hcut
    calc
      y s ω = (Real.exp (-d * (s - t)) * Real.exp (d * (s - t))) * y s ω := by
        rw [hinv, one_mul]
      _ = Real.exp (-d * (s - t)) * y t ω := by
        calc
          _ = Real.exp (-d * (s - t)) *
              (Real.exp (d * (s - t)) * y s ω) := by ring
          _ = _ := hright.symm
  exact hsolve

/-- A jointly measurable process with integrable paths on the valuation
interval solves the constant Volterra equation at each fixed date. The null set
in the conclusion may depend on the date. Fubini gives equality for almost every
time along almost every path, which suffices inside the integral. -/
theorem integrable_volterra_const_eq_exp
    {Ω : Type*} [m : MeasurableSpace Ω] {Q : Measure Ω} [SFinite Q]
    {t T d : ℝ} {y : ℝ → Ω → ℝ}
    (hy : Measurable (fun p : ℝ × Ω => y p.1 p.2))
    (hint : ∀ᵐ ω ∂Q, IntegrableOn (fun u => y u ω) (Set.Ioc t T))
    (hvolterra : ∀ s ∈ Set.Icc t T, ∀ᵐ ω ∂Q,
      y t ω = y s ω + ∫ u in t..s, d * y u ω) :
    ∀ s ∈ Set.Icc t T, y s =ᵐ[Q]
      fun ω => Real.exp (-d * (s - t)) * y t ω := by
  let f : Ω → ℝ → ℝ := fun ω => (Set.Ioc t T).indicator (fun u => d * y u ω)
  let z : ℝ → Ω → ℝ := fun s ω => y t ω - ∫ u in t..s, f ω u
  have hc : ∀ᵐ ω ∂Q, Continuous (fun s => z s ω) := by
    filter_upwards [hint] with ω hω
    change Integrable (fun u => y u ω) (volume.restrict (Set.Ioc t T)) at hω
    have hi : Integrable (f ω) volume :=
      (integrable_indicator_iff measurableSet_Ioc).mpr (hω.const_mul d)
    exact continuous_const.sub (hi.continuous_primitive t)
  have hz (s : ℝ) (hs : s ∈ Set.Icc t T) (ω : Ω) :
      z s ω = y t ω - ∫ u in Set.Ioc t s, d * y u ω := by
    unfold z
    rw [intervalIntegral.integral_of_le hs.1]
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioc
    intro u hu
    exact Set.indicator_of_mem (show u ∈ Set.Ioc t T from ⟨hu.1, hu.2.trans hs.2⟩) _
  have hver (s : ℝ) (hs : s ∈ Set.Icc t T) : y s =ᵐ[Q] z s := by
    filter_upwards [hvolterra s hs] with ω hω
    rw [hz s hs ω, ← intervalIntegral.integral_of_le hs.1, hω, add_sub_cancel_right]
  -- Use a set integral with a moving upper endpoint for joint measurability.
  let g : (ℝ × Ω) × ℝ → ℝ := fun p =>
    (Set.Ioc t p.1.1).indicator (fun u => d * y u p.1.2) p.2
  have hg : Measurable g := by
    have hm : MeasurableSet {p : (ℝ × Ω) × ℝ | p.2 ∈ Set.Ioc t p.1.1} :=
      (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd measurable_fst.fst)
    have hbase : Measurable (fun p : (ℝ × Ω) × ℝ => d * y p.2 p.1.2) :=
      measurable_const.mul (hy.comp (measurable_snd.prodMk measurable_fst.snd))
    exact hbase.indicator hm
  let w : ℝ → Ω → ℝ := fun s ω => y t ω - ∫ u, g ((s, ω), u)
  have hstart : Measurable (fun p : ℝ × Ω => y t p.2) :=
    hy.comp (measurable_const.prodMk measurable_snd)
  have hw : Measurable (fun p : ℝ × Ω => w p.1 p.2) :=
    hstart.sub
      (hg.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  have hwz (s : ℝ) (hs : s ∈ Set.Icc t T) (ω : Ω) : w s ω = z s ω := by
    rw [hz s hs ω]
    exact congrArg (fun x => y t ω - x)
      (integral_indicator (μ := volume) (f := fun u => d * y u ω)
        (show MeasurableSet (Set.Ioc t s) from measurableSet_Ioc))
  have hpath : ∀ᵐ ω ∂Q, ∀ᵐ u ∂volume.restrict (Set.Ioc t T), y u ω = w u ω := by
    apply (Measure.ae_ae_comm (p := fun u ω => y u ω = w u ω)
      (measurableSet_eq_fun hy hw)).mp
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hu' : u ∈ Set.Icc t T := ⟨hu.1.le, hu.2⟩
    filter_upwards [hver u hu'] with ω hω
    exact hω.trans (hwz u hu' ω).symm
  have heq : ∀ s ∈ Set.Icc t T, ∀ᵐ ω ∂Q,
      z t ω = z s ω + ∫ u in t..s, d * z u ω := by
    intro s hs
    filter_upwards [hpath] with ω hω
    have hi : (∫ u in Set.Ioc t s, d * y u ω) = ∫ u in Set.Ioc t s, d * z u ω := by
      apply integral_congr_ae
      change ∀ᵐ u ∂volume.restrict (Set.Ioc t s), d * y u ω = d * z u ω
      rw [ae_restrict_iff' measurableSet_Ioc] at hω ⊢
      filter_upwards [hω] with u hu hus
      have hut : u ∈ Set.Ioc t T := ⟨hus.1, hus.2.trans hs.2⟩
      exact congrArg (d * ·) ((hu hut).trans (hwz u ⟨hut.1.le, hut.2⟩ ω))
    have ht : z t ω = y t ω := by simp [z]
    rw [ht, hz s hs ω, intervalIntegral.integral_of_le hs.1, hi, sub_add_cancel]
  intro s hs
  filter_upwards [hver s hs, continuous_volterra_const_eq_exp hc heq s hs] with ω hω hsol
  have ht : z t ω = y t ω := by simp [z]
  exact hω.trans (hsol.trans (congrArg (Real.exp (-d * (s - t)) * ·) ht))

end MathFinLib.DCF.ContinuousTCF

#print axioms MathFinLib.DCF.Continuous.tcf_from_gains
#print axioms MathFinLib.DCF.Continuous.value_of_flow_real
#print axioms MathFinLib.DCF.Continuous.tcf_from_gains_real
#print axioms MathFinLib.DCF.ContinuousTCF.continuous_volterra_const_eq_exp
#print axioms MathFinLib.DCF.ContinuousTCF.integrable_volterra_const_eq_exp
